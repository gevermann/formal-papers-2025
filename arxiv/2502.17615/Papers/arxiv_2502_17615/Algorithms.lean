module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Wenyi Su, Anastasios
   Kyrillidis, "Provable Model-Parallel Distributed Principal Component Analysis with Parallel
   Deflation", arXiv:2502.17615 (v1), https://arxiv.org/abs/2502.17615. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertLower
public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2502_17615.Defs

/-!
# Parallel Deflation Algorithms, Game Utilities, Metrics, and Convergence Definitions

This module formalizes the deterministic and stochastic model-parallel deflation algorithms,
multi-step EigenGame baseline algorithms, evaluation metrics, game-theoretic utilities, the
contractive local leading-eigenvector hypothesis, the modified lower Lambert-$W$ function
$\hat{W}$, worker convergence-rate recursion, and starting-round delay schedules under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2502_17615.parallelDeflationVec`, `parallelDeflationMatrix`,
  `parallelDeflation`: model-parallel deflation iterates and deflated matrices.
* `Papers.arxiv_2502_17615.stochastic_deflation_matvec_eq`, `commCost`,
  `stochasticLocalLoop`, `stochasticParallelDeflationVec`: mini-batch parallel deflation and
  per-round communication cost.
* `Papers.arxiv_2502_17615.eigenGameAlphaLocalLoop`, `eigenGameAlphaVec`,
  `eigenGameMuLocalLoop`, `eigenGameMuVec`: multi-step EigenGame baseline iterates.
* `Papers.arxiv_2502_17615.subspaceRecoveryError`, `discountedRayleighMetric`,
  `discountedRayleighMetric_sample_eq`: PCA recovery evaluation metrics.
* `Papers.arxiv_2502_17615.eigenGameUtility`, `deflationUtility`, `unitSphereGameDomain`:
  game-theoretic PCA utilities and unit-sphere strategy spaces.
* `Papers.arxiv_2502_17615.IsLeadingUnitEigenvector`, `IsHemisphereAligned`,
  `IsContractiveTop1Solver`: local leading-eigenvector contraction predicates.
* `Papers.arxiv_2502_17615.hatW`, `convRateNat`, `convRate`, `workerContractionSup`,
  `workerContractionMax`, `IsValidStartSchedule`: modified Lambert-$W_{-1}$ branch, worker
  convergence rates, and starting-round delay schedule.

## Source correspondence

* Section 3 (`main.tex`, lines 186–288, `arXiv:2502.17615v1`):
  Algorithm 1, Figure 1, Eq. (4), communication cost Eq. (5), Eq. (6), and Eq. (7).
* Section 4 and Appendix C.1 (`main.tex`, lines 294–335, 479–482): exact solver recovery,
  Assumption 1, Theorem 2, Eq. (8), and Eq. (12).
* Section 5 and Appendices E–F (`main.tex`, lines 382–427, 840–929): Eq. (10), Eq. (11),
  the stochastic parallel deflation algorithm (Appendix E), and the multi-step EigenGame-$\alpha$
  and EigenGame-$\mu$ baseline algorithms (Appendix F).
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2502_17615

/-! ### Deterministic parallel deflation iterates and exact-solver specialization -/

/-- Parallel deflation eigenvector iterates $\mathbf{v}_{k,\ell}$ across communication rounds
$\ell \in \mathbb{N}$ and `0`-indexed workers $k \in \mathrm{Fin}\,K$. Worker `k` executes `top1`
at round $\ell \ge 1$ precisely when $k + 1 \le \ell$, deflating over all higher-priority workers
$k' < k$ using their round-$(\ell - 1)$ iterates. -/
noncomputable def parallelDeflationVec {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin K → EuclideanSpace ℝ (Fin d)
  | 0 => vInit
  | ℓ + 1 => fun k ↦
    let prev := parallelDeflationVec S top1 vInit ℓ
    if k.1 ≤ ℓ then
      let Skl := S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (prev k')
      top1 Skl (prev k)
    else
      vInit k

/-- Deflated covariance matrix
$\mathbf{S}_{k,\ell} = \mathbf{S} - \sum_{k' < k} \bm{\Delta}(\mathbf{S}, \mathbf{v}_{k',\ell-1})$
constructed by worker `k` at communication round $\ell$. -/
noncomputable def parallelDeflationMatrix {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => S
  | ℓ + 1 =>
    S - ∑ k' ∈ Finset.univ.filter (· < k),
      deflationTerm S (parallelDeflationVec S top1 vInit ℓ k')

/-- Output $\{\mathbf{v}_{k,L}\}_{k=1}^K$ of parallel deflation after $L$ communication rounds. -/
noncomputable def parallelDeflation {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (L : ℕ) :
    Fin K → EuclideanSpace ℝ (Fin d) :=
  parallelDeflationVec S top1 vInit L

theorem parallelDeflation_def {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (L : ℕ) :
    parallelDeflation S top1 vInit L = parallelDeflationVec S top1 vInit L := by
  rfl

@[simp]
theorem parallelDeflationVec_zero {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    parallelDeflationVec S top1 vInit 0 k = vInit k := by
  rfl

@[simp]
theorem parallelDeflationMatrix_zero {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    parallelDeflationMatrix S top1 vInit k 0 = S := by
  rfl

/-- Step equation for `parallelDeflationMatrix` at round $\ell + 1$. -/
theorem parallelDeflationMatrix_succ {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) (ℓ : ℕ) :
    parallelDeflationMatrix S top1 vInit k (ℓ + 1) =
      S - ∑ k' ∈ Finset.univ.filter (· < k),
        deflationTerm S (parallelDeflationVec S top1 vInit ℓ k') := by
  rfl

/-- Representation of `parallelDeflationMatrix` at any positive round $\ell \ge 1$. -/
theorem parallelDeflationMatrix_of_pos {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    parallelDeflationMatrix S top1 vInit k ℓ =
      S - ∑ k' ∈ Finset.univ.filter (· < k),
        deflationTerm S (parallelDeflationVec S top1 vInit (ℓ - 1) k') := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rfl

@[simp]
theorem parallelDeflationMatrix_worker_zero {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (hK : 0 < K) (ℓ : ℕ) :
    parallelDeflationMatrix S top1 vInit ⟨0, hK⟩ ℓ = S := by
  cases ℓ with
  | zero => rfl
  | succ ℓ =>
    have hempty : Finset.univ.filter (fun k' : Fin K ↦ k' < ⟨0, hK⟩) = ∅ := by
      ext k'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      exact Nat.zero_le k'.1
    simp [parallelDeflationMatrix, hempty]

/-- Before round $k + 1$, worker `k` retains its initialization vector `vInit k`. -/
theorem parallelDeflationVec_of_lt {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) {ℓ : ℕ} (hℓ : ℓ < k.1 + 1) :
    parallelDeflationVec S top1 vInit ℓ k = vInit k := by
  cases ℓ with
  | zero => rfl
  | succ m =>
    have hnot : ¬ k.1 ≤ m := by omega
    simp [parallelDeflationVec, hnot]

/-- For every round $\ell \ge k + 1$, worker `k` updates via `top1` on `parallelDeflationMatrix`. -/
theorem parallelDeflationVec_of_ge {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) {ℓ : ℕ} (hℓ : k.1 + 1 ≤ ℓ) :
    parallelDeflationVec S top1 vInit ℓ k =
      top1 (parallelDeflationMatrix S top1 vInit k ℓ)
        (parallelDeflationVec S top1 vInit (ℓ - 1) k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.succ_pos _) hℓ)
  have hm : k.1 ≤ m := by omega
  simp [parallelDeflationVec, parallelDeflationMatrix, hm]

/-- Every deflated matrix $\mathbf{S}_{k,\ell}$ is real symmetric (`IsHermitian`) when
$\mathbf{S}$ is. -/
theorem isHermitian_parallelDeflationMatrix {d K : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) (ℓ : ℕ) :
    (parallelDeflationMatrix S top1 vInit k ℓ).IsHermitian := by
  cases ℓ with
  | zero => exact hS
  | succ m =>
    rw [parallelDeflationMatrix_succ]
    refine hS.sub ?_
    induction (Finset.univ.filter (· < k)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (isHermitian_deflationTerm S _).add ih

/-- Exact-solver specialization of parallel deflation: if `top1` returns $\mathbf{u}_k^\star$ on
every ideal deflated matrix $\mathbf{S}_k^\star$, then $\mathbf{v}_{k,\ell} = \mathbf{u}_k^\star$
and $\mathbf{S}_{k,\ell} = \mathbf{S}_k^\star$ for all $\ell \ge k + 1$. -/
theorem parallelDeflationVec_eq_uStar_of_exact {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d))
    (hExact : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
      top1 (idealDeflationMatrix S lamStar uStar k.1) x = uStar (Fin.castLE hKd k)) :
    ∀ (k : Fin K) (ℓ : ℕ), k.1 + 1 ≤ ℓ →
      parallelDeflationMatrix S top1 vInit k ℓ = idealDeflationMatrix S lamStar uStar k.1 ∧
        parallelDeflationVec S top1 vInit ℓ k = uStar (Fin.castLE hKd k) := by
  have hstrong :
      ∀ (m : ℕ) (hm : m < K) (ℓ : ℕ), m + 1 ≤ ℓ →
        parallelDeflationMatrix S top1 vInit ⟨m, hm⟩ ℓ = idealDeflationMatrix S lamStar uStar m ∧
          parallelDeflationVec S top1 vInit ℓ ⟨m, hm⟩ = uStar ⟨m, Nat.lt_of_lt_of_le hm hKd⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm ℓ hℓ
      have hℓ_pos : 1 ≤ ℓ := by omega
      have hmat : parallelDeflationMatrix S top1 vInit ⟨m, hm⟩ ℓ =
          idealDeflationMatrix S lamStar uStar m := by
        rw [parallelDeflationMatrix_of_pos S top1 vInit ⟨m, hm⟩ hℓ_pos, idealDeflationMatrix_def]
        congr 1
        refine Finset.sum_bij (fun k' _ ↦ Fin.castLE hKd k')
          (fun k' hk' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj ↦ ⟨⟨j.1, Nat.lt_trans (Finset.mem_filter.mp hj).2 hm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
            Fin.ext rfl⟩) ?_
        intro k' hk'
        have hk'_lt : k'.1 < m := (Finset.mem_filter.mp hk').2
        have hprev : k'.1 + 1 ≤ ℓ - 1 := by omega
        have hv : parallelDeflationVec S top1 vInit (ℓ - 1) k' =
            uStar (Fin.castLE hKd k') :=
          (ih k'.1 hk'_lt k'.2 (ℓ - 1) hprev).2
        rw [hv, deflationTerm_eq_smul_outerProd, rayleighForm_def, hEigen, real_inner_smul_right,
          uStar.inner_eq_one, mul_one]
      refine ⟨hmat, ?_⟩
      rw [parallelDeflationVec_of_ge S top1 vInit ⟨m, hm⟩ hℓ, hmat]
      exact hExact ⟨m, hm⟩ _
  intro k ℓ hℓ
  exact hstrong k.1 k.2 ℓ hℓ

/-! ### Stochastic parallel deflation, communication cost, and EigenGame baselines -/

/-- Matrix-vector product identity for mini-batch deflated covariance matrices:
for $\hat{\mathbf{S}} = \mathbf{Y}^\top \mathbf{Y}$,
$(\hat{\mathbf{S}} - \sum_{k' < k} \bm{\Delta}(\hat{\mathbf{S}}, \mathbf{v}_{k'}))\mathbf{x} =
\mathbf{Y}^\top(\mathbf{Y}\mathbf{x}) - \sum_{k' < k} \|\mathbf{Y}\mathbf{v}_{k'}\|_2^2
\langle \mathbf{v}_{k'}, \mathbf{x} \rangle \mathbf{v}_{k'}$. -/
theorem stochastic_deflation_matvec_eq {n d K : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin
        (empiricalCov Y -
          ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm (empiricalCov Y) (v k'))
        x =
      Matrix.toEuclideanLin (Yᵀ) (Matrix.toEuclideanLin Y x) -
        ∑ k' ∈ Finset.univ.filter (· < k),
          (‖Matrix.toEuclideanLin Y (v k')‖ ^ 2 * ⟪v k', x⟫_ℝ) • v k' := by
  rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  congr 1
  · rw [empiricalCov_def]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  · refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [toEuclideanLin_deflationTerm_apply, rayleighForm_empiricalCov]

/-- Per-round communication cost $\frac{1}{2} K (K - 1) C_{\mathrm{comm}} d$. -/
noncomputable def commCost (K d : ℕ) (cComm : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (K : ℝ) * ((K : ℝ) - 1) * cComm * (d : ℝ)

theorem commCost_def (K d : ℕ) (cComm : ℝ) :
    commCost K d cComm = (1 / 2 : ℝ) * (K : ℝ) * ((K : ℝ) - 1) * cComm * (d : ℝ) := by
  rfl

/-- Inner loop of stochastic parallel deflation with mini-batch matrices `Ybatch`. -/
noncomputable def stochasticLocalLoop {n d K : ℕ}
    (Ybatch : ℕ → Matrix (Fin n) (Fin d) ℝ) (η : ℝ)
    (vPrev : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => vPrev k
  | t + 1 =>
    let x := stochasticLocalLoop Ybatch η vPrev k t
    let Y := Ybatch t
    let g := Matrix.toEuclideanLin (Yᵀ) (Matrix.toEuclideanLin Y x) -
      ∑ k' ∈ Finset.univ.filter (· < k),
        (‖Matrix.toEuclideanLin Y (vPrev k')‖ ^ 2 * ⟪vPrev k', x⟫_ℝ) • vPrev k'
    normalizeVec (x - η • g)

/-- Outer communication rounds of stochastic parallel deflation. -/
noncomputable def stochasticParallelDeflationVec {n d K : ℕ}
    (Ybatch : ℕ → ℕ → Matrix (Fin n) (Fin d) ℝ) (T : ℕ) (η : ℝ)
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin K → EuclideanSpace ℝ (Fin d)
  | 0 => vInit
  | ℓ + 1 => fun k ↦
    let prev := stochasticParallelDeflationVec Ybatch T η vInit ℓ
    if k.1 ≤ ℓ then stochasticLocalLoop (Ybatch ℓ) η prev k T else vInit k

/-- Inner loop of multi-step deterministic `EigenGame-α`. -/
noncomputable def eigenGameAlphaLocalLoop {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (vPrev : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => vPrev k
  | t + 1 =>
    let x := eigenGameAlphaLocalLoop S η vPrev k t
    let g := Matrix.toEuclideanLin S x -
      ∑ k' ∈ Finset.univ.filter (· < k),
        (⟪vPrev k', Matrix.toEuclideanLin S x⟫_ℝ / rayleighForm S (vPrev k')) •
          Matrix.toEuclideanLin S (vPrev k')
    normalizeVec (x - η • g)

/-- Outer communication rounds of multi-step deterministic `EigenGame-α`. -/
noncomputable def eigenGameAlphaVec {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (T : ℕ) (η : ℝ)
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin K → EuclideanSpace ℝ (Fin d)
  | 0 => vInit
  | ℓ + 1 => fun k ↦
    let prev := eigenGameAlphaVec S T η vInit ℓ
    if k.1 ≤ ℓ then eigenGameAlphaLocalLoop S η prev k T else vInit k

/-- Inner loop of multi-step deterministic `EigenGame-μ`. -/
noncomputable def eigenGameMuLocalLoop {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (vPrev : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => vPrev k
  | t + 1 =>
    let x := eigenGameMuLocalLoop S η vPrev k t
    let g := Matrix.toEuclideanLin S x -
      ∑ k' ∈ Finset.univ.filter (· < k),
        ⟪vPrev k', Matrix.toEuclideanLin S x⟫_ℝ • vPrev k'
    normalizeVec (x - η • g)

/-- Outer communication rounds of multi-step deterministic `EigenGame-μ`. -/
noncomputable def eigenGameMuVec {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (T : ℕ) (η : ℝ)
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin K → EuclideanSpace ℝ (Fin d)
  | 0 => vInit
  | ℓ + 1 => fun k ↦
    let prev := eigenGameMuVec S T η vInit ℓ
    if k.1 ≤ ℓ then eigenGameMuLocalLoop S η prev k T else vInit k

/-! ### Evaluation metrics -/

/-- Sign-invariant root-mean-square eigenvector recovery error
$\left(\frac{1}{K}\sum_{k=1}^K \min\{\|\mathbf{u}_k^\star - \mathbf{v}_k\|_2^2,
\|\mathbf{u}_k^\star + \mathbf{v}_k\|_2^2\}\right)^{1/2}$. -/
noncomputable def subspaceRecoveryError {d K : ℕ}
    (uStar v : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt ((1 / (K : ℝ)) * ∑ k : Fin K, min (‖uStar k - v k‖ ^ 2) (‖uStar k + v k‖ ^ 2))

theorem subspaceRecoveryError_def {d K : ℕ}
    (uStar v : Fin K → EuclideanSpace ℝ (Fin d)) :
    subspaceRecoveryError uStar v =
      Real.sqrt ((1 / (K : ℝ)) * ∑ k : Fin K, min (‖uStar k - v k‖ ^ 2) (‖uStar k + v k‖ ^ 2)) := by
  rfl

/-- Discounted Rayleigh quality metric
$\sum_{k=1}^K \frac{1}{k} \mathbf{v}_k^\top \mathbf{S} \mathbf{v}_k$. -/
noncomputable def discountedRayleighMetric {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, (1 / (k.1 + 1 : ℝ)) * rayleighForm S (v k)

theorem discountedRayleighMetric_def {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    discountedRayleighMetric S v = ∑ k : Fin K, (1 / (k.1 + 1 : ℝ)) * rayleighForm S (v k) := by
  rfl

/-- Sample-average reformulation of `discountedRayleighMetric` for normalized empirical
covariance $\frac{1}{n} \bar{\mathbf{Y}}^\top \bar{\mathbf{Y}}$. -/
theorem discountedRayleighMetric_sample_eq {n d K : ℕ} (Ybar : Matrix (Fin n) (Fin d) ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    discountedRayleighMetric ((1 / (n : ℝ)) • empiricalCov Ybar) v =
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k : Fin K,
        ((Matrix.toEuclideanLin Ybar (v k)).ofLp i) ^ 2 / (k.1 + 1 : ℝ) := by
  rw [discountedRayleighMetric_def]
  trans ∑ k : Fin K,
      (1 / (n : ℝ)) * ((1 / (k.1 + 1 : ℝ)) * ‖Matrix.toEuclideanLin Ybar (v k)‖ ^ 2)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rayleighForm_def, map_smul, LinearMap.smul_apply, real_inner_smul_right,
      ← rayleighForm_def, rayleighForm_empiricalCov]
    ring
  · rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, one_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-! ### Game-theoretic utilities and unit-sphere domain -/

/-- EigenGame utility $\mathcal{U}_k(\mathbf{v}_k \mid \{\mathbf{v}_{k'}\}_{k' < k}) =
\mathbf{v}_k^\top \mathbf{S} \mathbf{v}_k - \sum_{k' < k}
\langle \mathbf{v}_{k'}, \mathbf{S}\mathbf{v}_k \rangle^2 /
(\mathbf{v}_{k'}^\top \mathbf{S} \mathbf{v}_{k'})$. -/
noncomputable def eigenGameUtility {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin K)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  rayleighForm S (v k) -
    ∑ k' ∈ Finset.univ.filter (· < k),
      ⟪v k', Matrix.toEuclideanLin S (v k)⟫_ℝ ^ 2 / rayleighForm S (v k')

theorem eigenGameUtility_def {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin K)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    eigenGameUtility S k v =
      rayleighForm S (v k) -
        ∑ k' ∈ Finset.univ.filter (· < k),
          ⟪v k', Matrix.toEuclideanLin S (v k)⟫_ℝ ^ 2 / rayleighForm S (v k') := by
  rfl

/-- Parallel-deflation utility $\mathcal{V}_k(\mathbf{v}_k \mid \{\mathbf{v}_{k'}\}_{k' < k}) =
\mathbf{v}_k^\top \left(\mathbf{S} - \sum_{k' < k}
\bm{\Delta}(\mathbf{S}, \mathbf{v}_{k'})\right)\mathbf{v}_k$. -/
noncomputable def deflationUtility {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin K)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  rayleighForm (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) (v k)

theorem deflationUtility_def {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin K)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    deflationUtility S k v =
      rayleighForm (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) (v k) := by
  rfl

/-- Scalar expansion of `deflationUtility`:
$\mathcal{V}_k(\mathbf{v}_k \mid \{\mathbf{v}_{k'}\}_{k' < k}) =
\mathbf{v}_k^\top \mathbf{S} \mathbf{v}_k - \sum_{k' < k}
(\mathbf{v}_{k'}^\top \mathbf{S} \mathbf{v}_{k'})
\langle \mathbf{v}_{k'}, \mathbf{v}_k \rangle^2$. -/
theorem deflationUtility_eq_sub_sum {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin K)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    deflationUtility S k v =
      rayleighForm S (v k) -
        ∑ k' ∈ Finset.univ.filter (· < k),
          rayleighForm S (v k') * ⟪v k', v k⟫_ℝ ^ 2 := by
  rw [deflationUtility_def, rayleighForm_def, map_sub, LinearMap.sub_apply, inner_sub_right,
    ← rayleighForm_def, map_sum, LinearMap.coe_sum, Finset.sum_apply, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [toEuclideanLin_deflationTerm_apply, real_inner_smul_right, real_inner_comm (v k) (v k')]
  ring

/-- Unit-sphere strategy sets $S_k = \{\mathbf{v} \in \mathbb{R}^d : \|\mathbf{v}\|_2 = 1\}$ for
the $K$-player PCA deflation game. -/
noncomputable def unitSphereGameDomain (d K : ℕ) : Fin K → Set (EuclideanSpace ℝ (Fin d)) :=
  fun _ ↦ Metric.sphere 0 1

@[simp]
theorem mem_unitSphereGameDomain_iff {d K : ℕ} (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ unitSphereGameDomain d K k ↔ ‖x‖ = 1 := by
  simp [unitSphereGameDomain]

/-! ### Contractive local solver, $\hat{W}$, worker rates, and starting schedule -/

/-- Predicate that $\mathbf{u}$ is a unit eigenvector of $\mathbf{M}$ corresponding to its largest
algebraic eigenvalue $\lambda_{\max}(\mathbf{M})$. -/
def IsLeadingUnitEigenvector {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖u‖ = 1 ∧ ∃ μ : ℝ, Matrix.toEuclideanLin M u = μ • u ∧
    ∀ x : EuclideanSpace ℝ (Fin d), rayleighForm M x ≤ μ * ‖x‖ ^ 2

theorem isLeadingUnitEigenvector_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    IsLeadingUnitEigenvector M u =
      (‖u‖ = 1 ∧ ∃ μ : ℝ, Matrix.toEuclideanLin M u = μ • u ∧
        ∀ x : EuclideanSpace ℝ (Fin d), rayleighForm M x ≤ μ * ‖x‖ ^ 2) := by
  rfl

/-- Canonical hemisphere sign-orientation condition fixing the $\pm 1$ sign ambiguity of unit
eigenvectors relative to an orthonormal reference basis `uStar`: whenever `uTop M` makes acute
angle strictly less than $\pi / 4$ with $\pm \mathbf{u}_j^\star$, it lies in the positive
hemisphere $\langle \mathbf{u}_j^\star, \mathrm{uTop}\,\mathbf{M} \rangle \ge 0$. -/
def IsHemisphereAligned {d : ℕ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (uTop : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsHermitian →
    ∀ j : Fin d, 1 < Real.sqrt 2 * |⟪uStar j, uTop M⟫_ℝ| → 0 ≤ ⟪uStar j, uTop M⟫_ℝ

theorem isHemisphereAligned_def {d : ℕ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (uTop : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d)) :
    IsHemisphereAligned uStar uTop =
      (∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsHermitian →
        ∀ j : Fin d, 1 < Real.sqrt 2 * |⟪uStar j, uTop M⟫_ℝ| → 0 ≤ ⟪uStar j, uTop M⟫_ℝ) := by
  rfl

/-- Contractive local leading-eigenvector solver hypothesis: for every real symmetric matrix
`M`, `top1 M` maps unit vectors to unit vectors and contracts toward a unit leading algebraic
eigenvector `uTop M` with contraction factor `F M ∈ (0, 1)`. -/
def IsContractiveTop1Solver {d : ℕ}
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (uTop : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d))
    (F : Matrix (Fin d) (Fin d) ℝ → ℝ) : Prop :=
  ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsHermitian →
    IsLeadingUnitEigenvector M (uTop M) ∧
      F M ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ‖top1 M x‖ = 1) ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin d), ‖top1 M x₀ - uTop M‖ ≤ F M * ‖x₀ - uTop M‖

theorem isContractiveTop1Solver_def {d : ℕ}
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (uTop : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d))
    (F : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    IsContractiveTop1Solver top1 uTop F =
      (∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsHermitian →
        IsLeadingUnitEigenvector M (uTop M) ∧
          F M ∈ Set.Ioo (0 : ℝ) 1 ∧
          (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ‖top1 M x‖ = 1) ∧
          ∀ x₀ : EuclideanSpace ℝ (Fin d), ‖top1 M x₀ - uTop M‖ ≤ F M * ‖x₀ - uTop M‖) := by
  rfl

/-- Modified lower Lambert-$W$ function $\hat{W}(a)$: equals $-W_{-1}(-a)$ for $a \in (0, e^{-1})$
and $1$ otherwise. -/
noncomputable def hatW (a : ℝ) : ℝ :=
  if a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) then -Real.lambertWLower (-a) else 1

theorem hatW_def (a : ℝ) :
    hatW a = if a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) then -Real.lambertWLower (-a) else 1 := by
  rfl

@[simp]
theorem hatW_of_mem_Ioo {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    hatW a = -Real.lambertWLower (-a) := by
  simp [hatW, ha]

@[simp]
theorem hatW_of_ge {a : ℝ} (ha : Real.exp (-1) ≤ a) : hatW a = 1 := by
  have hnot : a ∉ Set.Ioo (0 : ℝ) (Real.exp (-1)) := fun h ↦ not_lt_of_ge ha h.2
  simp [hatW, hnot]

/-- Natural-indexed worker convergence-rate recursion:
$m_0 = \mathcal{F}_0$ and
$m_{j+1} = \max\{\mathcal{F}_{j+1}, \frac{1}{j+2} + \frac{j+1}{j+2} m_j\}$. -/
noncomputable def convRateNat (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => F 0
  | j + 1 => max (F (j + 1)) (1 / (j + 2 : ℝ) + ((j + 1 : ℝ) / (j + 2 : ℝ)) * convRateNat F j)

@[simp]
theorem convRateNat_zero (F : ℕ → ℝ) : convRateNat F 0 = F 0 := by
  rfl

@[simp]
theorem convRateNat_succ (F : ℕ → ℝ) (j : ℕ) :
    convRateNat F (j + 1) =
      max (F (j + 1)) (1 / (j + 2 : ℝ) + ((j + 1 : ℝ) / (j + 2 : ℝ)) * convRateNat F j) := by
  rfl

/-- Worker convergence-rate sequence $\{m_k\}_{k=1}^K$ indexed by `Fin K`. -/
noncomputable def convRate {K : ℕ} (F : Fin K → ℝ) (k : Fin K) : ℝ :=
  convRateNat (fun i ↦ if h : i < K then F ⟨i, h⟩ else 0) k.1

theorem convRate_def {K : ℕ} (F : Fin K → ℝ) (k : Fin K) :
    convRate F k = convRateNat (fun i ↦ if h : i < K then F ⟨i, h⟩ else 0) k.1 := by
  rfl

@[simp]
theorem convRate_zero {K : ℕ} (F : Fin K → ℝ) (hK : 0 < K) :
    convRate F ⟨0, hK⟩ = F ⟨0, hK⟩ := by
  simp [convRate, hK]

/-- Step equation for `convRate` on workers $j + 1 < K$. -/
theorem convRate_succ {K : ℕ} (F : Fin K → ℝ) {j : ℕ} (hj : j + 1 < K) :
    convRate F ⟨j + 1, hj⟩ =
      max (F ⟨j + 1, hj⟩)
        (1 / (j + 2 : ℝ) +
          ((j + 1 : ℝ) / (j + 2 : ℝ)) * convRate F ⟨j, Nat.lt_of_succ_lt hj⟩) := by
  simp [convRate, hj]

/-- Infinite-horizon supremum contraction factor
$\mathcal{F}_k = \sup_{\ell \ge k + 1} \mathcal{F}(\mathbf{S}_{k,\ell})$ along parallel
deflation. -/
noncomputable def workerContractionSup {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d))
    (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (k : Fin K) : ℝ :=
  sSup ((fun ℓ : ℕ ↦ F (parallelDeflationMatrix S top1 vInit k ℓ)) '' Set.Ici (k.1 + 1))

theorem workerContractionSup_def {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d))
    (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (k : Fin K) :
    workerContractionSup S top1 vInit F k =
      sSup ((fun ℓ : ℕ ↦ F (parallelDeflationMatrix S top1 vInit k ℓ)) '' Set.Ici (k.1 + 1)) := by
  rfl

/-- Finite-horizon maximum contraction factor
$\mathcal{F}_{k,L} = \max_{k + 1 \le \ell \le \max(k + 1, L)} \mathcal{F}(\mathbf{S}_{k,\ell})$
over $L$ communication rounds. -/
noncomputable def workerContractionMax {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d))
    (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (L : ℕ) (k : Fin K) : ℝ :=
  (Finset.Icc (k.1 + 1) (max (k.1 + 1) L)).sup'
    (Finset.nonempty_Icc.mpr (le_max_left _ _))
    (fun ℓ ↦ F (parallelDeflationMatrix S top1 vInit k ℓ))

theorem workerContractionMax_def {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d))
    (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (L : ℕ) (k : Fin K) :
    workerContractionMax S top1 vInit F L k =
      (Finset.Icc (k.1 + 1) (max (k.1 + 1) L)).sup'
        (Finset.nonempty_Icc.mpr (le_max_left _ _))
        (fun ℓ ↦ F (parallelDeflationMatrix S top1 vInit k ℓ)) := by
  rfl

/-- Starting-round delay condition on $\{s_k\}_{k=1}^K$: $s_1 = 1$, and for every
$k \in \{1, \dots, K - 1\}$ and $k' \in \{1, \dots, k\}$,
$s_{k+1} \ge \max\{\frac{\hat{W}(m_k \log(1/m_k))}{\log(1/m_k)}, \frac{k m_k + 1}{1 - m_k}\} +
\frac{\hat{W}(\frac{\lambda_{k+1}^\star - \lambda_{k+2}^\star}{12 k \lambda_{k'}^\star}
(\log(1/m_k))^2)}{\log(1/m_{k'})} + s_{k'}$. -/
def IsValidStartSchedule {d K : ℕ} (lamStar : Fin d → ℝ) (m : Fin K → ℝ)
    (s : Fin K → ℕ) : Prop :=
  (∀ hK : 0 < K, s ⟨0, hK⟩ = 1) ∧
    ∀ (k k' : Fin K) (hk1 : k.1 + 1 < K), k' ≤ k →
      max (hatW (m k * Real.log (1 / m k)) / Real.log (1 / m k))
          (((k.1 + 1 : ℝ) * m k + 1) / (1 - m k)) +
        hatW ((extEigenvalue lamStar (k.1 + 1) - extEigenvalue lamStar (k.1 + 2)) /
            (12 * (k.1 + 1 : ℝ) * extEigenvalue lamStar k'.1) * (Real.log (1 / m k)) ^ 2) /
          Real.log (1 / m k') +
        (s k' : ℝ) ≤ (s ⟨k.1 + 1, hk1⟩ : ℝ)

theorem isValidStartSchedule_def {d K : ℕ} (lamStar : Fin d → ℝ) (m : Fin K → ℝ)
    (s : Fin K → ℕ) :
    IsValidStartSchedule lamStar m s =
      ((∀ hK : 0 < K, s ⟨0, hK⟩ = 1) ∧
        ∀ (k k' : Fin K) (hk1 : k.1 + 1 < K), k' ≤ k →
          max (hatW (m k * Real.log (1 / m k)) / Real.log (1 / m k))
              (((k.1 + 1 : ℝ) * m k + 1) / (1 - m k)) +
            hatW ((extEigenvalue lamStar (k.1 + 1) - extEigenvalue lamStar (k.1 + 2)) /
                (12 * (k.1 + 1 : ℝ) * extEigenvalue lamStar k'.1) * (Real.log (1 / m k)) ^ 2) /
              Real.log (1 / m k') +
            (s k' : ℝ) ≤ (s ⟨k.1 + 1, hk1⟩ : ℝ)) := by
  rfl

end Papers.arxiv_2502_17615
