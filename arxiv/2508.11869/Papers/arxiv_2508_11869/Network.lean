module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxin Xiong, Xi Gao, Linxin Yang, Jiang
   Xue, Xiaodong Luo, Akang Wang, "Solving Quadratic Programs via Deep Unrolled Douglas-Rachford
   Splitting", arXiv:2508.11869v1, https://arxiv.org/abs/2508.11869. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11869.Algorithms
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# DR-GD Net Architecture, Multi-Step Unrolling, and Emulation

Sections 4.2–4.3 and Appendix D of Xiong et al., *Solving Quadratic Programs via Deep Unrolled
Douglas-Rachford Splitting* (`arXiv:2508.11869v1`): `alg:network`, `fig:layer`, `eq:loss`, and
`alg:network_multistep`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2508_11869

section DRGDNet

/-- Learnable parameters of a single DR-GD Net layer (`alg:network`, `main.tex:353-356`). -/
@[ext] structure DRGDLayerParams (n m dIn dOut : ℕ) where
  /-- Channel-mixing weight $U_{\tilde{u}}^\ell$ (`dIn × dOut`). -/
  uTildeWeight : Matrix (Fin dIn) (Fin dOut) ℝ
  /-- Channel-mixing weight $U_w^\ell$ (`dIn × dOut`). -/
  uWWeight : Matrix (Fin dIn) (Fin dOut) ℝ
  /-- Step-size gate weight $U_\eta^\ell$ (`dIn × dOut`). -/
  uEtaWeight : Matrix (Fin dIn) (Fin dOut) ℝ
  /-- Step-size gate bias $b_\eta^\ell \in \mathbb{R}^{(n+m) \times d_{\mathrm{out}}}$. -/
  bEta : Matrix (Fin n ⊕ Fin m) (Fin dOut) ℝ
  /-- Projection weight $V_{\tilde{u}}^\ell$ (`dOut × dOut`). -/
  vUTildeWeight : Matrix (Fin dOut) (Fin dOut) ℝ
  /-- Projection weight $V_w^\ell$ (`dIn × dOut`). -/
  vWWeight : Matrix (Fin dIn) (Fin dOut) ℝ
  /-- Shadow-update weight $W_w^\ell$ (`dIn × dOut`). -/
  wWWeight : Matrix (Fin dIn) (Fin dOut) ℝ
  /-- Shadow-update weight $W_u^\ell$ (`dOut × dOut`). -/
  wUWeight : Matrix (Fin dOut) (Fin dOut) ℝ
  /-- Shadow-update weight $W_{\tilde{u}}^\ell$ (`dOut × dOut`). -/
  wUTildeWeight : Matrix (Fin dOut) (Fin dOut) ℝ
  /-- Layer prior step size $\eta^\ell \in \mathbb{R}$. -/
  etaPrior : ℝ

attribute [nolint defsWithUnderscore] DRGDLayerParams.uTildeWeight DRGDLayerParams.uWWeight
  DRGDLayerParams.uEtaWeight DRGDLayerParams.bEta DRGDLayerParams.vUTildeWeight
  DRGDLayerParams.vWWeight DRGDLayerParams.wWWeight DRGDLayerParams.wUWeight
  DRGDLayerParams.wUTildeWeight DRGDLayerParams.etaPrior

/-- Matrix state $(\tilde{\mathbf{u}}^\ell, \mathbf{u}^\ell, \mathbf{w}^\ell)$ in
$(\mathbb{R}^{(n+m) \times d})^3$ of DR-GD Net (`main.tex:352`). -/
@[ext] structure DRGDNetState (n m d : ℕ) where
  /-- Matrix intermediate iterate $\tilde{\mathbf{u}}^\ell$. -/
  uTilde : Matrix (Fin n ⊕ Fin m) (Fin d) ℝ
  /-- Matrix projected iterate $\mathbf{u}^\ell$. -/
  u : Matrix (Fin n ⊕ Fin m) (Fin d) ℝ
  /-- Matrix shadow iterate $\mathbf{w}^\ell$. -/
  w : Matrix (Fin n ⊕ Fin m) (Fin d) ℝ

attribute [nolint defsWithUnderscore] DRGDNetState.uTilde DRGDNetState.u DRGDNetState.w

/-- Rank-one broadcast $q \cdot \mathbf{1}^d \in \mathbb{R}^{(n+m) \times d}$ (`main.tex:351`). -/
@[expose, nolint defsWithUnderscore] def broadcastVec {n m : ℕ}
    (q : EuclideanSpace ℝ (Fin n ⊕ Fin m)) (d : ℕ) :
    Matrix (Fin n ⊕ Fin m) (Fin d) ℝ :=
  Matrix.of fun idx _ ↦ q idx

/-- Column-wise projection $\Pi_{\mathcal{C}}$ on $\mathbb{R}^{(n+m) \times d}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def matrixProjKktCone {n m d : ℕ}
    (X : Matrix (Fin n ⊕ Fin m) (Fin d) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin d) ℝ :=
  Matrix.of fun idx col ↦ projKktCone (WithLp.toLp 2 (fun idx' ↦ X idx' col)) idx

/-- Initial state of Algorithm 3 (`alg:network`, line 2 of `main.tex:335`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdNetInit {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (d0 : ℕ) : DRGDNetState n m d0 where
  uTilde := 0
  u := matrixProjKktCone (-broadcastVec (kktVec c b) d0)
  w := broadcastVec (kktVec c b) d0 + matrixProjKktCone (-broadcastVec (kktVec c b) d0)

/-- Pre-iteration equivalence (`main.tex:363`): each column of `drgdNetInit` equals the state
obtained from $\tilde{u}^{-1} = 0, w^{-1} = q$. -/
theorem drgdNetInit_col_eq_preIteration {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (d0 : ℕ) (col : Fin d0) :
    let q := kktVec c b
    let u0 := projKktCone (2 • (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m)) - q)
    let w0 := q + (u0 - 0)
    (WithLp.toLp 2 (fun idx ↦ (drgdNetInit c b d0).uTilde idx col) = 0) ∧
      (WithLp.toLp 2 (fun idx ↦ (drgdNetInit c b d0).u idx col) = u0) ∧
      (WithLp.toLp 2 (fun idx ↦ (drgdNetInit c b d0).w idx col) = w0) := by
  have hcol_eq : (WithLp.toLp 2 fun idx' ↦ (-broadcastVec (kktVec c b) d0) idx' col) =
      2 • (0 : EuclideanSpace ℝ (Fin n ⊕ Fin m)) - kktVec c b := by
    ext idx'; simp [broadcastVec]
  refine ⟨?_, ?_, ?_⟩
  · ext idx; rfl
  · ext idx; simp only [drgdNetInit, matrixProjKktCone, Matrix.of_apply]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ projKktCone v idx) hcol_eq
  · ext idx
    simp only [drgdNetInit, matrixProjKktCone, Matrix.add_apply, Matrix.of_apply,
      PiLp.add_apply, sub_zero]
    rw [congrArg (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ projKktCone v idx) hcol_eq]; rfl

/-- Matrix gradient block $\mathbf{g}^\ell$ (`alg:network`, line 5 of `main.tex:338`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdNetGradient {n m dIn dOut : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (p : DRGDLayerParams n m dIn dOut) (st : DRGDNetState n m dIn) :
    Matrix (Fin n ⊕ Fin m) (Fin dOut) ℝ :=
  let M := kktMatrix P A
  let vTilde := st.uTilde * p.uTildeWeight
  (1 + M)ᵀ * ((1 + M) * vTilde - (st.w * p.uWWeight - broadcastVec (kktVec c b) dOut))

/-- Exact equivalence between Algorithm 3 line 5 (`main.tex:338`) and Figure 1
(`figures/dr_gd_net2.pdf`). -/
theorem drgdNetGradient_eq_fig1 {n m dIn dOut : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (p : DRGDLayerParams n m dIn dOut) (st : DRGDNetState n m dIn) :
    let M := kktMatrix P A
    let vTilde := st.uTilde * p.uTildeWeight
    let qMat := broadcastVec (kktVec c b) dOut
    drgdNetGradient P A c b p st =
      ((1 + Mᵀ) * (1 + M)) * vTilde - (1 + Mᵀ) * (st.w * p.uWWeight) -
        (-((1 + Mᵀ) * qMat)) := by
  dsimp only [drgdNetGradient]
  have htr : (1 + kktMatrix P A)ᵀ = 1 + (kktMatrix P A)ᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_one]
  rw [htr, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_assoc]; abel

/-- Entrywise Hadamard product $X \odot Y$ of two matrices of the same shape. -/
@[expose, nolint defsWithUnderscore]
def hadamardMul {α β : Type*} (X Y : Matrix α β ℝ) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ X i j * Y i j

/-- Single layer of DR-GD Net (`alg:network`, lines 4–8 of `main.tex:337-342`, `fig:layer`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdNetLayer {n m dIn dOut : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (p : DRGDLayerParams n m dIn dOut) (st : DRGDNetState n m dIn) :
    DRGDNetState n m dOut :=
  let vTilde := st.uTilde * p.uTildeWeight
  let g := drgdNetGradient P A c b p st
  let gate := Matrix.of fun idx col ↦
    p.etaPrior * Real.sigmoid ((st.w * p.uEtaWeight + p.bEta) idx col)
  let uTilde' := vTilde - hadamardMul gate g
  let u' := matrixProjKktCone ((2 : ℝ) • (uTilde' * p.vUTildeWeight) - st.w * p.vWWeight)
  let w' := st.w * p.wWWeight + (u' * p.wUWeight - uTilde' * p.wUTildeWeight)
  ⟨uTilde', u', w'⟩

/-- Full parameter specification $\Theta = \{\{\theta^\ell\}_{\ell=0}^{L-1}, P_u^L\}$ of an
$L$-layer DR-GD Net with arbitrary layerwise channel widths $d^\ell$ (`main.tex:353-357`). -/
structure DRGDNetArch (n m L : ℕ) where
  /-- Embedding dimension $d^\ell$ at each layer $\ell$. -/
  d : ℕ → ℕ
  /-- Parameters $\theta^\ell$ mapping width $d^\ell$ to $d^{\ell+1}$ at layer $\ell$. -/
  params : (l : ℕ) → DRGDLayerParams n m (d l) (d (l + 1))
  /-- Final output linear projection $P_u^L \in \mathbb{R}^{d^L \times 1}$. -/
  pOut : Matrix (Fin (d L)) (Fin 1) ℝ

attribute [nolint defsWithUnderscore] DRGDNetArch.d DRGDNetArch.params DRGDNetArch.pOut

/-- State at layer `l` produced by running DR-GD Net (`alg:network`, lines 2–9). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdNetRunArch {n m L : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (arch : DRGDNetArch n m L) : (l : ℕ) → DRGDNetState n m (arch.d l)
  | 0 => drgdNetInit c b (arch.d 0)
  | l + 1 => drgdNetLayer P A c b (arch.params l) (drgdNetRunArch P A c b arch l)

@[simp] theorem drgdNetRunArch_zero {n m L : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (arch : DRGDNetArch n m L) :
    drgdNetRunArch P A c b arch 0 = drgdNetInit c b (arch.d 0) := rfl

@[simp] theorem drgdNetRunArch_succ {n m L : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (arch : DRGDNetArch n m L) (l : ℕ) :
    drgdNetRunArch P A c b arch (l + 1) =
      drgdNetLayer P A c b (arch.params l) (drgdNetRunArch P A c b arch l) := rfl

/-- Forward output $u \coloneqq \mathbf{u}^L P_u^L \in \mathbb{R}^{(n+m) \times 1}$ of
Algorithm 3 (`alg:network`, line 10 of `main.tex:344`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdNetForward {n m L : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (arch : DRGDNetArch n m L) : Matrix (Fin n ⊕ Fin m) (Fin 1) ℝ :=
  (drgdNetRunArch P A c b arch L).u * arch.pOut

/-- Inner gradient-descent loop used in Algorithm 4 (`alg:network_multistep`, lines 5–9 of
`main.tex:1121-1125`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdNetInnerGD {n m dIn dOut : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (p : DRGDLayerParams n m dIn dOut) (w0 : Matrix (Fin n ⊕ Fin m) (Fin dIn) ℝ)
    (uTildeCur : Matrix (Fin n ⊕ Fin m) (Fin dIn) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin dOut) ℝ :=
  let M := kktMatrix P A
  let wPrime := w0 * p.uWWeight - broadcastVec (kktVec c b) dOut
  let vTilde := uTildeCur * p.uTildeWeight
  let g := (1 + M)ᵀ * ((1 + M) * vTilde - wPrime)
  let gate := Matrix.of fun idx col ↦
    p.etaPrior * Real.sigmoid ((w0 * p.uEtaWeight + p.bEta) idx col)
  vTilde - hadamardMul gate g

/-- Multi-gradient-step layer of Algorithm 4 (`alg:network_multistep`, lines 4–12 of
`main.tex:1120-1128`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdNetMultiStepLayer {n m d : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (unrollSteps : ℕ) (p : DRGDLayerParams n m d d) (st : DRGDNetState n m d) :
    DRGDNetState n m d :=
  let uTilde' := (drgdNetInnerGD P A c b p st.w)^[unrollSteps] st.uTilde
  let u' := matrixProjKktCone ((2 : ℝ) • (uTilde' * p.vUTildeWeight) - st.w * p.vWWeight)
  let w' := st.w * p.wWWeight + (u' * p.wUWeight - uTilde' * p.wUTildeWeight)
  ⟨uTilde', u', w'⟩

/-- When `unrollSteps = 1`, Algorithm 4 (`alg:network_multistep`) reduces identically to
Algorithm 3 (`alg:network`). -/
theorem drgdNetMultiStepLayer_one_eq_drgdNetLayer {n m d : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (p : DRGDLayerParams n m d d) (st : DRGDNetState n m d) :
    drgdNetMultiStepLayer P A c b 1 p st = drgdNetLayer P A c b p st := rfl

/-- Parameter instantiation of DR-GD Net (`main.tex:365-366`) with width $d^\ell = 1$,
identity channel weights, zero gate weights/biases, and $\eta^\ell = 2\eta_k$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def drgdNetEmulationParams (n m : ℕ) (etaStep : ℝ) :
    DRGDLayerParams n m 1 1 where
  uTildeWeight := 1
  uWWeight := 1
  uEtaWeight := 0
  bEta := 0
  vUTildeWeight := 1
  vWWeight := 1
  wWWeight := 1
  wUWeight := 1
  wUTildeWeight := 1
  etaPrior := 2 * etaStep

/-- Embed a vector $v \in \mathbb{R}^{n+m}$ as a $(n+m) \times 1$ column matrix. -/
@[expose, nolint defsWithUnderscore]
def vecToColMatrix {n m : ℕ} (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    Matrix (Fin n ⊕ Fin m) (Fin 1) ℝ :=
  Matrix.of fun idx _ ↦ v idx

/-- Extract the column of a $(n+m) \times 1$ matrix as a vector in $\mathbb{R}^{n+m}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def colMatrixToVec {n m : ℕ}
    (X : Matrix (Fin n ⊕ Fin m) (Fin 1) ℝ) : EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  WithLp.toLp 2 (fun idx ↦ X idx 0)

private lemma colMatrixToVec_vecToColMatrix {n m : ℕ}
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    colMatrixToVec (vecToColMatrix v) = v := by ext idx; rfl

private lemma broadcastVec_one_eq_vecToColMatrix {n m : ℕ}
    (q : EuclideanSpace ℝ (Fin n ⊕ Fin m)) : broadcastVec q 1 = vecToColMatrix q := rfl

private lemma vecToColMatrix_add {n m : ℕ} (u v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    vecToColMatrix u + vecToColMatrix v = vecToColMatrix (u + v) := by ext idx col; rfl

private lemma vecToColMatrix_sub {n m : ℕ} (u v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    vecToColMatrix u - vecToColMatrix v = vecToColMatrix (u - v) := by ext idx col; rfl

private lemma vecToColMatrix_smul {n m : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    a • vecToColMatrix v = vecToColMatrix (a • v) := by ext idx col; rfl

private lemma matrixProjKktCone_vecToColMatrix {n m : ℕ}
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    matrixProjKktCone (vecToColMatrix v) = vecToColMatrix (projKktCone v) := by
  ext idx col; fin_cases col; rfl

private lemma mat_mul_vecToColMatrix {n m : ℕ}
    (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    M * vecToColMatrix v = vecToColMatrix (Matrix.toEuclideanLin M v) := by
  ext idx col; fin_cases col
  simp [Matrix.mul_apply, vecToColMatrix, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma idAddKktMatrix_mul_vecToColMatrix {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    (1 + kktMatrix P A) * vecToColMatrix v = vecToColMatrix (idAddKktLinOp P A v) := by
  rw [mat_mul_vecToColMatrix]; congr 1; ext idx
  simp [kktLinOp_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Single-layer emulation (`main.tex:365`): under `drgdNetEmulationParams`, one layer of
DR-GD Net (`alg:network`) reproduces `drgdStep` (`alg:replaced`) exactly. -/
theorem drgdNetLayer_emulates_drgdStep {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (etaStep : ℝ) (st : DRGDState n m) :
    let netSt : DRGDNetState n m 1 :=
      ⟨vecToColMatrix st.uTilde, vecToColMatrix st.u, vecToColMatrix st.w⟩
    let netSt' := drgdNetLayer P A c b (drgdNetEmulationParams n m etaStep) netSt
    let stepSt := drgdStep P A c b etaStep st
    colMatrixToVec netSt'.uTilde = stepSt.uTilde ∧
      colMatrixToVec netSt'.u = stepSt.u ∧
      colMatrixToVec netSt'.w = stepSt.w := by
  have hg : drgdNetGradient P A c b (drgdNetEmulationParams n m etaStep)
      ⟨vecToColMatrix st.uTilde, vecToColMatrix st.u, vecToColMatrix st.w⟩ =
      vecToColMatrix (leastSquaresGrad P A c b st.w st.uTilde) := by
    simp only [drgdNetGradient, drgdNetEmulationParams, Matrix.mul_one,
      broadcastVec_one_eq_vecToColMatrix, idAddKktMatrix_mul_vecToColMatrix,
      vecToColMatrix_sub]
    have htr : (1 + kktMatrix P A)ᵀ = 1 + (kktMatrix P A)ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_one]
    rw [htr, mat_mul_vecToColMatrix]; rfl
  have huT_mat : (drgdNetLayer P A c b (drgdNetEmulationParams n m etaStep)
      ⟨vecToColMatrix st.uTilde, vecToColMatrix st.u, vecToColMatrix st.w⟩).uTilde =
      vecToColMatrix (drgdStep P A c b etaStep st).uTilde := by
    dsimp only [drgdNetLayer]; rw [hg]
    simp only [drgdNetEmulationParams, Matrix.mul_one, Matrix.mul_zero, add_zero, hadamardMul]
    ext idx col; fin_cases col
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply, Real.sigmoid_zero,
      drgdStep_uTilde, vecToColMatrix, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hu_mat : (drgdNetLayer P A c b (drgdNetEmulationParams n m etaStep)
      ⟨vecToColMatrix st.uTilde, vecToColMatrix st.u, vecToColMatrix st.w⟩).u =
      vecToColMatrix (drgdStep P A c b etaStep st).u := by
    change matrixProjKktCone
        ((2 : ℝ) • ((drgdNetLayer P A c b (drgdNetEmulationParams n m etaStep)
          ⟨vecToColMatrix st.uTilde, vecToColMatrix st.u, vecToColMatrix st.w⟩).uTilde *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
          vecToColMatrix st.w * (1 : Matrix (Fin 1) (Fin 1) ℝ)) = _
    rw [huT_mat, Matrix.mul_one, Matrix.mul_one, vecToColMatrix_smul,
      vecToColMatrix_sub, matrixProjKktCone_vecToColMatrix, drgdStep_u, drgdStep_uTilde]
    simp only [two_smul]
  have hw_mat : (drgdNetLayer P A c b (drgdNetEmulationParams n m etaStep)
      ⟨vecToColMatrix st.uTilde, vecToColMatrix st.u, vecToColMatrix st.w⟩).w =
      vecToColMatrix (drgdStep P A c b etaStep st).w := by
    change vecToColMatrix st.w * (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        ((drgdNetLayer P A c b (drgdNetEmulationParams n m etaStep)
          ⟨vecToColMatrix st.uTilde, vecToColMatrix st.u, vecToColMatrix st.w⟩).u *
          (1 : Matrix (Fin 1) (Fin 1) ℝ) -
         (drgdNetLayer P A c b (drgdNetEmulationParams n m etaStep)
          ⟨vecToColMatrix st.uTilde, vecToColMatrix st.u, vecToColMatrix st.w⟩).uTilde *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) = _
    rw [hu_mat, huT_mat, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one,
      vecToColMatrix_sub, vecToColMatrix_add, drgdStep_w, drgdStep_u, drgdStep_uTilde]
  exact ⟨by rw [huT_mat, colMatrixToVec_vecToColMatrix],
    by rw [hu_mat, colMatrixToVec_vecToColMatrix],
    by rw [hw_mat, colMatrixToVec_vecToColMatrix]⟩

/-- Multi-layer emulation from an arbitrary initial 1-channel `DRGDNetState`. -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdNetEmulateRunFrom {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (net₀ : DRGDNetState n m 1) : ℕ → DRGDNetState n m 1
  | 0 => net₀
  | k + 1 =>
      drgdNetLayer P A c b (drgdNetEmulationParams n m (η k))
        (drgdNetEmulateRunFrom P A c b η net₀ k)

@[simp] theorem drgdNetEmulateRunFrom_zero {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (net₀ : DRGDNetState n m 1) :
    drgdNetEmulateRunFrom P A c b η net₀ 0 = net₀ := rfl

@[simp] theorem drgdNetEmulateRunFrom_succ {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (net₀ : DRGDNetState n m 1) (k : ℕ) :
    drgdNetEmulateRunFrom P A c b η net₀ (k + 1) =
      drgdNetLayer P A c b (drgdNetEmulationParams n m (η k))
        (drgdNetEmulateRunFrom P A c b η net₀ k) := rfl

/-- For width $d^0 = 1$, `drgdNetInit c b 1` equals the column lift of `drgdNetInitState c b`. -/
theorem drgdNetInit_one_eq_colMatrix {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    drgdNetInit c b 1 =
      ⟨vecToColMatrix (drgdNetInitState c b).uTilde, vecToColMatrix (drgdNetInitState c b).u,
       vecToColMatrix (drgdNetInitState c b).w⟩ := by
  have hcol := drgdNetInit_col_eq_preIteration c b 1 0
  ext idx col <;> fin_cases col
  · rfl
  · simpa [drgdNetInitState_u, vecToColMatrix, two_smul] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ v idx) hcol.2.1
  · simpa [drgdNetInitState_w, vecToColMatrix, two_smul] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ v idx) hcol.2.2

/-- Full state-level emulation (`main.tex:365-366`): from the column lift of `st₀`, layer $L$
of DR-GD Net reproduces `drgdSeqFrom P A c b η st₀ L`. -/
theorem drgdNet_emulates_drgdSeqFrom {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (st₀ : DRGDState n m) (L : ℕ) :
    let net₀ : DRGDNetState n m 1 :=
      ⟨vecToColMatrix st₀.uTilde, vecToColMatrix st₀.u, vecToColMatrix st₀.w⟩
    colMatrixToVec ((drgdNetEmulateRunFrom P A c b η net₀ L).u *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (drgdSeqFrom P A c b η st₀ L).u := by
  intro net₀; rw [Matrix.mul_one]
  suffices h : ∀ k,
      colMatrixToVec (drgdNetEmulateRunFrom P A c b η net₀ k).uTilde =
        (drgdSeqFrom P A c b η st₀ k).uTilde ∧
      colMatrixToVec (drgdNetEmulateRunFrom P A c b η net₀ k).u =
        (drgdSeqFrom P A c b η st₀ k).u ∧
      colMatrixToVec (drgdNetEmulateRunFrom P A c b η net₀ k).w =
        (drgdSeqFrom P A c b η st₀ k).w from (h L).2.1
  intro k; induction k with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> ext idx <;> rfl
  | succ k ih =>
    have hnet : drgdNetEmulateRunFrom P A c b η net₀ k =
        ⟨vecToColMatrix (drgdSeqFrom P A c b η st₀ k).uTilde,
         vecToColMatrix (drgdSeqFrom P A c b η st₀ k).u,
         vecToColMatrix (drgdSeqFrom P A c b η st₀ k).w⟩ := by
      rcases ih with ⟨h1, h2, h3⟩; ext idx col <;> fin_cases col
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ v idx) h1
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ v idx) h2
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ v idx) h3
    simp only [drgdNetEmulateRunFrom_succ, drgdSeqFrom_succ, hnet]
    exact drgdNetLayer_emulates_drgdStep P A c b (η k) (drgdSeqFrom P A c b η st₀ k)

/-- Multi-layer emulation run of Algorithm 3 (`alg:network`) from `drgdNetInit c b 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdNetEmulateRun {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (L : ℕ) : DRGDNetState n m 1 :=
  drgdNetEmulateRunFrom P A c b η (drgdNetInit c b 1) L

/-- Exact $L$-layer emulation theorem for Algorithm 3 (`alg:network`, `main.tex:335, 365-366`). -/
theorem drgdNet_emulates_drgdSeq {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (L : ℕ) :
    colMatrixToVec ((drgdNetEmulateRun P A c b η L).u * (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (drgdSeqFrom P A c b η (drgdNetInitState c b) L).u := by
  dsimp only [drgdNetEmulateRun]; rw [drgdNetInit_one_eq_colMatrix]
  exact drgdNet_emulates_drgdSeqFrom P A c b η (drgdNetInitState c b) L

/-- Zero-initialized $L$-layer emulation theorem (`main.tex:283, 365-366`). -/
theorem drgdNet_zeroInit_emulates_drgdSeq {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (L : ℕ) :
    colMatrixToVec ((drgdNetEmulateRunFrom P A c b η ⟨0, 0, 0⟩ L).u *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (drgdSeq P A c b η L).u := by
  have hzero : (⟨0, 0, 0⟩ : DRGDNetState n m 1) =
      ⟨vecToColMatrix (drgdInitState n m).uTilde, vecToColMatrix (drgdInitState n m).u,
       vecToColMatrix (drgdInitState n m).w⟩ := by ext idx col <;> rfl
  rw [hzero]; exact drgdNet_emulates_drgdSeqFrom P A c b η (drgdInitState n m) L

/-- Emulation `DRGDNetArch` with width $d^\ell = 1$, `drgdNetEmulationParams`,
and $P_u^L = I_1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def drgdNetEmulationArch (n m L : ℕ) (η : ℕ → ℝ) :
    DRGDNetArch n m L where
  d := fun _ ↦ 1
  params := fun l ↦ drgdNetEmulationParams n m (η l)
  pOut := 1

/-- The general layer-varying `drgdNetForward` specialized to `drgdNetEmulationArch` equals
`colMatrixToVec ((drgdNetEmulateRun P A c b η L).u * 1)`. -/
theorem drgdNetForward_emulationArch_eq {n m L : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) (η : ℕ → ℝ) :
    colMatrixToVec (drgdNetForward P A c b (drgdNetEmulationArch n m L η)) =
      colMatrixToVec ((drgdNetEmulateRun P A c b η L).u * (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have h : ∀ l, drgdNetRunArch P A c b (drgdNetEmulationArch n m L η) l =
      drgdNetEmulateRun P A c b η l := by
    intro l; induction l with
    | zero => rfl
    | succ l ih =>
      rw [drgdNetRunArch_succ]
      change drgdNetLayer P A c b (drgdNetEmulationParams n m (η l))
          (drgdNetRunArch P A c b (drgdNetEmulationArch n m L η) l) =
        drgdNetLayer P A c b (drgdNetEmulationParams n m (η l)) (drgdNetEmulateRun P A c b η l)
      rw [ih]
  rw [drgdNetForward, h L]; rfl

/-- Supervised regression training loss (`eq:loss`, `main.tex:376`) over a nonempty finite dataset
$s$: $\frac{1}{2|s|} \sum_{i \in s} (\|x_i - x_i^*\|^2 + \|y_i - y_i^*\|^2)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdNetLoss {ι : Type*} {n m : ℕ}
    (s : Finset ι) (hs : s.Nonempty)
    (pred sol : ι → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (((Units.mk0 (2 * (s.card : ℝ))
    (mul_pos two_pos (Nat.cast_pos.mpr hs.card_pos)).ne')⁻¹ : ℝˣ) : ℝ) *
    ∑ i ∈ s, (‖(pred i).1 - (sol i).1‖ ^ 2 + ‖(pred i).2 - (sol i).2‖ ^ 2)

/-- Evaluation formula for `drgdNetLoss`. -/
theorem drgdNetLoss_eq {ι : Type*} {n m : ℕ} (s : Finset ι) (hs : s.Nonempty)
    (pred sol : ι → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    drgdNetLoss s hs pred sol = (1 / (2 * (s.card : ℝ))) *
        ∑ i ∈ s, (‖(pred i).1 - (sol i).1‖ ^ 2 + ‖(pred i).2 - (sol i).2‖ ^ 2) := by
  simp [drgdNetLoss, one_div]

/-- Nonnegativity of the supervised training loss `drgdNetLoss`. -/
theorem drgdNetLoss_nonneg {ι : Type*} {n m : ℕ} (s : Finset ι) (hs : s.Nonempty)
    (pred sol : ι → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    0 ≤ drgdNetLoss s hs pred sol := by rw [drgdNetLoss_eq]; positivity

end DRGDNet
end Papers.arxiv_2508_11869
end
