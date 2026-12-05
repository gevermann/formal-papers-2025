module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Parilli, Sergi Martinez, Carlos
   Mastalli, "Endpoint-Explicit Differential Dynamic Programming via Exact Resolution",
   arXiv:2503.03897 (v1), https://arxiv.org/abs/2503.03897. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03897.AbstractSaddlePoint

/-!
# Optimal Control KKT System and Block Saddle-Point Structure

Formalizes the finite-horizon discrete-time optimal control KKT linear system with stagewise
equality constraints and endpoint constraints, together with its banded saddle-point partition
and endpoint selection identities from Section III and Section III-A of Parilli, Martinez, and
Mastalli (`arXiv:2503.03897v1`).

## Main declarations

- `Papers.arxiv_2503_03897.OCLinearizationData`: linearized dynamics, stagewise equality
  constraints, cost gradients/Hessians, and endpoint constraint data over horizon `N`.
- `Papers.arxiv_2503_03897.IsTerminalConstrainedKKT`: full terminal-constrained KKT Newton
  system across stages `0, ..., N`.
- `Papers.arxiv_2503_03897.IsUnconstrainedOCKKT`: endpoint-unconstrained KKT system `A w = a`
  for a vector right-hand side and matrix right-hand side `A W = Bᵀ`.
- `Papers.arxiv_2503_03897.ocKKTMatrix`, `Papers.arxiv_2503_03897.ocEndpointMat`: explicit
  banded KKT matrix `A` and endpoint selection Jacobian `B`.
- `Papers.arxiv_2503_03897.isTerminalConstrainedKKT_iff_saddlePoint`: equivalence between the
  optimal control KKT equations and the abstract equality-constrained QP KKT system.
- `Papers.arxiv_2503_03897.ocEndpointMat_mulVec_pack`,
  `Papers.arxiv_2503_03897.ocEndpointMat_mul_packSensitivity`: endpoint selection
  identities `B ŵ = r_{x_N} δx̂_N` and `B W̌ = r_{x_N} δX̌_{c_N}`.

## Source correspondence

- `main.tex` (`eq:constrained-oc`, `eq:terminal-constrained-KKT`,
  `eq:constrained-saddle-matrices`, `eq:constraint-multiplier`).
-/

namespace Papers.arxiv_2503_03897

open Matrix

@[expose] public section

section Definitions

/-- Linearized optimal control problem data at a nominal trajectory over horizon `N`,
with state dimension `nx`, control dimension `nu`, stagewise equality constraint dimension `nh`,
and endpoint constraint dimension `nr`. -/
@[ext]
structure OCLinearizationData (N : ℕ) (nx nu nh nr : Type*) where
  /-- Stagewise Lagrangian Hessian block `ℒ_{x_k x_k}`. -/
  Lxx : Fin N → Matrix nx nx ℝ
  /-- Stagewise Lagrangian cross-Hessian block `ℒ_{x_k u_k}`. -/
  Lxu : Fin N → Matrix nx nu ℝ
  /-- Stagewise Lagrangian cross-Hessian block `ℒ_{u_k x_k}`. -/
  Lux : Fin N → Matrix nu nx ℝ
  /-- Stagewise Lagrangian Hessian block `ℒ_{u_k u_k}`. -/
  Luu : Fin N → Matrix nu nu ℝ
  /-- Stagewise cost state gradient `ℓ_{x_k}`. -/
  lx : Fin N → nx → ℝ
  /-- Stagewise cost control gradient `ℓ_{u_k}`. -/
  lu : Fin N → nu → ℝ
  /-- Stagewise linearized dynamics state Jacobian `f_{x_k}`. -/
  fx : Fin N → Matrix nx nx ℝ
  /-- Stagewise linearized dynamics control Jacobian `f_{u_k}`. -/
  fu : Fin N → Matrix nx nu ℝ
  /-- Initial-state infeasibility defect `f̄_0 = x̃_0 ⊖ x_0`. -/
  fBar0 : nx → ℝ
  /-- Stagewise dynamics infeasibility defect `f̄_{k+1} = f_k(x_k, u_k) ⊖ x_{k+1}`. -/
  fBar : Fin N → nx → ℝ
  /-- Stagewise equality constraint state Jacobian `h_{x_k}`. -/
  hx : Fin N → Matrix nh nx ℝ
  /-- Stagewise equality constraint control Jacobian `h_{u_k}`. -/
  hu : Fin N → Matrix nh nu ℝ
  /-- Stagewise equality constraint defect `h̄_k = h_k(x_k, u_k)`. -/
  hBar : Fin N → nh → ℝ
  /-- Terminal cost state Hessian `ℓ_{x_N x_N}`. -/
  lxxN : Matrix nx nx ℝ
  /-- Terminal cost state gradient `ℓ_{x_N}`. -/
  lxN : nx → ℝ
  /-- Endpoint constraint Jacobian `r_{x_N}`. -/
  rxN : Matrix nr nx ℝ
  /-- Endpoint constraint defect `r̄ = r(x_N)`. -/
  rBar : nr → ℝ

/-- Terminal-constrained KKT linear system for trajectory increments `(δx, δu)`, stagewise
equality multipliers `γ⁺`, dynamics costates `ξ⁺`, and endpoint constraint multiplier `β⁺`. -/
def IsTerminalConstrainedKKT {N : ℕ} {nx nu nh nr : Type*}
    [Fintype nx] [Fintype nu] [Fintype nh] [Fintype nr]
    (D : OCLinearizationData N nx nu nh nr)
    (dx : Fin (N + 1) → nx → ℝ)
    (du : Fin N → nu → ℝ)
    (gammaPlus : Fin N → nh → ℝ)
    (xiPlus : Fin (N + 1) → nx → ℝ)
    (betaPlus : nr → ℝ) : Prop :=
  dx 0 = D.fBar0 ∧
  (∀ k : Fin N,
    -xiPlus k.castSucc + D.Lxx k *ᵥ dx k.castSucc + D.Lxu k *ᵥ du k +
      (D.hx k)ᵀ *ᵥ gammaPlus k + (D.fx k)ᵀ *ᵥ xiPlus k.succ = -(D.lx k)) ∧
  (∀ k : Fin N,
    D.Lux k *ᵥ dx k.castSucc + D.Luu k *ᵥ du k +
      (D.hu k)ᵀ *ᵥ gammaPlus k + (D.fu k)ᵀ *ᵥ xiPlus k.succ = -(D.lu k)) ∧
  (∀ k : Fin N,
    D.hx k *ᵥ dx k.castSucc + D.hu k *ᵥ du k = -(D.hBar k)) ∧
  (∀ k : Fin N,
    D.fx k *ᵥ dx k.castSucc + D.fu k *ᵥ du k - dx k.succ = -(D.fBar k)) ∧
  (-xiPlus (Fin.last N) + D.lxxN *ᵥ dx (Fin.last N) + D.rxNᵀ *ᵥ betaPlus = -(D.lxN)) ∧
  (D.rxN *ᵥ dx (Fin.last N) = -(D.rBar))

/-- Endpoint-unconstrained KKT linear system `A ŵ = a` without terminal constraint multiplier. -/
def IsUnconstrainedOCKKT {N : ℕ} {nx nu nh nr : Type*}
    [Fintype nx] [Fintype nu] [Fintype nh]
    (D : OCLinearizationData N nx nu nh nr)
    (dx : Fin (N + 1) → nx → ℝ)
    (du : Fin N → nu → ℝ)
    (gammaPlus : Fin N → nh → ℝ)
    (xiPlus : Fin (N + 1) → nx → ℝ) : Prop :=
  dx 0 = D.fBar0 ∧
  (∀ k : Fin N,
    -xiPlus k.castSucc + D.Lxx k *ᵥ dx k.castSucc + D.Lxu k *ᵥ du k +
      (D.hx k)ᵀ *ᵥ gammaPlus k + (D.fx k)ᵀ *ᵥ xiPlus k.succ = -(D.lx k)) ∧
  (∀ k : Fin N,
    D.Lux k *ᵥ dx k.castSucc + D.Luu k *ᵥ du k +
      (D.hu k)ᵀ *ᵥ gammaPlus k + (D.fu k)ᵀ *ᵥ xiPlus k.succ = -(D.lu k)) ∧
  (∀ k : Fin N,
    D.hx k *ᵥ dx k.castSucc + D.hu k *ᵥ du k = -(D.hBar k)) ∧
  (∀ k : Fin N,
    D.fx k *ᵥ dx k.castSucc + D.fu k *ᵥ du k - dx k.succ = -(D.fBar k)) ∧
  (-xiPlus (Fin.last N) + D.lxxN *ᵥ dx (Fin.last N) = -(D.lxN))

/-- Matrix-valued endpoint-dependent KKT linear system `A W̌ = Bᵀ` for sensitivity matrices
`dX : Fin (N + 1) → Matrix nx nr ℝ`, `dU : Fin N → Matrix nu nr ℝ`,
`dLambda : Fin N → Matrix nh nr ℝ`, and `dXi : Fin (N + 1) → Matrix nx nr ℝ`. -/
def IsEndpointDepOCKKT {N : ℕ} {nx nu nh nr : Type*}
    [Fintype nx] [Fintype nu] [Fintype nh]
    (D : OCLinearizationData N nx nu nh nr)
    (dX : Fin (N + 1) → Matrix nx nr ℝ)
    (dU : Fin N → Matrix nu nr ℝ)
    (dLambda : Fin N → Matrix nh nr ℝ)
    (dXi : Fin (N + 1) → Matrix nx nr ℝ) : Prop :=
  dX 0 = 0 ∧
  (∀ k : Fin N,
    -dXi k.castSucc + D.Lxx k * dX k.castSucc + D.Lxu k * dU k +
      (D.hx k)ᵀ * dLambda k + (D.fx k)ᵀ * dXi k.succ = 0) ∧
  (∀ k : Fin N,
    D.Lux k * dX k.castSucc + D.Luu k * dU k +
      (D.hu k)ᵀ * dLambda k + (D.fu k)ᵀ * dXi k.succ = 0) ∧
  (∀ k : Fin N,
    D.hx k * dX k.castSucc + D.hu k * dU k = 0) ∧
  (∀ k : Fin N,
    D.fx k * dX k.castSucc + D.fu k * dU k - dX k.succ = 0) ∧
  (-dXi (Fin.last N) + D.lxxN * dX (Fin.last N) = D.rxNᵀ)

/-- Index type for the stacked primal-dual trajectory variables
`[ξ⁺_0; (δx_0, δu_0, γ⁺_0, ξ⁺_1); ...; (δx_{N-1}, δu_{N-1}, γ⁺_{N-1}, ξ⁺_N); δx_N]`. -/
abbrev OCVarIdx (N : ℕ) (nx nu nh : Type*) : Type _ :=
  nx ⊕ (Fin N × (nx ⊕ nu ⊕ nh ⊕ nx)) ⊕ nx

/-- Pack trajectory increments and multipliers `(dx, du, gammaPlus, xiPlus)` into a single
vector on `OCVarIdx N nx nu nh`. -/
def packOCTrajectory {N : ℕ} {nx nu nh : Type*}
    (dx : Fin (N + 1) → nx → ℝ)
    (du : Fin N → nu → ℝ)
    (gammaPlus : Fin N → nh → ℝ)
    (xiPlus : Fin (N + 1) → nx → ℝ) : OCVarIdx N nx nu nh → ℝ
  | Sum.inl i => xiPlus 0 i
  | Sum.inr (Sum.inl ⟨k, Sum.inl i⟩) => dx k.castSucc i
  | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inl i)⟩) => du k i
  | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inl i))⟩) => gammaPlus k i
  | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inr i))⟩) => xiPlus k.succ i
  | Sum.inr (Sum.inr i) => dx (Fin.last N) i

/-- Extract state trajectory `dx : Fin (N + 1) → nx → ℝ` from a packed vector `w`. -/
def unpackDx {N : ℕ} {nx nu nh : Type*} (w : OCVarIdx N nx nu nh → ℝ) : Fin (N + 1) → nx → ℝ :=
  Fin.lastCases (fun i ↦ w (Sum.inr (Sum.inr i)))
    (fun k i ↦ w (Sum.inr (Sum.inl ⟨k, Sum.inl i⟩)))

/-- Extract control trajectory `du : Fin N → nu → ℝ` from a packed vector `w`. -/
def unpackDu {N : ℕ} {nx nu nh : Type*} (w : OCVarIdx N nx nu nh → ℝ) : Fin N → nu → ℝ :=
  fun k i ↦ w (Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inl i)⟩))

/-- Extract stagewise equality multiplier trajectory `gammaPlus : Fin N → nh → ℝ` from `w`. -/
def unpackGammaPlus {N : ℕ} {nx nu nh : Type*} (w : OCVarIdx N nx nu nh → ℝ) : Fin N → nh → ℝ :=
  fun k i ↦ w (Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inl i))⟩))

/-- Extract dynamics costate trajectory `xiPlus : Fin (N + 1) → nx → ℝ` from `w`. -/
def unpackXiPlus {N : ℕ} {nx nu nh : Type*} (w : OCVarIdx N nx nu nh → ℝ) :
    Fin (N + 1) → nx → ℝ :=
  Fin.cases (fun i ↦ w (Sum.inl i))
    (fun k i ↦ w (Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inr i))⟩)))

/-- Pack matrix-valued sensitivity trajectories `(dX, dU, dLambda, dXi)` into a single matrix
on `OCVarIdx N nx nu nh × nr`. -/
def packOCSensitivity {N : ℕ} {nx nu nh nr : Type*}
    (dX : Fin (N + 1) → Matrix nx nr ℝ)
    (dU : Fin N → Matrix nu nr ℝ)
    (dLambda : Fin N → Matrix nh nr ℝ)
    (dXi : Fin (N + 1) → Matrix nx nr ℝ) : Matrix (OCVarIdx N nx nu nh) nr ℝ :=
  Matrix.of fun idx c ↦
    packOCTrajectory (fun t i ↦ dX t i c) (fun k i ↦ dU k i c)
      (fun k i ↦ dLambda k i c) (fun t i ↦ dXi t i c) idx

/-- Banded KKT matrix `A` associated with the optimal control problem without endpoint
constraints. -/
def ocKKTMatrix {N : ℕ} {nx nu nh nr : Type*} [DecidableEq nx]
    (D : OCLinearizationData N nx nu nh nr) :
    Matrix (OCVarIdx N nx nu nh) (OCVarIdx N nx nu nh) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl i, Sum.inr (Sum.inl ⟨k, Sum.inl j⟩) =>
        if k.1 = 0 ∧ i = j then -1 else 0
    | Sum.inl i, Sum.inr (Sum.inr j) =>
        if N = 0 ∧ i = j then -1 else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inl i⟩), Sum.inl j =>
        if k.1 = 0 ∧ i = j then -1 else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inl i⟩), Sum.inr (Sum.inl ⟨k', Sum.inl j⟩) =>
        if k = k' then D.Lxx k i j else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inl i⟩), Sum.inr (Sum.inl ⟨k', Sum.inr (Sum.inl j)⟩) =>
        if k = k' then D.Lxu k i j else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inl i⟩), Sum.inr (Sum.inl ⟨k', Sum.inr (Sum.inr (Sum.inl j))⟩) =>
        if k = k' then (D.hx k)ᵀ i j else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inl i⟩), Sum.inr (Sum.inl ⟨k', Sum.inr (Sum.inr (Sum.inr j))⟩) =>
        (if k'.1 + 1 = k.1 ∧ i = j then -1 else 0) + (if k = k' then (D.fx k)ᵀ i j else 0)
    | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inl i)⟩), Sum.inr (Sum.inl ⟨k', Sum.inl j⟩) =>
        if k = k' then D.Lux k i j else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inl i)⟩), Sum.inr (Sum.inl ⟨k', Sum.inr (Sum.inl j)⟩) =>
        if k = k' then D.Luu k i j else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inl i)⟩),
      Sum.inr (Sum.inl ⟨k', Sum.inr (Sum.inr (Sum.inl j))⟩) =>
        if k = k' then (D.hu k)ᵀ i j else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inl i)⟩),
      Sum.inr (Sum.inl ⟨k', Sum.inr (Sum.inr (Sum.inr j))⟩) =>
        if k = k' then (D.fu k)ᵀ i j else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inl i))⟩),
      Sum.inr (Sum.inl ⟨k', Sum.inl j⟩) =>
        if k = k' then D.hx k i j else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inl i))⟩),
      Sum.inr (Sum.inl ⟨k', Sum.inr (Sum.inl j)⟩) =>
        if k = k' then D.hu k i j else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inr i))⟩),
      Sum.inr (Sum.inl ⟨k', Sum.inl j⟩) =>
        (if k = k' then D.fx k i j else 0) + (if k.1 + 1 = k'.1 ∧ i = j then -1 else 0)
    | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inr i))⟩),
      Sum.inr (Sum.inl ⟨k', Sum.inr (Sum.inl j)⟩) =>
        if k = k' then D.fu k i j else 0
    | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inr i))⟩), Sum.inr (Sum.inr j) =>
        if k.1 + 1 = N ∧ i = j then -1 else 0
    | Sum.inr (Sum.inr i), Sum.inl j =>
        if N = 0 ∧ i = j then -1 else 0
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inl ⟨k', Sum.inr (Sum.inr (Sum.inr j))⟩) =>
        if k'.1 + 1 = N ∧ i = j then -1 else 0
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) =>
        D.lxxN i j
    | _, _ => 0

/-- Right-hand side vector `a` for the unconstrained optimal control KKT system. -/
def ocKKTRhs {N : ℕ} {nx nu nh nr : Type*}
    (D : OCLinearizationData N nx nu nh nr) : OCVarIdx N nx nu nh → ℝ
  | Sum.inl i => -(D.fBar0 i)
  | Sum.inr (Sum.inl ⟨k, Sum.inl i⟩) => -(D.lx k i)
  | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inl i)⟩) => -(D.lu k i)
  | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inl i))⟩) => -(D.hBar k i)
  | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inr i))⟩) => -(D.fBar k i)
  | Sum.inr (Sum.inr i) => -(D.lxN i)

/-- Endpoint constraint Jacobian block `B = -[0 ... 0 -r_{x_N}]` selecting `r_{x_N}` at `δx_N`. -/
def ocEndpointMat {N : ℕ} {nx nu nh nr : Type*}
    (D : OCLinearizationData N nx nu nh nr) :
    Matrix nr (OCVarIdx N nx nu nh) ℝ :=
  Matrix.of fun r col ↦
    match col with
    | Sum.inr (Sum.inr j) => D.rxN r j
    | _ => 0

/-- Endpoint constraint bias vector `b = -r̄`. -/
def ocEndpointRhs {N : ℕ} {nx nu nh nr : Type*}
    (D : OCLinearizationData N nx nu nh nr) : nr → ℝ :=
  -(D.rBar)

end Definitions

end

public section

section Properties

variable {N : ℕ} {nx nu nh nr : Type*}
  [Fintype nx] [Fintype nu] [Fintype nh]

/-- Endpoint selection identity `B w = r_{x_N} δx_N` for any packed trajectory `w`. -/
theorem ocEndpointMat_mulVec_pack (D : OCLinearizationData N nx nu nh nr)
    (dx : Fin (N + 1) → nx → ℝ) (du : Fin N → nu → ℝ)
    (gammaPlus : Fin N → nh → ℝ) (xiPlus : Fin (N + 1) → nx → ℝ) :
    ocEndpointMat D *ᵥ packOCTrajectory dx du gammaPlus xiPlus =
      D.rxN *ᵥ dx (Fin.last N) := by
  ext r
  simp [ocEndpointMat, packOCTrajectory, mulVec, dotProduct]

/-- Matrix endpoint selection identity `B W̌ = r_{x_N} δX̌_{c_N}` for any packed sensitivity
matrix `W̌`. -/
theorem ocEndpointMat_mul_packSensitivity (D : OCLinearizationData N nx nu nh nr)
    (dX : Fin (N + 1) → Matrix nx nr ℝ) (dU : Fin N → Matrix nu nr ℝ)
    (dLambda : Fin N → Matrix nh nr ℝ) (dXi : Fin (N + 1) → Matrix nx nr ℝ) :
    ocEndpointMat D * packOCSensitivity dX dU dLambda dXi =
      D.rxN * dX (Fin.last N) := by
  ext r c
  have hcol := congr_fun
    (ocEndpointMat_mulVec_pack D (fun t i ↦ dX t i c) (fun k i ↦ dU k i c)
      (fun k i ↦ dLambda k i c) (fun t i ↦ dXi t i c)) r
  simpa [Matrix.mul_apply, mulVec, dotProduct, packOCSensitivity] using hcol

private lemma sum_ite_eq_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (k : α) (row : β → ℝ) (v : α → β → ℝ) :
    (∑ x : α, ∑ y : β, (if k = x then row y else 0) * v x y) = row ⬝ᵥ v k := by
  rw [Fintype.sum_eq_single k]
  · simp [dotProduct]
  · intro b hb
    apply Finset.sum_eq_zero
    intro y _
    simp [Ne.symm hb]

private lemma sum_ite_prop_eq_mul {α : Type*} [Fintype α] [DecidableEq α]
    (P : Prop) [Decidable P] (b₀ : α) (c : ℝ) (g : α → ℝ) :
    (∑ y : α, (if P ∧ b₀ = y then c else 0) * g y) = if P then c * g b₀ else 0 := by
  split_ifs with hP
  · rw [Fintype.sum_eq_single b₀]
    · simp [hP]
    · intro y hy; simp [Ne.symm hy]
  · apply Finset.sum_eq_zero
    intro y _
    simp [hP]

private lemma ocKKTMatrix_mulVec_pack_apply [DecidableEq nx]
    (D : OCLinearizationData N nx nu nh nr)
    (dx : Fin (N + 1) → nx → ℝ) (du : Fin N → nu → ℝ)
    (gammaPlus : Fin N → nh → ℝ) (xiPlus : Fin (N + 1) → nx → ℝ) :
    ∀ idx : OCVarIdx N nx nu nh,
      (ocKKTMatrix D *ᵥ packOCTrajectory dx du gammaPlus xiPlus) idx =
        match idx with
        | Sum.inl i => -(dx 0 i)
        | Sum.inr (Sum.inl ⟨k, Sum.inl i⟩) =>
            (-xiPlus k.castSucc + D.Lxx k *ᵥ dx k.castSucc + D.Lxu k *ᵥ du k +
              (D.hx k)ᵀ *ᵥ gammaPlus k + (D.fx k)ᵀ *ᵥ xiPlus k.succ) i
        | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inl i)⟩) =>
            (D.Lux k *ᵥ dx k.castSucc + D.Luu k *ᵥ du k +
              (D.hu k)ᵀ *ᵥ gammaPlus k + (D.fu k)ᵀ *ᵥ xiPlus k.succ) i
        | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inl i))⟩) =>
            (D.hx k *ᵥ dx k.castSucc + D.hu k *ᵥ du k) i
        | Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inr i))⟩) =>
            (D.fx k *ᵥ dx k.castSucc + D.fu k *ᵥ du k - dx k.succ) i
        | Sum.inr (Sum.inr i) =>
            (-xiPlus (Fin.last N) + D.lxxN *ᵥ dx (Fin.last N)) i := by
  classical
  intro idx
  cases idx with
  | inl i =>
    simp only [ocKKTMatrix, packOCTrajectory, Matrix.of_apply, mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero]
    cases N with
    | zero =>
      rw [sum_ite_prop_eq_mul]
      simp
    | succ n =>
      simp_rw [sum_ite_prop_eq_mul]
      rw [Fintype.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro x hx
        have hx0 : x.1 ≠ 0 := fun h ↦ hx (Fin.ext h)
        simp [hx0]
  | inr r1 =>
      cases r1 with
      | inl ku =>
        rcases ku with ⟨k, comp⟩
        cases comp with
        | inl i =>
          simp only [ocKKTMatrix, packOCTrajectory, Matrix.of_apply, mulVec, dotProduct,
            Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib, add_mul, zero_mul,
            Finset.sum_const_zero, add_zero]
          rw [sum_ite_prop_eq_mul]
          simp_rw [sum_ite_prop_eq_mul]
          have hprev :
              (∑ x : Fin N, if x.1 + 1 = k.1 then (-1 : ℝ) * xiPlus x.succ i else 0) =
                if hk : 0 < k.1 then -xiPlus (⟨k.1 - 1, by omega⟩ : Fin N).succ i else 0 := by
            split_ifs with hk
            · rw [Fintype.sum_eq_single (⟨k.1 - 1, by omega⟩ : Fin N)]
              · have hidx : (k.1 - 1) + 1 = k.1 := Nat.sub_add_cancel hk
                simp [hidx]
              · intro b hb
                have hb1 : b.1 ≠ k.1 - 1 := fun h ↦ hb (Fin.ext h)
                have hne : b.1 + 1 ≠ k.1 := by omega
                simp [hne]
            · apply Finset.sum_eq_zero; intro b _
              have hne : b.1 + 1 ≠ k.1 := by omega
              simp [hne]
          have hxi_match :
              (if k.1 = 0 then (-1 : ℝ) * xiPlus 0 i else 0) +
                (if hk : 0 < k.1 then -xiPlus (⟨k.1 - 1, by omega⟩ : Fin N).succ i else 0) =
                -xiPlus k.castSucc i := by
            rcases k with ⟨kv, hkv⟩
            cases kv with
            | zero => simp
            | succ kv' =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.zero_lt_succ, ↓reduceDIte]
              have hidx_eq :
                  (⟨kv' + 1 - 1, by omega⟩ : Fin N).succ =
                    (⟨kv' + 1, hkv⟩ : Fin N).castSucc :=
                Fin.ext (by simp)
              rw [zero_add, hidx_eq]
          rw [hprev, sum_ite_eq_mul, sum_ite_eq_mul, sum_ite_eq_mul, sum_ite_eq_mul]
          simp only [mulVec, Pi.add_apply, Pi.neg_apply]
          linarith [hxi_match]
        | inr c2 =>
          cases c2 with
          | inl i =>
            simp only [ocKKTMatrix, packOCTrajectory, Matrix.of_apply, mulVec, dotProduct,
              Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib,
              zero_mul, Finset.sum_const_zero, zero_add, add_zero]
            rw [sum_ite_eq_mul, sum_ite_eq_mul, sum_ite_eq_mul, sum_ite_eq_mul]
            simp only [mulVec, Pi.add_apply, add_assoc]
          | inr c3 =>
            cases c3 with
            | inl i =>
              simp only [ocKKTMatrix, packOCTrajectory, Matrix.of_apply, mulVec, dotProduct,
                Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib,
                zero_mul, Finset.sum_const_zero, zero_add, add_zero]
              rw [sum_ite_eq_mul, sum_ite_eq_mul]
              simp [mulVec, Pi.add_apply]
            | inr i =>
              simp only [ocKKTMatrix, packOCTrajectory, Matrix.of_apply, mulVec, dotProduct,
                Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib, add_mul,
                zero_mul, Finset.sum_const_zero, zero_add, add_zero]
              rw [sum_ite_eq_mul, sum_ite_eq_mul]
              simp_rw [sum_ite_prop_eq_mul]
              have hnext :
                  (∑ x : Fin N, if k.1 + 1 = x.1 then (-1 : ℝ) * dx x.castSucc i else 0) +
                    (if k.1 + 1 = N then (-1 : ℝ) * dx (Fin.last N) i else 0) =
                    -dx k.succ i := by
                by_cases hlast : k.1 + 1 = N
                · have hfirst :
                      (∑ x : Fin N,
                        if k.1 + 1 = x.1 then (-1 : ℝ) * dx x.castSucc i else 0) = 0 := by
                    apply Finset.sum_eq_zero; intro x _
                    have hne : k.1 + 1 ≠ x.1 := by omega
                    simp [hne]
                  have hsucc_last : k.succ = Fin.last N := Fin.ext hlast
                  rw [hfirst, zero_add, hsucc_last]
                  simp [hlast]
                · have hlt : k.1 + 1 < N := by omega
                  have hfirst :
                      (∑ x : Fin N, if k.1 + 1 = x.1 then (-1 : ℝ) * dx x.castSucc i else 0) =
                        -dx (⟨k.1 + 1, hlt⟩ : Fin N).castSucc i := by
                    rw [Fintype.sum_eq_single (⟨k.1 + 1, hlt⟩ : Fin N)]
                    · simp
                    · intro b hb
                      have hne : k.1 + 1 ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
                      simp [hne]
                  have hsucc_eq : (⟨k.1 + 1, hlt⟩ : Fin N).castSucc = k.succ := rfl
                  rw [hfirst, hsucc_eq]
                  simp [hlast]
              simp only [mulVec, Pi.sub_apply, Pi.add_apply]
              linarith [hnext]
      | inr i =>
        simp only [ocKKTMatrix, packOCTrajectory, Matrix.of_apply, mulVec, dotProduct,
          Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, zero_add]
        rw [sum_ite_prop_eq_mul]
        simp_rw [sum_ite_prop_eq_mul]
        have hterm_xi :
            (if N = 0 then (-1 : ℝ) * xiPlus 0 i else 0) +
              (∑ x : Fin N, if x.1 + 1 = N then (-1 : ℝ) * xiPlus x.succ i else 0) =
              -xiPlus (Fin.last N) i := by
          cases N with
          | zero =>
            simp
          | succ n =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
            rw [Fintype.sum_eq_single (Fin.last n)]
            · simp
            · intro b hb
              have hne' : b.1 ≠ n := fun h ↦ hb (Fin.ext (by simpa [Fin.val_last] using h))
              simp [hne']
        have hlast_mat :
            (∑ y : nx, D.lxxN i y * dx (Fin.last N) y) = (D.lxxN *ᵥ dx (Fin.last N)) i := by
          simp [mulVec, dotProduct]
        rw [hlast_mat]
        simp only [Pi.add_apply, Pi.neg_apply]
        linarith [hterm_xi]

/-- Multiplying the banded matrix `ocKKTMatrix D` by a packed trajectory vector recovers
each block equation of the unconstrained optimal control KKT system. -/
theorem ocKKTMatrix_mulVec_pack_eq_iff [DecidableEq nx]
    (D : OCLinearizationData N nx nu nh nr)
    (dx : Fin (N + 1) → nx → ℝ) (du : Fin N → nu → ℝ)
    (gammaPlus : Fin N → nh → ℝ) (xiPlus : Fin (N + 1) → nx → ℝ) :
    ocKKTMatrix D *ᵥ packOCTrajectory dx du gammaPlus xiPlus = ocKKTRhs D ↔
      IsUnconstrainedOCKKT D dx du gammaPlus xiPlus := by
  rw [funext_iff]
  simp only [ocKKTMatrix_mulVec_pack_apply, ocKKTRhs, IsUnconstrainedOCKKT]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; have hi := h (Sum.inl i); linarith
    · intro k; ext i; exact h (Sum.inr (Sum.inl ⟨k, Sum.inl i⟩))
    · intro k; ext i; exact h (Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inl i)⟩))
    · intro k; ext i; exact h (Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inl i))⟩))
    · intro k; ext i; exact h (Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inr i))⟩))
    · ext i; exact h (Sum.inr (Sum.inr i))
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ idx
    cases idx with
    | inl i => have hi := congr_fun h0 i; linarith
    | inr r1 =>
      cases r1 with
      | inl ku =>
        rcases ku with ⟨k, comp⟩
        cases comp with
        | inl i => exact congr_fun (h1 k) i
        | inr c2 =>
          cases c2 with
          | inl i => exact congr_fun (h2 k) i
          | inr c3 =>
            cases c3 with
            | inl i => exact congr_fun (h3 k) i
            | inr i => exact congr_fun (h4 k) i
      | inr i => exact congr_fun h5 i

/-- Equivalence between the terminal-constrained optimal control KKT system and the abstract
equality-constrained QP KKT conditions `IsEqualityQPKKT A B a b w β⁺` under the saddle-point
partition of Section III-A (`eq:constrained-saddle-matrices`). -/
theorem isTerminalConstrainedKKT_iff_saddlePoint [Fintype nr] [DecidableEq nx]
    (D : OCLinearizationData N nx nu nh nr)
    (dx : Fin (N + 1) → nx → ℝ) (du : Fin N → nu → ℝ)
    (gammaPlus : Fin N → nh → ℝ) (xiPlus : Fin (N + 1) → nx → ℝ)
    (betaPlus : nr → ℝ) :
    IsTerminalConstrainedKKT D dx du gammaPlus xiPlus betaPlus ↔
      IsEqualityQPKKT (ocKKTMatrix D) (ocEndpointMat D) (ocKKTRhs D) (ocEndpointRhs D)
        (packOCTrajectory dx du gammaPlus xiPlus) betaPlus := by
  let D0 : OCLinearizationData N nx nu nh nr :=
    { D with lxN := D.lxN + D.rxNᵀ *ᵥ betaPlus }
  have hD0_eq :
      IsTerminalConstrainedKKT D dx du gammaPlus xiPlus betaPlus ↔
        IsUnconstrainedOCKKT D0 dx du gammaPlus xiPlus ∧
          D.rxN *ᵥ dx (Fin.last N) = -D.rBar := by
    simp only [IsTerminalConstrainedKKT, IsUnconstrainedOCKKT, D0]
    refine ⟨?_, ?_⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
      refine ⟨⟨h0, h1, h2, h3, h4, ?_⟩, h6⟩
      ext i
      have hi := congr_fun h5 i
      simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢
      linarith
    · rintro ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6⟩
      refine ⟨h0, h1, h2, h3, h4, ?_, h6⟩
      ext i
      have hi := congr_fun h5 i
      simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢
      linarith
  rw [hD0_eq, ← ocKKTMatrix_mulVec_pack_eq_iff, isEqualityQPKKT_iff]
  have hrhs :
      ocKKTMatrix D *ᵥ packOCTrajectory dx du gammaPlus xiPlus - ocKKTRhs D +
          (ocEndpointMat D)ᵀ *ᵥ betaPlus = 0 ↔
        ocKKTMatrix D0 *ᵥ packOCTrajectory dx du gammaPlus xiPlus = ocKKTRhs D0 := by
    have hmat : ocKKTMatrix D0 = ocKKTMatrix D := rfl
    rw [hmat, funext_iff, funext_iff]
    refine forall_congr' fun idx ↦ ?_
    cases idx with
    | inl i =>
      simp only [ocKKTRhs, ocEndpointMat, D0, Matrix.of_apply, Pi.add_apply, Pi.sub_apply,
        Pi.zero_apply, mulVec, dotProduct, transpose_apply, zero_mul, Finset.sum_const_zero]
      constructor <;> intro h <;> linarith
    | inr r1 =>
      cases r1 with
      | inl ku =>
        rcases ku with ⟨k, comp⟩
        cases comp with
        | inl i =>
          simp only [ocKKTRhs, ocEndpointMat, D0, Matrix.of_apply, Pi.add_apply, Pi.sub_apply,
            Pi.zero_apply, mulVec, dotProduct, transpose_apply, zero_mul, Finset.sum_const_zero]
          constructor <;> intro h <;> linarith
        | inr c2 =>
          cases c2 with
          | inl i =>
            simp only [ocKKTRhs, ocEndpointMat, D0, Matrix.of_apply, Pi.add_apply, Pi.sub_apply,
              Pi.zero_apply, mulVec, dotProduct, transpose_apply, zero_mul, Finset.sum_const_zero]
            constructor <;> intro h <;> linarith
          | inr c3 =>
            cases c3 with
            | inl i =>
              simp only [ocKKTRhs, ocEndpointMat, D0, Matrix.of_apply, Pi.add_apply, Pi.sub_apply,
                Pi.zero_apply, mulVec, dotProduct, transpose_apply, zero_mul, Finset.sum_const_zero]
              constructor <;> intro h <;> linarith
            | inr i =>
              simp only [ocKKTRhs, ocEndpointMat, D0, Matrix.of_apply, Pi.add_apply, Pi.sub_apply,
                Pi.zero_apply, mulVec, dotProduct, transpose_apply, zero_mul, Finset.sum_const_zero]
              constructor <;> intro h <;> linarith
      | inr i =>
        simp only [ocKKTRhs, ocEndpointMat, D0, Matrix.of_apply, Pi.add_apply, Pi.sub_apply,
          Pi.zero_apply, mulVec, dotProduct, transpose_apply]
        constructor <;> intro h <;> linarith
  rw [hrhs, ocEndpointMat_mulVec_pack, ocEndpointRhs, sub_eq_zero]

/-- Matrix equation `A W̌ = Bᵀ` for a packed sensitivity trajectory `(dX, dU, dLambda, dXi)`. -/
theorem ocKKTMatrix_mul_packSensitivity_eq_iff [DecidableEq nx]
    (D : OCLinearizationData N nx nu nh nr)
    (dX : Fin (N + 1) → Matrix nx nr ℝ) (dU : Fin N → Matrix nu nr ℝ)
    (dLambda : Fin N → Matrix nh nr ℝ) (dXi : Fin (N + 1) → Matrix nx nr ℝ) :
    ocKKTMatrix D * packOCSensitivity dX dU dLambda dXi = (ocEndpointMat D)ᵀ ↔
      IsEndpointDepOCKKT D dX dU dLambda dXi := by
  have hcol_eq :
      ∀ (idx : OCVarIdx N nx nu nh) (c : nr),
        (ocKKTMatrix D * packOCSensitivity dX dU dLambda dXi) idx c =
          (ocKKTMatrix D *ᵥ
            packOCTrajectory (fun t i ↦ dX t i c) (fun k i ↦ dU k i c)
              (fun k i ↦ dLambda k i c) (fun t i ↦ dXi t i c)) idx := fun _ _ ↦ rfl
  rw [← Matrix.ext_iff]
  simp_rw [hcol_eq, ocKKTMatrix_mulVec_pack_apply]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i c; have h0 := h (Sum.inl i) c; simpa [ocEndpointMat] using h0
    · intro k; ext i c
      have hk := h (Sum.inr (Sum.inl ⟨k, Sum.inl i⟩)) c
      simpa [ocEndpointMat, Matrix.mul_apply, mulVec, dotProduct] using hk
    · intro k; ext i c
      have hk := h (Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inl i)⟩)) c
      simpa [ocEndpointMat, Matrix.mul_apply, mulVec, dotProduct] using hk
    · intro k; ext i c
      have hk := h (Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inl i))⟩)) c
      simpa [ocEndpointMat, Matrix.mul_apply, mulVec, dotProduct] using hk
    · intro k; ext i c
      have hk := h (Sum.inr (Sum.inl ⟨k, Sum.inr (Sum.inr (Sum.inr i))⟩)) c
      simpa [ocEndpointMat, Matrix.mul_apply, mulVec, dotProduct] using hk
    · ext i c
      have ht := h (Sum.inr (Sum.inr i)) c
      simpa [ocEndpointMat, Matrix.mul_apply, mulVec, dotProduct] using ht
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ idx c
    cases idx with
    | inl i =>
      have hi := congr_fun (congr_fun h0 i) c
      simp [ocEndpointMat, hi]
    | inr r1 =>
      cases r1 with
      | inl ku =>
        rcases ku with ⟨k, comp⟩
        cases comp with
        | inl i =>
          have hi := congr_fun (congr_fun (h1 k) i) c
          simpa [ocEndpointMat, Matrix.mul_apply, mulVec, dotProduct] using hi
        | inr c2 =>
          cases c2 with
          | inl i =>
            have hi := congr_fun (congr_fun (h2 k) i) c
            simpa [ocEndpointMat, Matrix.mul_apply, mulVec, dotProduct] using hi
          | inr c3 =>
            cases c3 with
            | inl i =>
              have hi := congr_fun (congr_fun (h3 k) i) c
              simpa [ocEndpointMat, Matrix.mul_apply, mulVec, dotProduct] using hi
            | inr i =>
              have hi := congr_fun (congr_fun (h4 k) i) c
              simpa [ocEndpointMat, Matrix.mul_apply, mulVec, dotProduct] using hi
      | inr i =>
        have hi := congr_fun (congr_fun h5 i) c
        simpa [ocEndpointMat, Matrix.mul_apply, mulVec, dotProduct] using hi

end Properties

end

end Papers.arxiv_2503_03897

