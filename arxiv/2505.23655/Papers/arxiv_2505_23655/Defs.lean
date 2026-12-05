module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter David Fagan, "Keyed Chaotic Dynamics
   for Privacy-Preserving Neural Inference", arXiv:2505.23655, https://arxiv.org/abs/2505.23655.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Keyed Chaotic Dynamics: Core Definitions (`arXiv:2505.23655`)

Core mathematical definitions for Peter David Fagan,
*Keyed Chaotic Dynamics for Privacy-Preserving Neural Inference* (`arXiv:2505.23655`),
covering Sections 3.1–3.3 (Equations (1)–(4), Table 1, the two-trajectory Lyapunov exponent
estimator, and Algorithm 1) and Section 4.1 (keyed additive tensor masking).

## Main definitions

- `Papers.arxiv_2505_23655.SubkeyDomain`, `deriveSubkey`: domain-separated key hashing
  (Section 3.1, Eq. (1), and Algorithm 1).
- `coupledWeightMatrix`: Hadamard-masked graph coupling matrix `W ⊙ A`
  (Section 3.2.1, Eq. (2)).
- `logisticMap`, `tentMap`, `tableBakerMap`, `standardMap`, `arnoldCatMatrix`, `arnoldCatMap`:
  candidate node-level chaotic maps (Section 3.2.2, Table 1).
- `localUpdate`, `diffusiveCouplingTerm`, `diffusiveUpdate`, `weightedLaplacian`:
  diffusively coupled node dynamics (Section 3.2.2, Eqs. (3)–(4)).
- `renormalizePerturbed`, `twoTrajectoryPair`, `trajectorySeparation`, `lyapunovEstimate`:
  two-trajectory largest Lyapunov exponent diagnostic (Section 3.2.3).
- `KeyedGraphDynamics`, `KeyedGraphDynamics.generateMask`, `KeyedGraphDynamics.encrypt`,
  `KeyedGraphDynamics.decrypt`, `KeyedGraphDynamics.toEncScheme`:
  Algorithm 1 encryption/decryption and its `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
  packaging (Sections 3.3 and 4.1).
-/

public section

namespace Papers.arxiv_2505_23655

open Cslib.Crypto.Protocols.PerfectSecrecy

/-! ### Section 3.1: Key Hashing and Seed Derivation (Eq. (1) and Algorithm 1) -/

/-- Domain labels used for subkey derivation in Eq. (1) (`main.tex:121-127`) and
Algorithm 1 (`main.tex:254-257`). -/
inductive SubkeyDomain : Type
  /-- Subkey domain for graph topology sampling (`"graph"`). -/
  | graph
  /-- Subkey domain for chaotic map parameter selection (`"params"`). -/
  | params
  /-- Subkey domain for initial condition generation (`"init"`). -/
  | init
  /-- Subkey domain for deterministic per-step noise seeding (`"noise"`). -/
  | noise
  deriving DecidableEq

/-- Canonical ASCII domain label for each `SubkeyDomain` (`main.tex:123-126, 255`). -/
@[expose] def SubkeyDomain.label : SubkeyDomain → String
  | .graph => "graph"
  | .params => "params"
  | .init => "init"
  | .noise => "noise"

@[simp] theorem SubkeyDomain.label_graph : SubkeyDomain.graph.label = "graph" := rfl
@[simp] theorem SubkeyDomain.label_params : SubkeyDomain.params.label = "params" := rfl
@[simp] theorem SubkeyDomain.label_init : SubkeyDomain.init.label = "init" := rfl
@[simp] theorem SubkeyDomain.label_noise : SubkeyDomain.noise.label = "noise" := rfl

/-- Byte-level preimage `label_i ‖ k ‖ n` fed to the cryptographic hash in Eq. (1)
(`main.tex:123-126`) and Algorithm 1 (`main.tex:256`). -/
@[expose] def subkeyInput (dom : SubkeyDomain) (k n : ByteArray) : ByteArray :=
  dom.label.toUTF8 ++ k ++ n

/-- Byte-array expansion of `subkeyInput`. -/
theorem subkeyInput_data (dom : SubkeyDomain) (k n : ByteArray) :
    (subkeyInput dom k n).data = dom.label.toUTF8.data ++ k.data ++ n.data := by
  simp only [subkeyInput, ByteArray.data_append]

/-- Domain-separated subkey derivation `k_i = H(label_i ‖ k ‖ n)` (Eq. (1), `main.tex:121-127`,
and Algorithm 1, `main.tex:254-257`), parameterized by a hash function `H` (instantiated by
SHA-256 in the paper). -/
@[expose] def deriveSubkey {HashOut : Type*} (H : ByteArray → HashOut)
    (dom : SubkeyDomain) (k n : ByteArray) : HashOut :=
  H (subkeyInput dom k n)

/-! ### Section 3.2.1: Graph Sampling and Hadamard Coupling Weights (Eq. (2)) -/

/-- Hadamard-masked coupling weight matrix `W ⊙ A` (Eq. (2), `main.tex:147-149`), where
`A = G.adjMatrix ℝ` is the adjacency matrix of an undirected graph `G` on `Fin d`. -/
noncomputable def coupledWeightMatrix {d : ℕ} (G : SimpleGraph (Fin d))
    (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := by
  classical
  exact W.hadamard (G.adjMatrix ℝ)

/-- Entrywise formula for `coupledWeightMatrix`. -/
theorem coupledWeightMatrix_apply {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    coupledWeightMatrix G W i j = if G.Adj i j then W i j else 0 := by
  unfold coupledWeightMatrix
  rw [Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j <;> simp [h]

/-- Entrywise characterization of `coupledWeightMatrix` on adjacent vertices. -/
theorem coupledWeightMatrix_apply_of_adj {d : ℕ} (G : SimpleGraph (Fin d))
    (W : Matrix (Fin d) (Fin d) ℝ) {i j : Fin d} (h : G.Adj i j) :
    coupledWeightMatrix G W i j = W i j := by
  classical
  rw [coupledWeightMatrix_apply]
  simp [h]

/-- Entrywise characterization of `coupledWeightMatrix` on non-adjacent vertices. -/
theorem coupledWeightMatrix_apply_of_not_adj {d : ℕ} (G : SimpleGraph (Fin d))
    (W : Matrix (Fin d) (Fin d) ℝ) {i j : Fin d} (h : ¬G.Adj i j) :
    coupledWeightMatrix G W i j = 0 := by
  classical
  rw [coupledWeightMatrix_apply]
  simp [h]

/-! ### Section 3.2.2: Candidate Node-Level Chaotic Maps (Table 1) -/

/-- Logistic map `x ↦ r x (1 - x)` (Table 1, `main.tex:173-175`). -/
def logisticMap (r x : ℝ) : ℝ :=
  r * x * (1 - x)

/-- Formula evaluating the logistic map at `(r, x)`. -/
theorem logisticMap_apply (r x : ℝ) : logisticMap r x = r * x * (1 - x) := by
  unfold logisticMap
  rfl

/-- Tent map `x ↦ x / μ` for `x < μ` and `(1 - x) / (1 - μ)` for `x ≥ μ`
(Table 1, `main.tex:177-183`). -/
noncomputable def tentMap (μ x : ℝ) : ℝ :=
  if x < μ then x / μ else (1 - x) / (1 - μ)

/-- Left-branch evaluation of `tentMap` when `x < μ`. -/
theorem tentMap_of_lt {μ x : ℝ} (h : x < μ) : tentMap μ x = x / μ := by
  unfold tentMap
  simp [h]

/-- Right-branch evaluation of `tentMap` when `μ ≤ x`. -/
theorem tentMap_of_le {μ x : ℝ} (h : μ ≤ x) : tentMap μ x = (1 - x) / (1 - μ) := by
  unfold tentMap
  simp [not_lt.mpr h]

/-- Literal Baker's map formula printed in Table 1 (`main.tex:185-193`):
`(s x, y)` for `x < s` and `((1 - s) x + s, (1 - s) y + s)` for `x ≥ s`.
See `ChaoticDynamics.lean` and `README.md` (`## Formalization Notes`) for its contractive
behavior for `s ∈ (0, 1)`. -/
noncomputable def tableBakerMap (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.1 < s then (s * p.1, p.2) else ((1 - s) * p.1 + s, (1 - s) * p.2 + s)

/-- Left-branch evaluation of `tableBakerMap` when `p.1 < s`. -/
theorem tableBakerMap_of_lt {s : ℝ} {p : ℝ × ℝ} (h : p.1 < s) :
    tableBakerMap s p = (s * p.1, p.2) := by
  unfold tableBakerMap
  simp [h]

/-- Right-branch evaluation of `tableBakerMap` when `s ≤ p.1`. -/
theorem tableBakerMap_of_le {s : ℝ} {p : ℝ × ℝ} (h : s ≤ p.1) :
    tableBakerMap s p = ((1 - s) * p.1 + s, (1 - s) * p.2 + s) := by
  unfold tableBakerMap
  simp [not_lt.mpr h]

/-- Reduction modulo `2π` into `[0, 2π)` via `Int.fract`. -/
noncomputable def modTwoPi (x : ℝ) : ℝ :=
  2 * Real.pi * Int.fract (x / (2 * Real.pi))

/-- Formula expressing `modTwoPi` via `Int.fract`. -/
theorem modTwoPi_eq_mul_fract (x : ℝ) :
    modTwoPi x = 2 * Real.pi * Int.fract (x / (2 * Real.pi)) := by
  unfold modTwoPi
  rfl

/-- Unreduced lift of Chirikov's standard map `(p, θ) ↦ (p + K sin θ, θ + p + K sin θ)`
on `ℝ × ℝ`. -/
noncomputable def standardMapLift (K : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let p' := p.1 + K * Real.sin p.2
  (p', p.2 + p')

/-- First coordinate of `standardMapLift`. -/
theorem standardMapLift_fst (K : ℝ) (p : ℝ × ℝ) :
    (standardMapLift K p).1 = p.1 + K * Real.sin p.2 := by
  unfold standardMapLift
  rfl

/-- Second coordinate of `standardMapLift`. -/
theorem standardMapLift_snd (K : ℝ) (p : ℝ × ℝ) :
    (standardMapLift K p).2 = p.2 + (p.1 + K * Real.sin p.2) := by
  unfold standardMapLift
  rfl

/-- Standard map modulo `2π` (Table 1, `main.tex:195-200`):
`p_{i+1} = p_i + K sin(θ_i) mod 2π`, `θ_{i+1} = θ_i + p_{i+1} mod 2π`. -/
noncomputable def standardMap (K : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let p' := modTwoPi (p.1 + K * Real.sin p.2)
  (p', modTwoPi (p.2 + p'))

/-- First coordinate of `standardMap`. -/
theorem standardMap_fst (K : ℝ) (p : ℝ × ℝ) :
    (standardMap K p).1 = modTwoPi (p.1 + K * Real.sin p.2) := by
  unfold standardMap
  rfl

/-- Second coordinate of `standardMap`. -/
theorem standardMap_snd (K : ℝ) (p : ℝ × ℝ) :
    (standardMap K p).2 = modTwoPi (p.2 + modTwoPi (p.1 + K * Real.sin p.2)) := by
  unfold standardMap
  rfl

/-- Integer matrix `[[1, 1], [1, 2]]` defining Arnold's cat map in Table 1
(`main.tex:202-219`). -/
def arnoldCatMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1

/-- Entrywise evaluation of `arnoldCatMatrix`. -/
theorem arnoldCatMatrix_apply (i j : Fin 2) :
    arnoldCatMatrix i j = if i = 1 ∧ j = 1 then 2 else 1 := by
  unfold arnoldCatMatrix
  rfl

/-- Arnold's cat map `(x, y) ↦ ((x + y) mod 1, (x + 2 y) mod 1)` on `[0, 1)²`
(Table 1, `main.tex:202-219`). -/
noncomputable def arnoldCatMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (Int.fract (p.1 + p.2), Int.fract (p.1 + 2 * p.2))

/-- First coordinate of `arnoldCatMap`. -/
theorem arnoldCatMap_fst (p : ℝ × ℝ) : (arnoldCatMap p).1 = Int.fract (p.1 + p.2) := by
  unfold arnoldCatMap
  rfl

/-- Second coordinate of `arnoldCatMap`. -/
theorem arnoldCatMap_snd (p : ℝ × ℝ) : (arnoldCatMap p).2 = Int.fract (p.1 + 2 * p.2) := by
  unfold arnoldCatMap
  rfl

/-- Inverse of Arnold's cat map `(x, y) ↦ ((2 x - y) mod 1, (-x + y) mod 1)` on `[0, 1)²`. -/
noncomputable def arnoldCatMapInv (p : ℝ × ℝ) : ℝ × ℝ :=
  (Int.fract (2 * p.1 - p.2), Int.fract (-p.1 + p.2))

/-- First coordinate of `arnoldCatMapInv`. -/
theorem arnoldCatMapInv_fst (p : ℝ × ℝ) : (arnoldCatMapInv p).1 = Int.fract (2 * p.1 - p.2) := by
  unfold arnoldCatMapInv
  rfl

/-- Second coordinate of `arnoldCatMapInv`. -/
theorem arnoldCatMapInv_snd (p : ℝ × ℝ) : (arnoldCatMapInv p).2 = Int.fract (-p.1 + p.2) := by
  unfold arnoldCatMapInv
  rfl

/-! ### Section 3.2.2: Diffusive Coupling and Node Dynamics (Eqs. (3)–(4)) -/

/-- Nodewise local nonlinear update `f_local(x; φ)` applied coordinatewise
(Eq. (3), `main.tex:159`). -/
def localUpdate {d : ℕ} (fLocal : ℝ → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ fLocal (x i)

/-- Coordinate evaluation of `localUpdate`. -/
theorem localUpdate_apply {d : ℕ} (fLocal : ℝ → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    localUpdate fLocal x i = fLocal (x i) := by
  unfold localUpdate
  rfl

/-- Diffusive coupling term `∑_j W_{ij} (f_local(x_j) - f_local(x_i))`
(Eqs. (3)–(4), `main.tex:159, 228`). -/
def diffusiveCouplingTerm {d : ℕ} (fLocal : ℝ → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ ∑ j : Fin d, W i j * (fLocal (x j) - fLocal (x i))

/-- Coordinate evaluation of `diffusiveCouplingTerm`. -/
theorem diffusiveCouplingTerm_apply {d : ℕ} (fLocal : ℝ → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    diffusiveCouplingTerm fLocal W x i =
      ∑ j : Fin d, W i j * (fLocal (x j) - fLocal (x i)) := by
  unfold diffusiveCouplingTerm
  rfl

/-- Diffusively coupled node update rule (Eq. (4), `main.tex:227-229`):
`x̃_i(t+1) = f_local(x_i(t)) + ∑_j W_{ij} (f_local(x_j(t)) - f_local(x_i(t)))`. -/
def diffusiveUpdate {d : ℕ} (fLocal : ℝ → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ fLocal (x i) + ∑ j : Fin d, W i j * (fLocal (x j) - fLocal (x i))

/-- Coordinate evaluation of `diffusiveUpdate`. -/
theorem diffusiveUpdate_apply {d : ℕ} (fLocal : ℝ → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    diffusiveUpdate fLocal W x i =
      fLocal (x i) + ∑ j : Fin d, W i j * (fLocal (x j) - fLocal (x i)) := by
  unfold diffusiveUpdate
  rfl

/-- Weighted graph Laplacian `L(W) = diag(rowSums W) - W` associated with coupling matrix `W`. -/
def weightedLaplacian {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i ↦ ∑ j : Fin d, W i j) - W

/-- Expression of `weightedLaplacian` as degree diagonal minus `W`. -/
theorem weightedLaplacian_eq_diagonal_sub {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    weightedLaplacian W = Matrix.diagonal (fun i ↦ ∑ j : Fin d, W i j) - W := by
  unfold weightedLaplacian
  rfl

/-! ### Section 3.2.3: Two-Trajectory Lyapunov Exponent Diagnostic -/

/-- Perturbed-trajectory renormalization step (`main.tex:241-243`):
`x̂(t) ← x(t) + ε · (δ(t) / (‖δ(t)‖ + ε_reg))` where `δ(t) = x̂(t) - x(t)`. -/
noncomputable def renormalizePerturbed {d : ℕ} (ε epsReg : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + (ε / (‖xHat - x‖ + epsReg)) • (xHat - x)

/-- Displacement vector after perturbation renormalization. -/
theorem renormalizePerturbed_sub {d : ℕ} (ε epsReg : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin d)) :
    renormalizePerturbed ε epsReg x xHat - x =
      (ε / (‖xHat - x‖ + epsReg)) • (xHat - x) := by
  unfold renormalizePerturbed
  exact add_sub_cancel_left x _

/-- Synchronously evolved reference and renormalized perturbed trajectories
`(x(t), x̂(t))` under discrete dynamics `F` (`main.tex:236-244`). -/
noncomputable def twoTrajectoryPair {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε epsReg : ℝ) (x₀ xHat₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (x₀, xHat₀)
  | t + 1 =>
    let prev := twoTrajectoryPair F ε epsReg x₀ xHat₀ t
    let xNext := F prev.1
    let xHatRaw := F prev.2
    (xNext, renormalizePerturbed ε epsReg xNext xHatRaw)

@[simp] theorem twoTrajectoryPair_zero {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε epsReg : ℝ) (x₀ xHat₀ : EuclideanSpace ℝ (Fin d)) :
    twoTrajectoryPair F ε epsReg x₀ xHat₀ 0 = (x₀, xHat₀) := by
  unfold twoTrajectoryPair
  rfl

@[simp] theorem twoTrajectoryPair_succ {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε epsReg : ℝ) (x₀ xHat₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    twoTrajectoryPair F ε epsReg x₀ xHat₀ (t + 1) =
      let prev := twoTrajectoryPair F ε epsReg x₀ xHat₀ t
      (F prev.1, renormalizePerturbed ε epsReg (F prev.1) (F prev.2)) := by
  rw [twoTrajectoryPair]

/-- Pre-renormalization separation vector `δ(t+1) = F(x̂(t)) - F(x(t))` at step `t + 1`
(`main.tex:236-239`). -/
noncomputable def trajectorySeparation {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε epsReg : ℝ) (x₀ xHat₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  let prev := twoTrajectoryPair F ε epsReg x₀ xHat₀ t
  F prev.2 - F prev.1

/-- Formula for `trajectorySeparation` at step `t`. -/
theorem trajectorySeparation_eq_sub {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε epsReg : ℝ) (x₀ xHat₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    trajectorySeparation F ε epsReg x₀ xHat₀ t =
      F (twoTrajectoryPair F ε epsReg x₀ xHat₀ t).2 -
        F (twoTrajectoryPair F ε epsReg x₀ xHat₀ t).1 := by
  unfold trajectorySeparation
  rfl

/-- Finite-horizon two-trajectory largest Lyapunov exponent estimate (`main.tex:237-239`):
`λ ≈ (1 / T) ∑_{t=1}^T log (‖δ(t)‖ / ε)`. -/
noncomputable def lyapunovEstimate {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε epsReg : ℝ) (T : ℕ) (x₀ xHat₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, Real.log (‖trajectorySeparation F ε epsReg x₀ xHat₀ t.1‖ / ε)

/-- Formula expressing `lyapunovEstimate` as the average log separation ratio. -/
theorem lyapunovEstimate_eq_avg {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε epsReg : ℝ) (T : ℕ) (x₀ xHat₀ : EuclideanSpace ℝ (Fin d)) :
    lyapunovEstimate F ε epsReg T x₀ xHat₀ =
      (1 / (T : ℝ)) * ∑ t : Fin T,
        Real.log (‖trajectorySeparation F ε epsReg x₀ xHat₀ t.1‖ / ε) := by
  unfold lyapunovEstimate
  rfl

/-! ### Section 3.3 & Section 4.1: Keyed Chaotic Tensor Encryption (Algorithm 1) -/

/-- Parameterized specification of the keyed chaotic graph dynamical system in Algorithm 1
(`main.tex:250-275`), capturing subkey derivation, graph topology and weight sampling,
node dynamics, per-step deterministic noise injection, and mask aggregation into `ℝ^{n × d}`. -/
@[ext] structure KeyedGraphDynamics (HashOut : Type*) (n d : ℕ) where
  /-- Cryptographic hash function used in Eq. (1) and Algorithm 1 (SHA-256 in the paper). -/
  hash : ByteArray → HashOut
  /-- Deterministic graph sampler seeded by `k_graph` (`main.tex:261`). -/
  sampleGraph : HashOut → SimpleGraph (Fin d)
  /-- Deterministic edge-weight sampler seeded by `k_graph` (`main.tex:145-149`). -/
  sampleWeight : HashOut → Matrix (Fin d) (Fin d) ℝ
  /-- Local nonlinear update map `f_local(·; φ)` configured from `k_params` (`main.tex:262`). -/
  localMap : HashOut → ℝ → ℝ
  /-- Initial node state `x(0) ∈ ℝ^d` configured from `k_init` (`main.tex:262`). -/
  initState : HashOut → Fin d → ℝ
  /-- Per-timestep deterministic noise vector seeded by `k_noise` (`main.tex:263, 266`). -/
  noiseStep : HashOut → ℕ → Fin d → ℝ
  /-- Number of simulation timesteps `T` (`main.tex:264`). -/
  steps : ℕ
  /-- Aggregation map turning final node states `x(T) ∈ ℝ^d` into mask `S ∈ ℝ^{n × d}`
  (`main.tex:268`). -/
  aggregate : (Fin d → ℝ) → Matrix (Fin n) (Fin d) ℝ

/-- Effective Hadamard-masked coupling matrix `W_k ⊙ A_k` derived from `(k, n)`
(Algorithm 1, `main.tex:148, 261`). -/
noncomputable def KeyedGraphDynamics.couplingMatrix {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray) :
    Matrix (Fin d) (Fin d) ℝ :=
  let kGraph := deriveSubkey sys.hash .graph k nonce
  coupledWeightMatrix (sys.sampleGraph kGraph) (sys.sampleWeight kGraph)

/-- Formula for `KeyedGraphDynamics.couplingMatrix` in terms of `coupledWeightMatrix`. -/
theorem KeyedGraphDynamics.couplingMatrix_eq {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray) :
    sys.couplingMatrix k nonce =
      coupledWeightMatrix (sys.sampleGraph (deriveSubkey sys.hash .graph k nonce))
        (sys.sampleWeight (deriveSubkey sys.hash .graph k nonce)) := by
  unfold KeyedGraphDynamics.couplingMatrix
  rfl

/-- Node state trajectory `x(t) ∈ ℝ^d` produced by Algorithm 1 (`main.tex:264-267`),
combining local dynamics, diffusive coupling, and deterministic per-step noise injection. -/
noncomputable def KeyedGraphDynamics.stateAt {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray) : ℕ → (Fin d → ℝ)
  | 0 => sys.initState (deriveSubkey sys.hash .init k nonce)
  | t + 1 =>
    let kParams := deriveSubkey sys.hash .params k nonce
    let kNoise := deriveSubkey sys.hash .noise k nonce
    let prev := sys.stateAt k nonce t
    let updated := diffusiveUpdate (sys.localMap kParams) (sys.couplingMatrix k nonce) prev
    fun i ↦ updated i + sys.noiseStep kNoise t i

@[simp] theorem KeyedGraphDynamics.stateAt_zero {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray) :
    sys.stateAt k nonce 0 = sys.initState (deriveSubkey sys.hash .init k nonce) := by
  unfold KeyedGraphDynamics.stateAt
  rfl

@[simp] theorem KeyedGraphDynamics.stateAt_succ {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray) (t : ℕ) :
    sys.stateAt k nonce (t + 1) = fun i ↦
      diffusiveUpdate (sys.localMap (deriveSubkey sys.hash .params k nonce))
        (sys.couplingMatrix k nonce) (sys.stateAt k nonce t) i +
      sys.noiseStep (deriveSubkey sys.hash .noise k nonce) t i := by
  rw [KeyedGraphDynamics.stateAt]

/-- Deterministic mask matrix `S ∈ ℝ^{n × d}` aggregated from the final node states
`x(T)` (Algorithm 1, `main.tex:268`). -/
noncomputable def KeyedGraphDynamics.generateMask {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray) :
    Matrix (Fin n) (Fin d) ℝ :=
  sys.aggregate (sys.stateAt k nonce sys.steps)

/-- Formula relating `generateMask` to `aggregate` and `stateAt`. -/
theorem KeyedGraphDynamics.generateMask_eq {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray) :
    sys.generateMask k nonce = sys.aggregate (sys.stateAt k nonce sys.steps) := by
  unfold KeyedGraphDynamics.generateMask
  rfl

/-- Tensor encryption `X̃ = X + S` (Algorithm 1, `main.tex:271`; Section 4.1, `main.tex:314`). -/
noncomputable def KeyedGraphDynamics.encrypt {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray)
    (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  X + sys.generateMask k nonce

/-- Formula expressing `encrypt` as additive masking. -/
theorem KeyedGraphDynamics.encrypt_eq_add {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    sys.encrypt k nonce X = X + sys.generateMask k nonce := by
  unfold KeyedGraphDynamics.encrypt
  rfl

/-- Tensor decryption `X = X̃ - S` (Algorithm 1, `main.tex:272`; Section 4.1, `main.tex:318`). -/
noncomputable def KeyedGraphDynamics.decrypt {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray)
    (Xtilde : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Xtilde - sys.generateMask k nonce

/-- Formula expressing `decrypt` as mask subtraction. -/
theorem KeyedGraphDynamics.decrypt_eq_sub {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray)
    (Xtilde : Matrix (Fin n) (Fin d) ℝ) :
    sys.decrypt k nonce Xtilde = Xtilde - sys.generateMask k nonce := by
  unfold KeyedGraphDynamics.decrypt
  rfl

/-- Packaging Algorithm 1 as a canonical `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
over continuous real-valued tensors `Matrix (Fin n) (Fin d) ℝ` for an arbitrary key/nonce
carrier `(Key × Nonce)` encoded to bytes via `keyBytes` and `nonceBytes`. -/
noncomputable def KeyedGraphDynamics.toEncScheme {HashOut : Type*} {Key Nonce : Type} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d)
    (keyBytes : Key → ByteArray) (nonceBytes : Nonce → ByteArray)
    (keyGen : PMF (Key × Nonce)) :
    EncScheme (Matrix (Fin n) (Fin d) ℝ) (Key × Nonce) (Matrix (Fin n) (Fin d) ℝ) :=
  EncScheme.ofPure keyGen
    (fun kn X ↦ sys.encrypt (keyBytes kn.1) (nonceBytes kn.2) X)
    (fun kn Xtilde ↦ sys.decrypt (keyBytes kn.1) (nonceBytes kn.2) Xtilde)
    (fun kn X ↦ by
      dsimp only
      rw [KeyedGraphDynamics.decrypt_eq_sub, KeyedGraphDynamics.encrypt_eq_add]
      exact add_sub_cancel_right X _)

@[simp] theorem KeyedGraphDynamics.toEncScheme_gen {HashOut : Type*} {Key Nonce : Type} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d)
    (keyBytes : Key → ByteArray) (nonceBytes : Nonce → ByteArray)
    (keyGen : PMF (Key × Nonce)) :
    (sys.toEncScheme keyBytes nonceBytes keyGen).gen = keyGen := by
  unfold KeyedGraphDynamics.toEncScheme
  rfl

@[simp] theorem KeyedGraphDynamics.toEncScheme_enc {HashOut : Type*} {Key Nonce : Type} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d)
    (keyBytes : Key → ByteArray) (nonceBytes : Nonce → ByteArray)
    (keyGen : PMF (Key × Nonce)) (kn : Key × Nonce) (X : Matrix (Fin n) (Fin d) ℝ) :
    (sys.toEncScheme keyBytes nonceBytes keyGen).enc kn X =
      PMF.pure (sys.encrypt (keyBytes kn.1) (nonceBytes kn.2) X) := by
  unfold KeyedGraphDynamics.toEncScheme
  rfl

@[simp] theorem KeyedGraphDynamics.toEncScheme_dec {HashOut : Type*} {Key Nonce : Type} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d)
    (keyBytes : Key → ByteArray) (nonceBytes : Nonce → ByteArray)
    (keyGen : PMF (Key × Nonce)) (kn : Key × Nonce) (Xtilde : Matrix (Fin n) (Fin d) ℝ) :
    (sys.toEncScheme keyBytes nonceBytes keyGen).dec kn Xtilde =
      sys.decrypt (keyBytes kn.1) (nonceBytes kn.2) Xtilde := by
  unfold KeyedGraphDynamics.toEncScheme
  rfl

end Papers.arxiv_2505_23655
