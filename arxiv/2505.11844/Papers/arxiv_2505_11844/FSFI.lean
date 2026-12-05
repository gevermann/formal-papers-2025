module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parham Oveissi, Ankit Goel, "Model-free
   Dynamic Mode Adaptive Control using Matrix RLS", arXiv:2505.11844 (v1),
   https://arxiv.org/abs/2505.11844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Full-State Feedback Control with Integral Action (FSFI)

This module formalizes the Full-State Feedback Control with Integral Action (FSFI) architecture
and the Dynamic Mode Adaptive Control (DMAC) control law update from Parham Oveissi and Ankit Goel,
*Model-free Dynamic Mode Adaptive Control using Matrix RLS* (`arXiv:2505.11844v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2505.11844».fsfiPlantStep`, `Papers.«arxiv-2505.11844».fsfiOutput`,
  `Papers.«arxiv-2505.11844».trackingError`, `Papers.«arxiv-2505.11844».integratorStep`,
  `Papers.«arxiv-2505.11844».integratorSum`, `Papers.«arxiv-2505.11844».integratorCumulativeSum`:
  discrete-time linear plant state update $x_{k+1} = A x_k + B u_k$, output $y_k = C x_k$,
  reference tracking error $e_k = r_k - y_k$, and integrator state recursion $q_{k+1} = q_k + e_k$.
* `Papers.«arxiv-2505.11844».augmentedState`, `Papers.«arxiv-2505.11844».augmentedA`,
  `Papers.«arxiv-2505.11844».augmentedB`, `Papers.«arxiv-2505.11844».augmentedBr`,
  `Papers.«arxiv-2505.11844».augmentedC`: augmented state
  $x_{\mathrm{a}, k} = [x_k^\top, q_k^\top]^\top$ and block state-space matrices
  $A_{\mathrm{a}}, B_{\mathrm{a}}, B_{\mathrm{r}}, C_{\mathrm{a}}$.
* `Papers.«arxiv-2505.11844».augmented_state_step`,
  `Papers.«arxiv-2505.11844».augmented_output_eq`: exact block state-space identities
  $x_{\mathrm{a}, k+1} = A_{\mathrm{a}} x_{\mathrm{a}, k} + B_{\mathrm{a}} u_k + B_{\mathrm{r}} r_k$
  and $y_k = C_{\mathrm{a}} x_{\mathrm{a}, k}$.
* `Papers.«arxiv-2505.11844».fsfiControlLaw`, `Papers.«arxiv-2505.11844».dmacControlLaw`,
  `Papers.«arxiv-2505.11844».augmentedGain`, `Papers.«arxiv-2505.11844».closedLoopMatrix`,
  `Papers.«arxiv-2505.11844».closedLoop_augmented_step`: FSFI control law
  $u_k = K_x x_k + K_q q_k = K_{\mathrm{a}} x_{\mathrm{a}, k}$, DMAC control law with excitation
  noise $u_k = K_{\xi, k} \xi_k + K_{q, k} q_k + v_k$, and closed-loop augmented dynamics
  $x_{\mathrm{a}, k+1} = (A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}}) x_{\mathrm{a}, k} +
  B_{\mathrm{r}} r_k$.
* `Papers.«arxiv-2505.11844».IsSchurStable`, `Papers.«arxiv-2505.11844».IsStabilizable`,
  `Papers.«arxiv-2505.11844».exists_augmentedGain_isSchurStable_of_isStabilizable`:
  discrete-time Schur stability ($\lim_{k \to \infty} M^k = 0$) and stabilizability of
  $(A_{\mathrm{a}}, B_{\mathrm{a}})$.
* `Papers.«arxiv-2505.11844».IsSchurStable.isUnit_one_sub`,
  `Papers.«arxiv-2505.11844».equilibriumAugmentedState`,
  `Papers.«arxiv-2505.11844».augmentedState_sub_equilibrium_eq_pow`,
  `Papers.«arxiv-2505.11844».output_equilibriumState_eq`,
  `Papers.«arxiv-2505.11844».tendsto_augmentedState_equilibrium`,
  `Papers.«arxiv-2505.11844».tendsto_integrator_equilibrium`,
  `Papers.«arxiv-2505.11844».tendsto_trackingError_zero`,
  `Papers.«arxiv-2505.11844».tendsto_output_reference`: complete four-step proof of asymptotic
  constant-reference tracking under Schur stability of
  $A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}}$.
* `Papers.«arxiv-2505.11844».fsfiWitness_isSchurStable`,
  `Papers.«arxiv-2505.11844».fsfiWitness_tendsto_output_reference`: concrete non-degenerate
  intended-domain plant and FSFI controller satisfying all tracking hypotheses.

## Source correspondence

* Section II-C (`\label{sec:controlUpdate}`, lines 432–443, equation (14)):
  `dmacControlLaw`, `dmacControlLaw_zero_noise`, `dmacControlLaw_eq_fsfiControlLaw_add`.
* Appendix IV-A (`\label{sec:FSFi}`, lines 1221–1270, equations (46)–(56)):
  `fsfiPlantStep`, `fsfiOutput`, `trackingError`, `integratorStep`, `integratorSum`,
  `integratorCumulativeSum`, `augmentedState`, `augmentedA`, `augmentedB`, `augmentedBr`,
  `augmentedC`, `augmented_state_step`, `augmented_output_eq`.
* Appendix IV-A (`\label{sec:FSFi}`, lines 1272–1288, equations (57)–(59) and asymptotic tracking):
  `fsfiControlLaw`, `augmentedGain`, `fsfiControlLaw_eq_augmentedGain_mulVec`,
  `closedLoopMatrix`, `closedLoop_augmented_step`, `closedLoopTrajectory`,
  `IsSchurStable`, `IsStabilizable`, `exists_augmentedGain_isSchurStable_of_isStabilizable`,
  `tendsto_augmentedState_equilibrium`, `tendsto_integrator_equilibrium`,
  `tendsto_trackingError_zero`, `tendsto_output_reference`.
-/

@[expose] public section

namespace Papers.arxiv_2505_11844

open Matrix Filter Topology

variable {nx nu ny : Type*}

/-! ### Linear Discrete-Time Plant, Output, Tracking Error, and Integrator State -/

/-- One-step discrete-time linear plant state update $x_{k+1} = A x_k + B u_k$. -/
def fsfiPlantStep [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (x : nx → ℝ) (u : nu → ℝ) : nx → ℝ :=
  A *ᵥ x + B *ᵥ u

/-- Unfolding lemma for `fsfiPlantStep`. -/
@[simp]
theorem fsfiPlantStep_apply [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (x : nx → ℝ) (u : nu → ℝ) :
    fsfiPlantStep A B x u = A *ᵥ x + B *ᵥ u :=
  rfl

/-- Linear output map $y_k = C x_k$ of the discrete-time state-space plant. -/
def fsfiOutput [Fintype nx] (C : Matrix ny nx ℝ) (x : nx → ℝ) : ny → ℝ :=
  C *ᵥ x

/-- Unfolding lemma for `fsfiOutput`. -/
@[simp]
theorem fsfiOutput_apply [Fintype nx] (C : Matrix ny nx ℝ) (x : nx → ℝ) :
    fsfiOutput C x = C *ᵥ x :=
  rfl

/-- Output reference tracking error $e_k \stackrel{\triangle}{=} r_k - y_k$. -/
def trackingError (r y : ny → ℝ) : ny → ℝ :=
  r - y

/-- Unfolding lemma for `trackingError`. -/
@[simp]
theorem trackingError_apply (r y : ny → ℝ) :
    trackingError r y = r - y :=
  rfl

/-- The tracking error vanishes when the output equals the reference command. -/
theorem trackingError_self (r : ny → ℝ) :
    trackingError r r = 0 :=
  sub_self r

/-- One-step integrator state update $q_{k+1} = q_k + e_k = q_k + (r_k - y_k)$. -/
def integratorStep (q r y : ny → ℝ) : ny → ℝ :=
  q + trackingError r y

/-- Unfolding lemma for `integratorStep`. -/
@[simp]
theorem integratorStep_apply (q r y : ny → ℝ) :
    integratorStep q r y = q + (r - y) :=
  rfl

/-- The forward difference $q_{k+1} - q_k$ of the integrator state equals $e_k$. -/
theorem integratorStep_sub_left (q r y : ny → ℝ) :
    integratorStep q r y - q = trackingError r y :=
  add_sub_cancel_left q (trackingError r y)

/-- Cumulative integrator state $q_k = q_0 + \sum_{i=0}^{k-1} (r_i - y_i)$ generated by iterating
the forward difference recursion $q_{k+1} = q_k + e_k$ from initial state $q_0$. -/
def integratorSum (q0 : ny → ℝ) (r y : ℕ → ny → ℝ) (k : ℕ) : ny → ℝ :=
  q0 + ∑ i ∈ Finset.range k, trackingError (r i) (y i)

/-- At step $k = 0$, `integratorSum` equals the initial integrator state $q_0$. -/
@[simp]
theorem integratorSum_zero (q0 : ny → ℝ) (r y : ℕ → ny → ℝ) :
    integratorSum q0 r y 0 = q0 := by
  simp [integratorSum]

/-- The cumulative integrator sum satisfies the recursion $q_{k+1} = q_k + (r_k - y_k)$. -/
@[simp]
theorem integratorSum_succ (q0 : ny → ℝ) (r y : ℕ → ny → ℝ) (k : ℕ) :
    integratorSum q0 r y (k + 1) = integratorStep (integratorSum q0 r y k) (r k) (y k) := by
  simp only [integratorSum, Finset.sum_range_succ, integratorStep, add_assoc]

/-- Inclusive cumulative tracking-error sum $\sum_{i=0}^k (r_i - y_i) \in \mathbb{R}^{l_y}$. -/
def integratorCumulativeSum (r y : ℕ → ny → ℝ) (k : ℕ) : ny → ℝ :=
  ∑ i ∈ Finset.range (k + 1), trackingError (r i) (y i)

/-- At step $k = 0$, the inclusive cumulative sum equals $r_0 - y_0$. -/
@[simp]
theorem integratorCumulativeSum_zero (r y : ℕ → ny → ℝ) :
    integratorCumulativeSum r y 0 = trackingError (r 0) (y 0) := by
  simp [integratorCumulativeSum]

/-- Step recursion for the inclusive cumulative tracking-error sum. -/
@[simp]
theorem integratorCumulativeSum_succ (r y : ℕ → ny → ℝ) (k : ℕ) :
    integratorCumulativeSum r y (k + 1) =
      integratorStep (integratorCumulativeSum r y k) (r (k + 1)) (y (k + 1)) := by
  simp only [integratorCumulativeSum, Finset.sum_range_succ, integratorStep]

/-- The inclusive cumulative sum $\sum_{i=0}^k e_i$ equals `integratorSum 0 r y (k + 1)`. -/
theorem integratorCumulativeSum_eq_integratorSum (r y : ℕ → ny → ℝ) (k : ℕ) :
    integratorCumulativeSum r y k = integratorSum 0 r y (k + 1) := by
  simp [integratorCumulativeSum, integratorSum]

/-! ### Augmented State and Block State-Space Matrices -/

/-- Augmented state vector $x_{\mathrm{a}, k} = \begin{bmatrix} x_k \\ q_k \end{bmatrix}
\in \mathbb{R}^{l_x + l_y}$ represented on the disjoint union index type `nx ⊕ ny`. -/
def augmentedState (x : nx → ℝ) (q : ny → ℝ) : nx ⊕ ny → ℝ :=
  Sum.elim x q

/-- Plant-state component of `augmentedState` at a left index `Sum.inl i`. -/
@[simp]
theorem augmentedState_inl (x : nx → ℝ) (q : ny → ℝ) (i : nx) :
    augmentedState x q (Sum.inl i) = x i :=
  rfl

/-- Integrator-state component of `augmentedState` at a right index `Sum.inr j`. -/
@[simp]
theorem augmentedState_inr (x : nx → ℝ) (q : ny → ℝ) (j : ny) :
    augmentedState x q (Sum.inr j) = q j :=
  rfl

/-- Restricting `augmentedState x q` to the plant indices `Sum.inl` recovers $x$. -/
@[simp]
theorem comp_inl_augmentedState (x : nx → ℝ) (q : ny → ℝ) :
    augmentedState x q ∘ Sum.inl = x :=
  rfl

/-- Restricting `augmentedState x q` to the integrator indices `Sum.inr` recovers $q$. -/
@[simp]
theorem comp_inr_augmentedState (x : nx → ℝ) (q : ny → ℝ) :
    augmentedState x q ∘ Sum.inr = q :=
  rfl

/-- Reassembling an augmented vector from its `Sum.inl` and `Sum.inr` components is the identity. -/
@[simp]
theorem augmentedState_comp_inl_comp_inr (xa : nx ⊕ ny → ℝ) :
    augmentedState (xa ∘ Sum.inl) (xa ∘ Sum.inr) = xa := by
  ext (i | j) <;> rfl

/-- The augmented state formed from zero plant and integrator vectors is zero. -/
@[simp]
theorem augmentedState_zero :
    augmentedState (0 : nx → ℝ) (0 : ny → ℝ) = 0 := by
  ext (i | j) <;> rfl

/-- `augmentedState` distributes over vector addition. -/
theorem augmentedState_add (x₁ x₂ : nx → ℝ) (q₁ q₂ : ny → ℝ) :
    augmentedState (x₁ + x₂) (q₁ + q₂) = augmentedState x₁ q₁ + augmentedState x₂ q₂ := by
  ext (i | j) <;> rfl

/-- `augmentedState` distributes over vector subtraction. -/
theorem augmentedState_sub (x₁ x₂ : nx → ℝ) (q₁ q₂ : ny → ℝ) :
    augmentedState (x₁ - x₂) (q₁ - q₂) = augmentedState x₁ q₁ - augmentedState x₂ q₂ := by
  ext (i | j) <;> rfl

/-- Augmented state transition matrix
$A_{\mathrm{a}} \stackrel{\triangle}{=} \begin{bmatrix} A & 0 \\ -C & I \end{bmatrix}$. -/
def augmentedA [DecidableEq ny]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) : Matrix (nx ⊕ ny) (nx ⊕ ny) ℝ :=
  Matrix.fromBlocks A 0 (-C) 1

/-- Augmented control input matrix
$B_{\mathrm{a}} \stackrel{\triangle}{=} \begin{bmatrix} B \\ 0 \end{bmatrix}$. -/
def augmentedB (B : Matrix nx nu ℝ) : Matrix (nx ⊕ ny) nu ℝ :=
  Sum.elim B 0

/-- Upper block entry of `augmentedB` at `Sum.inl i`. -/
@[simp]
theorem augmentedB_inl (B : Matrix nx nu ℝ) (i : nx) (j : nu) :
    (augmentedB B : Matrix (nx ⊕ ny) nu ℝ) (Sum.inl i) j = B i j :=
  rfl

/-- Lower block entry of `augmentedB` at `Sum.inr i`. -/
@[simp]
theorem augmentedB_inr (B : Matrix nx nu ℝ) (i : ny) (j : nu) :
    (augmentedB B : Matrix (nx ⊕ ny) nu ℝ) (Sum.inr i) j = 0 :=
  rfl

/-- Augmented reference input matrix
$B_{\mathrm{r}} \stackrel{\triangle}{=} \begin{bmatrix} 0 \\ I \end{bmatrix}$. -/
def augmentedBr [DecidableEq ny] : Matrix (nx ⊕ ny) ny ℝ :=
  Sum.elim 0 (1 : Matrix ny ny ℝ)

/-- Augmented output matrix
$C_{\mathrm{a}} \stackrel{\triangle}{=} \begin{bmatrix} C & 0 \end{bmatrix}$. -/
def augmentedC (C : Matrix ny nx ℝ) : Matrix ny (nx ⊕ ny) ℝ :=
  fun i j ↦ Sum.casesOn j (C i) (fun _ ↦ 0)

/-- Action of the augmented state matrix $A_{\mathrm{a}}$ on an augmented state vector
$\begin{bmatrix} x \\ q \end{bmatrix}$. -/
theorem augmentedA_mulVec [Fintype nx] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (x : nx → ℝ) (q : ny → ℝ) :
    augmentedA A C *ᵥ augmentedState x q = augmentedState (A *ᵥ x) (q - C *ᵥ x) := by
  ext (i | j)
  · simp [augmentedA, augmentedState, Matrix.mulVec, dotProduct]
  · simp [augmentedA, augmentedState, Matrix.mulVec, dotProduct, Matrix.one_apply,
      sub_eq_add_neg, add_comm]

/-- Action of the augmented control matrix $B_{\mathrm{a}}$ on a control input vector $u$. -/
theorem augmentedB_mulVec [Fintype nu] (B : Matrix nx nu ℝ) (u : nu → ℝ) :
    (augmentedB B : Matrix (nx ⊕ ny) nu ℝ) *ᵥ u = augmentedState (B *ᵥ u) 0 := by
  ext (i | j)
  · rfl
  · exact congr_fun (Matrix.zero_mulVec u) j

/-- Action of the augmented reference matrix $B_{\mathrm{r}}$ on a reference vector $r$. -/
theorem augmentedBr_mulVec [Fintype ny] [DecidableEq ny] (r : ny → ℝ) :
    (augmentedBr : Matrix (nx ⊕ ny) ny ℝ) *ᵥ r = augmentedState 0 r := by
  ext (i | j)
  · exact congr_fun (Matrix.zero_mulVec r) i
  · exact congr_fun (Matrix.one_mulVec r) j

/-- The augmented state vector $x_{\mathrm{a}, k} = \begin{bmatrix} x_k \\ q_k \end{bmatrix}$
satisfies the state equation
$x_{\mathrm{a}, k+1} = A_{\mathrm{a}} x_{\mathrm{a}, k} + B_{\mathrm{a}} u_k +
B_{\mathrm{r}} r_k$. -/
theorem augmented_state_step [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (x : nx → ℝ) (q : ny → ℝ) (u : nu → ℝ) (r : ny → ℝ) :
    augmentedState (A *ᵥ x + B *ᵥ u) (q + (r - C *ᵥ x)) =
      augmentedA A C *ᵥ augmentedState x q + augmentedB B *ᵥ u + augmentedBr *ᵥ r := by
  rw [augmentedA_mulVec, augmentedB_mulVec, augmentedBr_mulVec]
  ext (i | j)
  · simp [augmentedState]
  · simp [augmentedState]
    ring

/-- The plant output satisfies $y_k = C_{\mathrm{a}} x_{\mathrm{a}, k} = C x_k$. -/
@[simp]
theorem augmented_output_eq [Fintype nx] [Fintype ny]
    (C : Matrix ny nx ℝ) (x : nx → ℝ) (q : ny → ℝ) :
    augmentedC C *ᵥ augmentedState x q = C *ᵥ x := by
  ext i
  simp [augmentedC, augmentedState, Matrix.mulVec, dotProduct]

/-! ### Full-State Feedback with Integral Action and DMAC Control Law -/

/-- Full-state feedback with integral action (FSFI) control law
$u_k = K_x x_k + K_q q_k$. -/
def fsfiControlLaw [Fintype nx] [Fintype ny]
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ) (x : nx → ℝ) (q : ny → ℝ) : nu → ℝ :=
  Kx *ᵥ x + Kq *ᵥ q

/-- Unfolding lemma for `fsfiControlLaw`. -/
@[simp]
theorem fsfiControlLaw_apply [Fintype nx] [Fintype ny]
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ) (x : nx → ℝ) (q : ny → ℝ) :
    fsfiControlLaw Kx Kq x q = Kx *ᵥ x + Kq *ᵥ q :=
  rfl

/-- Dynamic Mode Adaptive Control (DMAC) control law update with additive probing noise:
$u_k = K_{\xi, k} \xi_k + K_{q, k} q_k + v_k$. -/
def dmacControlLaw [Fintype nx] [Fintype ny]
    (Kxi : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ)
    (xi : nx → ℝ) (q : ny → ℝ) (v : nu → ℝ) : nu → ℝ :=
  Kxi *ᵥ xi + Kq *ᵥ q + v

/-- The DMAC control law decomposes as the FSFI control law on $(\xi_k, q_k)$ plus the excitation
signal $v_k$. -/
theorem dmacControlLaw_eq_fsfiControlLaw_add [Fintype nx] [Fintype ny]
    (Kxi : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ)
    (xi : nx → ℝ) (q : ny → ℝ) (v : nu → ℝ) :
    dmacControlLaw Kxi Kq xi q v = fsfiControlLaw Kxi Kq xi q + v :=
  rfl

/-- When the probing noise $v_k$ vanishes, the DMAC control law reduces to the FSFI control law. -/
@[simp]
theorem dmacControlLaw_zero_noise [Fintype nx] [Fintype ny]
    (Kxi : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ)
    (xi : nx → ℝ) (q : ny → ℝ) :
    dmacControlLaw Kxi Kq xi q 0 = fsfiControlLaw Kxi Kq xi q :=
  add_zero _

/-- Augmented feedback gain matrix
$K_{\mathrm{a}} \stackrel{\triangle}{=} \begin{bmatrix} K_x & K_q \end{bmatrix}$. -/
def augmentedGain (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ) : Matrix nu (nx ⊕ ny) ℝ :=
  fun i j ↦ Sum.casesOn j (Kx i) (Kq i)

/-- Left block entry of `augmentedGain` at `Sum.inl j`. -/
@[simp]
theorem augmentedGain_inl (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ) (i : nu) (j : nx) :
    augmentedGain Kx Kq i (Sum.inl j) = Kx i j :=
  rfl

/-- Right block entry of `augmentedGain` at `Sum.inr j`. -/
@[simp]
theorem augmentedGain_inr (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ) (i : nu) (j : ny) :
    augmentedGain Kx Kq i (Sum.inr j) = Kq i j :=
  rfl

/-- Every augmented gain matrix $K \in \mathbb{R}^{l_u \times (l_x + l_y)}$ decomposes into
state and integrator gain blocks $K = \begin{bmatrix} K_x & K_q \end{bmatrix}$. -/
theorem augmentedGain_comp_inl_comp_inr (K : Matrix nu (nx ⊕ ny) ℝ) :
    augmentedGain (fun i j ↦ K i (Sum.inl j)) (fun i j ↦ K i (Sum.inr j)) = K := by
  ext i (j | j) <;> rfl

/-- The FSFI control law can be written in augmented form as
$u_k = K_x x_k + K_q q_k = K_{\mathrm{a}} x_{\mathrm{a}, k}$. -/
theorem fsfiControlLaw_eq_augmentedGain_mulVec [Fintype nx] [Fintype ny]
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ) (x : nx → ℝ) (q : ny → ℝ) :
    fsfiControlLaw Kx Kq x q = augmentedGain Kx Kq *ᵥ augmentedState x q := by
  ext i
  simp [fsfiControlLaw, augmentedGain, augmentedState, Matrix.mulVec, dotProduct]

/-- Closed-loop augmented state transition matrix
$A_{\mathrm{cl}} = A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}}$. -/
def closedLoopMatrix [Fintype nu] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ) : Matrix (nx ⊕ ny) (nx ⊕ ny) ℝ :=
  augmentedA A C + augmentedB B * augmentedGain Kx Kq

/-- Under the FSFI control law $u_k = K_{\mathrm{a}} x_{\mathrm{a}, k}$, the open-loop augmented
update $A_{\mathrm{a}} x_{\mathrm{a}, k} + B_{\mathrm{a}} u_k + B_{\mathrm{r}} r_k$ simplifies to
$(A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}}) x_{\mathrm{a}, k} + B_{\mathrm{r}} r_k$. -/
theorem closedLoop_augmented_step [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ)
    (x : nx → ℝ) (q : ny → ℝ) (r : ny → ℝ) :
    augmentedA A C *ᵥ augmentedState x q + augmentedB B *ᵥ fsfiControlLaw Kx Kq x q +
        augmentedBr *ᵥ r =
      closedLoopMatrix A B C Kx Kq *ᵥ augmentedState x q + augmentedBr *ᵥ r := by
  rw [fsfiControlLaw_eq_augmentedGain_mulVec, closedLoopMatrix, Matrix.add_mulVec,
    Matrix.mulVec_mulVec]

/-- Complete one-step closed-loop augmented state transition:
$\begin{bmatrix} A x_k + B (K_x x_k + K_q q_k) \\ q_k + (r_k - C x_k) \end{bmatrix}
= (A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}}) x_{\mathrm{a}, k} + B_{\mathrm{r}} r_k$. -/
theorem closedLoop_state_step [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ)
    (x : nx → ℝ) (q : ny → ℝ) (r : ny → ℝ) :
    augmentedState (A *ᵥ x + B *ᵥ fsfiControlLaw Kx Kq x q) (q + (r - C *ᵥ x)) =
      closedLoopMatrix A B C Kx Kq *ᵥ augmentedState x q + augmentedBr *ᵥ r := by
  rw [augmented_state_step, closedLoop_augmented_step]

/-- Closed-loop augmented state trajectory $x_{\mathrm{a}, k}$ generated recursively by
$x_{\mathrm{a}, k+1} = (A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}}) x_{\mathrm{a}, k}
+ B_{\mathrm{r}} r_k$ from initial state
$x_{\mathrm{a}, 0} = \begin{bmatrix} x_0 \\ q_0 \end{bmatrix}$. -/
def closedLoopTrajectory [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ)
    (x0 : nx → ℝ) (q0 : ny → ℝ) (r : ℕ → ny → ℝ) : ℕ → nx ⊕ ny → ℝ
  | 0 => augmentedState x0 q0
  | k + 1 =>
      closedLoopMatrix A B C Kx Kq *ᵥ closedLoopTrajectory A B C Kx Kq x0 q0 r k +
        augmentedBr *ᵥ r k

/-- Initial value of `closedLoopTrajectory` at $k = 0$. -/
@[simp]
theorem closedLoopTrajectory_zero [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ)
    (x0 : nx → ℝ) (q0 : ny → ℝ) (r : ℕ → ny → ℝ) :
    closedLoopTrajectory A B C Kx Kq x0 q0 r 0 = augmentedState x0 q0 :=
  rfl

/-- One-step recursion for `closedLoopTrajectory` at $k + 1$. -/
@[simp]
theorem closedLoopTrajectory_succ [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ)
    (x0 : nx → ℝ) (q0 : ny → ℝ) (r : ℕ → ny → ℝ) (k : ℕ) :
    closedLoopTrajectory A B C Kx Kq x0 q0 r (k + 1) =
      closedLoopMatrix A B C Kx Kq *ᵥ closedLoopTrajectory A B C Kx Kq x0 q0 r k +
        augmentedBr *ᵥ r k :=
  rfl

/-! ### Discrete-Time Schur Stability and Stabilizability -/

/-- A square matrix $M$ is discrete-time Schur stable if its powers converge to zero:
$\lim_{k \to \infty} M^k = 0$. -/
def IsSchurStable {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : Prop :=
  Tendsto (fun k : ℕ ↦ M ^ k) atTop (nhds 0)

/-- Defining equivalence for `IsSchurStable`. -/
theorem isSchurStable_iff {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    IsSchurStable M ↔ Tendsto (fun k : ℕ ↦ M ^ k) atTop (nhds 0) :=
  Iff.rfl

/-- Any nilpotent matrix ($M^N = 0$, corresponding to a deadbeat discrete-time closed-loop system)
is Schur stable. -/
theorem isSchurStable_of_pow_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {N : ℕ} (hM : M ^ N = 0) : IsSchurStable M := by
  rw [IsSchurStable]
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, hM, zero_mul]

/-- A matrix pair $(A, B)$ is discrete-time stabilizable if there exists a feedback gain matrix $K$
such that $A + B K$ is Schur stable. -/
def IsStabilizable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  ∃ K : Matrix m n ℝ, IsSchurStable (A + B * K)

/-- Defining equivalence for `IsStabilizable`. -/
theorem isStabilizable_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsStabilizable A B ↔ ∃ K : Matrix m n ℝ, IsSchurStable (A + B * K) :=
  Iff.rfl

/-- If the augmented pair $(A_{\mathrm{a}}, B_{\mathrm{a}})$ is stabilizable, then there exist
state and integrator feedback gains $K_x$ and $K_q$ such that the closed-loop augmented matrix
$A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}}$ is Schur stable. -/
theorem exists_augmentedGain_isSchurStable_of_isStabilizable
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (hStab : IsStabilizable (augmentedA A C) (augmentedB B)) :
    ∃ (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ),
      IsSchurStable (closedLoopMatrix A B C Kx Kq) := by
  rcases hStab with ⟨K, hK⟩
  refine ⟨fun i j ↦ K i (Sum.inl j), fun i j ↦ K i (Sum.inr j), ?_⟩
  simpa only [closedLoopMatrix, augmentedGain_comp_inl_comp_inr] using hK

/-- Entrywise matrix convergence implies convergence of matrix-vector products. -/
theorem tendsto_mulVec_of_tendsto {n m : Type*} [Fintype m]
    {F : ℕ → Matrix n m ℝ} {N : Matrix n m ℝ}
    (hF : Tendsto F atTop (nhds N)) (v : m → ℝ) :
    Tendsto (fun k ↦ F k *ᵥ v) atTop (nhds (N *ᵥ v)) :=
  ((continuous_id.matrix_mulVec continuous_const).tendsto N).comp hF

/-- If $M$ is Schur stable, then $\lim_{k \to \infty} M^k v = 0$ for every vector $v$. -/
theorem IsSchurStable.tendsto_pow_mulVec_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsSchurStable M) (v : n → ℝ) :
    Tendsto (fun k : ℕ ↦ (M ^ k) *ᵥ v) atTop (nhds 0) := by
  have h := tendsto_mulVec_of_tendsto hM v
  rwa [Matrix.zero_mulVec] at h

/-- If $M$ is Schur stable, then $I - M$ has injective matrix-vector multiplication: any fixed point
$M v = v$ satisfies $v = M^k v \to 0$, so $v = 0$. -/
theorem IsSchurStable.mulVec_one_sub_injective {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsSchurStable M) :
    Function.Injective (1 - M).mulVec := by
  intro u w huw
  have hsub : (1 - M) *ᵥ (u - w) = 0 := by
    rw [Matrix.mulVec_sub, huw, sub_self]
  have hfix : M *ᵥ (u - w) = u - w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ (u - w) = u - w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hfix]
  have hlim0 : Tendsto (fun k : ℕ ↦ (M ^ k) *ᵥ (u - w)) atTop (nhds 0) :=
    hM.tendsto_pow_mulVec_zero (u - w)
  have hlimc : Tendsto (fun k : ℕ ↦ (M ^ k) *ᵥ (u - w)) atTop (nhds (u - w)) := by
    simpa only [hpow] using tendsto_const_nhds
  have heq : u - w = 0 := tendsto_nhds_unique hlimc hlim0
  exact sub_eq_zero.mp heq

/-- If $M$ is Schur stable, then $I - M$ is invertible (`IsUnit (1 - M)`). -/
theorem IsSchurStable.isUnit_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsSchurStable M) :
    IsUnit (1 - M) :=
  Matrix.mulVec_injective_iff_isUnit.mp hM.mulVec_one_sub_injective

/-- If $M$ is Schur stable, then $\det(I - M)$ is a unit in $\mathbb{R}$. -/
theorem IsSchurStable.isUnit_det_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsSchurStable M) :
    IsUnit (1 - M).det :=
  (Matrix.isUnit_iff_isUnit_det (1 - M)).mp hM.isUnit_one_sub

/-! ### Constant-Reference Equilibrium and Asymptotic Tracking -/

/-- Equilibrium augmented state
$x_{\mathrm{a}}^* = (I - (A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}}))^{-1} B_{\mathrm{r}} r$
for a constant reference command $r \in \mathbb{R}^{l_y}$. -/
noncomputable def equilibriumAugmentedState
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ) (r : ny → ℝ) : nx ⊕ ny → ℝ :=
  (1 - closedLoopMatrix A B C Kx Kq)⁻¹ *ᵥ (augmentedBr *ᵥ r)

/-- Plant-state component $x^* \in \mathbb{R}^{l_x}$ of the equilibrium augmented state
$x_{\mathrm{a}}^* = \begin{bmatrix} x^* \\ q^* \end{bmatrix}$. -/
noncomputable def equilibriumState
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ) (r : ny → ℝ) : nx → ℝ :=
  equilibriumAugmentedState A B C Kx Kq r ∘ Sum.inl

/-- Integrator-state component $q^* \in \mathbb{R}^{l_y}$ of the equilibrium augmented state
$x_{\mathrm{a}}^* = \begin{bmatrix} x^* \\ q^* \end{bmatrix}$. -/
noncomputable def equilibriumIntegrator
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ) (r : ny → ℝ) : ny → ℝ :=
  equilibriumAugmentedState A B C Kx Kq r ∘ Sum.inr

/-- Reassembling the equilibrium plant state $x^*$ and equilibrium integrator state $q^*$ gives
the equilibrium augmented state $x_{\mathrm{a}}^*$. -/
@[simp]
theorem augmentedState_equilibrium_eq
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Kx : Matrix nu nx ℝ) (Kq : Matrix nu ny ℝ) (r : ny → ℝ) :
    augmentedState (equilibriumState A B C Kx Kq r) (equilibriumIntegrator A B C Kx Kq r) =
      equilibriumAugmentedState A B C Kx Kq r :=
  augmentedState_comp_inl_comp_inr _

/-- When $A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}}$ is Schur stable, the equilibrium augmented
state $x_{\mathrm{a}}^*$ satisfies the fixed-point equation
$x_{\mathrm{a}}^* = (A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}}) x_{\mathrm{a}}^*
+ B_{\mathrm{r}} r$. -/
theorem equilibriumAugmentedState_fixed_point
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nu ℝ} {C : Matrix ny nx ℝ}
    {Kx : Matrix nu nx ℝ} {Kq : Matrix nu ny ℝ}
    (hSchur : IsSchurStable (closedLoopMatrix A B C Kx Kq)) (r : ny → ℝ) :
    closedLoopMatrix A B C Kx Kq *ᵥ equilibriumAugmentedState A B C Kx Kq r + augmentedBr *ᵥ r =
      equilibriumAugmentedState A B C Kx Kq r := by
  have hmul : (1 - closedLoopMatrix A B C Kx Kq) *ᵥ equilibriumAugmentedState A B C Kx Kq r =
      augmentedBr *ᵥ r := by
    unfold equilibriumAugmentedState
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSchur.isUnit_det_one_sub,
      Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmul
  rw [← hmul, add_sub_cancel]

/-- At the closed-loop equilibrium $x_{\mathrm{a}}^* = \begin{bmatrix} x^* \\ q^* \end{bmatrix}$,
the equilibrium output equals the constant reference command: $C x^* = r$. -/
theorem output_equilibriumState_eq
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nu ℝ} {C : Matrix ny nx ℝ}
    {Kx : Matrix nu nx ℝ} {Kq : Matrix nu ny ℝ}
    (hSchur : IsSchurStable (closedLoopMatrix A B C Kx Kq)) (r : ny → ℝ) :
    C *ᵥ equilibriumState A B C Kx Kq r = r := by
  have hfp := equilibriumAugmentedState_fixed_point hSchur r
  rw [← augmentedState_equilibrium_eq A B C Kx Kq r] at hfp
  rw [← closedLoop_state_step] at hfp
  ext j
  have hj := congr_fun hfp (Sum.inr j)
  simp only [augmentedState_inr, Pi.add_apply, Pi.sub_apply] at hj
  linarith

/-- Under constant reference $r$, the deviation of the closed-loop augmented state from
equilibrium propagates as
$x_{\mathrm{a}, k} - x_{\mathrm{a}}^* = (A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}})^k
(x_{\mathrm{a}, 0} - x_{\mathrm{a}}^*)$. -/
theorem augmentedState_sub_equilibrium_eq_pow
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nu ℝ} {C : Matrix ny nx ℝ}
    {Kx : Matrix nu nx ℝ} {Kq : Matrix nu ny ℝ} {r : ny → ℝ}
    (hSchur : IsSchurStable (closedLoopMatrix A B C Kx Kq))
    {x : ℕ → nx → ℝ} {q : ℕ → ny → ℝ}
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ fsfiControlLaw Kx Kq (x k) (q k))
    (hq : ∀ k, q (k + 1) = q k + (r - C *ᵥ x k)) (k : ℕ) :
    augmentedState (x k) (q k) - equilibriumAugmentedState A B C Kx Kq r =
      (closedLoopMatrix A B C Kx Kq ^ k) *ᵥ
        (augmentedState (x 0) (q 0) - equilibriumAugmentedState A B C Kx Kq r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      augmentedState (x (k + 1)) (q (k + 1)) - equilibriumAugmentedState A B C Kx Kq r
        = (closedLoopMatrix A B C Kx Kq *ᵥ augmentedState (x k) (q k) + augmentedBr *ᵥ r) -
            (closedLoopMatrix A B C Kx Kq *ᵥ equilibriumAugmentedState A B C Kx Kq r +
              augmentedBr *ᵥ r) := by
          rw [hx k, hq k, closedLoop_state_step]
          congr 1
          exact (equilibriumAugmentedState_fixed_point hSchur r).symm
      _ = closedLoopMatrix A B C Kx Kq *ᵥ
            (augmentedState (x k) (q k) - equilibriumAugmentedState A B C Kx Kq r) := by
          rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
      _ = (closedLoopMatrix A B C Kx Kq ^ (k + 1)) *ᵥ
            (augmentedState (x 0) (q 0) - equilibriumAugmentedState A B C Kx Kq r) := by
          rw [ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- **Step 1 of constant-reference asymptotic tracking**: if
$A_{\mathrm{a}} + B_{\mathrm{a}} K_{\mathrm{a}}$ is Schur stable and $r_k = r$ is constant, then
the augmented state $x_{\mathrm{a}, k}$ converges to the constant equilibrium $x_{\mathrm{a}}^*$. -/
theorem tendsto_augmentedState_equilibrium
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nu ℝ} {C : Matrix ny nx ℝ}
    {Kx : Matrix nu nx ℝ} {Kq : Matrix nu ny ℝ} {r : ny → ℝ}
    (hSchur : IsSchurStable (closedLoopMatrix A B C Kx Kq))
    {x : ℕ → nx → ℝ} {q : ℕ → ny → ℝ}
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ fsfiControlLaw Kx Kq (x k) (q k))
    (hq : ∀ k, q (k + 1) = q k + (r - C *ᵥ x k)) :
    Tendsto (fun k ↦ augmentedState (x k) (q k)) atTop
      (nhds (equilibriumAugmentedState A B C Kx Kq r)) := by
  have hdiff : Tendsto
      (fun k ↦ augmentedState (x k) (q k) - equilibriumAugmentedState A B C Kx Kq r)
      atTop (nhds 0) := by
    have hpow : (fun k ↦ augmentedState (x k) (q k) - equilibriumAugmentedState A B C Kx Kq r) =
        fun k ↦ (closedLoopMatrix A B C Kx Kq ^ k) *ᵥ
          (augmentedState (x 0) (q 0) - equilibriumAugmentedState A B C Kx Kq r) :=
      funext (augmentedState_sub_equilibrium_eq_pow hSchur hx hq)
    rw [hpow]
    exact hSchur.tendsto_pow_mulVec_zero _
  have hsum := hdiff.add (tendsto_const_nhds (x := equilibriumAugmentedState A B C Kx Kq r))
  simpa only [sub_add_cancel, zero_add] using hsum

/-- The plant state trajectory $x_k$ converges to the equilibrium plant state $x^*$. -/
theorem tendsto_state_equilibrium
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nu ℝ} {C : Matrix ny nx ℝ}
    {Kx : Matrix nu nx ℝ} {Kq : Matrix nu ny ℝ} {r : ny → ℝ}
    (hSchur : IsSchurStable (closedLoopMatrix A B C Kx Kq))
    {x : ℕ → nx → ℝ} {q : ℕ → ny → ℝ}
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ fsfiControlLaw Kx Kq (x k) (q k))
    (hq : ∀ k, q (k + 1) = q k + (r - C *ᵥ x k)) :
    Tendsto x atTop (nhds (equilibriumState A B C Kx Kq r)) := by
  have hxa := tendsto_augmentedState_equilibrium hSchur hx hq
  rw [tendsto_pi_nhds] at hxa ⊢
  intro i
  exact hxa (Sum.inl i)

/-- **Step 2 of constant-reference asymptotic tracking**: convergence of the augmented state
$x_{\mathrm{a}, k} \to x_{\mathrm{a}}^*$ implies that the integrator state $q_k$ converges to the
constant equilibrium $q^*$. -/
theorem tendsto_integrator_equilibrium
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nu ℝ} {C : Matrix ny nx ℝ}
    {Kx : Matrix nu nx ℝ} {Kq : Matrix nu ny ℝ} {r : ny → ℝ}
    (hSchur : IsSchurStable (closedLoopMatrix A B C Kx Kq))
    {x : ℕ → nx → ℝ} {q : ℕ → ny → ℝ}
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ fsfiControlLaw Kx Kq (x k) (q k))
    (hq : ∀ k, q (k + 1) = q k + (r - C *ᵥ x k)) :
    Tendsto q atTop (nhds (equilibriumIntegrator A B C Kx Kq r)) := by
  have hxa := tendsto_augmentedState_equilibrium hSchur hx hq
  rw [tendsto_pi_nhds] at hxa ⊢
  intro j
  exact hxa (Sum.inr j)

/-- **Step 3 of constant-reference asymptotic tracking**: convergence of the integrator state
$q_k \to q^*$ implies that the tracking error $e_k = r - C x_k = q_{k+1} - q_k$ converges to $0$. -/
theorem tendsto_trackingError_zero
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nu ℝ} {C : Matrix ny nx ℝ}
    {Kx : Matrix nu nx ℝ} {Kq : Matrix nu ny ℝ} {r : ny → ℝ}
    (hSchur : IsSchurStable (closedLoopMatrix A B C Kx Kq))
    {x : ℕ → nx → ℝ} {q : ℕ → ny → ℝ}
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ fsfiControlLaw Kx Kq (x k) (q k))
    (hq : ∀ k, q (k + 1) = q k + (r - C *ᵥ x k)) :
    Tendsto (fun k ↦ trackingError r (C *ᵥ x k)) atTop (nhds 0) := by
  have hq_lim := tendsto_integrator_equilibrium hSchur hx hq
  have hq_succ : Tendsto (fun k ↦ q (k + 1)) atTop
      (nhds (equilibriumIntegrator A B C Kx Kq r)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hq_lim
  have hdiff := hq_succ.sub hq_lim
  rw [sub_self] at hdiff
  have herr : (fun k ↦ q (k + 1) - q k) = (fun k ↦ trackingError r (C *ᵥ x k)) := by
    ext k j
    simp [hq k, trackingError]
  rwa [herr] at hdiff

/-- **Step 4 of constant-reference asymptotic tracking**: convergence of the tracking error
$e_k = r - y_k \to 0$ implies that the plant output $y_k = C x_k$ converges to the constant
reference command $r$. -/
theorem tendsto_output_reference
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nu ℝ} {C : Matrix ny nx ℝ}
    {Kx : Matrix nu nx ℝ} {Kq : Matrix nu ny ℝ} {r : ny → ℝ}
    (hSchur : IsSchurStable (closedLoopMatrix A B C Kx Kq))
    {x : ℕ → nx → ℝ} {q : ℕ → ny → ℝ}
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ fsfiControlLaw Kx Kq (x k) (q k))
    (hq : ∀ k, q (k + 1) = q k + (r - C *ᵥ x k)) :
    Tendsto (fun k ↦ C *ᵥ x k) atTop (nhds r) := by
  have herr := tendsto_trackingError_zero hSchur hx hq
  have hsub := (tendsto_const_nhds (x := r)).sub herr
  simpa only [trackingError, sub_sub_cancel, sub_zero] using hsub

/-! ### Concrete Non-Degenerate Intended-Domain Witness -/

/-- Non-zero scalar open-loop plant matrix $A = [1] \in \mathbb{R}^{1 \times 1}$. -/
def fsfiWitnessA : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ 1

/-- Non-zero scalar control input matrix $B = [1] \in \mathbb{R}^{1 \times 1}$. -/
def fsfiWitnessB : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ 1

/-- Non-zero scalar output matrix $C = [1] \in \mathbb{R}^{1 \times 1}$. -/
def fsfiWitnessC : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ 1

/-- Non-zero state feedback gain $K_x = [-2] \in \mathbb{R}^{1 \times 1}$. -/
def fsfiWitnessKx : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ -2

/-- Non-zero integral feedback gain $K_q = [1] \in \mathbb{R}^{1 \times 1}$. -/
def fsfiWitnessKq : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ 1

/-- The witness plant matrix $A$ is non-zero. -/
theorem fsfiWitnessA_ne_zero : fsfiWitnessA ≠ 0 := by
  intro h
  have h00 : fsfiWitnessA 0 0 = 0 := congr_fun (congr_fun h 0) 0
  norm_num [fsfiWitnessA] at h00

/-- The witness control matrix $B$ is non-zero. -/
theorem fsfiWitnessB_ne_zero : fsfiWitnessB ≠ 0 := by
  intro h
  have h00 : fsfiWitnessB 0 0 = 0 := congr_fun (congr_fun h 0) 0
  norm_num [fsfiWitnessB] at h00

/-- The witness output matrix $C$ is non-zero. -/
theorem fsfiWitnessC_ne_zero : fsfiWitnessC ≠ 0 := by
  intro h
  have h00 : fsfiWitnessC 0 0 = 0 := congr_fun (congr_fun h 0) 0
  norm_num [fsfiWitnessC] at h00

/-- The witness state feedback gain $K_x$ is non-zero. -/
theorem fsfiWitnessKx_ne_zero : fsfiWitnessKx ≠ 0 := by
  intro h
  have h00 : fsfiWitnessKx 0 0 = 0 := congr_fun (congr_fun h 0) 0
  norm_num [fsfiWitnessKx] at h00

/-- The witness integral feedback gain $K_q$ is non-zero. -/
theorem fsfiWitnessKq_ne_zero : fsfiWitnessKq ≠ 0 := by
  intro h
  have h00 : fsfiWitnessKq 0 0 = 0 := congr_fun (congr_fun h 0) 0
  norm_num [fsfiWitnessKq] at h00

/-- The closed-loop augmented matrix for the witness plant and FSFI gains is the non-zero
$2 \times 2$ deadbeat matrix $\begin{bmatrix} -1 & 1 \\ -1 & 1 \end{bmatrix}$ whose square is
zero. -/
theorem fsfiWitness_closedLoopMatrix_sq_eq_zero :
    closedLoopMatrix fsfiWitnessA fsfiWitnessB fsfiWitnessC
      fsfiWitnessKx fsfiWitnessKq ^ 2 = 0 := by
  ext (i | i) (j | j) <;>
    fin_cases i <;> fin_cases j <;>
    simp [sq, closedLoopMatrix, augmentedA,
      fsfiWitnessA, fsfiWitnessB, fsfiWitnessC, fsfiWitnessKx, fsfiWitnessKq,
      Matrix.mul_apply, Fintype.sum_sum_type] <;>
    norm_num

/-- The witness closed-loop augmented matrix is Schur stable. -/
theorem fsfiWitness_isSchurStable :
    IsSchurStable
      (closedLoopMatrix fsfiWitnessA fsfiWitnessB fsfiWitnessC fsfiWitnessKx fsfiWitnessKq) :=
  isSchurStable_of_pow_eq_zero fsfiWitness_closedLoopMatrix_sq_eq_zero

/-- The witness augmented pair $(A_{\mathrm{a}}, B_{\mathrm{a}})$ is stabilizable. -/
theorem fsfiWitness_isStabilizable :
    IsStabilizable (augmentedA fsfiWitnessA fsfiWitnessC) (augmentedB fsfiWitnessB) :=
  ⟨augmentedGain fsfiWitnessKx fsfiWitnessKq, fsfiWitness_isSchurStable⟩

/-- Non-vacuity and asymptotic reference tracking for the concrete FSFI witness plant: for every
constant reference command $r \in \mathbb{R}^1$ and any closed-loop trajectory $(x_k, q_k)$,
the output $y_k = C x_k$ converges to $r$. -/
theorem fsfiWitness_tendsto_output_reference
    (r : Fin 1 → ℝ) {x q : ℕ → Fin 1 → ℝ}
    (hx : ∀ k, x (k + 1) =
      fsfiWitnessA *ᵥ x k + fsfiWitnessB *ᵥ fsfiControlLaw fsfiWitnessKx fsfiWitnessKq (x k) (q k))
    (hq : ∀ k, q (k + 1) = q k + (r - fsfiWitnessC *ᵥ x k)) :
    Tendsto (fun k ↦ fsfiWitnessC *ᵥ x k) atTop (nhds r) :=
  tendsto_output_reference fsfiWitness_isSchurStable hx hq

end Papers.arxiv_2505_11844
