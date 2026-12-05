module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Fabio Pasqualetti,
   "Dynamics-aware Diffusion Models for Planning and Control", arXiv:2504.00236 (v1),
   https://arxiv.org/abs/2504.00236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00236.ProjectionDenoising

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Block Hankel Matrices, Willems' Fundamental Lemma, and Algorithm 2

This module formalizes the data-driven trajectory representation and dynamics-aware denoising
algorithm for unknown LTI models from Subsection III.B of Gadginmath and Pasqualetti
(`arXiv:2504.00236v1`) under standard Lean axioms:

1. **Block Hankel matrices and persistency of excitation**: block Hankel matrices $H_L(w)$,
   input and state Hankel matrices $H_T(u)$ and $H_{T+1}(x)$, stacked trajectory Hankel matrix
   $\mathcal{H}_T(x, u)$, and persistency of excitation (`IsPersistentlyExciting`) with its
   left-annihilator characterization.
2. **Willems' Fundamental Lemma**: behavioral factorization
   $\mathcal{H}_T(x, u) = \mathcal{F}\, \mathcal{H}^{\mathrm{param}}_T(x, u)$, full-image
   completeness $\mathrm{im}(\mathcal{H}_T(x, u)) = \mathrm{im}(\mathcal{F})$ under
   controllability of $(A, B)$ and persistency of excitation of order $T + n$ (proved via
   Cayley–Hamilton elimination), and a controllable counterexample showing order $T$ alone fails.
3. **Hankel projector and Algorithm 2**: Moore–Penrose projection onto $\mathrm{im}(\mathcal{H}_T)$,
   empirical least-squares optimality for noisy data, Algorithm 2 (`unknownDynamicsDenoiseIter`),
   and exact trajectory equivalence with Algorithm 1 (`knownDynamicsDenoiseIter`).
4. **Coordinate-linearizable nonlinear systems (Remark 1)**: admissibility of inverse-transformed
   trajectories under state diffeomorphisms $\Phi$ and input transformations $\Psi$.

## Main declarations

- `Papers.arxiv_2504_00236.blockHankelMat`, `Papers.arxiv_2504_00236.inputHankelMat`,
  `Papers.arxiv_2504_00236.stateHankelMat`, `Papers.arxiv_2504_00236.trajectoryHankelMat`,
  `Papers.arxiv_2504_00236.paramHankelMat`
- `Papers.arxiv_2504_00236.IsPersistentlyExciting`,
  `Papers.arxiv_2504_00236.isPersistentlyExciting_iff_forall_dotProduct`
- `Papers.arxiv_2504_00236.trajectoryHankelMat_eq_behaviorMat_mul`,
  `Papers.arxiv_2504_00236.range_trajectoryHankelMat_le`,
  `Papers.arxiv_2504_00236.willems_fundamental_lemma`,
  `Papers.arxiv_2504_00236.not_willems_of_order_T_only`
- `Papers.arxiv_2504_00236.hankelCLM`, `Papers.arxiv_2504_00236.hankelSubspace`,
  `Papers.arxiv_2504_00236.hankelProjector`,
  `Papers.arxiv_2504_00236.norm_sub_hankelProjector_le`,
  `Papers.arxiv_2504_00236.hankelSubspace_eq_admissibleSubspace`,
  `Papers.arxiv_2504_00236.hankelProjector_eq_behaviorProjector`
- `Papers.arxiv_2504_00236.unknownDynamicsDenoiseStep`,
  `Papers.arxiv_2504_00236.unknownDynamicsDenoiseIter`,
  `Papers.arxiv_2504_00236.unknownDynamicsDenoiseIter_eq_knownDynamicsDenoiseIter`,
  `Papers.arxiv_2504_00236.algo_2_admissible_trajectory`,
  `Papers.arxiv_2504_00236.algo_2_max_likelihood_trajectory`
- `Papers.arxiv_2504_00236.nonlinear_admissible_of_lifted_admissible`,
  `Papers.arxiv_2504_00236.algo_2_nonlinear_admissible_trajectory`

## Source correspondence

- `main.tex` (Subsection III.B, lines 379–446):
  - Equations (13)–(15) ($H_T(u)$, $H_{T+1}(x)$, and
    $\tau = [H_{T+1}(x)^\top \ H_T(u)^\top]^\top g$):
    `blockHankelMat`, `inputHankelMat`, `stateHankelMat`, `trajectoryHankelMat`,
    `IsPersistentlyExciting`, `willems_fundamental_lemma`.
  - Equations `\label{eqn:projection_unknown}`, and
    Algorithm 2:
    `hankelCLM`, `hankelProjector`, `norm_sub_hankelProjector_le`, `unknownDynamicsDenoiseStep`,
    `unknownDynamicsDenoiseIter`.
  - Carryover of Lemma 1 and Theorem 1 to unknown dynamics (line 443):
    `hankelProjector_eq_behaviorProjector`,
    `unknownDynamicsDenoiseIter_eq_knownDynamicsDenoiseIter`,
    `algo_2_admissible_trajectory`, `algo_2_max_likelihood_trajectory`.
  - Remark 1 (`Nonlinear systems and predictive control`, lines 444–446):
    `nonlinear_admissible_of_lifted_admissible`, `algo_2_nonlinear_admissible_trajectory`.

## Formalization Notes

- In `main.tex` (Subsection III.B, line 380), persistency of
  excitation is stated at order $T$ rather than order $T + n$, where $n$ is the state dimension;
  `not_willems_of_order_T_only` constructs a controllable $2$-state, $1$-input counterexample at
  $T = S = 1$ where $H_1(u) = [1]$ has full row rank yet $\mathrm{im}(\mathcal{H}_1(x, u)) \neq
  \mathrm{im}(\mathcal{F})$.
- In Equations (13)–(15) (lines 383–395), the last column of $H_T(u)$ is indexed up to $S$ (giving
  $S - T + 1$ columns $c \in \{0, \dots, S - T\}$) and $g \in \mathbb{R}^{S - T + 1}$ rather than
  $g \in \mathbb{R}^{n(T+1) + mT}$.
-/

@[expose] public section

namespace Papers.arxiv_2504_00236

open scoped Matrix
open MeasureTheory

/-! ### Block Hankel matrices and persistency of excitation -/

section HankelDefinitions

variable {n m : ℕ}

/-- Block Hankel matrix $H_L(w) \in \mathbb{R}^{(Ld) \times N}$ with $L$ block rows and $N$
columns whose $(r, c)$-th block is $w(r + c) \in \mathbb{R}^d$. -/
def blockHankelMat {d : ℕ} (w : ℕ → Fin d → ℝ) (L N : ℕ) :
    Matrix (Fin L × Fin d) (Fin N) ℝ :=
  Matrix.of fun (r, i) c ↦ w (r.1 + c.1) i

@[simp, grind =]
lemma blockHankelMat_apply {d : ℕ} (w : ℕ → Fin d → ℝ) (L N : ℕ)
    (r : Fin L) (i : Fin d) (c : Fin N) :
    blockHankelMat w L N (r, i) c = w (r.1 + c.1) i := rfl

/-- Control input Hankel matrix $H_T(u) \in \mathbb{R}^{(mT) \times (S - T + 1)}$. -/
def inputHankelMat (u : ℕ → Fin m → ℝ) (T S : ℕ) :
    Matrix (ControlSeqIdx T m) (Fin (S - T + 1)) ℝ :=
  blockHankelMat u T (S - T + 1)

@[simp, grind =]
lemma inputHankelMat_apply (u : ℕ → Fin m → ℝ) (T S : ℕ)
    (r : Fin T) (k : Fin m) (c : Fin (S - T + 1)) :
    inputHankelMat u T S (r, k) c = u (r.1 + c.1) k := rfl

/-- State trajectory Hankel matrix $H_{T+1}(x) \in \mathbb{R}^{n(T+1) \times (S - T + 1)}$. -/
def stateHankelMat (x : ℕ → Fin n → ℝ) (T S : ℕ) :
    Matrix (StateSeqIdx T n) (Fin (S - T + 1)) ℝ :=
  blockHankelMat x (T + 1) (S - T + 1)

@[simp, grind =]
lemma stateHankelMat_apply (x : ℕ → Fin n → ℝ) (T S : ℕ)
    (r : Fin (T + 1)) (i : Fin n) (c : Fin (S - T + 1)) :
    stateHankelMat x T S (r, i) c = x (r.1 + c.1) i := rfl

/-- Stacked trajectory Hankel matrix
$\mathcal{H}_T(x, u) = \begin{bmatrix} H_{T+1}(x) \\ H_T(u) \end{bmatrix} \in
\mathbb{R}^{(n(T+1) + mT) \times (S - T + 1)}$ from Equations (14)–(15). -/
def trajectoryHankelMat (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ) :
    Matrix (TrajIdx T n m) (Fin (S - T + 1)) ℝ :=
  Matrix.of fun idx c ↦
    match idx with
    | Sum.inl r => stateHankelMat x T S r c
    | Sum.inr r => inputHankelMat u T S r c

@[simp, grind =]
lemma trajectoryHankelMat_apply_inl (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ)
    (r : Fin (T + 1)) (i : Fin n) (c : Fin (S - T + 1)) :
    trajectoryHankelMat x u T S (Sum.inl (r, i)) c = x (r.1 + c.1) i := rfl

@[simp, grind =]
lemma trajectoryHankelMat_apply_inr (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ)
    (r : Fin T) (k : Fin m) (c : Fin (S - T + 1)) :
    trajectoryHankelMat x u T S (Sum.inr (r, k)) c = u (r.1 + c.1) k := rfl

/-- Parameter Hankel matrix
$\mathcal{H}^{\mathrm{param}}_T(x, u) \in \mathbb{R}^{(n + mT) \times (S - T + 1)}$
whose $c$-th column packs initial state $x(c)$ and input window $u(c : c + T - 1)$. -/
def paramHankelMat (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ) :
    Matrix (ParamIdx T n m) (Fin (S - T + 1)) ℝ :=
  Matrix.of fun idx c ↦
    match idx with
    | Sum.inl i => x c.1 i
    | Sum.inr (s, k) => u (s.1 + c.1) k

@[simp, grind =]
lemma paramHankelMat_apply_inl (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ)
    (i : Fin n) (c : Fin (S - T + 1)) :
    paramHankelMat x u T S (Sum.inl i) c = x c.1 i := rfl

@[simp, grind =]
lemma paramHankelMat_apply_inr (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ)
    (s : Fin T) (k : Fin m) (c : Fin (S - T + 1)) :
    paramHankelMat x u T S (Sum.inr (s, k)) c = u (s.1 + c.1) k := rfl

/-- A control sequence $u$ over horizon $S$ is **persistently exciting of order $L$** if
$H_L(u) \in \mathbb{R}^{(mL) \times (S - L + 1)}$ has full row rank (surjective linear map). -/
def IsPersistentlyExciting (u : ℕ → Fin m → ℝ) (L S : ℕ) : Prop :=
  Function.Surjective (blockHankelMat u L (S - L + 1)).mulVecLin

private theorem surjective_mulVecLin_iff_forall_dotProduct {α β : Type*}
    [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    Function.Surjective M.mulVecLin ↔
      ∀ v : α → ℝ, (∀ c : β, dotProduct v (fun r ↦ M r c) = 0) → v = 0 := by
  classical
  constructor
  · intro hsurj v hv
    obtain ⟨g, hg⟩ := hsurj v
    have hvv : dotProduct v v = 0 := by
      have hmul : dotProduct v (M *ᵥ g) = 0 := by
        simp only [dotProduct, Matrix.mulVec]
        calc
          ∑ r : α, v r * ∑ c : β, M r c * g c
            = ∑ r : α, ∑ c : β, g c * (v r * M r c) :=
                Finset.sum_congr rfl fun r _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
          _ = ∑ c : β, g c * ∑ r : α, v r * M r c := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]
          _ = 0 := Finset.sum_eq_zero fun c _ ↦ by
                have hc := hv c; simp only [dotProduct] at hc; rw [hc, mul_zero]
      have hMg : M *ᵥ g = v := hg
      rwa [hMg] at hmul
    funext r
    have hsum0 : ∑ i : α, v i * v i = 0 := hvv
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp hsum0
        r (Finset.mem_univ r))
  · intro hann
    rw [← LinearMap.range_eq_top]
    let e := (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm.toLinearMap
    let W : Submodule ℝ (EuclideanSpace ℝ α) := (LinearMap.range M.mulVecLin).map e
    have hW : W = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro w hw
      rw [Submodule.mem_orthogonal] at hw
      have hv : w.ofLp = 0 := by
        refine hann w.ofLp fun c ↦ ?_
        have hinner := hw _ (Submodule.mem_map_of_mem ⟨Pi.single c 1, rfl⟩)
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
        simp only [star_trivial, e, LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply,
          Matrix.mulVecLin_apply] at hinner
        rw [WithLp.ofLp_toLp, Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hinner
        exact hinner
      ext r; exact congrFun hv r
    rw [Submodule.eq_top_iff'] at hW ⊢
    intro y
    obtain ⟨z, hz, hy⟩ := Submodule.mem_map.mp (hW (e y))
    have hzy : z = y := congrArg WithLp.ofLp hy
    rwa [hzy] at hz

/-- Persistency of excitation of order $L$ is equivalent to $H_L(u)$ having trivial left
nullspace: $v^\top H_L(u) = 0 \implies v = 0$. -/
theorem isPersistentlyExciting_iff_forall_dotProduct (u : ℕ → Fin m → ℝ) (L S : ℕ) :
    IsPersistentlyExciting u L S ↔
      ∀ v : Fin L × Fin m → ℝ,
        (∀ c : Fin (S - L + 1),
          dotProduct v (fun r ↦ blockHankelMat u L (S - L + 1) r c) = 0) → v = 0 :=
  surjective_mulVecLin_iff_forall_dotProduct (blockHankelMat u L (S - L + 1))

end HankelDefinitions

/-! ### Willems' Fundamental Lemma and order-$T$ counterexample -/

section WillemsFundamentalLemma

variable {n m : ℕ}

/-- **Behavioral factorization of the trajectory Hankel matrix**: along any noiseless trajectory
$x(t+1) = A x(t) + B u(t)$ ($t < S$) with $T \le S$,
$$\mathcal{H}_T(x, u) = \mathcal{F}\,\mathcal{H}^{\mathrm{param}}_T(x, u).$$ -/
theorem trajectoryHankelMat_eq_behaviorMat_mul
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {T S : ℕ} (hTS : T ≤ S)
    (hdyn : ∀ t < S, x (t + 1) = A *ᵥ x t + B *ᵥ u t) :
    trajectoryHankelMat x u T S = behaviorMat A B T * paramHankelMat x u T S := by
  ext idx c
  have hcol :
      (fun r : TrajIdx T n m ↦ trajectoryHankelMat x u T S r c) =
        behaviorMat A B T *ᵥ packParam (x c.1) (fun s : Fin T ↦ u (s.1 + c.1)) := by
    have hmatch : ∀ (k : ℕ) (hk : k ≤ T),
        x (k + c.1) = noisyStateTrajectory A B (x c.1) (fun s ↦ u (s + c.1)) 0 k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hc_lt := c.isLt
        have hcS : k + c.1 < S := by omega
        have hstep : (k + 1) + c.1 = (k + c.1) + 1 := by omega
        rw [hstep, hdyn (k + c.1) hcS, ih (Nat.le_of_succ_le hk),
          noisyStateTrajectory_succ, Pi.zero_apply, add_zero]
    have hpack := packTrajectory_noisyStateTrajectory A B T (x c.1) (fun s ↦ u (s + c.1)) 0
    have hnb0 :
        noiseBehaviorMat A T (m := m) *ᵥ
          (fun p : NoiseSeqIdx T n ↦ (0 : ℕ → Fin n → ℝ) p.1 p.2) = 0 := by
      ext r; rcases r with (r | r) <;> simp [Matrix.mulVec, dotProduct]
    rw [hnb0, add_zero] at hpack
    rw [← hpack]
    funext r
    rcases r with (⟨t, i⟩ | ⟨t, k⟩)
    · exact congrFun (hmatch t.1 (Nat.le_of_lt_succ t.2)) i
    · rfl
  have hparam :
      (fun r : ParamIdx T n m ↦ paramHankelMat x u T S r c) =
        packParam (x c.1) (fun s : Fin T ↦ u (s.1 + c.1)) := by
    funext r; rcases r with (i | ⟨s, k⟩) <;> rfl
  have hmul :
      (behaviorMat A B T * paramHankelMat x u T S) idx c =
        (behaviorMat A B T *ᵥ fun r ↦ paramHankelMat x u T S r c) idx := rfl
  rw [hmul, hparam, ← hcol]

/-- Every column combination $\mathcal{H}_T(x, u) g$ of a noiseless trajectory Hankel matrix
lies in $\mathrm{im}(\mathcal{F})$. -/
theorem range_trajectoryHankelMat_le
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {T S : ℕ} (hTS : T ≤ S)
    (hdyn : ∀ t < S, x (t + 1) = A *ᵥ x t + B *ᵥ u t) :
    LinearMap.range (trajectoryHankelMat x u T S).mulVecLin ≤
      LinearMap.range (behaviorMat A B T).mulVecLin := by
  rw [trajectoryHankelMat_eq_behaviorMat_mul A B x u hTS hdyn, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

private def willemsShiftCoeff {T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (ξ : Fin n → ℝ) (η : Fin T → Fin m → ℝ) :
    ℕ → ℕ → Fin m → ℝ
  | 0, k => if hk : k < T then η ⟨k, hk⟩ else 0
  | j + 1, 0 => Bᵀ *ᵥ (Aᵀ ^ j *ᵥ ξ)
  | j + 1, k + 1 => willemsShiftCoeff A B ξ η j k

private lemma willemsShiftCoeff_eq_zero_of_ge {T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (ξ : Fin n → ℝ) (η : Fin T → Fin m → ℝ) :
    ∀ (j k : ℕ), T + j ≤ k → willemsShiftCoeff A B ξ η j k = 0
  | 0, k, hk => by simp only [willemsShiftCoeff, dite_eq_right_iff]; intro hlt; omega
  | j + 1, 0, hk => by omega
  | j + 1, k + 1, hk => willemsShiftCoeff_eq_zero_of_ge A B ξ η j k (by omega)

private lemma willemsShiftCoeff_add_self {T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (ξ : Fin n → ℝ) (η : Fin T → Fin m → ℝ) :
    ∀ (j k : ℕ), willemsShiftCoeff A B ξ η j (j + k) = willemsShiftCoeff A B ξ η 0 k
  | 0, k => by simp
  | j + 1, k => by
      have hidx : j + 1 + k = (j + k) + 1 := by omega
      rw [hidx, willemsShiftCoeff]; exact willemsShiftCoeff_add_self A B ξ η j k

private lemma willemsShiftCoeff_of_zero_eta {T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (ξ : Fin n → ℝ) :
    ∀ (j k : ℕ), j ≤ k → willemsShiftCoeff A B ξ (0 : Fin T → Fin m → ℝ) j k = 0
  | 0, k, _ => by simp [willemsShiftCoeff]
  | j + 1, 0, hk => by omega
  | j + 1, k + 1, hk => willemsShiftCoeff_of_zero_eta A B ξ j k (by omega)

private lemma willemsShiftCoeff_lt_self {T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (ξ : Fin n → ℝ) (η : Fin T → Fin m → ℝ) :
    ∀ (j k : ℕ), k < j → willemsShiftCoeff A B ξ η j k = Bᵀ *ᵥ (Aᵀ ^ (j - 1 - k) *ᵥ ξ)
  | 0, _, hk => by omega
  | j + 1, 0, _ => by simp [willemsShiftCoeff]
  | j + 1, k + 1, hk => by
      have hidx : j + 1 - 1 - (k + 1) = j - 1 - k := by omega
      rw [willemsShiftCoeff, hidx]
      exact willemsShiftCoeff_lt_self A B ξ η j k (Nat.lt_of_succ_lt_succ hk)

private lemma willemsShiftCoeff_dotProduct_eq_zero {T S : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hdyn : ∀ t < S, x (t + 1) = A *ᵥ x t + B *ᵥ u t)
    (ξ : Fin n → ℝ) (η : Fin T → Fin m → ℝ)
    (hv0 : ∀ c ≤ S - T, dotProduct ξ (x c) + ∑ s : Fin T, dotProduct (η s) (u (s.1 + c)) = 0) :
    ∀ (j c : ℕ), c + j ≤ S - T →
      dotProduct (Aᵀ ^ j *ᵥ ξ) (x c) +
        ∑ k ∈ Finset.range (T + j),
          dotProduct (willemsShiftCoeff A B ξ η j k) (u (c + k)) = 0
  | 0, c, hc => by
      simp only [pow_zero, Matrix.one_mulVec, Nat.add_zero]
      have hsum :
          (∑ k ∈ Finset.range T, dotProduct (willemsShiftCoeff A B ξ η 0 k) (u (c + k))) =
            ∑ s : Fin T, dotProduct (η s) (u (s.1 + c)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [willemsShiftCoeff, Nat.add_comm]
      rw [hsum]; exact hv0 c hc
  | j + 1, c, hc => by
      have ih := willemsShiftCoeff_dotProduct_eq_zero A B x u hdyn ξ η hv0 j (c + 1) (by omega)
      have hx_step : x (c + 1) = A *ᵥ x c + B *ᵥ u c := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact Subsingleton.elim _ _
        · exact hdyn c (by omega)
      have hstate :
          dotProduct (Aᵀ ^ (j + 1) *ᵥ ξ) (x c) + dotProduct (Bᵀ *ᵥ (Aᵀ ^ j *ᵥ ξ)) (u c) =
            dotProduct (Aᵀ ^ j *ᵥ ξ) (x (c + 1)) := by
        have hA : dotProduct (Aᵀ ^ (j + 1) *ᵥ ξ) (x c) =
            dotProduct (Aᵀ ^ j *ᵥ ξ) (A *ᵥ x c) := by
          rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
            Matrix.dotProduct_mulVec]
        have hB : dotProduct (Bᵀ *ᵥ (Aᵀ ^ j *ᵥ ξ)) (u c) =
            dotProduct (Aᵀ ^ j *ᵥ ξ) (B *ᵥ u c) := by
          rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
        rw [hx_step, dotProduct_add, hA, hB]
      rw [show T + (j + 1) = (T + j) + 1 by omega, Finset.sum_range_succ']
      simp only [Nat.add_zero, willemsShiftCoeff]
      have hshift :
          (∑ k ∈ Finset.range (T + j),
              dotProduct (willemsShiftCoeff A B ξ η j k) (u (c + (k + 1)))) =
            ∑ k ∈ Finset.range (T + j),
              dotProduct (willemsShiftCoeff A B ξ η j k) (u (c + 1 + k)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [show c + (k + 1) = c + 1 + k by omega]
      rw [hshift]; linarith

/-- **Willems' Fundamental Lemma**: if $(A, B)$ is controllable, $T + n \le S$, $(x, u)$
satisfies the noiseless LTI dynamics $x(t+1) = A x(t) + B u(t)$ for $t < S$, and $u$ is
persistently exciting of order $T + n$, then every admissible trajectory of length $T$ is a
linear combination of the columns of $\mathcal{H}_T(x, u)$:
$$\mathrm{im}(\mathcal{H}_T(x, u)) = \mathrm{im}(\mathcal{F}).$$ -/
theorem willems_fundamental_lemma
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {T S : ℕ}
    (hctrl : Matrix.IsControllable A B) (hTnS : T + n ≤ S)
    (hdyn : ∀ t < S, x (t + 1) = A *ᵥ x t + B *ᵥ u t)
    (hpe : IsPersistentlyExciting u (T + n) S) :
    LinearMap.range (trajectoryHankelMat x u T S).mulVecLin =
      LinearMap.range (behaviorMat A B T).mulVecLin := by
  have hTS : T ≤ S := by omega
  rw [trajectoryHankelMat_eq_behaviorMat_mul A B x u hTS hdyn, Matrix.mulVecLin_mul,
    LinearMap.range_comp]
  suffices hsurj : Function.Surjective (paramHankelMat x u T S).mulVecLin by
    rw [LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  rw [surjective_mulVecLin_iff_forall_dotProduct]
  intro v hv
  let ξ : Fin n → ℝ := fun i ↦ v (Sum.inl i)
  let η : Fin T → Fin m → ℝ := fun s k ↦ v (Sum.inr (s, k))
  have hv0 : ∀ c ≤ S - T,
      dotProduct ξ (x c) + ∑ s : Fin T, dotProduct (η s) (u (s.1 + c)) = 0 := by
    intro c hc
    have hvc := hv ⟨c, Nat.lt_succ_of_le hc⟩
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, paramHankelMat_apply_inl,
      paramHankelMat_apply_inr] at hvc
    simpa [ξ, η, dotProduct, Fintype.sum_prod_type] using hvc
  let α : Fin n → ℝ := fun j ↦ -Aᵀ.charpoly.coeff j.1
  have hch : Aᵀ ^ n = ∑ j : Fin n, α j • Aᵀ ^ j.1 := by
    have heval := Matrix.aeval_self_charpoly Aᵀ
    rw [Polynomial.aeval_eq_sum_range, Aᵀ.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at heval
    have hlead : Aᵀ.charpoly.coeff n = 1 := by
      have hdeg := Aᵀ.charpoly_natDegree_eq_dim; rw [Fintype.card_fin] at hdeg
      calc Aᵀ.charpoly.coeff n = Aᵀ.charpoly.coeff Aᵀ.charpoly.natDegree := congrArg _ hdeg.symm
        _ = 1 := Aᵀ.charpoly_monic.leadingCoeff
    rw [hlead, one_smul, add_comm, add_eq_zero_iff_eq_neg] at heval
    rw [heval, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [α, neg_smul]
  let δ : ℕ → Fin m → ℝ := fun k ↦
    willemsShiftCoeff A B ξ η n k - ∑ j : Fin n, α j • willemsShiftCoeff A B ξ η j.1 k
  have hpe_ann := (isPersistentlyExciting_iff_forall_dotProduct u (T + n) S).mp hpe
    (fun p : Fin (T + n) × Fin m ↦ δ p.1.1 p.2)
  have hδ_zero : ∀ k < T + n, δ k = 0 := by
    have hall : (fun p : Fin (T + n) × Fin m ↦ δ p.1.1 p.2) = 0 := by
      refine hpe_ann fun c ↦ ?_
      have hc_lt : c.1 < S - (T + n) + 1 := c.isLt
      have htop := willemsShiftCoeff_dotProduct_eq_zero A B x u hdyn ξ η hv0 n c.1 (by omega)
      have hlow : ∀ j : Fin n,
          dotProduct (Aᵀ ^ j.1 *ᵥ ξ) (x c.1) +
            ∑ k ∈ Finset.range (T + n),
              dotProduct (willemsShiftCoeff A B ξ η j.1 k) (u (c.1 + k)) = 0 := by
        intro j
        have hj_lt : j.1 < n := j.isLt
        have hj := willemsShiftCoeff_dotProduct_eq_zero A B x u hdyn ξ η hv0 j.1 c.1 (by omega)
        have hsplit :
            (∑ k ∈ Finset.range (T + n),
                dotProduct (willemsShiftCoeff A B ξ η j.1 k) (u (c.1 + k))) =
              ∑ k ∈ Finset.range (T + j.1),
                dotProduct (willemsShiftCoeff A B ξ η j.1 k) (u (c.1 + k)) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
          rw [Finset.mem_range, not_lt] at hk
          rw [willemsShiftCoeff_eq_zero_of_ge A B ξ η j.1 k hk, zero_dotProduct]
        rwa [hsplit]
      have hcomb :
          dotProduct ((Aᵀ ^ n - ∑ j : Fin n, α j • Aᵀ ^ j.1) *ᵥ ξ) (x c.1) +
            ∑ k ∈ Finset.range (T + n), dotProduct (δ k) (u (c.1 + k)) = 0 := by
        have hlin_x :
            dotProduct ((Aᵀ ^ n - ∑ j : Fin n, α j • Aᵀ ^ j.1) *ᵥ ξ) (x c.1) =
              dotProduct (Aᵀ ^ n *ᵥ ξ) (x c.1) -
                ∑ j : Fin n, α j * dotProduct (Aᵀ ^ j.1 *ᵥ ξ) (x c.1) := by
          rw [Matrix.sub_mulVec, Matrix.sum_mulVec, sub_dotProduct, sum_dotProduct]
          refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
        have hlin_u :
            (∑ k ∈ Finset.range (T + n), dotProduct (δ k) (u (c.1 + k))) =
              (∑ k ∈ Finset.range (T + n),
                  dotProduct (willemsShiftCoeff A B ξ η n k) (u (c.1 + k))) -
                ∑ j : Fin n, α j * ∑ k ∈ Finset.range (T + n),
                  dotProduct (willemsShiftCoeff A B ξ η j.1 k) (u (c.1 + k)) := by
          simp only [δ, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul,
            Finset.sum_sub_distrib]
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
        rw [hlin_x, hlin_u]
        have hsum0 :
            ∑ j : Fin n, α j * (dotProduct (Aᵀ ^ j.1 *ᵥ ξ) (x c.1) +
              ∑ k ∈ Finset.range (T + n),
                dotProduct (willemsShiftCoeff A B ξ η j.1 k) (u (c.1 + k))) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hlow j, mul_zero]
        simp only [mul_add, Finset.sum_add_distrib] at hsum0
        linarith
      rw [hch, sub_self, Matrix.zero_mulVec, zero_dotProduct, zero_add,
        ← Fin.sum_univ_eq_sum_range] at hcomb
      simpa [dotProduct, Fintype.sum_prod_type, Nat.add_comm] using hcomb
    intro k hk; funext i; exact congrFun hall (⟨k, hk⟩, i)
  have hη : η = 0 := by
    funext s
    suffices ∀ (d : ℕ) (s : Fin T), T - 1 - s.1 ≤ d → η s = 0 from this (T - 1) s (by omega)
    intro d
    induction d with
    | zero =>
      intro s hs
      have hδ := hδ_zero (n + s.1) (by omega); simp only [δ, sub_eq_zero] at hδ
      have htop : willemsShiftCoeff A B ξ η n (n + s.1) = η s := by
        rw [willemsShiftCoeff_add_self]; simp [willemsShiftCoeff]
      have hlow : ∑ j : Fin n, α j • willemsShiftCoeff A B ξ η j.1 (n + s.1) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hj_lt := j.isLt
          rw [willemsShiftCoeff_eq_zero_of_ge A B ξ η j.1 (n + s.1) (by omega), smul_zero]
      rwa [htop, hlow] at hδ
    | succ d ih =>
      intro s hs
      have hδ := hδ_zero (n + s.1) (by omega); simp only [δ, sub_eq_zero] at hδ
      have htop : willemsShiftCoeff A B ξ η n (n + s.1) = η s := by
        rw [willemsShiftCoeff_add_self]; simp [willemsShiftCoeff]
      have hlow : ∑ j : Fin n, α j • willemsShiftCoeff A B ξ η j.1 (n + s.1) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj_lt := j.isLt
        by_cases hge : T + j.1 ≤ n + s.1
        · rw [willemsShiftCoeff_eq_zero_of_ge A B ξ η j.1 (n + s.1) hge, smul_zero]
        · rw [show n + s.1 = j.1 + (n + s.1 - j.1) by omega,
            willemsShiftCoeff_add_self, willemsShiftCoeff]
          split_ifs with hlt
          · rw [ih ⟨n + s.1 - j.1, hlt⟩ (by dsimp only; omega), smul_zero]
          · omega
      rwa [htop, hlow] at hδ
  have hB : ∀ r : Fin n, Bᵀ *ᵥ (Aᵀ ^ r.1 *ᵥ ξ) = 0 := by
    suffices ∀ (r : ℕ) (hr : r < n), Bᵀ *ᵥ (Aᵀ ^ r *ᵥ ξ) = 0 from fun r ↦ this r.1 r.2
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      let k : ℕ := n - 1 - r
      have hk : k < n := by omega
      have hδ := hδ_zero k (by omega); simp only [δ, sub_eq_zero] at hδ
      have htop : willemsShiftCoeff A B ξ η n k = Bᵀ *ᵥ (Aᵀ ^ r *ᵥ ξ) := by
        rw [willemsShiftCoeff_lt_self A B ξ η n k hk, show n - 1 - k = r by omega]
      have hlow : ∑ j : Fin n, α j • willemsShiftCoeff A B ξ η j.1 k = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj_lt := j.isLt
        by_cases hjk : j.1 ≤ k
        · rw [hη, willemsShiftCoeff_of_zero_eta A B ξ j.1 k hjk, smul_zero]
        · have hlt : k < j.1 := Nat.lt_of_not_le hjk
          rw [willemsShiftCoeff_lt_self A B ξ η j.1 k hlt,
            ih (j.1 - 1 - k) (by omega) (by omega), smul_zero]
      rwa [htop, hlow] at hδ
  have hξ : ξ = 0 := by
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ dotProduct ξ y, map_add' := dotProduct_add ξ,
        map_smul' := fun c y ↦ by simp [dotProduct_smul] }
    have horth : Matrix.reachableSubmoduleUpTo A B n ≤ LinearMap.ker φ := by
      rw [Matrix.reachableSubmoduleUpTo_def]
      refine iSup₂_le fun k hk y ⟨w, hw⟩ ↦ ?_
      change dotProduct ξ y = 0
      rw [← hw, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_mul, Matrix.transpose_pow, ← Matrix.mulVec_mulVec,
        hB ⟨k, Finset.mem_range.mp hk⟩, zero_dotProduct]
    have htop : Matrix.reachableSubmoduleUpTo A B n = ⊤ := by
      have hc := Matrix.isControllable_iff_reachableSubmoduleUpTo_card.mp hctrl
      rwa [Fintype.card_fin] at hc
    have hξ_sq : dotProduct ξ ξ = 0 := horth (by rw [htop]; trivial)
    funext i
    have hsum0 : ∑ j : Fin n, ξ j * ξ j = 0 := hξ_sq
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (ξ j)).mp hsum0
        i (Finset.mem_univ i))
  funext idx; rcases idx with (i | ⟨s, k⟩)
  · exact congrFun hξ i
  · exact congrFun (congrFun hη s) k

private def ceA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def ceB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
private def ceX : ℕ → Fin 2 → ℝ | 0 => ![0, 0] | 1 => ![0, 1] | _ + 2 => ![0, 0]
private def ceU : ℕ → Fin 1 → ℝ | 0 => ![1] | _ + 1 => ![0]

/-- **Counterexample to order-$T$ persistency of excitation**: for the controllable $2$-state
shift system $x(t+1) = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix} x(t) +
\begin{bmatrix} 0 \\ 1 \end{bmatrix} u(t)$ at $T = S = 1$ with $x(0) = 0$, $u(0) = 1$, $u(1) = 0$,
$H_1(u) = [1]$ has full row rank (`IsPersistentlyExciting u 1 1`), yet
$\mathrm{im}(\mathcal{H}_1(x, u)) \neq \mathrm{im}(\mathcal{F})$ because order $T + n = 3$ is
required in general. -/
theorem not_willems_of_order_T_only :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ),
      Matrix.IsControllable A B ∧
        (∀ t < 1, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
        IsPersistentlyExciting u 1 1 ∧
        LinearMap.range (trajectoryHankelMat x u 1 1).mulVecLin ≠
          LinearMap.range (behaviorMat A B 1).mulVecLin := by
  refine ⟨ceA, ceB, ceX, ceU, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin,
      Submodule.eq_top_iff']
    intro y
    have hy : y = (ceA ^ 0 * ceB) *ᵥ ![y 1] + (ceA ^ 1 * ceB) *ᵥ ![y 0] := by
      ext i; fin_cases i <;> simp [ceA, ceB]
    rw [hy]
    exact Submodule.add_mem _ (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by omega) _)
      (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by omega) _)
  · intro t ht; interval_cases t; ext i; fin_cases i <;> simp [ceA, ceB, ceX, ceU]
  · intro v
    refine ⟨fun _ ↦ v (0, 0), ?_⟩
    ext ⟨r, k⟩; fin_cases r; fin_cases k
    simp [blockHankelMat, ceU, Matrix.mulVec, dotProduct]
  · intro h_eq
    let τ : TrajIdx 1 2 1 → ℝ :=
      packTrajectory
        (fun t : Fin 2 ↦ noisyStateTrajectory ceA ceB ![1, 0] (fun _ : ℕ ↦ ![0]) 0 t)
        (fun _ : Fin 1 ↦ ![0])
    have hnb0 :
        noiseBehaviorMat ceA 1 (m := 1) *ᵥ
          (fun p : NoiseSeqIdx 1 2 ↦ (0 : ℕ → Fin 2 → ℝ) p.1 p.2) = 0 := by
      ext r; rcases r with (r | r) <;> simp [Matrix.mulVec, dotProduct]
    have hmem : τ ∈ LinearMap.range (behaviorMat ceA ceB 1).mulVecLin := by
      refine ⟨packParam ![1, 0] (fun _ : Fin 1 ↦ ![0]), ?_⟩
      have hpack :=
        packTrajectory_noisyStateTrajectory ceA ceB 1 ![1, 0] (fun _ : ℕ ↦ ![0]) 0
      rw [hnb0, add_zero] at hpack; exact hpack.symm
    rw [← h_eq] at hmem
    obtain ⟨g, hg⟩ := hmem
    have hg0 : g 0 = 0 := by
      have hu := congrFun hg (Sum.inr ((0 : Fin 1), (0 : Fin 1)))
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, trajectoryHankelMat_apply_inr,
        Fin.val_zero, ceU, Fin.isValue] at hu
      rw [Fin.sum_univ_one] at hu
      simp only [Matrix.cons_val_zero, one_mul] at hu
      change g 0 = unpackControl τ 0 0 at hu; rw [unpackControl_packTrajectory] at hu
      simpa using hu
    have hx0 : (0 : ℝ) = 1 := by
      have hx := congrFun hg (Sum.inl ((0 : Fin 2), (0 : Fin 2)))
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, trajectoryHankelMat_apply_inl,
        Fin.val_zero, ceX, Fin.isValue] at hx
      rw [Fin.sum_univ_one] at hx
      simp only [Matrix.cons_val_zero, zero_mul] at hx
      change (0 : ℝ) = unpackState τ 0 0 at hx; rw [unpackState_packTrajectory] at hx
      simp at hx
    norm_num at hx0

end WillemsFundamentalLemma

/-! ### Hankel projector and Algorithm 2 (Unknown dynamics) -/

section HankelAlgorithm2

variable {n m : ℕ}

/-- Continuous linear Hankel trajectory operator
$\mathcal{H}_T(x, u) : \mathbb{R}^{S - T + 1} \to_L \mathbb{R}^{n(T+1)+mT}$. -/
noncomputable def hankelCLM (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ) :
    EuclideanSpace ℝ (Fin (S - T + 1)) →L[ℝ] EuclideanSpace ℝ (TrajIdx T n m) :=
  (Matrix.toEuclideanLin (trajectoryHankelMat x u T S)).toContinuousLinearMap

/-- Data-driven trajectory subspace $\mathrm{im}(\mathcal{H}_T(x, u)) \subseteq
\mathbb{R}^{n(T+1)+mT}$. -/
noncomputable def hankelSubspace (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (TrajIdx T n m)) :=
  LinearMap.range (hankelCLM x u T S).toLinearMap

theorem isClosed_hankelSubspace (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ) :
    IsClosed ((hankelSubspace x u T S : Submodule ℝ (EuclideanSpace ℝ (TrajIdx T n m))) :
      Set (EuclideanSpace ℝ (TrajIdx T n m))) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Orthogonal projector $\mathcal{H}_T \mathcal{H}_T^\dagger = P_{\mathrm{im}(\mathcal{H}_T)}$
onto the Hankel trajectory subspace (Equation (16)). -/
noncomputable def hankelProjector (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ) :
    EuclideanSpace ℝ (TrajIdx T n m) →L[ℝ] EuclideanSpace ℝ (TrajIdx T n m) :=
  (hankelSubspace x u T S).starProjection

/-- **Moore–Penrose Hankel projection identity (Equation (16))**: composing $\mathcal{H}_T$
with its Moore–Penrose pseudoinverse $\mathcal{H}_T^\dagger$ equals `hankelProjector`. -/
theorem hankelCLM_comp_moorePenrose (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ) :
    (hankelCLM x u T S) ∘L
        (hankelCLM x u T S).moorePenrose (isClosed_hankelSubspace x u T S) =
      hankelProjector x u T S := by
  simpa [hankelProjector, hankelSubspace] using
    (hankelCLM x u T S).comp_moorePenrose_eq_starProjection_range
      (isClosed_hankelSubspace x u T S)

/-- Pointwise form $\mathcal{H}_T(\mathcal{H}_T^\dagger \hat{\tau}) =
P_{\mathrm{im}(\mathcal{H}_T)}(\hat{\tau})$. -/
theorem hankelCLM_apply_moorePenrose (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ)
    (τHat : EuclideanSpace ℝ (TrajIdx T n m)) :
    hankelCLM x u T S
        ((hankelCLM x u T S).moorePenrose (isClosed_hankelSubspace x u T S) τHat) =
      hankelProjector x u T S τHat :=
  DFunLike.congr_fun (hankelCLM_comp_moorePenrose x u T S) τHat

/-- **Empirical least-squares optimality**: for arbitrary (even noisy) experimental data $(x, u)$,
$\tau' = \mathcal{H}_T \mathcal{H}_T^\dagger \hat{\tau}$ minimizes $\|\tau - \hat{\tau}\|$
over all $\tau \in \mathrm{im}(\mathcal{H}_T(x, u))$. -/
theorem norm_sub_hankelProjector_le (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ)
    (τHat : EuclideanSpace ℝ (TrajIdx T n m))
    {τ : EuclideanSpace ℝ (TrajIdx T n m)} (hτ : τ ∈ hankelSubspace x u T S) :
    ‖hankelProjector x u T S τHat - τHat‖ ≤ ‖τ - τHat‖ := by
  have horth : inner ℝ (τHat - hankelProjector x u T S τHat)
      (hankelProjector x u T S τHat - τ) = 0 :=
    (hankelSubspace x u T S).starProjection_inner_eq_zero τHat
      (hankelProjector x u T S τHat - τ)
      (Submodule.sub_mem _ ((hankelSubspace x u T S).starProjection_apply_mem τHat) hτ)
  have hpyth : ‖τHat - τ‖ ^ 2 =
      ‖τHat - hankelProjector x u T S τHat‖ ^ 2 +
        ‖hankelProjector x u T S τHat - τ‖ ^ 2 := by
    have hsplit : τHat - τ =
        (τHat - hankelProjector x u T S τHat) + (hankelProjector x u T S τHat - τ) := by abel
    rw [hsplit, norm_add_sq_real, horth]; ring
  have hsq : ‖hankelProjector x u T S τHat - τHat‖ ^ 2 ≤ ‖τ - τHat‖ ^ 2 := by
    rw [norm_sub_rev _ τHat, norm_sub_rev τ τHat]
    nlinarith [sq_nonneg ‖hankelProjector x u T S τHat - τ‖]
  nlinarith [norm_nonneg (hankelProjector x u T S τHat - τHat), norm_nonneg (τ - τHat)]

/-- Under Willems' conditions, `hankelSubspace x u T S` coincides with
`admissibleSubspace A B T`. -/
theorem hankelSubspace_eq_admissibleSubspace
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {T S : ℕ}
    (hctrl : Matrix.IsControllable A B) (hTnS : T + n ≤ S)
    (hdyn : ∀ t < S, x (t + 1) = A *ᵥ x t + B *ᵥ u t)
    (hpe : IsPersistentlyExciting u (T + n) S) :
    hankelSubspace x u T S = admissibleSubspace A B T := by
  have hw := willems_fundamental_lemma A B x u hctrl hTnS hdyn hpe
  ext τ
  have hmemH : τ ∈ hankelSubspace x u T S ↔
      τ.ofLp ∈ LinearMap.range (trajectoryHankelMat x u T S).mulVecLin :=
    ⟨fun ⟨g, hg⟩ ↦ ⟨g.ofLp, by rw [← hg]; rfl⟩,
     fun ⟨g, hg⟩ ↦ ⟨WithLp.toLp 2 g, by ext idx; exact congrFun hg idx⟩⟩
  have hmemF : τ ∈ admissibleSubspace A B T ↔
      τ.ofLp ∈ LinearMap.range (behaviorMat A B T).mulVecLin :=
    ⟨fun ⟨z, hz⟩ ↦ ⟨z.ofLp, by rw [← hz]; rfl⟩,
     fun ⟨z, hz⟩ ↦ ⟨WithLp.toLp 2 z, by ext idx; exact congrFun hz idx⟩⟩
  rw [hmemH, hmemF, hw]

/-- Under Willems' conditions, `hankelProjector x u T S` equals `behaviorProjector A B T`. -/
theorem hankelProjector_eq_behaviorProjector
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {T S : ℕ}
    (hctrl : Matrix.IsControllable A B) (hTnS : T + n ≤ S)
    (hdyn : ∀ t < S, x (t + 1) = A *ᵥ x t + B *ᵥ u t)
    (hpe : IsPersistentlyExciting u (T + n) S) :
    hankelProjector x u T S = behaviorProjector A B T := by
  change (hankelSubspace x u T S).starProjection = (admissibleSubspace A B T).starProjection
  rw [hankelSubspace_eq_admissibleSubspace A B x u hctrl hTnS hdyn hpe]

/-- One reverse denoising-and-projection step of Algorithm 2
(`\label{algo:denoising-unknown-dynamics}`, Equation (17)) at diffusion index $i$. -/
noncomputable def unknownDynamicsDenoiseStep
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S : ℕ)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (β : ℕ → ℝ) (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (i : ℕ) (τCurr : EuclideanSpace ℝ (TrajIdx T n m)) :
    EuclideanSpace ℝ (TrajIdx T n m) :=
  scaledProjector (hankelSubspace x u T S) (β (i - 1))
    (μθ τCurr i + Real.sqrt (β i) • ε i)

/-- Iterated $k$-step reverse trajectory sequence $(\tau'_k, \tau'_{k-1}, \dots, \tau'_0)$
generated by Algorithm 2 starting from $\tau'_L = \tau_{\text{init}}$. -/
noncomputable def unknownDynamicsDenoiseIter
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T S L : ℕ)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (β : ℕ → ℝ) (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (τInit : EuclideanSpace ℝ (TrajIdx T n m)) :
    ℕ → EuclideanSpace ℝ (TrajIdx T n m)
  | 0 => τInit
  | k + 1 =>
      unknownDynamicsDenoiseStep x u T S μθ β ε (L - k)
        (unknownDynamicsDenoiseIter x u T S L μθ β ε τInit k)

/-- Stepwise equivalence between Algorithm 2 and Algorithm 1 under Willems' conditions. -/
theorem unknownDynamicsDenoiseStep_eq_knownDynamicsDenoiseStep
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {T S : ℕ}
    (hctrl : Matrix.IsControllable A B) (hTnS : T + n ≤ S)
    (hdyn : ∀ t < S, x (t + 1) = A *ᵥ x t + B *ᵥ u t)
    (hpe : IsPersistentlyExciting u (T + n) S)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (β : ℕ → ℝ) (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (i : ℕ) (τCurr : EuclideanSpace ℝ (TrajIdx T n m)) :
    unknownDynamicsDenoiseStep x u T S μθ β ε i τCurr =
      knownDynamicsDenoiseStep A B T μθ β ε i τCurr := by
  change scaledProjector (hankelSubspace x u T S) (β (i - 1))
      (μθ τCurr i + Real.sqrt (β i) • ε i) =
    scaledProjector (admissibleSubspace A B T) (β (i - 1))
      (μθ τCurr i + Real.sqrt (β i) • ε i)
  rw [hankelSubspace_eq_admissibleSubspace A B x u hctrl hTnS hdyn hpe]

/-- **Equivalence of Algorithm 2 and Algorithm 1 (`main.tex`, line 443)**: under Willems'
conditions, Algorithm 2 generates the exact same trajectory sequence at every step as
Algorithm 1. -/
theorem unknownDynamicsDenoiseIter_eq_knownDynamicsDenoiseIter
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {T S : ℕ} (L : ℕ)
    (hctrl : Matrix.IsControllable A B) (hTnS : T + n ≤ S)
    (hdyn : ∀ t < S, x (t + 1) = A *ᵥ x t + B *ᵥ u t)
    (hpe : IsPersistentlyExciting u (T + n) S)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (β : ℕ → ℝ) (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (τInit : EuclideanSpace ℝ (TrajIdx T n m)) (k : ℕ) :
    unknownDynamicsDenoiseIter x u T S L μθ β ε τInit k =
      knownDynamicsDenoiseIter A B T L μθ β ε τInit k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change unknownDynamicsDenoiseStep x u T S μθ β ε (L - k)
        (unknownDynamicsDenoiseIter x u T S L μθ β ε τInit k) =
      knownDynamicsDenoiseStep A B T μθ β ε (L - k)
        (knownDynamicsDenoiseIter A B T L μθ β ε τInit k)
    rw [ih, unknownDynamicsDenoiseStep_eq_knownDynamicsDenoiseStep
      A B x u hctrl hTnS hdyn hpe]

/-- **Admissibility of Algorithm 2 trajectories (Lemma 1 for unknown dynamics)**: under schedule
condition `(C1)` ($\beta_0 = 0$), $L \ge 1$, and Willems' conditions, the terminal trajectory
$\tau'_0$ produced by Algorithm 2 belongs to $\mathrm{im}(\mathcal{F})$ and satisfies
$x'_0(t+1) = A x'_0(t) + B u'_0(t)$ for all $t : \text{Fin } T$. -/
theorem algo_2_admissible_trajectory
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {T S L : ℕ} (hL : 0 < L)
    (hctrl : Matrix.IsControllable A B) (hTnS : T + n ≤ S)
    (hdyn : ∀ t < S, x (t + 1) = A *ᵥ x t + B *ᵥ u t)
    (hpe : IsPersistentlyExciting u (T + n) S)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (τInit : EuclideanSpace ℝ (TrajIdx T n m)) :
    let τ0 := unknownDynamicsDenoiseIter x u T S L μθ β ε τInit L
    τ0 ∈ admissibleSubspace A B T ∧
      ∀ t : Fin T,
        unpackState τ0.ofLp t.succ =
          Matrix.mulVec A (unpackState τ0.ofLp t.castSucc) +
            Matrix.mulVec B (unpackControl τ0.ofLp t) := by
  dsimp only
  rw [unknownDynamicsDenoiseIter_eq_knownDynamicsDenoiseIter
    A B x u L hctrl hTnS hdyn hpe μθ β ε τInit L]
  exact lemma_1_admissible_trajectory A B T hL μθ hβ ε τInit

/-- **Maximum-likelihood optimality of Algorithm 2 trajectories (`main.tex`, line 443)**: under
`(C1)` ($\beta_0 = 0$), $L \ge 1$, and Willems' conditions, the terminal trajectory $\tau'_0$ of
Algorithm 2 equals $\mathcal{H}_T \mathcal{H}_T^\dagger \hat{\tau}_0 =
\mathcal{F}\mathcal{F}^\dagger \hat{\tau}_0$ and minimizes the zero-mean expected squared error
$\mathbb{E}_w[\|\mathcal{F} z + \mathcal{F}^w w - \hat{\tau}_0\|^2]$. -/
theorem algo_2_max_likelihood_trajectory {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {T S L : ℕ} (hL : 0 < L)
    (hctrl : Matrix.IsControllable A B) (hTnS : T + n ≤ S)
    (hdyn : ∀ t < S, x (t + 1) = A *ᵥ x t + B *ᵥ u t)
    (hpe : IsPersistentlyExciting u (T + n) S)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (τInit : EuclideanSpace ℝ (TrajIdx T n m))
    (w : Ω → EuclideanSpace ℝ (NoiseSeqIdx T n))
    (hw : MemLp w 2 μ) (hmean : ∫ ω, w ω ∂μ = 0)
    (z : EuclideanSpace ℝ (ParamIdx T n m)) :
    let τ1 := unknownDynamicsDenoiseIter x u T S L μθ β ε τInit (L - 1)
    let τHat0 := μθ τ1 1 + Real.sqrt (β 1) • ε 1
    let τ0 := unknownDynamicsDenoiseIter x u T S L μθ β ε τInit L
    τ0 = hankelCLM x u T S
        ((hankelCLM x u T S).moorePenrose (isClosed_hankelSubspace x u T S) τHat0) ∧
      ∫ ω, ‖τ0 + noiseBehaviorCLM (m := m) A T (w ω) - τHat0‖ ^ 2 ∂μ ≤
        ∫ ω, ‖behaviorCLM A B T z + noiseBehaviorCLM (m := m) A T (w ω) - τHat0‖ ^ 2 ∂μ := by
  dsimp only
  rw [unknownDynamicsDenoiseIter_eq_knownDynamicsDenoiseIter
      A B x u L hctrl hTnS hdyn hpe μθ β ε τInit (L - 1),
    unknownDynamicsDenoiseIter_eq_knownDynamicsDenoiseIter
      A B x u L hctrl hTnS hdyn hpe μθ β ε τInit L]
  have hml := lemma_1_max_likelihood_trajectory A B T hL μθ hβ ε τInit w hw hmean z
  dsimp only at hml
  refine ⟨?_, hml.2⟩
  rw [hml.1, behaviorCLM_apply_moorePenrose, hankelCLM_apply_moorePenrose,
    hankelProjector_eq_behaviorProjector A B x u hctrl hTnS hdyn hpe]

end HankelAlgorithm2

/-! ### Coordinate-linearizable nonlinear systems (Remark 1) -/

section NonlinearLinearization

variable {n m : ℕ}

/-- **Coordinate-linearizable nonlinear trajectory admissibility (Remark 1)**: if
$x(t+1) = f(x(t), u(t))$ admits a state bijection $\Phi : \mathbb{R}^n \simeq \mathbb{R}^n$ and
input transformation $\Psi(x, u)$ with right inverse $\Psi^{-1}(x, v)$ satisfying
$\Phi(f(x, u)) = A\,\Phi(x) + B\,\Psi(x, u)$, then any lifted admissible trajectory
$(z, v) \in \mathrm{im}(\mathcal{F})$ maps back via $x(t) = \Phi^{-1}(z(t))$ and
$u(t) = \Psi^{-1}(x(t), v(t))$ to an exact trajectory of $x(t+1) = f(x(t), u(t))$. -/
theorem nonlinear_admissible_of_lifted_admissible
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (Φ : (Fin n → ℝ) ≃ (Fin n → ℝ))
    (Ψ : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (ΨInv : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hΨ : ∀ x v, Ψ x (ΨInv x v) = v)
    (hlin : ∀ x u, Φ (f x u) = A *ᵥ Φ x + B *ᵥ Ψ x u)
    {T : ℕ} {τ : EuclideanSpace ℝ (TrajIdx T n m)}
    (hτ : τ ∈ admissibleSubspace A B T) :
    let x : Fin (T + 1) → Fin n → ℝ := fun t ↦ Φ.symm (unpackState τ.ofLp t)
    let u : Fin T → Fin m → ℝ := fun t ↦ ΨInv (x t.castSucc) (unpackControl τ.ofLp t)
    ∀ t : Fin T, x t.succ = f (x t.castSucc) (u t) := by
  dsimp only
  intro t
  have hstep := (mem_admissibleSubspace_iff A B T τ).mp hτ t
  have hΦ : Φ (f (Φ.symm (unpackState τ.ofLp t.castSucc))
      (ΨInv (Φ.symm (unpackState τ.ofLp t.castSucc)) (unpackControl τ.ofLp t))) =
      unpackState τ.ofLp t.succ := by
    rw [hlin, Φ.apply_symm_apply, hΨ, hstep]
  calc
    Φ.symm (unpackState τ.ofLp t.succ)
      = Φ.symm (Φ (f (Φ.symm (unpackState τ.ofLp t.castSucc))
          (ΨInv (Φ.symm (unpackState τ.ofLp t.castSucc)) (unpackControl τ.ofLp t)))) := by
        rw [hΦ]
    _ = f (Φ.symm (unpackState τ.ofLp t.castSucc))
          (ΨInv (Φ.symm (unpackState τ.ofLp t.castSucc)) (unpackControl τ.ofLp t)) :=
        Φ.symm_apply_apply _

/-- **Nonlinear MPC trajectory generation via Algorithm 2 in transformed coordinates (Remark 1)**:
running Algorithm 2 in the linearized coordinates $(z, v)$ and applying the inverse coordinate maps
$x(t) = \Phi^{-1}(z(t))$, $u(t) = \Psi^{-1}(x(t), v(t))$ produces an exact trajectory of the
nonlinear system $x_{\mathrm{nl}}(t+1) = f(x_{\mathrm{nl}}(t), u_{\mathrm{nl}}(t))$. -/
theorem algo_2_nonlinear_admissible_trajectory
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (Φ : (Fin n → ℝ) ≃ (Fin n → ℝ))
    (Ψ : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (ΨInv : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hΨ : ∀ x v, Ψ x (ΨInv x v) = v)
    (hlin : ∀ x u, Φ (f x u) = A *ᵥ Φ x + B *ᵥ Ψ x u)
    (xData : ℕ → Fin n → ℝ) (uData : ℕ → Fin m → ℝ) {T S L : ℕ} (hL : 0 < L)
    (hctrl : Matrix.IsControllable A B) (hTnS : T + n ≤ S)
    (hdyn : ∀ t < S, xData (t + 1) = A *ᵥ xData t + B *ᵥ uData t)
    (hpe : IsPersistentlyExciting uData (T + n) S)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (τInit : EuclideanSpace ℝ (TrajIdx T n m)) :
    let τ0 := unknownDynamicsDenoiseIter xData uData T S L μθ β ε τInit L
    let xNl : Fin (T + 1) → Fin n → ℝ := fun t ↦ Φ.symm (unpackState τ0.ofLp t)
    let uNl : Fin T → Fin m → ℝ :=
      fun t ↦ ΨInv (xNl t.castSucc) (unpackControl τ0.ofLp t)
    ∀ t : Fin T, xNl t.succ = f (xNl t.castSucc) (uNl t) := by
  dsimp only
  exact nonlinear_admissible_of_lifted_admissible A B f Φ Ψ ΨInv hΨ hlin
    (algo_2_admissible_trajectory A B xData uData hL hctrl hTnS hdyn hpe μθ hβ ε τInit).1

end NonlinearLinearization

end Papers.arxiv_2504_00236
