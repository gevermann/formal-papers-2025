module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Sun, Xianping Wu, Xun Li, "Weak
   Closed-loop Solvability for Discrete-time Linear-Quadratic Optimal Control",
   arXiv:2502.11415, https://arxiv.org/abs/2502.11415. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11415.Perturbation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Weak Closed-Loop Solvability of Discrete-Time LQ Control

Convergence of the perturbed feedback operators $\Lambda^\varepsilon_t = K^\varepsilon_t
H_\varepsilon(t - 1, 0)$ and fundamental matrices $H_\varepsilon(t - 1, 0)$, local convergence
of the feedback gains $K^\varepsilon_t$ on invertible state-transition loci, uniform state
trajectory convergence, and equivalence between open-loop solvability and weak closed-loop
solvability (`arXiv:2502.11415v1`, Section IV).

## Main declarations

- `LQSystem.stateProdMat`, `LQSystem.perturbedStateProdMat`, `LQSystem.perturbedLambda`:
  closed-loop transition products $H(t, l)$, $H_\varepsilon(t, l)$, and $\Lambda^\varepsilon_t$.
- `LQSystem.perturbedLambdaLimit`, `LQSystem.perturbedTransitionLimit`,
  `LQSystem.tendsto_perturbedLambda_frobenius`: strong $L^2$ convergence
  $\Lambda^\varepsilon \to \Lambda^*$ and open-loop optimality of $u^*_t = \Lambda^*_t x_0$.
- `LQSystem.tendsto_perturbedGain_on_invertible`: Lemma 5, convergence of $K^\varepsilon_t$ to
  $K^*_t = \Lambda^*_t H^*(t - 1, 0)^{-1}$ on any $\tilde{\mathbb{N}} \subseteq \{0, \dots, N-1\}$
  where $H^*(t - 1, 0)$ is invertible (automatic at $t = 0$).
- `LQSystem.stateTraj_norm_sq_bound`, `LQSystem.stateTraj_diff_norm_sq_bound`,
  `LQSystem.tendsto_perturbedState_sup`: state trajectory bounds and uniform convergence.
- `LQSystem.weakClosedLoopOptimalGain`, `LQSystem.weakClosedLoopOptimal_of_openLoopSolvable`,
  `LQSystem.openLoopSolvable_iff_weakClosedLoopSolvable`,
  `LQSystem.openLoopSolvable_iff_weakClosedLoopSolvable_fullHorizon`,
  `LQSystem.openLoopSolvable_iff_weakClosedLoopSolvable_prefix`: Theorem 4.

## Source correspondence

Compiled source `main.tex` (`arXiv:2502.11415v1`), Section IV (`main.tex:919-1092`):
- $H_\varepsilon(t, l)$ & $\Lambda^\varepsilon_t$ (Eq. `(40)`): `LQSystem.stateProdMat`,
  `LQSystem.perturbedStateProdMat`, `LQSystem.perturbedLambda`,
  `LQSystem.tendsto_perturbedLambda_frobenius`.
- Lemma 5 (`main.tex:928-935`, Eq. `(39)`): `LQSystem.tendsto_perturbedGain_on_invertible`.
- State bounds & uniform convergence (Eqs. `(42)`–`(43)`): `LQSystem.stateTraj_norm_sq_bound`,
  `LQSystem.stateTraj_diff_norm_sq_bound`, `LQSystem.tendsto_perturbedState_sup`.
- Theorem 4 (`main.tex:1021-1024`): `LQSystem.weakClosedLoopOptimalGain`,
  `LQSystem.weakClosedLoopOptimal_of_openLoopSolvable`,
  `LQSystem.openLoopSolvable_iff_weakClosedLoopSolvable`,
  `LQSystem.openLoopSolvable_iff_weakClosedLoopSolvable_fullHorizon`,
  `LQSystem.openLoopSolvable_iff_weakClosedLoopSolvable_prefix`.

## Formalization notes

In Lemma 5 (`main.tex:928-1017`), the proof invokes a local lower bound
$|H_\varepsilon(t - 1, 0)|^2 \ge 1/3$ from $H_\varepsilon(-1, 0) = I$ across blocks covering
$\tilde{\mathbb{N}}$. In discrete time, $K^\varepsilon_t$ converges on every subset
$\tilde{\mathbb{N}}$ where $H^*(t - 1, 0)$ is invertible (in particular $\tilde{\mathbb{N}} =
\{0\}$), whereas $K^\varepsilon_t$ can diverge at steps $t \ge 1$ where $H^*(t - 1, 0)$ is
singular; using the Moore–Penrose pseudoinverse $K^*_t = \Lambda^*_t (H^*(t - 1, 0))^+$ in
Theorem 4 restores $u^*_t = K^*_t x^*_t$ unconditionally across all
$\tilde{\mathbb{N}} \subseteq \mathbb{N}$ (in particular the full horizon $\{t \mid t < N\}$ and
the prefix $\{0, \dots, m_0\}$ with $m_0 \le N - 2$). See `README.md#formalization-notes` and
`Papers/arxiv_2502_11415/Examples.lean`.
-/

public section

open Filter Finset Topology
open scoped Matrix

namespace Papers.arxiv_2502_11415

section MatrixContinuity

private lemma continuous_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ) [TopologicalSpace α]
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_prod {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ) [TopologicalSpace α]
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_matrix_det {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun M : Matrix n n ℝ ↦ M.det) := by
  have helem : ∀ a b : n, Continuous (fun M : Matrix n n ℝ ↦ M a b) :=
    fun a b ↦ (continuous_apply b).comp (continuous_apply a)
  simp only [Matrix.det_apply]
  refine continuous_sum Finset.univ _ fun σ _ ↦ ?_
  exact (continuous_prod Finset.univ _ fun i _ ↦ helem (σ i) i).const_smul (Equiv.Perm.sign σ)

private lemma continuous_matrix_adjugate_entry {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) :
    Continuous (fun M : Matrix n n ℝ ↦ M.adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  refine continuous_matrix_det.comp ?_
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact continuous_const
  · simp only [Matrix.updateRow_ne hr]
    exact (continuous_apply c).comp (continuous_apply r)

private lemma tendsto_matrix_inv_entrywise {n : Type*} [Fintype n] [DecidableEq n]
    {α : Type*} {l : Filter α} {M : α → Matrix n n ℝ} {M₀ : Matrix n n ℝ}
    (hM : ∀ i j, Tendsto (fun a ↦ M a i j) l (nhds (M₀ i j)))
    (hunit : IsUnit M₀.det) :
    ∀ i j, Tendsto (fun a ↦ (M a)⁻¹ i j) l (nhds (M₀⁻¹ i j)) := by
  have hM_pi : Tendsto M l (nhds M₀) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hM i j
  have hdet : Tendsto (fun a ↦ (M a).det) l (nhds M₀.det) :=
    continuous_matrix_det.continuousAt.tendsto.comp hM_pi
  have hdet_inv : Tendsto (fun a ↦ (M a).det⁻¹) l (nhds M₀.det⁻¹) :=
    hdet.inv₀ hunit.ne_zero
  intro i j
  have hadj : Tendsto (fun a ↦ (M a).adjugate i j) l (nhds (M₀.adjugate i j)) :=
    (continuous_matrix_adjugate_entry i j).continuousAt.tendsto.comp hM_pi
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul] using
    hdet_inv.mul hadj

private lemma matrix_mul_pseudoInverse_self {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    M * (((Mᵀ * M).hermitianPseudoInverse * Mᵀ) * M) = M := by
  have hsym : (Mᵀ * M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hherm : (Mᵀ * M).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsym
  have hproj : (Mᵀ * M) * ((Mᵀ * M).hermitianPseudoInverse * (Mᵀ * M)) = Mᵀ * M := by
    rw [← Matrix.mul_assoc, Matrix.mul_hermitianPseudoInverse_mul hherm]
  have hquad : ∀ v : n → ℝ,
      let d := M *ᵥ v - (M * (((Mᵀ * M).hermitianPseudoInverse * Mᵀ) * M)) *ᵥ v
      d ⬝ᵥ d = 0 := by
    intro v
    set P := ((Mᵀ * M).hermitianPseudoInverse * Mᵀ) * M
    set d := M *ᵥ v - (M * P) *ᵥ v
    have hP_sym : (Mᵀ * M * P).IsSymm := by
      have heq : Mᵀ * M * P = Mᵀ * M := by simpa [P, Matrix.mul_assoc] using hproj
      rw [heq]
      exact hsym
    have hd_orth : Mᵀ *ᵥ d = 0 := by
      have heq : (Mᵀ * M * P) *ᵥ v = (Mᵀ * M) *ᵥ v := by
        simpa [P, Matrix.mul_assoc] using congrFun (congrArg Matrix.mulVec hproj) v
      calc Mᵀ *ᵥ d
          = Mᵀ *ᵥ (M *ᵥ v) - Mᵀ *ᵥ ((M * P) *ᵥ v) := Matrix.mulVec_sub _ _ _
        _ = (Mᵀ * M) *ᵥ v - (Mᵀ * M * P) *ᵥ v := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [heq, sub_self]
    have h1 : d ⬝ᵥ (M *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hd_orth, zero_dotProduct]
    have h2 : d ⬝ᵥ ((M * P) *ᵥ v) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hd_orth,
        zero_dotProduct]
    simp only [d, dotProduct_sub]
    linarith
  ext i j
  classical
  have h0 := (dotProduct_self_eq_zero).mp (hquad (Pi.single j 1))
  have hi := congrFun h0 i
  have hi' : (M *ᵥ Pi.single j 1) i =
      ((M * (((Mᵀ * M).hermitianPseudoInverse * Mᵀ) * M)) *ᵥ Pi.single j 1) i :=
    sub_eq_zero.mp hi
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hi'.symm

private lemma tendsto_entry_of_tendsto_l2_sum {m : Type*} [Fintype m] {N : ℕ}
    {f : ℝ → ℕ → m → ℝ} {g : ℕ → m → ℝ}
    (hsum : Tendsto (fun ε ↦ ∑ s ∈ Finset.range N, (f ε s - g s) ⬝ᵥ (f ε s - g s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    {t : ℕ} (htN : t < N) (i : m) :
    Tendsto (fun ε ↦ f ε t i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g t i)) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hsum ⊢
  intro r hr
  rcases hsum (r ^ 2) (sq_pos_of_pos hr) with ⟨δ, hδ, hclose⟩
  refine ⟨δ, hδ, fun {ε} hε_pos hε_dist ↦ ?_⟩
  have hd := hclose hε_pos hε_dist
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.range N, (f ε s - g s) ⬝ᵥ (f ε s - g s) :=
    Finset.sum_nonneg fun s _ ↦ dotProduct_self_star_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn] at hd
  have hsq : (f ε t i - g t i) ^ 2 ≤
      ∑ s ∈ Finset.range N, (f ε s - g s) ⬝ᵥ (f ε s - g s) := by
    have h1 : (f ε t i - g t i) ^ 2 ≤ (f ε t - g t) ⬝ᵥ (f ε t - g t) := by
      have hle := Finset.single_le_sum
        (f := fun k ↦ (f ε t k - g t k) * (f ε t k - g t k))
        (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      simpa [dotProduct, sq] using hle
    exact le_trans h1
      (Finset.single_le_sum (f := fun s ↦ (f ε s - g s) ⬝ᵥ (f ε s - g s))
        (fun s _ ↦ dotProduct_self_star_nonneg _)
        (Finset.mem_range.mpr htN))
  rw [Real.dist_eq, ← sq_lt_sq₀ (abs_nonneg _) hr.le, sq_abs]
  exact lt_of_le_of_lt hsq hd

private lemma tendsto_sum {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end MatrixContinuity

namespace LQSystem

variable {n m : Type*} [Fintype n] [Fintype m] {N : ℕ}

/-- Two-parameter closed-loop transition product
$H(t, l) = \prod_{i=l}^t (A_i + B_i K_i)$ for $t \ge l$, and $H(t, l) = I$ for $t < l$
(Section IV). -/
@[expose]
def stateProdMat [DecidableEq n] (sys : LQSystem n m N) (K : ℕ → Matrix m n ℝ) :
    ℕ → ℕ → Matrix n n ℝ
  | 0, l => if 0 < l then 1 else sys.A 0 + sys.B 0 * K 0
  | t + 1, l =>
    if t + 1 < l then 1
    else (sys.A (t + 1) + sys.B (t + 1) * K (t + 1)) * sys.stateProdMat K t l

theorem stateProdMat_of_lt [DecidableEq n] (sys : LQSystem n m N) (K : ℕ → Matrix m n ℝ)
    {t l : ℕ} (htl : t < l) : sys.stateProdMat K t l = 1 := by
  cases t with
  | zero =>
    rw [show sys.stateProdMat K 0 l = if 0 < l then 1 else sys.A 0 + sys.B 0 * K 0 from rfl]
    simp [htl]
  | succ t =>
    rw [show sys.stateProdMat K (t + 1) l =
        if t + 1 < l then 1
        else (sys.A (t + 1) + sys.B (t + 1) * K (t + 1)) * sys.stateProdMat K t l
      from rfl]
    simp [htl]

theorem stateProdMat_succ_of_le [DecidableEq n] (sys : LQSystem n m N) (K : ℕ → Matrix m n ℝ)
    {t l : ℕ} (hlt : l ≤ t + 1) :
    sys.stateProdMat K (t + 1) l =
      (sys.A (t + 1) + sys.B (t + 1) * K (t + 1)) * sys.stateProdMat K t l := by
  rw [show sys.stateProdMat K (t + 1) l =
      if t + 1 < l then 1
      else (sys.A (t + 1) + sys.B (t + 1) * K (t + 1)) * sys.stateProdMat K t l
    from rfl]
  simp [Nat.not_lt.mpr hlt]

theorem closedLoopTransition_succ_eq_stateProdMat [DecidableEq n] (sys : LQSystem n m N)
    (K : ℕ → Matrix m n ℝ) (t : ℕ) :
    sys.closedLoopTransition K (t + 1) = sys.stateProdMat K t 0 := by
  induction t with
  | zero => simp [stateProdMat]
  | succ t ih =>
    rw [closedLoopTransition_succ, ih, sys.stateProdMat_succ_of_le (K := K) (Nat.zero_le _)]

/-- Perturbed two-parameter transition matrix $H_\varepsilon(t, l)$ (Section IV). -/
noncomputable def perturbedStateProdMat [DecidableEq n] [DecidableEq m] (sys : LQSystem n m N)
    (ε : ℝ) : ℕ → ℕ → Matrix n n ℝ :=
  sys.stateProdMat (sys.perturbedGain ε)

/-- Composite perturbed feedback operator $\Lambda^\varepsilon_t = K^\varepsilon_t
H_\varepsilon(t - 1, 0)$ (Section IV). -/
@[expose]
noncomputable def perturbedLambda [DecidableEq n] [DecidableEq m] (sys : LQSystem n m N)
    (ε : ℝ) (t : ℕ) : Matrix m n ℝ :=
  sys.perturbedGain ε t * sys.closedLoopTransition (sys.perturbedGain ε) t

theorem perturbedState_eq_closedLoopTransition [DecidableEq n] [DecidableEq m]
    (sys : LQSystem n m N) (ε : ℝ) (x₀ : n → ℝ) (t : ℕ) :
    sys.perturbedState ε x₀ t = sys.closedLoopTransition (sys.perturbedGain ε) t *ᵥ x₀ := by
  have h0 : ∀ s, (sys.perturbedSys ε).closedLoopTraj (sys.perturbedGain ε) 0 0 s = 0 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [closedLoopTraj_succ, ih]
      simp
  have htr : ∀ s, (sys.perturbedSys ε).closedLoopTransition (sys.perturbedGain ε) s =
      sys.closedLoopTransition (sys.perturbedGain ε) s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [closedLoopTransition_succ, ih]
      rfl
  have h := (sys.perturbedSys ε).closedLoopTraj_eq_transition_add_zero (sys.perturbedGain ε) 0 x₀ t
  change (sys.perturbedSys ε).closedLoopTraj (sys.perturbedGain ε) 0 x₀ t = _
  rw [h, h0 t, add_zero, htr t]

theorem perturbedControl_eq_perturbedLambda_mulVec [DecidableEq n] [DecidableEq m]
    (sys : LQSystem n m N) (ε : ℝ) (x₀ : n → ℝ) (t : ℕ) :
    sys.perturbedControl ε x₀ t = sys.perturbedLambda ε t *ᵥ x₀ := by
  change sys.perturbedGain ε t *ᵥ sys.perturbedState ε x₀ t + (0 : ℕ → m → ℝ) t = _
  rw [sys.perturbedState_eq_closedLoopTransition, Pi.zero_apply, add_zero, perturbedLambda,
    ← Matrix.mulVec_mulVec]

/-- Limiting feedback operator $\Lambda^*_t = \lim_{\varepsilon \to 0^+} \Lambda^\varepsilon_t$
constructed from the strong limits of $u^\varepsilon(\cdot; e_j)$ when Problem (LQ) is open-loop
solvable. -/
noncomputable def perturbedLambdaLimit [DecidableEq n] [DecidableEq m] (sys : LQSystem n m N)
    (hsol : sys.IsOpenLoopSolvable) (t : ℕ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦
    (sys.tendsto_perturbedControl_of_openLoopSolvable
      (sys.zeroInit_cost_nonneg_of_openLoopSolvable (hsol 0)) (Pi.single j 1) (hsol _)).choose t i

/-- Limiting closed-loop fundamental matrix $H^*(t - 1, 0) = \lim_{\varepsilon \to 0^+}
H_\varepsilon(t - 1, 0)$. -/
noncomputable def perturbedTransitionLimit [DecidableEq n] [DecidableEq m]
    (sys : LQSystem n m N) (hsol : sys.IsOpenLoopSolvable) : ℕ → Matrix n n ℝ
  | 0 => 1
  | t + 1 =>
    sys.A t * sys.perturbedTransitionLimit hsol t +
      sys.B t * sys.perturbedLambdaLimit hsol t

/-- **Eq. `(40)` & open-loop optimality of $\Lambda^*$**: Under open-loop solvability,
$\Lambda^\varepsilon_t \to \Lambda^*_t$ in Frobenius $L^2(\mathbb{N}; \mathbb{R}^{m \times n})$
as $\varepsilon \to 0^+$, and for every initial state $x_0$, $u^*_t(x_0) = \Lambda^*_t x_0$
($t < N$) is an open-loop optimal control for Problem (LQ). -/
theorem tendsto_perturbedLambda_frobenius [DecidableEq n] [DecidableEq m] (sys : LQSystem n m N)
    (hsol : sys.IsOpenLoopSolvable) :
    (∀ t < N, ∀ (i : m) (j : n),
      Tendsto (fun ε ↦ sys.perturbedLambda ε t i j) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sys.perturbedLambdaLimit hsol t i j))) ∧
    Tendsto (fun ε ↦ ∑ t ∈ Finset.range N, ∑ i : m, ∑ j : n,
      (sys.perturbedLambda ε t i j - sys.perturbedLambdaLimit hsol t i j) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ x₀ : n → ℝ,
      sys.IsOpenLoopOptimal x₀
        (fun t ↦ if t < N then sys.perturbedLambdaLimit hsol t *ᵥ x₀ else 0) := by
  have hnonneg : ∀ u : ℕ → m → ℝ, 0 ≤ sys.cost 0 u :=
    sys.zeroInit_cost_nonneg_of_openLoopSolvable (hsol 0)
  have hentry : ∀ t < N, ∀ (i : m) (j : n),
      Tendsto (fun ε ↦ sys.perturbedLambda ε t i j) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sys.perturbedLambdaLimit hsol t i j)) := by
    intro t htN i j
    have hspec := (sys.tendsto_perturbedControl_of_openLoopSolvable hnonneg (Pi.single j 1)
      (hsol _)).choose_spec.2
    have hcol : ∀ ε, sys.perturbedLambda ε t i j =
        sys.perturbedControl ε (Pi.single j 1) t i := by
      intro ε
      rw [sys.perturbedControl_eq_perturbedLambda_mulVec, Matrix.mulVec_single_one,
        Matrix.col_apply]
    simp_rw [hcol, perturbedLambdaLimit, Matrix.of_apply]
    exact tendsto_entry_of_tendsto_l2_sum hspec htN i
  refine ⟨hentry, ?_, fun x₀ ↦ ?_⟩
  · have hzero : (0 : ℝ) = ∑ t ∈ Finset.range N, ∑ i : m, ∑ j : n,
        (sys.perturbedLambdaLimit hsol t i j - sys.perturbedLambdaLimit hsol t i j) ^ 2 := by
      simp
    conv_rhs => rw [hzero]
    refine tendsto_sum (Finset.range N) _ _ fun t ht ↦
      tendsto_sum Finset.univ _ _ fun i _ ↦
      tendsto_sum Finset.univ _ _ fun j _ ↦ ?_
    have hdiff := (hentry t (Finset.mem_range.mp ht) i j).sub
      (tendsto_const_nhds (x := sys.perturbedLambdaLimit hsol t i j))
    simpa only [sq] using hdiff.mul hdiff
  · rcases sys.tendsto_perturbedControl_of_openLoopSolvable hnonneg x₀ (hsol x₀) with
      ⟨ustar, hustar_opt, hustar_lim⟩
    have hagree : ∀ t < N, ustar t = sys.perturbedLambdaLimit hsol t *ᵥ x₀ := by
      intro t htN
      ext i
      have hlim1 : Tendsto (fun ε ↦ sys.perturbedControl ε x₀ t i)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (ustar t i)) :=
        tendsto_entry_of_tendsto_l2_sum hustar_lim htN i
      have hlim2 : Tendsto (fun ε ↦ sys.perturbedControl ε x₀ t i)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((sys.perturbedLambdaLimit hsol t *ᵥ x₀) i)) := by
        simp_rw [sys.perturbedControl_eq_perturbedLambda_mulVec, Matrix.mulVec, dotProduct]
        refine tendsto_sum Finset.univ _ _ fun j _ ↦ ?_
        exact (hentry t htN i j).mul (tendsto_const_nhds (x := x₀ j))
      have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot (le_refl 0)
      exact tendsto_nhds_unique hlim1 hlim2
    intro u
    have hcongr : sys.cost x₀ (fun t ↦ if t < N then sys.perturbedLambdaLimit hsol t *ᵥ x₀ else 0) =
        sys.cost x₀ ustar := by
      refine sys.cost_congr x₀ fun t ht ↦ ?_
      simp [ht, hagree t ht]
    rw [hcongr]
    exact hustar_opt u

/-- Convergence of the perturbed fundamental matrix $H_\varepsilon(t - 1, 0)$ to
`perturbedTransitionLimit` and representation of the optimal state trajectory
$x^*_t(x_0) = H^*(t - 1, 0) x_0$. -/
theorem tendsto_perturbedTransition [DecidableEq n] [DecidableEq m] (sys : LQSystem n m N)
    (hsol : sys.IsOpenLoopSolvable) :
    (∀ t ≤ N, ∀ i j : n,
      Tendsto (fun ε ↦ sys.closedLoopTransition (sys.perturbedGain ε) t i j)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (sys.perturbedTransitionLimit hsol t i j))) ∧
    ∀ (x₀ : n → ℝ) (t : ℕ), t ≤ N →
      sys.stateTraj x₀ (fun s ↦ if s < N then sys.perturbedLambdaLimit hsol s *ᵥ x₀ else 0) t =
        sys.perturbedTransitionLimit hsol t *ᵥ x₀ := by
  have hlam := (sys.tendsto_perturbedLambda_frobenius hsol).1
  refine ⟨?_, ?_⟩
  · intro t ht
    induction t with
    | zero =>
      intro i j
      simp [perturbedTransitionLimit]
    | succ t ih =>
      intro i j
      have htN : t < N := by omega
      have hstep : ∀ ε, sys.closedLoopTransition (sys.perturbedGain ε) (t + 1) i j =
          (∑ k : n, sys.A t i k * sys.closedLoopTransition (sys.perturbedGain ε) t k j) +
            (∑ k : m, sys.B t i k * sys.perturbedLambda ε t k j) := by
        intro ε
        rw [closedLoopTransition_succ, Matrix.add_mul, Matrix.mul_assoc]
        simp only [Matrix.add_apply, Matrix.mul_apply, perturbedLambda]
      simp_rw [hstep]
      simp only [perturbedTransitionLimit, Matrix.add_apply, Matrix.mul_apply]
      refine Tendsto.add ?_ ?_
      · refine tendsto_sum Finset.univ _ _ fun k _ ↦ ?_
        exact (tendsto_const_nhds (x := sys.A t i k)).mul (ih (by omega) k j)
      · refine tendsto_sum Finset.univ _ _ fun k _ ↦ ?_
        exact (tendsto_const_nhds (x := sys.B t i k)).mul (hlam t htN k j)
  · intro x₀ t ht
    induction t with
    | zero => simp [perturbedTransitionLimit]
    | succ t ih =>
      have htN : t < N := by omega
      simp only [stateTraj_succ, htN, ite_true, ih (by omega), perturbedTransitionLimit,
        Matrix.add_mulVec, ← Matrix.mulVec_mulVec]

/-- **Lemma 5**: Under open-loop solvability, for any subset
$\tilde{\mathbb{N}} \subseteq \{0, \dots, N-1\}$ on which the limiting state-transition matrix
$H^*(t - 1, 0)$ is invertible (which holds automatically for $\tilde{\mathbb{N}} = \{0\}$ since
$H^*(-1, 0) = I$), the perturbed feedback gain $K^\varepsilon_t$ converges in
$L^2(\tilde{\mathbb{N}}; \mathbb{R}^{m \times n})$ to $K^*_t = \Lambda^*_t (H^*(t - 1, 0))^{-1}$
as $\varepsilon \to 0^+$. -/
theorem tendsto_perturbedGain_on_invertible [DecidableEq n] [DecidableEq m] (sys : LQSystem n m N)
    (hsol : sys.IsOpenLoopSolvable) (Ntilde : Finset ℕ)
    (hsub : ∀ t ∈ Ntilde, t < N)
    (hinv : ∀ t ∈ Ntilde, IsUnit (sys.perturbedTransitionLimit hsol t).det) :
    let Kstar : ℕ → Matrix m n ℝ := fun t ↦
      sys.perturbedLambdaLimit hsol t * (sys.perturbedTransitionLimit hsol t)⁻¹
    Tendsto (fun ε ↦ ∑ t ∈ Ntilde, ∑ i : m, ∑ j : n,
      (sys.perturbedGain ε t i j - Kstar t i j) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  dsimp only
  have hlam := (sys.tendsto_perturbedLambda_frobenius hsol).1
  have htr := (sys.tendsto_perturbedTransition hsol).1
  have hzero : (0 : ℝ) = ∑ t ∈ Ntilde, ∑ i : m, ∑ j : n,
      ((sys.perturbedLambdaLimit hsol t * (sys.perturbedTransitionLimit hsol t)⁻¹) i j -
        (sys.perturbedLambdaLimit hsol t * (sys.perturbedTransitionLimit hsol t)⁻¹) i j) ^ 2 := by
    simp
  conv_rhs => rw [hzero]
  refine tendsto_sum Ntilde _ _ fun t ht ↦ ?_
  have htN : t < N := hsub t ht
  have htr_pi : Tendsto (fun ε ↦ sys.closedLoopTransition (sys.perturbedGain ε) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sys.perturbedTransitionLimit hsol t)) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ htr t (by omega) a b
  have hdet_lim : Tendsto (fun ε ↦ (sys.closedLoopTransition (sys.perturbedGain ε) t).det)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sys.perturbedTransitionLimit hsol t).det) :=
    continuous_matrix_det.continuousAt.tendsto.comp htr_pi
  have hev_unit : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      IsUnit (sys.closedLoopTransition (sys.perturbedGain ε) t).det := by
    have hopen : IsOpen {x : ℝ | x ≠ 0} := isOpen_ne
    have hmem : (sys.perturbedTransitionLimit hsol t).det ∈ {x : ℝ | x ≠ 0} :=
      (hinv t ht).ne_zero
    filter_upwards [hdet_lim.eventually (hopen.mem_nhds hmem)] with ε hne
    exact Ne.isUnit hne
  have hinv_entry : ∀ a b : n,
      Tendsto (fun ε ↦ (sys.closedLoopTransition (sys.perturbedGain ε) t)⁻¹ a b)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((sys.perturbedTransitionLimit hsol t)⁻¹ a b)) :=
    tendsto_matrix_inv_entrywise (htr t (by omega)) (hinv t ht)
  refine tendsto_sum Finset.univ _ _ fun i _ ↦ tendsto_sum Finset.univ _ _ fun j _ ↦ ?_
  have hK_entry : Tendsto (fun ε ↦ sys.perturbedGain ε t i j)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((sys.perturbedLambdaLimit hsol t * (sys.perturbedTransitionLimit hsol t)⁻¹) i j)) := by
    have hev_eq : (fun ε ↦ sys.perturbedGain ε t i j) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε ↦ (sys.perturbedLambda ε t *
          (sys.closedLoopTransition (sys.perturbedGain ε) t)⁻¹) i j) := by
      filter_upwards [hev_unit] with ε hunit
      simp only [perturbedLambda, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (sys.closedLoopTransition (sys.perturbedGain ε) t) hunit,
        Matrix.mul_one]
    rw [tendsto_congr' hev_eq]
    simp only [Matrix.mul_apply]
    refine tendsto_sum Finset.univ _ _ fun k _ ↦ ?_
    exact (hlam t htN i k).mul (hinv_entry k j)
  have hdiff := hK_entry.sub
    (tendsto_const_nhds
      (x := (sys.perturbedLambdaLimit hsol t * (sys.perturbedTransitionLimit hsol t)⁻¹) i j))
  simpa only [sq] using hdiff.mul hdiff

/-- **Eq. `(42)`**: Uniform quadratic energy bound on the state trajectory over $t \le N$:
there exists $L > 0$ depending only on the system coefficients such that
$|x_t|^2 \le L \left(|x_0|^2 + \sum_{s=0}^{N-1} |u_s|^2\right)$ for all $t \le N$. -/
theorem stateTraj_norm_sq_bound (sys : LQSystem n m N) :
    ∃ L : ℝ, 0 < L ∧ ∀ (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ), t ≤ N →
      sys.stateTraj x₀ u t ⬝ᵥ sys.stateTraj x₀ u t ≤
        L * (x₀ ⬝ᵥ x₀ + ∑ s ∈ Finset.range N, u s ⬝ᵥ u s) := by
  let cA : ℝ := ∑ t ∈ Finset.range N, ∑ i : n, ∑ j : n, (sys.A t i j) ^ 2
  let cB : ℝ := ∑ t ∈ Finset.range N, ∑ i : n, ∑ j : m, (sys.B t i j) ^ 2
  let M : ℝ := 2 * (cA + cB) + 1
  have hcA : 0 ≤ cA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcB : 0 ≤ cB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM : 1 ≤ M := by linarith
  have hstep_bound : ∀ (t : ℕ) (ht : t < N) (x : n → ℝ) (v : m → ℝ),
      (sys.A t *ᵥ x + sys.B t *ᵥ v) ⬝ᵥ (sys.A t *ᵥ x + sys.B t *ᵥ v) ≤
        M * (x ⬝ᵥ x + v ⬝ᵥ v) := by
    intro t ht x v
    have hA_norm : (sys.A t *ᵥ x) ⬝ᵥ (sys.A t *ᵥ x) ≤ cA * (x ⬝ᵥ x) := by
      have hrow : ∀ i : n, ((sys.A t *ᵥ x) i) ^ 2 ≤
          (∑ j : n, (sys.A t i j) ^ 2) * (x ⬝ᵥ x) := by
        intro i
        simp only [Matrix.mulVec, dotProduct]
        simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (sys.A t i) x
      calc (sys.A t *ᵥ x) ⬝ᵥ (sys.A t *ᵥ x)
          = ∑ i : n, ((sys.A t *ᵥ x) i) ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ i : n, (∑ j : n, (sys.A t i j) ^ 2) * (x ⬝ᵥ x) :=
            Finset.sum_le_sum fun i _ ↦ hrow i
        _ = (∑ i : n, ∑ j : n, (sys.A t i j) ^ 2) * (x ⬝ᵥ x) := by rw [Finset.sum_mul]
        _ ≤ cA * (x ⬝ᵥ x) :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum
                (fun s _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (Finset.mem_range.mpr ht))
              (dotProduct_self_star_nonneg x)
    have hB_norm : (sys.B t *ᵥ v) ⬝ᵥ (sys.B t *ᵥ v) ≤ cB * (v ⬝ᵥ v) := by
      have hrow : ∀ i : n, ((sys.B t *ᵥ v) i) ^ 2 ≤
          (∑ j : m, (sys.B t i j) ^ 2) * (v ⬝ᵥ v) := by
        intro i
        simp only [Matrix.mulVec, dotProduct]
        simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (sys.B t i) v
      calc (sys.B t *ᵥ v) ⬝ᵥ (sys.B t *ᵥ v)
          = ∑ i : n, ((sys.B t *ᵥ v) i) ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ i : n, (∑ j : m, (sys.B t i j) ^ 2) * (v ⬝ᵥ v) :=
            Finset.sum_le_sum fun i _ ↦ hrow i
        _ = (∑ i : n, ∑ j : m, (sys.B t i j) ^ 2) * (v ⬝ᵥ v) := by rw [Finset.sum_mul]
        _ ≤ cB * (v ⬝ᵥ v) :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum
                (fun s _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (Finset.mem_range.mpr ht))
              (dotProduct_self_star_nonneg v)
    have htri : (sys.A t *ᵥ x + sys.B t *ᵥ v) ⬝ᵥ (sys.A t *ᵥ x + sys.B t *ᵥ v) ≤
        2 * ((sys.A t *ᵥ x) ⬝ᵥ (sys.A t *ᵥ x)) + 2 * ((sys.B t *ᵥ v) ⬝ᵥ (sys.B t *ᵥ v)) := by
      simp only [dotProduct, Pi.add_apply]
      have hterm : ∀ i : n,
          ((sys.A t *ᵥ x) i + (sys.B t *ᵥ v) i) * ((sys.A t *ᵥ x) i + (sys.B t *ᵥ v) i) ≤
            2 * ((sys.A t *ᵥ x) i * (sys.A t *ᵥ x) i) +
              2 * ((sys.B t *ᵥ v) i * (sys.B t *ᵥ v) i) := by
        intro i
        nlinarith [sq_nonneg ((sys.A t *ᵥ x) i - (sys.B t *ᵥ v) i)]
      calc ∑ i : n, ((sys.A t *ᵥ x) i + (sys.B t *ᵥ v) i) * ((sys.A t *ᵥ x) i + (sys.B t *ᵥ v) i)
          ≤ ∑ i : n, (2 * ((sys.A t *ᵥ x) i * (sys.A t *ᵥ x) i) +
              2 * ((sys.B t *ᵥ v) i * (sys.B t *ᵥ v) i)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
    have hxx : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
    have hvv : 0 ≤ v ⬝ᵥ v := dotProduct_self_star_nonneg v
    nlinarith
  refine ⟨M ^ N, pow_pos (by linarith) N, fun x₀ u t ht ↦ ?_⟩
  have hind : ∀ s ≤ N,
      sys.stateTraj x₀ u s ⬝ᵥ sys.stateTraj x₀ u s ≤
        M ^ s * (x₀ ⬝ᵥ x₀ + ∑ k ∈ Finset.range s, u k ⬝ᵥ u k) := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      have hsN : s < N := by omega
      rw [stateTraj_succ]
      have h1 := hstep_bound s hsN (sys.stateTraj x₀ u s) (u s)
      have h2 := ih (by omega)
      have hMs : 1 ≤ M ^ s := one_le_pow₀ hM
      have hu_nn : 0 ≤ u s ⬝ᵥ u s := dotProduct_self_star_nonneg (u s)
      calc sys.stateTraj x₀ u (s + 1) ⬝ᵥ sys.stateTraj x₀ u (s + 1)
          ≤ M * (sys.stateTraj x₀ u s ⬝ᵥ sys.stateTraj x₀ u s + u s ⬝ᵥ u s) := h1
        _ ≤ M * (M ^ s * (x₀ ⬝ᵥ x₀ + ∑ k ∈ Finset.range s, u k ⬝ᵥ u k) + 1 * (u s ⬝ᵥ u s)) := by
            nlinarith [show 0 ≤ M by linarith]
        _ ≤ M * (M ^ s * (x₀ ⬝ᵥ x₀ + ∑ k ∈ Finset.range s, u k ⬝ᵥ u k) + M ^ s * (u s ⬝ᵥ u s)) := by
            gcongr
        _ = M ^ (s + 1) * (x₀ ⬝ᵥ x₀ + ∑ k ∈ Finset.range (s + 1), u k ⬝ᵥ u k) := by
            rw [Finset.sum_range_succ, pow_succ']
            ring
  have h1 := hind t ht
  have hpow : M ^ t ≤ M ^ N := pow_le_pow_right₀ hM ht
  have hsum_le : ∑ k ∈ Finset.range t, u k ⬝ᵥ u k ≤ ∑ k ∈ Finset.range N, u k ⬝ᵥ u k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
      fun k _ _ ↦ dotProduct_self_star_nonneg (u k)
  have hbase : 0 ≤ x₀ ⬝ᵥ x₀ + ∑ k ∈ Finset.range t, u k ⬝ᵥ u k :=
    add_nonneg (dotProduct_self_star_nonneg x₀)
      (Finset.sum_nonneg fun k _ ↦ dotProduct_self_star_nonneg (u k))
  nlinarith [pow_pos (by linarith : 0 < M) N]

/-- Perturbed-to-optimal state deviation bound (`main.tex:1060-1061`):
$|x^\varepsilon_t - x^*_t|^2 \le L \sum_{s=0}^{N-1} |u^\varepsilon_s - u^*_s|^2$ for all
$t \le N$. -/
theorem stateTraj_diff_norm_sq_bound [DecidableEq m] (sys : LQSystem n m N) :
    ∃ L : ℝ, 0 < L ∧ ∀ (ε : ℝ) (x₀ : n → ℝ) (ustar : ℕ → m → ℝ) (t : ℕ), t ≤ N →
      (sys.perturbedState ε x₀ t - sys.stateTraj x₀ ustar t) ⬝ᵥ
        (sys.perturbedState ε x₀ t - sys.stateTraj x₀ ustar t) ≤
        L * ∑ s ∈ Finset.range N,
          (sys.perturbedControl ε x₀ s - ustar s) ⬝ᵥ (sys.perturbedControl ε x₀ s - ustar s) := by
  rcases sys.stateTraj_norm_sq_bound with ⟨L, hL, hbound⟩
  refine ⟨L, hL, fun ε x₀ ustar t ht ↦ ?_⟩
  have hdiff : sys.perturbedState ε x₀ t - sys.stateTraj x₀ ustar t =
      sys.stateTraj 0 (sys.perturbedControl ε x₀ - ustar) t := by
    have htr : sys.perturbedState ε x₀ t = sys.stateTraj x₀ (sys.perturbedControl ε x₀) t := by
      rw [← sys.perturbedSys_stateTraj ε]
      exact ((sys.perturbedSys ε).stateTraj_closedLoopControl (sys.perturbedGain ε) 0 x₀ t).symm
    rw [htr, ← sys.stateTraj_sub, sub_self]
  rw [hdiff]
  simpa using hbound 0 (sys.perturbedControl ε x₀ - ustar) t ht

/-- **Eq. `(43)`**: Under open-loop solvability, the perturbed state trajectory $x^\varepsilon_t$
converges uniformly over $t \le N$ to $x^*_t = H^*(t - 1, 0) x_0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_perturbedState_sup [DecidableEq n] [DecidableEq m] (sys : LQSystem n m N)
    (hsol : sys.IsOpenLoopSolvable) (x₀ : n → ℝ) :
    let ustar : ℕ → m → ℝ := fun t ↦ if t < N then sys.perturbedLambdaLimit hsol t *ᵥ x₀ else 0
    let xstar : ℕ → n → ℝ := sys.stateTraj x₀ ustar
    Tendsto (fun ε ↦ Finset.sup' (Finset.range (N + 1)) Finset.nonempty_range_add_one
      (fun t ↦ (sys.perturbedState ε x₀ t - xstar t) ⬝ᵥ (sys.perturbedState ε x₀ t - xstar t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  dsimp only
  set ustar : ℕ → m → ℝ := fun t ↦ if t < N then sys.perturbedLambdaLimit hsol t *ᵥ x₀ else 0
  set xstar : ℕ → n → ℝ := sys.stateTraj x₀ ustar
  have hnonneg : ∀ u : ℕ → m → ℝ, 0 ≤ sys.cost 0 u :=
    sys.zeroInit_cost_nonneg_of_openLoopSolvable (hsol 0)
  have hu_lim : Tendsto (fun ε ↦ ∑ s ∈ Finset.range N,
      (sys.perturbedControl ε x₀ s - ustar s) ⬝ᵥ (sys.perturbedControl ε x₀ s - ustar s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlam := (sys.tendsto_perturbedLambda_frobenius hsol).1
    have hzero : (0 : ℝ) = ∑ s ∈ Finset.range N, (ustar s - ustar s) ⬝ᵥ (ustar s - ustar s) := by
      simp
    conv_rhs => rw [hzero]
    refine tendsto_sum (Finset.range N) _ _ fun s hs ↦ ?_
    have hsN : s < N := Finset.mem_range.mp hs
    simp only [ustar, hsN, ite_true, dotProduct]
    refine tendsto_sum Finset.univ _ _ fun i _ ↦ ?_
    have hi : Tendsto (fun ε ↦ sys.perturbedControl ε x₀ s i)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((sys.perturbedLambdaLimit hsol s *ᵥ x₀) i)) := by
      simp_rw [sys.perturbedControl_eq_perturbedLambda_mulVec, Matrix.mulVec, dotProduct]
      exact tendsto_sum Finset.univ _ _ fun j _ ↦
        (hlam s hsN i j).mul (tendsto_const_nhds (x := x₀ j))
    have hdiff := hi.sub (tendsto_const_nhds (x := (sys.perturbedLambdaLimit hsol s *ᵥ x₀) i))
    exact hdiff.mul hdiff
  rcases sys.stateTraj_diff_norm_sq_bound with ⟨L, hL, hbound⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hu_lim.const_mul L)
    (fun ε ↦ Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ N))
      (dotProduct_self_star_nonneg _))
    (fun ε ↦ Finset.sup'_le _ _ fun t ht ↦
      hbound ε x₀ ustar t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))

/-- Weak closed-loop optimal feedback gain $K^*_t = \Lambda^*_t (H^*(t - 1, 0))^+$ defined via the
Moore–Penrose pseudoinverse $M^+ = (M^\top M)^\dagger M^\top$ of $H^*(t - 1, 0)$ (agreeing with
$\lim_{\varepsilon \to 0^+} K^\varepsilon_t = \Lambda^*_t (H^*(t - 1, 0))^{-1}$ wherever
$H^*(t - 1, 0)$ is invertible). -/
noncomputable def weakClosedLoopOptimalGain [DecidableEq n] [DecidableEq m]
    (sys : LQSystem n m N) (hsol : sys.IsOpenLoopSolvable) (t : ℕ) : Matrix m n ℝ :=
  if t < N then
    let H := sys.perturbedTransitionLimit hsol t
    sys.perturbedLambdaLimit hsol t * ((Hᵀ * H).hermitianPseudoInverse * Hᵀ)
  else
    0

/-- **Theorem 4 (Sufficiency)**: Under open-loop solvability, the pair
$(K^*, 0)$ with $K^* = \mathrm{weakClosedLoopOptimalGain}$ is a weak closed-loop optimal
solution on every subset $\tilde{\mathbb{N}} \subseteq \mathbb{N}$. -/
theorem weakClosedLoopOptimal_of_openLoopSolvable [DecidableEq n] [DecidableEq m]
    (sys : LQSystem n m N) (hsol : sys.IsOpenLoopSolvable) (Ntilde : Set ℕ) :
    sys.IsWeakClosedLoopOptimal Ntilde (sys.weakClosedLoopOptimalGain hsol) 0 := by
  have hnonneg : ∀ u : ℕ → m → ℝ, 0 ≤ sys.cost 0 u :=
    sys.zeroInit_cost_nonneg_of_openLoopSolvable (hsol 0)
  have hopt_all := (sys.tendsto_perturbedLambda_frobenius hsol).2.2
  have htraj_all := (sys.tendsto_perturbedTransition hsol).2
  -- Kernel inclusion: H*(t - 1, 0) x₀ = 0 implies Λ*_t x₀ = 0 (for t < N)
  have hker : ∀ (t : ℕ) (ht : t < N) (x₀ : n → ℝ),
      sys.perturbedTransitionLimit hsol t *ᵥ x₀ = 0 →
      sys.perturbedLambdaLimit hsol t *ᵥ x₀ = 0 := by
    intro t htN x₀ hHx0
    let ustar : ℕ → m → ℝ := fun s ↦ if s < N then sys.perturbedLambdaLimit hsol s *ᵥ x₀ else 0
    let utilde : ℕ → m → ℝ := fun s ↦ if s < t then ustar s else 0
    let w : ℕ → m → ℝ := fun s ↦ if t ≤ s then ustar s else 0
    have hx_ut : ∀ s ≤ t, sys.stateTraj x₀ utilde s = sys.stateTraj x₀ ustar s := by
      intro s hs
      exact sys.stateTraj_congr fun r hr ↦ by simp [utilde, lt_of_lt_of_le hr hs]
    have hx_ut_after : ∀ s, t ≤ s → sys.stateTraj x₀ utilde s = 0 := by
      intro s hs
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
      induction k with
      | zero =>
        simp only [Nat.add_zero]
        rw [hx_ut t (le_refl t), htraj_all x₀ t (by omega), hHx0]
      | succ k ih =>
        rw [← Nat.add_assoc, stateTraj_succ, ih (by omega)]
        have hnotlt : ¬ t + k < t := by omega
        simp [utilde, hnotlt]
    have hx_w_before : ∀ s ≤ t, sys.stateTraj 0 w s = 0 := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [stateTraj_succ, ih (by omega)]
        have hnotle : ¬ t ≤ s := by omega
        simp [w, hnotle]
    have hx_w_after : ∀ s, t ≤ s → sys.stateTraj 0 w s = sys.stateTraj x₀ ustar s := by
      intro s hs
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
      induction k with
      | zero =>
        simp only [Nat.add_zero]
        rw [hx_w_before t (le_refl t), htraj_all x₀ t (by omega), hHx0]
      | succ k ih =>
        rw [← Nat.add_assoc, stateTraj_succ, stateTraj_succ, ih (by omega)]
        simp [w]
    have hcost_split : sys.cost x₀ ustar = sys.cost x₀ utilde + sys.cost 0 w := by
      simp only [cost_def]
      have hsplit1 := (Finset.sum_range_add_sum_Ico (fun s ↦
        sys.stageCost s (sys.stateTraj x₀ ustar s) (ustar s)) (by omega : t ≤ N)).symm
      have hsplit2 := (Finset.sum_range_add_sum_Ico (fun s ↦
        sys.stageCost s (sys.stateTraj x₀ utilde s) (utilde s)) (by omega : t ≤ N)).symm
      have hsplit3 := (Finset.sum_range_add_sum_Ico (fun s ↦
        sys.stageCost s (sys.stateTraj 0 w s) (w s)) (by omega : t ≤ N)).symm
      have hpre_eq :
          (∑ s ∈ Finset.range t, sys.stageCost s (sys.stateTraj x₀ ustar s) (ustar s)) =
          ∑ s ∈ Finset.range t, sys.stageCost s (sys.stateTraj x₀ utilde s) (utilde s) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hst : s < t := Finset.mem_range.mp hs
        rw [hx_ut s (by omega)]
        simp [utilde, hst]
      have hpre_w0 :
          (∑ s ∈ Finset.range t, sys.stageCost s (sys.stateTraj 0 w s) (w s)) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hst : s < t := Finset.mem_range.mp hs
        rw [hx_w_before s (by omega)]
        simp [stageCost_def, w, Nat.not_le.mpr hst]
      have hpost_eq :
          (∑ s ∈ Finset.Ico t N, sys.stageCost s (sys.stateTraj x₀ ustar s) (ustar s)) =
          ∑ s ∈ Finset.Ico t N, sys.stageCost s (sys.stateTraj 0 w s) (w s) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hts : t ≤ s := (Finset.mem_Ico.mp hs).1
        rw [hx_w_after s hts]
        simp [w, hts]
      have hpost_ut0 :
          (∑ s ∈ Finset.Ico t N, sys.stageCost s (sys.stateTraj x₀ utilde s) (utilde s)) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hts : t ≤ s := (Finset.mem_Ico.mp hs).1
        rw [hx_ut_after s hts]
        simp [stageCost_def, utilde, Nat.not_lt.mpr hts]
      have hterm_ut : sys.stateTraj x₀ utilde N ⬝ᵥ (sys.H *ᵥ sys.stateTraj x₀ utilde N) = 0 := by
        rw [hx_ut_after N (by omega), Matrix.mulVec_zero, dotProduct_zero]
      have hterm_w : sys.stateTraj 0 w N ⬝ᵥ (sys.H *ᵥ sys.stateTraj 0 w N) =
          sys.stateTraj x₀ ustar N ⬝ᵥ (sys.H *ᵥ sys.stateTraj x₀ ustar N) := by
        rw [hx_w_after N (by omega)]
      linarith
    have hutilde_opt : sys.IsOpenLoopOptimal x₀ utilde := by
      intro u
      have hw_nn : 0 ≤ sys.cost 0 w := hnonneg w
      have hmin := hopt_all x₀ u
      change sys.cost x₀ ustar ≤ sys.cost x₀ u at hmin
      linarith
    -- Minimal L²-norm property of ustar from Eq. (36)
    have hnorm_le : ∑ s ∈ Finset.range N, ustar s ⬝ᵥ ustar s ≤
        ∑ s ∈ Finset.range N, utilde s ⬝ᵥ utilde s := by
      have hlam := (sys.tendsto_perturbedLambda_frobenius hsol).1
      have hlim : Tendsto (fun ε ↦ ∑ s ∈ Finset.range N,
          sys.perturbedControl ε x₀ s ⬝ᵥ sys.perturbedControl ε x₀ s)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∑ s ∈ Finset.range N, ustar s ⬝ᵥ ustar s)) := by
        refine tendsto_sum (Finset.range N) _ _ fun s hs ↦ ?_
        have hsN : s < N := Finset.mem_range.mp hs
        simp only [ustar, hsN, ite_true, dotProduct]
        refine tendsto_sum Finset.univ _ _ fun i _ ↦ ?_
        have hi : Tendsto (fun ε ↦ sys.perturbedControl ε x₀ s i)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((sys.perturbedLambdaLimit hsol s *ᵥ x₀) i)) := by
          simp_rw [sys.perturbedControl_eq_perturbedLambda_mulVec, Matrix.mulVec, dotProduct]
          exact tendsto_sum Finset.univ _ _ fun j _ ↦
            (hlam s hsN i j).mul (tendsto_const_nhds (x := x₀ j))
        exact hi.mul hi
      have hbound_eps : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ∑ s ∈ Finset.range N, sys.perturbedControl ε x₀ s ⬝ᵥ sys.perturbedControl ε x₀ s ≤
            ∑ s ∈ Finset.range N, utilde s ⬝ᵥ utilde s := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hop_eps := (sys.perturbed_unique_closedLoop_solvable hnonneg hε).2.2.2.2 x₀
        have h1 : sys.cost x₀ utilde +
            ε * ∑ s ∈ Finset.range N, sys.perturbedControl ε x₀ s ⬝ᵥ sys.perturbedControl ε x₀ s ≤
            sys.perturbedCost ε x₀ (sys.perturbedControl ε x₀) := by
          rw [sys.perturbedCost_eq]
          have hmin := hutilde_opt (sys.perturbedControl ε x₀)
          linarith
        have h2 : sys.perturbedCost ε x₀ (sys.perturbedControl ε x₀) ≤
            sys.cost x₀ utilde + ε * ∑ s ∈ Finset.range N, utilde s ⬝ᵥ utilde s := by
          have hmin : sys.perturbedCost ε x₀ (sys.perturbedControl ε x₀) ≤
              sys.perturbedCost ε x₀ utilde := hop_eps utilde
          rw [sys.perturbedCost_eq ε x₀ utilde] at hmin
          exact hmin
        have hmul : ε * ∑ s ∈ Finset.range N,
            sys.perturbedControl ε x₀ s ⬝ᵥ sys.perturbedControl ε x₀ s ≤
            ε * ∑ s ∈ Finset.range N, utilde s ⬝ᵥ utilde s := by linarith
        exact le_of_mul_le_mul_left hmul hε
      have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot (le_refl 0)
      exact le_of_tendsto hlim hbound_eps
    have hsplit_norm1 := (Finset.sum_range_add_sum_Ico (fun s ↦ ustar s ⬝ᵥ ustar s)
      (by omega : t ≤ N)).symm
    have hsplit_norm2 := (Finset.sum_range_add_sum_Ico (fun s ↦ utilde s ⬝ᵥ utilde s)
      (by omega : t ≤ N)).symm
    have hpre_norm : ∑ s ∈ Finset.range t, ustar s ⬝ᵥ ustar s =
        ∑ s ∈ Finset.range t, utilde s ⬝ᵥ utilde s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp [utilde, Finset.mem_range.mp hs]
    have hpost_norm0 : ∑ s ∈ Finset.Ico t N, utilde s ⬝ᵥ utilde s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hts : t ≤ s := (Finset.mem_Ico.mp hs).1
      simp [utilde, Nat.not_lt.mpr hts]
    have hico_le : ∑ s ∈ Finset.Ico t N, ustar s ⬝ᵥ ustar s ≤ 0 := by linarith
    have hmem : t ∈ Finset.Ico t N := Finset.mem_Ico.mpr ⟨le_refl t, htN⟩
    have ht0 : ustar t ⬝ᵥ ustar t = 0 :=
      le_antisymm
        (le_trans
          (Finset.single_le_sum (f := fun s ↦ ustar s ⬝ᵥ ustar s)
            (fun s _ ↦ dotProduct_self_star_nonneg _) hmem)
          hico_le)
        (dotProduct_self_star_nonneg _)
    have hustar0 : ustar t = 0 := (dotProduct_self_eq_zero).mp ht0
    simpa [ustar, htN] using hustar0
  -- Conclude feedback realization u*(t) = K*(t) x*(t) for all t ∈ Ntilde
  rw [sys.isWeakClosedLoopOptimal_iff_forall_control]
  intro x₀
  let ustar : ℕ → m → ℝ := fun t ↦ if t < N then sys.perturbedLambdaLimit hsol t *ᵥ x₀ else 0
  refine ⟨ustar, fun t _ ↦ ?_, hopt_all x₀⟩
  by_cases htN : t < N
  · simp only [ustar, htN, ite_true, weakClosedLoopOptimalGain, Pi.zero_apply, add_zero]
    rw [htraj_all x₀ t (by omega), ← Matrix.mulVec_mulVec]
    set H := sys.perturbedTransitionLimit hsol t
    set P := (Hᵀ * H).hermitianPseudoInverse * Hᵀ
    have hdiff_H : H *ᵥ (x₀ - (P * H) *ᵥ x₀) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, matrix_mul_pseudoInverse_self H, sub_self]
    have hker_diff := hker t htN (x₀ - (P * H) *ᵥ x₀) hdiff_H
    rw [Matrix.mulVec_sub, sub_eq_zero] at hker_diff
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hker_diff
  · simp [ustar, weakClosedLoopOptimalGain, htN]

/-- **Theorem 4 (Equivalence)**: Problem (LQ) is open-loop solvable if and only
if it is weakly closed-loop solvable on $\tilde{\mathbb{N}}$ (for any $\tilde{\mathbb{N}}
\subseteq \mathbb{N}$). -/
theorem openLoopSolvable_iff_weakClosedLoopSolvable (sys : LQSystem n m N) (Ntilde : Set ℕ) :
    sys.IsOpenLoopSolvable ↔ sys.IsWeakClosedLoopSolvable Ntilde := by
  classical
  refine ⟨fun hsol ↦ ⟨sys.weakClosedLoopOptimalGain hsol, 0,
      sys.weakClosedLoopOptimal_of_openLoopSolvable hsol Ntilde⟩, fun hweak x₀ ↦ ?_⟩
  rcases hweak with ⟨Kstar, vstar, hopt⟩
  rcases ((sys.isWeakClosedLoopOptimal_iff_forall_control Ntilde Kstar vstar).mp hopt x₀) with
    ⟨ustar, _, hop⟩
  exact ⟨ustar, hop⟩

/-- **Theorem 4 (Full horizon $\mathbb{N} = \{0, \dots, N - 1\}$)**: Problem (LQ) is open-loop
solvable if and only if it is weakly closed-loop solvable on the full horizon `{t | t < N}`
(`main.tex:1022`). -/
theorem openLoopSolvable_iff_weakClosedLoopSolvable_fullHorizon (sys : LQSystem n m N) :
    sys.IsOpenLoopSolvable ↔ sys.IsWeakClosedLoopSolvable {t | t < N} :=
  sys.openLoopSolvable_iff_weakClosedLoopSolvable {t | t < N}

/-- **Theorem 4 (Prefix $\tilde{\mathbb{N}} = \{0, \dots, m_0\}$, $m_0 \le N - 2$)**:
specialization of `openLoopSolvable_iff_weakClosedLoopSolvable` to the nonempty horizon prefix
`Set.Iic m₀ ⊆ {t | t < N}` of `main.tex:191`. -/
theorem openLoopSolvable_iff_weakClosedLoopSolvable_prefix (sys : LQSystem n m N)
    {m₀ : ℕ} (_hm₀ : m₀ + 2 ≤ N) :
    sys.IsOpenLoopSolvable ↔ sys.IsWeakClosedLoopSolvable (Set.Iic m₀) :=
  sys.openLoopSolvable_iff_weakClosedLoopSolvable (Set.Iic m₀)

end LQSystem

end Papers.arxiv_2502_11415
