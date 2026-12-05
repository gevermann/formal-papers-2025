module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Augusto Paredes Salazar, James
   Usevitch, Ankit Goel, "Predictive Control Barrier Functions for Discrete-Time Linear Systems
   with Unmodeled Delays", arXiv:2510.01059 (v1), https://arxiv.org/abs/2510.01059. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Discrete-Time LQR Controller with Integrator State and Anti-Windup

This module formalizes Algorithm 1 (`\label{alg:LQR_Int}`) in Section V
(`\label{sec:simulations}`) of `arXiv:2510.01059v1`: the discrete-time linear quadratic
regulator (`LQR_int`) augmented with an integral error state and anti-windup feedback.

1. **Algorithm 1 (`lqrIntStep`)**:
   - Discrete error derivative approximation
     `lqrIntErrorDeriv T_s e e_prev = (1 / T_s) • (e - e_prev)`.
   - Augmented error vector `lqrIntAugError C_int T_s e e_prev` stacking `e_dt` and
     `C_int *ᵥ e` over `n ⊕ p`.
   - Preliminary LQR input `lqrIntLqrInput`, anti-windup integrator rate `lqrIntIntegrand`,
     and one-step controller update `lqrIntStep` returning `(u_nom_k, e_int_k)` with
     `u_nom_k = e_int_k`.
2. **Closed-loop controller rollout (`lqrIntRollout`)**:
   - Trajectory evolution via `Dynamics.stateRollout` tracking `(e_prev, u_prev, e_int_prev)`
     across steps when paired with a safety-filtered input sequence `u`.
3. **Structural and anti-windup properties**:
   - Block-gain splitting `lqrIntLqrInput_eq_split` and `finSumFinEquiv` bridge
     `lqrGainFromFin_mulVec_augError` for standard `Fin (n + p)` gain matrices.
   - Anti-windup update identity `lqrIntStep_eq_antiWindup_update`, steady-state fixed-point
     invariance `lqrIntStep_fixedPoint_of_zero_error`, and exponential anti-windup gap contraction
     `lqrIntStep_antiWindup_norm_eq` when tracking errors vanish.

## Main declarations

- `Papers.arxiv_2510_01059.lqrIntErrorDeriv`, `Papers.arxiv_2510_01059.lqrIntAugError`,
  `Papers.arxiv_2510_01059.lqrIntLqrInput`, `Papers.arxiv_2510_01059.lqrIntIntegrand`,
  `Papers.arxiv_2510_01059.lqrIntStep`, `Papers.arxiv_2510_01059.lqrIntRollout`,
  `Papers.arxiv_2510_01059.lqrIntNominalCmd`.
- `Papers.arxiv_2510_01059.lqrGainFromFin`,
  `Papers.arxiv_2510_01059.lqrGainFromFin_mulVec_augError`.
- `Papers.arxiv_2510_01059.lqrIntStep_eq_antiWindup_update`,
  `Papers.arxiv_2510_01059.lqrIntStep_fixedPoint_of_zero_error`,
  `Papers.arxiv_2510_01059.lqrIntStep_antiWindup_norm_eq`,
  `Papers.arxiv_2510_01059.lqrIntStep_antiWindup_decay_le`.

## Source correspondence

In `main.tex` (`arXiv:2510.01059v1`):
- Algorithm 1 `\label{alg:LQR_Int}` (lines 995–1021): `lqrIntErrorDeriv`, `lqrIntAugError`,
  `lqrIntLqrInput`, `lqrIntIntegrand`, `lqrIntStep`, `lqrIntStep_fst_eq_snd`,
  `lqrIntStep_eq_antiWindup_update`, `lqrIntStep_fixedPoint_of_zero_error`,
  `lqrIntStep_antiWindup_norm_eq`.
-/

public section

namespace Papers.arxiv_2510_01059

open Matrix

/-! ### 1. Algorithm 1 step definitions -/

section LqrIntDefs

variable {n m p : Type*}

/-- Discrete-time finite-difference error derivative $e_{\mathrm{dt}, k} = (e_k - e_{k-1}) / T_s$
(line 1 of Algorithm 1). Callers should guard with `0 < T_s` (or `T_s ≠ 0`). -/
noncomputable def lqrIntErrorDeriv (T_s : ℝ) (e e_prev : n → ℝ) : n → ℝ :=
  (1 / T_s) • (e - e_prev)

/-- Definitional identity for `lqrIntErrorDeriv`. -/
theorem lqrIntErrorDeriv_def (T_s : ℝ) (e e_prev : n → ℝ) :
    lqrIntErrorDeriv T_s e e_prev = (1 / T_s) • (e - e_prev) := by rfl

@[simp, grind =]
lemma lqrIntErrorDeriv_apply (T_s : ℝ) (e e_prev : n → ℝ) (i : n) :
    lqrIntErrorDeriv T_s e e_prev i = (e i - e_prev i) / T_s := by
  rw [lqrIntErrorDeriv_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, one_div, div_eq_inv_mul]

/-- When the error is constant ($e_k = e_{k-1}$), `lqrIntErrorDeriv` vanishes. -/
@[simp]
theorem lqrIntErrorDeriv_self (T_s : ℝ) (e : n → ℝ) :
    lqrIntErrorDeriv T_s e e = 0 := by
  ext i
  simp [lqrIntErrorDeriv_apply]

/-- When $e_k = e_{k-1} = 0$, `lqrIntErrorDeriv` vanishes. -/
theorem lqrIntErrorDeriv_zero (T_s : ℝ) :
    lqrIntErrorDeriv T_s (0 : n → ℝ) 0 = 0 :=
  lqrIntErrorDeriv_self T_s 0

/-- Augmented LQR error vector
$e_{\mathrm{aug}, k} = [e_{\mathrm{dt}, k}^\top \; (C_{\mathrm{int}} e_k)^\top]^\top$
over `n ⊕ p` (line 2 of Algorithm 1). -/
noncomputable def lqrIntAugError [Fintype n] (C_int : Matrix p n ℝ) (T_s : ℝ) (e e_prev : n → ℝ) :
    n ⊕ p → ℝ :=
  Sum.elim (lqrIntErrorDeriv T_s e e_prev) (C_int *ᵥ e)

/-- Definitional identity for `lqrIntAugError`. -/
theorem lqrIntAugError_def [Fintype n] (C_int : Matrix p n ℝ) (T_s : ℝ) (e e_prev : n → ℝ) :
    lqrIntAugError C_int T_s e e_prev =
      Sum.elim (lqrIntErrorDeriv T_s e e_prev) (C_int *ᵥ e) := by rfl

@[simp, grind =]
lemma lqrIntAugError_inl [Fintype n] (C_int : Matrix p n ℝ) (T_s : ℝ) (e e_prev : n → ℝ) (i : n) :
    lqrIntAugError C_int T_s e e_prev (Sum.inl i) = (e i - e_prev i) / T_s := by
  rw [lqrIntAugError_def, Sum.elim_inl, lqrIntErrorDeriv_apply]

@[simp, grind =]
lemma lqrIntAugError_inr [Fintype n] (C_int : Matrix p n ℝ) (T_s : ℝ) (e e_prev : n → ℝ) (j : p) :
    lqrIntAugError C_int T_s e e_prev (Sum.inr j) = (C_int *ᵥ e) j := by
  rw [lqrIntAugError_def, Sum.elim_inr]

section WithFintype

variable [Fintype n] [Fintype p]

/-- Preliminary LQR feedback input $u_{\mathrm{lqr}, k} = K_{\mathrm{lqr}} e_{\mathrm{aug}, k}$
(line 3 of Algorithm 1). -/
noncomputable def lqrIntLqrInput (K_lqr : Matrix m (n ⊕ p) ℝ) (C_int : Matrix p n ℝ)
    (T_s : ℝ) (e e_prev : n → ℝ) : m → ℝ :=
  K_lqr *ᵥ lqrIntAugError C_int T_s e e_prev

/-- Definitional identity for `lqrIntLqrInput`. -/
theorem lqrIntLqrInput_def (K_lqr : Matrix m (n ⊕ p) ℝ) (C_int : Matrix p n ℝ)
    (T_s : ℝ) (e e_prev : n → ℝ) :
    lqrIntLqrInput K_lqr C_int T_s e e_prev = K_lqr *ᵥ lqrIntAugError C_int T_s e e_prev := by
  rfl

/-- Integrator input rate
$u_{\mathrm{int}, k} = u_{\mathrm{lqr}, k} + \eta_{\mathrm{aw}} (u_{k-1} - e_{\mathrm{int}, k-1})$
incorporating anti-windup feedback (line 4 of Algorithm 1). -/
noncomputable def lqrIntIntegrand (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ)
    (T_s : ℝ) (e e_prev : n → ℝ) (u_prev e_int_prev : m → ℝ) : m → ℝ :=
  lqrIntLqrInput K_lqr C_int T_s e e_prev + η_aw • (u_prev - e_int_prev)

/-- Definitional identity for `lqrIntIntegrand`. -/
theorem lqrIntIntegrand_def (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ)
    (T_s : ℝ) (e e_prev : n → ℝ) (u_prev e_int_prev : m → ℝ) :
    lqrIntIntegrand K_lqr η_aw C_int T_s e e_prev u_prev e_int_prev =
      lqrIntLqrInput K_lqr C_int T_s e e_prev + η_aw • (u_prev - e_int_prev) := by rfl

/-- Single step of Algorithm 1 (`LQR_int`), returning `(u_{nom, k}, e_{int, k})` where
$e_{\mathrm{int}, k} = e_{\mathrm{int}, k-1} + T_s u_{\mathrm{int}, k}$ and
$u_{\mathrm{nom}, k} = e_{\mathrm{int}, k}$ (lines 5–6 of Algorithm 1). -/
noncomputable def lqrIntStep (e e_prev : n → ℝ) (u_prev e_int_prev : m → ℝ)
    (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ) (T_s : ℝ) :
    (m → ℝ) × (m → ℝ) :=
  let e_int_k := e_int_prev + T_s • lqrIntIntegrand K_lqr η_aw C_int T_s e e_prev u_prev e_int_prev
  (e_int_k, e_int_k)

/-- Definitional characterization of `lqrIntStep`. -/
theorem lqrIntStep_def (e e_prev : n → ℝ) (u_prev e_int_prev : m → ℝ)
    (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ) (T_s : ℝ) :
    lqrIntStep e e_prev u_prev e_int_prev K_lqr η_aw C_int T_s =
      (e_int_prev + T_s • lqrIntIntegrand K_lqr η_aw C_int T_s e e_prev u_prev e_int_prev,
       e_int_prev + T_s • lqrIntIntegrand K_lqr η_aw C_int T_s e e_prev u_prev e_int_prev) := by
  rfl

/-- Nominal command output of `lqrIntStep` coincides with the updated integrator state
($u_{\mathrm{nom}, k} = e_{\mathrm{int}, k}$). -/
@[simp]
theorem lqrIntStep_fst_eq_snd (e e_prev : n → ℝ) (u_prev e_int_prev : m → ℝ)
    (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ) (T_s : ℝ) :
    (lqrIntStep e e_prev u_prev e_int_prev K_lqr η_aw C_int T_s).1 =
      (lqrIntStep e e_prev u_prev e_int_prev K_lqr η_aw C_int T_s).2 := by
  rw [lqrIntStep_def]

/-- Componentwise evaluation of the updated integrator state `(lqrIntStep ...).2`. -/
theorem lqrIntStep_snd_eq (e e_prev : n → ℝ) (u_prev e_int_prev : m → ℝ)
    (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ) (T_s : ℝ) :
    (lqrIntStep e e_prev u_prev e_int_prev K_lqr η_aw C_int T_s).2 =
      e_int_prev +
        T_s • (lqrIntLqrInput K_lqr C_int T_s e e_prev + η_aw • (u_prev - e_int_prev)) := by
  rw [lqrIntStep_def, lqrIntIntegrand_def]

end WithFintype

end LqrIntDefs

/-! ### 2. Gain matrix bridges and block decomposition -/

section LqrGainSplit

/-- View a matrix `K : Matrix (Fin m) (Fin (n + p)) ℝ` as a block gain matrix
`Matrix (Fin m) (Fin n ⊕ Fin p) ℝ` via `finSumFinEquiv`. -/
def lqrGainFromFin {m n p : ℕ} (K : Matrix (Fin m) (Fin (n + p)) ℝ) :
    Matrix (Fin m) (Fin n ⊕ Fin p) ℝ :=
  K.submatrix id finSumFinEquiv

/-- Definitional identity for `lqrGainFromFin`. -/
theorem lqrGainFromFin_def {m n p : ℕ} (K : Matrix (Fin m) (Fin (n + p)) ℝ) :
    lqrGainFromFin K = K.submatrix id finSumFinEquiv := by rfl

@[simp, grind =]
lemma lqrGainFromFin_apply {m n p : ℕ} (K : Matrix (Fin m) (Fin (n + p)) ℝ)
    (i : Fin m) (j : Fin n ⊕ Fin p) :
    lqrGainFromFin K i j = K i (finSumFinEquiv j) := by
  rw [lqrGainFromFin_def, Matrix.submatrix_apply, id_eq]

/-- Block-matrix splitting of `lqrIntLqrInput`:
$K_{\mathrm{lqr}} e_{\mathrm{aug}, k}
= K_{\mathrm{dt}} e_{\mathrm{dt}, k} + K_{\mathrm{int}} (C_{\mathrm{int}} e_k)$,
where $K_{\mathrm{dt}}$ and $K_{\mathrm{int}}$ are the `inl` and `inr` column blocks of
$K_{\mathrm{lqr}}$. -/
theorem lqrIntLqrInput_eq_split {n m p : Type*} [Fintype n] [Fintype p]
    (K_lqr : Matrix m (n ⊕ p) ℝ) (C_int : Matrix p n ℝ) (T_s : ℝ) (e e_prev : n → ℝ) :
    lqrIntLqrInput K_lqr C_int T_s e e_prev =
      (K_lqr.submatrix id Sum.inl) *ᵥ lqrIntErrorDeriv T_s e e_prev +
        (K_lqr.submatrix id Sum.inr) *ᵥ (C_int *ᵥ e) := by
  ext i
  rw [lqrIntLqrInput_def, lqrIntAugError_def, Pi.add_apply, mulVec, dotProduct, mulVec,
    dotProduct, mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply, id_eq]

/-- Evaluation of `lqrIntLqrInput (lqrGainFromFin K)` against a `Fin (n + p)` gain matrix. -/
theorem lqrGainFromFin_mulVec_augError {m n p : ℕ} (K : Matrix (Fin m) (Fin (n + p)) ℝ)
    (C_int : Matrix (Fin p) (Fin n) ℝ) (T_s : ℝ) (e e_prev : Fin n → ℝ) (i : Fin m) :
    lqrIntLqrInput (lqrGainFromFin K) C_int T_s e e_prev i =
      (∑ j : Fin n, K i (Fin.castAdd p j) * ((e j - e_prev j) / T_s)) +
        ∑ q : Fin p, K i (Fin.natAdd n q) * (C_int *ᵥ e) q := by
  rw [lqrIntLqrInput_eq_split, Pi.add_apply, mulVec, dotProduct, mulVec, dotProduct]
  refine congr_arg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.submatrix_apply, id_eq, lqrGainFromFin_apply, finSumFinEquiv_apply_left,
      lqrIntErrorDeriv_apply]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.submatrix_apply, id_eq, lqrGainFromFin_apply, finSumFinEquiv_apply_right]

end LqrGainSplit

/-! ### 3. Anti-windup algebra and steady-state behavior -/

section AntiWindup

variable {n m p : Type*} [Fintype n] [Fintype p]

/-- Algebraic rearrangement of Algorithm 1 separating the anti-windup convex/affine combination of
`e_{int, k-1}` and `u_{k-1}` from the LQR feedback contribution:
$e_{\mathrm{int}, k} = (1 - T_s \eta_{\mathrm{aw}}) e_{\mathrm{int}, k-1}
+ (T_s \eta_{\mathrm{aw}}) u_{k-1} + T_s u_{\mathrm{lqr}, k}$. -/
theorem lqrIntStep_eq_antiWindup_update (e e_prev : n → ℝ) (u_prev e_int_prev : m → ℝ)
    (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ) (T_s : ℝ) :
    (lqrIntStep e e_prev u_prev e_int_prev K_lqr η_aw C_int T_s).2 =
      (1 - T_s * η_aw) • e_int_prev + (T_s * η_aw) • u_prev +
        T_s • lqrIntLqrInput K_lqr C_int T_s e e_prev := by
  ext i
  rw [lqrIntStep_snd_eq]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- **Zero-error steady-state invariance**: if $e_k = 0$, $e_{k-1} = 0$, and the applied input
equals the integrator state ($u_{k-1} = e_{\mathrm{int}, k-1}$), then Algorithm 1 preserves the
integrator state and command unchanged. -/
theorem lqrIntStep_fixedPoint_of_zero_error (e_int_prev : m → ℝ)
    (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ) (T_s : ℝ) :
    lqrIntStep (0 : n → ℝ) 0 e_int_prev e_int_prev K_lqr η_aw C_int T_s =
      (e_int_prev, e_int_prev) := by
  have haug : lqrIntAugError C_int T_s (0 : n → ℝ) 0 = 0 := by
    ext x
    cases x <;> simp
  have hlqr : lqrIntLqrInput K_lqr C_int T_s (0 : n → ℝ) 0 = 0 := by
    rw [lqrIntLqrInput_def, haug, mulVec_zero]
  ext i <;> simp [lqrIntStep_def, lqrIntIntegrand_def, hlqr]

/-- **Anti-windup tracking identity**: when tracking errors vanish ($e_k = e_{k-1} = 0$), the
discrepancy $e_{\mathrm{int}, k} - u_{k-1}$ shrinks by factor $(1 - T_s \eta_{\mathrm{aw}})$
relative to $e_{\mathrm{int}, k-1} - u_{k-1}$. -/
theorem lqrIntStep_sub_u_prev_of_zero_error (u_prev e_int_prev : m → ℝ)
    (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ) (T_s : ℝ) :
    (lqrIntStep (0 : n → ℝ) 0 u_prev e_int_prev K_lqr η_aw C_int T_s).2 - u_prev =
      (1 - T_s * η_aw) • (e_int_prev - u_prev) := by
  have haug : lqrIntAugError C_int T_s (0 : n → ℝ) 0 = 0 := by
    ext x
    cases x <;> simp
  have hlqr : lqrIntLqrInput K_lqr C_int T_s (0 : n → ℝ) 0 = 0 := by
    rw [lqrIntLqrInput_def, haug, mulVec_zero]
  ext i
  rw [Pi.sub_apply, lqrIntStep_eq_antiWindup_update, hlqr]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.sub_apply, smul_eq_mul, mul_zero,
    add_zero]
  ring

/-- **Anti-windup norm contraction**: when $e_k = e_{k-1} = 0$ and
$0 \le T_s \eta_{\mathrm{aw}} \le 1$,
$\lVert e_{\mathrm{int}, k} - u_{k-1} \rVert
= (1 - T_s \eta_{\mathrm{aw}}) \lVert e_{\mathrm{int}, k-1} - u_{k-1} \rVert$. -/
theorem lqrIntStep_antiWindup_norm_eq [Fintype m] (u_prev e_int_prev : m → ℝ)
    (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ) (T_s : ℝ)
    (hle : T_s * η_aw ≤ 1) :
    ‖(lqrIntStep (0 : n → ℝ) 0 u_prev e_int_prev K_lqr η_aw C_int T_s).2 - u_prev‖ =
      (1 - T_s * η_aw) * ‖e_int_prev - u_prev‖ := by
  rw [lqrIntStep_sub_u_prev_of_zero_error, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle)]

/-- General anti-windup discrepancy bound: when $0 < T_s$ and $T_s \eta_{\mathrm{aw}} \le 1$,
$\lVert e_{\mathrm{int}, k} - u_{k-1} \rVert \le
(1 - T_s \eta_{\mathrm{aw}}) \lVert e_{\mathrm{int}, k-1} - u_{k-1} \rVert
+ T_s \lVert u_{\mathrm{lqr}, k} \rVert$. -/
theorem lqrIntStep_antiWindup_decay_le [Fintype m] (e e_prev : n → ℝ) (u_prev e_int_prev : m → ℝ)
    (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ) (T_s : ℝ)
    (hT : 0 < T_s) (hle : T_s * η_aw ≤ 1) :
    ‖(lqrIntStep e e_prev u_prev e_int_prev K_lqr η_aw C_int T_s).2 - u_prev‖ ≤
      (1 - T_s * η_aw) * ‖e_int_prev - u_prev‖ +
        T_s * ‖lqrIntLqrInput K_lqr C_int T_s e e_prev‖ := by
  have hdiff : (lqrIntStep e e_prev u_prev e_int_prev K_lqr η_aw C_int T_s).2 - u_prev =
      (1 - T_s * η_aw) • (e_int_prev - u_prev) +
        T_s • lqrIntLqrInput K_lqr C_int T_s e e_prev := by
    ext i
    rw [Pi.sub_apply, lqrIntStep_eq_antiWindup_update]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hdiff]
  calc
    ‖(1 - T_s * η_aw) • (e_int_prev - u_prev) +
        T_s • lqrIntLqrInput K_lqr C_int T_s e e_prev‖ ≤
        ‖(1 - T_s * η_aw) • (e_int_prev - u_prev)‖ +
          ‖T_s • lqrIntLqrInput K_lqr C_int T_s e e_prev‖ := norm_add_le _ _
    _ = (1 - T_s * η_aw) * ‖e_int_prev - u_prev‖ +
          T_s * ‖lqrIntLqrInput K_lqr C_int T_s e e_prev‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle),
        Real.norm_of_nonneg hT.le]

end AntiWindup

/-! ### 4. Closed-loop LQR-integrator rollout -/

section Rollout

variable {n m p : Type*} [Fintype n] [Fintype p]

/-- Closed-loop trajectory of Algorithm 1 tracking `(e_prev, e_int_prev) : (n → ℝ) × (m → ℝ)`
driven by tracking errors `e : ℕ → n → ℝ` and applied/filtered controls `u_prev_seq : ℕ → m → ℝ`
(where `u_prev_seq k` supplies $u_{k-1}$), defined via `Dynamics.stateRollout`. -/
noncomputable def lqrIntRollout (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ)
    (T_s : ℝ) (s₀ : (n → ℝ) × (m → ℝ)) (e : ℕ → n → ℝ) (u_prev_seq : ℕ → m → ℝ) :
    ℕ → (n → ℝ) × (m → ℝ) :=
  Dynamics.stateRollout
    (fun _ s pair ↦
      let res := lqrIntStep pair.1 s.1 pair.2 s.2 K_lqr η_aw C_int T_s
      (pair.1, res.2))
    s₀
    (fun k ↦ (e k, u_prev_seq k))

/-- Definitional bridge from `lqrIntRollout` to `Dynamics.stateRollout`. -/
theorem lqrIntRollout_def (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ)
    (T_s : ℝ) (s₀ : (n → ℝ) × (m → ℝ)) (e : ℕ → n → ℝ) (u_prev_seq : ℕ → m → ℝ) :
    lqrIntRollout K_lqr η_aw C_int T_s s₀ e u_prev_seq =
      Dynamics.stateRollout
        (fun _ s pair ↦
          let res := lqrIntStep pair.1 s.1 pair.2 s.2 K_lqr η_aw C_int T_s
          (pair.1, res.2))
        s₀ (fun k ↦ (e k, u_prev_seq k)) := by rfl

@[simp, grind =]
lemma lqrIntRollout_zero (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ)
    (T_s : ℝ) (s₀ : (n → ℝ) × (m → ℝ)) (e : ℕ → n → ℝ) (u_prev_seq : ℕ → m → ℝ) :
    lqrIntRollout K_lqr η_aw C_int T_s s₀ e u_prev_seq 0 = s₀ := by rfl

@[simp, grind =]
lemma lqrIntRollout_succ (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ)
    (T_s : ℝ) (s₀ : (n → ℝ) × (m → ℝ)) (e : ℕ → n → ℝ) (u_prev_seq : ℕ → m → ℝ) (k : ℕ) :
    lqrIntRollout K_lqr η_aw C_int T_s s₀ e u_prev_seq (k + 1) =
      (e k,
        (lqrIntStep (e k) (lqrIntRollout K_lqr η_aw C_int T_s s₀ e u_prev_seq k).1
          (u_prev_seq k) (lqrIntRollout K_lqr η_aw C_int T_s s₀ e u_prev_seq k).2
          K_lqr η_aw C_int T_s).2) := by
  rfl

/-- At every step $k \ge 1$ (with $s_0.1 = e_{-1}$), the stored previous error in
`lqrIntRollout` is `e (k - 1)`. -/
theorem lqrIntRollout_errPrev_succ (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ)
    (T_s : ℝ) (s₀ : (n → ℝ) × (m → ℝ)) (e : ℕ → n → ℝ) (u_prev_seq : ℕ → m → ℝ) (k : ℕ) :
    (lqrIntRollout K_lqr η_aw C_int T_s s₀ e u_prev_seq (k + 1)).1 = e k := by
  rw [lqrIntRollout_succ]

/-- The nominal control output $u_{\mathrm{nom}, k} = e_{\mathrm{int}, k}$ at step
$k \in \mathbb{N}$ is `(lqrIntRollout ... (k + 1)).2`. -/
noncomputable def lqrIntNominalCmd (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ)
    (T_s : ℝ) (s₀ : (n → ℝ) × (m → ℝ)) (e : ℕ → n → ℝ) (u_prev_seq : ℕ → m → ℝ) (k : ℕ) :
    m → ℝ :=
  (lqrIntRollout K_lqr η_aw C_int T_s s₀ e u_prev_seq (k + 1)).2

/-- Definitional identity for `lqrIntNominalCmd`. -/
theorem lqrIntNominalCmd_def (K_lqr : Matrix m (n ⊕ p) ℝ) (η_aw : ℝ) (C_int : Matrix p n ℝ)
    (T_s : ℝ) (s₀ : (n → ℝ) × (m → ℝ)) (e : ℕ → n → ℝ) (u_prev_seq : ℕ → m → ℝ) (k : ℕ) :
    lqrIntNominalCmd K_lqr η_aw C_int T_s s₀ e u_prev_seq k =
      (lqrIntRollout K_lqr η_aw C_int T_s s₀ e u_prev_seq (k + 1)).2 := by rfl

end Rollout

end Papers.arxiv_2510_01059
