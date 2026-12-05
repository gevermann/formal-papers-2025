module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danni Zhang, Dongling Wang, "Convergence to
   equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation", arXiv:2509.10180
   (v1), https://arxiv.org/abs/2509.10180. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10180.LyapunovStability
public import Papers.arxiv_2509_10180.TwoLIScheme

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Steady-State Errata Counterexamples and Concrete Dynamic Grid Witnesses

This module provides:
1. Public compiling counterexamples (and non-vacuity witnesses) under standard Lean axioms to the
   literal `\eqref{eq2222}` ($F'$ instead of $F_K'$) conclusions of Theorem 3.9 (`NCHV3.tex`,
   lines 735–737) and Theorem 4.5 (`NCHV3.tex`, lines 972–974) using a $C^\infty$, $1$-periodic,
   even, strictly positive kernel $J_{\mathrm{cont}}$ and a zero-mean state on the $3 \times 3$
   periodic grid ($L = 1, N = 3$).
2. Concrete non-degenerate dynamic ($u_h^1 \ne u_h^0$) zero-mean trajectories on the $3 \times 3$
   periodic grid inhabiting all five discrete schemes (`IsBackwardEulerSeq`,
   `IsConvexSplittingSeq`, `IsSSI1Seq`, `IsBDF2Seq`, `IsTwoLISeq`) in their energy-stable and
   equilibrium-convergent regimes.

## Main declarations

- `errataKernelCont`, `errataKernel`, `errataProfile`, `errataChemPot`: explicit $C^\infty$
  $1$-periodic even strictly positive kernel and zero-mean $3 \times 3$ grid profile with
  $u_0(0, \cdot) = 11/10 > K = 21/20$ satisfying `IsTruncSteadyState` while violating
  `IsSteadyState` Eq. (3.8).
- `exists_ssi1Seq_zeroMean_counterexample`, `not_every_ssi1Seq_limit_isSteadyState`: non-vacuity
  witness and disproof of the literal `\eqref{eq2222}` conclusion in Theorem 3.9.
- `exists_twoLISeq_zeroMean_counterexample`, `not_every_twoLISeq_limit_isSteadyState`: non-vacuity
  witness and disproof of the literal `\eqref{eq2222}` conclusion in Theorem 4.5.
- `exists_dynamic_backwardEulerSeq_converging`, `exists_dynamic_convexSplittingSeq_converging`,
  `exists_dynamic_ssi1Seq_converging`, `exists_dynamic_bdf2Seq_converging`,
  `exists_dynamic_twoLISeq_converging`: concrete non-degenerate dynamic ($u^1 \ne u^0$) zero-mean
  trajectories on $N = 3, L = 1$ for all five fully discrete schemes.

## Source correspondence

- Section 3.3, Theorem 3.9 (`NCHV3.tex`, lines 735–737).
- Section 4.2, Theorem 4.5 (`NCHV3.tex`, lines 972–974).

## Formalization notes

- Theorems 3.9 and 4.5 cite Eq. (3.8) ($F'(u_h^\infty) = (u_h^\infty)^3 - u_h^\infty$)
  rather than the truncated steady-state equation with $F_K'(u_h^\infty)$, even though both proofs
  pass to the limit in schemes defined with $F_K'$. Disproved here via zero-mean steady states with
  $\max |u_h^\infty| > K$; repaired in `ssi1Seq_tendsto_truncSteadyState` and
  `twoLISeq_tendsto_truncSteadyState`.
-/

public section

namespace Papers.arxiv_2509_10180

noncomputable section

open scoped BigOperators ContDiff
open Filter Topology

/-! ### Finite $3 \times 3$ Periodic Grid Helpers and Upper-Tail Derivative Formula -/

private lemma sum_zmod_three {α : Type*} [AddCommMonoid α] (f : ZMod 3 → α) :
    ∑ i : ZMod 3, f i = f 0 + f 1 + f 2 := by
  change ∑ i : Fin 3, f i = f 0 + f 1 + f 2
  exact Fin.sum_univ_three f

private lemma sum_prod_zmod_three {α : Type*} [AddCommMonoid α] (f : ZMod 3 × ZMod 3 → α) :
    ∑ p : ZMod 3 × ZMod 3, f p =
      (f (0, 0) + f (0, 1) + f (0, 2)) +
        (f (1, 0) + f (1, 1) + f (1, 2)) +
        (f (2, 0) + f (2, 1) + f (2, 2)) := by
  rw [Fintype.sum_prod_type, sum_zmod_three, sum_zmod_three, sum_zmod_three, sum_zmod_three]

private lemma zmod_three_cases {P : ZMod 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : ZMod 3, P i := fun i ↦ by
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

/-- Pointwise formula for `truncPotentialDeriv K r` in the upper quadratic tail `K < r`. -/
theorem truncPotentialDeriv_eq_of_gt {K r : ℝ} (hK : 1 < K) (hr : K < r) :
    truncPotentialDeriv K r = (3 * K ^ 2 - 1) * r - 2 * K ^ 3 := by
  rw [← deriv_truncPotential hK r]
  have hloc : truncPotential K =ᶠ[𝓝 r] fun z : ℝ ↦
      ((3 * K ^ 2 - 1) / 2) * z ^ 2 - 2 * K ^ 3 * z + (1 / 4 : ℝ) * (3 * K ^ 4 + 1) := by
    refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun z hz ↦ ?_
    have hgt : K < z := hz
    simp [truncPotential_apply, hgt]
  rw [hloc.deriv_eq]
  have hd := (((hasDerivAt_pow 2 r).const_mul ((3 * K ^ 2 - 1) / 2)).fun_sub
    ((hasDerivAt_id r).const_mul (2 * K ^ 3))).add_const ((1 / 4 : ℝ) * (3 * K ^ 4 + 1))
  exact hd.deriv.trans (by simp; ring)

/-- Any periodic cell-grid function with vanishing discrete Laplacian is spatially constant. -/
theorem const_of_laplacianH_eq_zero {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N] {v : CellGrid N}
    (hlap : laplacianH L v = 0) (p : ZMod N × ZMod N) :
    v p = v (0, 0) := by
  have hlap_proj : (fun q ↦ -laplacianH L (zeroMeanProj N v).1 q) = 0 := by
    rw [laplacianH_zeroMeanProj, hlap]
    funext q; simp
  have hzero : (zeroMeanProj N v).1 = 0 :=
    (negLaplacian_eq_zero_iff_of_mem_zeroMeanSubspace hL (zeroMeanProj N v).2).mp hlap_proj
  have hp := zeroMeanProj_apply_val v p
  have h00 := zeroMeanProj_apply_val v (0, 0)
  rw [hzero] at hp h00
  simp only [Pi.zero_apply] at hp h00
  linarith

/-! ### Smooth $1$-Periodic Even Strictly Positive Kernel and Zero-Mean Counterexample -/

/-- Explicit $C^\infty$, $1$-periodic, even, strictly positive interaction kernel on $\mathbb{R}^2$:
$J_{\mathrm{cont}}(x, y) = \frac{1673152}{56265} \left(\frac{1 + \cos(2\pi x)}{2}\right)^5 +
\frac{10249}{150040}$. -/
def errataKernelCont (xy : ℝ × ℝ) : ℝ :=
  (1673152 / 56265 : ℝ) * (((1 + Real.cos (2 * Real.pi * xy.1)) / 2) ^ 5) +
    (10249 / 150040 : ℝ)

theorem contDiff_errataKernelCont : ContDiff ℝ ∞ errataKernelCont := by
  unfold errataKernelCont
  fun_prop

theorem errataKernelCont_per_x (x y : ℝ) :
    errataKernelCont (x + 1, y) = errataKernelCont (x, y) := by
  unfold errataKernelCont
  dsimp only
  have harg : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  rw [harg, Real.cos_add_two_pi]

theorem errataKernelCont_per_y (x y : ℝ) :
    errataKernelCont (x, y + 1) = errataKernelCont (x, y) := by rfl

theorem errataKernelCont_even (x y : ℝ) :
    errataKernelCont (-x, -y) = errataKernelCont (x, y) := by
  unfold errataKernelCont
  dsimp only
  have harg : 2 * Real.pi * (-x) = -(2 * Real.pi * x) := by ring
  rw [harg, Real.cos_neg]

theorem errataKernelCont_pos (xy : ℝ × ℝ) : 0 < errataKernelCont xy := by
  unfold errataKernelCont
  have hcos : 0 ≤ (1 + Real.cos (2 * Real.pi * xy.1)) / 2 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * xy.1)]
  have hpow : 0 ≤ ((1 + Real.cos (2 * Real.pi * xy.1)) / 2) ^ 5 := pow_nonneg hcos 5
  nlinarith

/-- Sampled vertex-grid kernel $J = \mathrm{restrictVertex}\ 1\ 3\ J_{\mathrm{cont}}$ on the
$3 \times 3$ periodic grid ($L = 1, h = 1/3$). -/
def errataKernel : VertexGrid 3 :=
  restrictVertex 1 3 errataKernelCont

theorem errataKernel_eq_ite (q : ZMod 3 × ZMod 3) :
    errataKernel q = if q.1 = 0 then (78686 / 2640 : ℝ) else (257 / 2640 : ℝ) := by
  rcases q with ⟨i, j⟩
  unfold errataKernel
  rw [restrictVertex_apply]
  dsimp only
  revert i
  refine zmod_three_cases ?_ ?_ ?_
  · have hv : (0 : ZMod 3).val = 0 := by decide
    simp only [↓reduceIte, hv, Nat.cast_zero, zero_mul]
    unfold errataKernelCont
    dsimp only
    rw [mul_zero, Real.cos_zero]
    norm_num
  · have hne : ¬ ((1 : ZMod 3) = 0) := by decide
    have hv : (1 : ZMod 3).val = 1 := by decide
    simp only [hne, ↓reduceIte, hv, Nat.cast_one, gridStep_def]
    unfold errataKernelCont
    dsimp only
    have harg : 2 * Real.pi * (1 * (1 / (3 : ℕ))) = Real.pi - Real.pi / 3 := by
      push_cast; ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · have hne : ¬ ((2 : ZMod 3) = 0) := by decide
    have hv : (2 : ZMod 3).val = 2 := by decide
    simp only [hne, ↓reduceIte, hv, Nat.cast_ofNat, gridStep_def]
    unfold errataKernelCont
    dsimp only
    have harg : 2 * Real.pi * (2 * (1 / 3)) = Real.pi / 3 + Real.pi := by ring
    rw [harg, Real.cos_add, Real.cos_pi, Real.sin_pi, mul_zero, sub_zero, Real.cos_pi_div_three]
    norm_num

theorem errataKernel_pos (q : ZMod 3 × ZMod 3) : 0 < errataKernel q := by
  rw [errataKernel_eq_ite]
  split_ifs <;> norm_num

theorem errataKernel_nonneg (q : ZMod 3 × ZMod 3) : 0 ≤ errataKernel q :=
  (errataKernel_pos q).le

theorem errataKernel_even : IsEvenVertex errataKernel := by
  rw [isEvenVertex_iff]
  rintro ⟨i, j⟩
  rw [errataKernel_eq_ite, errataKernel_eq_ite]
  dsimp only
  have h0 : -(0 : ZMod 3) = 0 := by decide
  have h1 : ¬ (-(1 : ZMod 3) = 0) := by decide
  have h1' : ¬ ((1 : ZMod 3) = 0) := by decide
  have h2 : ¬ (-(2 : ZMod 3) = 0) := by decide
  have h2' : ¬ ((2 : ZMod 3) = 0) := by decide
  revert i
  exact zmod_three_cases (by simp [h0]) (by simp [h1, h1']) (by simp [h2, h2'])

theorem convOne_errataKernel : convOne 1 errataKernel = 10 := by
  rw [convOne_def, gridStep_def, sum_prod_zmod_three]
  simp only [errataKernel_eq_ite]
  have h10 : ¬ ((1 : ZMod 3) = 0) := by decide
  have h20 : ¬ ((2 : ZMod 3) = 0) := by decide
  simp only [ ↓reduceIte, h10, h20]
  norm_num

theorem nonlocalGap_errataKernel : nonlocalGap 1 1 errataKernel = 9 := by
  rw [nonlocalGap_def, convOne_errataKernel]
  norm_num

/-- Zero-mean cell-grid profile $u_{\mathrm{err}}$ on $N = 3$: $u_{\mathrm{err}}(0, j) = 11/10 > K =
21/20$ and $u_{\mathrm{err}}(1, j) = u_{\mathrm{err}}(2, j) = -11/20$. -/
def errataProfile : CellGrid 3 :=
  fun p ↦ if p.1 = 0 then (11 / 10 : ℝ) else -(11 / 20 : ℝ)

theorem errataProfile_zeroMean : cellInner errataProfile (oneCellGrid 3) = 0 := by
  rw [cellInner_def, sum_prod_zmod_three]
  have h10 : ¬ ((1 : ZMod 3) = 0) := by decide
  have h20 : ¬ ((2 : ZMod 3) = 0) := by decide
  simp only [errataProfile, oneCellGrid_apply, ↓reduceIte, h10, h20]
  norm_num

theorem gridConv_errataProfile (p : ZMod 3 × ZMod 3) :
    gridConv 1 errataKernel errataProfile p =
      if p.1 = 0 then (287573 / 26400 : ℝ) else -(287573 / 52800 : ℝ) := by
  rcases p with ⟨i, j⟩
  rw [gridConv_apply, gridStep_def, sum_prod_zmod_three]
  simp only [errataKernel_eq_ite, errataProfile]
  revert i
  refine zmod_three_cases ?_ ?_ ?_ <;> {
    have h10 : ¬ ((1 : ZMod 3) = 0) := by decide
    have h20 : ¬ ((2 : ZMod 3) = 0) := by decide
    have s00 : (0 : ZMod 3) - 0 = 0 := by decide
    have s01 : (0 : ZMod 3) - 1 = 2 := by decide
    have s02 : (0 : ZMod 3) - 2 = 1 := by decide
    have s10 : (1 : ZMod 3) - 0 = 1 := by decide
    have s11 : (1 : ZMod 3) - 1 = 0 := by decide
    have s12 : (1 : ZMod 3) - 2 = 2 := by decide
    have s20 : (2 : ZMod 3) - 0 = 2 := by decide
    have s21 : (2 : ZMod 3) - 1 = 1 := by decide
    have s22 : (2 : ZMod 3) - 2 = 0 := by decide
    simp only [s00, s01, s02, s10, s11, s12, s20, s21, s22, ↓reduceIte, h10, h20]
    norm_num
  }

/-- Constant chemical potential $\mu_{K,h}(u_{\mathrm{err}}) \equiv \frac{3961}{12000}$ at
$K = \frac{21}{20}$. -/
def errataChemPot : CellGrid 3 :=
  truncChemPotential 1 1 (21 / 20) errataKernel errataProfile

theorem errataChemPot_eq_const (p : ZMod 3 × ZMod 3) :
    errataChemPot p = (3961 / 12000 : ℝ) := by
  have hK : (1 : ℝ) < 21 / 20 := by norm_num
  have hd_hi : truncPotentialDeriv (21 / 20) (11 / 10) = 223 / 1000 := by
    rw [truncPotentialDeriv_eq_of_gt hK (by norm_num)]
    norm_num
  have hd_lo : truncPotentialDeriv (21 / 20) (-(11 / 20)) = 3069 / 8000 := by
    rw [truncPotentialDeriv_eq_of_abs_le hK (by norm_num)]
    norm_num
  unfold errataChemPot
  rw [truncChemPotential_apply, convOne_errataKernel, gridConv_errataProfile]
  rcases p with ⟨i, j⟩
  revert i
  refine zmod_three_cases ?_ ?_ ?_
  · simp only [errataProfile, ↓reduceIte, hd_hi]; norm_num
  · have h10 : ¬ ((1 : ZMod 3) = 0) := by decide
    simp only [errataProfile, h10, ↓reduceIte, hd_lo]; norm_num
  · have h20 : ¬ ((2 : ZMod 3) = 0) := by decide
    simp only [errataProfile, h20, ↓reduceIte, hd_lo]; norm_num

theorem laplacianH_errataChemPot_eq_zero : laplacianH 1 errataChemPot = 0 := by
  funext p
  simp only [laplacianH_apply, diffX_apply, diffY_apply, gradX_apply, gradY_apply,
    errataChemPot_eq_const, Pi.zero_apply]
  ring

theorem isTruncSteadyState_errata :
    IsTruncSteadyState 1 1 (21 / 20) errataKernel errataProfile errataProfile errataChemPot :=
  (isTruncSteadyState_iff 1 1 (21 / 20) errataKernel errataProfile errataProfile errataChemPot).mpr
    ⟨rfl, laplacianH_errataChemPot_eq_zero, rfl⟩

/-- `errataProfile` and `errataChemPot` violate the untruncated steady-state system `IsSteadyState`
Eq. (3.8) (`\eqref{eq2222}`) at grid cell `(0, 0)` because $F'(11/10) = 231/1000 \ne 223/1000 =
F_{21/20}'(11/10)$. -/
theorem not_isSteadyState_errata :
    ¬ IsSteadyState 1 1 errataKernel errataProfile errataProfile errataChemPot := by
  intro hst
  have heq := congrFun ((isSteadyState_iff 1 1 errataKernel errataProfile errataProfile
    errataChemPot).mp hst).2 (0, 0)
  rw [errataChemPot_eq_const, chemPotential_apply, convOne_errataKernel,
    gridConv_errataProfile] at heq
  simp only [errataProfile, ↓reduceIte] at heq
  norm_num at heq

/-! ### Public Counterexamples for Theorems 3.9 and 4.5 -/

/-- Non-vacuity witness for Theorem 3.9 (`NCHV3.tex`, lines 735–737): there exist $L, \tau,
\varepsilon > 0$, $K > 1$, $\beta = 3K^2 - 1$, $S \ge \beta / 2$, a $C^\infty$ $L$-periodic even
strictly positive kernel $J_{\mathrm{cont}}$, and a zero-mean SSI1 trajectory $(u_h^n,
\mu_h^n)_{n \ge 0}$ on $N = 3$ converging to $(u_h^\infty, \mu_h^\infty)$ that solves
`IsTruncSteadyState` (with $F_K'$) while violating `IsSteadyState` Eq. (3.8) (`\eqref{eq2222}`). -/
theorem exists_ssi1Seq_zeroMean_counterexample :
    ∃ (L τ ε K S β : ℝ) (J_cont : ℝ × ℝ → ℝ) (u μ_seq : ℕ → CellGrid 3)
      (u_inf μ_inf : CellGrid 3),
      0 < L ∧ 0 < τ ∧ 0 < ε ∧ 1 < K ∧
      HasBoundedSecondDeriv (truncPotential K) β ∧ β / 2 ≤ S ∧
      ContDiff ℝ ∞ J_cont ∧
      (∀ x y, J_cont (x + L, y) = J_cont (x, y)) ∧
      (∀ x y, J_cont (x, y + L) = J_cont (x, y)) ∧
      (∀ xy, 0 < J_cont xy) ∧
      IsEvenVertex (restrictVertex L 3 J_cont) ∧
      cellInner (u 0) (oneCellGrid 3) = 0 ∧
      IsSSI1Seq L τ ε K S (restrictVertex L 3 J_cont) u μ_seq ∧
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto μ_seq atTop (𝓝 μ_inf) ∧
      IsTruncSteadyState L ε K (restrictVertex L 3 J_cont) (u 0) u_inf μ_inf ∧
      ¬ IsSteadyState L ε (restrictVertex L 3 J_cont) (u 0) u_inf μ_inf := by
  set K : ℝ := 21 / 20
  have hK : 1 < K := by dsimp [K]; norm_num
  set β : ℝ := 3 * K ^ 2 - 1
  have hβ : HasBoundedSecondDeriv (truncPotential K) β := hasBoundedSecondDeriv_truncPotential hK
  refine ⟨1, 1, 1, K, β, β, errataKernelCont, fun _ ↦ errataProfile, fun _ ↦ errataChemPot,
    errataProfile, errataChemPot, one_pos, one_pos, one_pos, hK, hβ, ?_,
    contDiff_errataKernelCont, errataKernelCont_per_x, errataKernelCont_per_y,
    errataKernelCont_pos, errataKernel_even, errataProfile_zeroMean, ?_,
    tendsto_const_nhds, tendsto_const_nhds, isTruncSteadyState_errata, not_isSteadyState_errata⟩
  · have hb : 0 < β := hβ.pos; linarith
  · rw [isSSI1Seq_iff]
    intro n
    rw [isSSI1Step_iff]
    refine ⟨?_, ?_⟩
    · rw [laplacianH_errataChemPot_eq_zero]; funext p; simp
    · funext p
      have hc : errataChemPot p =
          truncChemPotential 1 1 K errataKernel errataProfile p := rfl
      rw [hc, truncChemPotential_apply]
      change _ = truncPotentialDeriv K (errataProfile p) +
        β * (errataProfile p - errataProfile p) +
        1 ^ 2 * convOne 1 errataKernel * errataProfile p -
        1 ^ 2 * gridConv 1 errataKernel errataProfile p
      ring

/-- Disproof of the literal Eq. (3.8) conclusion in Theorem 3.9
(`NCHV3.tex`, lines 735–737): it is NOT true that every mass-conserving zero-mean SSI1 trajectory
under Assumption 3.1 and $S \ge \beta / 2$ has its limit satisfy the untruncated steady-state
equation `IsSteadyState` (Eq. (3.8)). -/
theorem not_every_ssi1Seq_limit_isSteadyState :
    ¬ (∀ (L τ ε K S β : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
        (u μ_seq : ℕ → CellGrid N) (u_inf μ_inf : CellGrid N),
        0 < L → 0 < τ → 0 < ε → 1 < K →
        HasBoundedSecondDeriv (truncPotential K) β → β / 2 ≤ S →
        (∀ q, 0 < J q) → IsEvenVertex J →
        cellInner (u 0) (oneCellGrid N) = 0 →
        IsSSI1Seq L τ ε K S J u μ_seq →
        Tendsto u atTop (𝓝 u_inf) →
        Tendsto μ_seq atTop (𝓝 μ_inf) →
        IsSteadyState L ε J (u 0) u_inf μ_inf) := by
  intro hall
  obtain ⟨L, τ, ε, K, S, β, J_cont, u, μ_seq, u_inf, μ_inf,
    hL, hτ, hε, hK, hβ, hS, _, _, _, hJ_pos, hJ_even, hm0, hseq, hu_lim, hμ_lim, _, hnot⟩ :=
    exists_ssi1Seq_zeroMean_counterexample
  exact hnot (hall L τ ε K S β (restrictVertex L 3 J_cont) u μ_seq u_inf μ_inf
    hL hτ hε hK hβ hS (fun q ↦ by rw [restrictVertex_apply]; exact hJ_pos _)
    hJ_even hm0 hseq hu_lim hμ_lim)

/-- Non-vacuity witness for Theorem 4.5 (`NCHV3.tex`, lines 972–974): there exist $L, \tau,
\varepsilon, C_J > 0$, $K > 1$, $\beta = 3K^2 - 1 < \frac{\gamma_0 + 1}{3}$,
$\tau < \frac{2(\gamma_0 + 1 - 3\beta)}{C_J \varepsilon^4}$, a $C^\infty$ $L$-periodic even
strictly positive kernel $J_{\mathrm{cont}}$ satisfying the uniform convolution-Laplacian estimate
`hCJ` with constant $C_J$, and a zero-mean 2LI trajectory $(u_h^n, \mu_h^n)_{n \ge 0}$ with
$(u_h^1 \| \mathbf{1}) = (u_h^0 \| \mathbf{1})$ converging to $(u_h^\infty, \mu_h^\infty)$ that
solves `IsTruncSteadyState` while violating `IsSteadyState` Eq. (3.8) (`\eqref{eq2222}`). -/
theorem exists_twoLISeq_zeroMean_counterexample :
    ∃ (L τ ε K β C_J : ℝ) (J_cont : ℝ × ℝ → ℝ) (u μ_seq : ℕ → CellGrid 3)
      (u_inf μ_inf : CellGrid 3),
      0 < L ∧ 0 < τ ∧ 0 < ε ∧ 1 < K ∧ 0 < C_J ∧
      HasBoundedSecondDeriv (truncPotential K) β ∧
      ContDiff ℝ ∞ J_cont ∧
      (∀ x y, J_cont (x + L, y) = J_cont (x, y)) ∧
      (∀ x y, J_cont (x, y + L) = J_cont (x, y)) ∧
      (∀ xy, 0 < J_cont xy) ∧
      IsEvenVertex (restrictVertex L 3 J_cont) ∧
      (∀ (φ ψ : CellGrid 3) (α : ℝ), 0 < α →
        -(2 * gridStep L 3 ^ 2 *
            cellInner (gridConv L (restrictVertex L 3 J_cont) ψ) (laplacianH L φ)) ≤
          (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2) ∧
      β < (nonlocalGap L ε (restrictVertex L 3 J_cont) + 1) / 3 ∧
      τ < 2 * (nonlocalGap L ε (restrictVertex L 3 J_cont) + 1 - 3 * β) / (C_J * ε ^ 4) ∧
      cellInner (u 0) (oneCellGrid 3) = 0 ∧
      cellInner (u 1) (oneCellGrid 3) = cellInner (u 0) (oneCellGrid 3) ∧
      IsTwoLISeq L τ ε K (restrictVertex L 3 J_cont) u μ_seq ∧
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto μ_seq atTop (𝓝 μ_inf) ∧
      IsTruncSteadyState L ε K (restrictVertex L 3 J_cont) (u 0) u_inf μ_inf ∧
      ¬ IsSteadyState L ε (restrictVertex L 3 J_cont) (u 0) u_inf μ_inf := by
  set K : ℝ := 21 / 20
  have hK : 1 < K := by dsimp [K]; norm_num
  set β : ℝ := 3 * K ^ 2 - 1
  have hβ : HasBoundedSecondDeriv (truncPotential K) β := hasBoundedSecondDeriv_truncPotential hK
  set C_J : ℝ := convLaplacianConst 1 errataKernelCont
  have hCJ_pos : 0 < C_J := convLaplacianConst_pos one_pos errataKernelCont
  have hβ_lt : β < (nonlocalGap 1 1 errataKernel + 1) / 3 := by
    rw [nonlocalGap_errataKernel]; dsimp [β, K]; norm_num
  have hnum_pos : 0 < nonlocalGap 1 1 errataKernel + 1 - 3 * β := by
    rw [nonlocalGap_errataKernel]; dsimp [β, K]; norm_num
  set τ : ℝ := (nonlocalGap 1 1 errataKernel + 1 - 3 * β) / C_J
  have hτ_pos : 0 < τ := div_pos hnum_pos hCJ_pos
  have hτ_lt : τ < 2 * (nonlocalGap 1 1 errataKernel + 1 - 3 * β) / (C_J * 1 ^ 4) := by
    dsimp only [τ]
    rw [one_pow, mul_one]
    exact div_lt_div_of_pos_right (lt_two_mul_self hnum_pos) hCJ_pos
  refine ⟨1, τ, 1, K, β, C_J, errataKernelCont, fun _ ↦ errataProfile, fun _ ↦ errataChemPot,
    errataProfile, errataChemPot, one_pos, hτ_pos, one_pos, hK, hCJ_pos, hβ,
    contDiff_errataKernelCont, errataKernelCont_per_x, errataKernelCont_per_y,
    errataKernelCont_pos, errataKernel_even,
    fun φ ψ α hα ↦ convLaplacianConst_spec one_pos contDiff_errataKernelCont
      errataKernelCont_per_x errataKernelCont_per_y 3 φ ψ hα,
    hβ_lt, hτ_lt, errataProfile_zeroMean, rfl, ?_, tendsto_const_nhds, tendsto_const_nhds,
    isTruncSteadyState_errata, not_isSteadyState_errata⟩
  rw [isTwoLISeq_iff]
  intro n
  rw [isTwoLIStep_iff]
  refine ⟨?_, ?_⟩
  · rw [laplacianH_errataChemPot_eq_zero]
    funext p; simp only [Pi.zero_apply]; ring
  · funext p
    have hc : errataChemPot p =
        truncChemPotential 1 1 K errataKernel errataProfile p := rfl
    rw [hc, truncChemPotential_apply]
    change _ = 2 * truncPotentialDeriv K (errataProfile p) -
      truncPotentialDeriv K (errataProfile p) +
      1 ^ 2 * convOne 1 errataKernel * errataProfile p -
      1 ^ 2 * gridConv 1 errataKernel errataProfile p
    ring

/-- Disproof of the literal Eq. (3.8) conclusion in Theorem 4.5
(`NCHV3.tex`, lines 972–974): it is NOT true that every mass-conserving zero-mean 2LI trajectory
under $\beta < \frac{\gamma_0 + 1}{3}$ and $\tau < \frac{2(\gamma_0 + 1 - 3\beta)}{C_J
\varepsilon^4}$ has its limit satisfy the untruncated steady-state equation `IsSteadyState`
(Eq. (3.8)). -/
theorem not_every_twoLISeq_limit_isSteadyState :
    ¬ (∀ (L τ ε K β C_J : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
        (u μ_seq : ℕ → CellGrid N) (u_inf μ_inf : CellGrid N),
        0 < L → 0 < τ → 0 < ε → 1 < K → 0 < C_J →
        HasBoundedSecondDeriv (truncPotential K) β →
        (∀ q, 0 < J q) → IsEvenVertex J →
        (∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
          -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
            (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2) →
        β < (nonlocalGap L ε J + 1) / 3 →
        τ < 2 * (nonlocalGap L ε J + 1 - 3 * β) / (C_J * ε ^ 4) →
        cellInner (u 0) (oneCellGrid N) = 0 →
        cellInner (u 1) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) →
        IsTwoLISeq L τ ε K J u μ_seq →
        Tendsto u atTop (𝓝 u_inf) →
        Tendsto μ_seq atTop (𝓝 μ_inf) →
        IsSteadyState L ε J (u 0) u_inf μ_inf) := by
  intro hall
  obtain ⟨L, τ, ε, K, β, C_J, J_cont, u, μ_seq, u_inf, μ_inf,
    hL, hτ, hε, hK, hCJ_pos, hβ, _, _, _, hJ_pos, hJ_even, hCJ, hβ_lt, hτ_lt,
    hm0, hm1, hseq, hu_lim, hμ_lim, _, hnot⟩ :=
    exists_twoLISeq_zeroMean_counterexample
  exact hnot (hall L τ ε K β C_J (restrictVertex L 3 J_cont) u μ_seq u_inf μ_inf
    hL hτ hε hK hCJ_pos hβ (fun q ↦ by rw [restrictVertex_apply]; exact hJ_pos _)
    hJ_even hCJ hβ_lt hτ_lt hm0 hm1 hseq hu_lim hμ_lim)

/-! ### Concrete Non-Degenerate Dynamic ($u^1 \ne u^0$) Witnesses on $N = 3$ for All 5 Schemes -/

/-- Non-constant zero-mean initial profile on $N = 3$: $u_{\mathrm{dyn}}(0, j) = 1/2$ and
$u_{\mathrm{dyn}}(1, j) = u_{\mathrm{dyn}}(2, j) = -1/4$. -/
def dynamicInitProfile : CellGrid 3 :=
  fun p ↦ if p.1 = 0 then (1 / 2 : ℝ) else -(1 / 4 : ℝ)

theorem dynamicInitProfile_zeroMean : cellInner dynamicInitProfile (oneCellGrid 3) = 0 := by
  rw [cellInner_def, sum_prod_zmod_three]
  have h10 : ¬ ((1 : ZMod 3) = 0) := by decide
  have h20 : ¬ ((2 : ZMod 3) = 0) := by decide
  simp only [dynamicInitProfile, oneCellGrid_apply, ↓reduceIte, h10, h20]
  norm_num

theorem gridConv_dynamicInitProfile_00_10 :
    gridConv 1 errataKernel dynamicInitProfile (0, 0) = 26143 / 5280 ∧
    gridConv 1 errataKernel dynamicInitProfile (1, 0) = -(26143 / 10560) := by
  have h10 : ¬ ((1 : ZMod 3) = 0) := by decide
  have h20 : ¬ ((2 : ZMod 3) = 0) := by decide
  have s00 : (0 : ZMod 3) - 0 = 0 := by decide
  have s01 : (0 : ZMod 3) - 1 = 2 := by decide
  have s02 : (0 : ZMod 3) - 2 = 1 := by decide
  have s10 : (1 : ZMod 3) - 0 = 1 := by decide
  have s11 : (1 : ZMod 3) - 1 = 0 := by decide
  have s12 : (1 : ZMod 3) - 2 = 2 := by decide
  constructor <;> {
    rw [gridConv_apply, gridStep_def, sum_prod_zmod_three]
    simp only [errataKernel_eq_ite, dynamicInitProfile, s00, s01, s02, s10, s11, s12,
      ↓reduceIte, h10, h20]
    norm_num
  }

theorem chemPotential_dynamicInitProfile_nonconst :
    chemPotential 1 1 errataKernel dynamicInitProfile (0, 0) ≠
      chemPotential 1 1 errataKernel dynamicInitProfile (1, 0) := by
  have h10 : ¬ ((1 : ZMod 3) = 0) := by decide
  rcases gridConv_dynamicInitProfile_00_10 with ⟨hc0, hc1⟩
  rw [chemPotential_apply, chemPotential_apply, convOne_errataKernel, hc0, hc1]
  simp only [dynamicInitProfile, ↓reduceIte, h10]
  norm_num

private lemma errataKernel_convLaplacian_bound :
    ∃ C_J > (0 : ℝ), ∀ (φ ψ : CellGrid 3) (α : ℝ), 0 < α →
      -(2 * gridStep 1 3 ^ 2 * cellInner (gridConv 1 errataKernel ψ) (laplacianH 1 φ)) ≤
        (C_J / α) * l2Norm 1 ψ ^ 2 + α * h1SemiNorm 1 φ ^ 2 :=
  ⟨convLaplacianConst 1 errataKernelCont, convLaplacianConst_pos one_pos errataKernelCont,
    fun φ ψ _ hα ↦ convLaplacianConst_spec one_pos contDiff_errataKernelCont
      errataKernelCont_per_x errataKernelCont_per_y 3 φ ψ hα⟩

private lemma eq_at_10_00_of_lap_step {τ : ℝ} {u1 u0 μ1 : CellGrid 3}
    (hlap : (fun p ↦ (u1 p - u0 p) / τ) = laplacianH 1 μ1) (heq : u1 = u0) :
    μ1 (1, 0) = μ1 (0, 0) := by
  have hlap1 : laplacianH 1 μ1 = 0 := by
    rw [← hlap, heq]; funext p; simp
  exact const_of_laplacianH_eq_zero one_pos hlap1 (1, 0)

/-- Concrete non-degenerate dynamic (`u 1 ≠ u 0`) Backward Euler trajectory on $N = 3, L = 1$
converging to a steady state. -/
theorem exists_dynamic_backwardEulerSeq_converging :
    ∃ (τ : ℝ) (u μ_seq : ℕ → CellGrid 3) (u_inf μ_inf : CellGrid 3),
      0 < τ ∧
      u 0 = dynamicInitProfile ∧
      u 1 ≠ u 0 ∧
      cellInner (u 0) (oneCellGrid 3) = 0 ∧
      IsBackwardEulerSeq 1 τ 1 errataKernel u μ_seq ∧
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto μ_seq atTop (𝓝 μ_inf) ∧
      IsSteadyState 1 1 errataKernel (u 0) u_inf μ_inf ∧
      laplacianH 1 μ_inf = 0 := by
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := errataKernel_convLaplacian_bound
  have hgap : 0 < nonlocalGap 1 1 errataKernel := by rw [nonlocalGap_errataKernel]; norm_num
  set τ := nonlocalGap 1 1 errataKernel / C_J
  have hτ_pos : 0 < τ := div_pos hgap hCJ_pos
  have hτ_lt : τ < 2 * nonlocalGap 1 1 errataKernel / (C_J * 1 ^ 4) := by
    dsimp only [τ]; rw [one_pow, mul_one]
    exact div_lt_div_of_pos_right (by linarith) hCJ_pos
  obtain ⟨u, μ_seq, hu0, hseq⟩ :=
    exists_backwardEulerSeq one_pos hτ_pos one_pos hCJ_pos errataKernel_nonneg errataKernel_even
      hCJ hτ_lt.le dynamicInitProfile
  obtain ⟨u_inf, μ_inf, hu_lim, hμ_lim, hst, hlap0⟩ :=
    backwardEulerSeq_tendsto_steadyState one_pos hτ_pos one_pos hCJ_pos errataKernel_nonneg
      errataKernel_even hCJ hτ_lt.le hseq
  have hne : u 1 ≠ u 0 := fun heq ↦ by
    have hconst := eq_at_10_00_of_lap_step (hseq.step 0).lap_eq heq
    rw [(hseq.step 0).pot_eq, heq, hu0] at hconst
    exact chemPotential_dynamicInitProfile_nonconst hconst.symm
  exact ⟨τ, u, μ_seq, u_inf, μ_inf, hτ_pos, hu0, hne, hu0 ▸ dynamicInitProfile_zeroMean, hseq,
    hu_lim, hμ_lim, hst, hlap0⟩

/-- Concrete non-degenerate dynamic (`u 1 ≠ u 0`) Convex Splitting trajectory on $N = 3, L = 1$
converging to a steady state. -/
theorem exists_dynamic_convexSplittingSeq_converging :
    ∃ (u μ_seq : ℕ → CellGrid 3) (u_inf μ_inf : CellGrid 3),
      u 0 = dynamicInitProfile ∧
      u 1 ≠ u 0 ∧
      cellInner (u 0) (oneCellGrid 3) = 0 ∧
      IsConvexSplittingSeq 1 1 1 errataKernel u μ_seq ∧
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto μ_seq atTop (𝓝 μ_inf) ∧
      IsSteadyState 1 1 errataKernel (u 0) u_inf μ_inf ∧
      laplacianH 1 μ_inf = 0 := by
  obtain ⟨u, μ_seq, hu0, hseq⟩ :=
    exists_convexSplittingSeq one_pos one_pos (ε := 1) errataKernel_nonneg dynamicInitProfile
  obtain ⟨u_inf, μ_inf, hu_lim, hμ_lim, hst, hlap0⟩ :=
    convexSplittingSeq_tendsto_steadyState one_pos one_pos errataKernel_nonneg errataKernel_even
      hseq
  have hne : u 1 ≠ u 0 := fun heq ↦ by
    have hconst := eq_at_10_00_of_lap_step (hseq.step 0).lap_eq heq
    have hpot_eq : μ_seq 1 = chemPotential 1 1 errataKernel dynamicInitProfile := by
      rw [(hseq.step 0).pot_eq, heq, hu0]
      funext p; simp only [chemPotential_apply]; ring
    rw [hpot_eq] at hconst
    exact chemPotential_dynamicInitProfile_nonconst hconst.symm
  exact ⟨u, μ_seq, u_inf, μ_inf, hu0, hne, hu0 ▸ dynamicInitProfile_zeroMean, hseq,
    hu_lim, hμ_lim, hst, hlap0⟩

/-- Concrete non-degenerate dynamic (`u 1 ≠ u 0`) SSI1 trajectory on $N = 3, L = 1$ converging to
a truncated steady state. -/
theorem exists_dynamic_ssi1Seq_converging :
    ∃ (K S β : ℝ) (u μ_seq : ℕ → CellGrid 3) (u_inf μ_inf : CellGrid 3),
      1 < K ∧ HasBoundedSecondDeriv (truncPotential K) β ∧ β / 2 ≤ S ∧
      u 0 = dynamicInitProfile ∧
      u 1 ≠ u 0 ∧
      cellInner (u 0) (oneCellGrid 3) = 0 ∧
      IsSSI1Seq 1 1 1 K S errataKernel u μ_seq ∧
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto μ_seq atTop (𝓝 μ_inf) ∧
      IsTruncSteadyState 1 1 K errataKernel (u 0) u_inf μ_inf := by
  set K : ℝ := 21 / 20
  have hK : 1 < K := by dsimp [K]; norm_num
  set β : ℝ := 3 * K ^ 2 - 1
  have hβ : HasBoundedSecondDeriv (truncPotential K) β := hasBoundedSecondDeriv_truncPotential hK
  have hβ_pos : 0 < β := hβ.pos
  obtain ⟨u, μ_seq, hu0, hseq⟩ :=
    exists_ssi1Seq (ε := 1) (K := K) one_pos one_pos hβ_pos.le errataKernel_nonneg
      errataKernel_even dynamicInitProfile
  obtain ⟨u_inf, μ_inf, hu_lim, hμ_lim, htr⟩ :=
    ssi1Seq_tendsto_truncSteadyState one_pos one_pos hK hβ (by linarith : β / 2 ≤ β)
      errataKernel_nonneg errataKernel_even hseq
  have hne : u 1 ≠ u 0 := fun heq ↦ by
    have hconst := eq_at_10_00_of_lap_step (hseq.step 0).lap_eq heq
    have habs_dyn : ∀ p, |dynamicInitProfile p| ≤ K := fun p ↦ by
      dsimp only [dynamicInitProfile, K]
      split_ifs <;> norm_num
    have hpot_eq : μ_seq 1 = chemPotential 1 1 errataKernel dynamicInitProfile := by
      rw [(hseq.step 0).pot_eq, heq, hu0]
      funext p
      rw [truncPotentialDeriv_eq_of_abs_le hK (habs_dyn p), chemPotential_apply]
      ring
    rw [hpot_eq] at hconst
    exact chemPotential_dynamicInitProfile_nonconst hconst.symm
  exact ⟨K, β, β, u, μ_seq, u_inf, μ_inf, hK, hβ, by linarith, hu0, hne,
    hu0 ▸ dynamicInitProfile_zeroMean, hseq, hu_lim, hμ_lim, htr⟩

/-- Concrete non-degenerate dynamic (`u 1 ≠ u 0`) BDF2 trajectory on $N = 3, L = 1$ with
compatible zero-mean initial data `(u 1 ‖ 1) = (u 0 ‖ 1) = 0`, converging to a steady state. -/
theorem exists_dynamic_bdf2Seq_converging :
    ∃ (τ : ℝ) (u μ_seq : ℕ → CellGrid 3) (u_inf μ_inf : CellGrid 3),
      0 < τ ∧
      u 0 = dynamicInitProfile ∧
      u 1 ≠ u 0 ∧
      cellInner (u 0) (oneCellGrid 3) = 0 ∧
      cellInner (u 1) (oneCellGrid 3) = cellInner (u 0) (oneCellGrid 3) ∧
      IsBDF2Seq 1 τ 1 errataKernel u μ_seq ∧
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto μ_seq atTop (𝓝 μ_inf) ∧
      IsSteadyState 1 1 errataKernel (u 0) u_inf μ_inf ∧
      laplacianH 1 μ_inf = 0 := by
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := errataKernel_convLaplacian_bound
  have hgap : 0 < nonlocalGap 1 1 errataKernel := by rw [nonlocalGap_errataKernel]; norm_num
  set τ := nonlocalGap 1 1 errataKernel / C_J
  have hτ_pos : 0 < τ := div_pos hgap hCJ_pos
  have hτ_lt : τ < 2 * nonlocalGap 1 1 errataKernel / (C_J * 1 ^ 4) := by
    dsimp only [τ]; rw [one_pow, mul_one]
    exact div_lt_div_of_pos_right (by linarith) hCJ_pos
  obtain ⟨u, μ_seq, hu0, hu1, hseq⟩ :=
    exists_bdf2Seq one_pos hτ_pos one_pos hCJ_pos errataKernel_nonneg errataKernel_even hCJ
      hτ_lt.le dynamicInitProfile ((1 / 2 : ℝ) • dynamicInitProfile)
  have hm_init : cellInner (u 1) (oneCellGrid 3) = cellInner (u 0) (oneCellGrid 3) := by
    rw [hu0, hu1, cellInner_smul_left, dynamicInitProfile_zeroMean, mul_zero]
  obtain ⟨u_inf, μ_inf, hu_lim, hμ_lim, hst, hlap0, _, _⟩ :=
    bdf2Seq_tendsto_steadyState one_pos hτ_pos one_pos hCJ_pos errataKernel_nonneg
      errataKernel_even hCJ hτ_lt hseq hm_init
  have hne : u 1 ≠ u 0 := by
    intro heq
    have h00 := congrFun heq (0, 0)
    rw [hu0, hu1] at h00
    simp only [Pi.smul_apply, smul_eq_mul, dynamicInitProfile, ↓reduceIte] at h00
    norm_num at h00
  exact ⟨τ, u, μ_seq, u_inf, μ_inf, hτ_pos, hu0, hne, hu0 ▸ dynamicInitProfile_zeroMean, hm_init,
    hseq, hu_lim, hμ_lim, hst, hlap0⟩

/-- Concrete non-degenerate dynamic (`u 1 ≠ u 0`) 2LI trajectory on $N = 3, L = 1$ with
compatible zero-mean initial data `(u 1 ‖ 1) = (u 0 ‖ 1) = 0`, converging to a truncated steady
state. -/
theorem exists_dynamic_twoLISeq_converging :
    ∃ (τ K β : ℝ) (u μ_seq : ℕ → CellGrid 3) (u_inf μ_inf : CellGrid 3),
      0 < τ ∧ 1 < K ∧ HasBoundedSecondDeriv (truncPotential K) β ∧
      u 0 = dynamicInitProfile ∧
      u 1 ≠ u 0 ∧
      cellInner (u 0) (oneCellGrid 3) = 0 ∧
      cellInner (u 1) (oneCellGrid 3) = cellInner (u 0) (oneCellGrid 3) ∧
      IsTwoLISeq 1 τ 1 K errataKernel u μ_seq ∧
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto μ_seq atTop (𝓝 μ_inf) ∧
      IsTruncSteadyState 1 1 K errataKernel (u 0) u_inf μ_inf ∧
      laplacianH 1 μ_inf = 0 := by
  set K : ℝ := 21 / 20
  have hK : 1 < K := by dsimp [K]; norm_num
  set β : ℝ := 3 * K ^ 2 - 1
  have hβ : HasBoundedSecondDeriv (truncPotential K) β := hasBoundedSecondDeriv_truncPotential hK
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := errataKernel_convLaplacian_bound
  have hβ_lt : β < (nonlocalGap 1 1 errataKernel + 1) / 3 := by
    rw [nonlocalGap_errataKernel]; dsimp [β, K]; norm_num
  have hnum_pos : 0 < nonlocalGap 1 1 errataKernel + 1 - 3 * β := by
    rw [nonlocalGap_errataKernel]; dsimp [β, K]; norm_num
  set τ := (nonlocalGap 1 1 errataKernel + 1 - 3 * β) / C_J
  have hτ_pos : 0 < τ := div_pos hnum_pos hCJ_pos
  have hτ_lt : τ < 2 * (nonlocalGap 1 1 errataKernel + 1 - 3 * β) / (C_J * 1 ^ 4) := by
    dsimp only [τ]; rw [one_pow, mul_one]
    exact div_lt_div_of_pos_right (lt_two_mul_self hnum_pos) hCJ_pos
  obtain ⟨u, μ_seq, hu0, hu1, hseq⟩ :=
    exists_twoLISeq (ε := 1) (K := K) one_pos hτ_pos errataKernel_nonneg errataKernel_even
      dynamicInitProfile ((1 / 2 : ℝ) • dynamicInitProfile)
  have hm_init : cellInner (u 1) (oneCellGrid 3) = cellInner (u 0) (oneCellGrid 3) := by
    rw [hu0, hu1, cellInner_smul_left, dynamicInitProfile_zeroMean, mul_zero]
  obtain ⟨u_inf, μ_inf, hu_lim, hμ_lim, htr, hlap0, _, _⟩ :=
    twoLISeq_tendsto_truncSteadyState one_pos hτ_pos one_pos hK hβ hCJ_pos errataKernel_nonneg
      errataKernel_even hCJ hβ_lt hτ_lt hseq hm_init
  have hne : u 1 ≠ u 0 := by
    intro heq
    have h00 := congrFun heq (0, 0)
    rw [hu0, hu1] at h00
    simp only [Pi.smul_apply, smul_eq_mul, dynamicInitProfile, ↓reduceIte] at h00
    norm_num at h00
  exact ⟨τ, K, β, u, μ_seq, u_inf, μ_inf, hτ_pos, hK, hβ, hu0, hne,
    hu0 ▸ dynamicInitProfile_zeroMean, hm_init, hseq, hu_lim, hμ_lim, htr, hlap0⟩

end

end Papers.arxiv_2509_10180
