module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Byankin, Aleksandr Tynda, Denis
   Sidorov, Aliona Dreglea, "Numerical solution of locally loaded Volterra integral equations",
   arXiv:2503.21452, https://arxiv.org/abs/2503.21452. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21452.CollocationConvergence
public import Papers.arxiv_2503_21452.CollocationMesh
public import Papers.arxiv_2503_21452.ExistenceUniqueness

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formalization Notes Counterexamples for Locally Loaded Volterra Collocation

This module formalizes concrete, nonsingular counterexamples on $[0, 1]$ in Lean with standard
axioms documenting the Section 3 errata of Byankin, Tynda, Sidorov, and Dreglea
(`arXiv:2503.21452`):

* `erratum_single_load_index_counterexample`: on $[0, 1]$ with $m = 3$, nonzero constant Volterra
  kernel $K \equiv 1$, nonzero parameter $\lambda = 1/4$, nonsingular load matrix
  ($\mathrm{det}\,A(\lambda) \neq 0$), and smooth exact solution $x(t) = \cos t$, collapsing the
  load sum $\sum_{j=1}^{m-1} a_j(\tau_i) x(t_j)$ to a single nodal unknown $H_i x_{\nu_0}$ in
  equations `(8)`–`(11)` forces a uniform positive error bounded away from zero for all $h > 0$.
* `erratum_row_independent_quadWeight_counterexample`: on $[0, 1]$ with $m = 2$, non-constant
  smooth kernel $K(t, s) = t$, $\lambda = 1$, nonsingular load matrix
  ($\mathrm{det}\,A(\lambda) \neq 0$), and smooth exact solution $x(t) = 1$, evaluating the
  quadrature weight at the panel endpoint $K(\tau_p, (\tau_{p-1} + \tau_p)/2)$ rather than the
  collocation row node $K(\tau_i, (\tau_{p-1} + \tau_p)/2)$ (line 211 preceding `\label{eqv3:6}`)
  yields a uniquely solvable $(N_h + 1) \times (N_h + 1)$ linear system for all $0 < h \le 1/4$
  whose solution has uniform error $\ge 1/16$ and fails $\mathcal{O}(h^2)$ convergence.
* `erratum_sqrt_not_order_h_sq`: under only Section 2's continuity hypotheses and nonsingularity
  $\mathrm{det}\,A(\lambda) \neq 0$, continuous LVIE solutions such as $x(t) = \sqrt{t}$ have
  nonsingular `collocationMatrix` for small $h > 0$ yet violate both the $\mathcal{O}(h^2)$ and
  $\mathcal{O}(N_h^{-2})$ error rates claimed in equation `(12)`, both for
  `collocationApprox` and for best piecewise-linear approximation on the load-aligned mesh
  (whereas $C^2$ data automatically imply $x \in C^2([t_0, T])$ by
  `contDiffOn_two_iccExtend_of_isLVIESolution`).

## Main declarations

* `Papers.arxiv_2503_21452.erratum_single_load_index_counterexample`,
  `Papers.arxiv_2503_21452.erratum_row_independent_quadWeight_counterexample`,
  `Papers.arxiv_2503_21452.erratum_sqrt_not_order_h_sq`.

## Source correspondence

* Section 3, collocation SLAE shorthand (`\label{eqv3:5}`–`\label{eqv3:6}` in
  `template.tex`, lines 204–233):
  `erratum_single_load_index_counterexample`,
  `erratum_row_independent_quadWeight_counterexample`.
* Section 3, quadratic convergence estimate (`\label{eqv3:7}`, line 237):
  `erratum_sqrt_not_order_h_sq`.

## Formalization Notes

* Equations `(8)`–`(11)` (`\label{eqv3:3}`–`\label{eqv3:6}`) write a single node index `v_i` in
  the load sum and factor `∑_{j=1}^{m-1} a_{ji} x_{v_i} = H_i x_{v_i}`, while the auxiliary formula
  for `J_p` on line 211 writes `K(τ_p, (τ_{p-1} + τ_p)/2)` instead of `K(τ_i, (τ_{p-1} + τ_p)/2)`.
  Both typographical simplifications fail on smooth nonsingular problems as shown by
  `erratum_single_load_index_counterexample` and
  `erratum_row_independent_quadWeight_counterexample`.
* Equation `(12)` states `‖X_N - x‖_{C[t₀, T]} = O(N^{-2}) = O(h^2)` without
  smoothness hypotheses beyond continuity of the input data; `erratum_sqrt_not_order_h_sq` gives a
  nonsingular continuous counterexample on `[0, 1]`.
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval

namespace Papers.arxiv_2503_21452

private lemma cos_three_tenths_lb : (191 / 200 : ℝ) < Real.cos (3 / 10) := by
  have h1 := Real.one_sub_sq_div_two_lt_cos (x := (3 / 10 : ℝ)) (by norm_num)
  linarith

private lemma cos_one_half_ub : Real.cos (1 / 2 : ℝ) < 1 - 1 / 10 := by
  have h1 : Real.cos (1 / 2 : ℝ) < 1 / √((1 / 2 : ℝ) ^ 2 + 1) :=
    Real.cos_lt_one_div_sqrt_sq_add_one
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) (by norm_num)
  have hsqrt : (10 / 9 : ℝ) < √((1 / 2 : ℝ) ^ 2 + 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hdiv : 1 / √((1 / 2 : ℝ) ^ 2 + 1) < (9 / 10 : ℝ) := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  linarith

private lemma sum_fin_succ_sub_castSucc {N : ℕ} (g : Fin (N + 1) → ℝ) :
    (∑ p : Fin N, (g p.succ - g p.castSucc)) = g (Fin.last N) - g 0 := by
  induction N with
  | zero => simp [Fin.last]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun r : Fin (n + 1) ↦ g r.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hcongr : (∑ p : Fin n, (g p.castSucc.succ - g p.castSucc.castSucc)) =
        ∑ p : Fin n, (g p.succ.castSucc - g p.castSucc.castSucc) :=
      Finset.sum_congr rfl fun p _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, hprev]
    have hsucc : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp [Fin.val_last]
    rw [hsucc]; ring

/-- **Single-load-index factorization counterexample for `m ≥ 3`.**
On `[0, 1]` with `m = 3`, `tGrid = ![0, 3/10, 1/2, 1]`, `a₀ = 1`, `a = ![2, -1]`, nonzero kernel
`K = 1`, nonzero parameter `lam = 1/4`, nonsingular load matrix `det(loadMatrix ...) ≠ 0`, and
smooth exact solution `x(t) = cos t` (`f(t) = cos t + 2 cos(3/10) - cos(1/2) - (1/4) sin t`), for
every mesh step `h > 0` and every single node choice `v₀ : Fin (N_h + 1)`, any vector `v`
satisfying row `0` of the single-index factored load equation
`a₀(0) v_0 + (a₁(0) + a₂(0)) v_{v₀} = f(0)` deviates from `cos` by at least
`(2 cos(3/10) - cos(1/2) - 1) / 2 > 0` at node `0` or node `v₀` (and hence in `C([0, 1], ℝ)` norm).
-/
theorem erratum_single_load_index_counterexample :
    let tGrid : Fin 4 → ℝ := ![0, 3 / 10, 1 / 2, 1]
    let a₀ : ℝ → ℝ := fun _ ↦ 1
    let a : Fin 2 → ℝ → ℝ := ![fun _ ↦ 2, fun _ ↦ -1]
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let lam : ℝ := 1 / 4
    let f : ℝ → ℝ := fun t ↦
      Real.cos t + 2 * Real.cos (3 / 10) - Real.cos (1 / 2) - (1 / 4) * Real.sin t
    let xExact : C(Icc (tGrid 0) (tGrid (Fin.last 3)), ℝ) :=
      restrictIcc Real.continuous_cos.continuousOn
    ∃ htGrid : StrictMono tGrid,
      IsLVIESolution (by norm_num [tGrid, Fin.last] : tGrid 0 ≤ tGrid (Fin.last 3))
        (interiorLoadNodes tGrid) a₀ a K f lam xExact ∧
      (loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam).det ≠ 0 ∧
      0 < (2 * Real.cos (3 / 10) - Real.cos (1 / 2) - 1) / 2 ∧
      ∀ {h : ℝ} (hh : 0 < h) (v₀ : Fin (totalPanels tGrid h + 1))
        (v : Fin (totalPanels tGrid h + 1) → ℝ),
        a₀ (meshNode tGrid h 0) * v 0 +
            (a 0 (meshNode tGrid h 0) + a 1 (meshNode tGrid h 0)) * v v₀ =
          f (meshNode tGrid h 0) →
        (2 * Real.cos (3 / 10) - Real.cos (1 / 2) - 1) / 2 ≤
          max |v 0 - Real.cos 0| |v v₀ - Real.cos (meshNode tGrid h v₀)| ∧
        (2 * Real.cos (3 / 10) - Real.cos (1 / 2) - 1) / 2 ≤
          ‖piecewiseLinearApprox (by decide : 0 < 3) htGrid hh v - xExact‖ := by
  intro tGrid a₀ a K lam f xExact
  have htGrid : StrictMono tGrid := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [tGrid] at hij ⊢ <;> norm_num
  have ht₀T : tGrid 0 ≤ tGrid (Fin.last 3) := by norm_num [tGrid, Fin.last]
  have hcos_three : (191 / 200 : ℝ) < Real.cos (3 / 10) := cos_three_tenths_lb
  have hhalf_ub : Real.cos (1 / 2 : ℝ) < 1 - 1 / 10 := cos_one_half_ub
  have hgap_pos : 0 < (2 * Real.cos (3 / 10) - Real.cos (1 / 2) - 1) / 2 := by
    linarith
  have hsol : IsLVIESolution ht₀T (interiorLoadNodes tGrid) a₀ a K f lam xExact := by
    rw [isLVIESolution_iff]
    intro t
    have ht0 : tGrid 0 = 0 := rfl
    have ht_nonneg : 0 ≤ t.1 := by simpa [tGrid] using t.2.1
    have ht1 : interiorLoadNodes tGrid 0 ∈ Icc (tGrid 0) (tGrid (Fin.last 3)) :=
      interiorLoadNodes_mem_Icc htGrid 0
    have ht2 : interiorLoadNodes tGrid 1 ∈ Icc (tGrid 0) (tGrid (Fin.last 3)) :=
      interiorLoadNodes_mem_Icc htGrid 1
    have hint_eq : (∫ s in (tGrid 0)..t.1, K t.1 s * IccExtend ht₀T xExact s) =
        Real.sin t.1 := by
      have hcongr : EqOn (fun s ↦ K t.1 s * IccExtend ht₀T xExact s) Real.cos
          (uIcc (tGrid 0) t.1) := by
        intro s hs
        have hs0 : s ∈ Icc (0 : ℝ) t.1 := by
          have hs' : s ∈ Icc (tGrid 0) t.1 :=
            (uIcc_of_le (by simpa [ht0] using ht_nonneg)) ▸ hs
          simpa [ht0] using hs'
        have hs_mem : s ∈ Icc (tGrid 0) (tGrid (Fin.last 3)) :=
          ⟨by simpa [ht0] using hs0.1, hs0.2.trans t.2.2⟩
        simp only [K, one_mul, xExact, iccExtend_restrictIcc ht₀T _ hs_mem]
      rw [intervalIntegral.integral_congr hcongr]
      change (∫ s in (0 : ℝ)..t.1, Real.cos s) = Real.sin t.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ Real.hasDerivAt_sin s) (Real.continuous_cos.intervalIntegrable 0 t.1),
        Real.sin_zero, sub_zero]
    rw [Fin.sum_univ_two, iccExtend_restrictIcc _ _ ht1, iccExtend_restrictIcc _ _ ht2,
      restrictIcc_apply, hint_eq]
    have hload0 : interiorLoadNodes tGrid 0 = 3 / 10 := rfl
    have hload1 : interiorLoadNodes tGrid 1 = 1 / 2 := rfl
    rw [hload0, hload1]
    simp only [a₀, a, lam, f, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdet : (loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam).det ≠ 0 := by
    let A := loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam
    change A.det ≠ 0
    have ht0 : tGrid 0 = 0 := rfl
    have hload0 : interiorLoadNodes tGrid 0 = 3 / 10 := rfl
    have hload1 : interiorLoadNodes tGrid 1 = 1 / 2 := rfl
    have ha0 : a 0 = fun _ ↦ (2 : ℝ) := rfl
    have ha1 : a 1 = fun _ ↦ (-1 : ℝ) := rfl
    have hA00 : A 0 0 = 1 + 2 * Real.exp (3 / 40) := by
      change loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam 0 0 = _
      rw [loadMatrix_apply, ht0, hload0, ha0]
      simp only [↓reduceIte, K, lam]
      rw [resolventTransform_const_kernel_const]; ring_nf
    have hA01 : A 0 1 = -Real.exp (3 / 40) := by
      change loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam 0 1 = _
      rw [loadMatrix_apply, ht0, hload0, ha1]
      simp only [Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte, zero_add, K, lam]
      rw [resolventTransform_const_kernel_const]; ring_nf
    have hA10 : A 1 0 = 2 * Real.exp (1 / 8) := by
      change loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam 1 0 = _
      rw [loadMatrix_apply, ht0, hload1, ha0]
      simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, zero_add, K, lam]
      rw [resolventTransform_const_kernel_const]; ring_nf
    have hA11 : A 1 1 = 1 - Real.exp (1 / 8) := by
      change loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam 1 1 = _
      rw [loadMatrix_apply, ht0, hload1, ha1]
      simp only [↓reduceIte, K, lam]
      rw [resolventTransform_const_kernel_const]; ring_nf
    have hdet_eq : A.det = 1 + 2 * Real.exp (3 / 40) - Real.exp (1 / 8) := by
      rw [Matrix.det_fin_two, hA00, hA11, hA01, hA10]; ring
    have he1 : 1 < Real.exp (3 / 40) := Real.one_lt_exp_iff.mpr (by norm_num)
    have he2_neg : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by
      linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
    have he2_prod : (7 / 8 : ℝ) * Real.exp (1 / 8) ≤ 1 := by
      calc (7 / 8 : ℝ) * Real.exp (1 / 8)
          ≤ Real.exp (-1 / 8) * Real.exp (1 / 8) :=
            mul_le_mul_of_nonneg_right he2_neg (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    rw [hdet_eq]
    linarith
  refine ⟨htGrid, hsol, hdet, hgap_pos, fun {h} hh v₀ v hrow0 ↦ ?_⟩
  have hτ0 : meshNode tGrid h 0 = 0 := by simp [tGrid]
  have hrow : v 0 + v v₀ = Real.cos 0 + 2 * Real.cos (3 / 10) - Real.cos (1 / 2) := by
    simp only [a₀, a, f, hτ0, Real.sin_zero, mul_zero, sub_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hrow0
    linarith
  have hcos_v0_le : Real.cos (meshNode tGrid h v₀) ≤ 1 := Real.cos_le_one _
  have hsum_err : 2 * Real.cos (3 / 10) - Real.cos (1 / 2) - 1 ≤
      |(v 0 - Real.cos 0) + (v v₀ - Real.cos (meshNode tGrid h v₀))| := by
    have hid : (v 0 - Real.cos 0) + (v v₀ - Real.cos (meshNode tGrid h v₀)) =
        2 * Real.cos (3 / 10) - Real.cos (1 / 2) - Real.cos (meshNode tGrid h v₀) := by
      linarith
    rw [hid]
    exact le_trans (by linarith) (le_abs_self _)
  have hmax : (2 * Real.cos (3 / 10) - Real.cos (1 / 2) - 1) / 2 ≤
      max |v 0 - Real.cos 0| |v v₀ - Real.cos (meshNode tGrid h v₀)| := by
    have htri : |(v 0 - Real.cos 0) + (v v₀ - Real.cos (meshNode tGrid h v₀))| ≤
        |v 0 - Real.cos 0| + |v v₀ - Real.cos (meshNode tGrid h v₀)| :=
      abs_add_le _ _
    linarith [le_max_left |v 0 - Real.cos 0| |v v₀ - Real.cos (meshNode tGrid h v₀)|,
      le_max_right |v 0 - Real.cos 0| |v v₀ - Real.cos (meshNode tGrid h v₀)|]
  refine ⟨hmax, hmax.trans ?_⟩
  have h0_mem : meshNode tGrid h 0 ∈ Icc (tGrid 0) (tGrid (Fin.last 3)) :=
    meshNode_mem_Icc htGrid h 0
  have hv0_mem : meshNode tGrid h v₀ ∈ Icc (tGrid 0) (tGrid (Fin.last 3)) :=
    meshNode_mem_Icc htGrid h v₀
  have he0 : |v 0 - Real.cos 0| ≤
      ‖piecewiseLinearApprox (by decide : 0 < 3) htGrid hh v - xExact‖ := by
    have hpt := abs_apply_le_norm
      (piecewiseLinearApprox (by decide : 0 < 3) htGrid hh v - xExact)
      ⟨meshNode tGrid h 0, h0_mem⟩
    rw [ContinuousMap.sub_apply,
      piecewiseLinearApprox_meshNode (by decide : 0 < 3) htGrid hh v 0,
      restrictIcc_apply] at hpt
    dsimp only at hpt
    rwa [hτ0] at hpt
  have hev0 : |v v₀ - Real.cos (meshNode tGrid h v₀)| ≤
      ‖piecewiseLinearApprox (by decide : 0 < 3) htGrid hh v - xExact‖ := by
    have hpt := abs_apply_le_norm
      (piecewiseLinearApprox (by decide : 0 < 3) htGrid hh v - xExact)
      ⟨meshNode tGrid h v₀, hv0_mem⟩
    rw [ContinuousMap.sub_apply,
      piecewiseLinearApprox_meshNode (by decide : 0 < 3) htGrid hh v v₀,
      restrictIcc_apply] at hpt
    exact hpt
  exact max_le he0 hev0

private lemma existsUnique_constLoad_trapezoid_slae {N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (idx : Fin (N + 1)) {w : Fin N → ℝ} (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p < 1)
    (rhs : Fin (N + 1) → ℝ) :
    ∃! v : Fin (N + 1) → ℝ, ∀ i : Fin (N + 1),
      v i + c * v idx -
        (∑ p : Fin N with p.1 < i.1, w p * (v p.castSucc + v p.succ)) = rhs i := by
  let L : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
    { toFun := fun v i ↦ v i + c * v idx -
        ∑ p : Fin N with p.1 < i.1, w p * (v p.castSucc + v p.succ)
      map_add' := fun u v ↦ by
        ext i; simp only [Pi.add_apply]
        have hsum : (∑ p : Fin N with p.1 < i.1,
            w p * ((u p.castSucc + v p.castSucc) + (u p.succ + v p.succ))) =
          (∑ p : Fin N with p.1 < i.1, w p * (u p.castSucc + u p.succ)) +
            ∑ p : Fin N with p.1 < i.1, w p * (v p.castSucc + v p.succ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        rw [hsum]; ring
      map_smul' := fun r v ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : (∑ p : Fin N with p.1 < i.1,
            w p * (r * v p.castSucc + r * v p.succ)) =
          r * ∑ p : Fin N with p.1 < i.1, w p * (v p.castSucc + v p.succ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        rw [hsum]; ring }
  have hrec : ∀ (u : Fin (N + 1) → ℝ), L u = 0 → ∀ p : Fin N,
      (1 - w p) * u p.succ = (1 + w p) * u p.castSucc := by
    intro u hu p
    have hfilt : ({q : Fin N | q.1 < p.succ.1} : Finset (Fin N)) =
        insert p ({q : Fin N | q.1 < p.castSucc.1} : Finset (Fin N)) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc]
      constructor
      · intro hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt) <;> omega
    have hnotmem : p ∉ ({q : Fin N | q.1 < p.castSucc.1} : Finset (Fin N)) := by simp
    have h1 : L u p.succ = 0 := congrFun hu p.succ
    have h2 : L u p.castSucc = 0 := congrFun hu p.castSucc
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
    rw [hfilt, Finset.sum_insert hnotmem] at h1
    linarith
  have hstep : ∀ (u : Fin (N + 1) → ℝ), L u = 0 → 0 ≤ u 0 → u = 0 := by
    intro u hu hu0
    have hnn : ∀ (k : ℕ) (hk : k < N + 1), 0 ≤ u ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact hu0
      | succ k ih =>
        intro hk1
        let p : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk1⟩
        have hr := hrec u hu p
        have hp_cast : p.castSucc = ⟨k, Nat.lt_of_succ_lt hk1⟩ := Fin.ext rfl
        have hp_succ : p.succ = ⟨k + 1, hk1⟩ := Fin.ext rfl
        rw [hp_cast, hp_succ] at hr
        nlinarith [ih (Nat.lt_of_succ_lt hk1), hw0 p, hw1 p]
    have hu0_eq : u 0 = 0 := by
      have h0 : L u 0 = 0 := congrFun hu 0
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at h0
      have hemp : ({p : Fin N | p.1 < (0 : Fin (N + 1)).1} : Finset (Fin N)) = ∅ := by ext p; simp
      rw [hemp, Finset.sum_empty, sub_zero] at h0
      linarith [mul_nonneg hc (hnn idx.1 idx.isLt)]
    have hz : ∀ (k : ℕ) (hk : k < N + 1), u ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero => intro _; exact hu0_eq
      | succ k ih =>
        intro hk1
        let p : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk1⟩
        have hr := hrec u hu p
        have hp_cast : p.castSucc = ⟨k, Nat.lt_of_succ_lt hk1⟩ := Fin.ext rfl
        have hp_succ : p.succ = ⟨k + 1, hk1⟩ := Fin.ext rfl
        rw [hp_cast, hp_succ, ih (Nat.lt_of_succ_lt hk1), mul_zero] at hr
        nlinarith [hw1 p]
    ext i; exact hz i.1 i.isLt
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rcases le_total 0 (v 0) with hv0 | hv0
    · exact hstep v hv hv0
    · exact neg_eq_zero.mp (hstep (-v) (by rw [map_neg, hv, neg_zero]) (neg_nonneg.mpr hv0))
  have hbij : Function.Bijective L := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  simpa only [funext_iff, L, LinearMap.coe_mk, AddHom.coe_mk] using hbij.existsUnique rhs

/-- **Row-independent quadrature-weight counterexample for non-constant kernels `K(t, s)`.**
On `[0, 1]` with `m = 2`, `tGrid = ![0, 1/2, 1]`, `a₀ = 1`, `a = ![1/4]`, smooth kernel
`K(t, s) = t`, `lam = 1`, nonsingular load matrix `det(loadMatrix ...) ≠ 0`, and smooth exact
solution `x(t) = 1` (`f(t) = 5/4 - t²`), replacing the row-dependent weight
`quadWeight tGrid h K lam i p` (`K(τ_i, mid)`) in the collocation SLAE by the row-independent
panel weight `quadWeight tGrid h K lam p.succ p` (`K(τ_{p+1}, mid)`) yields a uniquely solvable
`(N_h + 1) × (N_h + 1)` system for every `0 < h ≤ 1 / 4` whose solution deviates from `x` by at
least `1 / 16` in `C([0, 1], ℝ)` norm, ruling out `O(h²)` convergence. -/
theorem erratum_row_independent_quadWeight_counterexample :
    let tGrid : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let a₀ : ℝ → ℝ := fun _ ↦ 1
    let a : Fin 1 → ℝ → ℝ := ![fun _ ↦ 1 / 4]
    let K : ℝ → ℝ → ℝ := fun t _ ↦ t
    let lam : ℝ := 1
    let f : ℝ → ℝ := fun t ↦ 5 / 4 - t ^ 2
    let xExact : C(Icc (tGrid 0) (tGrid (Fin.last 2)), ℝ) :=
      restrictIcc (g := fun _ ↦ (1 : ℝ)) continuousOn_const
    ∃ htGrid : StrictMono tGrid,
      IsLVIESolution (by norm_num [tGrid, Fin.last] : tGrid 0 ≤ tGrid (Fin.last 2))
        (interiorLoadNodes tGrid) a₀ a K f lam xExact ∧
      (loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam).det ≠ 0 ∧
      (∀ {h : ℝ} (hh : 0 < h), h ≤ 1 / 4 →
        (∃! v : Fin (totalPanels tGrid h + 1) → ℝ,
          ∀ i : Fin (totalPanels tGrid h + 1),
            a₀ (meshNode tGrid h i) * v i +
              a 0 (meshNode tGrid h i) * v (interiorLoadIdx tGrid h 0) -
              (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
                quadWeight tGrid h K lam p.succ p * (v p.castSucc + v p.succ)) =
              f (meshNode tGrid h i)) ∧
        ∀ v : Fin (totalPanels tGrid h + 1) → ℝ,
          (∀ i : Fin (totalPanels tGrid h + 1),
            a₀ (meshNode tGrid h i) * v i +
              a 0 (meshNode tGrid h i) * v (interiorLoadIdx tGrid h 0) -
              (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
                quadWeight tGrid h K lam p.succ p * (v p.castSucc + v p.succ)) =
              f (meshNode tGrid h i)) →
          (1 / 16 : ℝ) ≤
            ‖piecewiseLinearApprox (by decide : 0 < 2) htGrid hh v - xExact‖) ∧
      ¬ ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧
          ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
            ∃ v : Fin (totalPanels tGrid h + 1) → ℝ,
              (∀ i : Fin (totalPanels tGrid h + 1),
                a₀ (meshNode tGrid h i) * v i +
                  a 0 (meshNode tGrid h i) * v (interiorLoadIdx tGrid h 0) -
                  (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
                    quadWeight tGrid h K lam p.succ p * (v p.castSucc + v p.succ)) =
                  f (meshNode tGrid h i)) ∧
              ‖piecewiseLinearApprox (by decide : 0 < 2) htGrid hh v - xExact‖ ≤ C * h ^ 2 := by
  intro tGrid a₀ a K lam f xExact
  have htGrid : StrictMono tGrid := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [tGrid] at hij ⊢; norm_num
  have ht₀T : tGrid 0 ≤ tGrid (Fin.last 2) := by norm_num [tGrid, Fin.last]
  have hsol : IsLVIESolution ht₀T (interiorLoadNodes tGrid) a₀ a K f lam xExact := by
    rw [isLVIESolution_iff]
    intro t
    have ht0 : tGrid 0 = 0 := rfl
    have ht_nonneg : 0 ≤ t.1 := by simpa [tGrid] using t.2.1
    have ht1 : interiorLoadNodes tGrid 0 ∈ Icc (tGrid 0) (tGrid (Fin.last 2)) :=
      interiorLoadNodes_mem_Icc htGrid 0
    have hint_eq : (∫ s in (tGrid 0)..t.1, K t.1 s * IccExtend ht₀T xExact s) = t.1 ^ 2 := by
      have hcongr : EqOn (fun s ↦ K t.1 s * IccExtend ht₀T xExact s) (fun _ ↦ t.1)
          (uIcc (tGrid 0) t.1) := by
        intro s hs
        have hs0 : s ∈ Icc (0 : ℝ) t.1 := by
          have hs' : s ∈ Icc (tGrid 0) t.1 :=
            (uIcc_of_le (by simpa [ht0] using ht_nonneg)) ▸ hs
          simpa [ht0] using hs'
        have hs_mem : s ∈ Icc (tGrid 0) (tGrid (Fin.last 2)) :=
          ⟨by simpa [ht0] using hs0.1, hs0.2.trans t.2.2⟩
        simp only [K, xExact, iccExtend_restrictIcc ht₀T _ hs_mem, mul_one]
      rw [intervalIntegral.integral_congr hcongr]
      change (∫ _ in (0 : ℝ)..t.1, t.1) = t.1 ^ 2
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [Fin.sum_univ_one, iccExtend_restrictIcc _ _ ht1, restrictIcc_apply, hint_eq]
    simp only [a₀, a, lam, f, Matrix.cons_val_zero]
    ring
  have hdet : (loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam).det ≠ 0 := by
    rw [Matrix.det_fin_one, loadMatrix_apply]
    have ht0 : tGrid 0 = 0 := rfl
    have hload0 : interiorLoadNodes tGrid 0 = 1 / 2 := rfl
    have ha0 : a 0 = fun _ ↦ (1 / 4 : ℝ) := rfl
    rw [ht0, hload0, ha0]
    simp only [↓reduceIte, resolventTransform_apply, lam]
    have hK_cont : ContinuousOn K.uncurry (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) :=
      continuous_fst.continuousOn
    have hKM : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ∀ v ∈ Icc (0 : ℝ) (1 / 2), |K u v| ≤ 1 / 2 := by
      intro u hu _ _
      simp only [K, abs_of_nonneg hu.1]
      exact hu.2
    have hgC : ∀ s ∈ Icc (0 : ℝ) (1 / 2), |(1 / 4 : ℝ)| ≤ 1 / 4 := fun _ _ ↦ by norm_num
    have hbnd := abs_integral_resolventKernel_mul_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hK_cont hKM hgC 1
    have he_neg : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
      linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
    have he_prod : (3 / 4 : ℝ) * Real.exp (1 / 4) ≤ 1 := by
      calc (3 / 4 : ℝ) * Real.exp (1 / 4)
          ≤ Real.exp (-1 / 4) * Real.exp (1 / 4) :=
            mul_le_mul_of_nonneg_right he_neg (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_ub : Real.exp (|(1 : ℝ)| * (1 / 2) * (1 / 2 - 0)) ≤ 4 / 3 := by
      have harg : |(1 : ℝ)| * (1 / 2) * (1 / 2 - 0) = 1 / 4 := by norm_num
      rw [harg]
      linarith
    have hint_lb : -(1 / 12 : ℝ) ≤
        ∫ s in (0 : ℝ)..(1 / 2), resolventKernel K (1 / 2) s 1 * (1 / 4) := by
      linarith [(abs_le.mp hbnd).1]
    linarith
  have hmain : ∀ {h : ℝ} (hh : 0 < h), h ≤ 1 / 4 →
      (∃! v : Fin (totalPanels tGrid h + 1) → ℝ,
        ∀ i : Fin (totalPanels tGrid h + 1),
          a₀ (meshNode tGrid h i) * v i +
            a 0 (meshNode tGrid h i) * v (interiorLoadIdx tGrid h 0) -
            (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
              quadWeight tGrid h K lam p.succ p * (v p.castSucc + v p.succ)) =
            f (meshNode tGrid h i)) ∧
      ∀ v : Fin (totalPanels tGrid h + 1) → ℝ,
        (∀ i : Fin (totalPanels tGrid h + 1),
          a₀ (meshNode tGrid h i) * v i +
            a 0 (meshNode tGrid h i) * v (interiorLoadIdx tGrid h 0) -
            (∑ p : Fin (totalPanels tGrid h) with p.1 < i.1,
              quadWeight tGrid h K lam p.succ p * (v p.castSucc + v p.succ)) =
            f (meshNode tGrid h i)) →
        (1 / 16 : ℝ) ≤
          ‖piecewiseLinearApprox (by decide : 0 < 2) htGrid hh v - xExact‖ := by
    intro h hh hh_le
    have hτ0 : meshNode tGrid h 0 = 0 := by simp [tGrid]
    have hτN : meshNode tGrid h (Fin.last (totalPanels tGrid h)) = 1 := by
      rw [meshNode_last]; rfl
    have hw_nonneg : ∀ p : Fin (totalPanels tGrid h),
        0 ≤ quadWeight tGrid h K lam p.succ p := fun p ↦ by
      rw [quadWeight_def]
      have hd : 0 < meshNode tGrid h p.succ - meshNode tGrid h p.castSucc :=
        meshNode_succ_sub_castSucc_pos htGrid h p
      have hτ_nn : 0 ≤ meshNode tGrid h p.succ := by
        simpa [tGrid] using (meshNode_mem_Icc htGrid h p.succ).1
      simp only [K, lam]
      positivity
    have hw_lt_one : ∀ p : Fin (totalPanels tGrid h),
        quadWeight tGrid h K lam p.succ p < 1 := fun p ↦ by
      rw [quadWeight_def]
      simp only [K, lam]
      have hd_pos : 0 < meshNode tGrid h p.succ - meshNode tGrid h p.castSucc :=
        meshNode_succ_sub_castSucc_pos htGrid h p
      have hd_le : meshNode tGrid h p.succ - meshNode tGrid h p.castSucc ≤ h :=
        meshNode_succ_sub_castSucc_le tGrid hh p
      have hτ_nn : 0 ≤ meshNode tGrid h p.succ := by
        simpa [tGrid] using (meshNode_mem_Icc htGrid h p.succ).1
      have hτ_ub : meshNode tGrid h p.succ ≤ 1 := by
        simpa [tGrid, Fin.last] using (meshNode_mem_Icc htGrid h p.succ).2
      nlinarith
    set S₁ : ℝ := ∑ p : Fin (totalPanels tGrid h), 2 * quadWeight tGrid h K lam p.succ p
    have hS₁_le : S₁ ≤ (1 + h) / 2 := by
      have hterm : ∀ p : Fin (totalPanels tGrid h),
          2 * quadWeight tGrid h K lam p.succ p ≤
            ((meshNode tGrid h p.succ ^ 2 - meshNode tGrid h p.castSucc ^ 2) +
              h * (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc)) / 2 := fun p ↦ by
        rw [quadWeight_def]
        simp only [K, lam]
        have hd_pos : 0 < meshNode tGrid h p.succ - meshNode tGrid h p.castSucc :=
          meshNode_succ_sub_castSucc_pos htGrid h p
        have hd_le : meshNode tGrid h p.succ - meshNode tGrid h p.castSucc ≤ h :=
          meshNode_succ_sub_castSucc_le tGrid hh p
        nlinarith
      calc S₁
          ≤ ∑ p : Fin (totalPanels tGrid h),
              (((meshNode tGrid h p.succ ^ 2 - meshNode tGrid h p.castSucc ^ 2) +
                h * (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc)) / 2) :=
            Finset.sum_le_sum fun p _ ↦ hterm p
        _ = ((∑ p : Fin (totalPanels tGrid h),
                (meshNode tGrid h p.succ ^ 2 - meshNode tGrid h p.castSucc ^ 2)) +
              h * ∑ p : Fin (totalPanels tGrid h),
                (meshNode tGrid h p.succ - meshNode tGrid h p.castSucc)) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 + h) / 2 := by
            have htel1 := sum_fin_succ_sub_castSucc (meshNode tGrid h)
            have htel2 := sum_fin_succ_sub_castSucc (fun i ↦ meshNode tGrid h i ^ 2)
            rw [htel1, htel2, hτ0, hτN]
            ring
    have hS₁_ub : S₁ ≤ 5 / 8 := by linarith
    refine ⟨?_, fun v hfull ↦ ?_⟩
    · have hex := existsUnique_constLoad_trapezoid_slae (c := 1 / 4) (by norm_num)
        (interiorLoadIdx tGrid h 0) hw_nonneg hw_lt_one (fun i ↦ f (meshNode tGrid h i))
      simpa only [a₀, a, Matrix.cons_val_zero, one_mul] using hex
    · have hrow := hfull (Fin.last (totalPanels tGrid h))
      have hfilt_last : ({p : Fin (totalPanels tGrid h) |
          p.1 < (Fin.last (totalPanels tGrid h)).1} : Finset _) = Finset.univ := by
        ext p; simp [Fin.val_last]
      rw [hfilt_last] at hrow
      let X := piecewiseLinearApprox (by decide : 0 < 2) htGrid hh v
      set E := ‖X - xExact‖
      have hv_bnd : ∀ q : Fin (totalPanels tGrid h + 1), |v q - 1| ≤ E := fun q ↦ by
        have hpt := abs_apply_le_norm (X - xExact)
          ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩
        rw [ContinuousMap.sub_apply] at hpt
        have hXq : X ⟨meshNode tGrid h q, meshNode_mem_Icc htGrid h q⟩ = v q :=
          piecewiseLinearApprox_meshNode (by decide : 0 < 2) htGrid hh v q
        simpa only [hXq, xExact, restrictIcc_apply] using hpt
      have hsum_ub : (∑ p : Fin (totalPanels tGrid h),
          quadWeight tGrid h K lam p.succ p * (v p.castSucc + v p.succ)) ≤
          (5 / 8) * (1 + E) := by
        calc (∑ p : Fin (totalPanels tGrid h),
                quadWeight tGrid h K lam p.succ p * (v p.castSucc + v p.succ))
            ≤ ∑ p : Fin (totalPanels tGrid h),
                (2 * quadWeight tGrid h K lam p.succ p) * (1 + E) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hp1 : v p.castSucc ≤ 1 + E := by linarith [(abs_le.mp (hv_bnd p.castSucc)).2]
              have hp2 : v p.succ ≤ 1 + E := by linarith [(abs_le.mp (hv_bnd p.succ)).2]
              have hw := hw_nonneg p
              calc quadWeight tGrid h K lam p.succ p * (v p.castSucc + v p.succ)
                  ≤ quadWeight tGrid h K lam p.succ p * (2 * (1 + E)) :=
                    mul_le_mul_of_nonneg_left (by linarith) hw
                _ = (2 * quadWeight tGrid h K lam p.succ p) * (1 + E) := by ring
          _ = S₁ * (1 + E) := by rw [← Finset.sum_mul]
          _ ≤ (5 / 8) * (1 + E) :=
              mul_le_mul_of_nonneg_right hS₁_ub (by linarith [norm_nonneg (X - xExact)])
      have hvN_lb : 1 - E ≤ v (Fin.last (totalPanels tGrid h)) := by
        linarith [(abs_le.mp (hv_bnd (Fin.last (totalPanels tGrid h)))).1]
      have hvload_lb : 1 - E ≤ v (interiorLoadIdx tGrid h 0) := by
        linarith [(abs_le.mp (hv_bnd (interiorLoadIdx tGrid h 0))).1]
      rw [hτN] at hrow
      simp only [a₀, a, f, Matrix.cons_val_zero] at hrow
      linarith
  refine ⟨htGrid, hsol, hdet, hmain, ?_⟩
  rintro ⟨h₀, C, hh₀, hC0, hbound⟩
  let h : ℝ := min h₀ (min (1 / 4 : ℝ) (1 / (8 * (C + 1))))
  have hh : 0 < h := by positivity
  have hh_h0 : h ≤ h₀ := min_le_left _ _
  have hh_quarter : h ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hh_inv : h ≤ 1 / (8 * (C + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨v, hv, hup⟩ := hbound h hh hh_h0
  have hlow : (1 / 16 : ℝ) ≤ ‖piecewiseLinearApprox (by decide : 0 < 2) htGrid hh v - xExact‖ :=
    (hmain hh hh_quarter).2 v hv
  have hCh_ub : C * h ^ 2 ≤ 1 / 32 := by
    have hh_sq : h ^ 2 ≤ (1 / 4) * h := by nlinarith
    calc C * h ^ 2
        ≤ (C + 1) * ((1 / 4) * h) := by nlinarith
      _ ≤ (C + 1) * ((1 / 4) * (1 / (8 * (C + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 32 := by field_simp; ring
  linarith

private lemma integral_rpow_half (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, Real.sqrt s) = (2 / 3 : ℝ) * (t * Real.sqrt t) := by
  have hrew : EqOn Real.sqrt (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) (uIcc 0 t) := fun s _ ↦
    Real.sqrt_eq_rpow s
  rw [intervalIntegral.integral_congr hrew]
  have hanti : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (2 / 3 : ℝ) * u ^ (3 / 2 : ℝ))
      (s ^ (1 / 2 : ℝ)) s := fun s ↦ by
    have hd := Real.hasDerivAt_rpow_const (x := s) (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))
    convert hd.const_mul (2 / 3 : ℝ) using 1
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    ring
  have hcont : Continuous (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s)
    (hcont.intervalIntegrable _ _)]
  have h0 : (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have ht32 : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' ht (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h0, mul_zero, sub_zero, ht32]

/-- **Non-smooth continuous solution counterexample (`x(t) = √t` fails `O(h²)` and `O(N_h⁻²)`).**
On `[0, 1]` with `m = 3`, `tGrid = ![0, 3/10, 1/2, 1]`, `a₀ = 1`, `a = ![1/4, 1/4]`, `K = 1`,
`lam = 1/4`, nonsingular load matrix `det(loadMatrix ...) ≠ 0`, and continuous forcing
`f(t) = √t + (√(3/10) + √(1/2))/4 - t √t / 6`, the exact continuous solution `x(t) = √t`
satisfies `IsLVIESolution` and `collocationMatrix` is nonsingular for small `h > 0`, yet for every
`h > 0` and every nodal vector `v`, `‖piecewiseLinearApprox ... v - x‖ ≥ √(τ₁) / 8`. Consequently,
neither `collocationApprox` nor even best piecewise-linear approximation achieves `O(h²)` or
`O(N_h⁻²)` convergence without additional smoothness on the data. -/
theorem erratum_sqrt_not_order_h_sq :
    let tGrid : Fin 4 → ℝ := ![0, 3 / 10, 1 / 2, 1]
    let a₀ : ℝ → ℝ := fun _ ↦ 1
    let a : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1 / 4, fun _ ↦ 1 / 4]
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let lam : ℝ := 1 / 4
    let f : ℝ → ℝ := fun t ↦
      Real.sqrt t + (Real.sqrt (3 / 10) + Real.sqrt (1 / 2)) / 4 - t * Real.sqrt t / 6
    let xExact : C(Icc (tGrid 0) (tGrid (Fin.last 3)), ℝ) :=
      restrictIcc Real.continuous_sqrt.continuousOn
    ∃ htGrid : StrictMono tGrid,
      IsLVIESolution (by norm_num [tGrid, Fin.last] : tGrid 0 ≤ tGrid (Fin.last 3))
        (interiorLoadNodes tGrid) a₀ a K f lam xExact ∧
      (loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam).det ≠ 0 ∧
      (∃ h_solv > 0, ∀ {h : ℝ}, 0 < h → h ≤ h_solv →
        (collocationMatrix tGrid h a₀ a K lam).det ≠ 0) ∧
      (∀ {h : ℝ} (hh : 0 < h) (v : Fin (totalPanels tGrid h + 1) → ℝ),
        Real.sqrt
            (meshNode tGrid h
              ⟨1, Nat.succ_lt_succ (totalPanels_pos (by decide : 0 < 3) tGrid h)⟩) / 8 ≤
          ‖piecewiseLinearApprox (by decide : 0 < 3) htGrid hh v - xExact‖) ∧
      (¬ ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧
          ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
            ‖collocationApprox (by decide : 0 < 3) htGrid hh a₀ a K f lam - xExact‖ ≤ C * h ^ 2) ∧
      (¬ ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧
          ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
            ‖collocationApprox (by decide : 0 < 3) htGrid hh a₀ a K f lam - xExact‖ ≤
              C / (totalPanels tGrid h : ℝ) ^ 2) ∧
      ¬ ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧
          ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
            ∃ v : Fin (totalPanels tGrid h + 1) → ℝ,
              ‖piecewiseLinearApprox (by decide : 0 < 3) htGrid hh v - xExact‖ ≤ C * h ^ 2 := by
  intro tGrid a₀ a K lam f xExact
  have htGrid : StrictMono tGrid := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [tGrid] at hij ⊢ <;> norm_num
  have ht₀T : tGrid 0 ≤ tGrid (Fin.last 3) := by norm_num [tGrid, Fin.last]
  have hsol : IsLVIESolution ht₀T (interiorLoadNodes tGrid) a₀ a K f lam xExact := by
    rw [isLVIESolution_iff]
    intro t
    have ht_nonneg : 0 ≤ t.1 := by simpa [tGrid] using t.2.1
    have ht1 : interiorLoadNodes tGrid 0 ∈ Icc (tGrid 0) (tGrid (Fin.last 3)) :=
      interiorLoadNodes_mem_Icc htGrid 0
    have ht2 : interiorLoadNodes tGrid 1 ∈ Icc (tGrid 0) (tGrid (Fin.last 3)) :=
      interiorLoadNodes_mem_Icc htGrid 1
    have hint_eq : (∫ s in (tGrid 0)..t.1, K t.1 s * IccExtend ht₀T xExact s) =
        (2 / 3 : ℝ) * (t.1 * Real.sqrt t.1) := by
      have ht0 : tGrid 0 = 0 := rfl
      have hcongr : EqOn (fun s ↦ K t.1 s * IccExtend ht₀T xExact s) Real.sqrt
          (uIcc (tGrid 0) t.1) := by
        intro s hs
        have hs0 : s ∈ Icc (0 : ℝ) t.1 := by
          have hs' : s ∈ Icc (tGrid 0) t.1 := (uIcc_of_le (by simpa [ht0] using ht_nonneg)) ▸ hs
          simpa [ht0] using hs'
        have hs_mem : s ∈ Icc (tGrid 0) (tGrid (Fin.last 3)) :=
          ⟨by simpa [ht0] using hs0.1, hs0.2.trans t.2.2⟩
        simp only [K, one_mul, xExact, iccExtend_restrictIcc ht₀T _ hs_mem]
      rw [intervalIntegral.integral_congr hcongr]
      simpa only [ht0] using integral_rpow_half t.1 ht_nonneg
    rw [Fin.sum_univ_two, iccExtend_restrictIcc _ _ ht1, iccExtend_restrictIcc _ _ ht2,
      hint_eq]
    have hload0 : interiorLoadNodes tGrid 0 = 3 / 10 := rfl
    have hload1 : interiorLoadNodes tGrid 1 = 1 / 2 := rfl
    rw [hload0, hload1]
    simp only [xExact, restrictIcc_apply, a₀, a, lam, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul]
    ring
  have hdet : (loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam).det ≠ 0 := by
    let A := loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam
    change A.det ≠ 0
    have ht0 : tGrid 0 = 0 := rfl
    have hload0 : interiorLoadNodes tGrid 0 = 3 / 10 := rfl
    have hload1 : interiorLoadNodes tGrid 1 = 1 / 2 := rfl
    have ha0 : a 0 = fun _ ↦ (1 / 4 : ℝ) := rfl
    have ha1 : a 1 = fun _ ↦ (1 / 4 : ℝ) := rfl
    have hA00 : A 0 0 = 1 + (1 / 4) * Real.exp (3 / 40) := by
      change loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam 0 0 = _
      rw [loadMatrix_apply, ht0, hload0, ha0]
      simp only [↓reduceIte, K, lam]
      rw [resolventTransform_const_kernel_const]; ring_nf
    have hA01 : A 0 1 = (1 / 4) * Real.exp (3 / 40) := by
      change loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam 0 1 = _
      rw [loadMatrix_apply, ht0, hload0, ha1]
      simp only [Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte, zero_add, K, lam]
      rw [resolventTransform_const_kernel_const]; ring_nf
    have hA10 : A 1 0 = (1 / 4) * Real.exp (1 / 8) := by
      change loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam 1 0 = _
      rw [loadMatrix_apply, ht0, hload1, ha0]
      simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, zero_add, K, lam]
      rw [resolventTransform_const_kernel_const]; ring_nf
    have hA11 : A 1 1 = 1 + (1 / 4) * Real.exp (1 / 8) := by
      change loadMatrix (tGrid 0) (interiorLoadNodes tGrid) a K lam 1 1 = _
      rw [loadMatrix_apply, ht0, hload1, ha1]
      simp only [↓reduceIte, K, lam]
      rw [resolventTransform_const_kernel_const]; ring_nf
    have hdet_eq : A.det = 1 + (1 / 4) * Real.exp (3 / 40) + (1 / 4) * Real.exp (1 / 8) := by
      rw [Matrix.det_fin_two, hA00, hA11, hA01, hA10]; ring
    rw [hdet_eq]
    positivity
  have hdet_norm :
      (normalizedLoadMatrix (tGrid 0) (interiorLoadNodes tGrid) a₀ a K lam).det ≠ 0 := by
    rw [normalizedLoadMatrix_def]
    simpa only [a₀, div_one] using hdet
  have hcolloc_solv : ∃ h_solv > 0, ∀ {h : ℝ}, 0 < h → h ≤ h_solv →
      (collocationMatrix tGrid h a₀ a K lam).det ≠ 0 := by
    have ha_cont : ∀ j, ContinuousOn (a j) (Icc (tGrid 0) (tGrid (Fin.last 3))) := fun j ↦ by
      fin_cases j <;> exact continuousOn_const
    have hf_cont : ContinuousOn f (Icc (tGrid 0) (tGrid (Fin.last 3))) := by
      dsimp only [f]; fun_prop
    obtain ⟨_, _, _, ⟨h_solv, hh_solv, hsolv⟩, _⟩ :=
      exists_pos_collocation_solvable_and_tendsto (by decide : 0 < 3) htGrid
        continuousOn_const (fun _ _ ↦ one_ne_zero) ha_cont continuousOn_const hf_cont lam hdet_norm
    exact ⟨h_solv, hh_solv, fun {h} hh hle ↦ (hsolv hh hle).1⟩
  have hlb : ∀ {h : ℝ} (hh : 0 < h) (v : Fin (totalPanels tGrid h + 1) → ℝ),
      Real.sqrt
          (meshNode tGrid h ⟨1, Nat.succ_lt_succ (totalPanels_pos (by decide : 0 < 3) tGrid h)⟩) /
          8 ≤
        ‖piecewiseLinearApprox (by decide : 0 < 3) htGrid hh v - xExact‖ := by
    intro h hh v
    have hN : 0 < totalPanels tGrid h := totalPanels_pos (by decide : 0 < 3) tGrid h
    let i1 : Fin (totalPanels tGrid h + 1) := ⟨1, Nat.succ_lt_succ hN⟩
    let p0 : Fin (totalPanels tGrid h) := ⟨0, hN⟩
    have hp0_cast : p0.castSucc = 0 := Fin.ext rfl
    have hp0_succ : p0.succ = i1 := Fin.ext rfl
    have hτ0 : meshNode tGrid h 0 = 0 := by simp [tGrid]
    have hτ1_pos : 0 < meshNode tGrid h i1 := by
      rw [← hτ0]
      exact strictMono_meshNode htGrid h (Fin.pos_iff_ne_zero.mpr (by simp [i1, Fin.ext_iff]))
    let q : ℝ := meshNode tGrid h i1 / 4
    have hq_mem_p0 : q ∈ Icc (meshNode tGrid h p0.castSucc) (meshNode tGrid h p0.succ) := by
      rw [hp0_cast, hp0_succ, hτ0]
      exact ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
    have hq_mem_Icc : q ∈ Icc (tGrid 0) (tGrid (Fin.last 3)) :=
      ⟨(meshNode_mem_Icc htGrid h p0.castSucc).1.trans hq_mem_p0.1,
        hq_mem_p0.2.trans (meshNode_mem_Icc htGrid h p0.succ).2⟩
    let X := piecewiseLinearApprox (by decide : 0 < 3) htGrid hh v
    set E := ‖X - xExact‖
    have h0_le : |v 0 - 0| ≤ E := by
      have hpt := abs_apply_le_norm (X - xExact) ⟨meshNode tGrid h 0, meshNode_mem_Icc htGrid h 0⟩
      rw [ContinuousMap.sub_apply] at hpt
      have hX0 : X ⟨meshNode tGrid h 0, meshNode_mem_Icc htGrid h 0⟩ = v 0 :=
        piecewiseLinearApprox_meshNode (by decide : 0 < 3) htGrid hh v 0
      rw [hX0, restrictIcc_apply] at hpt
      dsimp only at hpt
      rwa [hτ0, Real.sqrt_zero] at hpt
    have h1_le : |v i1 - Real.sqrt (meshNode tGrid h i1)| ≤ E := by
      have hpt := abs_apply_le_norm (X - xExact) ⟨meshNode tGrid h i1, meshNode_mem_Icc htGrid h i1⟩
      rw [ContinuousMap.sub_apply] at hpt
      have hX1 : X ⟨meshNode tGrid h i1, meshNode_mem_Icc htGrid h i1⟩ = v i1 :=
        piecewiseLinearApprox_meshNode (by decide : 0 < 3) htGrid hh v i1
      rw [hX1, restrictIcc_apply] at hpt
      exact hpt
    have hq_le : |X ⟨q, hq_mem_Icc⟩ - Real.sqrt q| ≤ E := by
      have hpt := abs_apply_le_norm (X - xExact) ⟨q, hq_mem_Icc⟩
      simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs, xExact, restrictIcc_apply] using hpt
    have hX_q : X ⟨q, hq_mem_Icc⟩ = (3 / 4 : ℝ) * v 0 + (1 / 4 : ℝ) * v i1 := by
      rw [piecewiseLinearApprox_panel_eq (by decide : 0 < 3) htGrid hh v p0 hq_mem_p0,
        hp0_cast, hp0_succ, hτ0, sub_zero, sub_zero]
      have hne : meshNode tGrid h i1 ≠ 0 := hτ1_pos.ne'
      simp only [q]
      field_simp [hne]
      ring
    have hsqrt_q : Real.sqrt q = Real.sqrt (meshNode tGrid h i1) / 2 := by
      rw [show q = meshNode tGrid h i1 * (1 / 4 : ℝ) by ring, Real.sqrt_mul hτ1_pos.le,
        show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    have hv0_ub : v 0 ≤ E := (abs_le.mp (by simpa using h0_le)).2
    have hv1_ub : v i1 ≤ Real.sqrt (meshNode tGrid h i1) + E := by
      linarith [(abs_le.mp h1_le).2]
    have hXq_ub : X ⟨q, hq_mem_Icc⟩ ≤ Real.sqrt (meshNode tGrid h i1) / 4 + E := by
      rw [hX_q]; linarith
    have hXq_lb : Real.sqrt q - E ≤ X ⟨q, hq_mem_Icc⟩ := by
      linarith [(abs_le.mp hq_le).1]
    rw [hsqrt_q] at hXq_lb
    linarith
  have hnot_best : ¬ ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧
      ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
        ∃ v : Fin (totalPanels tGrid h + 1) → ℝ,
          ‖piecewiseLinearApprox (by decide : 0 < 3) htGrid hh v - xExact‖ ≤ C * h ^ 2 := by
    rintro ⟨h₀, C, hh₀, hC0, hbound⟩
    let h : ℝ := min h₀ (min (3 / 10 : ℝ) (min 1 (1 / (512 * (C + 1) ^ 2))))
    have hh : 0 < h := by positivity
    have hh_h0 : h ≤ h₀ := min_le_left _ _
    have hh_310 : h ≤ 3 / 10 := (min_le_right _ _).trans (min_le_left _ _)
    have hh_le1 : h ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh_sq_bound : h ≤ 1 / (512 * (C + 1) ^ 2) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsqrt_h : 16 * (C + 1) * h < Real.sqrt h := by
      have hlt_sq : (16 * (C + 1) * h) ^ 2 < h := by
        have h2 : 256 * (C + 1) ^ 2 * h ≤ 1 / 2 := by
          calc 256 * (C + 1) ^ 2 * h
              ≤ 256 * (C + 1) ^ 2 * (1 / (512 * (C + 1) ^ 2)) :=
                mul_le_mul_of_nonneg_left hh_sq_bound (by positivity)
            _ = 1 / 2 := by field_simp; ring
        have h1 : (16 * (C + 1) * h) ^ 2 = (256 * (C + 1) ^ 2 * h) * h := by ring
        nlinarith
      calc 16 * (C + 1) * h
          = Real.sqrt ((16 * (C + 1) * h) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt h := Real.sqrt_lt_sqrt (by positivity) hlt_sq
    have hC_lt : C * h ^ 2 < Real.sqrt h / 16 := by
      have hh2 : h ^ 2 ≤ h := by nlinarith
      have hCh : C * h ^ 2 ≤ (C + 1) * h := by nlinarith
      linarith
    have hN : 0 < totalPanels tGrid h := totalPanels_pos (by decide : 0 < 3) tGrid h
    let k0 : Fin 3 := ⟨0, by decide⟩
    have hseg0_val : tGrid k0.succ - tGrid k0.castSucc = 3 / 10 := by
      simp [k0, tGrid]
    have hn0_gt1 : 1 < segPanelCount tGrid h k0 := by
      rw [segPanelCount_def, hseg0_val]
      have h1 : ((1 : ℕ) : ℝ) ≤ (3 / 10 : ℝ) / h := by
        rw [Nat.cast_one]
        exact (one_le_div hh).mpr hh_310
      have hfl : 1 ≤ ⌊(3 / 10 : ℝ) / h⌋₊ := Nat.le_floor h1
      omega
    have hi1_eq : meshNode tGrid h ⟨1, Nat.succ_lt_succ hN⟩ =
        (3 / 10 : ℝ) / (segPanelCount tGrid h k0 : ℝ) := by
      have hidx : panelOffset tGrid h k0.castSucc + 1 < totalPanels tGrid h + 1 := by
        have := panelOffset_le_totalPanels tGrid h k0.succ
        rw [panelOffset_succ] at this; omega
      have hseg := meshNode_sub_segment tGrid h k0 hn0_gt1.le hidx
      have hcast0 : k0.castSucc = 0 := Fin.ext rfl
      have hfin1 : (⟨panelOffset tGrid h k0.castSucc + 1, hidx⟩ :
          Fin (totalPanels tGrid h + 1)) = ⟨1, Nat.succ_lt_succ hN⟩ := by
        ext; simp [hcast0]
      have ht0 : tGrid k0.castSucc = 0 := by simp [hcast0, tGrid]
      rw [hfin1] at hseg
      rw [hseg, hseg0_val, ht0, zero_add, Nat.cast_one, mul_one]
    have hτ1_ge : h / 2 ≤ meshNode tGrid h ⟨1, Nat.succ_lt_succ hN⟩ := by
      rw [hi1_eq]
      have hseg0_count : (segPanelCount tGrid h k0 : ℝ) ≤ (3 / 10) / h + 1 := by
        simpa [hseg0_val] using segPanelCount_le_div_add_one htGrid hh k0
      have hden_le : (segPanelCount tGrid h k0 : ℝ) ≤ 2 * ((3 / 10 : ℝ) / h) := by
        have h1 : (1 : ℝ) ≤ (3 / 10 : ℝ) / h := (one_le_div hh).mpr hh_310
        linarith
      have hn_pos : (0 : ℝ) < (segPanelCount tGrid h k0 : ℝ) :=
        Nat.cast_pos.mpr (segPanelCount_pos tGrid h k0)
      rw [le_div_iff₀ hn_pos]
      calc (h / 2) * (segPanelCount tGrid h k0 : ℝ)
          ≤ (h / 2) * (2 * ((3 / 10 : ℝ) / h)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = 3 / 10 := by field_simp [hh.ne']
    have hsqrt_mono : Real.sqrt (h / 4) ≤
        Real.sqrt (meshNode tGrid h ⟨1, Nat.succ_lt_succ hN⟩) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsqrt_quarter : Real.sqrt (h / 4) = Real.sqrt h / 2 := by
      rw [Real.sqrt_div hh.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    obtain ⟨v, hup⟩ := hbound h hh hh_h0
    have hlow := hlb hh v
    linarith
  have hnot_colloc_h : ¬ ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧
      ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
        ‖collocationApprox (by decide : 0 < 3) htGrid hh a₀ a K f lam - xExact‖ ≤ C * h ^ 2 := by
    rintro ⟨h₀, C, hh₀, hC0, hbound⟩
    exact hnot_best ⟨h₀, C, hh₀, hC0, fun h hh hle ↦
      ⟨collocationSol tGrid h a₀ a K f lam,
        by simpa only [collocationApprox_def] using hbound h hh hle⟩⟩
  have hnot_colloc_N : ¬ ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧
      ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
        ‖collocationApprox (by decide : 0 < 3) htGrid hh a₀ a K f lam - xExact‖ ≤
          C / (totalPanels tGrid h : ℝ) ^ 2 := by
    rintro ⟨h₀, C, hh₀, hC0, hbound⟩
    refine hnot_colloc_h ⟨h₀, C, hh₀, hC0, fun h hh hle ↦ (hbound h hh hle).trans ?_⟩
    have hN_pos : (0 : ℝ) < (totalPanels tGrid h : ℝ) :=
      Nat.cast_pos.mpr (totalPanels_pos (by decide : 0 < 3) tGrid h)
    have hsub : 1 < (totalPanels tGrid h : ℝ) * h := by
      have hlt := sub_lt_totalPanels_mul (by decide : 0 < 3) tGrid hh
      have hspan : tGrid (Fin.last 3) - tGrid 0 = 1 := by norm_num [tGrid, Fin.last]
      rwa [hspan] at hlt
    have h1N_le : 1 / (totalPanels tGrid h : ℝ) ≤ h :=
      (div_le_iff₀ hN_pos).mpr (by linarith [mul_comm (totalPanels tGrid h : ℝ) h])
    have hsq_le : 1 / (totalPanels tGrid h : ℝ) ^ 2 ≤ h ^ 2 := by
      simpa only [div_pow, one_pow] using pow_le_pow_left₀ (by positivity) h1N_le 2
    calc C / (totalPanels tGrid h : ℝ) ^ 2
        = C * (1 / (totalPanels tGrid h : ℝ) ^ 2) := by ring
      _ ≤ C * h ^ 2 := mul_le_mul_of_nonneg_left hsq_le hC0
  exact ⟨htGrid, hsol, hdet, hcolloc_solv, hlb, hnot_colloc_h, hnot_colloc_N, hnot_best⟩

end Papers.arxiv_2503_21452
