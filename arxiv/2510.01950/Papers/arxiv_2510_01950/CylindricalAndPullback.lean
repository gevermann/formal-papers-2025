module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.SPDEDerivMoments

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Cylindrical Observables, Cameron–Martin Kernel, Pull-Back Formula, & Gevrey Obstruction

This module formalizes the deterministic cylindrical and Cameron–Martin geometry of Section 4.0 and
Section 4.1 (`tex:744-896`) of Kaiyuan Cui and Fuzhou Gong (`arXiv:2510.01950v1`):

1. **Smooth cylindrical observables and Cameron–Martin Riesz calculus
   (`\label{eq:cylfun}`, `tex:744-800`)**:
   `cylFun`, `cylFunAtTime`, `cylPartialDeriv`, `hasDerivAt_cylFunAtTime`, reproducing kernel states
   `kKernelState` in `InCameronMartinSpace ρ`, smoothness embedding
   `isSmoothDirichletState_of_inCameronMartinSpace`, reproducing inner product
   `cameronMartinInner_reproducing`, and cylindrical gradient norm-square identity
   `integral_cameronMartinNormSq_cylGrad`.
2. **Tangent space `\mathcal{PH}`, pull-back formula,
   and nonlinear Cameron–Martin obstruction (`\label{thm:4.3}`, `tex:804-896`)**:
   Dirichlet mode perturbations `tangentMode`, `second_deriv_tangentMode`, variational sensitivity
   `pullback_formula_perturbation`, and `not_inCameronMartinSpace_drift_deriv_mul_mode` proving that
   for `0 < ε < 1`, `b'(u(x)) sin(π x)` fails to belong to `\mathcal{H}_ρ` (`0 < ρ`).
-/

open MeasureTheory Filter Set Real
open scoped BigOperators InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Cylindrical observables and Cameron–Martin Riesz calculus -/

/-- Cylindrical function `F(l) = f(l(x₁, t₁), …, l(xₙ, tₙ))` (`\label{eq:cylfun}`, `tex:747`). -/
abbrev cylFun {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (t : Fin n → ℝ≥0)
    (l : ℝ≥0 → ℝ → ℝ) : ℝ :=
  f fun i ↦ l (t i) (x i)

/-- Single-time cylindrical function `F(l) = f(l(x₁, t), …, l(xₙ, t))` (`tex:760, 854`). -/
abbrev cylFunAtTime {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (t : ℝ≥0)
    (l : ℝ≥0 → ℝ → ℝ) : ℝ :=
  cylFun f x (fun _ ↦ t) l

/-- `i`-th partial derivative `∇_i f(z)` on `Fin n → ℝ` (`tex:770`). -/
noncomputable def cylPartialDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n)
    (z : Fin n → ℝ) : ℝ :=
  fderiv ℝ f z (Pi.single i 1)

theorem cylPartialDeriv_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (z : Fin n → ℝ) :
    cylPartialDeriv f i z = fderiv ℝ f z (Pi.single i 1) := by rfl

@[simp, grind =]
theorem cylPartialDeriv_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (z : Fin n → ℝ) :
    cylPartialDeriv f i z = fderiv ℝ f z (Pi.single i 1) := by rfl

/-- Directional derivative `D_h F(l) = ∑_i ∇_i f(l(x_·, t)) h(x_i, t)` (`tex:764-766`). -/
theorem hasDerivAt_cylFunAtTime {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (x : Fin n → ℝ) (t : ℝ≥0) (l h : ℝ≥0 → ℝ → ℝ) :
    HasDerivAt (fun r : ℝ ↦ cylFunAtTime f x t (fun s y ↦ l s y + r * h s y))
      (∑ i : Fin n, cylPartialDeriv f i (fun j ↦ l t (x j)) * h t (x i)) 0 := by
  let z : Fin n → ℝ := fun i ↦ l t (x i)
  let v : Fin n → ℝ := fun i ↦ h t (x i)
  have hcurve : HasDerivAt (fun r : ℝ ↦ fun i : Fin n ↦ z i + r * v i) v 0 :=
    hasDerivAt_pi.mpr fun i ↦ by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (z i)
  have hz0 : (fun i : Fin n ↦ z i + (0 : ℝ) * v i) = z := by ext i; simp
  have hf_at : HasFDerivAt f (fderiv ℝ f z) (fun i ↦ z i + (0 : ℝ) * v i) := by
    rw [hz0]; exact (hf z).hasFDerivAt
  have hcomp := hf_at.comp_hasDerivAt 0 hcurve
  have hv_sum : v = ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  refine hcomp.congr_deriv ?_
  conv_lhs => rw [hv_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, cylPartialDeriv_apply, mul_comm]

private lemma pow_le_factorial_mul_exp {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    u ^ m ≤ (m.factorial : ℝ) * Real.exp u := by
  have hterm : u ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), u ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hle := hterm.trans (Real.sum_le_exp_of_nonneg hu (m + 1))
  have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  linarith [(div_le_iff₀ hpos).mp hle]

private lemma memℓp_kKernelSeq {ρ : ℝ} (hρ : 0 < ρ) (x₀ : ℝ) :
    Memℓp (fun k : ℕ ↦
      Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x₀) * Real.exp (-2 * dirichletEig k * ρ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((summable_exp_neg_dirichletEig hρ).mul_left 2)
  have hsin : (Real.sin (((k : ℝ) + 1) * π * x₀)) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have hexp : (Real.exp (-2 * dirichletEig k * ρ)) ^ 2 ≤ Real.exp (-dirichletEig k * ρ) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    nlinarith [dirichletEig_pos k, hρ]
  calc (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x₀) * Real.exp (-2 * dirichletEig k * ρ)) ^ 2
      = 2 * (Real.sin (((k : ℝ) + 1) * π * x₀)) ^ 2 *
          (Real.exp (-2 * dirichletEig k * ρ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    _ ≤ 2 * 1 * Real.exp (-dirichletEig k * ρ) := by gcongr
    _ = 2 * Real.exp (-dirichletEig k * ρ) := by ring

/-- Reproducing kernel state `x ↦ \mathcal{K}_ρ(x, x₀)` in `StateSpace` (`tex:788-798`). -/
noncomputable def kKernelState (ρ x₀ : ℝ) : StateSpace :=
  if hρ : 0 < ρ then
    sineBasis.repr.symm ⟨fun k ↦
      Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x₀) * Real.exp (-2 * dirichletEig k * ρ),
      memℓp_kKernelSeq hρ x₀⟩
  else 0

theorem repr_kKernelState {ρ : ℝ} (hρ : 0 < ρ) (x₀ : ℝ) (k : ℕ) :
    sineBasis.repr (kKernelState ρ x₀) k =
      Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x₀) * Real.exp (-2 * dirichletEig k * ρ) := by
  simp [kKernelState, hρ]

theorem inCameronMartinSpace_kKernelState {ρ : ℝ} (hρ : 0 < ρ) (x₀ : ℝ) :
    InCameronMartinSpace ρ (kKernelState ρ x₀) := by
  rw [inCameronMartinSpace_iff]
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (fun k ↦ ?_) ((summable_exp_neg_dirichletEig (by positivity : 0 < 2 * ρ)).mul_left 2)
  rw [repr_kKernelState hρ x₀ k]
  have hsin : (Real.sin (((k : ℝ) + 1) * π * x₀)) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  calc Real.exp (2 * dirichletEig k * ρ) *
        (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x₀) *
          Real.exp (-2 * dirichletEig k * ρ)) ^ 2
      = 2 * (Real.sin (((k : ℝ) + 1) * π * x₀)) ^ 2 *
          (Real.exp (2 * dirichletEig k * ρ) *
            (Real.exp (-2 * dirichletEig k * ρ)) ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
    _ = 2 * (Real.sin (((k : ℝ) + 1) * π * x₀)) ^ 2 * Real.exp (-dirichletEig k * (2 * ρ)) := by
        congr 1; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ 2 * 1 * Real.exp (-dirichletEig k * (2 * ρ)) := by gcongr
    _ = 2 * Real.exp (-dirichletEig k * (2 * ρ)) := by ring

/-- Every `φ ∈ \mathcal{H}_ρ` (`0 < ρ`) belongs to `IsSmoothDirichletState`. -/
theorem isSmoothDirichletState_of_inCameronMartinSpace {ρ : ℝ} (hρ : 0 < ρ) {φ : StateSpace}
    (hφ : InCameronMartinSpace ρ φ) : IsSmoothDirichletState φ := fun m ↦ by
  rw [sineBasis.inSpectralSpace_iff]
  rw [inCameronMartinSpace_iff] at hφ
  have h2ρ : 0 < 2 * ρ := by positivity
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _))
    (fun k ↦ ?_) (hφ.mul_left ((m.factorial : ℝ) / (2 * ρ) ^ m))
  rw [Real.rpow_natCast]
  have hu := pow_le_factorial_mul_exp
    (mul_nonneg (mul_nonneg zero_le_two (dirichletEig_nonneg k)) hρ.le) m
  have h1 : (dirichletEig k) ^ m ≤
      ((m.factorial : ℝ) / (2 * ρ) ^ m) * Real.exp (2 * dirichletEig k * ρ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos h2ρ m)]
    calc (dirichletEig k) ^ m * (2 * ρ) ^ m
        = (2 * dirichletEig k * ρ) ^ m := by rw [← mul_pow]; congr 1; ring
      _ ≤ (m.factorial : ℝ) * Real.exp (2 * dirichletEig k * ρ) := hu
  calc (dirichletEig k) ^ m * (sineBasis.repr φ k) ^ 2
      ≤ (((m.factorial : ℝ) / (2 * ρ) ^ m) * Real.exp (2 * dirichletEig k * ρ)) *
          (sineBasis.repr φ k) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = ((m.factorial : ℝ) / (2 * ρ) ^ m) *
          (Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr φ k) ^ 2) := by ring

theorem sineSeriesEval_kKernelState {ρ : ℝ} (hρ : 0 < ρ) (x₀ x : ℝ) :
    sineSeriesEval (kKernelState ρ x₀) x = kKernel ρ x x₀ := by
  have h0 := (contDiff_and_iterate_deriv_sineSeriesEval
    (isSmoothDirichletState_of_inCameronMartinSpace hρ
      (inCameronMartinSpace_kKernelState hρ x₀))).2 0 x
  simp only [Function.iterate_zero, id_eq] at h0
  rw [h0, kKernel_eq_tsum_sine hρ x x₀]
  refine tsum_congr fun k ↦ ?_
  rw [repr_kKernelState hρ x₀ k, sineModeIterDeriv_zero]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  calc (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x₀) * Real.exp (-2 * dirichletEig k * ρ)) *
        (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x))
      = (Real.sqrt 2 * Real.sqrt 2) * Real.sin (((k : ℝ) + 1) * π * x) *
          Real.sin (((k : ℝ) + 1) * π * x₀) * Real.exp (-2 * dirichletEig k * ρ) := by ring
    _ = _ := by rw [h2]

theorem inCameronMartinSpace_zero (ρ : ℝ) : InCameronMartinSpace ρ 0 := by
  simp [inCameronMartinSpace_iff]

theorem inCameronMartinSpace_smul {ρ : ℝ} (c : ℝ) {φ : StateSpace}
    (hφ : InCameronMartinSpace ρ φ) : InCameronMartinSpace ρ (c • φ) := by
  rw [inCameronMartinSpace_iff] at hφ ⊢
  refine (hφ.mul_left (c ^ 2)).congr fun k ↦ ?_
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem inCameronMartinSpace_add {ρ : ℝ} {φ ψ : StateSpace}
    (hφ : InCameronMartinSpace ρ φ) (hψ : InCameronMartinSpace ρ ψ) :
    InCameronMartinSpace ρ (φ + ψ) := by
  rw [inCameronMartinSpace_iff] at hφ hψ ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (fun k ↦ ?_) ((hφ.mul_left 2).add (hψ.mul_left 2))
  simp only [map_add, lp.coeFn_add, Pi.add_apply]
  have hsq : (sineBasis.repr φ k + sineBasis.repr ψ k) ^ 2 ≤
      2 * (sineBasis.repr φ k) ^ 2 + 2 * (sineBasis.repr ψ k) ^ 2 := by
    nlinarith [sq_nonneg (sineBasis.repr φ k - sineBasis.repr ψ k)]
  linarith [mul_le_mul_of_nonneg_left hsq (Real.exp_pos (2 * dirichletEig k * ρ)).le]

theorem summable_cameronMartinInner {ρ : ℝ} {φ ψ : StateSpace}
    (hφ : InCameronMartinSpace ρ φ) (hψ : InCameronMartinSpace ρ ψ) :
    Summable fun k : ℕ ↦
      Real.exp (2 * dirichletEig k * ρ) * sineBasis.repr φ k * sineBasis.repr ψ k := by
  rw [inCameronMartinSpace_iff] at hφ hψ
  refine Summable.of_norm_bounded ((hφ.add hψ).mul_left (1 / 2)) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsq : 2 * (|sineBasis.repr φ k| * |sineBasis.repr ψ k|) ≤
      (sineBasis.repr φ k) ^ 2 + (sineBasis.repr ψ k) ^ 2 := by
    have := sq_nonneg (|sineBasis.repr φ k| - |sineBasis.repr ψ k|)
    rw [← sq_abs (sineBasis.repr φ k), ← sq_abs (sineBasis.repr ψ k)]; nlinarith
  have hm := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (2 * dirichletEig k * ρ)).le
  linarith

/-- Reproducing kernel identity `⟪\mathcal{K}_ρ(·, x₀), φ⟫_{\mathcal{H}_ρ} = φ(x₀)`
(`tex:783-790`). -/
theorem cameronMartinInner_reproducing {ρ : ℝ} (hρ : 0 < ρ) (x₀ : ℝ) {φ : StateSpace}
    (hφ : InCameronMartinSpace ρ φ) :
    cameronMartinInner ρ (kKernelState ρ x₀) φ = sineSeriesEval φ x₀ := by
  have h0 := (contDiff_and_iterate_deriv_sineSeriesEval
    (isSmoothDirichletState_of_inCameronMartinSpace hρ hφ)).2 0 x₀
  simp only [Function.iterate_zero, id_eq] at h0
  rw [cameronMartinInner_def, h0]
  refine tsum_congr fun k ↦ ?_
  rw [repr_kKernelState hρ x₀ k, sineModeIterDeriv_zero]
  have hexp : Real.exp (2 * dirichletEig k * ρ) * Real.exp (-2 * dirichletEig k * ρ) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x₀) * sineBasis.repr φ k) * hexp

theorem cameronMartinInner_kKernelState {ρ : ℝ} (hρ : 0 < ρ) (x₁ x₂ : ℝ) :
    cameronMartinInner ρ (kKernelState ρ x₁) (kKernelState ρ x₂) = kKernel ρ x₁ x₂ := by
  rw [cameronMartinInner_reproducing hρ x₁ (inCameronMartinSpace_kKernelState hρ x₂),
    sineSeriesEval_kKernelState hρ x₂ x₁, kKernel_symm]

/-- Time derivative `(DF(·, s))^{\cdot} = ∑_i g_i 1_{[0, t]}(s) \mathcal{K}_ρ(·, x_i)`
(`tex:778`). -/
noncomputable def cylGradSlice {n : ℕ} (ρ : ℝ) (x g : Fin n → ℝ) (t s : ℝ≥0) : StateSpace :=
  if s ≤ t then ∑ i : Fin n, g i • kKernelState ρ (x i) else 0

/-- Cylindrical Cameron–Martin norm-square identity
`∫₀^T ‖(DF(·, s))^{\cdot}‖_{\mathcal{H}_ρ}² ds = t ∑_{i, j} \mathcal{K}_ρ(x_i, x_j) g_i g_j`
(`tex:793-799`). -/
theorem integral_cameronMartinNormSq_cylGrad {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (x g : Fin n → ℝ)
    {t T : ℝ≥0} (htT : t ≤ T) :
    ∫ s in (0 : ℝ)..(T : ℝ), cameronMartinNormSq ρ (cylGradSlice ρ x g t s.toNNReal) =
      (t : ℝ) * ∑ i : Fin n, ∑ j : Fin n, kKernel ρ (x i) (x j) * g i * g j := by
  let v : StateSpace := ∑ i : Fin n, g i • kKernelState ρ (x i)
  have hv_norm : cameronMartinNormSq ρ v =
      ∑ i : Fin n, ∑ j : Fin n, kKernel ρ (x i) (x j) * g i * g j := by
    rw [cameronMartinNormSq_def]
    have hterm : ∀ k : ℕ, Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr v k) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (g i * g j) *
          (Real.exp (2 * dirichletEig k * ρ) * sineBasis.repr (kKernelState ρ (x i)) k *
            sineBasis.repr (kKernelState ρ (x j)) k) := fun k ↦ by
      have hrepr : sineBasis.repr v k =
          ∑ i : Fin n, g i * sineBasis.repr (kKernelState ρ (x i)) k := by
        have hl : ∀ s : Finset (Fin n),
            sineBasis.repr (∑ i ∈ s, g i • kKernelState ρ (x i)) k =
              ∑ i ∈ s, g i * sineBasis.repr (kKernelState ρ (x i)) k := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, map_add, map_smul, lp.coeFn_add, Pi.add_apply,
              lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih, Finset.sum_insert ha]
        exact hl Finset.univ
      rw [hrepr, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦
      (summable_cameronMartinInner (inCameronMartinSpace_kKernelState hρ (x i))
        (inCameronMartinSpace_kKernelState hρ (x j))).mul_left (g i * g j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Summable.tsum_finsetSum fun j _ ↦
      (summable_cameronMartinInner (inCameronMartinSpace_kKernelState hρ (x i))
        (inCameronMartinSpace_kKernelState hρ (x j))).mul_left (g i * g j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left, ← cameronMartinInner_def, cameronMartinInner_kKernelState hρ (x i) (x j)]
    ring
  have h1_ae : ∀ s ∈ Ioc (0 : ℝ) (t : ℝ),
      cameronMartinNormSq ρ (cylGradSlice ρ x g t s.toNNReal) = cameronMartinNormSq ρ v := by
    intro s hs
    have hle : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
    simp [cylGradSlice, hle, v]
  have h2_ae : ∀ s ∈ Ioc (t : ℝ) (T : ℝ),
      cameronMartinNormSq ρ (cylGradSlice ρ x g t s.toNNReal) = 0 := by
    intro s hs
    have hgt : ¬(s.toNNReal ≤ t) := not_le.mpr <| by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s (t.coe_nonneg.trans hs.1.le)]; exact hs.1
    simp [cylGradSlice, hgt, cameronMartinNormSq_def]
  have hi1 : ∫ s in (0 : ℝ)..(t : ℝ),
      cameronMartinNormSq ρ (cylGradSlice ρ x g t s.toNNReal) =
        (t : ℝ) * cameronMartinNormSq ρ v := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg,
      setIntegral_congr_fun measurableSet_Ioc h1_ae, setIntegral_const, measureReal_def,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul]
  have hi2 : ∫ s in (t : ℝ)..(T : ℝ),
      cameronMartinNormSq ρ (cylGradSlice ρ x g t s.toNNReal) = 0 := by
    rw [intervalIntegral.integral_of_le (by exact_mod_cast htT),
      setIntegral_congr_fun measurableSet_Ioc h2_ae]
    simp
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ cameronMartinNormSq ρ (cylGradSlice ρ x g t s.toNNReal)) volume 0 (t : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
    exact (integrableOn_const
      (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun s hs ↦ (h1_ae s hs).symm) measurableSet_Ioc
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ cameronMartinNormSq ρ (cylGradSlice ρ x g t s.toNNReal))
      volume (t : ℝ) (T : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast htT)]
    exact integrableOn_zero.congr_fun (fun s hs ↦ (h2_ae s hs).symm) measurableSet_Ioc
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [← hadj, hi1, hi2, add_zero, hv_norm]

/-! ### 2. Tangent modes `\mathcal{PH}`, pull-back, & Gevrey obstruction -/

/-- Tangent space mode `\tilde{h}_{m+1}(x, t) = \sin((m + 1) π x) h(t)` (`\label{def:tanpro}`,
`tex:817`). -/
noncomputable def tangentMode (m : ℕ) (hm : ℝ → ℝ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  Real.sin (((m : ℝ) + 1) * π * x) * hm (t : ℝ)

@[simp, grind =]
theorem tangentMode_apply (m : ℕ) (hm : ℝ → ℝ) (t : ℝ≥0) (x : ℝ) :
    tangentMode m hm t x = Real.sin (((m : ℝ) + 1) * π * x) * hm (t : ℝ) := by rfl

/-- Dirichlet Laplacian eigenfunction property
`∂_{xx} \tilde{h}_{m+1} = -((m + 1) π)² \tilde{h}_{m+1}` (`\label{def:tanpro}`, `tex:815-817`). -/
theorem second_deriv_tangentMode (m : ℕ) (hm : ℝ → ℝ) (t : ℝ≥0) (x : ℝ) :
    deriv^[2] (tangentMode m hm t) x = -dirichletEig m * tangentMode m hm t x := by
  have hd1 : ∀ y : ℝ, HasDerivAt (tangentMode m hm t)
      ((((m : ℝ) + 1) * π) * Real.cos (((m : ℝ) + 1) * π * y) * hm (t : ℝ)) y := fun y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ ((m : ℝ) + 1) * π * z) (((m : ℝ) + 1) * π) y := by
      simpa using (hasDerivAt_id y).const_mul (((m : ℝ) + 1) * π)
    unfold tangentMode
    exact ((hlin.sin).mul_const (hm (t : ℝ))).congr_deriv (by ring)
  have hd1_eq : deriv (tangentMode m hm t) =
      fun y ↦ (((m : ℝ) + 1) * π) * Real.cos (((m : ℝ) + 1) * π * y) * hm (t : ℝ) :=
    funext fun y ↦ (hd1 y).deriv
  have hd2 : HasDerivAt (deriv (tangentMode m hm t))
      (-(((m : ℝ) + 1) * π) ^ 2 * Real.sin (((m : ℝ) + 1) * π * x) * hm (t : ℝ)) x := by
    rw [hd1_eq]
    have hlin : HasDerivAt (fun z : ℝ ↦ ((m : ℝ) + 1) * π * z) (((m : ℝ) + 1) * π) x := by
      simpa using (hasDerivAt_id x).const_mul (((m : ℝ) + 1) * π)
    refine (((hlin.cos).const_mul (((m : ℝ) + 1) * π)).mul_const (hm (t : ℝ))).congr_deriv ?_
    ring
  change deriv (deriv (tangentMode m hm t)) x = _
  rw [hd2.deriv, dirichletEig_apply, tangentMode_apply]
  ring

/-- **Lemma 4.2 (`\label{lem:23}`, Pull-back formula, `tex:819-848`)**:
differentiating a perturbed SPDE solution family `X_pert r` (`X_pert 0 = X`) of `(4.3)` at `r = 0`
along `(d/dr) X_pert r|_{r=0} = h` yields the linearized pull-back equation `(4.5)` with
`b'(X(x, t)) = U'_{ε,δ}(X(x, t)) + (1 - γ)`. -/
theorem pullback_formula_perturbation {ε δ γ K M T : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    {X_pert : ℝ → ℝ → ℝ → ℝ} {X h k wNoise : ℝ → ℝ → ℝ} {B_dom : ℝ}
    (hX0 : X_pert 0 = X)
    (hpur : ∀ (r t x : ℝ), t ∈ Icc 0 T →
      X_pert r t x = X 0 x +
        (∫ s in (0 : ℝ)..t,
          ((K / (4 * M ^ 2)) * deriv^[2] (X_pert r s) x +
            2 * K * X_pert r s x + drift ε δ γ (X_pert r s x))) +
        wNoise t x + r * ∫ s in (0 : ℝ)..t, k s x)
    (hderiv_X : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun r ↦ X_pert r t x) (h t x) 0)
    (hderiv_lap : ∀ t ∈ Icc 0 T, ∀ x,
      HasDerivAt (fun r ↦ deriv^[2] (X_pert r t) x) (deriv^[2] (h t) x) 0)
    (hdom : ∀ r ∈ Icc (-1 : ℝ) 1, r ≠ 0 → ∀ s ∈ Icc 0 T, ∀ x,
      |(X_pert r s x - X s x) / r| ≤ B_dom ∧
      |(deriv^[2] (X_pert r s) x - deriv^[2] (X s) x) / r| ≤ B_dom)
    (hcont_rhs : ∀ x, Continuous fun s : ℝ ↦
      (K / (4 * M ^ 2)) * deriv^[2] (h s) x + 2 * K * h s x +
        deriv (drift ε δ γ) (X s x) * h s x + k s x)
    (hcont_pert : ∀ r x, Continuous fun s : ℝ ↦
      (K / (4 * M ^ 2)) * deriv^[2] (X_pert r s) x + 2 * K * X_pert r s x +
        drift ε δ γ (X_pert r s x))
    (hk_cont : ∀ x, Continuous fun s : ℝ ↦ k s x)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun s ↦ h s x)
      ((K / (4 * M ^ 2)) * deriv^[2] (h t) x + 2 * K * h t x +
        (deriv (uPotential ε δ) (X t x) + (1 - γ)) * h t x + k t x) t := by
  have hint_eq : ∀ u ∈ Icc 0 T, h u x = ∫ s in (0 : ℝ)..u,
      ((K / (4 * M ^ 2)) * deriv^[2] (h s) x + 2 * K * h s x +
        deriv (drift ε δ γ) (X s x) * h s x + k s x) := by
    intro u hu
    let G : ℝ → ℝ → ℝ := fun r s ↦
      (K / (4 * M ^ 2)) * deriv^[2] (X_pert r s) x + 2 * K * X_pert r s x +
        drift ε δ γ (X_pert r s x)
    have hdiff_r : ∀ r : ℝ, r ≠ 0 →
        (X_pert r u x - X u x) / r =
          (∫ s in Ioc 0 u, (G r s - G 0 s) / r) + ∫ s in (0 : ℝ)..u, k s x := by
      intro r hr
      have hp_r := hpur r u x hu
      have hp_0 := hpur 0 u x hu
      rw [zero_mul, add_zero] at hp_0
      have hsub : X_pert r u x - X u x =
          ((∫ s in (0 : ℝ)..u, G r s) - ∫ s in (0 : ℝ)..u, G 0 s) +
            r * ∫ s in (0 : ℝ)..u, k s x := by
        have hp_0' : X u x = (X 0 x + ∫ s in (0 : ℝ)..u, G 0 s) + wNoise u x := by
          rw [← congr_fun (congr_fun hX0 u) x]; exact hp_0
        have hp_r' : X_pert r u x =
            (X 0 x + ∫ s in (0 : ℝ)..u, G r s) + wNoise u x + r * ∫ s in (0 : ℝ)..u, k s x :=
          hp_r
        linarith
      rw [hsub, ← intervalIntegral.integral_sub
        ((hcont_pert r x).intervalIntegrable 0 u) ((hcont_pert 0 x).intervalIntegrable 0 u),
        intervalIntegral.integral_of_le hu.1, add_div, mul_div_cancel_left₀ _ hr,
        ← integral_div]
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ s in Ioc 0 u,
        (G (1 / ((n : ℝ) + 1)) s - G 0 s) / (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (∫ s in Ioc 0 u,
          ((K / (4 * M ^ 2)) * deriv^[2] (h s) x + 2 * K * h s x +
            deriv (drift ε δ γ) (X s x) * h s x))) := by
      let rn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have hrn_pos : ∀ n : ℕ, 0 < rn n := fun n ↦ by dsimp [rn]; positivity
      have hrn_mem : ∀ n : ℕ, rn n ∈ Icc (-1 : ℝ) 1 ∧ rn n ≠ 0 := fun n ↦ by
        refine ⟨⟨by linarith [hrn_pos n], ?_⟩, (hrn_pos n).ne'⟩
        dsimp [rn]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hrn_tend : Tendsto rn atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat
          (Eventually.of_forall fun n ↦ (hrn_mem n).2)
      let C_dom : ℝ := (|K / (4 * M ^ 2)| + 2 * |K| + (ε⁻¹ + |1 - γ|)) * max B_dom 0
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_dom)
        (fun n ↦ (((hcont_pert (rn n) x).sub (hcont_pert 0 x)).div_const _).aestronglyMeasurable)
        (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      · have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hu.2⟩
        obtain ⟨hb1, hb2⟩ := hdom (rn n) (hrn_mem n).1 (hrn_mem n).2 s hs_Icc x
        have hB1 : |(X_pert (rn n) s x - X s x) / rn n| ≤ max B_dom 0 :=
          hb1.trans (le_max_left _ _)
        have hB2 : |(deriv^[2] (X_pert (rn n) s) x - deriv^[2] (X s) x) / rn n| ≤ max B_dom 0 :=
          hb2.trans (le_max_left _ _)
        have hd_lip : |(drift ε δ γ (X_pert (rn n) s x) - drift ε δ γ (X s x)) / rn n| ≤
            (ε⁻¹ + |1 - γ|) * max B_dom 0 := by
          have hrn_abs : |rn n| = rn n := abs_of_pos (hrn_pos n)
          calc |(drift ε δ γ (X_pert (rn n) s x) - drift ε δ γ (X s x)) / rn n|
              = |drift ε δ γ (X_pert (rn n) s x) - drift ε δ γ (X s x)| / rn n := by
                rw [abs_div, hrn_abs]
            _ ≤ ((ε⁻¹ + |1 - γ|) * |X_pert (rn n) s x - X s x|) / rn n :=
                div_le_div_of_nonneg_right (abs_drift_sub_le hε hε1 hδ _ _) (hrn_pos n).le
            _ = (ε⁻¹ + |1 - γ|) * |(X_pert (rn n) s x - X s x) / rn n| := by
                rw [abs_div, hrn_abs, mul_div_assoc]
            _ ≤ (ε⁻¹ + |1 - γ|) * max B_dom 0 :=
                mul_le_mul_of_nonneg_left hB1 (by positivity)
        have hsplit : (G (rn n) s - G 0 s) / rn n =
            (K / (4 * M ^ 2)) * ((deriv^[2] (X_pert (rn n) s) x - deriv^[2] (X s) x) / rn n) +
            (2 * K) * ((X_pert (rn n) s x - X s x) / rn n) +
            (drift ε δ γ (X_pert (rn n) s x) - drift ε δ γ (X s x)) / rn n := by
          change (K / (4 * M ^ 2) * deriv^[2] (X_pert (rn n) s) x + 2 * K * X_pert (rn n) s x +
              drift ε δ γ (X_pert (rn n) s x) -
            (K / (4 * M ^ 2) * deriv^[2] (X_pert 0 s) x + 2 * K * X_pert 0 s x +
              drift ε δ γ (X_pert 0 s x))) / rn n = _
          rw [hX0]; ring
        rw [Real.norm_eq_abs, hsplit]
        let q1 : ℝ := (deriv^[2] (X_pert (rn n) s) x - deriv^[2] (X s) x) / rn n
        let q2 : ℝ := (X_pert (rn n) s x - X s x) / rn n
        let q3 : ℝ := (drift ε δ γ (X_pert (rn n) s x) - drift ε δ γ (X s x)) / rn n
        change |(K / (4 * M ^ 2)) * q1 + (2 * K) * q2 + q3| ≤ C_dom
        have ht1 := abs_add_le ((K / (4 * M ^ 2)) * q1 + (2 * K) * q2) q3
        have ht2 := abs_add_le ((K / (4 * M ^ 2)) * q1) ((2 * K) * q2)
        rw [abs_mul, abs_mul, show |2 * K| = 2 * |K| by rw [abs_mul, abs_of_pos two_pos]] at ht2
        have hm1 : |K / (4 * M ^ 2)| * |q1| ≤ |K / (4 * M ^ 2)| * max B_dom 0 :=
          mul_le_mul_of_nonneg_left hB2 (abs_nonneg _)
        have hm2 : 2 * |K| * |q2| ≤ 2 * |K| * max B_dom 0 :=
          mul_le_mul_of_nonneg_left hB1 (by positivity)
        have hm3 : |q3| ≤ (ε⁻¹ + |1 - γ|) * max B_dom 0 := hd_lip
        dsimp [C_dom]; linarith
      · have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hu.2⟩
        have hdG : HasDerivAt (fun r ↦ G r s)
            ((K / (4 * M ^ 2)) * deriv^[2] (h s) x + 2 * K * h s x +
              deriv (drift ε δ γ) (X s x) * h s x) 0 := by
          dsimp [G]
          have hd_b : HasDerivAt (fun r ↦ drift ε δ γ (X_pert r s x))
              (deriv (drift ε δ γ) (X s x) * h s x) 0 := by
            have h1 : HasDerivAt (drift ε δ γ) (deriv (drift ε δ γ) (X s x)) (X_pert 0 s x) := by
              rw [congr_fun (congr_fun hX0 s) x, deriv_drift_eq hε.ne' hδ]
              exact hasDerivAt_drift (γ := γ) hε.ne' hδ (X s x)
            exact h1.comp 0 (hderiv_X s hs_Icc x)
          exact (((hderiv_lap s hs_Icc x).const_mul (K / (4 * M ^ 2))).add
            ((hderiv_X s hs_Icc x).const_mul (2 * K))).add hd_b
        have hsl := hdG.tendsto_slope_zero.comp hrn_tend
        refine hsl.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [zero_add, smul_eq_mul, div_eq_inv_mul]
    have hlhs_lim : Tendsto (fun n : ℕ ↦
        (X_pert (1 / ((n : ℝ) + 1)) u x - X u x) / (1 / ((n : ℝ) + 1))) atTop (𝓝 (h u x)) := by
      have hrn_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat
          (Eventually.of_forall fun n ↦ ne_of_gt (by positivity))
      refine ((hderiv_X u hu x).tendsto_slope_zero.comp hrn_tend).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [zero_add, congr_fun (congr_fun hX0 u) x, smul_eq_mul]
      ring
    have hrhs_lim := (hlim_int.add
      (tendsto_const_nhds (x := ∫ s in (0 : ℝ)..u, k s x))).congr fun (n : ℕ) ↦
      (hdiff_r (1 / ((n : ℝ) + 1)) (ne_of_gt (by positivity))).symm
    have heq := tendsto_nhds_unique hlhs_lim hrhs_lim
    have hc_base : Continuous fun s : ℝ ↦
        (K / (4 * M ^ 2)) * deriv^[2] (h s) x + 2 * K * h s x +
          deriv (drift ε δ γ) (X s x) * h s x := by
      have hc := (hcont_rhs x).sub (hk_cont x)
      refine hc.congr fun s ↦ ?_
      dsimp; ring
    rw [heq, ← intervalIntegral.integral_of_le hu.1,
      ← intervalIntegral.integral_add (hc_base.intervalIntegrable 0 u)
        ((hk_cont x).intervalIntegrable 0 u)]
  have hftc := intervalIntegral.integral_hasDerivAt_right
    ((hcont_rhs x).intervalIntegrable 0 t)
    ((hcont_rhs x).stronglyMeasurableAtFilter _ _)
    (hcont_rhs x).continuousAt
  have hev : (fun u ↦ h u x) =ᶠ[𝓝 t] fun u ↦ ∫ s in (0 : ℝ)..u,
      ((K / (4 * M ^ 2)) * deriv^[2] (h s) x + 2 * K * h s x +
        deriv (drift ε δ γ) (X s x) * h s x + k s x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hint_eq u (Ioo_subset_Icc_self hu)
  rw [← deriv_drift_eq hε.ne' hδ (X t x)]
  exact hftc.congr_of_eventuallyEq hev

private lemma factorial_mul_pow_le_factorial (n k : ℕ) :
    n.factorial * (n + 1) ^ k ≤ (n + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ,
      Nat.mul_comm (n + k + 1) _]
    exact Nat.mul_le_mul ih (by omega)

private lemma abs_iterate_deriv_le_of_vanish {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (h0 : ∀ j : ℕ, deriv^[j] ψ (1 / 8) = 0) :
    ∀ (n j : ℕ) {M : ℝ}, 0 ≤ M →
      (∀ y ∈ Icc (1 / 8 : ℝ) (1 / 2), |deriv^[j + n] ψ y| ≤ M) →
      ∀ x ∈ Icc (1 / 8 : ℝ) (1 / 2),
        |deriv^[j] ψ x| ≤ M * (x - 1 / 8) ^ n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro j M _ hbd x hx
    simpa using hbd x hx
  | succ n ih =>
    intro j M hM hbd x hx
    have hstep : ∀ y ∈ Icc (1 / 8 : ℝ) (1 / 2),
        |deriv^[j + 1] ψ y| ≤ M * (y - 1 / 8) ^ n / (n.factorial : ℝ) :=
      ih (j + 1) hM (by simpa [Nat.add_right_comm, Nat.add_assoc] using hbd)
    have hcd_j : ContDiff ℝ (⊤ : ℕ∞) (deriv^[j] ψ) := contDiff_iterate_deriv hψ j
    have hcd_j1 : ContDiff ℝ (⊤ : ℕ∞) (deriv^[j + 1] ψ) := contDiff_iterate_deriv hψ (j + 1)
    have hftc : deriv^[j] ψ x = ∫ y in (1 / 8 : ℝ)..x, deriv^[j + 1] ψ y := by
      have hd : ∀ y ∈ uIcc (1 / 8 : ℝ) x,
          HasDerivAt (deriv^[j] ψ) (deriv^[j + 1] ψ y) y := fun y _ ↦ by
        rw [Function.iterate_succ_apply']
        exact ((contDiff_infty_iff_deriv.mp hcd_j).1 y).hasDerivAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcd_j1.continuous.intervalIntegrable (1 / 8) x), h0 j, sub_zero]
    have hprim : ∫ y in (1 / 8 : ℝ)..x, M * (y - 1 / 8) ^ n / (n.factorial : ℝ) =
        M * (x - 1 / 8) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hd : ∀ y ∈ uIcc (1 / 8 : ℝ) x,
          HasDerivAt (fun z : ℝ ↦ M * (z - 1 / 8) ^ (n + 1) / ((n + 1).factorial : ℝ))
            (M * (y - 1 / 8) ^ n / (n.factorial : ℝ)) y := fun y _ ↦ by
        have hsub : HasDerivAt (fun z : ℝ ↦ z - (1 / 8 : ℝ)) 1 y :=
          (hasDerivAt_id y).sub_const (1 / 8)
        refine (((hsub.pow (n + 1)).const_mul M).div_const
          ((n + 1).factorial : ℝ)).congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos n)).ne', hn1.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable (1 / 8) x)]
      simp
    rw [hftc, ← hprim]
    calc |∫ y in (1 / 8 : ℝ)..x, deriv^[j + 1] ψ y|
        ≤ ∫ y in (1 / 8 : ℝ)..x, |deriv^[j + 1] ψ y| :=
          intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ ∫ y in (1 / 8 : ℝ)..x, M * (y - 1 / 8) ^ n / (n.factorial : ℝ) :=
          intervalIntegral.integral_mono_on hx.1
            (hcd_j1.continuous.abs.intervalIntegrable (1 / 8) x)
            ((by fun_prop : Continuous _).intervalIntegrable (1 / 8) x)
            fun y hy ↦ hstep y ⟨hy.1, hy.2.trans hx.2⟩

/-- **Nonlinear Cameron–Martin Obstruction (`\label{thm:4.3}`, `tex:858, 1102`)**:
for every `0 < ε < 1`, `0 < δ`, `γ : ℝ`, and `0 < ρ`, there exists `u ∈ C_c^∞((0, 1))` such that
`x ↦ b'(u(x)) sin(π x)` does **not** belong to `\mathcal{H}_ρ` (`InCameronMartinSpace ρ`), because
elements of `\mathcal{H}_ρ` (`0 < ρ`) are real-analytic while `b'(u(x)) - b'(0)` is non-identically
zero and compactly supported on `[1/4, 3/4]`. -/
theorem not_inCameronMartinSpace_drift_deriv_mul_mode {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (u : ℝ → ℝ) (hu : IsCompactlySupportedSmooth01 u),
      ¬ InCameronMartinSpace ρ
        (toStateSpaceOfCont (fun x ↦ deriv (drift ε δ γ) (u x) * Real.sin (π * x))
          (((contDiff_drift (n := 1) hε.ne' hδ).continuous_deriv le_rfl).comp
            hu.contDiff.continuous |>.mul (by fun_prop))) := by
  let u1 : ℝ → ℝ := fun x ↦ jTildeDelta (1 / 4) (x - 1 / 2)
  have hu1_cd : ContDiff ℝ (⊤ : ℕ∞) u1 :=
    (contDiff_jTildeDelta (n := ⊤) (1 / 4)).comp (contDiff_id.sub contDiff_const)
  have hu1_half_pos : 0 < u1 (1 / 2) := by
    dsimp [u1]; rw [sub_self]
    have hj0 : 0 < jBump (0 / (1 / 4 : ℝ)) := by rw [jBump_eq_exp (by norm_num)]; positivity
    simpa [jTildeDelta_apply, jTilde_apply] using
      mul_pos (by norm_num : (0 : ℝ) < (1 / 4 : ℝ)⁻¹) (mul_pos jHat_pos hj0)
  let u : ℝ → ℝ := fun x ↦ ((1 + δ) / u1 (1 / 2)) * u1 x
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_const.mul hu1_cd
  have hu_zero_out : ∀ x : ℝ, x ∉ Icc (1 / 4 : ℝ) (3 / 4) → u x = 0 := fun x hx ↦ by
    have h0 : u1 x = 0 := by
      dsimp [u1]
      refine jTildeDelta_eq_zero_of_le_abs (by norm_num : (0 : ℝ) < 1 / 4) ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    simp [u, h0]
  have hu_supp : IsCompactlySupportedSmooth01 u := by
    refine ⟨hu_cd, Subset.trans (closure_minimal (fun x hx ↦ ?_) isClosed_Icc)
      (Icc_subset_Ioo (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (3 / 4 : ℝ) < 1))⟩
    by_contra hnot
    exact Function.mem_support.mp hx (hu_zero_out x hnot)
  refine ⟨u, hu_supp, fun hCM ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ deriv (drift ε δ γ) (u x) * Real.sin (π * x)
  have hg_cont : Continuous g :=
    (((contDiff_drift (n := 1) hε.ne' hδ).continuous_deriv le_rfl).comp
      hu_supp.contDiff.continuous).mul (by fun_prop)
  let c0 : ℝ := deriv (drift ε δ γ) 0
  let s0 : ℝ → ℝ := fun x ↦ c0 * Real.sin (π * x)
  have hs0_cont : Continuous s0 := by unfold s0; fun_prop
  have hs0_eq : toStateSpaceOfCont s0 hs0_cont = (c0 / Real.sqrt 2) • sineBasis 0 := by
    apply sineBasis.repr.injective; ext k
    rw [repr_toStateSpaceOfCont hs0_cont k, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      sineBasis.repr_self, lp.single_apply]
    have hfn : (fun x : ℝ ↦ TauCeti.PDE.dirichletSineMode k x * s0 x) =
        fun x ↦ c0 * (TauCeti.PDE.dirichletSineMode k x * TauCeti.PDE.dirichletSineMode 0 x) := by
      ext x; simp only [s0, TauCeti.PDE.dirichletSineMode_apply, Nat.cast_zero, zero_add, one_mul]
      ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_dirichletSineMode_mul k 0]
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, Pi.single_eq_same, mul_one]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']
      rw [Real.sq_sqrt zero_le_two]; ring
    · simp [hk0]
  have hs0_CM : InCameronMartinSpace ρ (toStateSpaceOfCont s0 hs0_cont) := by
    rw [hs0_eq]
    refine inCameronMartinSpace_smul _ ?_
    rw [inCameronMartinSpace_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun h ↦ hk (Finset.mem_singleton.mpr h)
    rw [sineBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne hk0,
      zero_pow two_ne_zero, mul_zero]
  let g0 : ℝ → ℝ := fun x ↦ g x - s0 x
  have hg0_cont : Continuous g0 := hg_cont.sub hs0_cont
  let D : StateSpace := toStateSpaceOfCont g0 hg0_cont
  have hD_eq : D = toStateSpaceOfCont g hg_cont - toStateSpaceOfCont s0 hs0_cont := by
    apply Lp.ext
    filter_upwards [coeFn_toStateSpaceOfCont hg0_cont,
      Lp.coeFn_sub (toStateSpaceOfCont g hg_cont) (toStateSpaceOfCont s0 hs0_cont),
      coeFn_toStateSpaceOfCont hg_cont, coeFn_toStateSpaceOfCont hs0_cont] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
  have hD_CM : InCameronMartinSpace ρ D := by
    rw [hD_eq, sub_eq_add_neg, ← neg_one_smul ℝ (toStateSpaceOfCont s0 hs0_cont)]
    exact inCameronMartinSpace_add hCM (inCameronMartinSpace_smul (-1) hs0_CM)
  have hD_sm : IsSmoothDirichletState D := isSmoothDirichletState_of_inCameronMartinSpace hρ hD_CM
  obtain ⟨hψ_cd, hψ_iter⟩ := contDiff_and_iterate_deriv_sineSeriesEval hD_sm
  let ψ : ℝ → ℝ := sineSeriesEval D
  have hψ_eq_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, ψ x = g0 x := by
    have hae : ψ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g0 :=
      (sineSeriesEval_ae_eq (hD_sm 1)).trans (coeFn_toStateSpaceOfCont hg0_cont)
    intro x hx
    by_contra hne
    let U_open : Set ℝ := {y | ψ y ≠ g0 y} ∩ Ioo (0 : ℝ) 1
    have hU_open : IsOpen U_open :=
      (isOpen_ne_fun hψ_cd.continuous hg0_cont).inter isOpen_Ioo
    have hU_nonempty : U_open.Nonempty := ⟨x, hne, hx⟩
    have hU_pos : 0 < volume.restrict (Ioo (0 : ℝ) 1) U_open := by
      rw [Measure.restrict_apply hU_open.measurableSet,
        inter_eq_left.mpr inter_subset_right]
      exact hU_open.measure_pos volume hU_nonempty
    have hU_zero : volume.restrict (Ioo (0 : ℝ) 1) U_open = 0 :=
      measure_mono_null (fun y hy ↦ hy.1) (ae_iff.mp hae)
    exact hU_pos.ne' hU_zero
  have hψ_zero_left : ∀ x ∈ Ioo (0 : ℝ) (1 / 4), ψ x = 0 := fun x hx ↦ by
    rw [hψ_eq_Ioo x ⟨hx.1, hx.2.trans (by norm_num)⟩]
    have hu0 : u x = 0 := hu_zero_out x fun hm ↦ hx.2.not_ge hm.1
    simp [g0, g, s0, c0, hu0]
  have hvanish_all : ∀ j : ℕ, ∀ x ∈ Ioo (0 : ℝ) (1 / 4), deriv^[j] ψ x = 0 := by
    intro j
    induction j with
    | zero => exact hψ_zero_left
    | succ j ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      have hev : deriv^[j] ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact ih y hy
      exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  have hψ_half_ne : ψ (1 / 2) ≠ 0 := by
    rw [hψ_eq_Ioo (1 / 2) ⟨by norm_num, by norm_num⟩]
    have hu_half : u (1 / 2) = 1 + δ := by
      dsimp [u]; exact div_mul_cancel₀ _ hu1_half_pos.ne'
    have hsin_half : Real.sin (π * (1 / 2)) = 1 := by
      rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
    dsimp [g0, g, s0, c0]
    rw [hu_half, hsin_half, mul_one, mul_one,
      deriv_drift_eq hε.ne' hδ (1 + δ), deriv_drift_eq hε.ne' hδ 0]
    have hd_1 : deriv (uPotential ε δ) (1 + δ) = -ε⁻¹ := by
      rw [deriv_uPotential_eq hε.ne' hδ (1 + δ)]
      have hint0 : ∫ z in (-1 : ℝ)..1, jTildeDelta δ (1 + δ - z) = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
        refine jTildeDelta_eq_zero_of_le_abs hδ ?_
        exact le_trans (by linarith [hz.2]) (le_abs_self _)
      rw [hint0, mul_zero, add_zero]
    have hd_0 : -ε⁻¹ < deriv (uPotential ε δ) 0 := by
      rw [deriv_uPotential_eq hε.ne' hδ 0]
      have hcoeff : 0 < ε⁻¹ - ε := sub_pos.mpr <| hε1.trans ((one_lt_inv₀ hε).mpr hε1)
      have hint_pos : 0 < ∫ z in (-1 : ℝ)..1, jTildeDelta δ (0 - z) := by
        refine intervalIntegral.integral_pos (by norm_num)
          ((contDiff_jTildeDelta (n := 1) δ).continuous.comp
            (continuous_const.sub continuous_id)).continuousOn
          (fun z _ ↦ jTildeDelta_nonneg hδ.le _)
          ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [sub_zero]
        have hj0 : 0 < jBump (0 / δ) := by rw [jBump_eq_exp (by norm_num)]; positivity
        simpa [jTildeDelta_apply, jTilde_apply] using
          mul_pos (inv_pos.mpr hδ) (mul_pos jHat_pos hj0)
      linarith [mul_pos hcoeff hint_pos]
    linarith
  let C_D : ℝ := (1 / 2) * (∑' k : ℕ, Real.exp (-dirichletEig k * ρ)) +
    (1 / 2) * cameronMartinNormSq ρ D
  have hCD_nn : 0 ≤ C_D := add_nonneg
    (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
    (mul_nonneg (by positivity) (by
      rw [cameronMartinNormSq_def]
      exact tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  have hderiv_even_bd : ∀ (r : ℕ) (y : ℝ),
      |deriv^[2 * r] ψ y| ≤ Real.sqrt 2 * C_D * (r.factorial : ℝ) / (ρ / 2) ^ r := fun r y ↦ by
    rw [hψ_iter (2 * r) y]
    have hs_exp := summable_exp_neg_dirichletEig hρ
    have hs_cm := (inCameronMartinSpace_iff ρ D).mp hD_CM
    have hs_dom : Summable fun k : ℕ ↦
        (1 / 2) * Real.exp (-dirichletEig k * ρ) +
          (1 / 2) * (Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr D k) ^ 2) :=
      (hs_exp.mul_left (1 / 2)).add (hs_cm.mul_left (1 / 2))
    have hterm_le : ∀ k : ℕ, ‖sineBasis.repr D k * sineModeIterDeriv (2 * r) k y‖ ≤
        (Real.sqrt 2 * (r.factorial : ℝ) / (ρ / 2) ^ r) *
          ((1 / 2) * Real.exp (-dirichletEig k * ρ) +
            (1 / 2) * (Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr D k) ^ 2)) := fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hm_le : |sineModeIterDeriv (2 * r) k y| ≤ Real.sqrt 2 * (dirichletEig k) ^ r := by
        have h1 := abs_sineModeIterDeriv_le (2 * r) k y
        rwa [pow_mul, ← dirichletEig_apply] at h1
      have hpow_le : (dirichletEig k) ^ r ≤
          ((r.factorial : ℝ) / (ρ / 2) ^ r) * Real.exp (dirichletEig k * (ρ / 2)) := by
        have hu := pow_le_factorial_mul_exp
          (mul_nonneg (dirichletEig_nonneg k) (by positivity : 0 ≤ ρ / 2)) r
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by positivity : 0 < ρ / 2) r),
          ← mul_pow]
        exact hu
      have hamgm : Real.exp (dirichletEig k * (ρ / 2)) * |sineBasis.repr D k| ≤
          (1 / 2) * Real.exp (-dirichletEig k * ρ) +
            (1 / 2) * (Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr D k) ^ 2) := by
        have hsq := sq_nonneg (Real.exp (-dirichletEig k * (ρ / 2)) -
          Real.exp (dirichletEig k * ρ) * |sineBasis.repr D k|)
        have hp1 : (Real.exp (-dirichletEig k * (ρ / 2))) ^ 2 = Real.exp (-dirichletEig k * ρ) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hp2 : (Real.exp (dirichletEig k * ρ) * |sineBasis.repr D k|) ^ 2 =
            Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr D k) ^ 2 := by
          rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; ring
        have hprod : Real.exp (-dirichletEig k * (ρ / 2)) *
            (Real.exp (dirichletEig k * ρ) * |sineBasis.repr D k|) =
            Real.exp (dirichletEig k * (ρ / 2)) * |sineBasis.repr D k| := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        nlinarith
      calc |sineBasis.repr D k| * |sineModeIterDeriv (2 * r) k y|
          ≤ |sineBasis.repr D k| * (Real.sqrt 2 * (dirichletEig k) ^ r) :=
            mul_le_mul_of_nonneg_left hm_le (abs_nonneg _)
        _ ≤ |sineBasis.repr D k| * (Real.sqrt 2 *
              (((r.factorial : ℝ) / (ρ / 2) ^ r) * Real.exp (dirichletEig k * (ρ / 2)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg 2)) (abs_nonneg _)
        _ = (Real.sqrt 2 * (r.factorial : ℝ) / (ρ / 2) ^ r) *
              (Real.exp (dirichletEig k * (ρ / 2)) * |sineBasis.repr D k|) := by ring
        _ ≤ (Real.sqrt 2 * (r.factorial : ℝ) / (ρ / 2) ^ r) *
              ((1 / 2) * Real.exp (-dirichletEig k * ρ) +
                (1 / 2) * (Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr D k) ^ 2)) :=
            mul_le_mul_of_nonneg_left hamgm (by positivity)
    have hs_ser : Summable fun k : ℕ ↦ sineBasis.repr D k * sineModeIterDeriv (2 * r) k y :=
      Summable.of_norm_bounded (hs_dom.mul_left _) hterm_le
    rw [← Real.norm_eq_abs]
    calc ‖∑' k : ℕ, sineBasis.repr D k * sineModeIterDeriv (2 * r) k y‖
        ≤ ∑' k : ℕ, ‖sineBasis.repr D k * sineModeIterDeriv (2 * r) k y‖ :=
          norm_tsum_le_tsum_norm hs_ser.norm
      _ ≤ ∑' k : ℕ, (Real.sqrt 2 * (r.factorial : ℝ) / (ρ / 2) ^ r) *
            ((1 / 2) * Real.exp (-dirichletEig k * ρ) +
              (1 / 2) * (Real.exp (2 * dirichletEig k * ρ) * (sineBasis.repr D k) ^ 2)) :=
          hs_ser.norm.tsum_le_tsum hterm_le (hs_dom.mul_left _)
      _ = Real.sqrt 2 * C_D * (r.factorial : ℝ) / (ρ / 2) ^ r := by
          rw [tsum_mul_left, (hs_exp.mul_left (1 / 2)).tsum_add (hs_cm.mul_left (1 / 2)),
            tsum_mul_left, tsum_mul_left, ← cameronMartinNormSq_def]
          dsimp [C_D]; ring
  have habs_pos : 0 < |ψ (1 / 2)| := abs_pos.mpr hψ_half_ne
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt
    ((Real.sqrt 2 * C_D / |ψ (1 / 2)| + 2) / (ρ / 2))
  let r : ℕ := R_nat + 1
  have hr_pos : 1 ≤ r := Nat.le_add_left 1 R_nat
  have hbase_gt : Real.sqrt 2 * C_D / |ψ (1 / 2)| + 2 < ((r + 1 : ℕ) : ℝ) * (ρ / 2) := by
    have h1 : (R_nat : ℝ) < ((r + 1 : ℕ) : ℝ) := by dsimp [r]; push_cast; linarith
    have h2 := mul_lt_mul_of_pos_right (hR_nat.trans h1) (by positivity : 0 < ρ / 2)
    rwa [div_mul_cancel₀ _ (by positivity : ρ / 2 ≠ 0)] at h2
  have hbase_ge2 : 2 ≤ ((r + 1 : ℕ) : ℝ) * (ρ / 2) := by
    have hq_nn : 0 ≤ Real.sqrt 2 * C_D / |ψ (1 / 2)| :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hCD_nn) habs_pos.le
    linarith
  have hvan_8 : ∀ j : ℕ, deriv^[j] ψ (1 / 8) = 0 := fun j ↦
    hvanish_all j (1 / 8) ⟨by norm_num, by norm_num⟩
  have htaylor := abs_iterate_deriv_le_of_vanish hψ_cd hvan_8 (2 * r) 0
    (by positivity : 0 ≤ Real.sqrt 2 * C_D * (r.factorial : ℝ) / (ρ / 2) ^ r)
    (fun y _ ↦ by simpa using hderiv_even_bd r y)
    (1 / 2) ⟨by norm_num, le_rfl⟩
  simp only [Function.iterate_zero, id_eq] at htaylor
  have h38 : ((1 / 2 : ℝ) - 1 / 8) ^ (2 * r) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hfac : (r.factorial : ℝ) * ((r + 1 : ℕ) : ℝ) ^ r ≤ ((2 * r).factorial : ℝ) := by
    have hnat := factorial_mul_pow_le_factorial r r
    rw [← two_mul] at hnat
    exact_mod_cast hnat
  have hpow_ge : ((r + 1 : ℕ) : ℝ) * (ρ / 2) ≤ (((r + 1 : ℕ) : ℝ) * (ρ / 2)) ^ r := by
    have hb1 : 1 ≤ ((r + 1 : ℕ) : ℝ) * (ρ / 2) := by linarith
    simpa using pow_le_pow_right₀ hb1 hr_pos
  have hub : |ψ (1 / 2)| ≤ Real.sqrt 2 * C_D / (((r + 1 : ℕ) : ℝ) * (ρ / 2)) ^ r := by
    calc |ψ (1 / 2)|
        ≤ (Real.sqrt 2 * C_D * (r.factorial : ℝ) / (ρ / 2) ^ r) *
            ((1 / 2 : ℝ) - 1 / 8) ^ (2 * r) / ((2 * r).factorial : ℝ) := htaylor
      _ ≤ (Real.sqrt 2 * C_D * (r.factorial : ℝ) / (ρ / 2) ^ r) * 1 /
            ((2 * r).factorial : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h38 (by positivity)) (by positivity)
      _ = Real.sqrt 2 * C_D * (r.factorial : ℝ) /
            ((ρ / 2) ^ r * ((2 * r).factorial : ℝ)) := by ring
      _ ≤ Real.sqrt 2 * C_D * (r.factorial : ℝ) /
            ((ρ / 2) ^ r * ((r.factorial : ℝ) * ((r + 1 : ℕ) : ℝ) ^ r)) := by
          refine div_le_div_of_nonneg_left (by positivity)
            (mul_pos (pow_pos (by positivity) r)
              (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)) (by positivity)))
            (mul_le_mul_of_nonneg_left hfac (by positivity))
      _ = Real.sqrt 2 * C_D / (((r + 1 : ℕ) : ℝ) * (ρ / 2)) ^ r := by
          rw [mul_pow (a := ((r + 1 : ℕ) : ℝ)) (b := ρ / 2)]
          have hrf : (r.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos r)).ne'
          field_simp [hrf]
  have hub2 : |ψ (1 / 2)| ≤ Real.sqrt 2 * C_D / (((r + 1 : ℕ) : ℝ) * (ρ / 2)) :=
    hub.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hpow_ge)
  have hlt : Real.sqrt 2 * C_D / (((r + 1 : ℕ) : ℝ) * (ρ / 2)) < |ψ (1 / 2)| := by
    rw [div_lt_iff₀ (by linarith)]
    have hmul := mul_lt_mul_of_pos_right hbase_gt habs_pos
    rw [add_mul, div_mul_cancel₀ _ habs_pos.ne'] at hmul
    linarith [habs_pos, mul_comm (((r + 1 : ℕ) : ℝ) * (ρ / 2)) |ψ (1 / 2)|]
  linarith

end

end Papers.arxiv_2510_01950
