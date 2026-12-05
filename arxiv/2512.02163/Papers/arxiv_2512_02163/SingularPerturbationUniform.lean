module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Bao, Jorge Cortes, Sonia Martinez,
   "Distributed Time-Varying Coverage Control via Singular Perturbations", arXiv:2512.02163,
   https://arxiv.org/abs/2512.02163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02163.ContinuousControl
public import PaperLib.Analysis.ODE.SingularPerturbation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Neumann-Series Approximation `TVD-D_k` and Uniform $O(\epsilon)$ Convergence of `TVD-SP_ε`

Formalization of the distributed Neumann-series approximation `TVD-D_k` and the main singular
perturbation well-posedness and uniform $O(\epsilon)$ tracking theorems (Section II
Theorem `th:Tikhonov` and Section IV Theorem `th: main result`) of Brandon Bao, Jorge Cortés,
and Sonia Martínez, *Distributed Time-Varying Coverage Control via Singular Perturbations*
(`arXiv:2512.02163`).

## Main declarations

* `Papers.arxiv_2512_02163.tvdDField`, `Papers.arxiv_2512_02163.one_sub_mul_neumannSum`,
  `Papers.arxiv_2512_02163.tvdDField_residual_eq`,
  `Papers.arxiv_2512_02163.tvdDField_sub_tvdCField`,
  `Papers.arxiv_2512_02163.tvdDField_sub_tvdCField_norm_le`,
  `Papers.arxiv_2512_02163.tvdDField_tendsto_tvdCField`: the $k$-hop Neumann-series
  approximation `TVD-D_k`, its exact $(k + 1)$-st power residual and error identities relative to
  `TVD-C`, operator-norm error bound, and geometric convergence as $k \to \infty$.
* `Papers.arxiv_2512_02163.tvdSPField`,
  `Papers.arxiv_2512_02163.existsUnique_tvdSPGlobalODE`,
  `Papers.arxiv_2512_02163.existsUnique_tvdSPSolution`,
  `Papers.arxiv_2512_02163.existsUnique_tvdSPSolution_of_locallyLipschitz`: global existence and
  uniqueness on `[0, ∞)` of solutions to the coupled two-timescale `TVD-SP_ε` ODE on
  `WithLp 2 (JointState d n × JointState d n)` for every `ε > 0`, under global or local
  Lipschitz hypotheses with linear growth.
* `Papers.arxiv_2512_02163.leastSquaresGrad_eq_transpose_mul_self_sub`,
  `Papers.arxiv_2512_02163.tvdSP_uniform_approx_of_ode`,
  `Papers.arxiv_2512_02163.tvdSP_uniform_approx_tvdC`,
  `Papers.arxiv_2512_02163.tvdSP_uniform_approx_tvdC_of_hasFDerivAt`,
  `Papers.arxiv_2512_02163.tvdSP_uniform_approx_of_jacobian_lt_one`: normal-equations error
  factorization, uniform $O(\epsilon)$ position tracking on `[0, ∞)`, boundary-layer exponential
  plus $O(\epsilon)$ quasi-steady-state control tracking on `[0, ∞)`, and uniform $O(\epsilon)$
  control tracking on `[t_b, ∞)` for every `t_b > 0`.

## Source correspondence

* `arxiv.tex`:
  - Section IV (lines 464–473): `tvdDField`, `one_sub_mul_neumannSum`, `tvdDField_residual_eq`,
    `tvdDField_sub_tvdCField`, `tvdDField_sub_tvdCField_norm_le`, `tvdDField_tendsto_tvdCField`.
  - Theorem `th:Tikhonov` (lines 345–370) and Theorem `th: main result` (lines 512–581):
    `tvdSPField`, `existsUnique_tvdSPGlobalODE`, `existsUnique_tvdSPSolution`,
    `existsUnique_tvdSPSolution_of_locallyLipschitz`,
    `leastSquaresGrad_eq_transpose_mul_self_sub`, `tvdSP_uniform_approx_of_ode`,
    `tvdSP_uniform_approx_tvdC`, `tvdSP_uniform_approx_tvdC_of_hasFDerivAt`,
    `tvdSP_uniform_approx_of_jacobian_lt_one`.

## Formalization notes

Eq. `(14)` / Theorem `th: main result` (`tvdSP_uniform_approx_tvdC`,
`tvdSP_uniform_approx_tvdC_of_hasFDerivAt`, and `tvdSP_uniform_approx_of_jacobian_lt_one`) uses
the coverage-error contraction $\Phi(p, t) = p - c(p, t)$ (rather than assuming `tvdCField` itself
is monotone in `p`). See `SingularPerturbationCounterexamples` for counterexamples to the
unaugmented statement.
-/

public section

open Filter Matrix MeasureTheory Metric Real Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2512_02163

section NeumannApproximation

variable {d n : ℕ}

/-- Distributed $k$-hop Neumann-series approximation `TVD-D_k` to the centralized `TVD-C` control
law, replacing $(I - J_p(p, t))^{-1}$ by the truncated Neumann sum
$\sum_{m=0}^{k} J_p(p, t)^m$ (Section IV, lines 464–473). -/
@[expose] noncomputable def tvdDField (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ) (k : ℕ)
    (t : ℝ) (p : JointState d n) : JointState d n :=
  (∑ m ∈ Finset.range (k + 1), (Jp p t) ^ m).toEuclideanLin (-κ • (p - c p t) + Jt p t)

/-- Defining equality for `tvdDField`. -/
theorem tvdDField_def (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ) (k : ℕ) :
    tvdDField c Jp Jt κ k = fun t p ↦
      (∑ m ∈ Finset.range (k + 1), (Jp p t) ^ m).toEuclideanLin (-κ • (p - c p t) + Jt p t) :=
  rfl

/-- Pointwise evaluation formula for `tvdDField`. -/
@[simp, grind =]
theorem tvdDField_apply (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ) (k : ℕ)
    (t : ℝ) (p : JointState d n) :
    tvdDField c Jp Jt κ k t p =
      (∑ m ∈ Finset.range (k + 1), (Jp p t) ^ m).toEuclideanLin (-κ • (p - c p t) + Jt p t) :=
  rfl

private lemma mul_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun m ℝ).toBasis), LinearMap.comp_apply]

private lemma one_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) :
    (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma sub_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, map_sub, LinearMap.sub_apply]

private lemma neg_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    (-A).toEuclideanLin x = -(A.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, map_neg, LinearMap.neg_apply]

/-- Telescoping matrix identity $(I - J) \sum_{m=0}^{k} J^m = I - J^{k+1}$ for the $k$-th
Neumann partial sum. -/
theorem one_sub_mul_neumannSum (J : JointMatrix d n) (k : ℕ) :
    (1 - J) * (∑ m ∈ Finset.range (k + 1), J ^ m) = 1 - J ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

/-- Residual identity for `TVD-D_k`: applying $I - J_p(p, t)$ to `tvdDField` recovers the
`TVD-C` right-hand side $-\kappa(p - c(p, t)) + J_t(p, t)$ up to the $(k + 1)$-st power remainder
$J_p(p, t)^{k+1}(-\kappa(p - c(p, t)) + J_t(p, t))$ (Section IV, lines 464–473). -/
theorem tvdDField_residual_eq (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ) (k : ℕ)
    (t : ℝ) (p : JointState d n) :
    (1 - Jp p t).toEuclideanLin (tvdDField c Jp Jt κ k t p) =
      (-κ • (p - c p t) + Jt p t) -
        ((Jp p t) ^ (k + 1)).toEuclideanLin (-κ • (p - c p t) + Jt p t) := by
  rw [tvdDField_apply, ← mul_toEuclideanLin_apply, one_sub_mul_neumannSum,
    sub_toEuclideanLin_apply, one_toEuclideanLin_apply]

/-- Exact error identity between `TVD-D_k` and `TVD-C`: whenever $I - J_p(p, t)$ is invertible,
$\mathrm{tvdDField}_k - \mathrm{tvdCField} = -(I - J_p)^{-1} J_p^{k+1} (-\kappa(p - c) + J_t)$. -/
theorem tvdDField_sub_tvdCField (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ) (k : ℕ)
    (t : ℝ) (p : JointState d n) (hM : IsUnit (1 - Jp p t).det) :
    tvdDField c Jp Jt κ k t p - tvdCField c Jp Jt κ t p =
      -(((1 - Jp p t)⁻¹ * (Jp p t) ^ (k + 1)).toEuclideanLin (-κ • (p - c p t) + Jt p t)) := by
  have hmat : (∑ m ∈ Finset.range (k + 1), (Jp p t) ^ m) - (1 - Jp p t)⁻¹ =
      -((1 - Jp p t)⁻¹ * (Jp p t) ^ (k + 1)) := by
    calc (∑ m ∈ Finset.range (k + 1), (Jp p t) ^ m) - (1 - Jp p t)⁻¹
      _ = ((1 - Jp p t)⁻¹ * (1 - Jp p t)) * (∑ m ∈ Finset.range (k + 1), (Jp p t) ^ m) -
            (1 - Jp p t)⁻¹ * 1 := by rw [Matrix.nonsing_inv_mul _ hM, one_mul, mul_one]
      _ = (1 - Jp p t)⁻¹ * ((1 - (Jp p t) ^ (k + 1)) - 1) := by
          rw [Matrix.mul_assoc, mul_sub, one_sub_mul_neumannSum]
      _ = -((1 - Jp p t)⁻¹ * (Jp p t) ^ (k + 1)) := by
          rw [show (1 - (Jp p t) ^ (k + 1)) - 1 = -((Jp p t) ^ (k + 1)) by abel, mul_neg]
  rw [tvdDField_apply, tvdCField_apply, ← sub_toEuclideanLin_apply, hmat, neg_toEuclideanLin_apply]

/-- Quantitative norm error bound for `TVD-D_k` relative to `TVD-C` under operator norm bounds
$\|J_p(p, t)\| \le \rho$ and $\|(I - J_p(p, t))^{-1}\| \le C_{\mathrm{inv}}$. -/
theorem tvdDField_sub_tvdCField_norm_le (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ) (k : ℕ)
    (t : ℝ) (p : JointState d n) (hM : IsUnit (1 - Jp p t).det)
    {ρ Cinv : ℝ} (hρ_nn : 0 ≤ ρ)
    (hJ_op : ∀ v, ‖(Jp p t).toEuclideanLin v‖ ≤ ρ * ‖v‖)
    (hMinv_op : ∀ v, ‖(1 - Jp p t)⁻¹.toEuclideanLin v‖ ≤ Cinv * ‖v‖)
    (hCinv_nn : 0 ≤ Cinv) :
    ‖tvdDField c Jp Jt κ k t p - tvdCField c Jp Jt κ t p‖ ≤
      Cinv * ρ ^ (k + 1) * ‖-κ • (p - c p t) + Jt p t‖ := by
  have hpow : ∀ m : ℕ, ∀ v : JointState d n, ‖((Jp p t) ^ m).toEuclideanLin v‖ ≤ ρ ^ m * ‖v‖ := by
    intro m
    induction m with
    | zero => intro v; rw [pow_zero, one_toEuclideanLin_apply, pow_zero, one_mul]
    | succ m ih =>
      intro v
      rw [pow_succ, mul_toEuclideanLin_apply]
      calc ‖((Jp p t) ^ m).toEuclideanLin ((Jp p t).toEuclideanLin v)‖
        _ ≤ ρ ^ m * ‖(Jp p t).toEuclideanLin v‖ := ih _
        _ ≤ ρ ^ m * (ρ * ‖v‖) := mul_le_mul_of_nonneg_left (hJ_op v) (pow_nonneg hρ_nn m)
        _ = ρ ^ (m + 1) * ‖v‖ := by rw [pow_succ]; ring
  rw [tvdDField_sub_tvdCField c Jp Jt κ k t p hM, norm_neg, mul_toEuclideanLin_apply]
  calc ‖(1 - Jp p t)⁻¹.toEuclideanLin
        (((Jp p t) ^ (k + 1)).toEuclideanLin (-κ • (p - c p t) + Jt p t))‖
    _ ≤ Cinv * ‖((Jp p t) ^ (k + 1)).toEuclideanLin (-κ • (p - c p t) + Jt p t)‖ := hMinv_op _
    _ ≤ Cinv * (ρ ^ (k + 1) * ‖-κ • (p - c p t) + Jt p t‖) :=
        mul_le_mul_of_nonneg_left (hpow (k + 1) _) hCinv_nn
    _ = Cinv * ρ ^ (k + 1) * ‖-κ • (p - c p t) + Jt p t‖ := by ring

/-- Pointwise convergence of the truncated Neumann-series control `TVD-D_k` to `TVD-C` as
$k \to \infty$ whenever $\|J_p(p, t)\| \le \rho < 1$ and $I - J_p(p, t)$ is invertible. -/
theorem tvdDField_tendsto_tvdCField (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ : ℝ)
    (t : ℝ) (p : JointState d n) (hM : IsUnit (1 - Jp p t).det)
    {ρ Cinv : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hJ_op : ∀ v, ‖(Jp p t).toEuclideanLin v‖ ≤ ρ * ‖v‖)
    (hMinv_op : ∀ v, ‖(1 - Jp p t)⁻¹.toEuclideanLin v‖ ≤ Cinv * ‖v‖)
    (hCinv_nn : 0 ≤ Cinv) :
    Tendsto (fun k ↦ tvdDField c Jp Jt κ k t p) atTop (𝓝 (tvdCField c Jp Jt κ t p)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).comp (tendsto_add_atTop_nat 1)
  have hmaj : Tendsto (fun k : ℕ ↦ Cinv * ρ ^ (k + 1) * ‖-κ • (p - c p t) + Jt p t‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (hpow.const_mul Cinv).mul_const ‖-κ • (p - c p t) + Jt p t‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
    (fun _ ↦ norm_nonneg _)
    (fun k ↦ tvdDField_sub_tvdCField_norm_le c Jp Jt κ k t p hM hρ_nn hJ_op hMinv_op hCinv_nn)

end NeumannApproximation

section WellPosedness

variable {d n : ℕ}

/-- Coupled non-autonomous `TVD-SP_ε` vector field
$(p, u) \mapsto (u, -\epsilon^{-1} \nabla F(p, t, u))$ on
`WithLp 2 (JointState d n × JointState d n)` (eq. `(16)`). -/
@[expose] noncomputable def tvdSPField (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ ε : ℝ)
    (t : ℝ) (z : WithLp 2 (JointState d n × JointState d n)) :
    WithLp 2 (JointState d n × JointState d n) :=
  WithLp.toLp 2 ((WithLp.ofLp z).2,
    -(ε⁻¹ • leastSquaresGrad (1 - Jp (WithLp.ofLp z).1 t)
      (-κ • ((WithLp.ofLp z).1 - c (WithLp.ofLp z).1 t) + Jt (WithLp.ofLp z).1 t)
      (WithLp.ofLp z).2))

/-- Defining equality for `tvdSPField`. -/
theorem tvdSPField_def (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ ε : ℝ) :
    tvdSPField c Jp Jt κ ε = fun t z ↦
      WithLp.toLp 2 ((WithLp.ofLp z).2,
        -(ε⁻¹ • leastSquaresGrad (1 - Jp (WithLp.ofLp z).1 t)
          (-κ • ((WithLp.ofLp z).1 - c (WithLp.ofLp z).1 t) + Jt (WithLp.ofLp z).1 t)
          (WithLp.ofLp z).2)) :=
  rfl

/-- Pointwise evaluation formula for `tvdSPField`. -/
@[simp, grind =]
theorem tvdSPField_apply (c : JointState d n → ℝ → JointState d n)
    (Jp : JointState d n → ℝ → JointMatrix d n)
    (Jt : JointState d n → ℝ → JointState d n) (κ ε : ℝ)
    (t : ℝ) (p u : JointState d n) :
    tvdSPField c Jp Jt κ ε t (WithLp.toLp 2 (p, u)) =
      WithLp.toLp 2 (u,
        -(ε⁻¹ • leastSquaresGrad (1 - Jp p t) (-κ • (p - c p t) + Jt p t) u)) :=
  rfl

private lemma withLp_fst_norm_le (z : WithLp 2 (JointState d n × JointState d n)) :
    ‖z.fst‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.snd‖])
    (norm_nonneg _)

private lemma withLp_snd_norm_le (z : WithLp 2 (JointState d n × JointState d n)) :
    ‖z.snd‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.fst‖])
    (norm_nonneg _)

private lemma tvdSPField_continuousOn {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ ε : ℝ}
    (hg_cont : ∀ p u : JointState d n,
      ContinuousOn (fun t ↦
        leastSquaresGrad (1 - Jp p t) (-κ • (p - c p t) + Jt p t) u) (Set.Ici 0))
    (z : WithLp 2 (JointState d n × JointState d n)) :
    ContinuousOn (fun t ↦ tvdSPField c Jp Jt κ ε t z) (Set.Ici 0) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (JointState d n)
    (JointState d n)).symm.continuous.comp_continuousOn
    (continuousOn_const.prodMk (hg_cont _ _ |>.const_smul ε⁻¹ |>.neg))

private lemma tvdSPField_sub_le {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ ε t L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    {z₁ z₂ : WithLp 2 (JointState d n × JointState d n)}
    (hdiff : ‖leastSquaresGrad (1 - Jp z₁.fst t) (-κ • (z₁.fst - c z₁.fst t) + Jt z₁.fst t)
        z₁.snd -
      leastSquaresGrad (1 - Jp z₂.fst t) (-κ • (z₂.fst - c z₂.fst t) + Jt z₂.fst t)
        z₂.snd‖ ≤ L * (‖z₁.fst - z₂.fst‖ + ‖z₁.snd - z₂.snd‖)) :
    ‖tvdSPField c Jp Jt κ ε t z₁ - tvdSPField c Jp Jt κ ε t z₂‖ ≤
      (1 + ε⁻¹ * (2 * L)) * ‖z₁ - z₂‖ := by
  have hfst : ‖z₁.fst - z₂.fst‖ ≤ ‖z₁ - z₂‖ := by
    simpa only [WithLp.sub_fst] using withLp_fst_norm_le (z₁ - z₂)
  have hsnd : ‖z₁.snd - z₂.snd‖ ≤ ‖z₁ - z₂‖ := by
    simpa only [WithLp.sub_snd] using withLp_snd_norm_le (z₁ - z₂)
  let g1 := leastSquaresGrad (1 - Jp z₁.fst t) (-κ • (z₁.fst - c z₁.fst t) + Jt z₁.fst t) z₁.snd
  let g2 := leastSquaresGrad (1 - Jp z₂.fst t) (-κ • (z₂.fst - c z₂.fst t) + Jt z₂.fst t) z₂.snd
  have hsub : ‖tvdSPField c Jp Jt κ ε t z₁ - tvdSPField c Jp Jt κ ε t z₂‖ ≤
      ‖z₁.snd - z₂.snd‖ + ε⁻¹ * ‖g1 - g2‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z₁.snd - z₂.snd‖ ^ 2 + ‖-(ε⁻¹ • g1) - -(ε⁻¹ • g2)‖ ^ 2 ≤ _
    rw [show -(ε⁻¹ • g1) - -(ε⁻¹ • g2) = -(ε⁻¹ • (g1 - g2)) by module,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    nlinarith [norm_nonneg (z₁.snd - z₂.snd), mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg (g1 -
      g2))]
  have h1 : ‖g1 - g2‖ ≤ L * (2 * ‖z₁ - z₂‖) :=
    hdiff.trans (mul_le_mul_of_nonneg_left (by linarith) hL)
  calc ‖tvdSPField c Jp Jt κ ε t z₁ - tvdSPField c Jp Jt κ ε t z₂‖
    _ ≤ ‖z₁ - z₂‖ + ε⁻¹ * (L * (2 * ‖z₁ - z₂‖)) :=
        hsub.trans (add_le_add hsnd (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)))
    _ = (1 + ε⁻¹ * (2 * L)) * ‖z₁ - z₂‖ := by ring

/-- Global existence and uniqueness on `[0, ∞)` for the coupled `TVD-SP_ε` ODE on
`WithLp 2 (JointState d n × JointState d n)` for every `ε > 0` whenever the fast gradient is
continuous in time and Lipschitz in `(p, u)` with a continuous Lipschitz envelope `L` on `[0, ∞)`
(Theorem `th: main result`, lines 536–539). -/
theorem existsUnique_tvdSPGlobalODE {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ ε : ℝ} (hε : 0 < ε) {L : ℝ → ℝ} (hL : ContinuousOn L (Set.Ici 0))
    (hg_cont : ∀ p u : JointState d n,
      ContinuousOn (fun t ↦
        leastSquaresGrad (1 - Jp p t) (-κ • (p - c p t) + Jt p t) u) (Set.Ici 0))
    (hg_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ p₁ p₂ u₁ u₂ : JointState d n,
      ‖leastSquaresGrad (1 - Jp p₁ t) (-κ • (p₁ - c p₁ t) + Jt p₁ t) u₁ -
        leastSquaresGrad (1 - Jp p₂ t) (-κ • (p₂ - c p₂ t) + Jt p₂ t) u₂‖ ≤
        L t * (‖p₁ - p₂‖ + ‖u₁ - u₂‖))
    (p₀ u₀ : JointState d n) :
    ∃ z : ℝ → WithLp 2 (JointState d n × JointState d n),
      ODE.IsGlobalODESolutionIci (tvdSPField c Jp Jt κ ε) (WithLp.toLp 2 (p₀, u₀)) z ∧
      ∀ w : ℝ → WithLp 2 (JointState d n × JointState d n),
        ODE.IsGlobalODESolutionIci (tvdSPField c Jp Jt κ ε) (WithLp.toLp 2 (p₀, u₀)) w →
        Set.EqOn w z (Set.Ici 0) := by
  let L_env : ℝ → ℝ := fun t ↦ 1 + ε⁻¹ * (2 * max (L t) 0)
  have hL_env : ContinuousOn L_env (Set.Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul
      (continuousOn_const.mul (hL.sup continuousOn_const)))
  refine ODE.existsUnique_isGlobalODESolutionIci hL_env (tvdSPField_continuousOn hg_cont)
    (fun t ht z₁ z₂ ↦ tvdSPField_sub_le hε (le_max_right (L t) 0)
      ((hg_lip t ht _ _ _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
    (WithLp.toLp 2 (p₀, u₀))

private lemma isTvdSPSolution_iff_isGlobalODESolutionIci
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ ε : ℝ}
    (p₀ u₀ : JointState d n) (p u : ℝ → JointState d n) :
    IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u ↔
      ODE.IsGlobalODESolutionIci (tvdSPField c Jp Jt κ ε)
        (WithLp.toLp 2 (p₀, u₀)) (fun t ↦ WithLp.toLp 2 (p t, u t)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (JointState d n) (JointState d n)
  constructor
  · intro hsol
    rcases isTvdSPSolution_iff.mp hsol with ⟨hp_cont, hu_cont, hp0, hu0, hd⟩
    refine ⟨e.symm.continuous.comp_continuousOn (hp_cont.prodMk hu_cont),
      by dsimp; rw [hp0, hu0], fun t ht ↦ ?_⟩
    have hpair : HasDerivWithinAt (fun s ↦ (p s, u s))
        (u t, -(ε⁻¹ • leastSquaresGrad (1 - Jp (p t) t)
          (-κ • (p t - c (p t) t) + Jt (p t) t) (u t))) (Set.Ici 0) t :=
      (hd t ht).1.prodMk (hd t ht).2
    simpa [e, Function.comp_def, tvdSPField_apply] using
      e.symm.hasFDerivAt.comp_hasDerivWithinAt t hpair
  · intro hsol
    have hprod := e.continuous.comp_continuousOn hsol.continuousOn
    have hz0 : (p 0, u 0) = (p₀, u₀) := congrArg WithLp.ofLp hsol.apply_zero
    refine isTvdSPSolution_iff.mpr ⟨continuous_fst.comp_continuousOn hprod,
      continuous_snd.comp_continuousOn hprod, congrArg Prod.fst hz0, congrArg Prod.snd hz0,
      fun t ht ↦ ?_⟩
    have hzd := e.hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDerivWithinAt ht)
    rw [tvdSPField_apply] at hzd
    exact ⟨(ContinuousLinearMap.fst ℝ (JointState d n)
        (JointState d n)).hasFDerivAt.comp_hasDerivWithinAt t hzd,
      (ContinuousLinearMap.snd ℝ (JointState d n)
        (JointState d n)).hasFDerivAt.comp_hasDerivWithinAt t hzd⟩

private lemma tvdSP_of_globalODE {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ ε : ℝ} {p₀ u₀ : JointState d n}
    (huni : ∃ z : ℝ → WithLp 2 (JointState d n × JointState d n),
      ODE.IsGlobalODESolutionIci (tvdSPField c Jp Jt κ ε) (WithLp.toLp 2 (p₀, u₀)) z ∧
      ∀ w : ℝ → WithLp 2 (JointState d n × JointState d n),
        ODE.IsGlobalODESolutionIci (tvdSPField c Jp Jt κ ε) (WithLp.toLp 2 (p₀, u₀)) w →
        Set.EqOn w z (Set.Ici 0)) :
    ∃ (p u : ℝ → JointState d n),
      IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u ∧
      ∀ p' u' : ℝ → JointState d n,
        IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p' u' →
        Set.EqOn p' p (Set.Ici 0) ∧ Set.EqOn u' u (Set.Ici 0) := by
  obtain ⟨z, hz_sol, hz_uniq⟩ := huni
  let p : ℝ → JointState d n := fun t ↦ (WithLp.ofLp (z t)).1
  let u : ℝ → JointState d n := fun t ↦ (WithLp.ofLp (z t)).2
  have hz_eq : (fun t ↦ WithLp.toLp 2 (p t, u t)) = z := funext fun _ ↦ rfl
  refine ⟨p, u, (isTvdSPSolution_iff_isGlobalODESolutionIci p₀ u₀ p u).mpr (hz_eq ▸ hz_sol),
    fun p' u' hsol' ↦ ?_⟩
  have hw_eq := hz_uniq (fun t ↦ WithLp.toLp 2 (p' t, u' t))
    ((isTvdSPSolution_iff_isGlobalODESolutionIci p₀ u₀ p' u').mp hsol')
  exact ⟨fun t ht ↦ congrArg (fun v ↦ (WithLp.ofLp v).1) (hw_eq ht),
    fun t ht ↦ congrArg (fun v ↦ (WithLp.ofLp v).2) (hw_eq ht)⟩

/-- Global existence and uniqueness of `TVD-SP_ε` solutions (`IsTvdSPSolution`) on `[0, ∞)`
for every `ε > 0` under continuity in `t`, local Lipschitz regularity of `leastSquaresGrad` on
`[0, T] × closedBall 0 R`, and a continuous linear growth envelope. -/
theorem existsUnique_tvdSPSolution_of_locallyLipschitz
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ ε : ℝ} (hε : 0 < ε)
    (hg_cont : ∀ p u : JointState d n,
      ContinuousOn (fun t ↦
        leastSquaresGrad (1 - Jp p t) (-κ • (p - c p t) + Jt p t) u) (Set.Ici 0))
    (hg_lip : ∀ T ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ p₁ ∈ Metric.closedBall (0 : JointState d n) R,
        ∀ p₂ ∈ Metric.closedBall (0 : JointState d n) R,
        ∀ u₁ ∈ Metric.closedBall (0 : JointState d n) R,
        ∀ u₂ ∈ Metric.closedBall (0 : JointState d n) R,
          ‖leastSquaresGrad (1 - Jp p₁ t) (-κ • (p₁ - c p₁ t) + Jt p₁ t) u₁ -
            leastSquaresGrad (1 - Jp p₂ t) (-κ • (p₂ - c p₂ t) + Jt p₂ t) u₂‖ ≤
            L * (‖p₁ - p₂‖ + ‖u₁ - u₂‖))
    (hg_growth : ∃ a b : ℝ → ℝ,
      ContinuousOn a (Set.Ici 0) ∧ ContinuousOn b (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ a t ∧ 0 ≤ b t) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ p u : JointState d n,
        ‖leastSquaresGrad (1 - Jp p t) (-κ • (p - c p t) + Jt p t) u‖ ≤
          a t * (‖p‖ + ‖u‖) + b t)
    (p₀ u₀ : JointState d n) :
    ∃ (p u : ℝ → JointState d n),
      IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u ∧
      ∀ p' u' : ℝ → JointState d n,
        IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p' u' →
        Set.EqOn p' p (Set.Ici 0) ∧ Set.EqOn u' u (Set.Ici 0) := by
  rcases hg_growth with ⟨a, b, ha_cont, hb_cont, hab_nn, hgrowth⟩
  have hf_lip : ∀ T ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ z₁ ∈ Metric.closedBall (0 : WithLp 2 (JointState d n × JointState d n)) R,
        ∀ z₂ ∈ Metric.closedBall (0 : WithLp 2 (JointState d n × JointState d n)) R,
          ‖tvdSPField c Jp Jt κ ε t z₁ - tvdSPField c Jp Jt κ ε t z₂‖ ≤ L * ‖z₁ - z₂‖ := by
    intro T hT R hR
    obtain ⟨L, hL, hLip⟩ := hg_lip T hT R hR
    have hm : ∀ z ∈ Metric.closedBall (0 : WithLp 2 (JointState d n × JointState d n)) R,
        z.fst ∈ Metric.closedBall (0 : JointState d n) R ∧
        z.snd ∈ Metric.closedBall (0 : JointState d n) R := fun z hz ↦
      ⟨mem_closedBall_zero_iff.mpr ((withLp_fst_norm_le z).trans (mem_closedBall_zero_iff.mp hz)),
       mem_closedBall_zero_iff.mpr ((withLp_snd_norm_le z).trans (mem_closedBall_zero_iff.mp hz))⟩
    exact ⟨1 + ε⁻¹ * (2 * L), by positivity, fun t ht z₁ hz₁ z₂ hz₂ ↦ tvdSPField_sub_le hε hL
      (hLip t ht _ (hm z₁ hz₁).1 _ (hm z₂ hz₂).1 _ (hm z₁ hz₁).2 _ (hm z₂ hz₂).2)⟩
  have hf_growth : ∃ a' b' : ℝ → ℝ,
      ContinuousOn a' (Set.Ici 0) ∧ ContinuousOn b' (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ a' t ∧ 0 ≤ b' t) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ z : WithLp 2 (JointState d n × JointState d n),
        ‖tvdSPField c Jp Jt κ ε t z‖ ≤ a' t * ‖z‖ + b' t := by
    refine ⟨fun t ↦ 1 + 2 * ε⁻¹ * a t, fun t ↦ ε⁻¹ * b t,
      continuousOn_const.add (continuousOn_const.mul ha_cont), continuousOn_const.mul hb_cont,
      fun t ht ↦ ⟨by have := (hab_nn t ht).1; positivity, by have := (hab_nn t ht).2; positivity⟩,
      fun t ht z ↦ ?_⟩
    let g := leastSquaresGrad (1 - Jp z.fst t) (-κ • (z.fst - c z.fst t) + Jt z.fst t) z.snd
    have hsub : ‖tvdSPField c Jp Jt κ ε t z‖ ≤ ‖z.snd‖ + ε⁻¹ * ‖g‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖z.snd‖ ^ 2 + ‖-(ε⁻¹ • g)‖ ^ 2 ≤ _
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      nlinarith [norm_nonneg z.snd, mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg g)]
    have hg1 : ‖g‖ ≤ a t * (2 * ‖z‖) + b t := (hgrowth t ht z.fst z.snd).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (by linarith [withLp_fst_norm_le z, withLp_snd_norm_le z]) (hab_nn t ht).1) le_rfl)
    exact (hsub.trans (add_le_add (withLp_snd_norm_le z)
      (mul_le_mul_of_nonneg_left hg1 (inv_nonneg.mpr hε.le)))).trans_eq (by ring)
  exact tvdSP_of_globalODE (existsUnique_isGlobalODESolutionIci_of_locallyLipschitz
    (tvdSPField_continuousOn hg_cont) hf_lip hf_growth (WithLp.toLp 2 (p₀, u₀)))

end WellPosedness

section UniformSingularPerturbation

variable {d n : ℕ}

/-- Normal-equations error form of the fast gradient: when $M$ is invertible,
$\nabla F(u) = M^\top (M u - r) = (M^\top M)(u - M^{-1} r)$. -/
theorem leastSquaresGrad_eq_transpose_mul_self_sub {M : JointMatrix d n} (hM : IsUnit M.det)
    (r u : JointState d n) :
    leastSquaresGrad M r u = ((Mᵀ * M).toEuclideanLin (u - M⁻¹.toEuclideanLin r)) := by
  rw [leastSquaresGrad_eq_transpose_mul_sub, mul_toEuclideanLin_apply Mᵀ M]
  congr 1
  rw [map_sub, ← mul_toEuclideanLin_apply M M⁻¹, Matrix.mul_nonsing_inv M hM,
    one_toEuclideanLin_apply]

private lemma upperRightDini_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : ℝ → E} {w' : E} {t : ℝ}
    (hw : HasDerivWithinAt w w' (Set.Ici 0) t) (ht : t ∈ Set.Ici (0 : ℝ)) :
    Real.upperRightDini (fun s ↦ ‖w s‖) t ≤
      ((NormedSpace.normTangentPos (w t) w' : ℝ) : EReal) := by
  have hsub : Set.Ioi t ⊆ Set.Ici t \ {t} := fun _ (hs : t < _) ↦ ⟨hs.le, ne_of_gt hs⟩
  have hnorm_d := ODE.hasDerivWithinAt_norm (hw.mono (Set.Ici_subset_Ici.mpr ht))
  have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hnorm_d).mono_left (nhdsWithin_mono t hsub)
  exact (EReal.tendsto_coe.mpr htend).limsup_eq.le

private lemma upperRightDini_pasted_le {f : ℝ → ℝ} {T d : ℝ} {K : ℝ → ℝ}
    (hK : ∀ s ≥ T, 0 ≤ K s) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_dini : ∀ s ∈ Set.Ico 0 T, Real.upperRightDini f s ≤ ((-d * f s + K s : ℝ) : EReal)) :
    let g : ℝ → ℝ := fun s ↦ if s ≤ T then f s else f T * Real.exp (-d * (s - T))
    ContinuousOn g (Set.Ici 0) ∧
      ∀ s ∈ Set.Ici (0 : ℝ), Real.upperRightDini g s ≤ ((-d * g s + K s : ℝ) : EReal) := by
  intro g
  have htail_cont : ContinuousOn (fun s ↦ f T * Real.exp (-d * (s - T))) (Set.Ici 0) :=
    Continuous.continuousOn (by fun_prop)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.if (fun s hs ↦ ?_) (hf_cont.mono inter_subset_left)
      (htail_cont.mono inter_subset_left)
    have hfront : s ∈ frontier (Set.Iic T) := hs.2
    rw [frontier_Iic] at hfront
    simp [Set.mem_singleton_iff.mp hfront]
  refine ⟨hg_cont, fun s hs ↦ ?_⟩
  rcases lt_or_ge s T with hsT | hTs
  · have hev : g =ᶠ[𝓝[>] s] f := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsT)] with τ (hτ : τ < T)
      simp [g, hτ.le]
    have hsl : slope g s =ᶠ[𝓝[>] s] slope f s := by
      filter_upwards [hev, self_mem_nhdsWithin] with τ hτ _
      simp [slope_def_field, hτ, show g s = f s by simp [g, hsT.le]]
    have hdini_eq : Real.upperRightDini g s = Real.upperRightDini f s :=
      Filter.limsup_congr (hsl.mono fun _ h ↦ by simp [h])
    have hgs : g s = f s := by simp [g, hsT.le]
    rw [hdini_eq, hgs]
    exact hf_dini s ⟨hs, hsT⟩
  · let tail : ℝ → ℝ := fun τ ↦ f T * Real.exp (-d * (τ - T))
    have hgs : g s = tail s := by
      rcases eq_or_lt_of_le hTs with rfl | hlt <;> simp [g, tail, not_le.mpr, *]
    have hev : g =ᶠ[𝓝[>] s] tail := by
      filter_upwards [self_mem_nhdsWithin] with τ (hsτ : s < τ)
      simp [g, tail, not_le.mpr (hTs.trans_lt hsτ)]
    have hsl : slope g s =ᶠ[𝓝[>] s] slope tail s := by
      filter_upwards [hev, self_mem_nhdsWithin] with τ hτ _
      simp [slope_def_field, hτ, hgs]
    have htail_d : HasDerivAt tail (-d * tail s) s := by
      have h1 : HasDerivAt (fun τ ↦ Real.exp (-d * (τ - T)))
          ((-d) * Real.exp (-d * (s - T))) s := by
        have hlin : HasDerivAt (fun τ ↦ -d * (τ - T)) (-d) s := by
          simpa using ((hasDerivAt_id s).sub_const T).const_mul (-d)
        simpa [mul_comm] using hlin.exp
      refine (h1.const_mul (f T)).congr_deriv ?_
      dsimp [tail]; ring
    have htend : Tendsto (slope g s) (𝓝[>] s) (𝓝 (-d * g s)) := by
      rw [hgs]
      exact ((hasDerivAt_iff_tendsto_slope.mp htail_d).mono_left
        (nhdsWithin_mono s fun _ (hx : _ ∈ Set.Ioi s) ↦ ne_of_gt hx)).congr' hsl.symm
    exact ((EReal.tendsto_coe.mpr htend).limsup_eq.le).trans
      (EReal.coe_le_coe_iff.mpr (by linarith [hK s hTs]))

private lemma le_exp_add_exp_of_upperRightDini_le_gt {w : ℝ → ℝ} {d A lam : ℝ} (hd_lt : d < lam)
    (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_dini : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini w t ≤ ((-d * w t + A * Real.exp (-lam * t) : ℝ) : EReal))
    {t : ℝ} (ht : 0 ≤ t) :
    w t ≤ w 0 * Real.exp (-d * t) +
      (A / (lam - d)) * (Real.exp (-d * t) - Real.exp (-lam * t)) := by
  have hld : 0 < lam - d := sub_pos.mpr hd_lt
  let c : ℝ := A / (lam - d)
  let z : ℝ → ℝ := fun s ↦ w s + c * Real.exp (-lam * s)
  have hz_cont : ContinuousOn z (Set.Ici 0) := hw_cont.add (Continuous.continuousOn (by fun_prop))
  have hz_dini : ∀ s ∈ Set.Ici (0 : ℝ), Real.upperRightDini z s ≤ ((-d * z s : ℝ) : EReal) := by
    intro s hs
    by_contra hnot
    obtain ⟨b, hb0, hb_lt⟩ := EReal.exists_between_coe_real (not_le.mp hnot)
    let r : ℝ := b - (-d * z s)
    have hr : 0 < r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb0)
    let M : ℝ := -d * w s + A * Real.exp (-lam * s)
    have hev_w : ∀ᶠ τ in 𝓝[>] s, slope w s τ < M + r / 2 :=
      (Filter.eventually_lt_of_limsup_lt
        ((hw_dini s hs).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (by isBoundedDefault)).mono fun _ h ↦ EReal.coe_lt_coe_iff.mp h
    let g : ℝ → ℝ := fun τ ↦ c * Real.exp (-lam * τ)
    have hg_d : HasDerivAt g (-c * lam * Real.exp (-lam * s)) s := by
      have h1 : HasDerivAt (fun τ ↦ Real.exp (-lam * τ)) ((-lam) * Real.exp (-lam * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-lam)).exp
      exact (h1.const_mul c).congr_deriv (by ring)
    have hev_g : ∀ᶠ τ in 𝓝[>] s, slope g s τ < -c * lam * Real.exp (-lam * s) + r / 2 :=
      ((hasDerivAt_iff_tendsto_slope.mp hg_d).mono_left
        (nhdsWithin_mono s fun _ (hx : _ ∈ Set.Ioi s) ↦ ne_of_gt hx)).eventually
        (Iio_mem_nhds (by linarith))
    have hcoeff : M + (-c * lam * Real.exp (-lam * s)) = -d * z s := by
      have hc_id : A - c * lam = -d * c := by dsimp [c]; field_simp [hld.ne']; ring
      calc M + (-c * lam * Real.exp (-lam * s))
        _ = -d * w s + (A - c * lam) * Real.exp (-lam * s) := by dsimp [M]; ring
        _ = -d * w s + (-d * c) * Real.exp (-lam * s) := by rw [hc_id]
        _ = -d * z s := by dsimp [z, g]; ring
    have hev_z : ∀ᶠ τ in 𝓝[>] s, ((slope z s τ : ℝ) : EReal) ≤ ((b : ℝ) : EReal) := by
      filter_upwards [hev_w, hev_g, self_mem_nhdsWithin] with τ hwτ hgτ _
      rw [EReal.coe_le_coe_iff]
      have hsl_z : slope z s τ = slope w s τ + slope g s τ := by
        simp only [z, g, slope_def_field]; ring
      dsimp [r] at hwτ hgτ; linarith
    exact not_le_of_gt hb_lt (Filter.limsup_le_of_le (by isBoundedDefault) hev_z)
  have hzt := ODE.le_mul_exp_of_upperRightDini_le hz_cont hz_dini ht
  dsimp [z, c] at hzt
  rw [mul_zero, Real.exp_zero, mul_one] at hzt
  linarith

private lemma coupled_dini_interval_bound {φ ψ : ℝ → ℝ}
    {c_slow rate_d K_c B ψ₀ T : ℝ}
    (hc_slow : 0 < c_slow) (hd_pos : 0 < rate_d) (hd_gt_cslow : c_slow < rate_d)
    (hKc : 0 ≤ K_c) (hB : 0 ≤ B) (hψ₀ : 0 ≤ ψ₀) (hT : 0 ≤ T)
    (hquad_small : K_c / (c_slow * rate_d) ≤ 1 / 2)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = ψ₀)
    (hφ_dini : ∀ s ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini φ s ≤ ((-c_slow * φ s + ψ s : ℝ) : EReal))
    (hψ_dini : ∀ s ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini ψ s ≤ ((-rate_d * ψ s + K_c * φ s + B : ℝ) : EReal)) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      φ s ≤ 2 * (ψ₀ / (rate_d - c_slow) + B / (c_slow * rate_d)) ∧
      ψ s ≤ ψ₀ * Real.exp (-rate_d * s) +
        (K_c * (2 * (ψ₀ / (rate_d - c_slow) + B / (c_slow * rate_d))) + B) / rate_d := by
  obtain ⟨t_max, ht_max, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) (hφ_cont.mono Set.Icc_subset_Ici_self)
  let M_T : ℝ := φ t_max
  have hM_T_ge : ∀ s ∈ Set.Icc (0 : ℝ) T, φ s ≤ M_T := fun s hs ↦ hmax hs
  have hM_T_nn : 0 ≤ M_T := (by rw [hφ0] : 0 ≤ φ 0).trans (hM_T_ge 0 ⟨le_rfl, hT⟩)
  let K_ψ : ℝ := K_c * M_T + B
  have hK_ψ : 0 ≤ K_ψ := by positivity
  obtain ⟨hψt_cont, hψt_dini⟩ :=
    upperRightDini_pasted_le (T := T) (d := rate_d) (K := fun _ ↦ K_ψ) (fun _ _ ↦ hK_ψ)
      hψ_cont fun s hs ↦ (hψ_dini s hs.1).trans (EReal.coe_le_coe_iff.mpr (by
        have hle := hM_T_ge s (Set.Ico_subset_Icc_self hs)
        dsimp [K_ψ]; nlinarith))
  let ψ_tilde : ℝ → ℝ := fun s ↦ if s ≤ T then ψ s else ψ T * Real.exp (-rate_d * (s - T))
  have hψ_tilde_bd : ∀ s ≥ (0 : ℝ), ψ_tilde s ≤ ψ₀ * Real.exp (-rate_d * s) + K_ψ / rate_d := by
    intro s hs
    have h1 := ODE.le_exp_add_exp_of_upperRightDini_le (lam := 0) (d := rate_d) (A := K_ψ)
      hd_pos hψt_cont (fun τ hτ ↦ by simpa [ψ_tilde] using hψt_dini τ hτ) hs
    simp only [hT, ↓reduceIte, hψ0, sub_zero, neg_zero, zero_mul, Real.exp_zero] at h1
    have hexp_le : 1 - Real.exp (-rate_d * s) ≤ 1 := by linarith [Real.exp_pos (-rate_d * s)]
    exact h1.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (mul_one _)))
  let K_φ : ℝ := K_ψ / (c_slow * rate_d)
  have hK_φ : 0 ≤ K_φ := by positivity
  let K_φ_fun : ℝ → ℝ := fun s ↦ ψ₀ * Real.exp (-rate_d * s) + K_ψ / rate_d
  obtain ⟨hφt_cont, hφt_dini⟩ :=
    upperRightDini_pasted_le (T := T) (d := c_slow) (K := K_φ_fun)
      (fun s _ ↦ by dsimp [K_φ_fun]; positivity) hφ_cont fun s hs ↦
      (hφ_dini s hs.1).trans (EReal.coe_le_coe_iff.mpr (by
        have h1 := hψ_tilde_bd s hs.1
        have h2 : ψ_tilde s = ψ s := by simp [ψ_tilde, hs.2.le]
        dsimp [K_φ_fun]; linarith))
  let φ_tilde : ℝ → ℝ := fun s ↦ if s ≤ T then φ s else φ T * Real.exp (-c_slow * (s - T))
  let w : ℝ → ℝ := fun s ↦ φ_tilde s - K_φ
  have hw_cont : ContinuousOn w (Set.Ici 0) := hφt_cont.sub continuousOn_const
  have hw0 : w 0 ≤ 0 := by
    have h0 : φ_tilde 0 = 0 := by simp [φ_tilde, hT, hφ0]
    dsimp [w]; linarith
  have hw_dini : ∀ s ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini w s ≤
        ((-c_slow * w s + ψ₀ * Real.exp (-rate_d * s) : ℝ) : EReal) := by
    intro s hs
    have hdini_eq : Real.upperRightDini w s = Real.upperRightDini φ_tilde s :=
      Filter.limsup_congr (Eventually.of_forall fun τ ↦ by simp [w, slope_def_field])
    rw [hdini_eq]
    refine (hφt_dini s hs).trans (EReal.coe_le_coe_iff.mpr ?_)
    have h4 : c_slow * K_φ = K_ψ / rate_d := by dsimp [K_φ]; field_simp [hc_slow.ne', hd_pos.ne']
    dsimp [w, K_φ_fun, φ_tilde]; linarith
  have hφ_bd : ∀ s ∈ Set.Icc (0 : ℝ) T, φ s ≤ ψ₀ / (rate_d - c_slow) + K_φ := fun s hs ↦ by
    have h1 := le_exp_add_exp_of_upperRightDini_le_gt hd_gt_cslow hw_cont hw_dini hs.1
    have hw0_le : w 0 * Real.exp (-c_slow * s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hw0 (Real.exp_pos _).le
    have hle1 : Real.exp (-c_slow * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    have hexp_diff : Real.exp (-c_slow * s) - Real.exp (-rate_d * s) ≤ 1 := by
      linarith [Real.exp_pos (-rate_d * s)]
    have hws : w s = φ s - K_φ := by simp [w, φ_tilde, hs.2]
    have hcoeff_nn : 0 ≤ ψ₀ / (rate_d - c_slow) := div_nonneg hψ₀ (sub_pos.mpr hd_gt_cslow).le
    linarith [mul_le_mul_of_nonneg_left hexp_diff hcoeff_nn]
  have hM_T_le : M_T ≤ 2 * (ψ₀ / (rate_d - c_slow) + B / (c_slow * rate_d)) := by
    have h1 := hφ_bd t_max ht_max
    rw [show K_φ = (K_c / (c_slow * rate_d)) * M_T + B / (c_slow * rate_d) by
      dsimp [K_φ, K_ψ]; ring] at h1
    nlinarith
  refine fun s hs ↦ ⟨(hM_T_ge s hs).trans hM_T_le, ?_⟩
  have hψ_s := hψ_tilde_bd s hs.1
  rw [show ψ_tilde s = ψ s by simp [ψ_tilde, hs.2]] at hψ_s
  have hK_le : K_ψ ≤ K_c * (2 * (ψ₀ / (rate_d - c_slow) + B / (c_slow * rate_d))) + B := by
    dsimp [K_ψ]; nlinarith
  exact hψ_s.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hK_le hd_pos.le))

private lemma tvdSP_uniform_core
    {h : JointState d n → ℝ → JointState d n}
    {M : JointState d n → ℝ → JointMatrix d n}
    {c_fast c_slow L_scale L_h B_t B_h ε ε_star C_p C_u : ℝ}
    {p₀ u₀ : JointState d n} {p_bar p u : ℝ → JointState d n} {φ : ℝ → ℝ}
    (hc_fast : 0 < c_fast) (hc_slow : 0 < c_slow)
    (hL_scale : 0 ≤ L_scale) (hL_h : 0 ≤ L_h) (hB_t : 0 ≤ B_t) (hB_h : 0 ≤ B_h)
    (hfast : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t →
      ∀ v : JointState d n, c_fast * ‖v‖ ^ 2 ≤ ⟪((M p t)ᵀ * M p t).toEuclideanLin v, v⟫)
    (hh_lip : ∀ (t : ℝ), 0 ≤ t → ∀ p₁ p₂ : JointState d n,
      ‖h p₁ t - h p₂ t‖ ≤ L_h * ‖p₁ - p₂‖)
    (hε_pos : 0 < ε) (hε_lt : ε < ε_star)
    (hε_star_bd : ε_star * (2 * (L_h + 2 * (L_h ^ 2 * L_scale) / c_slow + c_slow + 1)) ≤ c_fast)
    (hCp_eq : C_p =
      L_scale * (4 * ‖u₀ - h p₀ 0‖ / c_fast + 4 * (L_h * B_h + B_t) / (c_slow * c_fast)))
    (hCu_eq : C_u =
      2 * ((L_h ^ 2 * L_scale) *
        (4 * ‖u₀ - h p₀ 0‖ / c_fast + 4 * (L_h * B_h + B_t) / (c_slow * c_fast)) * ε_star +
        (L_h * B_h + B_t)) / c_fast)
    (hBh : ∀ t ≥ (0 : ℝ), ‖h (p_bar t) t‖ ≤ B_h)
    (hu_cont : ContinuousOn u (Set.Ici 0)) (hp0 : p 0 = p₀) (hu0 : u 0 = u₀)
    (hu_d : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt u
        (-(ε⁻¹ • ((M (p t) t)ᵀ * M (p t) t).toEuclideanLin (u t - h (p t) t)))
        (Set.Ici 0) t)
    (hdh : ∃ dh_dt : ℝ → JointState d n, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ h (p s) s) (dh_dt t) (Set.Ici 0) t ∧
      ‖dh_dt t‖ ≤ L_h * ‖u t‖ + B_t)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ0 : φ 0 = 0)
    (hφ_dini : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini φ t ≤ ((-c_slow * φ t + ‖u t - h (p t) t‖ : ℝ) : EReal))
    (hp_le_φ : ∀ t ≥ (0 : ℝ), ‖p t - p_bar t‖ ≤ L_scale * φ t) :
    (∀ t ≥ (0 : ℝ), ‖p t - p_bar t‖ ≤ C_p * ε) ∧
    (∀ t ≥ (0 : ℝ),
      ‖u t - h (p t) t‖ ≤
        ‖u₀ - h p₀ 0‖ * Real.exp (-(c_fast / (2 * ε)) * t) + C_u * ε) ∧
    (∀ t_b > (0 : ℝ), ∀ t ≥ t_b,
      ‖u t - h (p_bar t) t‖ ≤
        ((2 * ‖u₀ - h p₀ 0‖) / (c_fast * t_b) + C_u + L_h * C_p) * ε) := by
  rcases hdh with ⟨dh_dt, hdh⟩
  let K_c : ℝ := L_h ^ 2 * L_scale
  have hKc : 0 ≤ K_c := by positivity
  let B : ℝ := L_h * B_h + B_t
  have hB : 0 ≤ B := by positivity
  let ψ₀ : ℝ := ‖u₀ - h p₀ 0‖
  have hψ₀ : 0 ≤ ψ₀ := norm_nonneg _
  let C_phi : ℝ := 4 * ψ₀ / c_fast + 4 * B / (c_slow * c_fast)
  have hC_phi : 0 ≤ C_phi := by positivity
  let denom : ℝ := 2 * (L_h + 2 * K_c / c_slow + c_slow + 1)
  have hdenom : 0 < denom := by positivity
  let rate_d : ℝ := c_fast / ε - L_h
  have hhalf_eq : c_fast / ε = c_fast / (2 * ε) + c_fast / (2 * ε) := by
    field_simp [hε_pos.ne']; ring
  have h1_half : (2 * ε / c_fast) * (c_fast / (2 * ε)) = 1 := by
    field_simp [hc_fast.ne', hε_pos.ne']
  have hhalf_gt : L_h + 2 * K_c / c_slow + c_slow + 1 < c_fast / (2 * ε) := by
    have h1 : ε * denom < c_fast :=
      (mul_lt_mul_of_pos_right hε_lt hdenom).trans_le hε_star_bd
    rw [lt_div_iff₀ (by positivity)]
    dsimp [denom] at h1; linarith
  have hnonneg_quad : 0 ≤ 2 * K_c / c_slow := by positivity
  have hd_ge_half : c_fast / (2 * ε) ≤ rate_d := by dsimp [rate_d]; linarith
  have hd_pos : 0 < rate_d := lt_of_lt_of_le (by positivity) hd_ge_half
  have hd_gt_cslow : c_slow < rate_d := by dsimp [rate_d]; linarith
  have hd_sub_ge : c_fast / (2 * ε) ≤ rate_d - c_slow := by dsimp [rate_d]; linarith
  have hinv_d_le : rate_d⁻¹ ≤ 2 * ε / c_fast := by
    rw [inv_le_iff_one_le_mul₀ hd_pos, ← h1_half]
    exact mul_le_mul_of_nonneg_left hd_ge_half (by positivity)
  have hinv_dsub_le : (rate_d - c_slow)⁻¹ ≤ 2 * ε / c_fast := by
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hd_gt_cslow), ← h1_half]
    exact mul_le_mul_of_nonneg_left hd_sub_ge (by positivity)
  have hquad_small : K_c / (c_slow * rate_d) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have h2 : 2 * K_c < rate_d * c_slow :=
      (div_lt_iff₀ hc_slow).mp (by dsimp [rate_d]; linarith)
    linarith
  let ψ : ℝ → ℝ := fun t ↦ ‖u t - h (p t) t‖
  have hψ0 : ψ 0 = ψ₀ := by simp [ψ, ψ₀, hp0, hu0]
  have hh_p_cont : ContinuousOn (fun t ↦ h (p t) t) (Set.Ici 0) := fun t ht ↦
    ((hdh t ht).1.continuousWithinAt)
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) := (hu_cont.sub hh_p_cont).norm
  have hψ_dini : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini ψ t ≤ ((-rate_d * ψ t + K_c * φ t + B : ℝ) : EReal) := by
    intro t ht
    let w' : JointState d n :=
      -(ε⁻¹ • ((M (p t) t)ᵀ * M (p t) t).toEuclideanLin (u t - h (p t) t)) - dh_dt t
    have hw_d : HasDerivWithinAt (fun s ↦ u s - h (p s) s) w' (Set.Ici 0) t :=
      (hu_d t ht).sub (hdh t ht).1
    have hdh_bd : ‖dh_dt t‖ ≤ L_h * ψ t + K_c * φ t + B := by
      have hu_bd : ‖u t‖ ≤ ψ t + L_h * (L_scale * φ t) + B_h := by
        have htri : ‖u t‖ ≤ ‖u t - h (p t) t‖ +
            (‖h (p t) t - h (p_bar t) t‖ + ‖h (p_bar t) t‖) := by
          calc ‖u t‖ = ‖(u t - h (p t) t) + ((h (p t) t - h (p_bar t) t) + h (p_bar t) t)‖ := by
                congr 1; abel
            _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        have hhlip : ‖h (p t) t - h (p_bar t) t‖ ≤ L_h * (L_scale * φ t) :=
          (hh_lip t ht (p t) (p_bar t)).trans (mul_le_mul_of_nonneg_left (hp_le_φ t ht) hL_h)
        linarith [hBh t ht]
      calc ‖dh_dt t‖ ≤ L_h * ‖u t‖ + B_t := (hdh t ht).2
        _ ≤ L_h * (ψ t + L_h * (L_scale * φ t) + B_h) + B_t := by gcongr
        _ = L_h * ψ t + K_c * φ t + B := by dsimp [K_c, B]; ring
    refine (upperRightDini_norm_sub_le hw_d ht).trans (EReal.coe_le_coe_iff.mpr ?_)
    by_cases h0 : u t - h (p t) t = 0
    · have hψ0_t : ψ t = 0 := by simp [ψ, h0]
      have hw'_eq : w' = -dh_dt t := by simp [w', h0]
      rw [h0, NormedSpace.normTangentPos_zero_left, hw'_eq, norm_neg, hψ0_t]
      rw [hψ0_t, mul_zero, zero_add] at hdh_bd
      linarith
    · have hpos : 0 < ψ t := norm_pos_iff.mpr h0
      rw [ODE.normTangentPos_eq_inner_div_norm h0, div_le_iff₀ hpos]
      have hinner : ⟪u t - h (p t) t, w'⟫ ≤ -(c_fast / ε) * ψ t ^ 2 + ‖dh_dt t‖ * ψ t := by
        dsimp [w']
        rw [inner_sub_right, inner_neg_right, inner_smul_right, real_inner_comm]
        have hmul := mul_le_mul_of_nonneg_left
          (hfast (p t) t ht (u t - h (p t) t)) (inv_nonneg.mpr hε_pos.le)
        have hcs : -⟪u t - h (p t) t, dh_dt t⟫ ≤ ‖dh_dt t‖ * ψ t := by
          have h1 := real_inner_le_norm (dh_dt t) (-(u t - h (p t) t))
          rwa [inner_neg_right, norm_neg, real_inner_comm] at h1
        have heq : -(ε⁻¹ * (c_fast * ψ t ^ 2)) = -(c_fast / ε) * ψ t ^ 2 := by
          field_simp [hε_pos.ne']
        linarith
      have hdiff : (-rate_d * ψ t + K_c * φ t + B) * ψ t -
          (-(c_fast / ε) * ψ t ^ 2 + ‖dh_dt t‖ * ψ t) =
          (L_h * ψ t + K_c * φ t + B - ‖dh_dt t‖) * ψ t := by
        dsimp [rate_d]; ring
      nlinarith
  have htwo_le_Cphi : 2 * (ψ₀ / (rate_d - c_slow) + B / (c_slow * rate_d)) ≤ C_phi * ε := by
    have hterm1 : ψ₀ / (rate_d - c_slow) ≤ (2 * ψ₀ / c_fast) * ε := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinv_dsub_le hψ₀).trans_eq (by ring)
    have hterm2 : B / (c_slow * rate_d) ≤ (2 * B / (c_slow * c_fast)) * ε := by
      rw [div_mul_eq_div_div, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinv_d_le (div_nonneg hB hc_slow.le)).trans_eq (by ring)
    calc 2 * (ψ₀ / (rate_d - c_slow) + B / (c_slow * rate_d))
      _ ≤ 2 * ((2 * ψ₀ / c_fast) * ε + (2 * B / (c_slow * c_fast)) * ε) := by gcongr
      _ = C_phi * ε := by dsimp [C_phi]; ring
  have hcd := fun t (ht : 0 ≤ t) ↦ coupled_dini_interval_bound hc_slow hd_pos hd_gt_cslow hKc hB
    hψ₀ ht hquad_small hφ_cont hψ_cont hφ0 hψ0 hφ_dini hψ_dini t ⟨ht, le_rfl⟩
  have hpos_bd : ∀ t ≥ (0 : ℝ), ‖p t - p_bar t‖ ≤ C_p * ε := fun t ht ↦
    (hp_le_φ t ht).trans ((mul_le_mul_of_nonneg_left ((hcd t ht).1.trans htwo_le_Cphi)
      hL_scale).trans_eq (by rw [hCp_eq]; dsimp [C_phi, ψ₀, B]; ring))
  have hctrl_bd : ∀ t ≥ (0 : ℝ), ψ t ≤ ψ₀ * Real.exp (-(c_fast / (2 * ε)) * t) + C_u * ε := by
    intro t ht
    have hexp_le : Real.exp (-rate_d * t) ≤ Real.exp (-(c_fast / (2 * ε)) * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd_ge_half) ht)
    have hε_star_nn : 0 ≤ ε_star := hε_pos.le.trans hε_lt.le
    have hcap : 2 * (ψ₀ / (rate_d - c_slow) + B / (c_slow * rate_d)) ≤ C_phi * ε_star :=
      htwo_le_Cphi.trans (mul_le_mul_of_nonneg_left hε_lt.le hC_phi)
    have hdiv_le :
        (K_c * (2 * (ψ₀ / (rate_d - c_slow) + B / (c_slow * rate_d))) + B) / rate_d ≤ C_u * ε := by
      have hnum : K_c * (2 * (ψ₀ / (rate_d - c_slow) + B / (c_slow * rate_d))) + B ≤
          K_c * (C_phi * ε_star) + B := by gcongr
      rw [div_eq_mul_inv]
      exact (mul_le_mul hnum hinv_d_le (inv_nonneg.mpr hd_pos.le) (by positivity)).trans_eq
        (by rw [hCu_eq]; dsimp [K_c, C_phi, ψ₀, B]; ring)
    exact (hcd t ht).2.trans (add_le_add (mul_le_mul_of_nonneg_left hexp_le hψ₀) hdiv_le)
  refine ⟨hpos_bd, hctrl_bd, fun t_b ht_b t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht_b.le.trans ht
  have htri : ‖u t - h (p_bar t) t‖ ≤ ψ t + L_h * ‖p t - p_bar t‖ := by
    rw [show u t - h (p_bar t) t = (u t - h (p t) t) + (h (p t) t - h (p_bar t) t) by abel]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hh_lip t ht0 (p t) (p_bar t)))
  have hexp_tb : Real.exp (-(c_fast / (2 * ε)) * t) ≤ (2 * ε) / (c_fast * t_b) := by
    let x : ℝ := (c_fast / (2 * ε)) * t_b
    have h1 : Real.exp (-(c_fast / (2 * ε)) * t) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ c_fast / (2 * ε))
      dsimp [x]; linarith)
    have h2 : Real.exp (-x) ≤ (x + 1)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (Real.add_one_le_exp x)
    have h3 : (x + 1)⁻¹ ≤ x⁻¹ := inv_anti₀ (by positivity) (by linarith)
    exact (h1.trans (h2.trans h3)).trans_eq
      (by dsimp [x]; field_simp [hc_fast.ne', hε_pos.ne', ht_b.ne'])
  calc ‖u t - h (p_bar t) t‖
    _ ≤ ψ t + L_h * ‖p t - p_bar t‖ := htri
    _ ≤ (ψ₀ * Real.exp (-(c_fast / (2 * ε)) * t) + C_u * ε) + L_h * (C_p * ε) :=
        add_le_add (hctrl_bd t ht0) (mul_le_mul_of_nonneg_left (hpos_bd t ht0) hL_h)
    _ ≤ ψ₀ * ((2 * ε) / (c_fast * t_b)) + C_u * ε + L_h * (C_p * ε) := by gcongr
    _ = ((2 * ψ₀) / (c_fast * t_b) + C_u + L_h * C_p) * ε := by ring

/-- **Full Singular Perturbation Uniform $O(\epsilon)$ Convergence** (Theorem `th: main result`,
lines 512–581 & Theorem `th:Tikhonov`, lines 345–370): under uniform invertibility and fast
coercivity $c_{\mathrm{fast}} \|v\|^2 \le \langle (M^\top M) v, v \rangle$
($c_{\mathrm{fast}} > 0$), reduced-flow contraction
$\langle h(p_1, t) - h(p_2, t), p_1 - p_2 \rangle \le -c_{\mathrm{slow}} \|p_1 - p_2\|^2$
($c_{\mathrm{slow}} > 0$), Lipschitzness of $h(\cdot, t)$ with constant $L_h \ge 0$, and
boundedness of $h(\bar{p}(t), t)$ and $\frac{d}{dt} h(p(t), t)$ along trajectories, there exist
$\epsilon^* > 0$, $C_p \ge 0$, and $C_u \ge 0$ such that for all $\epsilon \in (0, \epsilon^*)$,
every `TVD-C` trajectory $\bar{p}$, and every `TVD-SP_ε` trajectory $(p, u)$ with
$p(0) = \bar{p}(0) = p_0$:
1. $\|p(t) - \bar{p}(t)\| \le C_p \epsilon$ uniformly for all $t \ge 0$,
2. $\|u(t) - h(p(t), t)\| \le \|u_0 - h(p_0, 0)\|
   \exp\!\left(-\frac{c_{\mathrm{fast}}}{2\epsilon} t\right) + C_u \epsilon$ for all $t \ge 0$, and
3. for every $t_b > 0$ and $t \ge t_b$,
   $\|u(t) - h(\bar{p}(t), t)\| \le \left(\frac{2 \|u_0 - h(p_0, 0)\|}{c_{\mathrm{fast}} t_b}
   + C_u + L_h C_p\right) \epsilon$. -/
theorem tvdSP_uniform_approx_of_ode
    {h : JointState d n → ℝ → JointState d n}
    {M : JointState d n → ℝ → JointMatrix d n}
    {c_fast c_slow L_h B_t : ℝ}
    (hc_fast : 0 < c_fast) (hc_slow : 0 < c_slow)
    (hL_h : 0 ≤ L_h) (hB_t : 0 ≤ B_t)
    (hfast : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t →
      ∀ v : JointState d n, c_fast * ‖v‖ ^ 2 ≤ ⟪((M p t)ᵀ * M p t).toEuclideanLin v, v⟫)
    (hslow : ∀ (t : ℝ), 0 ≤ t → ∀ p₁ p₂ : JointState d n,
      ⟪h p₁ t - h p₂ t, p₁ - p₂⟫ ≤ -(c_slow * ‖p₁ - p₂‖ ^ 2))
    (hh_lip : ∀ (t : ℝ), 0 ≤ t → ∀ p₁ p₂ : JointState d n,
      ‖h p₁ t - h p₂ t‖ ≤ L_h * ‖p₁ - p₂‖) :
    ∃ ε_star > (0 : ℝ), ∀ {B_h : ℝ}, 0 ≤ B_h → ∀ p₀ u₀ : JointState d n,
      ∃ C_p ≥ (0 : ℝ), ∃ C_u ≥ (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_star,
        ∀ (p_bar p u : ℝ → JointState d n),
          ContinuousOn p_bar (Set.Ici 0) → p_bar 0 = p₀ →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt p_bar (h (p_bar t) t) (Set.Ici 0) t) →
          (∀ t ≥ (0 : ℝ), ‖h (p_bar t) t‖ ≤ B_h) →
          ContinuousOn p (Set.Ici 0) → ContinuousOn u (Set.Ici 0) →
          p 0 = p₀ → u 0 = u₀ →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt p (u t) (Set.Ici 0) t) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt u
              (-(ε⁻¹ • ((M (p t) t)ᵀ * M (p t) t).toEuclideanLin (u t - h (p t) t)))
              (Set.Ici 0) t) →
          (∃ dh_dt : ℝ → JointState d n, ∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt (fun s ↦ h (p s) s) (dh_dt t) (Set.Ici 0) t ∧
            ‖dh_dt t‖ ≤ L_h * ‖u t‖ + B_t) →
          (∀ t ≥ (0 : ℝ), ‖p t - p_bar t‖ ≤ C_p * ε) ∧
          (∀ t ≥ (0 : ℝ),
            ‖u t - h (p t) t‖ ≤
              ‖u₀ - h p₀ 0‖ * Real.exp (-(c_fast / (2 * ε)) * t) + C_u * ε) ∧
          (∀ t_b > (0 : ℝ), ∀ t ≥ t_b,
            ‖u t - h (p_bar t) t‖ ≤
              ((2 * ‖u₀ - h p₀ 0‖) / (c_fast * t_b) + C_u + L_h * C_p) * ε) := by
  let denom : ℝ := 2 * (L_h + 2 * (L_h ^ 2 * 1) / c_slow + c_slow + 1)
  have hdenom : 0 < denom := by positivity
  let ε_star : ℝ := c_fast / denom
  have hε_star : 0 < ε_star := div_pos hc_fast hdenom
  refine ⟨ε_star, hε_star, fun {B_h} hB_h p₀ u₀ ↦ ?_⟩
  let B : ℝ := L_h * B_h + B_t
  let C_phi : ℝ := 4 * ‖u₀ - h p₀ 0‖ / c_fast + 4 * B / (c_slow * c_fast)
  let C_p : ℝ := 1 * C_phi
  let C_u : ℝ := 2 * ((L_h ^ 2 * 1) * C_phi * ε_star + B) / c_fast
  refine ⟨C_p, by positivity, C_u, by positivity,
    fun ε hε p_bar p u hpbar_cont hpbar0 hpbar_d hBh hp_cont hu_cont hp0 hu0 hp_d hu_d hdh ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ ‖p t - p_bar t‖
  have hφ_dini : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini φ t ≤ ((-c_slow * φ t + ‖u t - h (p t) t‖ : ℝ) : EReal) := by
    intro t ht
    have hw_d : HasDerivWithinAt (fun s ↦ p s - p_bar s) (u t - h (p_bar t) t) (Set.Ici 0) t :=
      (hp_d t ht).sub (hpbar_d t ht)
    refine (upperRightDini_norm_sub_le hw_d ht).trans (EReal.coe_le_coe_iff.mpr ?_)
    by_cases h0 : p t - p_bar t = 0
    · simp [φ, sub_eq_zero.mp h0, NormedSpace.normTangentPos_zero_left]
    · have hpos : 0 < φ t := norm_pos_iff.mpr h0
      rw [ODE.normTangentPos_eq_inner_div_norm h0, div_le_iff₀ hpos]
      rw [show u t - h (p_bar t) t = (h (p t) t - h (p_bar t) t) + (u t - h (p t) t) by abel,
        inner_add_right]
      have h1 := hslow t ht (p t) (p_bar t)
      rw [real_inner_comm] at h1
      have h2 := (real_inner_le_norm (p t - p_bar t) (u t - h (p t) t)).trans
        (mul_le_mul_of_nonneg_left le_rfl hpos.le)
      dsimp [φ] at hpos ⊢; nlinarith
  exact tvdSP_uniform_core hc_fast hc_slow zero_le_one hL_h hB_t hB_h hfast hh_lip
    hε.1 hε.2 (div_mul_cancel₀ c_fast hdenom.ne').le rfl rfl hBh hu_cont hp0 hu0 hu_d hdh
    (hp_cont.sub hpbar_cont).norm (by simp [hp0, hpbar0]) hφ_dini fun t _ ↦ (one_mul _).ge

/-- Global existence and uniqueness of `TVD-SP_ε` solutions (`IsTvdSPSolution`) on `[0, ∞)`
for every `ε > 0` (Theorem `th: main result`, existence for `TVD-SP_ε`). -/
theorem existsUnique_tvdSPSolution {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ ε : ℝ} (hε : 0 < ε) {L : ℝ → ℝ} (hL : ContinuousOn L (Set.Ici 0))
    (hg_cont : ∀ p u : JointState d n,
      ContinuousOn (fun t ↦
        leastSquaresGrad (1 - Jp p t) (-κ • (p - c p t) + Jt p t) u) (Set.Ici 0))
    (hg_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ p₁ p₂ u₁ u₂ : JointState d n,
      ‖leastSquaresGrad (1 - Jp p₁ t) (-κ • (p₁ - c p₁ t) + Jt p₁ t) u₁ -
        leastSquaresGrad (1 - Jp p₂ t) (-κ • (p₂ - c p₂ t) + Jt p₂ t) u₂‖ ≤
        L t * (‖p₁ - p₂‖ + ‖u₁ - u₂‖))
    (p₀ u₀ : JointState d n) :
    ∃ (p u : ℝ → JointState d n),
      IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u ∧
      ∀ p' u' : ℝ → JointState d n,
        IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p' u' →
        Set.EqOn p' p (Set.Ici 0) ∧ Set.EqOn u' u (Set.Ici 0) :=
  tvdSP_of_globalODE (existsUnique_tvdSPGlobalODE hε hL hg_cont hg_lip p₀ u₀)

private lemma tvdC_error_deriv_and_dini
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ L_M : ℝ} (hL_M : 0 < L_M)
    (hinv : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t → IsUnit (1 - Jp p t).det)
    (hM_op : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t →
      ∀ v : JointState d n, ‖(1 - Jp p t).toEuclideanLin v‖ ≤ L_M * ‖v‖)
    (hc_deriv : ∀ (γ γ' : ℝ → JointState d n) (t : ℝ),
      HasDerivWithinAt γ (γ' t) (Set.Ici 0) t →
      HasDerivWithinAt (fun s ↦ c (γ s) s)
        ((Jp (γ t) t).toEuclideanLin (γ' t) + Jt (γ t) t) (Set.Ici 0) t)
    {p₀ : JointState d n} {p_bar p u : ℝ → JointState d n}
    (hpbar_sol : IsTvdCSolution c Jp Jt κ p₀ p_bar)
    (hp0 : p 0 = p₀)
    (hp_ode : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt p (u t) (Set.Ici 0) t) :
    ContinuousOn (fun s ↦ L_M⁻¹ * ‖(p s - c (p s) s) - (p_bar s - c (p_bar s) s)‖) (Set.Ici 0) ∧
      L_M⁻¹ * ‖(p 0 - c (p 0) 0) - (p_bar 0 - c (p_bar 0) 0)‖ = 0 ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        Real.upperRightDini
          (fun s ↦ L_M⁻¹ * ‖(p s - c (p s) s) - (p_bar s - c (p_bar s) s)‖) t ≤
          ((-κ * (L_M⁻¹ * ‖(p t - c (p t) t) - (p_bar t - c (p_bar t) t)‖) +
            ‖u t - tvdCField c Jp Jt κ t (p t)‖ : ℝ) : EReal) := by
  rcases isTvdCSolution_iff.mp hpbar_sol with ⟨_, hpbar0, p_bar', hpbar_ode⟩
  let e : ℝ → JointState d n := fun s ↦ p s - c (p s) s
  let e_bar : ℝ → JointState d n := fun s ↦ p_bar s - c (p_bar s) s
  let φ : ℝ → ℝ := fun s ↦ L_M⁻¹ * ‖e s - e_bar s‖
  have he_d : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt e
        (-κ • e t + (1 - Jp (p t) t).toEuclideanLin (u t - tvdCField c Jp Jt κ t (p t)))
        (Set.Ici 0) t := by
    intro t ht
    have hsub := (hp_ode t ht).sub (hc_deriv p u t (hp_ode t ht))
    have hh_eq : (1 - Jp (p t) t).toEuclideanLin (tvdCField c Jp Jt κ t (p t)) =
        -κ • e t + Jt (p t) t := by
      dsimp [e]
      rw [tvdCField_apply, ← mul_toEuclideanLin_apply,
        Matrix.mul_nonsing_inv _ (hinv (p t) t ht), one_toEuclideanLin_apply]
    have hlin : u t - ((Jp (p t) t).toEuclideanLin (u t) + Jt (p t) t) =
        -κ • e t + (1 - Jp (p t) t).toEuclideanLin (u t - tvdCField c Jp Jt κ t (p t)) := by
      rw [map_sub, sub_toEuclideanLin_apply, one_toEuclideanLin_apply, hh_eq]; abel
    rwa [hlin] at hsub
  have he_bar_d : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt e_bar (-κ • e_bar t) (Set.Ici 0) t := by
    intro t ht
    rcases hpbar_ode t ht with ⟨hpbd, heq⟩
    have hsub := hpbd.sub (hc_deriv p_bar p_bar' t hpbd)
    have h1 : p_bar' t - (Jp (p_bar t) t).toEuclideanLin (p_bar' t) =
        (1 - Jp (p_bar t) t).toEuclideanLin (p_bar' t) := by
      rw [sub_toEuclideanLin_apply, one_toEuclideanLin_apply]
    have hlin : p_bar' t - ((Jp (p_bar t) t).toEuclideanLin (p_bar' t) + Jt (p_bar t) t) =
        -κ • e_bar t := by
      dsimp [e_bar]
      rw [show p_bar' t - ((Jp (p_bar t) t).toEuclideanLin (p_bar' t) + Jt (p_bar t) t) =
        (p_bar' t - (Jp (p_bar t) t).toEuclideanLin (p_bar' t)) - Jt (p_bar t) t by abel, h1, heq,
        add_sub_cancel_right]
    rwa [hlin] at hsub
  have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
    continuousOn_const.mul (ContinuousOn.sub (fun t ht ↦ (he_d t ht).continuousWithinAt)
      (fun t ht ↦ (he_bar_d t ht).continuousWithinAt)).norm
  refine ⟨hφ_cont, by simp [hp0, hpbar0], fun t ht ↦ ?_⟩
  let hpt : JointState d n := tvdCField c Jp Jt κ t (p t)
  let w' : JointState d n := -κ • (e t - e_bar t) + (1 - Jp (p t) t).toEuclideanLin (u t - hpt)
  have hw_d : HasDerivWithinAt (fun s ↦ L_M⁻¹ • (e s - e_bar s)) (L_M⁻¹ • w') (Set.Ici 0) t := by
    have hdiff := (he_d t ht).sub (he_bar_d t ht)
    rw [show -κ • e t + (1 - Jp (p t) t).toEuclideanLin (u t - hpt) - -κ • e_bar t = w' by
      dsimp [w', hpt]; module] at hdiff
    exact hdiff.const_smul L_M⁻¹
  have hnorm_eq : (fun s ↦ ‖L_M⁻¹ • (e s - e_bar s)‖) = φ := by
    ext s; dsimp [φ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_M.le)]
  have hdini_le := upperRightDini_norm_sub_le hw_d ht
  rw [hnorm_eq] at hdini_le
  refine hdini_le.trans (EReal.coe_le_coe_iff.mpr ?_)
  by_cases h0 : L_M⁻¹ • (e t - e_bar t) = 0
  · have he0 : e t - e_bar t = 0 := (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hL_M.ne')
    have he0' : (p t - c (p t) t) - (p_bar t - c (p_bar t) t) = 0 := he0
    rw [h0, NormedSpace.normTangentPos_zero_left,
      show w' = (1 - Jp (p t) t).toEuclideanLin (u t - hpt) by simp [w', he0],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_M.le),
      he0', norm_zero, mul_zero, mul_zero, zero_add]
    exact (mul_le_mul_of_nonneg_left (hM_op (p t) t ht _)
      (inv_nonneg.mpr hL_M.le)).trans_eq (by dsimp [hpt]; field_simp [hL_M.ne'])
  · have hφt_eq : ‖L_M⁻¹ • (e t - e_bar t)‖ = φ t := congrFun hnorm_eq t
    have hpos : 0 < φ t := hφt_eq ▸ norm_pos_iff.mpr h0
    rw [ODE.normTangentPos_eq_inner_div_norm h0, hφt_eq, div_le_iff₀ hpos]
    have hinner_w' : ⟪e t - e_bar t, w'⟫ ≤
        -κ * ‖e t - e_bar t‖ ^ 2 + ‖e t - e_bar t‖ * (L_M * ‖u t - hpt‖) := by
      dsimp [w']; rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcs := (real_inner_le_norm (e t - e_bar t)
        ((1 - Jp (p t) t).toEuclideanLin (u t - hpt))).trans
        (mul_le_mul_of_nonneg_left (hM_op (p t) t ht (u t - hpt)) (norm_nonneg _))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner_w'
      (mul_nonneg (inv_nonneg.mpr hL_M.le) (inv_nonneg.mpr hL_M.le))
    rw [show ‖e t - e_bar t‖ = L_M * φ t by dsimp [φ]; rw [mul_inv_cancel_left₀ hL_M.ne']] at hmul
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    have hcalc : L_M⁻¹ * (L_M⁻¹ * (-κ * (L_M * φ t) ^ 2 +
        L_M * φ t * (L_M * ‖u t - hpt‖))) = (-κ * φ t + ‖u t - hpt‖) * φ t := by
      field_simp [hL_M.ne']
    linarith

/-- Uniform $O(\epsilon)$ singular perturbation convergence stated directly on `IsTvdCSolution`
and `IsTvdSPSolution` via contraction of the coverage error $\Phi(p, t) = p - c(p, t)$
(Theorem `th: main result`, Part 2). -/
theorem tvdSP_uniform_approx_tvdC
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n}
    {κ c_fast L_M L_Phi L_h B_t : ℝ}
    (hκ : 0 < κ) (hc_fast : 0 < c_fast) (hL_M : 0 < L_M)
    (hL_Phi : 0 ≤ L_Phi) (hL_h : 0 ≤ L_h) (hB_t : 0 ≤ B_t)
    (hinv : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t → IsUnit (1 - Jp p t).det)
    (hfast : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t →
      ∀ v : JointState d n,
        c_fast * ‖v‖ ^ 2 ≤ ⟪((1 - Jp p t)ᵀ * (1 - Jp p t)).toEuclideanLin v, v⟫)
    (hM_op : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t →
      ∀ v : JointState d n, ‖(1 - Jp p t).toEuclideanLin v‖ ≤ L_M * ‖v‖)
    (hPhi_invLip : ∀ (t : ℝ), 0 ≤ t → ∀ p₁ p₂ : JointState d n,
      ‖p₁ - p₂‖ ≤ L_Phi * ‖(p₁ - c p₁ t) - (p₂ - c p₂ t)‖)
    (hh_lip : ∀ (t : ℝ), 0 ≤ t → ∀ p₁ p₂ : JointState d n,
      ‖tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂‖ ≤ L_h * ‖p₁ - p₂‖)
    (hc_deriv : ∀ (γ γ' : ℝ → JointState d n) (t : ℝ),
      HasDerivWithinAt γ (γ' t) (Set.Ici 0) t →
      HasDerivWithinAt (fun s ↦ c (γ s) s)
        ((Jp (γ t) t).toEuclideanLin (γ' t) + Jt (γ t) t) (Set.Ici 0) t) :
    ∃ ε_star > (0 : ℝ), ∀ {B_h : ℝ}, 0 ≤ B_h → ∀ p₀ u₀ : JointState d n,
      ∃ C_p ≥ (0 : ℝ), ∃ C_u ≥ (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_star,
        ∀ (p_bar p u : ℝ → JointState d n),
          IsTvdCSolution c Jp Jt κ p₀ p_bar →
          (∀ t ≥ (0 : ℝ), ‖tvdCField c Jp Jt κ t (p_bar t)‖ ≤ B_h) →
          IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u →
          (∃ dh_dt : ℝ → JointState d n, ∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt (fun s ↦ tvdCField c Jp Jt κ s (p s)) (dh_dt t) (Set.Ici 0) t ∧
            ‖dh_dt t‖ ≤ L_h * ‖u t‖ + B_t) →
          (∀ t ≥ (0 : ℝ), ‖p t - p_bar t‖ ≤ C_p * ε) ∧
          (∀ t ≥ (0 : ℝ),
            ‖u t - tvdCField c Jp Jt κ t (p t)‖ ≤
              ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖ * Real.exp (-(c_fast / (2 * ε)) * t) + C_u * ε) ∧
          (∀ t_b > (0 : ℝ), ∀ t ≥ t_b,
            ‖u t - tvdCField c Jp Jt κ t (p_bar t)‖ ≤
              ((2 * ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖) / (c_fast * t_b) + C_u + L_h * C_p) * ε) := by
  let L_scale : ℝ := L_Phi * L_M
  let denom : ℝ := 2 * (L_h + 2 * (L_h ^ 2 * L_scale) / κ + κ + 1)
  have hdenom : 0 < denom := by positivity
  let ε_star : ℝ := c_fast / denom
  have hε_star : 0 < ε_star := div_pos hc_fast hdenom
  refine ⟨ε_star, hε_star, fun {B_h} hB_h p₀ u₀ ↦ ?_⟩
  let B : ℝ := L_h * B_h + B_t
  let C_phi : ℝ := 4 * ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖ / c_fast + 4 * B / (κ * c_fast)
  let C_p : ℝ := L_scale * C_phi
  let C_u : ℝ := 2 * ((L_h ^ 2 * L_scale) * C_phi * ε_star + B) / c_fast
  have hCp_eq : C_p = L_scale *
      (4 * ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖ / c_fast + 4 * (L_h * B_h + B_t) / (κ * c_fast)) := rfl
  have hCu_eq : C_u = 2 * ((L_h ^ 2 * L_scale) *
      (4 * ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖ / c_fast + 4 * (L_h * B_h + B_t) / (κ * c_fast)) *
      ε_star + (L_h * B_h + B_t)) / c_fast := rfl
  refine ⟨C_p, by positivity, C_u, by positivity,
    fun ε hε p_bar p u hpbar_sol hBh hsp_sol hdh ↦ ?_⟩
  rcases isTvdSPSolution_iff.mp hsp_sol with ⟨_, hu_cont, hp0, hu0, hsp_ode⟩
  obtain ⟨hφ_cont, hφ0, hφ_dini⟩ :=
    tvdC_error_deriv_and_dini hL_M hinv hM_op hc_deriv hpbar_sol hp0 fun t ht ↦ (hsp_ode t ht).1
  let φ : ℝ → ℝ := fun s ↦ L_M⁻¹ * ‖(p s - c (p s) s) - (p_bar s - c (p_bar s) s)‖
  have hu_d : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt u (-(ε⁻¹ • ((1 - Jp (p t) t)ᵀ * (1 - Jp (p t) t)).toEuclideanLin
        (u t - tvdCField c Jp Jt κ t (p t)))) (Set.Ici 0) t := fun t ht ↦ by
    have h1 := (hsp_ode t ht).2
    have hgrad := leastSquaresGrad_eq_transpose_mul_self_sub (hinv (p t) t ht)
      (-κ • (p t - c (p t) t) + Jt (p t) t) (u t)
    rw [← tvdCField_apply (c := c) (Jp := Jp) (Jt := Jt) (κ := κ) t (p t)] at hgrad
    rwa [hgrad] at h1
  have hp_le_φ : ∀ t ≥ (0 : ℝ), ‖p t - p_bar t‖ ≤ L_scale * φ t := fun t ht ↦
    (hPhi_invLip t ht (p t) (p_bar t)).trans_eq (by
      dsimp [L_scale, φ]; rw [mul_assoc, mul_inv_cancel_left₀ hL_M.ne'])
  exact tvdSP_uniform_core (h := fun p t ↦ tvdCField c Jp Jt κ t p)
    (M := fun p t ↦ 1 - Jp p t) (φ := φ) hc_fast hκ (by positivity) hL_h hB_t hB_h hfast
    hh_lip hε.1 hε.2 (div_mul_cancel₀ c_fast hdenom.ne').le hCp_eq hCu_eq hBh hu_cont hp0 hu0
    hu_d hdh hφ_cont hφ0 hφ_dini hp_le_φ

private lemma hasDerivWithinAt_comp_of_hasFDerivAt
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    (hc_fderiv : ∀ (x : JointState d n) (t : ℝ),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t)))
        (x, t))
    (γ γ' : ℝ → JointState d n) (t : ℝ)
    (hγ : HasDerivWithinAt γ (γ' t) (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ c (γ s) s)
      ((Jp (γ t) t).toEuclideanLin (γ' t) + Jt (γ t) t) (Set.Ici 0) t := by
  have hpair : HasDerivWithinAt (fun s ↦ (γ s, s)) (γ' t, (1 : ℝ)) (Set.Ici 0) t :=
    hγ.prodMk (hasDerivWithinAt_id t (Set.Ici 0))
  have hcomp := (hc_fderiv (γ t) t).comp_hasDerivWithinAt (f := fun s ↦ (γ s, s)) t hpair
  rwa [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] at hcomp

/-- Uniform $O(\epsilon)$ singular perturbation convergence derived from joint Fréchet
differentiability of `c : JointState d n × ℝ → JointState d n` (Theorem `th: main result`,
Part 2). -/
theorem tvdSP_uniform_approx_tvdC_of_hasFDerivAt
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n}
    {κ c_fast L_M L_Phi L_h B_t : ℝ}
    (hκ : 0 < κ) (hc_fast : 0 < c_fast) (hL_M : 0 < L_M)
    (hL_Phi : 0 ≤ L_Phi) (hL_h : 0 ≤ L_h) (hB_t : 0 ≤ B_t)
    (hinv : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t → IsUnit (1 - Jp p t).det)
    (hfast : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t →
      ∀ v : JointState d n,
        c_fast * ‖v‖ ^ 2 ≤ ⟪((1 - Jp p t)ᵀ * (1 - Jp p t)).toEuclideanLin v, v⟫)
    (hM_op : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t →
      ∀ v : JointState d n, ‖(1 - Jp p t).toEuclideanLin v‖ ≤ L_M * ‖v‖)
    (hPhi_invLip : ∀ (t : ℝ), 0 ≤ t → ∀ p₁ p₂ : JointState d n,
      ‖p₁ - p₂‖ ≤ L_Phi * ‖(p₁ - c p₁ t) - (p₂ - c p₂ t)‖)
    (hh_lip : ∀ (t : ℝ), 0 ≤ t → ∀ p₁ p₂ : JointState d n,
      ‖tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂‖ ≤ L_h * ‖p₁ - p₂‖)
    (hc_fderiv : ∀ (x : JointState d n) (t : ℝ),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t)))
        (x, t)) :
    ∃ ε_star > (0 : ℝ), ∀ {B_h : ℝ}, 0 ≤ B_h → ∀ p₀ u₀ : JointState d n,
      ∃ C_p ≥ (0 : ℝ), ∃ C_u ≥ (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_star,
        ∀ (p_bar p u : ℝ → JointState d n),
          IsTvdCSolution c Jp Jt κ p₀ p_bar →
          (∀ t ≥ (0 : ℝ), ‖tvdCField c Jp Jt κ t (p_bar t)‖ ≤ B_h) →
          IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u →
          (∃ dh_dt : ℝ → JointState d n, ∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt (fun s ↦ tvdCField c Jp Jt κ s (p s)) (dh_dt t) (Set.Ici 0) t ∧
            ‖dh_dt t‖ ≤ L_h * ‖u t‖ + B_t) →
          (∀ t ≥ (0 : ℝ), ‖p t - p_bar t‖ ≤ C_p * ε) ∧
          (∀ t ≥ (0 : ℝ),
            ‖u t - tvdCField c Jp Jt κ t (p t)‖ ≤
              ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖ * Real.exp (-(c_fast / (2 * ε)) * t) + C_u * ε) ∧
          (∀ t_b > (0 : ℝ), ∀ t ≥ t_b,
            ‖u t - tvdCField c Jp Jt κ t (p_bar t)‖ ≤
              ((2 * ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖) / (c_fast * t_b) + C_u + L_h * C_p) * ε) :=
  tvdSP_uniform_approx_tvdC hκ hc_fast hL_M hL_Phi hL_h hB_t hinv hfast hM_op
    hPhi_invLip hh_lip (hasDerivWithinAt_comp_of_hasFDerivAt hc_fderiv)

private lemma transpose_mul_self_toEuclideanLin_inner {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (v : EuclideanSpace ℝ m) :
    ⟪(Aᵀ * A).toEuclideanLin v, v⟫ = ‖A.toEuclideanLin v‖ ^ 2 := by
  have hct : Aᴴ = Aᵀ := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]
  rw [mul_toEuclideanLin_apply, ← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

private lemma isUnit_det_one_sub_of_coercive {J : JointMatrix d n} {ρ : ℝ} (h1ρ : 0 < 1 - ρ)
    (hcoerc : ∀ v : JointState d n, (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - J).toEuclideanLin v, v⟫) :
    IsUnit (1 - J).det := by
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hlin : (1 - J).toEuclideanLin (WithLp.toLp 2 v) = 0 := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    change (Matrix.toEuclideanCLM (n := Fin n × Fin d) (𝕜 := ℝ) (1 - J)) (WithLp.toLp 2 v) = 0
    rw [Matrix.toEuclideanCLM_toLp, hv_eq]; rfl
  have hco := hcoerc (WithLp.toLp 2 v)
  rw [hlin, inner_zero_left] at hco
  have hnorm0 : ‖WithLp.toLp 2 v‖ = 0 := by
    by_contra hne
    linarith [mul_pos h1ρ (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))]
  exact hv_ne (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0))

private lemma phi_invLip_of_coercive {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {ρ t : ℝ} (h1ρ : 0 < 1 - ρ)
    (hc_fderiv : ∀ (x : JointState d n) (t : ℝ),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t)))
        (x, t))
    (hJp_coerc : ∀ (p : JointState d n) (v : JointState d n),
      (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - Jp p t).toEuclideanLin v, v⟫)
    (p₁ p₂ : JointState d n) :
    ‖p₁ - p₂‖ ≤ (1 - ρ)⁻¹ * ‖(p₁ - c p₁ t) - (p₂ - c p₂ t)‖ := by
  by_cases h0 : p₁ - p₂ = 0
  · rw [h0, norm_zero]; positivity
  · let γ : ℝ → JointState d n := fun s ↦ p₂ + s • (p₁ - p₂)
    let g : ℝ → ℝ := fun s ↦ ⟪γ s - c (γ s) t, p₁ - p₂⟫
    have hg_d : ∀ s : ℝ,
        HasDerivAt g ⟪(1 - Jp (γ s) t).toEuclideanLin (p₁ - p₂), p₁ - p₂⟫ s := fun s ↦ by
      have hγ : HasDerivAt γ (p₁ - p₂) s := by
        simpa [γ, one_smul] using ((hasDerivAt_id s).smul_const (p₁ - p₂)).const_add p₂
      have hpair : HasDerivAt (fun τ ↦ (γ τ, t)) (p₁ - p₂, (0 : ℝ)) s :=
        hγ.prodMk (hasDerivAt_const s t)
      have hc_d := (hc_fderiv (γ s) t).comp_hasDerivAt s hpair
      rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        zero_smul, add_zero] at hc_d
      simpa [g, sub_toEuclideanLin_apply, one_toEuclideanLin_apply] using
        (hγ.sub hc_d).inner ℝ (hasDerivAt_const s (p₁ - p₂))
    obtain ⟨s, _, hs_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ ⟪(1 - Jp (γ s) t).toEuclideanLin (p₁ - p₂), p₁ - p₂⟫) zero_lt_one
      (fun τ _ ↦ (hg_d τ).continuousAt.continuousWithinAt) (fun τ _ ↦ hg_d τ)
    have hg10 : g 1 - g 0 = ⟪(p₁ - c p₁ t) - (p₂ - c p₂ t), p₁ - p₂⟫ := by
      dsimp [g, γ]; simp only [zero_smul, add_zero, one_smul, add_sub_cancel]
      exact (inner_sub_left _ _ _).symm
    have hco : (1 - ρ) * ‖p₁ - p₂‖ ^ 2 ≤ ⟪(p₁ - c p₁ t) - (p₂ - c p₂ t), p₁ - p₂⟫ := by
      rw [← hg10, ← (by simpa [sub_zero, div_one] using hs_eq :
        ⟪(1 - Jp (γ s) t).toEuclideanLin (p₁ - p₂), p₁ - p₂⟫ = g 1 - g 0)]
      exact hJp_coerc (γ s) (p₁ - p₂)
    have hcs := real_inner_le_norm ((p₁ - c p₁ t) - (p₂ - c p₂ t)) (p₁ - p₂)
    have hlin : (1 - ρ) * ‖p₁ - p₂‖ ≤ ‖(p₁ - c p₁ t) - (p₂ - c p₂ t)‖ :=
      le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.mpr h0)
    rw [← div_eq_inv_mul, le_div_iff₀ h1ρ]; linarith

/-- Uniform $O(\epsilon)$ singular perturbation convergence specialized to the one-sided
Jacobian coercivity regime $\langle (I - J_p) v, v \rangle \ge (1 - \rho) \|v\|^2$ with
$\rho < 1$ and $\|J_p\| \le M_J$, automatically deriving invertibility, normal-equation
coercivity $c_{\mathrm{fast}} = (1 - \rho)^2$, $L_M = 1 + M_J$, and inverse-Lipschitzness of
$\Phi(p, t) = p - c(p, t)$ with $L_\Phi = (1 - \rho)^{-1}$, with uniform threshold $\epsilon^* > 0$
independent of $B_h$ and $(p_0, u_0)$ (Theorem `th: main result`, Part 2). -/
theorem tvdSP_uniform_approx_of_jacobian_lt_one
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n}
    {κ ρ M_J L_h B_t : ℝ}
    (hκ : 0 < κ) (hρ_lt : ρ < 1) (hM_J : 0 ≤ M_J)
    (hL_h : 0 ≤ L_h) (hB_t : 0 ≤ B_t)
    (hc_fderiv : ∀ (x : JointState d n) (t : ℝ),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t)))
        (x, t))
    (hJp_coerc : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t →
      ∀ v : JointState d n, (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - Jp p t).toEuclideanLin v, v⟫)
    (hJp_op : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t →
      ∀ v : JointState d n, ‖(Jp p t).toEuclideanLin v‖ ≤ M_J * ‖v‖)
    (hh_lip : ∀ (t : ℝ), 0 ≤ t → ∀ p₁ p₂ : JointState d n,
      ‖tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂‖ ≤ L_h * ‖p₁ - p₂‖) :
    ∃ ε_star > (0 : ℝ), ∀ {B_h : ℝ}, 0 ≤ B_h → ∀ p₀ u₀ : JointState d n,
      ∃ C_p ≥ (0 : ℝ), ∃ C_u ≥ (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_star,
        ∀ (p_bar p u : ℝ → JointState d n),
          IsTvdCSolution c Jp Jt κ p₀ p_bar →
          (∀ t ≥ (0 : ℝ), ‖tvdCField c Jp Jt κ t (p_bar t)‖ ≤ B_h) →
          IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u →
          (∃ dh_dt : ℝ → JointState d n, ∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt (fun s ↦ tvdCField c Jp Jt κ s (p s)) (dh_dt t) (Set.Ici 0) t ∧
            ‖dh_dt t‖ ≤ L_h * ‖u t‖ + B_t) →
          (∀ t ≥ (0 : ℝ), ‖p t - p_bar t‖ ≤ C_p * ε) ∧
          (∀ t ≥ (0 : ℝ),
            ‖u t - tvdCField c Jp Jt κ t (p t)‖ ≤
              ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖ *
                Real.exp (-((1 - ρ) ^ 2 / (2 * ε)) * t) + C_u * ε) ∧
          (∀ t_b > (0 : ℝ), ∀ t ≥ t_b,
            ‖u t - tvdCField c Jp Jt κ t (p_bar t)‖ ≤
              ((2 * ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖) / ((1 - ρ) ^ 2 * t_b) +
                C_u + L_h * C_p) * ε) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hfast : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t → ∀ v : JointState d n,
      (1 - ρ) ^ 2 * ‖v‖ ^ 2 ≤ ⟪((1 - Jp p t)ᵀ * (1 - Jp p t)).toEuclideanLin v, v⟫ := by
    intro p t ht v
    rw [transpose_mul_self_toEuclideanLin_inner]
    by_cases hv : v = 0
    · simp [hv]
    · have h2 : (1 - ρ) * ‖v‖ ≤ ‖(1 - Jp p t).toEuclideanLin v‖ :=
        le_of_mul_le_mul_right (by linarith [(hJp_coerc p t ht v).trans (real_inner_le_norm _ _),
          show (1 - ρ) * ‖v‖ * ‖v‖ = (1 - ρ) * ‖v‖ ^ 2 by ring]) (norm_pos_iff.mpr hv)
      have hsq := pow_le_pow_left₀ (mul_nonneg h1ρ.le (norm_nonneg _)) h2 2
      linarith [show (1 - ρ) ^ 2 * ‖v‖ ^ 2 = ((1 - ρ) * ‖v‖) ^ 2 by ring]
  have hM_op : ∀ (p : JointState d n) (t : ℝ), 0 ≤ t → ∀ v : JointState d n,
      ‖(1 - Jp p t).toEuclideanLin v‖ ≤ (1 + M_J) * ‖v‖ := fun p t ht v ↦ by
    rw [sub_toEuclideanLin_apply, one_toEuclideanLin_apply]
    linarith [norm_sub_le v ((Jp p t).toEuclideanLin v), hJp_op p t ht v]
  exact tvdSP_uniform_approx_tvdC_of_hasFDerivAt hκ (sq_pos_of_pos h1ρ) (by positivity)
    (inv_nonneg.mpr h1ρ.le) hL_h hB_t
    (fun p t ht ↦ isUnit_det_one_sub_of_coercive h1ρ (hJp_coerc p t ht)) hfast hM_op
    (fun t ht p₁ p₂ ↦ phi_invLip_of_coercive h1ρ hc_fderiv (fun p v ↦ hJp_coerc p t ht v) p₁ p₂)
    hh_lip hc_fderiv

end UniformSingularPerturbation

end Papers.arxiv_2512_02163
