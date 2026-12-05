module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "On the transpositional
   relation for nonholonomic systems", arXiv:2506.15729 (v1), https://arxiv.org/abs/2506.15729.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15729.VariationalPrinciples

/-!
# Linear Kinematic Constraints and Transpositional Rules (`arXiv:2506.15729v1`, §§3.1–3.1.2)

This module formalizes Subsections 3.1–3.1.2 (`transp3arxive.tex:854-1061`) of Federico Talamucci,
*On the transpositional relation for nonholonomic systems* (`arXiv:2506.15729v1`).

## Main declarations

- `Papers.«arxiv-2506.15729».linearConstraint`,
  `Papers.«arxiv-2506.15729».velDeriv_linearConstraint`,
  `Papers.«arxiv-2506.15729».coordDeriv_linearConstraint`,
  `Papers.«arxiv-2506.15729».lagrangianDeriv_linearConstraint`,
  `Papers.«arxiv-2506.15729».transpositional_rule_linear`: general linear kinematic constraints
  `g_ν = ∑_j a_{ν, j}(q, t) v_j + b_ν(q, t)` (`\label{glin}`, `\label{transprellin}`).
- `Papers.«arxiv-2506.15729».explicitLinearAlpha`, `Papers.«arxiv-2506.15729».betaCoeff`,
  `Papers.«arxiv-2506.15729».gammaCoeff`,
  `Papers.«arxiv-2506.15729».cetaevVar_explicitLinear_eq_zero_iff`,
  `Papers.«arxiv-2506.15729».firstVar_explicitLinear_eq_zero_iff`,
  `Papers.«arxiv-2506.15729».transpositional_rule_explicitLinear`,
  `Papers.«arxiv-2506.15729».remark4_autonomous_explicitLinear`: explicit linear constraints
  (`\label{glinexpl}`, `\label{beta}`, `\label{gamma}`, `\label{trlinexpl}`, Remark 4).
- `Papers.«arxiv-2506.15729».linearHomogConstraint`,
  `Papers.«arxiv-2506.15729».transpositional_rule_linearHomog`,
  `Papers.«arxiv-2506.15729».remark5_parallel_skew_quadratic_zero`,
  `Papers.«arxiv-2506.15729».prop6_dim2_linearHomog`,
  `Papers.«arxiv-2506.15729».linearHomog_dim3_counterexample`: autonomous linear homogeneous
  constraints (`\label{glinaut}`, `\label{transprellinaut}`, Remark 5, Proposition 6, and a
  3-dimensional counterexample showing non-vanishing for `n > 2`).

## Source correspondence

- `transp3arxive.tex:857-880` (`\label{glin}`, `\label{transprellin}`): general linear kinematic
  constraints and their Lagrangian derivatives.
- `transp3arxive.tex:885-949` (`\label{glinexpl}`–`\label{linaut}`, Remark 4): explicit linear
  constraints, `β_{sr}^{m+ν}`, `γ_r^ν`, and autonomous reduction.
- `transp3arxive.tex:951-1061` (`\label{glinaut}`–`\label{conj}`, Remark 5, Proposition 6):
  autonomous linear homogeneous constraints, 2D vanishing, and `n > 2` counterexample.

See `README.md#formalization-notes` and `ErrataCounterexamples.lean` for documentation of minor
source typographical and index discrepancies.
-/

public section

namespace Papers.arxiv_2506_15729

open scoped InnerProductSpace

/-! ### Private Chain-Rule & Unfolding Helpers -/

private lemma alphaCoordDeriv_def {m κ : ℕ} (α : ExplicitAlpha m κ) (t : ℝ)
    (q : ConfigSpace (m + κ)) (vIndep : ConfigSpace m) (i : Fin (m + κ)) :
    alphaCoordDeriv α t q vIndep i =
      fderiv ℝ (fun x : ConfigSpace (m + κ) ↦ α t (x, vIndep)) q (EuclideanSpace.single i 1) :=
  rfl

private lemma alphaVelDeriv_def {m κ : ℕ} (α : ExplicitAlpha m κ) (t : ℝ)
    (q : ConfigSpace (m + κ)) (vIndep : ConfigSpace m) (r : Fin m) :
    alphaVelDeriv α t q vIndep r =
      fderiv ℝ (fun u : ConfigSpace m ↦ α t (q, u)) vIndep (EuclideanSpace.single r 1) :=
  rfl

private lemma alphaLagrangianDeriv_def {m κ : ℕ} (α : ExplicitAlpha m κ)
    (q : ℝ → ConfigSpace (m + κ)) (t : ℝ) (r : Fin m) :
    alphaLagrangianDeriv α q t r =
      deriv (fun s ↦ alphaVelDeriv α s (q s) (indepVelProj m κ (deriv q s)) r) t -
        alphaCoordDeriv α t (q t) (indepVelProj m κ (deriv q t)) (Fin.castAdd κ r) :=
  rfl

private lemma configTimeDeriv_eq_fderiv_prod {n : ℕ} (f : ConfigFunc n) (t : ℝ)
    (q : ConfigSpace n)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q)) :
    configTimeDeriv f t q =
      fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q) (1, 0) := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, q)) ((1 : ℝ), (0 : ConfigSpace n)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
  have hcomp : HasDerivAt ((fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) ∘ fun s : ℝ ↦ (s, q))
      (fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q) (1, 0)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hpath
  exact hcomp.deriv

private lemma configCoordDeriv_eq_fderiv_prod {n : ℕ} (f : ConfigFunc n) (t : ℝ)
    (q : ConfigSpace n) (i : Fin n)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q)) :
    configCoordDeriv f t q i =
      fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q) (0, EuclideanSpace.single i 1) :=
  congrArg (fun L : ConfigSpace n →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    (hf.hasFDerivAt.comp q (hasFDerivAt_prodMk_right t q)).fderiv

private lemma hasDerivAt_configFunc_traj {n : ℕ} {f : ConfigFunc n} {q : ℝ → ConfigSpace n}
    {t : ℝ} (hf : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q t))
    (hq : DifferentiableAt ℝ q t) :
    HasDerivAt (fun s : ℝ ↦ f s (q s))
      (configTimeDeriv f t (q t) +
        ∑ i : Fin n, configCoordDeriv f t (q t) i * deriv q t i) t := by
  set Φ : ℝ × ConfigSpace n → ℝ := fun p ↦ f p.1 p.2
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, q s)) ((1 : ℝ), deriv q t) t :=
    (hasDerivAt_id t).prodMk hq.hasDerivAt
  have hcomp : HasDerivAt (Φ ∘ fun s : ℝ ↦ (s, q s)) (fderiv ℝ Φ (t, q t) (1, deriv q t)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hpath
  have hcoord : fderiv ℝ Φ (t, q t) (0, deriv q t) =
      ∑ i : Fin n, configCoordDeriv f t (q t) i * deriv q t i := by
    have hcomp_q : fderiv ℝ (fun x : ConfigSpace n ↦ f t x) (q t) =
        (fderiv ℝ Φ (t, q t)).comp (ContinuousLinearMap.inr ℝ ℝ (ConfigSpace n)) :=
      (hf.hasFDerivAt.comp (q t) (hasFDerivAt_prodMk_right t (q t))).fderiv
    simpa [hcomp_q, configCoordDeriv_def] using
      clm_apply_eq_sum_single (fderiv ℝ (fun x : ConfigSpace n ↦ f t x) (q t)) (deriv q t)
  have hlin : fderiv ℝ Φ (t, q t) (1, deriv q t) =
      configTimeDeriv f t (q t) +
        ∑ i : Fin n, configCoordDeriv f t (q t) i * deriv q t i := by
    have hsplit : ((1 : ℝ), deriv q t) = ((1 : ℝ), (0 : ConfigSpace n)) + ((0 : ℝ), deriv q t) := by
      ext <;> simp
    rw [hsplit, map_add, configTimeDeriv_eq_fderiv_prod f t (q t) hf, hcoord]
  simpa [Φ, Function.comp_def, hlin] using hcomp

/-! ### 3.1 General Linear Kinematic Constraints (`\label{glin}`, `\label{transprellin}`) -/

/-- General linear kinematic constraint function
`g_ν(t, q, v) = ∑_{j=1}^n a_{ν, j}(t, q) v_j + b_ν(t, q)`
(`\label{glin}`, `transp3arxive.tex:195`, `857`). -/
noncomputable def linearConstraint {n κ : ℕ} (a : Fin κ → ℝ → ConfigSpace n → Fin n → ℝ)
    (b : Fin κ → ConfigFunc n) (ν : Fin κ) : StateFunc n :=
  fun t p ↦ (∑ j : Fin n, a ν t p.1 j * p.2 j) + b ν t p.1

lemma linearConstraint_def {n κ : ℕ} (a : Fin κ → ℝ → ConfigSpace n → Fin n → ℝ)
    (b : Fin κ → ConfigFunc n) (ν : Fin κ) :
    linearConstraint a b ν = fun t p ↦ (∑ j : Fin n, a ν t p.1 j * p.2 j) + b ν t p.1 := by
  unfold linearConstraint; rfl

@[simp]
lemma linearConstraint_apply {n κ : ℕ} (a : Fin κ → ℝ → ConfigSpace n → Fin n → ℝ)
    (b : Fin κ → ConfigFunc n) (ν : Fin κ) (t : ℝ) (p : ConfigSpace n × ConfigSpace n) :
    linearConstraint a b ν t p = (∑ j : Fin n, a ν t p.1 j * p.2 j) + b ν t p.1 := by
  unfold linearConstraint; rfl

/-- Velocity partial derivative `∂g_ν / ∂v_i = a_{ν, i}(t, q)` of a linear constraint. -/
theorem velDeriv_linearConstraint {n κ : ℕ} (a : Fin κ → ℝ → ConfigSpace n → Fin n → ℝ)
    (b : Fin κ → ConfigFunc n) (ν : Fin κ) (t : ℝ) (q v : ConfigSpace n) (i : Fin n) :
    velDeriv (linearConstraint a b ν) t q v i = a ν t q i := by
  have hsum_diff : DifferentiableAt ℝ (fun u : ConfigSpace n ↦ ∑ j : Fin n, a ν t q j * u j) v :=
    DifferentiableAt.fun_sum fun j _ ↦
      ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j).differentiableAt).const_mul (a ν t q j)
  rw [linearConstraint_def, velDeriv_add hsum_diff (differentiableAt_const (b ν t q))]
  have hb0 : velDeriv (fun s p ↦ b ν s p.1) t q v i = 0 := by simp [velDeriv_def]
  rw [hb0, add_zero, velDeriv_sum Finset.univ (fun j s p ↦ a ν s p.1 j * p.2 j) t q v
    (fun j _ ↦ ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j).differentiableAt).const_mul (a ν t q j))]
  have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      velDeriv (fun s p ↦ a ν s p.1 j * p.2 j) t q v i = if i = j then a ν t q j else 0 := by
    intro j _
    change velDeriv (fun _ p ↦ a ν t q j * p.2 j) t q v i = _
    have hpj : DifferentiableAt ℝ (fun u : ConfigSpace n ↦ u j) v :=
      (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j).differentiableAt
    rw [velDeriv_const_mul (a ν t q j) hpj i, velDeriv_proj]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hcongr]
  simp

/-- Četaev variation of a general linear kinematic constraint (`\label{dclin}`,
`transp3arxive.tex:280-283`): `δ^(c) (∑_j a_{ν, j} v_j + b_ν) = ∑_j a_{ν, j} δq_j`. -/
theorem cetaevVar_linearConstraint {n κ : ℕ} (a : Fin κ → ℝ → ConfigSpace n → Fin n → ℝ)
    (b : Fin κ → ConfigFunc n) (ν : Fin κ) (t : ℝ) (q v δq : ConfigSpace n) :
    cetaevVar (linearConstraint a b ν) t q v δq = ∑ j : Fin n, a ν t q j * δq j := by
  simp only [cetaevVar_def, velDeriv_linearConstraint]

/-- Coordinate partial derivative
`∂g_ν / ∂q_i = ∑_{j=1}^n (∂a_{ν, j} / ∂q_i) v_j + ∂b_ν / ∂q_i` of a linear constraint. -/
theorem coordDeriv_linearConstraint {n κ : ℕ} {a : Fin κ → ℝ → ConfigSpace n → Fin n → ℝ}
    {b : Fin κ → ConfigFunc n} {ν : Fin κ} {t : ℝ} {q v : ConfigSpace n}
    (ha : ∀ j : Fin n, DifferentiableAt ℝ (fun x ↦ a ν t x j) q)
    (hb : DifferentiableAt ℝ (fun x ↦ b ν t x) q) (i : Fin n) :
    coordDeriv (linearConstraint a b ν) t q v i =
      (∑ j : Fin n, configCoordDeriv (fun s x ↦ a ν s x j) t q i * v j) +
        configCoordDeriv (b ν) t q i := by
  have hsum_diff : DifferentiableAt ℝ (fun x : ConfigSpace n ↦ ∑ j : Fin n, a ν t x j * v j) q :=
    DifferentiableAt.fun_sum fun j _ ↦ (ha j).mul_const (v j)
  rw [linearConstraint_def, coordDeriv_add hsum_diff hb]
  congr 1
  rw [coordDeriv_sum Finset.univ (fun j s p ↦ a ν s p.1 j * p.2 j) t q v
    (fun j _ ↦ (ha j).mul_const (v j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : (fun x : ConfigSpace n ↦ a ν t x j * v j) = fun x ↦ v j * a ν t x j := by
    ext x; ring
  have hcd : coordDeriv (fun s p ↦ a ν s p.1 j * p.2 j) t q v i =
      v j * configCoordDeriv (fun s x ↦ a ν s x j) t q i := by
    simp only [coordDeriv_def, configCoordDeriv_def, hmul]
    rw [fderiv_const_mul (ha j) (v j)]
    rfl
  rw [hcd, mul_comm]

/-- Lagrangian derivative `𝒟_j g_ν` of a general linear constraint (`\label{transprellin}`,
`transp3arxive.tex:873-876`):
`𝒟_j g_ν = ∑_{i=1}^n (∂a_{ν, j}/∂q_i - ∂a_{ν, i}/∂q_j) v_i + ∂a_{ν, j}/∂t - ∂b_ν/∂q_j`. -/
theorem lagrangianDeriv_linearConstraint {n κ : ℕ} {a : Fin κ → ℝ → ConfigSpace n → Fin n → ℝ}
    {b : Fin κ → ConfigFunc n} {ν : Fin κ} {q : ℝ → ConfigSpace n} {t : ℝ}
    (ha : ∀ j : Fin n, DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ a ν p.1 p.2 j) (t, q t))
    (hb : DifferentiableAt ℝ (fun x ↦ b ν t x) (q t))
    (hq : DifferentiableAt ℝ q t) (j : Fin n) :
    lagrangianDeriv (linearConstraint a b ν) q t j =
      (∑ i : Fin n,
        (configCoordDeriv (fun s x ↦ a ν s x j) t (q t) i -
          configCoordDeriv (fun s x ↦ a ν s x i) t (q t) j) * deriv q t i) +
        configTimeDeriv (fun s x ↦ a ν s x j) t (q t) -
        configCoordDeriv (b ν) t (q t) j := by
  have haq : ∀ i : Fin n, DifferentiableAt ℝ (fun x ↦ a ν t x i) (q t) := fun i ↦
    (ha i).comp (q t) (differentiableAt_const t |>.prodMk differentiableAt_id)
  have hvel_eq : (fun s : ℝ ↦ velDeriv (linearConstraint a b ν) s (q s) (deriv q s) j) =
      fun s : ℝ ↦ a ν s (q s) j := by
    ext s; exact velDeriv_linearConstraint a b ν s (q s) (deriv q s) j
  have htr := (hasDerivAt_configFunc_traj (f := fun s x ↦ a ν s x j) (ha j) hq).deriv
  rw [lagrangianDeriv_def, hvel_eq, htr, coordDeriv_linearConstraint haq hb j]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Transpositional Rule for General Linear Constraints** (`\label{transprellin}`,
`transp3arxive.tex:860-878`). -/
theorem transpositional_rule_linear {n κ : ℕ} (a : Fin κ → ℝ → ConfigSpace n → Fin n → ℝ)
    (b : Fin κ → ConfigFunc n) (ν : Fin κ) (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (ha : ∀ j : Fin n, DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ a ν p.1 p.2 j) (t, q t))
    (hb : DifferentiableAt ℝ (fun x ↦ b ν t x) (q t))
    (hq : DifferentiableAt ℝ q t) (hδq : DifferentiableAt ℝ δq t) :
    firstVar (linearConstraint a b ν) t (q t) (deriv q t) (δq t) (δv t) -
        deriv (fun s ↦ cetaevVar (linearConstraint a b ν) s (q s) (deriv q s) (δq s)) t =
      (∑ j : Fin n, a ν t (q t) j * (δv t j - deriv (fun s ↦ δq s j) t)) -
        ∑ j : Fin n,
          ((∑ i : Fin n,
            (configCoordDeriv (fun s x ↦ a ν s x j) t (q t) i -
              configCoordDeriv (fun s x ↦ a ν s x i) t (q t) j) * deriv q t i) +
            configTimeDeriv (fun s x ↦ a ν s x j) t (q t) -
            configCoordDeriv (b ν) t (q t) j) * δq t j := by
  have hMom : ∀ i : Fin n,
      DifferentiableAt ℝ (fun s ↦ velDeriv (linearConstraint a b ν) s (q s) (deriv q s) i) t := by
    intro i
    have hvel_eq : (fun s : ℝ ↦ velDeriv (linearConstraint a b ν) s (q s) (deriv q s) i) =
        fun s : ℝ ↦ a ν s (q s) i := by
      ext s; exact velDeriv_linearConstraint a b ν s (q s) (deriv q s) i
    rw [hvel_eq]
    exact (hasDerivAt_configFunc_traj (f := fun s x ↦ a ν s x i) (ha i) hq).differentiableAt
  rw [transpositional_rule (linearConstraint a b ν) q δq δv t hMom hδq]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [velDeriv_linearConstraint]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [lagrangianDeriv_linearConstraint ha hb hq j]

/-! ### 3.1.1 Explicit Linear Kinematic Constraints and Remark 4
(`\label{glinexpl}`–`\label{linaut}`) -/

/-- Explicit linear right-hand side `α_ν(t, q, v_indep) = ∑_{r=1}^m ξ_{ν, r}(t, q) v_r + η_ν(t, q)`
(`\label{glinexpl}`, `transp3arxive.tex:887-889`). -/
noncomputable def explicitLinearAlpha {m κ : ℕ}
    (xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ)
    (eta : Fin κ → ConfigFunc (m + κ)) (ν : Fin κ) : ExplicitAlpha m κ :=
  fun t p ↦ (∑ r : Fin m, xi ν t p.1 r * p.2 r) + eta ν t p.1

lemma explicitLinearAlpha_def {m κ : ℕ}
    (xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ)
    (eta : Fin κ → ConfigFunc (m + κ)) (ν : Fin κ) :
    explicitLinearAlpha xi eta ν =
      fun t p ↦ (∑ r : Fin m, xi ν t p.1 r * p.2 r) + eta ν t p.1 := by
  unfold explicitLinearAlpha; rfl

@[simp]
lemma explicitLinearAlpha_apply {m κ : ℕ}
    (xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ)
    (eta : Fin κ → ConfigFunc (m + κ)) (ν : Fin κ) (t : ℝ)
    (p : ConfigSpace (m + κ) × ConfigSpace m) :
    explicitLinearAlpha xi eta ν t p = (∑ r : Fin m, xi ν t p.1 r * p.2 r) + eta ν t p.1 := by
  unfold explicitLinearAlpha; rfl

/-- Nonholonomic curvature / Voronec coefficients `β_{sr}^{m+ν}` (`\label{beta}`,
`transp3arxive.tex:903-908`). -/
noncomputable def betaCoeff {m κ : ℕ}
    (xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ) (ν : Fin κ) (t : ℝ)
    (q : ConfigSpace (m + κ)) (s r : Fin m) : ℝ :=
  configCoordDeriv (fun τ x ↦ xi ν τ x s) t q (Fin.castAdd κ r) -
    configCoordDeriv (fun τ x ↦ xi ν τ x r) t q (Fin.castAdd κ s) +
    ∑ μ : Fin κ,
      (configCoordDeriv (fun τ x ↦ xi ν τ x s) t q (Fin.natAdd m μ) * xi μ t q r -
        configCoordDeriv (fun τ x ↦ xi ν τ x r) t q (Fin.natAdd m μ) * xi μ t q s)

lemma betaCoeff_def {m κ : ℕ} (xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ)
    (ν : Fin κ) (t : ℝ) (q : ConfigSpace (m + κ)) (s r : Fin m) :
    betaCoeff xi ν t q s r =
      configCoordDeriv (fun τ x ↦ xi ν τ x s) t q (Fin.castAdd κ r) -
        configCoordDeriv (fun τ x ↦ xi ν τ x r) t q (Fin.castAdd κ s) +
        ∑ μ : Fin κ,
          (configCoordDeriv (fun τ x ↦ xi ν τ x s) t q (Fin.natAdd m μ) * xi μ t q r -
            configCoordDeriv (fun τ x ↦ xi ν τ x r) t q (Fin.natAdd m μ) * xi μ t q s) := by
  unfold betaCoeff; rfl

lemma betaCoeff_antisymm {m κ : ℕ} (xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ)
    (ν : Fin κ) (t : ℝ) (q : ConfigSpace (m + κ)) (s r : Fin m) :
    betaCoeff xi ν t q r s = -betaCoeff xi ν t q s r := by
  simp only [betaCoeff]
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_; ring

/-- Rheonomic explicit-linear coefficients `γ_r^ν` (`\label{gamma}`, `transp3arxive.tex:910-916`,
repaired with summation index `η_μ` in the last term). -/
noncomputable def gammaCoeff {m κ : ℕ}
    (xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ)
    (eta : Fin κ → ConfigFunc (m + κ)) (ν : Fin κ) (t : ℝ)
    (q : ConfigSpace (m + κ)) (r : Fin m) : ℝ :=
  configCoordDeriv (eta ν) t q (Fin.castAdd κ r) -
    configTimeDeriv (fun τ x ↦ xi ν τ x r) t q +
    ∑ μ : Fin κ,
      (configCoordDeriv (eta ν) t q (Fin.natAdd m μ) * xi μ t q r -
        configCoordDeriv (fun τ x ↦ xi ν τ x r) t q (Fin.natAdd m μ) * eta μ t q)

lemma gammaCoeff_def {m κ : ℕ} (xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ)
    (eta : Fin κ → ConfigFunc (m + κ)) (ν : Fin κ) (t : ℝ)
    (q : ConfigSpace (m + κ)) (r : Fin m) :
    gammaCoeff xi eta ν t q r =
      configCoordDeriv (eta ν) t q (Fin.castAdd κ r) -
        configTimeDeriv (fun τ x ↦ xi ν τ x r) t q +
        ∑ μ : Fin κ,
          (configCoordDeriv (eta ν) t q (Fin.natAdd m μ) * xi μ t q r -
            configCoordDeriv (fun τ x ↦ xi ν τ x r) t q (Fin.natAdd m μ) * eta μ t q) := by
  unfold gammaCoeff; rfl

private lemma alphaVelDeriv_explicitLinear {m κ : ℕ}
    (xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ)
    (eta : Fin κ → ConfigFunc (m + κ)) (ν : Fin κ) (t : ℝ)
    (q : ConfigSpace (m + κ)) (vIndep : ConfigSpace m) (r : Fin m) :
    alphaVelDeriv (explicitLinearAlpha xi eta ν) t q vIndep r = xi ν t q r := by
  have hsum_diff : DifferentiableAt ℝ (fun u : ConfigSpace m ↦ ∑ s : Fin m, xi ν t q s * u s)
      vIndep :=
    DifferentiableAt.fun_sum fun s _ ↦
      ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) s).differentiableAt).const_mul (xi ν t q s)
  simp only [alphaVelDeriv_def, explicitLinearAlpha_def]
  rw [fderiv_fun_add hsum_diff (differentiableAt_const (eta ν t q)), add_apply]
  have heta0 : fderiv ℝ (fun _ : ConfigSpace m ↦ eta ν t q) vIndep (EuclideanSpace.single r 1) =
      0 := by simp
  rw [heta0, add_zero, fderiv_fun_sum fun s _ ↦
    ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) s).differentiableAt).const_mul (xi ν t q s)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  have hcongr : ∀ s ∈ (Finset.univ : Finset (Fin m)),
      fderiv ℝ (fun u : ConfigSpace m ↦ xi ν t q s * u s) vIndep (EuclideanSpace.single r 1) =
        if r = s then xi ν t q s else 0 := by
    intro s _
    let proj : ConfigSpace m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m ↦ ℝ) s
    have hfun : (fun u : ConfigSpace m ↦ xi ν t q s * u s) = fun u ↦ xi ν t q s * proj u := rfl
    rw [hfun, fderiv_const_mul proj.differentiableAt (xi ν t q s), smul_apply, proj.fderiv]
    simp [proj, PiLp.proj_apply, PiLp.single_apply, eq_comm]
  rw [Finset.sum_congr rfl hcongr]
  simp

private lemma alphaCoordDeriv_explicitLinear {m κ : ℕ}
    {xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ}
    {eta : Fin κ → ConfigFunc (m + κ)} {ν : Fin κ} {t : ℝ}
    {q : ConfigSpace (m + κ)} {vIndep : ConfigSpace m}
    (hxi : ∀ s : Fin m, DifferentiableAt ℝ (fun x ↦ xi ν t x s) q)
    (heta : DifferentiableAt ℝ (fun x ↦ eta ν t x) q) (i : Fin (m + κ)) :
    alphaCoordDeriv (explicitLinearAlpha xi eta ν) t q vIndep i =
      (∑ s : Fin m, configCoordDeriv (fun τ x ↦ xi ν τ x s) t q i * vIndep s) +
        configCoordDeriv (eta ν) t q i := by
  have hsum_diff : DifferentiableAt ℝ
      (fun x : ConfigSpace (m + κ) ↦ ∑ s : Fin m, xi ν t x s * vIndep s) q :=
    DifferentiableAt.fun_sum fun s _ ↦ (hxi s).mul_const (vIndep s)
  simp only [alphaCoordDeriv_def, explicitLinearAlpha_def]
  rw [fderiv_fun_add hsum_diff heta, add_apply]
  congr 1
  rw [fderiv_fun_sum fun s _ ↦ (hxi s).mul_const (vIndep s)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmul : (fun x : ConfigSpace (m + κ) ↦ xi ν t x s * vIndep s) =
      fun x ↦ vIndep s * xi ν t x s := by ext x; ring
  rw [hmul, fderiv_const_mul (hxi s) (vIndep s)]
  simp [configCoordDeriv_def, mul_comm]

/-- Equivalence `(A)` for explicit linear constraints (`transp3arxive.tex:923`):
`δ^(c) g_ν = 0 ↔ δq_{m+ν} = ∑_{r=1}^m ξ_{ν, r}(t, q) δq_r`. -/
theorem cetaevVar_explicitLinear_eq_zero_iff {m κ : ℕ}
    (xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ)
    (eta : Fin κ → ConfigFunc (m + κ)) (ν : Fin κ) (t : ℝ)
    (q v δq : ConfigSpace (m + κ)) :
    cetaevVar (explicitConstraint (explicitLinearAlpha xi eta) ν) t q v δq = 0 ↔
      δq (Fin.natAdd m ν) = ∑ r : Fin m, xi ν t q r * δq (Fin.castAdd κ r) := by
  have hα : DifferentiableAt ℝ (fun u ↦ explicitLinearAlpha xi eta ν t (q, u))
      (indepVelProj m κ v) :=
    (DifferentiableAt.fun_sum fun r _ ↦
      ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) r).differentiableAt).const_mul (xi ν t q r)).add
      (differentiableAt_const (eta ν t q))
  rw [cetaevVar_explicitConstraint_eq_zero_iff hα δq]
  simp [alphaVelDeriv_explicitLinear]

/-- Equivalence `(B)` for explicit linear constraints (`transp3arxive.tex:925-930`, repaired):
`δ^(v) g_ν = 0 ↔ δv_{m+ν} = ∑_i (∑_r (∂ξ_{ν,r}/∂q_i) v_r + ∂η_ν/∂q_i) δq_i +
∑_r ξ_{ν,r} δv_r`. -/
theorem firstVar_explicitLinear_eq_zero_iff {m κ : ℕ}
    {xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ}
    {eta : Fin κ → ConfigFunc (m + κ)} {ν : Fin κ} {t : ℝ}
    {q v δq δv : ConfigSpace (m + κ)}
    (hxi : ∀ r : Fin m, DifferentiableAt ℝ (fun x ↦ xi ν t x r) q)
    (heta : DifferentiableAt ℝ (fun x ↦ eta ν t x) q) :
    firstVar (explicitConstraint (explicitLinearAlpha xi eta) ν) t q v δq δv = 0 ↔
      δv (Fin.natAdd m ν) =
        (∑ i : Fin (m + κ),
          ((∑ r : Fin m, configCoordDeriv (fun τ x ↦ xi ν τ x r) t q i * v (Fin.castAdd κ r)) +
            configCoordDeriv (eta ν) t q i) * δq i) +
          ∑ r : Fin m, xi ν t q r * δv (Fin.castAdd κ r) := by
  have hαq : DifferentiableAt ℝ
      (fun x ↦ explicitLinearAlpha xi eta ν t (x, indepVelProj m κ v)) q :=
    (DifferentiableAt.fun_sum fun r _ ↦ (hxi r).mul_const _).add heta
  have hαv : DifferentiableAt ℝ (fun u ↦ explicitLinearAlpha xi eta ν t (q, u))
      (indepVelProj m κ v) :=
    (DifferentiableAt.fun_sum fun r _ ↦
      ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) r).differentiableAt).const_mul (xi ν t q r)).add
      (differentiableAt_const (eta ν t q))
  rw [firstVar_explicitConstraint_eq_zero_iff hαq hαv δq δv]
  simp [alphaCoordDeriv_explicitLinear hxi heta, alphaVelDeriv_explicitLinear]

/-- **Transpositional Rule for Explicit Linear Constraints** (`\label{trlinexpl}`,
`transp3arxive.tex:893-899`). -/
theorem transpositional_rule_explicitLinear {m κ : ℕ}
    (xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ)
    (eta : Fin κ → ConfigFunc (m + κ)) (ν : Fin κ)
    (q δq δv : ℝ → ConfigSpace (m + κ)) (t : ℝ)
    (hxi : ∀ r : Fin m,
      DifferentiableAt ℝ (fun p : ℝ × ConfigSpace (m + κ) ↦ xi ν p.1 p.2 r) (t, q t))
    (heta : DifferentiableAt ℝ (fun x ↦ eta ν t x) (q t))
    (hq : DifferentiableAt ℝ q t) (hδq : DifferentiableAt ℝ δq t)
    (hConstr : ∀ μ : Fin κ,
      explicitConstraint (explicitLinearAlpha xi eta) μ t (q t, deriv q t) = 0)
    (hA : SatisfiesConditionA (explicitConstraint (explicitLinearAlpha xi eta))
      t (q t) (deriv q t) (δq t)) :
    firstVar (explicitConstraint (explicitLinearAlpha xi eta) ν) t (q t) (deriv q t)
        (δq t) (δv t) -
        deriv (fun τ ↦ cetaevVar (explicitConstraint (explicitLinearAlpha xi eta) ν) τ
          (q τ) (deriv q τ) (δq τ)) t =
      (δv t (Fin.natAdd m ν) - deriv (fun τ ↦ δq τ (Fin.natAdd m ν)) t) -
        (∑ r : Fin m, xi ν t (q t) r *
          (δv t (Fin.castAdd κ r) - deriv (fun τ ↦ δq τ (Fin.castAdd κ r)) t)) -
        (∑ r : Fin m, ∑ s : Fin m,
          betaCoeff xi ν t (q t) s r * deriv q t (Fin.castAdd κ s) * δq t (Fin.castAdd κ r)) -
        ∑ r : Fin m, gammaCoeff xi eta ν t (q t) r * δq t (Fin.castAdd κ r) := by
  have hxi_q : ∀ r : Fin m, DifferentiableAt ℝ (fun x ↦ xi ν t x r) (q t) := fun r ↦
    (hxi r).comp (q t) (differentiableAt_const t |>.prodMk differentiableAt_id)
  have hαq : DifferentiableAt ℝ
      (fun x ↦ explicitLinearAlpha xi eta ν t (x, indepVelProj m κ (deriv q t))) (q t) :=
    (DifferentiableAt.fun_sum fun r _ ↦ (hxi_q r).mul_const _).add heta
  have hαv : ∀ᶠ τ in nhds t,
      DifferentiableAt ℝ (fun u ↦ explicitLinearAlpha xi eta ν τ (q τ, u))
        (indepVelProj m κ (deriv q τ)) :=
    Filter.Eventually.of_forall fun τ ↦
      (DifferentiableAt.fun_sum fun r _ ↦
        ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) r).differentiableAt).const_mul (xi ν τ (q τ) r)).add
        (differentiableAt_const (eta ν τ (q τ)))
  have hMom : ∀ r : Fin m,
      DifferentiableAt ℝ (fun τ ↦ alphaVelDeriv (explicitLinearAlpha xi eta ν) τ (q τ)
        (indepVelProj m κ (deriv q τ)) r) t := by
    intro r
    have heq : (fun τ ↦ alphaVelDeriv (explicitLinearAlpha xi eta ν) τ (q τ)
        (indepVelProj m κ (deriv q τ)) r) = fun τ ↦ xi ν τ (q τ) r := by
      ext τ; exact alphaVelDeriv_explicitLinear xi eta ν τ (q τ) _ r
    rw [heq]
    exact (hasDerivAt_configFunc_traj (f := fun τ x ↦ xi ν τ x r) (hxi r) hq).differentiableAt
  rw [transpositional_rule_explicitConstraint (explicitLinearAlpha xi eta) ν q δq δv t
    hαq hαv hMom hδq]
  simp only [alphaVelDeriv_explicitLinear]
  have hdep_v : ∀ μ : Fin κ, deriv q t (Fin.natAdd m μ) =
      (∑ s : Fin m, xi μ t (q t) s * deriv q t (Fin.castAdd κ s)) + eta μ t (q t) := by
    intro μ
    have h0 := hConstr μ
    simp only [explicitConstraint_def, explicitLinearAlpha_apply, indepVelProj_apply] at h0
    linarith
  have hdep_δq : ∀ μ : Fin κ, δq t (Fin.natAdd m μ) =
      ∑ r : Fin m, xi μ t (q t) r * δq t (Fin.castAdd κ r) := fun μ ↦
    (cetaevVar_explicitLinear_eq_zero_iff xi eta μ t (q t) (deriv q t) (δq t)).mp (hA μ)
  have h1 : (∑ r : Fin m, alphaLagrangianDeriv (explicitLinearAlpha xi eta ν) q t r *
      δq t (Fin.castAdd κ r)) =
      ∑ r : Fin m,
        ((∑ s : Fin m,
            (configCoordDeriv (fun τ x ↦ xi ν τ x r) t (q t) (Fin.castAdd κ s) -
              configCoordDeriv (fun τ x ↦ xi ν τ x s) t (q t) (Fin.castAdd κ r) +
              ∑ μ : Fin κ,
                configCoordDeriv (fun τ x ↦ xi ν τ x r) t (q t) (Fin.natAdd m μ) * xi μ t (q t) s) *
              deriv q t (Fin.castAdd κ s)) +
          (configTimeDeriv (fun τ x ↦ xi ν τ x r) t (q t) -
            configCoordDeriv (eta ν) t (q t) (Fin.castAdd κ r) +
            ∑ μ : Fin κ,
              configCoordDeriv (fun τ x ↦ xi ν τ x r) t (q t) (Fin.natAdd m μ) * eta μ t (q t))) *
        δq t (Fin.castAdd κ r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have heq : (fun τ ↦ alphaVelDeriv (explicitLinearAlpha xi eta ν) τ (q τ)
        (indepVelProj m κ (deriv q τ)) r) = fun τ ↦ xi ν τ (q τ) r := by
      ext τ; exact alphaVelDeriv_explicitLinear xi eta ν τ (q τ) _ r
    rw [alphaLagrangianDeriv_def, heq,
      (hasDerivAt_configFunc_traj (f := fun τ x ↦ xi ν τ x r) (hxi r) hq).deriv,
      Fin.sum_univ_add, alphaCoordDeriv_explicitLinear hxi_q heta (Fin.castAdd κ r)]
    simp only [indepVelProj_apply, hdep_v]
    congr 1
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, add_mul, sub_mul,
      Finset.sum_mul, Finset.sum_sub_distrib]
    have hswap : (∑ μ : Fin κ, ∑ s : Fin m,
        configCoordDeriv (fun τ x ↦ xi ν τ x r) t (q t) (Fin.natAdd m μ) *
          (xi μ t (q t) s * deriv q t (Fin.castAdd κ s))) =
        ∑ s : Fin m, ∑ μ : Fin κ,
          configCoordDeriv (fun τ x ↦ xi ν τ x r) t (q t) (Fin.natAdd m μ) * xi μ t (q t) s *
            deriv q t (Fin.castAdd κ s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
    rw [hswap]
    ring
  have h2 : (∑ μ : Fin κ, alphaCoordDeriv (explicitLinearAlpha xi eta ν) t (q t)
      (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) * δq t (Fin.natAdd m μ)) =
      ∑ r : Fin m,
        ((∑ s : Fin m, ∑ μ : Fin κ,
            configCoordDeriv (fun τ x ↦ xi ν τ x s) t (q t) (Fin.natAdd m μ) * xi μ t (q t) r *
              deriv q t (Fin.castAdd κ s)) +
          ∑ μ : Fin κ,
            configCoordDeriv (eta ν) t (q t) (Fin.natAdd m μ) * xi μ t (q t) r) *
        δq t (Fin.castAdd κ r) := by
    simp_rw [alphaCoordDeriv_explicitLinear hxi_q heta, indepVelProj_apply, hdep_δq,
      add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      have hswap1 : (∑ s : Fin m, ∑ μ : Fin κ, ∑ r : Fin m,
          configCoordDeriv (fun τ x ↦ xi ν τ x s) t (q t) (Fin.natAdd m μ) *
            deriv q t (Fin.castAdd κ s) * (xi μ t (q t) r * δq t (Fin.castAdd κ r))) =
          ∑ s : Fin m, ∑ r : Fin m, ∑ μ : Fin κ,
            configCoordDeriv (fun τ x ↦ xi ν τ x s) t (q t) (Fin.natAdd m μ) * xi μ t (q t) r *
              deriv q t (Fin.castAdd κ s) * δq t (Fin.castAdd κ r) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
      rw [hswap1, Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [h1, h2]
  have hcomb : (∑ r : Fin m,
      ((∑ s : Fin m,
          (configCoordDeriv (fun τ x ↦ xi ν τ x r) t (q t) (Fin.castAdd κ s) -
            configCoordDeriv (fun τ x ↦ xi ν τ x s) t (q t) (Fin.castAdd κ r) +
            ∑ μ : Fin κ,
              configCoordDeriv (fun τ x ↦ xi ν τ x r) t (q t) (Fin.natAdd m μ) * xi μ t (q t) s) *
            deriv q t (Fin.castAdd κ s)) +
        (configTimeDeriv (fun τ x ↦ xi ν τ x r) t (q t) -
          configCoordDeriv (eta ν) t (q t) (Fin.castAdd κ r) +
          ∑ μ : Fin κ,
            configCoordDeriv (fun τ x ↦ xi ν τ x r) t (q t) (Fin.natAdd m μ) * eta μ t (q t))) *
      δq t (Fin.castAdd κ r)) -
      (∑ r : Fin m,
        ((∑ s : Fin m, ∑ μ : Fin κ,
            configCoordDeriv (fun τ x ↦ xi ν τ x s) t (q t) (Fin.natAdd m μ) * xi μ t (q t) r *
              deriv q t (Fin.castAdd κ s)) +
          ∑ μ : Fin κ,
            configCoordDeriv (eta ν) t (q t) (Fin.natAdd m μ) * xi μ t (q t) r) *
        δq t (Fin.castAdd κ r)) =
      -(∑ r : Fin m, ∑ s : Fin m,
          betaCoeff xi ν t (q t) s r * deriv q t (Fin.castAdd κ s) * δq t (Fin.castAdd κ r)) -
        ∑ r : Fin m, gammaCoeff xi eta ν t (q t) r * δq t (Fin.castAdd κ r) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [betaCoeff, gammaCoeff, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  linarith

/-- **Remark 4 (`transp3arxive.tex:936-949`)**: when `ξ` is time-independent and `η = 0`, all
coefficients `γ_r^ν` vanish; under `(A)`, `(B)`, and `(C_1)`,
`δv_{m+ν} - d/dt δq_{m+ν} = ∑_{r, s} β_{sr}^{m+ν} v_s δq_r = -∑_{r, s} β_{rs}^{m+ν} v_s δq_r`. -/
theorem remark4_autonomous_explicitLinear {m κ : ℕ}
    (xi0 : Fin κ → ConfigSpace (m + κ) → Fin m → ℝ) (ν : Fin κ)
    (q δq δv : ℝ → ConfigSpace (m + κ)) (t : ℝ)
    (hxi : ∀ r : Fin m, DifferentiableAt ℝ (fun x ↦ xi0 ν x r) (q t))
    (hq : DifferentiableAt ℝ q t) (hδq : DifferentiableAt ℝ δq t)
    (hConstr : ∀ μ : Fin κ,
      explicitConstraint (explicitLinearAlpha (fun μ _ ↦ xi0 μ) (fun _ _ _ ↦ 0)) μ t
        (q t, deriv q t) = 0)
    (hA : ∀ᶠ τ in nhds t,
      SatisfiesConditionA (explicitConstraint (explicitLinearAlpha (fun μ _ ↦ xi0 μ)
        (fun _ _ _ ↦ 0))) τ (q τ) (deriv q τ) (δq τ))
    (hB : SatisfiesConditionB (explicitConstraint (explicitLinearAlpha (fun μ _ ↦ xi0 μ)
        (fun _ _ _ ↦ 0))) t (q t) (deriv q t) (δq t) (δv t))
    (hC1 : SatisfiesConditionC1 δq δv t) :
    (∀ r : Fin m, gammaCoeff (fun μ _ ↦ xi0 μ) (fun _ _ _ ↦ 0) ν t (q t) r = 0) ∧
      δv t (Fin.natAdd m ν) - deriv (fun τ ↦ δq τ (Fin.natAdd m ν)) t =
        ∑ r : Fin m, ∑ s : Fin m,
          betaCoeff (fun μ _ ↦ xi0 μ) ν t (q t) s r *
            deriv q t (Fin.castAdd κ s) * δq t (Fin.castAdd κ r) := by
  let xi : Fin κ → ℝ → ConfigSpace (m + κ) → Fin m → ℝ := fun μ _ ↦ xi0 μ
  let eta : Fin κ → ConfigFunc (m + κ) := fun _ _ _ ↦ 0
  have hgamma : ∀ r : Fin m, gammaCoeff xi eta ν t (q t) r = 0 := fun r ↦ by
    simp [gammaCoeff, xi, eta, configCoordDeriv_def, configTimeDeriv_def]
  refine ⟨hgamma, ?_⟩
  have hsnd : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace (m + κ) ↦ p.2) (t, q t) :=
    differentiableAt_snd
  have hxi_prod : ∀ r : Fin m,
      DifferentiableAt ℝ (fun p : ℝ × ConfigSpace (m + κ) ↦ xi ν p.1 p.2 r) (t, q t) := fun r ↦
    ((hxi r).comp (t, q t) hsnd :
      DifferentiableAt ℝ ((fun x ↦ xi0 ν x r) ∘ fun p : ℝ × ConfigSpace (m + κ) ↦ p.2) (t, q t))
  have htr := transpositional_rule_explicitLinear xi eta ν q δq δv t
    hxi_prod (differentiableAt_const (0 : ℝ)) hq hδq hConstr hA.self_of_nhds
  have hev_c : (fun τ ↦ cetaevVar (explicitConstraint (explicitLinearAlpha xi eta) ν) τ
      (q τ) (deriv q τ) (δq τ)) =ᶠ[nhds t] fun _ ↦ 0 := by
    filter_upwards [hA] with τ hτ; exact hτ ν
  rw [hB ν, hev_c.deriv_eq, deriv_const, sub_zero] at htr
  have hC1_sum : (∑ r : Fin m, xi ν t (q t) r *
      (δv t (Fin.castAdd κ r) - deriv (fun τ ↦ δq τ (Fin.castAdd κ r)) t)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hC1 r, mul_zero]
  have hgamma_sum : (∑ r : Fin m, gammaCoeff xi eta ν t (q t) r * δq t (Fin.castAdd κ r)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hgamma r, zero_mul]
  rw [hC1_sum, hgamma_sum] at htr
  linarith

/-! ### 3.1.2 Linear Homogeneous Autonomous Constraints, Remark 5, and Proposition 6 -/

/-- Autonomous linear homogeneous constraint function
`g_ν(t, q, v) = ∑_{j=1}^n a_{ν, j}(q) v_j` (`\label{glinaut}`, `transp3arxive.tex:954-956`). -/
noncomputable def linearHomogConstraint {n κ : ℕ} (a : Fin κ → ConfigSpace n → Fin n → ℝ)
    (ν : Fin κ) : StateFunc n :=
  fun _ p ↦ ∑ j : Fin n, a ν p.1 j * p.2 j

lemma linearHomogConstraint_def {n κ : ℕ} (a : Fin κ → ConfigSpace n → Fin n → ℝ) (ν : Fin κ) :
    linearHomogConstraint a ν = fun _ p ↦ ∑ j : Fin n, a ν p.1 j * p.2 j := by
  unfold linearHomogConstraint; rfl

@[simp]
lemma linearHomogConstraint_apply {n κ : ℕ} (a : Fin κ → ConfigSpace n → Fin n → ℝ)
    (ν : Fin κ) (t : ℝ) (p : ConfigSpace n × ConfigSpace n) :
    linearHomogConstraint a ν t p = ∑ j : Fin n, a ν p.1 j * p.2 j := by
  unfold linearHomogConstraint; rfl

lemma linearHomogConstraint_eq_linearConstraint {n κ : ℕ}
    (a : Fin κ → ConfigSpace n → Fin n → ℝ) (ν : Fin κ) :
    linearHomogConstraint a ν = linearConstraint (fun μ _ ↦ a μ) (fun _ _ _ ↦ 0) ν := by
  ext t p; simp

/-- **Transpositional Rule for Autonomous Linear Homogeneous Constraints**
(`\label{transprellinaut}`, `transp3arxive.tex:960-975`). -/
theorem transpositional_rule_linearHomog {n κ : ℕ} (a : Fin κ → ConfigSpace n → Fin n → ℝ)
    (ν : Fin κ) (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (ha : ∀ j : Fin n, DifferentiableAt ℝ (fun x ↦ a ν x j) (q t))
    (hq : DifferentiableAt ℝ q t) (hδq : DifferentiableAt ℝ δq t) :
    firstVar (linearHomogConstraint a ν) t (q t) (deriv q t) (δq t) (δv t) -
        deriv (fun s ↦ cetaevVar (linearHomogConstraint a ν) s (q s) (deriv q s) (δq s)) t =
      (∑ j : Fin n, a ν (q t) j * (δv t j - deriv (fun s ↦ δq s j) t)) -
        ∑ j : Fin n,
          (∑ i : Fin n,
            (configCoordDeriv (fun _ x ↦ a ν x j) t (q t) i -
              configCoordDeriv (fun _ x ↦ a ν x i) t (q t) j) * deriv q t i) * δq t j := by
  rw [linearHomogConstraint_eq_linearConstraint]
  have hsnd : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ p.2) (t, q t) :=
    differentiableAt_snd
  have ha_prod : ∀ j : Fin n,
      DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ a ν p.2 j) (t, q t) := fun j ↦
    ((ha j).comp (t, q t) hsnd :
      DifferentiableAt ℝ ((fun x ↦ a ν x j) ∘ fun p : ℝ × ConfigSpace n ↦ p.2) (t, q t))
  have htr := transpositional_rule_linear (fun μ _ ↦ a μ) (fun _ _ _ ↦ 0) ν q δq δv t
    ha_prod (differentiableAt_const (0 : ℝ)) hq hδq
  have ht0 : ∀ j : Fin n, configTimeDeriv (fun _ x ↦ a ν x j) t (q t) = 0 := fun _ ↦ by
    simp [configTimeDeriv_def]
  have hb0 : ∀ j : Fin n, configCoordDeriv (fun _ _ ↦ (0 : ℝ)) t (q t) j = 0 := fun _ ↦ by
    simp [configCoordDeriv_def]
  simp only [ht0, hb0, add_zero, sub_zero] at htr
  exact htr

/-- **Remark 5 (`transp3arxive.tex:1018-1026`)**: if `A` is a skew-symmetric `n × n` matrix
(`Aᵀ = -A`) and `v₁, v₂` are linearly dependent in `ℝ^n`, then `v₁ᵀ A v₂ = 0`. -/
theorem remark5_parallel_skew_quadratic_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (v₁ v₂ : ConfigSpace n)
    (hdep : ¬ LinearIndependent ℝ ![v₁, v₂]) :
    ∑ i : Fin n, ∑ j : Fin n, v₁ i * A i j * v₂ j = 0 := by
  have hskew : ∀ i j : Fin n, A j i = -A i j := fun i j ↦ by
    have hij := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using hij
  have hdiag : ∀ w : ConfigSpace n, ∑ i : Fin n, ∑ j : Fin n, w i * A i j * w j = 0 := by
    intro w
    set S := ∑ i : Fin n, ∑ j : Fin n, w i * A i j * w j
    have hswap : S = -S := by
      calc
        S = ∑ j : Fin n, ∑ i : Fin n, w i * A i j * w j := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, -(w i * A i j * w j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hskew i j]; ring
        _ = -S := by simp [S, Finset.sum_neg_distrib]
    linarith
  rw [LinearIndependent.pair_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨s, r, hlin, hne⟩
  by_cases hr : r = 0
  · subst hr
    have hs : s ≠ 0 := by intro hs0; subst hs0; simp at hne
    simp only [zero_smul, add_zero, smul_eq_zero, hs, false_or] at hlin
    subst hlin
    simp
  · have hv₂ : v₂ = (-s / r) • v₁ := by
      ext i
      have hi := congrArg (fun w : ConfigSpace n ↦ w i) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
      field_simp [hr]
      linarith
    rw [hv₂]
    calc
      ∑ i : Fin n, ∑ j : Fin n, v₁ i * A i j * ((-s / r) * v₁ j)
        = (-s / r) * ∑ i : Fin n, ∑ j : Fin n, v₁ i * A i j * v₁ j := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hdiag v₁, mul_zero]

/-- **Proposition 6 (`transp3arxive.tex:1031-1057`)**: for `n = 2`, if `a_ν(q) ≠ 0`,
`a_ν(q) · v = 0`, and `a_ν(q) · δq = 0`, then the skew-symmetric bilinear form
`∑_{i, j} (∂a_{ν, j}/∂q_i - ∂a_{ν, i}/∂q_j) v_i δq_j` vanishes identically. -/
theorem prop6_dim2_linearHomog {κ : ℕ} (a : Fin κ → ConfigSpace 2 → Fin 2 → ℝ) (ν : Fin κ)
    (t : ℝ) (q v δq : ConfigSpace 2)
    (ha_ne : ∃ j : Fin 2, a ν q j ≠ 0)
    (hv : ∑ j : Fin 2, a ν q j * v j = 0)
    (hδq : ∑ j : Fin 2, a ν q j * δq j = 0) :
    ∑ i : Fin 2, ∑ j : Fin 2,
      (configCoordDeriv (fun _ x ↦ a ν x j) t q i -
        configCoordDeriv (fun _ x ↦ a ν x i) t q j) * v i * δq j = 0 := by
  rw [Fin.sum_univ_two] at hv hδq
  have hdet : v 0 * δq 1 - v 1 * δq 0 = 0 := by
    have h0 : a ν q 0 * (v 0 * δq 1 - v 1 * δq 0) = 0 := by
      have hv0 : a ν q 0 * v 0 = -a ν q 1 * v 1 := by linarith
      have hd0 : a ν q 0 * δq 0 = -a ν q 1 * δq 1 := by linarith
      calc
        a ν q 0 * (v 0 * δq 1 - v 1 * δq 0)
          = (a ν q 0 * v 0) * δq 1 - (a ν q 0 * δq 0) * v 1 := by ring
        _ = (-a ν q 1 * v 1) * δq 1 - (-a ν q 1 * δq 1) * v 1 := by rw [hv0, hd0]
        _ = 0 := by ring
    have h1 : a ν q 1 * (v 0 * δq 1 - v 1 * δq 0) = 0 := by
      have hv1 : a ν q 1 * v 1 = -a ν q 0 * v 0 := by linarith
      have hd1 : a ν q 1 * δq 1 = -a ν q 0 * δq 0 := by linarith
      calc
        a ν q 1 * (v 0 * δq 1 - v 1 * δq 0)
          = (a ν q 1 * δq 1) * v 0 - (a ν q 1 * v 1) * δq 0 := by ring
        _ = (-a ν q 0 * δq 0) * v 0 - (-a ν q 0 * v 0) * δq 0 := by rw [hd1, hv1]
        _ = 0 := by ring
    rcases ha_ne with ⟨j, hj⟩
    fin_cases j
    · exact (mul_eq_zero.mp h0).resolve_left hj
    · exact (mul_eq_zero.mp h1).resolve_left hj
  simp only [Fin.sum_univ_two]
  calc
    (configCoordDeriv (fun _ x ↦ a ν x 0) t q 0 - configCoordDeriv (fun _ x ↦ a ν x 0) t q 0) *
          v 0 * δq 0 +
        (configCoordDeriv (fun _ x ↦ a ν x 1) t q 0 - configCoordDeriv (fun _ x ↦ a ν x 0) t q 1) *
          v 0 * δq 1 +
      ((configCoordDeriv (fun _ x ↦ a ν x 0) t q 1 - configCoordDeriv (fun _ x ↦ a ν x 1) t q 0) *
          v 1 * δq 0 +
        (configCoordDeriv (fun _ x ↦ a ν x 1) t q 1 - configCoordDeriv (fun _ x ↦ a ν x 1) t q 1) *
          v 1 * δq 1)
      = (configCoordDeriv (fun _ x ↦ a ν x 1) t q 0 - configCoordDeriv (fun _ x ↦ a ν x 0) t q 1) *
          (v 0 * δq 1 - v 1 * δq 0) := by ring
    _ = 0 := by rw [hdet, mul_zero]

/-- **Counterexample for `n > 2` (`transp3arxive.tex:1060`)**: in dimension `n = 3`, the contact
constraint `g_0(q, v) = v_2 - q_1 v_0` (`a_0(q) = (-q_1, 0, 1) ≠ 0`) admits orthogonal vectors
`v = (1, 0, q_1)` and `δq = (0, 1, 0)` with `a_0 · v = 0` and `a_0 · δq = 0`, yet the
skew-symmetric bilinear form evaluates to `1 ≠ 0`. -/
theorem linearHomog_dim3_counterexample (t : ℝ) (q : ConfigSpace 3) :
    let a : Fin 1 → ConfigSpace 3 → Fin 3 → ℝ := fun _ x ↦ ![-x 1, 0, 1]
    let v : ConfigSpace 3 := WithLp.toLp 2 ![1, 0, q 1]
    let δq : ConfigSpace 3 := WithLp.toLp 2 ![0, 1, 0]
    (∃ j : Fin 3, a 0 q j ≠ 0) ∧
      (∑ j : Fin 3, a 0 q j * v j = 0) ∧
      (∑ j : Fin 3, a 0 q j * δq j = 0) ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        (configCoordDeriv (fun _ x ↦ a 0 x j) t q i -
          configCoordDeriv (fun _ x ↦ a 0 x i) t q j) * v i * δq j) = 1 := by
  dsimp only
  refine ⟨⟨2, by simp⟩, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]
  · have ha0_1 : configCoordDeriv (fun _ (x : ConfigSpace 3) ↦ ![-x 1, 0, 1] 0) t q 1 = -1 := by
      let p1 : ConfigSpace 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
      have hfn : (fun x : ConfigSpace 3 ↦ (![-x 1, 0, 1] : Fin 3 → ℝ) 0) = ⇑(-p1) := by
        ext x; simp [p1, PiLp.proj_apply]
      rw [configCoordDeriv_def, hfn, (-p1).fderiv]
      simp [p1, PiLp.proj_apply]
    have ha1_0 : configCoordDeriv (fun _ (x : ConfigSpace 3) ↦ ![-x 1, 0, 1] 1) t q 0 = 0 := by
      have hfn : (fun x : ConfigSpace 3 ↦ (![-x 1, 0, 1] : Fin 3 → ℝ) 1) = fun _ ↦ 0 := by
        ext x; simp
      rw [configCoordDeriv_def, hfn]; simp
    have ha1_2 : configCoordDeriv (fun _ (x : ConfigSpace 3) ↦ ![-x 1, 0, 1] 1) t q 2 = 0 := by
      have hfn : (fun x : ConfigSpace 3 ↦ (![-x 1, 0, 1] : Fin 3 → ℝ) 1) = fun _ ↦ 0 := by
        ext x; simp
      rw [configCoordDeriv_def, hfn]; simp
    have ha2_1 : configCoordDeriv (fun _ (x : ConfigSpace 3) ↦ ![-x 1, 0, 1] 2) t q 1 = 0 := by
      have hfn : (fun x : ConfigSpace 3 ↦ (![-x 1, 0, 1] : Fin 3 → ℝ) 2) = fun _ ↦ 1 := by
        ext x; simp
      rw [configCoordDeriv_def, hfn]; simp
    simp only [Fin.sum_univ_three]
    rw [ha1_0, ha0_1, ha1_2, ha2_1]
    simp

end Papers.arxiv_2506_15729
