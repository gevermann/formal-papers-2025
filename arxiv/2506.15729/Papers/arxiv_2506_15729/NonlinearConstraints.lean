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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Kinematic Constraints (`arXiv:2506.15729v1`, §3.2)

This module formalizes Section 3.2 of Federico Talamucci, *On the transpositional relation for
nonholonomic systems* (`arXiv:2506.15729v1`), covering positive homogeneous kinematic constraints,
homogeneous polynomial constraints of degree two, and velocity-only constraints.

## Main declarations

- `Papers.«arxiv-2506.15729».IsVelPosHomogeneousOn`,
  `Papers.«arxiv-2506.15729».theorem1_euler_homogeneous_vel`,
  `Papers.«arxiv-2506.15729».euler_homogeneous_zero_locus`,
  `Papers.«arxiv-2506.15729».vel_and_disp_mem_cetaevSubspace_of_homogeneous`,
  `Papers.«arxiv-2506.15729».remark10_explicit_homogeneous_deg1`: positive homogeneity in
  generalized velocities (`\label{hom}`), Theorem 1 (Euler's homogeneous function theorem,
  `\label{eulero}`), the zero-locus identity (`\label{eulero0}`), joint membership of `v` and
  `δq` in the Četaev virtual displacement subspace (`\label{condhom}`), and Remark 10 for
  degree-`1` explicit constraints.
- `Papers.«arxiv-2506.15729».quadraticVelConstraint`,
  `Papers.«arxiv-2506.15729».velDeriv_quadraticVelConstraint`,
  `Papers.«arxiv-2506.15729».coordDeriv_quadraticVelConstraint`,
  `Papers.«arxiv-2506.15729».lagrangianDeriv_quadraticVelConstraint`,
  `Papers.«arxiv-2506.15729».transpositional_rule_quadraticVelConstraint`,
  `Papers.«arxiv-2506.15729».quadraticVel_not_identically_zero2_counterexample`,
  `Papers.«arxiv-2506.15729».llibre_quadratic_condition_implies_transp`: quadratic homogeneous
  constraints `g_ν = ∑_{i,k} γ_{i,k}^{(ν)}(q) v_i v_k`, their partial and Lagrangian derivatives,
  the expanded transpositional rule (`\label{transphom}`), an explicit non-integrable
  3-dimensional counterexample refuting the multiplier identity and `(C_0)` under `(AB)`, and
  Llibre's `κ × n` sufficiency condition for the matrix transpositional relation.
- `Papers.«arxiv-2506.15729».IsVelOnlyConstraint`,
  `Papers.«arxiv-2506.15729».coordDeriv_eq_zero_of_isVelOnly`,
  `Papers.«arxiv-2506.15729».firstVar_of_isVelOnly`,
  `Papers.«arxiv-2506.15729».lagrangianDeriv_of_isVelOnly`,
  `Papers.«arxiv-2506.15729».transpositional_rule_of_isVelOnly`,
  `Papers.«arxiv-2506.15729».velOnly_conditionAB_commutation_criterion`,
  `Papers.«arxiv-2506.15729».remark11_jourdain_condition`: velocity-only constraints
  (`\label{noq}`), their simplified transpositional rule (`\label{transprulenoq}`), the `(AB)`
  commutation criterion (`\label{zero2noq}`), and Remark 11 on Jourdain's condition.

## Source correspondence

- `transp3arxive.tex:1272-1323` (`\label{hom}`, `\label{eulero}`, `\label{eulero0}`,
  `\label{condhom}`, Theorem 1, Remark 10): positive homogeneous constraints.
- `transp3arxive.tex:1324-1396` (`\label{transphom}`): polynomial homogeneous constraints of
  degree `2`, counterexample to `D_j g_ν = ∑_μ ϱ_μ^{(ν)} (∂g_μ / ∂v_j)`, and Llibre's `κ × n`
  condition for `W_{i,j}`.
- `transp3arxive.tex:1397-1440` (`\label{noq}`, `\label{transprulenoq}`, `\label{zero2noq}`,
  Remark 11): constraints depending only on velocities and Jourdain's condition.

See `README.md#formalization-notes` and `ErrataCounterexamples.lean` for documentation of minor
source typographical and index discrepancies.
-/

public section

namespace Papers.arxiv_2506_15729

open scoped InnerProductSpace

/-! ### 3.2.1 Homogeneous Constraints (`\label{hom}`, Theorem 1, Remark 10) -/

/-- A set `C` in a real vector space is a positive cone if it is closed under positive scalar
multiplication. -/
@[expose]
def IsPosCone {E : Type*} [SMul ℝ E] (C : Set E) : Prop :=
  ∀ ⦃v : E⦄, v ∈ C → ∀ ⦃s : ℝ⦄, 0 < s → s • v ∈ C

/-- A scalar function `f` is positive homogeneous of degree `p` on `C` if
`f (s • v) = s ^ p * f v` for all `v ∈ C` and `s > 0`. -/
@[expose]
def IsPosHomogeneousOn {E : Type*} [SMul ℝ E] (p : ℝ) (C : Set E) (f : E → ℝ) : Prop :=
  ∀ ⦃v : E⦄, v ∈ C → ∀ ⦃s : ℝ⦄, 0 < s → f (s • v) = s ^ p * f v

private lemma IsPosHomogeneousOn.fderiv_apply_self_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} {C : Set E} {f : E → ℝ}
    (hhom : IsPosHomogeneousOn p C f) {v : E} (hv : v ∈ C)
    (hdiff : DifferentiableAt ℝ f v) :
    fderiv ℝ f v v = p * f v := by
  have hpath : HasDerivAt (fun s : ℝ ↦ s • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (s • v)) (fderiv ℝ f v v) 1 := by
    have h : HasFDerivAt f (fderiv ℝ f v) ((1 : ℝ) • v) := by
      rw [one_smul]
      exact hdiff.hasFDerivAt
    exact h.comp_hasDerivAt 1 hpath
  have hev : (fun s : ℝ ↦ f (s • v)) =ᶠ[nhds (1 : ℝ)] fun s ↦ s ^ p * f v := by
    filter_upwards [isOpen_Ioi.mem_nhds one_pos] with s hs
    exact hhom hv hs
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ p * f v) (p * f v) 1 := by
    have h := (Real.hasDerivAt_rpow_const (p := p) (x := (1 : ℝ)) (Or.inl one_ne_zero)).mul_const
      (f v)
    simpa using h
  exact hcomp.unique (hrpow.congr_of_eventuallyEq hev)

private lemma IsPosCone.isPosHomogeneousOn_iff_fderiv_apply_self_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} {C : Set E}
    (hC_cone : IsPosCone C) (hC_open : IsOpen C) {f : E → ℝ}
    (hdiff : DifferentiableOn ℝ f C) :
    IsPosHomogeneousOn p C f ↔ ∀ v ∈ C, fderiv ℝ f v v = p * f v := by
  refine ⟨fun hhom v hv ↦ hhom.fderiv_apply_self_real hv
    (hdiff.differentiableAt (hC_open.mem_nhds hv)), fun heuler v hv s hs ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ t ^ (-p) * f (t • v)
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have htv : t • v ∈ C := hC_cone hv ht_pos
    have hft : DifferentiableAt ℝ f (t • v) := hdiff.differentiableAt (hC_open.mem_nhds htv)
    have hpath : HasDerivAt (fun r : ℝ ↦ r • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    have hcomp : HasDerivAt (fun r : ℝ ↦ f (r • v)) (fderiv ℝ f (t • v) v) t :=
      hft.hasFDerivAt.comp_hasDerivAt t hpath
    have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (-p)) ((-p) * t ^ (-p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    have hmul := hrpow.mul hcomp
    have heuler_t : t * fderiv ℝ f (t • v) v = p * f (t • v) := by
      have h1 := heuler (t • v) htv
      rw [(fderiv ℝ f (t • v)).map_smul, smul_eq_mul] at h1
      exact h1
    have hderiv0 : (-p) * t ^ (-p - 1) * f (t • v) + t ^ (-p) * fderiv ℝ f (t • v) v = 0 := by
      have hpow : t ^ (-p - 1) = t ^ (-p) * t⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_neg_one]
      have hfd : fderiv ℝ f (t • v) v = t⁻¹ * (p * f (t • v)) := by
        calc
          fderiv ℝ f (t • v) v = t⁻¹ * (t * fderiv ℝ f (t • v) v) := by
            field_simp [ht_pos.ne']
          _ = t⁻¹ * (p * f (t • v)) := by rw [heuler_t]
      rw [hpow, hfd]
      ring
    rwa [hderiv0] at hmul
  have hgs1 : g s = g 1 := by
    have hmem_pos : ∀ t ∈ Set.uIcc (1 : ℝ) s, 0 < t := by
      intro t ht
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact lt_of_lt_of_le one_pos h1
      · exact lt_of_lt_of_le hs h2
    have hg_diff : ∀ t ∈ Set.uIcc (1 : ℝ) s, DifferentiableAt ℝ g t := fun t ht ↦
      (hg_deriv t (hmem_pos t ht)).differentiableAt
    have hg_d0 : ∀ t ∈ Set.uIcc (1 : ℝ) s, deriv g t = 0 := fun t ht ↦
      (hg_deriv t (hmem_pos t ht)).deriv
    have hInt : IntervalIntegrable (deriv g) MeasureTheory.volume 1 s :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr
        fun t ht ↦ (hg_d0 t (Set.uIoc_subset_uIcc ht)).symm
    have hFTC := intervalIntegral.integral_deriv_eq_sub hg_diff hInt
    have hInt0 : (∫ t in (1 : ℝ)..s, deriv g t) = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ hg_d0 t ht,
        intervalIntegral.integral_zero]
    linarith
  have hs_pow : s ^ p * s ^ (-p) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  calc
    f (s • v) = s ^ p * g s := by
      simp only [g, ← mul_assoc, hs_pow, one_mul]
    _ = s ^ p * g 1 := by rw [hgs1]
    _ = s ^ p * f v := by simp [g]

/-- Positive homogeneity of degree `p ∈ ℝ` with respect to generalized velocities `v` on a cone
`C ⊆ ConfigSpace n` (`\label{hom}`, `transp3arxive.tex:1275-1279`). -/
@[expose]
def IsVelPosHomogeneousOn {n : ℕ} (p : ℝ) (C : Set (ConfigSpace n)) (F : StateFunc n) : Prop :=
  ∀ t q, IsPosHomogeneousOn p C (fun v ↦ F t (q, v))

theorem isVelPosHomogeneousOn_def {n : ℕ} (p : ℝ) (C : Set (ConfigSpace n)) (F : StateFunc n) :
    IsVelPosHomogeneousOn p C F =
      (∀ t q, IsPosHomogeneousOn p C (fun v ↦ F t (q, v))) :=
  rfl

@[simp]
theorem isVelPosHomogeneousOn_iff {n : ℕ} {p : ℝ} {C : Set (ConfigSpace n)} {F : StateFunc n} :
    IsVelPosHomogeneousOn p C F ↔
      ∀ t q, ∀ ⦃v : ConfigSpace n⦄, v ∈ C → ∀ ⦃s : ℝ⦄, 0 < s →
        F t (q, s • v) = s ^ p * F t (q, v) :=
  Iff.rfl

/-- Pointwise form of **Theorem 1 (Euler's Homogeneous Function Theorem)** (`\label{eulero}`,
`transp3arxive.tex:1286-1292`) at fixed `(t, q)` on an open positive velocity cone `C`. -/
theorem theorem1_euler_homogeneous_vel_at {n : ℕ} {p : ℝ} {C : Set (ConfigSpace n)}
    (hC_cone : IsPosCone C) (hC_open : IsOpen C)
    {F : StateFunc n} {t : ℝ} {q : ConfigSpace n}
    (hdiff : DifferentiableOn ℝ (fun v ↦ F t (q, v)) C) :
    IsPosHomogeneousOn p C (fun v ↦ F t (q, v)) ↔
      ∀ v ∈ C, ∑ i : Fin n, v i * velDeriv F t q v i = p * F t (q, v) := by
  rw [hC_cone.isPosHomogeneousOn_iff_fderiv_apply_self_real hC_open hdiff]
  refine forall₂_congr fun v _ ↦ ?_
  rw [fderiv_vel_apply_eq_sum]
  simp only [mul_comm]

/-- **Theorem 1 (Euler's Homogeneous Function Theorem)** (`\label{eulero}`,
`transp3arxive.tex:1286-1292`): a velocity-differentiable state function `F(t, q, v)` on an open
positive cone `C` is positive homogeneous of degree `p` in `v` if and only if
`∑_i v_i (∂F / ∂v_i) = p F`. -/
theorem theorem1_euler_homogeneous_vel {n : ℕ} {p : ℝ} {C : Set (ConfigSpace n)}
    (hC_cone : IsPosCone C) (hC_open : IsOpen C)
    {F : StateFunc n} (hdiff : ∀ t q, DifferentiableOn ℝ (fun v ↦ F t (q, v)) C) :
    IsVelPosHomogeneousOn p C F ↔
      ∀ t q, ∀ v ∈ C, ∑ i : Fin n, v i * velDeriv F t q v i = p * F t (q, v) := by
  refine forall₂_congr fun t q ↦ ?_
  exact theorem1_euler_homogeneous_vel_at hC_cone hC_open (hdiff t q)

/-- Zero-locus consequence of Euler's theorem (`\label{eulero0}`, `transp3arxive.tex:1295-1299`):
on the constraint manifold `F(t, q, v) = 0`, positive homogeneity in `v` implies
`∑_i v_i (∂F / ∂v_i) = 0`, equivalently `cetaevVar F t q v v = 0`. -/
theorem euler_homogeneous_zero_locus {n : ℕ} {p : ℝ} {C : Set (ConfigSpace n)}
    {F : StateFunc n} (hhom : IsVelPosHomogeneousOn p C F)
    {t : ℝ} {q v : ConfigSpace n} (hv : v ∈ C)
    (hdiff : DifferentiableAt ℝ (fun u ↦ F t (q, u)) v) (hzero : F t (q, v) = 0) :
    (∑ i : Fin n, v i * velDeriv F t q v i = 0) ∧ cetaevVar F t q v v = 0 := by
  have heuler := (hhom t q).fderiv_apply_self_real hv hdiff
  rw [fderiv_vel_apply_eq_sum, hzero, mul_zero] at heuler
  have hsum : ∑ i : Fin n, v i * velDeriv F t q v i = 0 := by
    simpa only [mul_comm] using heuler
  rw [cetaevVar_def]
  exact ⟨hsum, heuler⟩

/-- Coupling of positive homogeneity on the zero locus with Condition `(A)` (`\label{condhom}`,
`transp3arxive.tex:1311-1323`): both the velocity vector `v` and any `(A)`-compatible virtual
displacement `δq` lie in the Četaev subspace `cetaevSubspace g t q v`. -/
theorem vel_and_disp_mem_cetaevSubspace_of_homogeneous {n κ : ℕ} {C : Set (ConfigSpace n)}
    {p : Fin κ → ℝ} {g : Fin κ → StateFunc n}
    (hhom : ∀ ν : Fin κ, IsVelPosHomogeneousOn (p ν) C (g ν))
    {t : ℝ} {q v δq : ConfigSpace n} (hv : v ∈ C)
    (hdiff : ∀ ν : Fin κ, DifferentiableAt ℝ (fun u ↦ g ν t (q, u)) v)
    (hzero : ∀ ν : Fin κ, g ν t (q, v) = 0)
    (hA : SatisfiesConditionA g t q v δq) :
    v ∈ cetaevSubspace g t q v ∧ δq ∈ cetaevSubspace g t q v := by
  rw [mem_cetaevSubspace_iff, mem_cetaevSubspace_iff]
  refine ⟨fun ν ↦ ?_, hA⟩
  exact (euler_homogeneous_zero_locus (hhom ν) hv (hdiff ν) (hzero ν)).2

/-- **Remark 10** (`transp3arxive.tex:1302-1308`): when an explicit constraint function
`α_ν(t, q, v_indep)` is positive homogeneous of degree `1` in the independent velocities
`v_indep : ConfigSpace m`, Euler's theorem gives
`α_ν(t, q, v_indep) = ∑_r (∂α_ν / ∂v_r) v_r`, mirroring `\label{dcdip}`. -/
theorem remark10_explicit_homogeneous_deg1 {m κ : ℕ} {C : Set (ConfigSpace m)}
    {α : Fin κ → ExplicitAlpha m κ} {ν : Fin κ} {t : ℝ}
    {q : ConfigSpace (m + κ)} {vIndep : ConfigSpace m}
    (hhom : IsPosHomogeneousOn 1 C (fun u : ConfigSpace m ↦ α ν t (q, u)))
    (hv : vIndep ∈ C)
    (hdiff : DifferentiableAt ℝ (fun u : ConfigSpace m ↦ α ν t (q, u)) vIndep) :
    α ν t (q, vIndep) = ∑ r : Fin m, alphaVelDeriv (α ν) t q vIndep r * vIndep r := by
  have heuler := hhom.fderiv_apply_self_real hv hdiff
  rw [one_mul, clm_apply_eq_sum_single] at heuler
  exact heuler.symm

/-! ### 3.2.1 (cont.) Polynomial Homogeneous Constraints of Degree 2 (`\label{transphom}`) -/

/-- Homogeneous quadratic velocity constraint
`g_ν(t, q, v) = ∑_{i, k} γ^{(ν)}_{i, k}(q) v_i v_k` (`transp3arxive.tex:1325-1328`). -/
@[expose]
def quadraticVelConstraint {n κ : ℕ}
    (γ : Fin κ → ConfigSpace n → Matrix (Fin n) (Fin n) ℝ) (ν : Fin κ) : StateFunc n :=
  fun _ p ↦ ∑ i : Fin n, ∑ k : Fin n, γ ν p.1 i k * p.2 i * p.2 k

theorem quadraticVelConstraint_def {n κ : ℕ}
    (γ : Fin κ → ConfigSpace n → Matrix (Fin n) (Fin n) ℝ) (ν : Fin κ) (t : ℝ)
    (q v : ConfigSpace n) :
    quadraticVelConstraint γ ν t (q, v) =
      ∑ i : Fin n, ∑ k : Fin n, γ ν q i k * v i * v k :=
  rfl

/-- Every quadratic velocity constraint is positive homogeneous of degree `2` in `v`. -/
theorem isVelPosHomogeneousOn_quadraticVelConstraint {n κ : ℕ}
    (γ : Fin κ → ConfigSpace n → Matrix (Fin n) (Fin n) ℝ) (ν : Fin κ) :
    IsVelPosHomogeneousOn 2 Set.univ (quadraticVelConstraint γ ν) := by
  intro t q v _ s hs
  simp only [quadraticVelConstraint, PiLp.smul_apply, smul_eq_mul, Real.rpow_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Velocity partial derivative of a quadratic velocity constraint
(`transp3arxive.tex:1332-1335`):
`∂g_ν / ∂v_j = ∑_i (γ^{(ν)}_{j, i}(q) + γ^{(ν)}_{i, j}(q)) v_i`. -/
theorem velDeriv_quadraticVelConstraint {n κ : ℕ}
    (γ : Fin κ → ConfigSpace n → Matrix (Fin n) (Fin n) ℝ) (ν : Fin κ) (t : ℝ)
    (q v : ConfigSpace n) (j : Fin n) :
    velDeriv (quadraticVelConstraint γ ν) t q v j =
      ∑ i : Fin n, (γ ν q j i + γ ν q i j) * v i := by
  let proj : Fin n → ConfigSpace n →L[ℝ] ℝ := fun i ↦ PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have hterm : ∀ i k : Fin n,
      HasFDerivAt (fun u : ConfigSpace n ↦ γ ν q i k * u i * u k)
        ((γ ν q i k * v k) • proj i + (γ ν q i k * v i) • proj k) v := by
    intro i k
    have hi : HasFDerivAt (fun u : ConfigSpace n ↦ u i) (proj i) v := (proj i).hasFDerivAt
    have hk : HasFDerivAt (fun u : ConfigSpace n ↦ u k) (proj k) v := (proj k).hasFDerivAt
    have h1 : HasFDerivAt (fun u : ConfigSpace n ↦ γ ν q i k * u i)
        (γ ν q i k • proj i) v := hi.const_mul (γ ν q i k)
    have h2 := h1.mul hk
    have hlin : (γ ν q i k * v i) • proj k + v k • (γ ν q i k • proj i) =
        (γ ν q i k * v k) • proj i + (γ ν q i k * v i) • proj k := by
      ext w
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hlin] at h2
  have hsum : HasFDerivAt (fun u : ConfigSpace n ↦ quadraticVelConstraint γ ν t (q, u))
      (∑ i : Fin n, ∑ k : Fin n,
        ((γ ν q i k * v k) • proj i + (γ ν q i k * v i) • proj k)) v := by
    simpa only [quadraticVelConstraint] using
      HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun k _ ↦ hterm i k
  rw [velDeriv_def, hsum.fderiv]
  simp only [FunLike.coe_sum, add_apply, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, proj, PiLp.proj_apply, PiLp.single_apply, Finset.sum_add_distrib]
  have hfirst : (∑ i : Fin n, ∑ k : Fin n,
      γ ν q i k * v k * (if i = j then (1 : ℝ) else 0)) =
      ∑ k : Fin n, γ ν q j k * v k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        γ ν q i k * v k * (if i = j then (1 : ℝ) else 0) =
          if i = j then γ ν q j k * v k else 0 := by
      intro i _
      by_cases h : i = j <;> simp [h]
    rw [Finset.sum_congr rfl hcongr]
    simp
  have hsecond : (∑ i : Fin n, ∑ k : Fin n,
      γ ν q i k * v i * (if k = j then (1 : ℝ) else 0)) =
      ∑ i : Fin n, γ ν q i j * v i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        γ ν q i k * v i * (if k = j then (1 : ℝ) else 0) =
          if k = j then γ ν q i j * v i else 0 := by
      intro k _
      by_cases h : k = j <;> simp [h]
    rw [Finset.sum_congr rfl hcongr]
    simp
  rw [hfirst, hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Coordinate partial derivative of a quadratic velocity constraint:
`∂g_ν / ∂q_j = ∑_{i, k} (∂γ^{(ν)}_{i, k} / ∂q_j) v_i v_k`. -/
theorem coordDeriv_quadraticVelConstraint {n κ : ℕ}
    {γ : Fin κ → ConfigSpace n → Matrix (Fin n) (Fin n) ℝ} {ν : Fin κ} {t : ℝ}
    {q v : ConfigSpace n}
    (hγ : ∀ i k : Fin n, DifferentiableAt ℝ (fun x ↦ γ ν x i k) q) (j : Fin n) :
    coordDeriv (quadraticVelConstraint γ ν) t q v j =
      ∑ i : Fin n, ∑ k : Fin n,
        fderiv ℝ (fun x ↦ γ ν x i k) q (EuclideanSpace.single j 1) * v i * v k := by
  have hterm : ∀ i k : Fin n,
      HasFDerivAt (fun x : ConfigSpace n ↦ γ ν x i k * v i * v k)
        ((v i * v k) • fderiv ℝ (fun x ↦ γ ν x i k) q) q := by
    intro i k
    have h1 : HasFDerivAt (fun x : ConfigSpace n ↦ (v i * v k) * γ ν x i k)
        ((v i * v k) • fderiv ℝ (fun x ↦ γ ν x i k) q) q :=
      (hγ i k).hasFDerivAt.const_mul (v i * v k)
    have hfun : (fun x : ConfigSpace n ↦ (v i * v k) * γ ν x i k) =
        fun x : ConfigSpace n ↦ γ ν x i k * v i * v k := by
      ext x
      ring
    rwa [hfun] at h1
  have hsum : HasFDerivAt (fun x : ConfigSpace n ↦ quadraticVelConstraint γ ν t (x, v))
      (∑ i : Fin n, ∑ k : Fin n, (v i * v k) • fderiv ℝ (fun x ↦ γ ν x i k) q) q := by
    simpa only [quadraticVelConstraint] using
      HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun k _ ↦ hterm i k
  rw [coordDeriv_def, hsum.fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Lagrangian derivative `𝒟_j g_ν` of a quadratic velocity constraint (`\label{transphom}`,
`transp3arxive.tex:1348-1353`):
`𝒟_j g_ν = ∑_i (γ^{(ν)}_{i, j} + γ^{(ν)}_{j, i}) q''_i +`
`∑_{i, k} (∂γ^{(ν)}_{i, j} / ∂q_k + ∂γ^{(ν)}_{j, i} / ∂q_k - ∂γ^{(ν)}_{i, k} / ∂q_j) q'_i q'_k`. -/
theorem lagrangianDeriv_quadraticVelConstraint {n κ : ℕ}
    {γ : Fin κ → ConfigSpace n → Matrix (Fin n) (Fin n) ℝ} {ν : Fin κ}
    {q : ℝ → ConfigSpace n} {t : ℝ}
    (hγ : ∀ i k : Fin n, DifferentiableAt ℝ (fun x ↦ γ ν x i k) (q t))
    (hq1 : DifferentiableAt ℝ q t) (hq2 : DifferentiableAt ℝ (deriv q) t) (j : Fin n) :
    lagrangianDeriv (quadraticVelConstraint γ ν) q t j =
      (∑ i : Fin n, (γ ν (q t) i j + γ ν (q t) j i) * deriv (deriv q) t i) +
        ∑ i : Fin n, ∑ k : Fin n,
          (fderiv ℝ (fun x ↦ γ ν x i j) (q t) (EuclideanSpace.single k 1) +
            fderiv ℝ (fun x ↦ γ ν x j i) (q t) (EuclideanSpace.single k 1) -
            fderiv ℝ (fun x ↦ γ ν x i k) (q t) (EuclideanSpace.single j 1)) *
          deriv q t i * deriv q t k := by
  have heq_vel : (fun s ↦ velDeriv (quadraticVelConstraint γ ν) s (q s) (deriv q s) j) =
      fun s ↦ ∑ i : Fin n, (γ ν (q s) j i + γ ν (q s) i j) * deriv q s i := by
    ext s
    exact velDeriv_quadraticVelConstraint γ ν s (q s) (deriv q s) j
  have hγ_comp : ∀ a b : Fin n, DifferentiableAt ℝ (fun s ↦ γ ν (q s) a b) t :=
    fun a b ↦ (hγ a b).comp t hq1
  have hγ_deriv : ∀ a b : Fin n,
      deriv (fun s ↦ γ ν (q s) a b) t =
        ∑ k : Fin n,
          fderiv ℝ (fun x ↦ γ ν x a b) (q t) (EuclideanSpace.single k 1) * deriv q t k := by
    intro a b
    have hc : deriv (fun s ↦ γ ν (q s) a b) t =
        fderiv ℝ (fun x ↦ γ ν x a b) (q t) (deriv q t) :=
      ((hγ a b).hasFDerivAt.comp_hasDerivAt t hq1.hasDerivAt).deriv
    rw [hc, clm_apply_eq_sum_single]
  have hvi : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ deriv q s i) t := fun i ↦
    ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      hq2.hasDerivAt).differentiableAt
  have hderiv_sum : deriv (fun s ↦ ∑ i : Fin n, (γ ν (q s) j i + γ ν (q s) i j) * deriv q s i) t =
      ∑ i : Fin n,
        (deriv (fun s ↦ γ ν (q s) j i + γ ν (q s) i j) t * deriv q t i +
          (γ ν (q t) j i + γ ν (q t) i j) * deriv (fun s ↦ deriv q s i) t) := by
    have hsum : HasDerivAt
        (fun s ↦ ∑ i : Fin n, (γ ν (q s) j i + γ ν (q s) i j) * deriv q s i)
        (∑ i : Fin n,
          (deriv (fun s ↦ γ ν (q s) j i + γ ν (q s) i j) t * deriv q t i +
            (γ ν (q t) j i + γ ν (q t) i j) * deriv (fun s ↦ deriv q s i) t)) t :=
      HasDerivAt.fun_sum fun i _ ↦
        ((hγ_comp j i).fun_add (hγ_comp i j)).hasDerivAt.fun_mul (hvi i).hasDerivAt
    exact hsum.deriv
  rw [lagrangianDeriv_def, heq_vel, hderiv_sum, coordDeriv_quadraticVelConstraint hγ j,
    Finset.sum_add_distrib]
  have hacc : (∑ i : Fin n, (γ ν (q t) j i + γ ν (q t) i j) * deriv (fun s ↦ deriv q s i) t) =
      ∑ i : Fin n, (γ ν (q t) i j + γ ν (q t) j i) * deriv (deriv q) t i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deriv_coord_apply hq2 i, add_comm]
  have hquad : (∑ i : Fin n, deriv (fun s ↦ γ ν (q s) j i + γ ν (q s) i j) t * deriv q t i) -
      (∑ i : Fin n, ∑ k : Fin n,
        fderiv ℝ (fun x ↦ γ ν x i k) (q t) (EuclideanSpace.single j 1) *
          deriv q t i * deriv q t k) =
      ∑ i : Fin n, ∑ k : Fin n,
        (fderiv ℝ (fun x ↦ γ ν x i j) (q t) (EuclideanSpace.single k 1) +
          fderiv ℝ (fun x ↦ γ ν x j i) (q t) (EuclideanSpace.single k 1) -
          fderiv ℝ (fun x ↦ γ ν x i k) (q t) (EuclideanSpace.single j 1)) *
        deriv q t i * deriv q t k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadd_d : deriv (fun s ↦ γ ν (q s) j i + γ ν (q s) i j) t =
        deriv (fun s ↦ γ ν (q s) j i) t + deriv (fun s ↦ γ ν (q s) i j) t :=
      ((hγ_comp j i).hasDerivAt.add (hγ_comp i j).hasDerivAt).deriv
    rw [hadd_d, hγ_deriv j i, hγ_deriv i j,
      ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hacc]
  linarith

/-- Expanded first variation `δ^(v) g_ν` of a quadratic velocity constraint (`\label{transphom}`,
left-hand side of `transp3arxive.tex:1344`). -/
theorem firstVar_quadraticVelConstraint {n κ : ℕ}
    {γ : Fin κ → ConfigSpace n → Matrix (Fin n) (Fin n) ℝ} {ν : Fin κ} {t : ℝ}
    {q v : ConfigSpace n}
    (hγ : ∀ i k : Fin n, DifferentiableAt ℝ (fun x ↦ γ ν x i k) q)
    (δq δv : ConfigSpace n) :
    firstVar (quadraticVelConstraint γ ν) t q v δq δv =
      (∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
        fderiv ℝ (fun x ↦ γ ν x i k) q (EuclideanSpace.single j 1) * v i * v k * δq j) +
      ∑ j : Fin n, ∑ i : Fin n, (γ ν q i j + γ ν q j i) * v i * δv j := by
  rw [firstVar_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordDeriv_quadraticVelConstraint hγ j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [velDeriv_quadraticVelConstraint γ ν t q v j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- **Transpositional Rule for Quadratic Velocity Constraints** (`\label{transphom}`,
`transp3arxive.tex:1341-1355`) under Condition `(A)` along the trajectory. -/
theorem transpositional_rule_quadraticVelConstraint {n κ : ℕ}
    {γ : Fin κ → ConfigSpace n → Matrix (Fin n) (Fin n) ℝ} {ν : Fin κ}
    {q δq δv : ℝ → ConfigSpace n} {t : ℝ}
    (hγ : ∀ i k : Fin n, DifferentiableAt ℝ (fun x ↦ γ ν x i k) (q t))
    (hq1 : DifferentiableAt ℝ q t) (hq2 : DifferentiableAt ℝ (deriv q) t)
    (hMom : ∀ μ i, DifferentiableAt ℝ
      (fun s ↦ velDeriv (quadraticVelConstraint γ μ) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hA : ∀ᶠ s in nhds t,
      SatisfiesConditionA (fun μ ↦ quadraticVelConstraint γ μ) s (q s) (deriv q s) (δq s)) :
    firstVar (quadraticVelConstraint γ ν) t (q t) (deriv q t) (δq t) (δv t) =
      (∑ j : Fin n, (∑ i : Fin n, (γ ν (q t) i j + γ ν (q t) j i) * deriv q t i) *
        (δv t j - deriv (fun s ↦ δq s j) t)) -
      ∑ j : Fin n,
        ((∑ i : Fin n, (γ ν (q t) i j + γ ν (q t) j i) * deriv (deriv q) t i) +
          ∑ i : Fin n, ∑ k : Fin n,
            (fderiv ℝ (fun x ↦ γ ν x i j) (q t) (EuclideanSpace.single k 1) +
              fderiv ℝ (fun x ↦ γ ν x j i) (q t) (EuclideanSpace.single k 1) -
              fderiv ℝ (fun x ↦ γ ν x i k) (q t) (EuclideanSpace.single j 1)) *
            deriv q t i * deriv q t k) * δq t j := by
  rw [transpositional_rule_of_conditionA (fun μ ↦ quadraticVelConstraint γ μ)
    q δq δv t hMom hδq hA ν]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [velDeriv_quadraticVelConstraint γ ν t (q t) (deriv q t) j]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lagrangianDeriv_quadraticVelConstraint hγ hq1 hq2 j]

private noncomputable def appellHamelGamma :
    Fin 1 → ConfigSpace 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ ↦ Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 2 then -1 else 1) else 0

private noncomputable def appellHamelTraj (t : ℝ) : ConfigSpace 3 :=
  Real.sin t • EuclideanSpace.single 0 1 -
    Real.cos t • EuclideanSpace.single 1 1 +
    t • EuclideanSpace.single 2 1

private noncomputable def appellHamelVel (t : ℝ) : ConfigSpace 3 :=
  Real.cos t • EuclideanSpace.single 0 1 +
    Real.sin t • EuclideanSpace.single 1 1 +
    (1 : ℝ) • EuclideanSpace.single 2 1

private noncomputable def appellHamelAcc (t : ℝ) : ConfigSpace 3 :=
  (-Real.sin t) • EuclideanSpace.single 0 1 +
    Real.cos t • EuclideanSpace.single 1 1 +
    (0 : ℝ) • EuclideanSpace.single 2 1

private noncomputable def appellHamelDisp (s : ℝ) : ConfigSpace 3 :=
  (-Real.sin s) • EuclideanSpace.single 0 1 +
    Real.cos s • EuclideanSpace.single 1 1

private lemma hasDerivAt_appellHamelTraj (t : ℝ) :
    HasDerivAt appellHamelTraj (appellHamelVel t) t := by
  have h0 : HasDerivAt (fun s ↦ Real.sin s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (Real.cos t • EuclideanSpace.single 0 1) t :=
    (Real.hasDerivAt_sin t).smul_const _
  have h1 : HasDerivAt (fun s ↦ Real.cos s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      ((-Real.sin t) • EuclideanSpace.single 1 1) t :=
    (Real.hasDerivAt_cos t).smul_const _
  have h2 : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single 2 1) t :=
    (hasDerivAt_id t).smul_const _
  have hsum := (h0.fun_sub h1).fun_add h2
  have hvec : (Real.cos t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
      (-Real.sin t) • EuclideanSpace.single 1 1) +
      (1 : ℝ) • EuclideanSpace.single 2 1 = appellHamelVel t := by
    simp only [appellHamelVel, neg_smul, sub_neg_eq_add]
  rwa [hvec] at hsum

private lemma hasDerivAt_appellHamelVel (t : ℝ) :
    HasDerivAt appellHamelVel (appellHamelAcc t) t := by
  have h0 : HasDerivAt (fun s ↦ Real.cos s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      ((-Real.sin t) • EuclideanSpace.single 0 1) t :=
    (Real.hasDerivAt_cos t).smul_const _
  have h1 : HasDerivAt (fun s ↦ Real.sin s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (Real.cos t • EuclideanSpace.single 1 1) t :=
    (Real.hasDerivAt_sin t).smul_const _
  have h2 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ((0 : ℝ) • EuclideanSpace.single 2 1) t := by
    simpa using hasDerivAt_const t ((1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  exact (h0.fun_add h1).fun_add h2

private lemma deriv_appellHamelTraj : deriv appellHamelTraj = appellHamelVel :=
  funext fun t ↦ (hasDerivAt_appellHamelTraj t).deriv

private lemma deriv_appellHamelVel (t : ℝ) : deriv appellHamelVel t = appellHamelAcc t :=
  (hasDerivAt_appellHamelVel t).deriv

private lemma appellHamelDisp_cetaev_zero (s : ℝ) :
    cetaevVar (quadraticVelConstraint appellHamelGamma 0) s
      (appellHamelTraj s) (deriv appellHamelTraj s) (appellHamelDisp s) = 0 := by
  rw [cetaevVar_def, deriv_appellHamelTraj]
  simp only [velDeriv_quadraticVelConstraint, appellHamelGamma, appellHamelVel,
    appellHamelDisp, Fin.sum_univ_three, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, Fin.isValue]
  norm_num
  ring

private lemma appellHamel_lagrangianDeriv (j : Fin 3) :
    lagrangianDeriv (quadraticVelConstraint appellHamelGamma 0) appellHamelTraj 0 j =
      if j = 1 then 2 else 0 := by
  have hγ : ∀ i k : Fin 3, DifferentiableAt ℝ
      (fun x ↦ appellHamelGamma 0 x i k) (appellHamelTraj 0) :=
    fun _ _ ↦ differentiableAt_const _
  have hq1 : DifferentiableAt ℝ appellHamelTraj 0 := (hasDerivAt_appellHamelTraj 0).differentiableAt
  have hq2 : DifferentiableAt ℝ (deriv appellHamelTraj) 0 := by
    rw [deriv_appellHamelTraj]
    exact (hasDerivAt_appellHamelVel 0).differentiableAt
  rw [lagrangianDeriv_quadraticVelConstraint hγ hq1 hq2 j, deriv_appellHamelTraj,
    deriv_appellHamelVel]
  simp only [appellHamelGamma, appellHamelAcc, Fin.sum_univ_three, Matrix.of_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Real.sin_zero,
    Real.cos_zero, Fin.isValue]
  fin_cases j <;> norm_num

/-- **Counterexample for Quadratic Constraints** (`transp3arxive.tex:1361-1372`): for the
Appell–Hamel quadratic constraint `g_0(t, q, v) = v_0^2 + v_1^2 - v_2^2 = 0` in `n = 3, κ = 1`
along the regular helix trajectory `q(t) = (sin t, -cos t, t)` (which satisfies `g_0 = 0` at all
times with velocity in the open future cone `{v | v_2 > 0}`), there exists an `(A)`-compatible
virtual displacement `δq` such that `∑_j (𝒟_j g_0) δq_j = 2 ≠ 0`. Consequently, the multiplier
relation `𝒟_j g_0 = ∑_μ ϱ^{(0)}_μ (∂g_μ / ∂v_j)` (repaired sum over `μ : Fin κ` per
`README.md#formalization-notes`
Item 6) fails, and `(C_0)` cannot hold alongside `(AB)`. -/
theorem quadraticVel_not_identically_zero2_counterexample :
    ∃ (γ : Fin 1 → ConfigSpace 3 → Matrix (Fin 3) (Fin 3) ℝ)
      (q δq : ℝ → ConfigSpace 3),
      let g := fun ν ↦ quadraticVelConstraint γ ν
      (∀ t, g 0 t (q t, deriv q t) = 0) ∧
      IsRegularConstraintSystem g 0 (q 0) (deriv q 0) ∧
      (∀ s, SatisfiesConditionA g s (q s) (deriv q s) (δq s)) ∧
      (∑ j : Fin 3, lagrangianDeriv (g 0) q 0 j * δq 0 j ≠ 0) ∧
      (¬ ∃ ϱ : Fin 1 → Fin 1 → ℝ, ∀ j : Fin 3,
        lagrangianDeriv (g 0) q 0 j =
          ∑ μ : Fin 1, ϱ 0 μ * velDeriv (g μ) 0 (q 0) (deriv q 0) j) ∧
      (∀ δv : ℝ → ConfigSpace 3,
        SatisfiesConditionAB g 0 (q 0) (deriv q 0) (δq 0) (δv 0) →
          ¬ SatisfiesConditionC0 δq δv 0) := by
  refine ⟨appellHamelGamma, appellHamelTraj, appellHamelDisp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [deriv_appellHamelTraj]
    simp [quadraticVelConstraint, appellHamelGamma, appellHamelVel, Fin.sum_univ_three,
      PiLp.single_apply]
    have hsc := Real.cos_sq_add_sin_sq t
    linarith
  · refine ⟨by norm_num, ?_⟩
    rw [deriv_appellHamelTraj]
    let B := velJacobian (fun ν ↦ quadraticVelConstraint appellHamelGamma ν) 0
      (appellHamelTraj 0) (appellHamelVel 0)
    rw [Matrix.rank_eq_finrank_span_row]
    have hrange : Set.range B.row = ({B.row 0} : Set (Fin 3 → ℝ)) := by
      ext r
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ν, rfl⟩
        fin_cases ν
        rfl
      · rintro rfl
        exact ⟨0, rfl⟩
    have hrow0 : B.row 0 ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp only [B, Matrix.row_apply, velJacobian_apply, velDeriv_quadraticVelConstraint,
        appellHamelGamma, appellHamelVel, Fin.sum_univ_three, Matrix.of_apply, Pi.zero_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
        Real.cos_zero, Real.sin_zero, Fin.isValue] at h00
      norm_num at h00
    rw [hrange, finrank_span_singleton hrow0]
  · intro s ν
    fin_cases ν
    exact appellHamelDisp_cetaev_zero s
  · simp only [Fin.sum_univ_three, appellHamel_lagrangianDeriv, appellHamelDisp,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      Real.sin_zero, Real.cos_zero, Fin.isValue]
    norm_num
  · rintro ⟨ϱ, hϱ⟩
    have h1 := hϱ 1
    rw [appellHamel_lagrangianDeriv 1, Fin.sum_univ_one, velDeriv_quadraticVelConstraint,
      deriv_appellHamelTraj] at h1
    simp only [appellHamelGamma, appellHamelVel, Fin.sum_univ_three, Matrix.of_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      Real.sin_zero, Real.cos_zero, Fin.isValue] at h1
    norm_num at h1
  · intro δv hAB hC0
    have hMom : ∀ ν i, DifferentiableAt ℝ
        (fun s ↦ velDeriv (quadraticVelConstraint appellHamelGamma ν) s
          (appellHamelTraj s) (deriv appellHamelTraj s) i) 0 := by
      intro ν i
      have heq : (fun s ↦ velDeriv (quadraticVelConstraint appellHamelGamma ν) s
          (appellHamelTraj s) (deriv appellHamelTraj s) i) =
          fun s ↦ ∑ k : Fin 3, (appellHamelGamma ν (appellHamelTraj s) i k +
            appellHamelGamma ν (appellHamelTraj s) k i) * (appellHamelVel s) k := by
        ext s
        rw [velDeriv_quadraticVelConstraint, deriv_appellHamelTraj]
      rw [heq]
      refine DifferentiableAt.fun_sum fun k _ ↦ ?_
      have hc : DifferentiableAt ℝ
          (fun s ↦ appellHamelGamma ν (appellHamelTraj s) i k +
            appellHamelGamma ν (appellHamelTraj s) k i) 0 :=
        (differentiableAt_const _).add (differentiableAt_const _)
      have hv : DifferentiableAt ℝ ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k) ∘ appellHamelVel) 0 :=
        ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_appellHamelVel 0)).differentiableAt
      exact hc.mul hv
    have hδq : DifferentiableAt ℝ appellHamelDisp 0 :=
      (((Real.hasDerivAt_sin 0).neg.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
        ((Real.hasDerivAt_cos 0).smul_const
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).differentiableAt
    have hA_nhds : ∀ᶠ s in nhds (0 : ℝ), SatisfiesConditionA
        (fun ν ↦ quadraticVelConstraint appellHamelGamma ν) s
        (appellHamelTraj s) (deriv appellHamelTraj s) (appellHamelDisp s) := by
      refine Filter.Eventually.of_forall fun s ν ↦ ?_
      fin_cases ν
      exact appellHamelDisp_cetaev_zero s
    have htr := transpositional_rule_of_conditionA
      (fun ν ↦ quadraticVelConstraint appellHamelGamma ν)
      appellHamelTraj appellHamelDisp δv 0 hMom hδq hA_nhds 0
    rw [hAB.2 0] at htr
    have hsum0 : (∑ i : Fin 3,
        velDeriv (quadraticVelConstraint appellHamelGamma 0) 0
          (appellHamelTraj 0) (deriv appellHamelTraj 0) i *
          (δv 0 i - deriv (fun s ↦ appellHamelDisp s i) 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hC0 i, mul_zero]
    rw [hsum0, zero_sub] at htr
    simp only [Fin.sum_univ_three, appellHamel_lagrangianDeriv, appellHamelDisp,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      Real.sin_zero, Real.cos_zero, Fin.isValue] at htr
    norm_num at htr

/-- **Llibre's `κ × n` Sufficiency Condition for Quadratic Constraints**
(`transp3arxive.tex:1375-1395`): if the `n × n` commutation matrix `W` in Condition `(C)` satisfies
Llibre's `κ × n` componentwise equations for the quadratic constraints `g_ν`, then the matrix
transpositional relation `B (δv - d/dt δq) = D δq` (`\label{transpruleabmatr}`) holds for every
virtual displacement `δq`. -/
theorem llibre_quadratic_condition_implies_transp {n κ : ℕ}
    {γ : Fin κ → ConfigSpace n → Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {q δq δv : ℝ → ConfigSpace n} {t : ℝ}
    (hγ : ∀ ν : Fin κ, ∀ i k : Fin n, DifferentiableAt ℝ (fun x ↦ γ ν x i k) (q t))
    (hq1 : DifferentiableAt ℝ q t) (hq2 : DifferentiableAt ℝ (deriv q) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hC : SatisfiesConditionC W δq δv t)
    (hLlibre : ∀ ν : Fin κ, ∀ j : Fin n,
      (∑ i : Fin n, (γ ν (q t) i j + γ ν (q t) j i) * deriv (deriv q) t i) +
        (∑ i : Fin n, ∑ k : Fin n,
          (fderiv ℝ (fun x ↦ γ ν x i j) (q t) (EuclideanSpace.single k 1) +
            fderiv ℝ (fun x ↦ γ ν x j i) (q t) (EuclideanSpace.single k 1) -
            fderiv ℝ (fun x ↦ γ ν x i k) (q t) (EuclideanSpace.single j 1)) *
          deriv q t i * deriv q t k) -
        (∑ i : Fin n, W i j *
          ∑ k : Fin n, (γ ν (q t) i k + γ ν (q t) k i) * deriv q t k) = 0) :
    let g := fun ν ↦ quadraticVelConstraint γ ν
    (velJacobian g t (q t) (deriv q t)).mulVec (transpositionDiff δq δv t) =
      (lagrangianMatrix g q t).mulVec (δq t) := by
  intro g
  ext ν
  simp only [Matrix.mulVec, dotProduct, velJacobian_apply, lagrangianMatrix_apply,
    transpositionDiff_apply hδq]
  have h1 : ∀ j : Fin n,
      lagrangianDeriv (g ν) q t j =
        ∑ i : Fin n, W i j * velDeriv (g ν) t (q t) (deriv q t) i := by
    intro j
    have hL := hLlibre ν j
    rw [lagrangianDeriv_quadraticVelConstraint (hγ ν) hq1 hq2 j]
    have hvel : (∑ i : Fin n, W i j * velDeriv (g ν) t (q t) (deriv q t) i) =
        ∑ i : Fin n, W i j * ∑ k : Fin n, (γ ν (q t) i k + γ ν (q t) k i) * deriv q t k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [velDeriv_quadraticVelConstraint γ ν t (q t) (deriv q t) i]
    rw [hvel]
    linarith
  calc
    (∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
        (δv t i - deriv (fun s ↦ δq s i) t))
      = ∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
          ∑ j : Fin n, W i j * δq t j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hC i]
    _ = ∑ j : Fin n, (∑ i : Fin n, W i j * velDeriv (g ν) t (q t) (deriv q t) i) * δq t j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = ∑ j : Fin n, lagrangianDeriv (g ν) q t j * δq t j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [h1 j]

/-! ### 3.2.2 Constraints Depending Only on Velocities & Remark 11 (`\label{noq}`) -/

/-- Velocity-only constraint predicate (`\label{noq}`, `transp3arxive.tex:1400-1404`):
`F(t, q, v)` does not depend on the generalized coordinates `q`. -/
@[expose]
def IsVelOnlyConstraint {n : ℕ} (F : StateFunc n) : Prop :=
  ∀ t q₁ q₂ v, F t (q₁, v) = F t (q₂, v)

theorem isVelOnlyConstraint_def {n : ℕ} (F : StateFunc n) :
    IsVelOnlyConstraint F = (∀ t q₁ q₂ v, F t (q₁, v) = F t (q₂, v)) :=
  rfl

@[simp]
theorem isVelOnlyConstraint_iff {n : ℕ} {F : StateFunc n} :
    IsVelOnlyConstraint F ↔ ∀ t q₁ q₂ v, F t (q₁, v) = F t (q₂, v) :=
  Iff.rfl

/-- For a velocity-only constraint, all coordinate partial derivatives vanish (`\label{noq}`,
`transp3arxive.tex:1412, 1416`). -/
theorem coordDeriv_eq_zero_of_isVelOnly {n : ℕ} {F : StateFunc n}
    (hF : IsVelOnlyConstraint F) (t : ℝ) (q v : ConfigSpace n) (i : Fin n) :
    coordDeriv F t q v i = 0 := by
  have hconst : (fun x : ConfigSpace n ↦ F t (x, v)) = fun _ ↦ F t (q, v) :=
    funext fun x ↦ hF t x q v
  rw [coordDeriv_def, hconst]
  simp

/-- Frozen-time first variation of a velocity-only constraint (`transp3arxive.tex:1412-1413`):
`δ^(v) F = ∑_i (∂F / ∂v_i) δv_i`. -/
theorem firstVar_of_isVelOnly {n : ℕ} {F : StateFunc n}
    (hF : IsVelOnlyConstraint F) (t : ℝ) (q v δq δv : ConfigSpace n) :
    firstVar F t q v δq δv = ∑ i : Fin n, velDeriv F t q v i * δv i := by
  rw [firstVar_def]
  simp [coordDeriv_eq_zero_of_isVelOnly hF]

/-- Lagrangian derivative of a velocity-only constraint (`transp3arxive.tex:1414-1416`):
`𝒟_j F = d/dt (∂F / ∂v_j)`. -/
theorem lagrangianDeriv_of_isVelOnly {n : ℕ} {F : StateFunc n}
    (hF : IsVelOnlyConstraint F) (q : ℝ → ConfigSpace n) (t : ℝ) (j : Fin n) :
    lagrangianDeriv F q t j = deriv (fun s : ℝ ↦ velDeriv F s (q s) (deriv q s) j) t := by
  rw [lagrangianDeriv_def]
  simp [coordDeriv_eq_zero_of_isVelOnly hF]

/-- **Transpositional Rule for Velocity-Only Constraints** (`\label{transprulenoq}`,
`transp3arxive.tex:1419-1426`):
`(∂g_ν / ∂v) · δv - d/dt ((∂g_ν / ∂v) · δq) = (∂g_ν / ∂v) · (δv - d/dt δq) - d/dt (∂g_ν / ∂v) · δq`.
-/
theorem transpositional_rule_of_isVelOnly {n : ℕ} {F : StateFunc n}
    (hF : IsVelOnlyConstraint F) (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ velDeriv F s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t) :
    (∑ i : Fin n, velDeriv F t (q t) (deriv q t) i * δv t i) -
        deriv (fun s ↦ cetaevVar F s (q s) (deriv q s) (δq s)) t =
      (∑ i : Fin n, velDeriv F t (q t) (deriv q t) i *
          (δv t i - deriv (fun s ↦ δq s i) t)) -
        ∑ i : Fin n,
          deriv (fun s ↦ velDeriv F s (q s) (deriv q s) i) t * δq t i := by
  have htr := transpositional_rule F q δq δv t hMom hδq
  rw [firstVar_of_isVelOnly hF] at htr
  simp_rw [lagrangianDeriv_of_isVelOnly hF] at htr
  exact htr

/-- **Commutation Criterion under `(AB)` for Velocity-Only Constraints** (`\label{zero2noq}`,
`transp3arxive.tex:1427-1437`):
1. Under `(A)`, the orthogonality condition `∑_i d/dt(∂g_ν/∂v_i) δq_i = 0` holds for every
   `(A)`-compatible displacement `δq` if and only if `d/dt(∂g_ν/∂v_i) = ∑_μ ϱ^{(ν)}_μ (∂g_μ/∂v_i)`
   (with the repaired index `μ` on `velDeriv (g μ)` per `README.md#formalization-notes`).
2. When both `(A)` and `(B)` hold along the trajectory, `\label{transprulenoq}` reduces to
   `(∂g_ν / ∂v) · (δv - d/dt δq) = d/dt(∂g_ν / ∂v) · δq`, so `(C_0)` forces
   `d/dt(∂g_ν / ∂v) · δq = 0`. -/
theorem velOnly_conditionAB_commutation_criterion {n κ : ℕ} {g : Fin κ → StateFunc n}
    (hg : ∀ ν : Fin κ, IsVelOnlyConstraint (g ν)) (q : ℝ → ConfigSpace n) (t : ℝ) :
    (∀ ν : Fin κ,
      (∀ δq : ConfigSpace n,
        SatisfiesConditionA g t (q t) (deriv q t) δq →
          ∑ i : Fin n, deriv (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t * δq i = 0) ↔
      ∃ ϱ : Fin κ → ℝ, ∀ i : Fin n,
        deriv (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t =
          ∑ μ : Fin κ, ϱ μ * velDeriv (g μ) t (q t) (deriv q t) i) ∧
    (∀ (δq δv : ℝ → ConfigSpace n),
      (∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t) →
      DifferentiableAt ℝ δq t →
      (∀ᶠ s in nhds t, SatisfiesConditionA g s (q s) (deriv q s) (δq s)) →
      SatisfiesConditionB g t (q t) (deriv q t) (δq t) (δv t) →
      (∀ ν : Fin κ,
        (∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
          (δv t i - deriv (fun s ↦ δq s i) t)) =
        ∑ i : Fin n, deriv (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t * δq t i) ∧
      (SatisfiesConditionC0 δq δv t →
        ∀ ν : Fin κ,
          ∑ i : Fin n, deriv (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t * δq t i = 0)) := by
  refine ⟨fun ν ↦ ?_, fun δq δv hMom hδq hA hB ↦ ?_⟩
  · constructor
    · intro horth
      have hdal : ∀ δq : ConfigSpace n,
          (∀ μ : Fin κ, cetaevVar (g μ) t (q t) (deriv q t) δq = 0) →
            ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq i = 0 := by
        intro δq hA0
        simp_rw [lagrangianDeriv_of_isVelOnly (hg ν)]
        exact horth δq hA0
      rcases dalembert_implies_lagrange_multipliers (g ν) g q t hdal with ⟨ϱ, hϱ⟩
      refine ⟨ϱ, fun i ↦ ?_⟩
      simpa only [lagrangianDeriv_of_isVelOnly (hg ν)] using hϱ i
    · rintro ⟨ϱ, hϱ⟩ δq hA0
      simp_rw [hϱ]
      calc
        (∑ i : Fin n, (∑ μ : Fin κ, ϱ μ * velDeriv (g μ) t (q t) (deriv q t) i) * δq i)
          = ∑ μ : Fin κ, ϱ μ * ∑ i : Fin n, velDeriv (g μ) t (q t) (deriv q t) i * δq i := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = 0 := by
            refine Finset.sum_eq_zero fun μ _ ↦ ?_
            have hμ : cetaevVar (g μ) t (q t) (deriv q t) δq = 0 := hA0 μ
            rw [cetaevVar_def] at hμ
            rw [hμ, mul_zero]
  · have heq : ∀ ν : Fin κ,
        (∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
          (δv t i - deriv (fun s ↦ δq s i) t)) =
        ∑ i : Fin n, deriv (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t * δq t i := by
      intro ν
      have htr := transpositional_rule_of_conditionA g q δq δv t hMom hδq hA ν
      have hb : firstVar (g ν) t (q t) (deriv q t) (δq t) (δv t) = 0 := hB ν
      rw [hb] at htr
      simp_rw [lagrangianDeriv_of_isVelOnly (hg ν)] at htr
      linarith
    refine ⟨heq, fun hC0 ν ↦ ?_⟩
    rw [← heq ν]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hC0 i, mul_zero]

/-- **Remark 11 (Jourdain's Condition)** (`transp3arxive.tex:1438-1440`): for a general constraint
`g_ν(t, q, v)` that may depend on `q`, Jourdain's condition `∑_i (∂g_ν / ∂v_i) δv_i = 0` holds if
and only if the frozen-time first variation `δ^(v) g_ν` equals the coordinate-variation term
`∑_i (∂g_ν / ∂q_i) δq_i`. -/
theorem remark11_jourdain_condition {n κ : ℕ} (g : Fin κ → StateFunc n) (ν : Fin κ)
    (t : ℝ) (q v δq δv : ConfigSpace n) :
    (∑ i : Fin n, velDeriv (g ν) t q v i * δv i = 0) ↔
      firstVar (g ν) t q v δq δv = ∑ i : Fin n, coordDeriv (g ν) t q v i * δq i := by
  rw [firstVar_def]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2506_15729
