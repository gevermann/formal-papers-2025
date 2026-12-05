module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, "Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids", arXiv:2509.12209 (v1),
https://arxiv.org/abs/2509.12209. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_12209.GNSFDScheme
public import Papers.arxiv_2509_12209.ClassicalGFDMOrder

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Local Truncation Error and Consistency of the GNSFD Method (`arxiv-2509.12209`)

Formalizes the Section 4 local truncation error bounds and asymptotic consistency theorems for the
Generalized Non-Standard Finite Difference (GNSFD) scheme from Devank Mishra, Sheerin Kayenat, and
Amit K. Verma, *Generalized Non-Standard Finite Difference Method for Fractional PDEs on
Non-Uniform Grids* (`arXiv:2509.12209`,
`Devank_Intern_2025.tex`):

1. **Discrete local truncation residual**: `gnsfdLocalResidual` and `gnsfdLocalResidual_def`.
2. **Classical PDE local truncation bounds and $(dt, h) \to (0^+, 0^+)$ consistency**:
   `gnsfdLocalResidual_classical_le`, `gnsfdLocalResidual_classical_le_symmetric`, and
   `tendsto_gnsfdLocalResidual_classical_zero`.
3. **Fractional-quadratic exactness and basepoint $x_0 = 0$ consistency**:
   `gnsfdLocalResidual_fractional_quadratic_le`,
   `gnsfdLocalResidual_fractional_quadratic_mixed_le`, and
   `tendsto_gnsfdLocalResidual_basepoint_zero`, with intended-domain PDE witnesses.

## Main declarations

- `Papers.arxiv_2509_12209.gnsfdLocalResidual`,
  `Papers.arxiv_2509_12209.gnsfdLocalResidual_def`,
  `Papers.arxiv_2509_12209.gnsfdLocalResidual_classical_le`,
  `Papers.arxiv_2509_12209.gnsfdLocalResidual_classical_le_symmetric`,
  `Papers.arxiv_2509_12209.tendsto_gnsfdLocalResidual_classical_zero`,
  `Papers.arxiv_2509_12209.gnsfdLocalResidual_fractional_quadratic_le`,
  `Papers.arxiv_2509_12209.gnsfdLocalResidual_fractional_quadratic_mixed_le`,
  `Papers.arxiv_2509_12209.tendsto_gnsfdLocalResidual_basepoint_zero`,
  `Papers.arxiv_2509_12209.sampleAdvectionDiffusion_localResidual_tendsto_zero`,
  `Papers.arxiv_2509_12209.sampleHalfOrderPDE`,
  `Papers.arxiv_2509_12209.sampleHalfOrderSol`,
  `Papers.arxiv_2509_12209.isFractionalPDESolution_sampleHalfOrder`,
  `Papers.arxiv_2509_12209.fractionalQuadratic_localResidual_witness`

## Source correspondence

- `Devank_Intern_2025.tex`, Section 4 (lines 284–285):
  `gnsfdLocalResidual`, `gnsfdLocalResidual_classical_le`,
  `tendsto_gnsfdLocalResidual_classical_zero`,
  `gnsfdLocalResidual_fractional_quadratic_le`,
  `tendsto_gnsfdLocalResidual_basepoint_zero`.

## Formalization notes

None in the consistency results formalized here; see `ClassicalGFDMOrder.lean` and
`FractionalGFDM.lean` for the general second-derivative truncation order on asymmetric stars and
the interior Caputo GFDM inconsistency obstruction outside the fractional-quadratic span.
-/

public section

namespace Papers.arxiv_2509_12209

open Filter Set
open scoped ContDiff Topology

/-! ### Section 4 — Local Truncation Error and Consistency -/

section Consistency

/-- Discrete local truncation residual of the explicit GNSFD scheme at `(t, S.center)` with
denominator value `φVal` and step size `dt` evaluated on a field `u : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def gnsfdLocalResidual {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (φVal t dt : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  (u (t + dt) S.center - u t S.center) / φVal -
    spatialOperatorStep P S t (u t S.center) (fun i ↦ u t (S.nbr i))

/-- Definitional unfolding of `gnsfdLocalResidual`. -/
lemma gnsfdLocalResidual_def {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (φVal t dt : ℝ) (u : ℝ → ℝ → ℝ) :
    gnsfdLocalResidual P S φVal t dt u =
      (u (t + dt) S.center - u t S.center) / φVal -
        spatialOperatorStep P S t (u t S.center) (fun i ↦ u t (S.nbr i)) :=
  rfl

private lemma abs_time_taylor_first_remainder_le {v : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {t dt M : ℝ} (ht : t ∈ interior I) (htdt : t + dt ∈ I) (hv : ContDiffOn ℝ 2 v I)
    (hM : ∀ τ ∈ I, |iteratedDeriv 2 v τ| ≤ M) :
    |(v (t + dt) - v t) - deriv v t * dt| ≤ M * dt ^ 2 / 2 := by
  by_cases hdt : dt = 0
  · subst hdt; simp
  · have hne : t ≠ t + dt := fun h ↦ hdt (by linarith)
    have hsub : uIcc t (t + dt) ⊆ I := hI.ordConnected.uIcc_subset (interior_subset ht) htdt
    have hv_at : ContDiffAt ℝ 2 v t := hv.contDiffAt (mem_interior_iff_mem_nhds.mp ht)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne (hv.mono hsub)
    have htw : taylorWithinEval v 1 (uIcc t (t + dt)) t (t + dt) = v t + deriv v t * dt := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      have hu_dom := uniqueDiffOn_uIcc hne
      have h0 : iteratedDerivWithin 0 v (uIcc t (t + dt)) t = v t := by simp
      have h1 : iteratedDerivWithin 1 v (uIcc t (t + dt)) t = deriv v t := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu_dom (hv_at.of_le (by norm_num)) left_mem_uIcc,
          iteratedDeriv_one]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
        one_mul, smul_eq_mul, h0, h1]
      ring
    rw [htw, show 1 + 1 = 2 from rfl, Nat.factorial_two, show t + dt - t = dt by ring] at hξ_eq
    norm_cast at hξ_eq
    have hrem_eq : (v (t + dt) - v t) - deriv v t * dt = iteratedDeriv 2 v ξ * dt ^ 2 / 2 := by
      linarith
    rw [hrem_eq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg dt), abs_of_pos (a := (2 : ℝ)) two_pos]
    have hbd := hM ξ (hsub (uIoo_subset_uIcc_self hξ_mem))
    have hnonneg : 0 ≤ dt ^ 2 / 2 := by positivity
    calc
      |iteratedDeriv 2 v ξ| * dt ^ 2 / 2 = |iteratedDeriv 2 v ξ| * (dt ^ 2 / 2) := by ring
      _ ≤ M * (dt ^ 2 / 2) := mul_le_mul_of_nonneg_right hbd hnonneg
      _ = M * dt ^ 2 / 2 := by ring

private lemma abs_classical_spatial_residual_le {s : ℕ} {P : FractionalPDE} {S : StarStencil s}
    {t : ℝ} {u : ℝ → ℝ → ℝ} (hP_sol : IsFractionalPDESolution P u)
    (hg : P.g t S.center (u t S.center) = 0) (ht : 0 < t) (hc_int : S.center ∈ Ioo (0 : ℝ) 1)
    {d1_err d2_err : ℝ}
    (hd1 : |discreteDeriv1 S (u t S.center) (fun i ↦ u t (S.nbr i)) - deriv (u t) S.center| ≤
      d1_err)
    (hd2 : |discreteDeriv2 S (u t S.center) (fun i ↦ u t (S.nbr i)) -
      iteratedDeriv 2 (u t) S.center| ≤ d2_err) :
    |deriv (fun τ ↦ u τ S.center) t -
        spatialOperatorStep P S t (u t S.center) (fun i ↦ u t (S.nbr i))| ≤
      |P.f₁ t S.center (u t S.center)| * d1_err +
        |P.f₂ t S.center (u t S.center)| * d2_err := by
  have hpde := (((isFractionalPDESolution_iff P u).mp hP_sol).1 t ht S.center hc_int).2.2
  rw [hpde, pdeSpatialRhs_def, spatialOperatorStep_def, hg, zero_mul, zero_mul]
  have hdiff :
      (P.f₁ t S.center (u t S.center) * deriv (u t) S.center +
          P.f₂ t S.center (u t S.center) * iteratedDeriv 2 (u t) S.center + 0 +
          P.h t S.center (u t S.center)) -
        (P.f₁ t S.center (u t S.center) *
            discreteDeriv1 S (u t S.center) (fun i ↦ u t (S.nbr i)) +
          P.f₂ t S.center (u t S.center) *
            discreteDeriv2 S (u t S.center) (fun i ↦ u t (S.nbr i)) + 0 +
          P.h t S.center (u t S.center)) =
        P.f₁ t S.center (u t S.center) *
            (deriv (u t) S.center -
              discreteDeriv1 S (u t S.center) (fun i ↦ u t (S.nbr i))) +
          P.f₂ t S.center (u t S.center) *
            (iteratedDeriv 2 (u t) S.center -
              discreteDeriv2 S (u t S.center) (fun i ↦ u t (S.nbr i))) := by ring
  rw [hdiff]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_sub_comm (deriv (u t) S.center),
    abs_sub_comm (iteratedDeriv 2 (u t) S.center)]
  exact add_le_add (mul_le_mul_of_nonneg_left hd1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hd2 (abs_nonneg _))

private lemma abs_gnsfdLocalResidual_le_of_bounds {s : ℕ} {P : FractionalPDE} {S : StarStencil s}
    {φVal t dt : ℝ} {u : ℝ → ℝ → ℝ} {I_t : Set ℝ} {M_t Cφ R₁ R₂ : ℝ}
    (hIt : Convex ℝ I_t) (ht_mem : t ∈ interior I_t) (htdt_mem : t + dt ∈ I_t)
    (hu_t : ContDiffOn ℝ 2 (fun τ ↦ u τ S.center) I_t)
    (hMt : ∀ τ ∈ I_t, |iteratedDeriv 2 (fun τ' ↦ u τ' S.center) τ| ≤ M_t)
    (hφ_pos : 0 < φVal) (hφ_err : |φVal - dt| ≤ Cφ * dt ^ 2)
    (hsp : |deriv (fun τ ↦ u τ S.center) t -
        spatialOperatorStep P S t (u t S.center) (fun i ↦ u t (S.nbr i))| ≤
      |P.f₁ t S.center (u t S.center)| * R₁ + |P.f₂ t S.center (u t S.center)| * R₂) :
    |gnsfdLocalResidual P S φVal t dt u| ≤
      (M_t / 2 + |deriv (fun τ ↦ u τ S.center) t| * Cφ) * dt ^ 2 / φVal +
        |P.f₁ t S.center (u t S.center)| * R₁ + |P.f₂ t S.center (u t S.center)| * R₂ := by
  have htime_rem := abs_time_taylor_first_remainder_le hIt ht_mem htdt_mem hu_t hMt
  have htime_err := abs_nonstandardTimeQuot_sub_deriv_le
    (φ := fun _ ↦ φVal) (v := fun τ ↦ u τ S.center) hφ_pos htime_rem hφ_err
  have hsplit : gnsfdLocalResidual P S φVal t dt u =
      ((u (t + dt) S.center - u t S.center) / φVal - deriv (fun τ ↦ u τ S.center) t) +
        (deriv (fun τ ↦ u τ S.center) t -
          spatialOperatorStep P S t (u t S.center) (fun i ↦ u t (S.nbr i))) := by
    rw [gnsfdLocalResidual_def]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  simpa only [add_assoc] using add_le_add htime_err hsp

/-- Quantitative classical-PDE consistency bound for the GNSFD local truncation residual when the
fractional spatial coefficient vanishes at `(t, S.center)`: combines the non-standard temporal
consistency error with the classical GFDM spatial Taylor remainder bounds. -/
theorem gnsfdLocalResidual_classical_le {s : ℕ} {P : FractionalPDE} {S : StarStencil s}
    {φVal t dt : ℝ} {u : ℝ → ℝ → ℝ} {I_t I_x : Set ℝ} {M_t M_x Cφ : ℝ}
    (hS : S.IsNonDegenerate) (hP_sol : IsFractionalPDESolution P u)
    (hg : P.g t S.center (u t S.center) = 0)
    (ht : 0 < t) (hc_int : S.center ∈ Ioo (0 : ℝ) 1)
    (hIt : Convex ℝ I_t) (ht_mem : t ∈ interior I_t) (htdt_mem : t + dt ∈ I_t)
    (hu_t : ContDiffOn ℝ 2 (fun τ ↦ u τ S.center) I_t)
    (hMt : ∀ τ ∈ I_t, |iteratedDeriv 2 (fun τ' ↦ u τ' S.center) τ| ≤ M_t)
    (hIx : Convex ℝ I_x) (hc_Ix : S.center ∈ interior I_x) (hnbr_Ix : ∀ i : Fin s, S.nbr i ∈ I_x)
    (hu_x : ContDiffOn ℝ 3 (u t) I_x)
    (hMx : ∀ x ∈ I_x, |iteratedDeriv 3 (u t) x| ≤ M_x)
    (hφ_pos : 0 < φVal) (hφ_err : |φVal - dt| ≤ Cφ * dt ^ 2) :
    |gnsfdLocalResidual P S φVal t dt u| ≤
      (M_t / 2 + |deriv (fun τ ↦ u τ S.center) t| * Cφ) * dt ^ 2 / φVal +
        |P.f₁ t S.center (u t S.center)| * (M_x / 6) *
          ∑ i : Fin s, |classicalLambda S i 0| * |S.offset i| ^ 3 +
        |P.f₂ t S.center (u t S.center)| * (M_x / 6) *
          ∑ i : Fin s, |classicalLambda S i 1| * |S.offset i| ^ 3 := by
  have hd1 := abs_discreteDeriv1_sub_deriv_le hS hIx hc_Ix hnbr_Ix hu_x hMx
  have hd2 := abs_discreteDeriv2_sub_deriv2_le hS hIx hc_Ix hnbr_Ix hu_x hMx
  have hsp := abs_classical_spatial_residual_le hP_sol hg ht hc_int hd1 hd2
  simpa only [mul_assoc] using
    abs_gnsfdLocalResidual_le_of_bounds hIt ht_mem htdt_mem hu_t hMt hφ_pos hφ_err hsp

/-- Symmetric $O(h^2)$-in-space refinement of `gnsfdLocalResidual_classical_le` on $C^4$ spatial
data satisfying the third-moment symmetry condition $\sum_i \Lambda_{i,2} h_i^3 = 0$. -/
theorem gnsfdLocalResidual_classical_le_symmetric {s : ℕ} {P : FractionalPDE} {S : StarStencil s}
    {φVal t dt : ℝ} {u : ℝ → ℝ → ℝ} {I_t I_x : Set ℝ} {M_t M_x3 M_x4 Cφ : ℝ}
    (hS : S.IsNonDegenerate)
    (hsym : ∑ i : Fin s, classicalLambda S i 1 * S.offset i ^ 3 = 0)
    (hP_sol : IsFractionalPDESolution P u)
    (hg : P.g t S.center (u t S.center) = 0)
    (ht : 0 < t) (hc_int : S.center ∈ Ioo (0 : ℝ) 1)
    (hIt : Convex ℝ I_t) (ht_mem : t ∈ interior I_t) (htdt_mem : t + dt ∈ I_t)
    (hu_t : ContDiffOn ℝ 2 (fun τ ↦ u τ S.center) I_t)
    (hMt : ∀ τ ∈ I_t, |iteratedDeriv 2 (fun τ' ↦ u τ' S.center) τ| ≤ M_t)
    (hIx : Convex ℝ I_x) (hc_Ix : S.center ∈ interior I_x) (hnbr_Ix : ∀ i : Fin s, S.nbr i ∈ I_x)
    (hu_x : ContDiffOn ℝ 4 (u t) I_x)
    (hMx3 : ∀ x ∈ I_x, |iteratedDeriv 3 (u t) x| ≤ M_x3)
    (hMx4 : ∀ x ∈ I_x, |iteratedDeriv 4 (u t) x| ≤ M_x4)
    (hφ_pos : 0 < φVal) (hφ_err : |φVal - dt| ≤ Cφ * dt ^ 2) :
    |gnsfdLocalResidual P S φVal t dt u| ≤
      (M_t / 2 + |deriv (fun τ ↦ u τ S.center) t| * Cφ) * dt ^ 2 / φVal +
        |P.f₁ t S.center (u t S.center)| * (M_x3 / 6) *
          ∑ i : Fin s, |classicalLambda S i 0| * |S.offset i| ^ 3 +
        |P.f₂ t S.center (u t S.center)| * (M_x4 / 24) *
          ∑ i : Fin s, |classicalLambda S i 1| * |S.offset i| ^ 4 := by
  have hd1 := abs_discreteDeriv1_sub_deriv_le hS hIx hc_Ix hnbr_Ix (hu_x.of_le (by norm_num)) hMx3
  have hd2 := abs_discreteDeriv2_sub_deriv2_le_symmetric hS hsym hIx hc_Ix hnbr_Ix hu_x hMx4
  have hsp := abs_classical_spatial_residual_le hP_sol hg ht hc_int hd1 hd2
  simpa only [mul_assoc] using
    abs_gnsfdLocalResidual_le_of_bounds hIt ht_mem htdt_mem hu_t hMt hφ_pos hφ_err hsp

/-- Joint asymptotic consistency of the GNSFD scheme on classical PDEs (`P.g = 0` at
`(t, S.center, u t S.center)`): under denominator admissibility `IsDenominatorFunction φ`,
non-degeneracy of `S`, and spatial $C^3$ regularity around `S.center`, the local residual under
`(dt, h) ↦ (φ dt, S.scale h)` converges to `0` as `(dt, h) → (0⁺, 0⁺)`. -/
theorem tendsto_gnsfdLocalResidual_classical_zero {s : ℕ} {P : FractionalPDE}
    {S : StarStencil s} {φ : ℝ → ℝ} {t : ℝ} {u : ℝ → ℝ → ℝ}
    (hS : S.IsNonDegenerate) (hφ : IsDenominatorFunction φ)
    (hP_sol : IsFractionalPDESolution P u) (hg : P.g t S.center (u t S.center) = 0)
    (ht : 0 < t) (hc_int : S.center ∈ Ioo (0 : ℝ) 1) (hu_x : ContDiffAt ℝ 3 (u t) S.center) :
    Tendsto (fun p : ℝ × ℝ ↦ gnsfdLocalResidual P (S.scale p.2) (φ p.1) t p.1 u)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  have hsol := ((isFractionalPDESolution_iff P u).mp hP_sol).1 t ht S.center hc_int
  have htime : Tendsto (fun dt : ℝ ↦ (u (t + dt) S.center - u t S.center) / φ dt)
      (𝓝[>] 0) (𝓝 (deriv (fun τ ↦ u τ S.center) t)) :=
    tendsto_nonstandardTimeQuot_nhdsGT hφ hsol.1.hasDerivAt
  obtain ⟨U, hU_nhds, hU_cd⟩ := hu_x.contDiffOn (m := (3 : ℕ)) le_rfl (by simp)
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hclosed_sub : Metric.closedBall S.center r ⊆ Metric.ball S.center r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀_pos)
  have hclosed_cd : ContDiffOn ℝ 3 (u t) (Metric.closedBall S.center r) :=
    hU_cd.mono (hclosed_sub.trans hr₀_ball)
  have hball_cd : ContDiffOn ℝ 3 (u t) (Metric.ball S.center r₀) := hU_cd.mono hr₀_ball
  have hderiv3_cont : ContinuousOn (iteratedDeriv 3 (u t)) (Metric.ball S.center r₀) := by
    have hwithin :=
      hball_cd.continuousOn_iteratedDerivWithin (m := 3) le_rfl Metric.isOpen_ball.uniqueDiffOn
    exact hwithin.congr fun x hx ↦
      (iteratedDerivWithin_of_isOpen (n := 3) (f := u t) Metric.isOpen_ball hx).symm
  obtain ⟨M_x, hMx_bound⟩ :=
    isCompact_closedBall S.center r |>.exists_bound_of_continuousOn
      (hderiv3_cont.mono hclosed_sub)
  have hMx : ∀ x ∈ Metric.closedBall S.center r, |iteratedDeriv 3 (u t) x| ≤ M_x :=
    fun x hx ↦ by simpa only [Real.norm_eq_abs] using hMx_bound x hx
  have hIx : Convex ℝ (Metric.closedBall S.center r) := convex_closedBall S.center r
  have hc_Ix : S.center ∈ interior (Metric.closedBall S.center r) :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
  let δ : ℝ := r / (S.maxRadius + 1)
  have hden_pos : 0 < S.maxRadius + 1 := add_pos_of_nonneg_of_pos S.maxRadius_nonneg one_pos
  have hδ_pos : 0 < δ := div_pos hr_pos hden_pos
  have hnbr_in : ∀ {h : ℝ}, 0 < h → h < δ →
      ∀ i : Fin s, (S.scale h).nbr i ∈ Metric.closedBall S.center r := by
    intro h hh0 hhδ i
    rw [Metric.mem_closedBall, Real.dist_eq, StarStencil.scale_nbr, add_sub_cancel_left, abs_mul,
      abs_of_pos hh0]
    have hle : δ * S.maxRadius ≤ r := by
      dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]; nlinarith [hr_pos]
    exact (mul_le_mul_of_nonneg_left (S.abs_offset_le_maxRadius i) hh0.le).trans
      ((mul_le_mul_of_nonneg_right hhδ.le S.maxRadius_nonneg).trans hle)
  have hd1_tend : Tendsto (fun h : ℝ ↦
      discreteDeriv1 (S.scale h) (u t S.center) (fun i ↦ u t ((S.scale h).nbr i)) -
        deriv (u t) S.center) (𝓝[>] 0) (𝓝 0) := by
    let C₁ : ℝ := (M_x / 6) * ∑ i : Fin s, |classicalLambda S i 0| * |S.offset i| ^ 3
    have hbound : ∀ᶠ h in 𝓝[>] 0,
        ‖discreteDeriv1 (S.scale h) (u t S.center) (fun i ↦ u t ((S.scale h).nbr i)) -
            deriv (u t) S.center‖ ≤ C₁ * h ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
      have hSh : (S.scale h).IsNonDegenerate :=
        (StarStencil.isNonDegenerate_scale_iff S h).mpr ⟨hh.1.ne', hS⟩
      rw [Real.norm_eq_abs, ← StarStencil.scale_center S h]
      calc
        |discreteDeriv1 (S.scale h) (u t (S.scale h).center)
            (fun i ↦ u t ((S.scale h).nbr i)) - deriv (u t) (S.scale h).center|
            ≤ (M_x / 6) * ∑ i : Fin s,
                |classicalLambda (S.scale h) i 0| * |(S.scale h).offset i| ^ 3 :=
              abs_discreteDeriv1_sub_deriv_le hSh hIx hc_Ix (hnbr_in hh.1 hh.2) hclosed_cd hMx
        _ = C₁ * h ^ 2 := by
              rw [sum_abs_classicalLambda_zero_mul_offset_cube_scale S hh.1.ne']
              dsimp [C₁]; ring
    have hlim : Tendsto (fun h : ℝ ↦ C₁ * h ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun h : ℝ ↦ C₁ * h ^ 2) (𝓝 (0 : ℝ)) (𝓝 (C₁ * (0 : ℝ) ^ 2)) :=
        ((continuous_id.pow 2).const_mul C₁).tendsto 0
      simpa using hc.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound hlim
  have hd2_tend : Tendsto (fun h : ℝ ↦
      discreteDeriv2 (S.scale h) (u t S.center) (fun i ↦ u t ((S.scale h).nbr i)) -
        iteratedDeriv 2 (u t) S.center) (𝓝[>] 0) (𝓝 0) := by
    let C₂ : ℝ := (M_x / 6) * ∑ i : Fin s, |classicalLambda S i 1| * |S.offset i| ^ 3
    have hbound : ∀ᶠ h in 𝓝[>] 0,
        ‖discreteDeriv2 (S.scale h) (u t S.center) (fun i ↦ u t ((S.scale h).nbr i)) -
            iteratedDeriv 2 (u t) S.center‖ ≤ C₂ * |h| := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
      have hSh : (S.scale h).IsNonDegenerate :=
        (StarStencil.isNonDegenerate_scale_iff S h).mpr ⟨hh.1.ne', hS⟩
      rw [Real.norm_eq_abs, ← StarStencil.scale_center S h]
      calc
        |discreteDeriv2 (S.scale h) (u t (S.scale h).center)
            (fun i ↦ u t ((S.scale h).nbr i)) - iteratedDeriv 2 (u t) (S.scale h).center|
            ≤ (M_x / 6) * ∑ i : Fin s,
                |classicalLambda (S.scale h) i 1| * |(S.scale h).offset i| ^ 3 :=
              abs_discreteDeriv2_sub_deriv2_le hSh hIx hc_Ix (hnbr_in hh.1 hh.2) hclosed_cd hMx
        _ = C₂ * |h| := by
              rw [sum_abs_classicalLambda_one_mul_offset_cube_scale S hh.1.ne']
              dsimp [C₂]; ring
    have hlim : Tendsto (fun h : ℝ ↦ C₂ * |h|) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun h : ℝ ↦ C₂ * |h|) (𝓝 (0 : ℝ)) (𝓝 (C₂ * |(0 : ℝ)|)) :=
        (continuous_abs.const_mul C₂).tendsto 0
      simpa using hc.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound hlim
  have hspatial_tend : Tendsto (fun h : ℝ ↦
      spatialOperatorStep P (S.scale h) t (u t S.center) (fun i ↦ u t ((S.scale h).nbr i)))
      (𝓝[>] 0) (𝓝 (deriv (fun τ ↦ u τ S.center) t)) := by
    have hcomb : Tendsto (fun h : ℝ ↦
        deriv (fun τ ↦ u τ S.center) t +
          P.f₁ t S.center (u t S.center) *
            (discreteDeriv1 (S.scale h) (u t S.center) (fun i ↦ u t ((S.scale h).nbr i)) -
              deriv (u t) S.center) +
          P.f₂ t S.center (u t S.center) *
            (discreteDeriv2 (S.scale h) (u t S.center) (fun i ↦ u t ((S.scale h).nbr i)) -
              iteratedDeriv 2 (u t) S.center))
        (𝓝[>] 0)
        (𝓝 (deriv (fun τ ↦ u τ S.center) t +
          P.f₁ t S.center (u t S.center) * 0 + P.f₂ t S.center (u t S.center) * 0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hd1_tend)).add
        (tendsto_const_nhds.mul hd2_tend)
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun h ↦ ?_
    rw [spatialOperatorStep_def, StarStencil.scale_center, hg, zero_mul, add_zero, hsol.2.2,
      pdeSpatialRhs_def, hg, zero_mul, add_zero]
    ring
  simpa only [Function.comp_def, sub_self, gnsfdLocalResidual_def, StarStencil.scale_center] using
    (htime.comp tendsto_fst).sub (hspatial_tend.comp tendsto_snd)

private lemma caputo_fractional_quadratic_eqs {s : ℕ} {P : FractionalPDE} {S : StarStencil s}
    {t c₀ c₁ c₂ : ℝ} {u : ℝ → ℝ → ℝ} (hS : S.IsNonDegenerate) (hα0 : 0 < P.order)
    (hα1 : P.order < 1) (hanch : P.anchor = 0) (hc_pos : 0 < S.center)
    (hn : ∀ i : Fin s, 0 ≤ S.nbr i)
    (hu_quad : ∀ x ≥ 0, u t x = c₀ + c₁ * x ^ P.order + c₂ * x ^ (2 * P.order)) :
    let q : ℝ → ℝ := fun x ↦ c₀ + c₁ * x ^ P.order + c₂ * x ^ (2 * P.order)
    discreteCaputoDeriv S P.order (u t S.center) (fun i ↦ u t (S.nbr i)) =
      MeasureTheory.caputoDeriv P.order 0 q S.center ∧
    MeasureTheory.caputoDerivCeil P.order P.anchor (u t) S.center =
      MeasureTheory.caputoDeriv P.order 0 q S.center := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hu_quad S.center hc_pos.le,
      show (fun i : Fin s ↦ u t (S.nbr i)) = fun i ↦
          (c₀ + c₁ * (S.nbr i) ^ P.order + c₂ * (S.nbr i) ^ (2 * P.order)) from
        funext fun i ↦ hu_quad (S.nbr i) (hn i)]
    exact (discreteCaputoDeriv_fractional_quadratic hα0 hα1 hc_pos hn hS c₀ c₁ c₂).1
  · rw [MeasureTheory.caputoDerivCeil_eq_caputoDeriv hα0 hα1, hanch,
      ← MeasureTheory.caputoDerivOrder_one P.order 0 (u t) S.center,
      ← MeasureTheory.caputoDerivOrder_one P.order 0 _ S.center]
    exact MeasureTheory.caputoDerivOrder_congr (m := 1) fun y hy ↦ hu_quad y hy.1.le

/-- Fractional-quadratic exactness bound for pure fractional PDEs (`P.f₁ = 0`, `P.f₂ = 0` at
`(t, S.center, u t S.center)`, `0 < P.order < 1`, `P.anchor = 0`, `0 < S.center`): the discrete
Caputo GFDM error vanishes identically (`discreteCaputoDeriv_fractional_quadratic`), leaving only
the non-standard temporal consistency error. -/
theorem gnsfdLocalResidual_fractional_quadratic_le {s : ℕ} {P : FractionalPDE}
    {S : StarStencil s} {φVal t dt : ℝ} {u : ℝ → ℝ → ℝ}
    {I_t : Set ℝ} {M_t Cφ c₀ c₁ c₂ : ℝ}
    (hS : S.IsNonDegenerate)
    (hα0 : 0 < P.order) (hα1 : P.order < 1)
    (hanch : P.anchor = 0)
    (hc_pos : 0 < S.center) (hc_lt : S.center < 1)
    (hn : ∀ i : Fin s, 0 ≤ S.nbr i)
    (hP_sol : IsFractionalPDESolution P u)
    (hf₁ : P.f₁ t S.center (u t S.center) = 0)
    (hf₂ : P.f₂ t S.center (u t S.center) = 0)
    (hu_quad : ∀ x ≥ 0, u t x = c₀ + c₁ * x ^ P.order + c₂ * x ^ (2 * P.order))
    (ht : 0 < t)
    (hIt : Convex ℝ I_t) (ht_mem : t ∈ interior I_t) (htdt_mem : t + dt ∈ I_t)
    (hu_t : ContDiffOn ℝ 2 (fun τ ↦ u τ S.center) I_t)
    (hMt : ∀ τ ∈ I_t, |iteratedDeriv 2 (fun τ' ↦ u τ' S.center) τ| ≤ M_t)
    (hφ_pos : 0 < φVal) (hφ_err : |φVal - dt| ≤ Cφ * dt ^ 2) :
    |gnsfdLocalResidual P S φVal t dt u| ≤
      (M_t / 2 + |deriv (fun τ ↦ u τ S.center) t| * Cφ) * dt ^ 2 / φVal := by
  have htime_rem := abs_time_taylor_first_remainder_le hIt ht_mem htdt_mem hu_t hMt
  have htime_err := abs_nonstandardTimeQuot_sub_deriv_le
    (φ := fun _ ↦ φVal) (v := fun τ ↦ u τ S.center) hφ_pos htime_rem hφ_err
  obtain ⟨hcap_exact, hcap_congr⟩ :=
    caputo_fractional_quadratic_eqs hS hα0 hα1 hanch hc_pos hn hu_quad
  have hpde := (((isFractionalPDESolution_iff P u).mp hP_sol).1 t ht S.center ⟨hc_pos, hc_lt⟩).2.2
  have hsp_eq :
      spatialOperatorStep P S t (u t S.center) (fun i ↦ u t (S.nbr i)) =
        deriv (fun τ ↦ u τ S.center) t := by
    rw [spatialOperatorStep_def, hf₁, hf₂, zero_mul, zero_mul, zero_add, zero_add, hcap_exact,
      hpde, pdeSpatialRhs_def, hf₁, hf₂, zero_mul, zero_mul, zero_add, zero_add, hcap_congr]
  rwa [gnsfdLocalResidual_def, hsp_eq]

/-- Mixed integer-plus-fractional consistency bound on fractional quadratics (`0 < P.order < 1`,
`P.anchor = 0`, `0 < S.center`): even with nonzero `P.f₁` and `P.f₂`, the Caputo GFDM
discretization error vanishes identically, leaving only temporal and classical spatial truncation
errors. -/
theorem gnsfdLocalResidual_fractional_quadratic_mixed_le {s : ℕ} {P : FractionalPDE}
    {S : StarStencil s} {φVal t dt : ℝ} {u : ℝ → ℝ → ℝ}
    {I_t I_x : Set ℝ} {M_t M_x Cφ c₀ c₁ c₂ : ℝ}
    (hS : S.IsNonDegenerate)
    (hα0 : 0 < P.order) (hα1 : P.order < 1)
    (hanch : P.anchor = 0)
    (hc_pos : 0 < S.center) (hc_lt : S.center < 1)
    (hn : ∀ i : Fin s, 0 ≤ S.nbr i)
    (hP_sol : IsFractionalPDESolution P u)
    (hu_quad : ∀ x ≥ 0, u t x = c₀ + c₁ * x ^ P.order + c₂ * x ^ (2 * P.order))
    (ht : 0 < t)
    (hIt : Convex ℝ I_t) (ht_mem : t ∈ interior I_t) (htdt_mem : t + dt ∈ I_t)
    (hu_t : ContDiffOn ℝ 2 (fun τ ↦ u τ S.center) I_t)
    (hMt : ∀ τ ∈ I_t, |iteratedDeriv 2 (fun τ' ↦ u τ' S.center) τ| ≤ M_t)
    (hIx : Convex ℝ I_x) (hc_Ix : S.center ∈ interior I_x) (hnbr_Ix : ∀ i : Fin s, S.nbr i ∈ I_x)
    (hu_x : ContDiffOn ℝ 3 (u t) I_x)
    (hMx : ∀ x ∈ I_x, |iteratedDeriv 3 (u t) x| ≤ M_x)
    (hφ_pos : 0 < φVal) (hφ_err : |φVal - dt| ≤ Cφ * dt ^ 2) :
    |gnsfdLocalResidual P S φVal t dt u| ≤
      (M_t / 2 + |deriv (fun τ ↦ u τ S.center) t| * Cφ) * dt ^ 2 / φVal +
        |P.f₁ t S.center (u t S.center)| * (M_x / 6) *
          ∑ i : Fin s, |classicalLambda S i 0| * |S.offset i| ^ 3 +
        |P.f₂ t S.center (u t S.center)| * (M_x / 6) *
          ∑ i : Fin s, |classicalLambda S i 1| * |S.offset i| ^ 3 := by
  have hd1 := abs_discreteDeriv1_sub_deriv_le hS hIx hc_Ix hnbr_Ix hu_x hMx
  have hd2 := abs_discreteDeriv2_sub_deriv2_le hS hIx hc_Ix hnbr_Ix hu_x hMx
  obtain ⟨hcap_exact, hcap_congr⟩ :=
    caputo_fractional_quadratic_eqs hS hα0 hα1 hanch hc_pos hn hu_quad
  have hpde := (((isFractionalPDESolution_iff P u).mp hP_sol).1 t ht S.center ⟨hc_pos, hc_lt⟩).2.2
  have hsp :
      |deriv (fun τ ↦ u τ S.center) t -
          spatialOperatorStep P S t (u t S.center) (fun i ↦ u t (S.nbr i))| ≤
        |P.f₁ t S.center (u t S.center)| *
            ((M_x / 6) * ∑ i : Fin s, |classicalLambda S i 0| * |S.offset i| ^ 3) +
          |P.f₂ t S.center (u t S.center)| *
            ((M_x / 6) * ∑ i : Fin s, |classicalLambda S i 1| * |S.offset i| ^ 3) := by
    rw [hpde, pdeSpatialRhs_def, spatialOperatorStep_def, hcap_exact, hcap_congr]
    have hdiff :
        (P.f₁ t S.center (u t S.center) * deriv (u t) S.center +
            P.f₂ t S.center (u t S.center) * iteratedDeriv 2 (u t) S.center +
            P.g t S.center (u t S.center) *
              MeasureTheory.caputoDeriv P.order 0
                (fun x ↦ c₀ + c₁ * x ^ P.order + c₂ * x ^ (2 * P.order)) S.center +
            P.h t S.center (u t S.center)) -
          (P.f₁ t S.center (u t S.center) *
              discreteDeriv1 S (u t S.center) (fun i ↦ u t (S.nbr i)) +
            P.f₂ t S.center (u t S.center) *
              discreteDeriv2 S (u t S.center) (fun i ↦ u t (S.nbr i)) +
            P.g t S.center (u t S.center) *
              MeasureTheory.caputoDeriv P.order 0
                (fun x ↦ c₀ + c₁ * x ^ P.order + c₂ * x ^ (2 * P.order)) S.center +
            P.h t S.center (u t S.center)) =
          P.f₁ t S.center (u t S.center) *
              (deriv (u t) S.center - discreteDeriv1 S (u t S.center) (fun i ↦ u t (S.nbr i))) +
            P.f₂ t S.center (u t S.center) *
              (iteratedDeriv 2 (u t) S.center -
                discreteDeriv2 S (u t S.center) (fun i ↦ u t (S.nbr i))) := by ring
    rw [hdiff]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm (deriv (u t) S.center),
      abs_sub_comm (iteratedDeriv 2 (u t) S.center)]
    exact add_le_add (mul_le_mul_of_nonneg_left hd1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hd2 (abs_nonneg _))
  simpa only [mul_assoc] using
    abs_gnsfdLocalResidual_le_of_bounds hIt ht_mem htdt_mem hu_t hMt hφ_pos hφ_err hsp

private lemma scale_eq_scaleStencil_of_center_zero {s : ℕ} {S : StarStencil s}
    (hc : S.center = 0) (h : ℝ) :
    S.scale h = scaleStencil S h := by
  ext i <;> simp [StarStencil.offset_def, hc]

/-- Basepoint $x_0 = 0$ consistency of the full GNSFD local residual: when `S.center = 0`,
`0 ≤ S.nbr i`, `0 < P.order`, `P.f₁ = 0` and `P.f₂ = 0` at `(t, 0, u t 0)`, `u` satisfies the
limiting time-fractional PDE relation at $x_0 = 0$ together with a local $O(x^{3\alpha})$
fractional Taylor remainder bound on `[0, r]`, and `IsDenominatorFunction φ`, the full GNSFD
local residual under `(dt, h) ↦ (φ dt, S.scale h)` vanishes as `(dt, h) → (0⁺, 0⁺)`. -/
theorem tendsto_gnsfdLocalResidual_basepoint_zero {s : ℕ} {P : FractionalPDE}
    {S : StarStencil s} {φ : ℝ → ℝ} {t ut0 c₁ c₂ M : ℝ} {u : ℝ → ℝ → ℝ}
    (hS : S.IsNonDegenerate) (hc : S.center = 0) (hn : ∀ i : Fin s, 0 ≤ S.nbr i)
    (hα : 0 < P.order) (hφ : IsDenominatorFunction φ)
    (hf₁ : P.f₁ t 0 (u t 0) = 0) (hf₂ : P.f₂ t 0 (u t 0) = 0)
    (hu_t : HasDerivAt (fun τ ↦ u τ 0) ut0 t)
    (hpde0 : ut0 = P.g t 0 (u t 0) * (c₁ * Real.Gamma (P.order + 1)) + P.h t 0 (u t 0))
    (hrem : ∃ r > 0, ∀ x ∈ Icc (0 : ℝ) r,
      |u t x - (u t 0 + c₁ * x ^ P.order + c₂ * x ^ (2 * P.order))| ≤ M * x ^ (3 * P.order)) :
    Tendsto (fun p : ℝ × ℝ ↦ gnsfdLocalResidual P (S.scale p.2) (φ p.1) t p.1 u)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  have htime : Tendsto (fun dt : ℝ ↦ (u (t + dt) 0 - u t 0) / φ dt) (𝓝[>] 0) (𝓝 ut0) :=
    tendsto_nonstandardTimeQuot_nhdsGT hφ hu_t
  obtain ⟨r, hr_pos, hr_bound⟩ := hrem
  let δ : ℝ := r / (S.maxRadius + 1)
  have hden_pos : 0 < S.maxRadius + 1 := add_pos_of_nonneg_of_pos S.maxRadius_nonneg one_pos
  have hδ_pos : 0 < δ := div_pos hr_pos hden_pos
  have hcap_tend : Tendsto (fun h : ℝ ↦
      discreteCaputoDeriv (S.scale h) P.order (u t 0) (fun i ↦ u t ((S.scale h).nbr i)) -
        c₁ * Real.Gamma (P.order + 1)) (𝓝[>] 0) (𝓝 0) := by
    let Ccap : ℝ := M * ∑ i : Fin s, (S.nbr i) ^ (3 * P.order) * |caputoLambda S P.order i 0|
    have hbound : ∀ᶠ h in 𝓝[>] 0,
        ‖discreteCaputoDeriv (S.scale h) P.order (u t 0) (fun i ↦ u t ((S.scale h).nbr i)) -
            c₁ * Real.Gamma (P.order + 1)‖ ≤ Ccap * h ^ (2 * P.order) := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
      have hscale_eq : S.scale h = scaleStencil S h := scale_eq_scaleStencil_of_center_zero hc h
      have hnbr_bound : ∀ i : Fin s,
          |u t (h * S.nbr i) - (u t 0 + c₁ * (h * S.nbr i) ^ P.order +
            c₂ * (h * S.nbr i) ^ (2 * P.order))| ≤ M * (h * S.nbr i) ^ (3 * P.order) := by
        intro i
        refine hr_bound (h * S.nbr i) ⟨mul_nonneg hh.1.le (hn i), ?_⟩
        have hoff : S.nbr i ≤ S.maxRadius := by
          simpa [StarStencil.offset_def, hc, abs_of_nonneg (hn i)] using S.abs_offset_le_maxRadius i
        have hle : δ * S.maxRadius ≤ r := by
          dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]; nlinarith [hr_pos]
        exact (mul_le_mul_of_nonneg_left hoff hh.1.le).trans
          ((mul_le_mul_of_nonneg_right hh.2.le S.maxRadius_nonneg).trans hle)
      rw [Real.norm_eq_abs, hscale_eq]
      simpa only [scaleStencil_nbr] using
        discreteCaputoDeriv_basepoint_scale_error hα hh.1 hc hn hS hnbr_bound
    have hlim : Tendsto (fun h : ℝ ↦ Ccap * h ^ (2 * P.order)) (𝓝[>] 0) (𝓝 0) := by
      have hp : (0 : ℝ) < 2 * P.order := by positivity
      have hc0 := ((Real.continuousAt_rpow_const 0 (2 * P.order) (Or.inr hp.le)).tendsto.const_mul
        Ccap)
      rw [Real.zero_rpow hp.ne', mul_zero] at hc0
      exact hc0.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound hlim
  have hspatial_tend : Tendsto (fun h : ℝ ↦
      spatialOperatorStep P (S.scale h) t (u t 0) (fun i ↦ u t ((S.scale h).nbr i)))
      (𝓝[>] 0) (𝓝 ut0) := by
    have hcomb : Tendsto (fun h : ℝ ↦
        P.g t 0 (u t 0) * (c₁ * Real.Gamma (P.order + 1) +
          (discreteCaputoDeriv (S.scale h) P.order (u t 0) (fun i ↦ u t ((S.scale h).nbr i)) -
            c₁ * Real.Gamma (P.order + 1))) + P.h t 0 (u t 0))
        (𝓝[>] 0)
        (𝓝 (P.g t 0 (u t 0) * (c₁ * Real.Gamma (P.order + 1) + 0) + P.h t 0 (u t 0))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add hcap_tend)).add tendsto_const_nhds
    rw [add_zero, ← hpde0] at hcomb
    refine hcomb.congr fun h ↦ ?_
    rw [spatialOperatorStep_def, StarStencil.scale_center, hc, hf₁, hf₂, zero_mul, zero_mul,
      zero_add, zero_add]
    ring
  simpa only [Function.comp_def, sub_self, gnsfdLocalResidual_def, StarStencil.scale_center, hc]
    using (htime.comp tendsto_fst).sub (hspatial_tend.comp tendsto_snd)

/-- Intended-domain classical consistency witness on `sampleAdvectionDiffusionPDE`,
`sampleAdvectionDiffusionSol`, `StarStencil.sampleTwoSidedStencil`, and `expDenom 1`. -/
theorem sampleAdvectionDiffusion_localResidual_tendsto_zero :
    Tendsto (fun p : ℝ × ℝ ↦
        gnsfdLocalResidual sampleAdvectionDiffusionPDE
          (StarStencil.sampleTwoSidedStencil.scale p.2) (expDenom 1 p.1) 1 p.1
          sampleAdvectionDiffusionSol)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  have hg : sampleAdvectionDiffusionPDE.g 1 StarStencil.sampleTwoSidedStencil.center
      (sampleAdvectionDiffusionSol 1 StarStencil.sampleTwoSidedStencil.center) = 0 := rfl
  have hcenter : StarStencil.sampleTwoSidedStencil.center = (0.2 : ℝ) := rfl
  have hc_int : StarStencil.sampleTwoSidedStencil.center ∈ Ioo (0 : ℝ) 1 := by
    rw [hcenter]; constructor <;> norm_num
  have hu_cd : ContDiffAt ℝ 3 (sampleAdvectionDiffusionSol 1)
      StarStencil.sampleTwoSidedStencil.center := by
    have hfun : sampleAdvectionDiffusionSol 1 = fun x : ℝ ↦ x * (1 - x) * Real.exp (-1) := rfl
    rw [hfun]
    exact ((contDiff_id.mul (contDiff_const.sub contDiff_id)).mul contDiff_const).contDiffAt
  exact tendsto_gnsfdLocalResidual_classical_zero
    StarStencil.sampleTwoSidedStencil_isNonDegenerate_and_inUnitInterval.1
    (isDenominatorFunction_expDenom one_ne_zero)
    isFractionalPDESolution_sampleAdvectionDiffusion hg one_pos hc_int hu_cd

/-- Sample $\alpha = 1/2$ fractional PDE problem with $g = 1$ and exact fractional-quadratic
solution $(x^{1/2} - x)e^{-t}$. -/
@[expose] noncomputable def sampleHalfOrderPDE : FractionalPDE where
  order := 1 / 2
  anchor := 0
  f₁ := fun _ _ _ ↦ 0
  f₂ := fun _ _ _ ↦ 0
  g := fun _ _ _ ↦ 1
  h := fun t x _ ↦
    -(x ^ (1 / 2 : ℝ) - x) * Real.exp (-t) -
      (Real.Gamma (3 / 2 : ℝ) - x ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ)) * Real.exp (-t)
  u₀ := fun x ↦ x ^ (1 / 2 : ℝ) - x
  uL := 0
  uR := 0

/-- Exact solution $(x^{1/2} - x)e^{-t}$ of `sampleHalfOrderPDE`. -/
@[expose] noncomputable def sampleHalfOrderSol (t x : ℝ) : ℝ :=
  (x ^ (1 / 2 : ℝ) - x) * Real.exp (-t)

/-- `sampleHalfOrderSol` satisfies `IsFractionalPDESolution` for `sampleHalfOrderPDE`. -/
theorem isFractionalPDESolution_sampleHalfOrder :
    IsFractionalPDESolution sampleHalfOrderPDE sampleHalfOrderSol := by
  rw [isFractionalPDESolution_iff]
  refine ⟨fun t _ht x hx ↦ ?_, fun x _hx ↦ ?_, fun t _ht ↦ ?_⟩
  · have hrexp : ∀ τ : ℝ, HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-τ)) τ :=
      fun τ ↦ by simpa using (hasDerivAt_neg τ).exp
    have ht_deriv : HasDerivAt (fun τ ↦ sampleHalfOrderSol τ x)
        (-((x ^ (1 / 2 : ℝ) - x) * Real.exp (-t))) t := by
      simpa [sampleHalfOrderSol, mul_neg] using (hrexp t).const_mul (x ^ (1 / 2 : ℝ) - x)
    have hspatial_cd : ContDiffAt ℝ 2 (sampleHalfOrderSol t) x :=
      ((Real.contDiffAt_rpow_const_of_ne hx.1.ne').sub contDiffAt_id).mul contDiffAt_const
    refine ⟨ht_deriv.differentiableAt, hspatial_cd, ?_⟩
    rw [ht_deriv.deriv, pdeSpatialRhs_def]
    have hcap_eq : MeasureTheory.caputoDeriv (1 / 2 : ℝ) 0 (sampleHalfOrderSol t) x =
        (Real.Gamma (3 / 2 : ℝ) - x ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ)) * Real.exp (-t) := by
      have hfun : sampleHalfOrderSol t =
          fun y : ℝ ↦ 0 + Real.exp (-t) * (y - 0) ^ (1 / 2 : ℝ) +
            (-Real.exp (-t)) * (y - 0) ^ (2 * (1 / 2 : ℝ)) := by
        ext y; simp only [sampleHalfOrderSol, sub_zero, zero_add,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]; ring
      rw [hfun]
      have hcap := iterCaputoDeriv_one_rpow_comb (α := 1 / 2) (a := 0) (x₀ := x)
        (by norm_num) (by norm_num) hx.1 0 (Real.exp (-t)) (-Real.exp (-t))
      rw [iterCaputoDeriv_succ, iterCaputoDeriv_zero] at hcap
      have hG2 : Real.Gamma (2 : ℝ) = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
          mul_one]
      rw [hcap, sub_zero, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num,
        show (2 * (1 / 2 : ℝ) + 1 : ℝ) = 2 by norm_num, hG2]; ring
    change _ = 0 * _ + 0 * _ + 1 * MeasureTheory.caputoDerivCeil (1 / 2 : ℝ) 0
      (sampleHalfOrderSol t) x + _
    rw [MeasureTheory.caputoDerivCeil_eq_caputoDeriv (by norm_num) (by norm_num), hcap_eq]
    simp only [sampleHalfOrderPDE]; ring
  · simp [sampleHalfOrderSol, sampleHalfOrderPDE]
  · constructor <;> simp [sampleHalfOrderSol, sampleHalfOrderPDE]

/-- Joint intended-domain non-vacuity witness for `gnsfdLocalResidual_fractional_quadratic_le`
and `tendsto_gnsfdLocalResidual_basepoint_zero` on `sampleHalfOrderPDE` ($\alpha = 1/2$, $g = 1$)
with exact solution $(x^{1/2} - x)e^{-t}$: establishes both interior fractional-quadratic exactness
and basepoint $x_0 = 0$ consistency as $(dt, h) \to (0^+, 0^+)$. -/
theorem fractionalQuadratic_localResidual_witness :
    (|gnsfdLocalResidual sampleHalfOrderPDE StarStencil.sampleTwoSidedStencil
        (sinDenom 1 (1 / 10)) 1 (1 / 10) sampleHalfOrderSol| ≤
      ((0.2 ^ (1 / 2 : ℝ) - 0.2) / 2 +
        |(sampleHalfOrderSol 1 0.2)| * (1 / 60)) * (1 / 10) ^ 2 / sinDenom 1 (1 / 10)) ∧
    Tendsto (fun p : ℝ × ℝ ↦
        gnsfdLocalResidual sampleHalfOrderPDE ((forwardTwoStar 1).scale p.2)
          (sinDenom 1 p.1) 1 p.1 sampleHalfOrderSol)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · have hsin_pos : 0 < sinDenom 1 (1 / 10) := by
      refine sinDenom_pos one_pos (by norm_num) ?_; linarith [Real.two_le_pi]
    have hsin_err : |sinDenom 1 (1 / 10) - (1 / 10)| ≤ (1 / 60 : ℝ) * (1 / 10) ^ 2 := by
      have hb := abs_sinDenom_sub_le (μ := 1) (dt := 1 / 10) (R := 1 / 10) one_ne_zero
        (by norm_num)
      norm_num at hb ⊢; exact hb
    have hcenter : StarStencil.sampleTwoSidedStencil.center = (0.2 : ℝ) := rfl
    have hIt : Convex ℝ (Set.Icc (0 : ℝ) 2) := convex_Icc 0 2
    have ht_mem : (1 : ℝ) ∈ interior (Set.Icc (0 : ℝ) 2) := by
      rw [interior_Icc]; exact ⟨zero_lt_one, one_lt_two⟩
    have htdt_mem : (1 : ℝ) + 1 / 10 ∈ Set.Icc (0 : ℝ) 2 := by constructor <;> norm_num
    have hu_t : ContDiffOn ℝ 2 (fun τ ↦ sampleHalfOrderSol τ 0.2) (Set.Icc (0 : ℝ) 2) :=
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
    have hrexp : ∀ τ : ℝ, HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-τ)) τ :=
      fun τ ↦ by simpa using (hasDerivAt_neg τ).exp
    have hd1 : ∀ τ : ℝ, deriv (fun s ↦ sampleHalfOrderSol s 0.2) τ =
        -((0.2 ^ (1 / 2 : ℝ) - 0.2) * Real.exp (-τ)) := fun τ ↦
      ((hrexp τ).const_mul (0.2 ^ (1 / 2 : ℝ) - 0.2)).deriv.trans (by ring)
    have hd2 : ∀ τ : ℝ, iteratedDeriv 2 (fun s ↦ sampleHalfOrderSol s 0.2) τ =
        (0.2 ^ (1 / 2 : ℝ) - 0.2) * Real.exp (-τ) := fun τ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
      exact (((hrexp τ).const_mul (0.2 ^ (1 / 2 : ℝ) - 0.2)).neg).deriv.trans (by ring)
    have hpos_coef : (0 : ℝ) ≤ 0.2 ^ (1 / 2 : ℝ) - 0.2 := by
      have h2 : Real.sqrt (0.2 ^ 2) ≤ Real.sqrt 0.2 := Real.sqrt_le_sqrt (by norm_num)
      rw [Real.sqrt_sq (by norm_num)] at h2; rw [← Real.sqrt_eq_rpow]; linarith
    have hMt : ∀ τ ∈ Set.Icc (0 : ℝ) 2,
        |iteratedDeriv 2 (fun τ' ↦ sampleHalfOrderSol τ' 0.2) τ| ≤ 0.2 ^ (1 / 2 : ℝ) - 0.2 := by
      intro τ hτ
      rw [hd2 τ, abs_mul, abs_of_nonneg hpos_coef, abs_of_pos (Real.exp_pos (-τ))]
      have hexp : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
      nlinarith
    have hnd := StarStencil.sampleTwoSidedStencil_isNonDegenerate_and_inUnitInterval.1
    have hui := ((StarStencil.inUnitInterval_iff _).mp
      StarStencil.sampleTwoSidedStencil_isNonDegenerate_and_inUnitInterval.2).2
    have hquad : ∀ x ≥ 0, sampleHalfOrderSol 1 x =
        0 + Real.exp (-1) * x ^ sampleHalfOrderPDE.order +
          (-Real.exp (-1)) * x ^ (2 * sampleHalfOrderPDE.order) := fun x _ ↦ by
      have hord : sampleHalfOrderPDE.order = 1 / 2 := rfl
      rw [hord, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      simp [sampleHalfOrderSol]; ring
    have hbound := gnsfdLocalResidual_fractional_quadratic_le hnd
      (by norm_num [sampleHalfOrderPDE]) (by norm_num [sampleHalfOrderPDE])
      rfl (by rw [hcenter]; norm_num) (by rw [hcenter]; norm_num)
      (fun i ↦ (hui i).1) isFractionalPDESolution_sampleHalfOrder rfl rfl hquad
      one_pos hIt ht_mem htdt_mem
      (by rw [hcenter]; exact hu_t) (by rw [hcenter]; exact hMt) hsin_pos hsin_err
    have hd1_val : |deriv (fun τ ↦ sampleHalfOrderSol τ 0.2) 1| = |sampleHalfOrderSol 1 0.2| := by
      rw [hd1 1, abs_neg]; rfl
    rwa [hcenter, hd1_val] at hbound
  · have hnd := forwardTwoStar_isNonDegenerate (h := 1) one_ne_zero
    have hn : ∀ i : Fin 2, 0 ≤ (forwardTwoStar 1).nbr i :=
      Fin.forall_fin_two.mpr ⟨by norm_num [forwardTwoStar_nbr], by norm_num [forwardTwoStar_nbr]⟩
    have hu_t : HasDerivAt (fun τ ↦ sampleHalfOrderSol τ 0) 0 1 := by
      have hzero : (fun τ ↦ sampleHalfOrderSol τ 0) = fun _ ↦ 0 := by
        ext τ; simp [sampleHalfOrderSol]
      rw [hzero]; exact hasDerivAt_const 1 0
    have hpde0 : (0 : ℝ) = sampleHalfOrderPDE.g 1 0 (sampleHalfOrderSol 1 0) *
          (Real.exp (-1) * Real.Gamma (sampleHalfOrderPDE.order + 1)) +
        sampleHalfOrderPDE.h 1 0 (sampleHalfOrderSol 1 0) := by
      have hh : sampleHalfOrderPDE.h 1 0 (sampleHalfOrderSol 1 0) =
          -(Real.Gamma (3 / 2 : ℝ)) * Real.exp (-1) := by
            simp [sampleHalfOrderPDE, sampleHalfOrderSol]
      have hord : sampleHalfOrderPDE.order = 1 / 2 := rfl
      change (0 : ℝ) = 1 * (Real.exp (-1) * Real.Gamma (sampleHalfOrderPDE.order + 1)) +
        sampleHalfOrderPDE.h 1 0 (sampleHalfOrderSol 1 0)
      rw [hh, hord, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num]; ring
    have hrem : ∃ r > 0, ∀ x ∈ Icc (0 : ℝ) r,
        |sampleHalfOrderSol 1 x -
          (sampleHalfOrderSol 1 0 + Real.exp (-1) * x ^ sampleHalfOrderPDE.order +
            (-Real.exp (-1)) * x ^ (2 * sampleHalfOrderPDE.order))| ≤
          0 * x ^ (3 * sampleHalfOrderPDE.order) := by
      refine ⟨1, one_pos, fun x _ ↦ ?_⟩
      have hord : sampleHalfOrderPDE.order = 1 / 2 := rfl
      have hs0 : sampleHalfOrderSol 1 0 = 0 := by simp [sampleHalfOrderSol]
      rw [hord, hs0, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      have heq : sampleHalfOrderSol 1 x -
          (0 + Real.exp (-1) * x ^ (1 / 2 : ℝ) + -Real.exp (-1) * x) = 0 := by
        simp [sampleHalfOrderSol]; ring
      rw [heq, abs_zero, zero_mul]
    exact tendsto_gnsfdLocalResidual_basepoint_zero hnd rfl hn (by norm_num [sampleHalfOrderPDE])
      (isDenominatorFunction_sinDenom one_ne_zero) rfl rfl hu_t hpde0 hrem

end Consistency

end Papers.arxiv_2509_12209
