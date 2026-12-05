module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Silvia Sastre-Gómez,
   "Non-autonomous problem for a $2m$-th order semilinear nonlocal parabolic equation",
   arXiv:2507.20257v1, https://arxiv.org/abs/2507.20257, DOI:
   https://doi.org/10.1007/s00028-025-01174-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_20257/README.md.
-/

public import PaperLib.Analysis.Semigroups.MonotoneComparison
public import PaperLib.Analysis.Sobolev.WkpCone
public import PaperLib.Dynamics.InfiniteDimensional.ProcessRestriction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Function.Lp.Order

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Definitions for the $2m$-th Order Semilinear Nonlocal Parabolic Problem

Foundational definitions and algebraic/topological API for the $2m$-th order semilinear nonlocal
evolution problem and its autonomous stationary counterpart on a bounded domain
$\Omega \subset \mathbb{R}^N$:

1. The canonical continuous linear embedding `wkp0ValueL2 : Wkp0 volume Ω 2 m →L[ℝ] Lp ℝ 2 ...`
   realizing $H_0^m(\Omega) \hookrightarrow L^2(\Omega)$, together with norm bounds,
   order-reflection, strict positivity criteria, and closed convex order-interval properties.
2. The shifted symmetric elliptic bilinear form `ellipticForm` representing
   $\langle (A + \lambda_0 I) u, v \rangle = p_A(u, v) + \lambda_0 \langle u, v \rangle_{L^2}$.
3. The Kirchhoff time-rescaling map `kirchhoffTimeScale`
   $\phi(t) = \int_0^t a(\langle (A + \lambda_0 I)u(\sigma), u(\sigma) \rangle, \sigma)\,d\sigma$
   and its strict monotonicity and global bijectivity on $\mathbb{R}$.
4. Rescaled nonlocal mild solutions (`IsRescaledNonlocalMildSolution`, Definition 2.1), autonomous
   auxiliary mild solutions (`IsAuxMildSolution`, Definition 2.2), and abstract mild solutions
   (`IsAbstractNonlocalMildSolution`, Definition 2.3).
5. Positive non-autonomous equilibria (`IsNonautonomousEquilibrium`, Definition 2.6), capturing
   global evolution trajectories that are strictly positive in $H_0^m(\Omega)$, share a
   time-independent a.e. zero locus on $\Omega$, and are non-degenerate in norm as
   $t \to \pm\infty$.
6. Weak solutions (`IsAutonomousNonlocalWeakSolution`, Definition 3.1) with explicit Lebesgue
   integrability guards and the Kirchhoff-type energy functional (`nonlocalEnergy`).

## Main declarations

- `Papers.arxiv_2507_20257.wkp0ValueL2`: canonical embedding
  $H_0^m(\Omega) \hookrightarrow L^2(\Omega)$.
- `Papers.arxiv_2507_20257.ellipticForm`: shifted elliptic bilinear form
  $p_A(u, v) + \lambda_0 \langle u, v \rangle_{L^2}$.
- `Papers.arxiv_2507_20257.kirchhoffTimeScale`,
  `Papers.arxiv_2507_20257.bijective_kirchhoffTimeScale`: nonlocal time change $\phi(t)$ and
  global bijectivity on $\mathbb{R}$.
- `Papers.arxiv_2507_20257.rescaledNonlocalReaction`,
  `Papers.arxiv_2507_20257.IsRescaledNonlocalMildSolution`: mild solution of the time-rescaled
  nonlocal parabolic problem.
- `Papers.arxiv_2507_20257.IsAuxMildSolution`: mild solution of the autonomous comparison problem.
- `Papers.arxiv_2507_20257.IsAbstractNonlocalMildSolution`: mild solution of the abstract
  non-autonomous evolution equation.
- `Papers.arxiv_2507_20257.IsNonautonomousEquilibrium`: positive non-autonomous equilibrium
  (Definition 2.6).
- `Papers.arxiv_2507_20257.IsAutonomousNonlocalWeakSolution`,
  `Papers.arxiv_2507_20257.nonlocalEnergy`: weak solution and energy functional for the autonomous
  nonlocal elliptic problem.

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 1 (pp. 2–4, `\eqref{coerciveness}`): `wkp0ValueL2`, `ellipticForm`,
  `ellipticForm_diag_ge_of_coercive`.
- Section 2 (p. 5, display before `\eqref{Eqqqqq}` and Definition 2.1 `\label{MildSol01}`):
  `kirchhoffTimeScale`, `hasDerivAt_kirchhoffTimeScale`, `bijective_kirchhoffTimeScale`,
  `rescaledNonlocalReaction`, `IsRescaledNonlocalMildSolution`.
- Section 2.1, Definition 2.2: `IsAuxMildSolution`.
- Section 2.1, Definition 2.3: `IsAbstractNonlocalMildSolution`.
- Section 2.2, Definition 2.6: `IsNonautonomousEquilibrium`.
- Section 3, Definition 3.1 and `\eqref{Eq01LocalEEESemt}`:
  `IsAutonomousNonlocalWeakSolution`, `nonlocalEnergy`.

## Formalization Notes

None in the definitions below; statement discrepancies in the comparison and stationary existence
theorems are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_20257

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Canonical embedding $H_0^m(\Omega) \hookrightarrow L^2(\Omega)$ and order intervals -/

section SobolevEmbedding

/-- Canonical bounded linear embedding $H_0^m(\Omega) \hookrightarrow L^2(\Omega)$ sending an
element of `TauCeti.Wkp0 volume Ω 2 m` to its underlying $L^2(\Omega)$ function. -/
noncomputable def wkp0ValueL2 (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    TauCeti.Wkp0 volume Ω 2 m →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) m).comp
    (TauCeti.wkp0Submodule volume Ω 2 m).subtypeL

/-- Definitional unfolding of `wkp0ValueL2`. -/
theorem wkp0ValueL2_def (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    wkp0ValueL2 N m Ω =
      (TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) m).comp
        (TauCeti.wkp0Submodule volume Ω 2 m).subtypeL := by
  rfl

/-- Pointwise evaluation of `wkp0ValueL2 N m Ω u` in terms of `TauCeti.Wkp.value`. -/
theorem wkp0ValueL2_apply (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u : TauCeti.Wkp0 volume Ω 2 m) :
    wkp0ValueL2 N m Ω u =
      TauCeti.Wkp.value m (u : TauCeti.Wkp volume Ω 2 m) := by
  rw [wkp0ValueL2_def]
  exact TauCeti.Wkp.valueL_apply m (u : TauCeti.Wkp volume Ω 2 m)

/-- The $L^2(\Omega)$ norm of `wkp0ValueL2 N m Ω u` is bounded by the $H_0^m(\Omega)$ norm `‖u‖`. -/
theorem norm_wkp0ValueL2_le {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp0 volume Ω 2 m) :
    ‖wkp0ValueL2 N m Ω u‖ ≤ ‖u‖ := by
  rw [wkp0ValueL2_apply]
  exact TauCeti.Wkp.norm_value_le m (u : TauCeti.Wkp volume Ω 2 m)

/-- The canonical embedding `wkp0ValueL2 N m Ω` is injective. -/
theorem wkp0ValueL2_injective (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    Function.Injective (wkp0ValueL2 N m Ω) := fun u v h ↦ by
  rw [wkp0ValueL2_apply, wkp0ValueL2_apply] at h
  exact Subtype.ext (TauCeti.Wkp.ext m h)

/-- `wkp0ValueL2` preserves and reflects the a.e. partial order on $H_0^m(\Omega)$. -/
theorem wkp0ValueL2_le_iff {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u v : TauCeti.Wkp0 volume Ω 2 m} :
    u ≤ v ↔ wkp0ValueL2 N m Ω u ≤ wkp0ValueL2 N m Ω v := by
  rw [wkp0ValueL2_apply, wkp0ValueL2_apply]
  exact TauCeti.Wkp0.le_iff_value_le m

/-- `wkp0ValueL2` preserves and reflects nonnegativity in $H_0^m(\Omega)$. -/
theorem wkp0ValueL2_nonneg_iff {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : TauCeti.Wkp0 volume Ω 2 m} :
    0 ≤ u ↔ 0 ≤ wkp0ValueL2 N m Ω u := by
  rw [wkp0ValueL2_apply]
  exact TauCeti.Wkp0.nonneg_iff_value_nonneg m

/-- Monotonicity of the $L^2(\Omega)$ norm on nonnegative elements of $H_0^m(\Omega)$: if
`0 ≤ u` and `u ≤ v`, then `‖wkp0ValueL2 N m Ω u‖ ≤ ‖wkp0ValueL2 N m Ω v‖`. -/
theorem norm_wkp0ValueL2_le_of_nonneg_of_le {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u v : TauCeti.Wkp0 volume Ω 2 m} (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖wkp0ValueL2 N m Ω u‖ ≤ ‖wkp0ValueL2 N m Ω v‖ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let fu := wkp0ValueL2 N m Ω u
  let fv := wkp0ValueL2 N m Ω v
  have hfu_nn : 0 ≤ᵐ[μ] fu := (Lp.coeFn_nonneg fu).mpr (wkp0ValueL2_nonneg_iff.mp hu)
  have hfuv : fu ≤ᵐ[μ] fv := (Lp.coeFn_le fu fv).mpr (wkp0ValueL2_le_iff.mp huv)
  have hsq_int : ∀ g : Lp ℝ 2 μ, Integrable (fun x ↦ (g x) ^ 2) μ := fun g ↦
    (L2.integrable_inner (𝕜 := ℝ) g g).congr (Eventually.of_forall fun x ↦ by simp [sq])
  have hnorm_sq : ∀ g : Lp ℝ 2 μ, ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := fun g ↦
    (real_inner_self_eq_norm_sq g).symm.trans <|
      (L2.inner_def g g).trans (integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq]))
  have hle_sq : ‖fu‖ ^ 2 ≤ ‖fv‖ ^ 2 := by
    rw [hnorm_sq fu, hnorm_sq fv]
    refine integral_mono_ae (hsq_int fu) (hsq_int fv) ?_
    filter_upwards [hfu_nn, hfuv] with x h0 hle
    exact sq_le_sq.mpr (by rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)]; exact hle)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg fv) (by simpa only [sq] using hle_sq)

/-- On a nonempty open set $\Omega \subset \mathbb{R}^N$, any $u \in H_0^m(\Omega)$ whose
$L^2(\Omega)$ representative is strictly positive a.e. on $\Omega$ satisfies $0 < u$ (in particular
$0 \le u$ and $u \ne 0$). -/
theorem wkp0_pos_of_ae_pos {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {u : TauCeti.Wkp0 volume Ω 2 m}
    (hpos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 < wkp0ValueL2 N m Ω u x) :
    0 < u := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hu_nn : 0 ≤ u :=
    wkp0ValueL2_nonneg_iff.mpr ((Lp.coeFn_nonneg _).mp (hpos.mono fun _ hx ↦ hx.le))
  refine lt_of_le_of_ne hu_nn fun h0 ↦ ?_
  subst h0
  have hae_false : ∀ᵐ _ ∂μ, False := by
    filter_upwards [hpos, Lp.coeFn_zero ℝ 2 μ] with x hx hx0
    rw [map_zero, hx0, Pi.zero_apply] at hx
    exact lt_irrefl (0 : ℝ) hx
  have hμ_zero : μ Set.univ = 0 := by
    rw [ae_iff] at hae_false
    simpa using hae_false
  rw [Measure.restrict_apply_univ] at hμ_zero
  exact Ω.isOpen.measure_ne_zero volume hΩ_ne hμ_zero

/-- Every order interval $\{u \in H_0^m(\Omega) : u_1 \le u \le u_2\}$ is norm-closed in
$H_0^m(\Omega)$. -/
theorem isClosed_wkp0OrderInterval {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u₁ u₂ : TauCeti.Wkp0 volume Ω 2 m) :
    IsClosed {u : TauCeti.Wkp0 volume Ω 2 m | u₁ ≤ u ∧ u ≤ u₂} := by
  have hcone : IsClosed {w : TauCeti.Wkp0 volume Ω 2 m | 0 ≤ w} :=
    TauCeti.Wkp0.isClosed_nonneg m
  have h1 : IsClosed {u : TauCeti.Wkp0 volume Ω 2 m | u₁ ≤ u} := by
    have heq : {u : TauCeti.Wkp0 volume Ω 2 m | u₁ ≤ u} =
        (fun u ↦ u - u₁) ⁻¹' {w : TauCeti.Wkp0 volume Ω 2 m | 0 ≤ w} := by
      ext u; simp [sub_nonneg]
    rw [heq]
    exact hcone.preimage (continuous_id.sub continuous_const)
  have h2 : IsClosed {u : TauCeti.Wkp0 volume Ω 2 m | u ≤ u₂} := by
    have heq : {u : TauCeti.Wkp0 volume Ω 2 m | u ≤ u₂} =
        (fun u ↦ u₂ - u) ⁻¹' {w : TauCeti.Wkp0 volume Ω 2 m | 0 ≤ w} := by
      ext u; simp [sub_nonneg]
    rw [heq]
    exact hcone.preimage (continuous_const.sub continuous_id)
  exact h1.inter h2

/-- Every order interval $\{u \in H_0^m(\Omega) : u_1 \le u \le u_2\}$ is convex in
$H_0^m(\Omega)$. -/
theorem convex_wkp0OrderInterval {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u₁ u₂ : TauCeti.Wkp0 volume Ω 2 m) :
    Convex ℝ {u : TauCeti.Wkp0 volume Ω 2 m | u₁ ≤ u ∧ u ≤ u₂} := by
  rintro u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · calc u₁ = (a + b) • u₁ := by rw [hab, one_smul]
      _ = a • u₁ + b • u₁ := add_smul a b u₁
      _ ≤ a • u + b • v := add_le_add (smul_le_smul_of_nonneg_left hu1 ha)
          (smul_le_smul_of_nonneg_left hv1 hb)
  · calc a • u + b • v ≤ a • u₂ + b • u₂ := add_le_add (smul_le_smul_of_nonneg_left hu2 ha)
          (smul_le_smul_of_nonneg_left hv2 hb)
      _ = (a + b) • u₂ := (add_smul a b u₂).symm
      _ = u₂ := by rw [hab, one_smul]

/-- Every order interval $\{u \in H_0^m(\Omega) : u_1 \le u \le u_2\}$ with $u_1 \le u_2$ is
nonempty. -/
theorem nonempty_wkp0OrderInterval {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u₁ u₂ : TauCeti.Wkp0 volume Ω 2 m} (h : u₁ ≤ u₂) :
    {u : TauCeti.Wkp0 volume Ω 2 m | u₁ ≤ u ∧ u ≤ u₂}.Nonempty :=
  ⟨u₁, le_rfl, h⟩

end SobolevEmbedding

/-! ### Shifted elliptic bilinear form $p_A(u, v) + \lambda_0 \langle u, v \rangle_{L^2}$ -/

section EllipticBilinearForm

variable {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}

/-- The shifted elliptic bilinear form
$\langle (A + \lambda_0 I) u, v \rangle = p_A(u, v) + \lambda_0 \langle u, v \rangle_{L^2(\Omega)}$
on $H_0^m(\Omega)$. -/
noncomputable def ellipticForm (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (u v : TauCeti.Wkp0 volume Ω 2 m) : ℝ :=
  pA u v + lam₀ * ⟪wkp0ValueL2 N m Ω u, wkp0ValueL2 N m Ω v⟫_ℝ

/-- Definitional unfolding of `ellipticForm`. -/
theorem ellipticForm_def (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ) (lam₀ : ℝ) :
    ellipticForm N m Ω pA lam₀ = fun u v ↦
      pA u v + lam₀ * ⟪wkp0ValueL2 N m Ω u, wkp0ValueL2 N m Ω v⟫_ℝ := by
  rfl

/-- Evaluation of `ellipticForm`. -/
theorem ellipticForm_apply (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (u v : TauCeti.Wkp0 volume Ω 2 m) :
    ellipticForm N m Ω pA lam₀ u v =
      pA u v + lam₀ * ⟪wkp0ValueL2 N m Ω u, wkp0ValueL2 N m Ω v⟫_ℝ := by
  rfl

/-- Left additivity of `ellipticForm`. -/
theorem ellipticForm_add_left
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (u₁ u₂ v : TauCeti.Wkp0 volume Ω 2 m) :
    ellipticForm N m Ω pA lam₀ (u₁ + u₂) v =
      ellipticForm N m Ω pA lam₀ u₁ v + ellipticForm N m Ω pA lam₀ u₂ v := by
  simp only [ellipticForm_apply, map_add, FunLike.coe_add, Pi.add_apply, inner_add_left]
  ring

/-- Right additivity of `ellipticForm`. -/
theorem ellipticForm_add_right
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (u v₁ v₂ : TauCeti.Wkp0 volume Ω 2 m) :
    ellipticForm N m Ω pA lam₀ u (v₁ + v₂) =
      ellipticForm N m Ω pA lam₀ u v₁ + ellipticForm N m Ω pA lam₀ u v₂ := by
  simp only [ellipticForm_apply, map_add, inner_add_right]
  ring

/-- Left scalar linearity of `ellipticForm`. -/
theorem ellipticForm_smul_left
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ c : ℝ) (u v : TauCeti.Wkp0 volume Ω 2 m) :
    ellipticForm N m Ω pA lam₀ (c • u) v = c * ellipticForm N m Ω pA lam₀ u v := by
  simp only [ellipticForm_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Right scalar linearity of `ellipticForm`. -/
theorem ellipticForm_smul_right
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ c : ℝ) (u v : TauCeti.Wkp0 volume Ω 2 m) :
    ellipticForm N m Ω pA lam₀ u (c • v) = c * ellipticForm N m Ω pA lam₀ u v := by
  simp only [ellipticForm_apply, map_smul, smul_eq_mul, inner_smul_right]
  ring

/-- Zero on the left of `ellipticForm`. -/
@[simp, grind =]
theorem ellipticForm_zero_left
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (v : TauCeti.Wkp0 volume Ω 2 m) :
    ellipticForm N m Ω pA lam₀ 0 v = 0 := by
  rw [← zero_smul ℝ (0 : TauCeti.Wkp0 volume Ω 2 m), ellipticForm_smul_left, zero_mul]

/-- Zero on the right of `ellipticForm`. -/
@[simp, grind =]
theorem ellipticForm_zero_right
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m) :
    ellipticForm N m Ω pA lam₀ u 0 = 0 := by
  rw [← zero_smul ℝ (0 : TauCeti.Wkp0 volume Ω 2 m), ellipticForm_smul_right, zero_mul]

/-- Symmetry of `ellipticForm` when `pA` is symmetric. -/
theorem ellipticForm_symm
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ u v, pA u v = pA v u) (lam₀ : ℝ) (u v : TauCeti.Wkp0 volume Ω 2 m) :
    ellipticForm N m Ω pA lam₀ u v = ellipticForm N m Ω pA lam₀ v u := by
  rw [ellipticForm_apply, ellipticForm_apply, hpA u v, real_inner_comm]

/-- Coerciveness of the diagonal quadratic form `ellipticForm ... w w` from the Gårding-type
coerciveness inequality `∫_Ω p_A(w, w) + C₂ ‖w‖_{L^2}^2 ≥ C₁ ‖w‖_{H_0^m}^2` whenever
`C₂ ≤ λ₀`. -/
theorem ellipticForm_diag_ge_of_coercive
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {C₁ C₂ lam₀ : ℝ}
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      C₁ * ‖w‖ ^ 2 ≤ pA w w + C₂ * ‖wkp0ValueL2 N m Ω w‖ ^ 2)
    (hlam : C₂ ≤ lam₀) (w : TauCeti.Wkp0 volume Ω 2 m) :
    C₁ * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w := by
  rw [ellipticForm_apply, real_inner_self_eq_norm_sq]
  have h2 : C₂ * ‖wkp0ValueL2 N m Ω w‖ ^ 2 ≤ lam₀ * ‖wkp0ValueL2 N m Ω w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hlam (sq_nonneg _)
  linarith [hcoerc w]

/-- Continuity of the diagonal quadratic form `u ↦ ellipticForm N m Ω pA lam₀ u u` on
$H_0^m(\Omega)$. -/
theorem continuous_ellipticForm_diag
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ) (lam₀ : ℝ) :
    Continuous (fun u : TauCeti.Wkp0 volume Ω 2 m ↦ ellipticForm N m Ω pA lam₀ u u) := by
  have hp : Continuous (fun u : TauCeti.Wkp0 volume Ω 2 m ↦ pA u u) :=
    pA.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
  have hi : Continuous (fun u : TauCeti.Wkp0 volume Ω 2 m ↦
      ⟪wkp0ValueL2 N m Ω u, wkp0ValueL2 N m Ω u⟫_ℝ) :=
    (wkp0ValueL2 N m Ω).continuous.inner (wkp0ValueL2 N m Ω).continuous
  exact hp.add (continuous_const.mul hi)

/-- Convexity of the nonnegative symmetric quadratic form `u ↦ ellipticForm N m Ω pA lam₀ u u` on
$H_0^m(\Omega)$. -/
theorem convexOn_ellipticForm_diag
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ u v, pA u v = pA v u) {lam₀ : ℝ}
    (hnonneg : ∀ w : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ ellipticForm N m Ω pA lam₀ w w) :
    ConvexOn ℝ Set.univ
      (fun u : TauCeti.Wkp0 volume Ω 2 m ↦ ellipticForm N m Ω pA lam₀ u u) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  have hQ_sub : 0 ≤ ellipticForm N m Ω pA lam₀ (u - v) (u - v) := hnonneg (u - v)
  have hsub_eq : u - v = u + (-1 : ℝ) • v := by simp [sub_eq_add_neg]
  have hexpand_sub : ellipticForm N m Ω pA lam₀ (u - v) (u - v) =
      ellipticForm N m Ω pA lam₀ u u - 2 * ellipticForm N m Ω pA lam₀ u v +
        ellipticForm N m Ω pA lam₀ v v := by
    rw [hsub_eq, ellipticForm_add_left, ellipticForm_add_right, ellipticForm_add_right,
      ellipticForm_smul_left, ellipticForm_smul_right, ellipticForm_smul_left,
      ellipticForm_smul_right, ellipticForm_symm hpA lam₀ v u]
    ring
  have hexpand_comb : ellipticForm N m Ω pA lam₀ (α • u + β • v) (α • u + β • v) =
      α ^ 2 * ellipticForm N m Ω pA lam₀ u u +
        2 * α * β * ellipticForm N m Ω pA lam₀ u v +
        β ^ 2 * ellipticForm N m Ω pA lam₀ v v := by
    rw [ellipticForm_add_left, ellipticForm_add_right, ellipticForm_add_right,
      ellipticForm_smul_left, ellipticForm_smul_right, ellipticForm_smul_left,
      ellipticForm_smul_right, ellipticForm_smul_left, ellipticForm_smul_right,
      ellipticForm_smul_left, ellipticForm_smul_right, ellipticForm_symm hpA lam₀ v u]
    ring
  have hdiff : α * ellipticForm N m Ω pA lam₀ u u + β * ellipticForm N m Ω pA lam₀ v v -
      ellipticForm N m Ω pA lam₀ (α • u + β • v) (α • u + β • v) =
      (α * β) * ellipticForm N m Ω pA lam₀ (u - v) (u - v) := by
    rw [hexpand_comb, hexpand_sub]
    have hα_id : α = α * (α + β) := by rw [hαβ, mul_one]
    have hβ_id : β = β * (α + β) := by rw [hαβ, mul_one]
    calc α * ellipticForm N m Ω pA lam₀ u u + β * ellipticForm N m Ω pA lam₀ v v -
          (α ^ 2 * ellipticForm N m Ω pA lam₀ u u +
            2 * α * β * ellipticForm N m Ω pA lam₀ u v +
            β ^ 2 * ellipticForm N m Ω pA lam₀ v v)
        = (α * (α + β)) * ellipticForm N m Ω pA lam₀ u u +
            (β * (α + β)) * ellipticForm N m Ω pA lam₀ v v -
          (α ^ 2 * ellipticForm N m Ω pA lam₀ u u +
            2 * α * β * ellipticForm N m Ω pA lam₀ u v +
            β ^ 2 * ellipticForm N m Ω pA lam₀ v v) := by rw [← hα_id, ← hβ_id]
      _ = (α * β) * (ellipticForm N m Ω pA lam₀ u u - 2 * ellipticForm N m Ω pA lam₀ u v +
            ellipticForm N m Ω pA lam₀ v v) := by ring
  have hprod_nn : 0 ≤ (α * β) * ellipticForm N m Ω pA lam₀ (u - v) (u - v) :=
    mul_nonneg (mul_nonneg hα hβ) hQ_sub
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  linarith

end EllipticBilinearForm

/-! ### Kirchhoff time-rescaling map $\phi(t)$ and mild solution definitions -/

section MildSolutions

/-- Section 2 nonlocal time-rescaling map
$\phi(t) = \int_0^t a(\langle (A + \lambda_0 I)u(\sigma), u(\sigma) \rangle, \sigma)\,d\sigma$
transforming the quasilinear nonlocal parabolic equation into `\eqref{Eqqqqq}`. -/
noncomputable def kirchhoffTimeScale (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ → ℝ) (u : ℝ → TauCeti.Wkp0 volume Ω 2 m) (t : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..t, a (ellipticForm N m Ω pA lam₀ (u σ) (u σ)) σ

/-- Definitional unfolding of `kirchhoffTimeScale`. -/
theorem kirchhoffTimeScale_def (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ → ℝ) (u : ℝ → TauCeti.Wkp0 volume Ω 2 m) :
    kirchhoffTimeScale N m Ω pA lam₀ a u =
      fun t ↦ ∫ σ in (0 : ℝ)..t, a (ellipticForm N m Ω pA lam₀ (u σ) (u σ)) σ := by
  rfl

/-- Pointwise evaluation of `kirchhoffTimeScale`. -/
theorem kirchhoffTimeScale_apply (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ → ℝ) (u : ℝ → TauCeti.Wkp0 volume Ω 2 m) (t : ℝ) :
    kirchhoffTimeScale N m Ω pA lam₀ a u t =
      ∫ σ in (0 : ℝ)..t, a (ellipticForm N m Ω pA lam₀ (u σ) (u σ)) σ := by
  rfl

/-- `kirchhoffTimeScale` maps `0` to `0`. -/
@[simp, grind =]
theorem kirchhoffTimeScale_zero (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ → ℝ) (u : ℝ → TauCeti.Wkp0 volume Ω 2 m) :
    kirchhoffTimeScale N m Ω pA lam₀ a u 0 = 0 := by
  simp [kirchhoffTimeScale_apply]

/-- Time derivative $\phi'(t) = a(\langle (A + \lambda_0 I)u(t), u(t) \rangle, t)$ of
`kirchhoffTimeScale`. -/
theorem hasDerivAt_kirchhoffTimeScale {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ : ℝ} {a : ℝ → ℝ → ℝ} {u : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hcont : Continuous (fun σ : ℝ ↦ a (ellipticForm N m Ω pA lam₀ (u σ) (u σ)) σ)) (t : ℝ) :
    HasDerivAt (kirchhoffTimeScale N m Ω pA lam₀ a u)
      (a (ellipticForm N m Ω pA lam₀ (u t) (u t)) t) t := by
  rw [kirchhoffTimeScale_def]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (μ := volume) 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

/-- Increment lower bound $\phi(t_2) - \phi(t_1) \ge a_0 (t_2 - t_1)$ for $t_1 \le t_2$ when
$a(\langle (A + \lambda_0 I)u(\sigma), u(\sigma) \rangle, \sigma) \ge a_0$. -/
theorem kirchhoffTimeScale_sub_ge {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ a₀ : ℝ} {a : ℝ → ℝ → ℝ} {u : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hcont : Continuous (fun σ : ℝ ↦ a (ellipticForm N m Ω pA lam₀ (u σ) (u σ)) σ))
    (ha₀ : ∀ σ : ℝ, a₀ ≤ a (ellipticForm N m Ω pA lam₀ (u σ) (u σ)) σ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    a₀ * (t₂ - t₁) ≤
      kirchhoffTimeScale N m Ω pA lam₀ a u t₂ - kirchhoffTimeScale N m Ω pA lam₀ a u t₁ := by
  rw [kirchhoffTimeScale_apply, kirchhoffTimeScale_apply]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 t₁) (hcont.intervalIntegrable (μ := volume) t₁ t₂)
  have hconst : ∫ _ in t₁..t₂, a₀ = a₀ * (t₂ - t₁) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hmono := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (μ := volume))
    (hcont.intervalIntegrable (μ := volume) t₁ t₂) fun σ _ ↦ ha₀ σ
  linarith

/-- Strict monotonicity of `kirchhoffTimeScale` when the diffusivity is bounded below by
`a₀ > 0`. -/
theorem strictMono_kirchhoffTimeScale {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ a₀ : ℝ} {a : ℝ → ℝ → ℝ} {u : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hcont : Continuous (fun σ : ℝ ↦ a (ellipticForm N m Ω pA lam₀ (u σ) (u σ)) σ))
    (ha₀_pos : 0 < a₀)
    (ha₀ : ∀ σ : ℝ, a₀ ≤ a (ellipticForm N m Ω pA lam₀ (u σ) (u σ)) σ) :
    StrictMono (kirchhoffTimeScale N m Ω pA lam₀ a u) := fun t₁ t₂ ht ↦ by
  have hge := kirchhoffTimeScale_sub_ge hcont ha₀ ht.le
  have hpos : 0 < a₀ * (t₂ - t₁) := mul_pos ha₀_pos (sub_pos.mpr ht)
  linarith

/-- Global bijectivity of `kirchhoffTimeScale : ℝ → ℝ` when the diffusivity is continuous along the
trajectory and bounded below by `a₀ > 0`, justifying the global inverse $\phi^{-1} : \mathbb{R} \to
\mathbb{R}$ in `\eqref{Eqqqqq}` and Definition 2.1. -/
theorem bijective_kirchhoffTimeScale {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ a₀ : ℝ} {a : ℝ → ℝ → ℝ} {u : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hcont : Continuous (fun σ : ℝ ↦ a (ellipticForm N m Ω pA lam₀ (u σ) (u σ)) σ))
    (ha₀_pos : 0 < a₀)
    (ha₀ : ∀ σ : ℝ, a₀ ≤ a (ellipticForm N m Ω pA lam₀ (u σ) (u σ)) σ) :
    Function.Bijective (kirchhoffTimeScale N m Ω pA lam₀ a u) := by
  refine ⟨(strictMono_kirchhoffTimeScale hcont ha₀_pos ha₀).injective, fun y ↦ ?_⟩
  let φ := kirchhoffTimeScale N m Ω pA lam₀ a u
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    rw [kirchhoffTimeScale_def]
    exact intervalIntegral.continuous_primitive
      (fun b₁ b₂ ↦ hcont.intervalIntegrable (μ := volume) b₁ b₂) 0
  let R : ℝ := |y| / a₀
  have hR_nn : 0 ≤ R := div_nonneg (abs_nonneg y) ha₀_pos.le
  have hlo : φ (-R) ≤ y := by
    have h1 := kirchhoffTimeScale_sub_ge hcont ha₀ (neg_nonpos.mpr hR_nn)
    rw [kirchhoffTimeScale_zero] at h1
    have h2 : a₀ * (0 - -R) = |y| := by simp [R, mul_div_cancel₀ _ ha₀_pos.ne']
    linarith [neg_abs_le y]
  have hhi : y ≤ φ R := by
    have h1 := kirchhoffTimeScale_sub_ge hcont ha₀ hR_nn
    rw [kirchhoffTimeScale_zero] at h1
    have h2 : a₀ * (R - 0) = |y| := by simp [R, mul_div_cancel₀ _ ha₀_pos.ne']
    linarith [le_abs_self y]
  obtain ⟨t, -, hφt⟩ := intermediate_value_Icc (neg_le_self hR_nn) hφ_cont.continuousOn ⟨hlo, hhi⟩
  exact ⟨t, hφt⟩

/-- Nonlocal time-rescaled reaction term
$(t, u) \mapsto a(\langle (A + \lambda_0 I)u, u \rangle, t)^{-1} f(\cdot, \phi^{-1}(t), u(\cdot))$
valued in $L^2(\Omega)$. -/
noncomputable def rescaledNonlocalReaction (N m : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ → ℝ) (φInv : ℝ → ℝ)
    (fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (t : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ • fL2 (φInv t) u

/-- Definitional unfolding of `rescaledNonlocalReaction`. -/
theorem rescaledNonlocalReaction_def (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ → ℝ) (φInv : ℝ → ℝ)
    (fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    rescaledNonlocalReaction N m Ω pA lam₀ a φInv fL2 =
      fun t u ↦ (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ • fL2 (φInv t) u := by
  rfl

/-- Evaluation of `rescaledNonlocalReaction`. -/
@[simp, grind =]
theorem rescaledNonlocalReaction_apply (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ → ℝ) (φInv : ℝ → ℝ)
    (fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (t : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m) :
    rescaledNonlocalReaction N m Ω pA lam₀ a φInv fL2 t u =
      (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ • fL2 (φInv t) u := by
  rfl

/-- Definition 2.1: $w : [s, s+\tau] \to H_0^m(\Omega)$ is a mild solution
of the time-rescaled nonlocal parabolic problem if it is a `wkp0ValueL2`-embedded mild solution
for the semigroup $S_{\mathrm{lin}}(t) = e^{-(A+\lambda_0 I)t}$ and `rescaledNonlocalReaction`.
-/
def IsRescaledNonlocalMildSolution (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ → ℝ) (φInv : ℝ → ℝ)
    (fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (s τ : ℝ) (w : ℝ → TauCeti.Wkp0 volume Ω 2 m) : Prop :=
  Analysis.Semigroups.IsEmbeddedMildSolutionOn S_lin (wkp0ValueL2 N m Ω)
    (rescaledNonlocalReaction N m Ω pA lam₀ a φInv fL2) s (s + τ) w

/-- Logical unfolding of `IsRescaledNonlocalMildSolution`. -/
@[simp, grind =]
theorem isRescaledNonlocalMildSolution_iff {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ : ℝ} {a : ℝ → ℝ → ℝ} {φInv : ℝ → ℝ}
    {fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {s τ : ℝ} {w : ℝ → TauCeti.Wkp0 volume Ω 2 m} :
    IsRescaledNonlocalMildSolution N m Ω S_lin pA lam₀ a φInv fL2 s τ w ↔
      Analysis.Semigroups.IsEmbeddedMildSolutionOn S_lin (wkp0ValueL2 N m Ω)
        (rescaledNonlocalReaction N m Ω pA lam₀ a φInv fL2) s (s + τ) w := by
  rfl

/-- Definition 2.2: $z : [0, \tau] \to H_0^m(\Omega)$ is a mild solution
of an autonomous auxiliary comparison problem
$\partial_t z + (A + \lambda_0 I) z = g_{\mathrm{aux}}(z)$ if it is a `wkp0ValueL2`-embedded mild
solution on $[0, \tau]$. -/
def IsAuxMildSolution (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (gAuxL2 : TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (τ : ℝ) (z : ℝ → TauCeti.Wkp0 volume Ω 2 m) : Prop :=
  Analysis.Semigroups.IsEmbeddedMildSolutionOn S_lin (wkp0ValueL2 N m Ω)
    (fun _ u ↦ gAuxL2 u) 0 τ z

/-- Logical unfolding of `IsAuxMildSolution`. -/
@[simp, grind =]
theorem isAuxMildSolution_iff {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {gAuxL2 : TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {τ : ℝ} {z : ℝ → TauCeti.Wkp0 volume Ω 2 m} :
    IsAuxMildSolution N m Ω S_lin gAuxL2 τ z ↔
      Analysis.Semigroups.IsEmbeddedMildSolutionOn S_lin (wkp0ValueL2 N m Ω)
        (fun _ u ↦ gAuxL2 u) 0 τ z := by
  rfl

/-- Definition 2.3: $u : [t_0, t_0 + \tau] \to H_0^m(\Omega)$ is a mild
solution of the abstract equation $\frac{du}{dt} + \Lambda u = g(t, u)$ if it is a
`wkp0ValueL2`-embedded mild solution on $[t_0, t_0 + \tau]$. -/
def IsAbstractNonlocalMildSolution (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (S_Λ : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (g : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (t₀ τ : ℝ) (u : ℝ → TauCeti.Wkp0 volume Ω 2 m) : Prop :=
  Analysis.Semigroups.IsEmbeddedMildSolutionOn S_Λ (wkp0ValueL2 N m Ω) g t₀ (t₀ + τ) u

/-- Logical unfolding of `IsAbstractNonlocalMildSolution`. -/
@[simp, grind =]
theorem isAbstractNonlocalMildSolution_iff {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {S_Λ : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {g : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {t₀ τ : ℝ} {u : ℝ → TauCeti.Wkp0 volume Ω 2 m} :
    IsAbstractNonlocalMildSolution N m Ω S_Λ g t₀ τ u ↔
      Analysis.Semigroups.IsEmbeddedMildSolutionOn S_Λ (wkp0ValueL2 N m Ω)
        g t₀ (t₀ + τ) u := by
  rfl

end MildSolutions

/-! ### Non-autonomous equilibria, autonomous weak solutions, and energy functional -/

section EquilibriaAndStationary

/-- Definition 2.6: a **non-autonomous equilibrium** of an evolution process
$S(t, s)$ on $H_0^m(\Omega)$ is a complete global solution $\xi : \mathbb{R} \to H_0^m(\Omega)$
such that:
1. $\xi(t) > 0$ in the ordered Banach space $H_0^m(\Omega)$ for all $t \in \mathbb{R}$;
2. the a.e. zero locus $\{x \in \Omega : \xi(t)(x) = 0\}$ is independent of $t \in \mathbb{R}$; and
3. $\xi$ is non-degenerate as $t \to \pm\infty$, i.e., bounded away from $0$ in $H_0^m(\Omega)$ norm
   both as $t \to +\infty$ and as $t \to -\infty$. -/
def IsNonautonomousEquilibrium (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m)
    (ξ : ℝ → TauCeti.Wkp0 volume Ω 2 m) : Prop :=
  Dynamics.Semigroup.IsCompleteProcessTrajectory S ξ ∧
    (∀ t : ℝ, 0 < ξ t) ∧
    (∀ s t : ℝ,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (wkp0ValueL2 N m Ω (ξ s) x = 0 ↔ wkp0ValueL2 N m Ω (ξ t) x = 0)) ∧
    (∃ δ > 0,
      (∀ᶠ t in Filter.atTop, δ ≤ ‖ξ t‖) ∧
      (∀ᶠ t in Filter.atBot, δ ≤ ‖ξ t‖))

/-- Logical unfolding of `IsNonautonomousEquilibrium`. -/
@[simp, grind =]
theorem isNonautonomousEquilibrium_iff {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    {ξ : ℝ → TauCeti.Wkp0 volume Ω 2 m} :
    IsNonautonomousEquilibrium N m Ω S ξ ↔
      Dynamics.Semigroup.IsCompleteProcessTrajectory S ξ ∧
        (∀ t : ℝ, 0 < ξ t) ∧
        (∀ s t : ℝ,
          ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
            (wkp0ValueL2 N m Ω (ξ s) x = 0 ↔ wkp0ValueL2 N m Ω (ξ t) x = 0)) ∧
        (∃ δ > 0,
          (∀ᶠ t in Filter.atTop, δ ≤ ‖ξ t‖) ∧
          (∀ᶠ t in Filter.atBot, δ ≤ ‖ξ t‖)) := by
  rfl

/-- Definition 3.1: $u \in H_0^m(\Omega)$ is a weak solution of the
autonomous nonlocal elliptic problem
$a(\langle (A + \lambda_0 I)u, u \rangle)(A + \lambda_0 I) u = f(x, u)$ if for every test function
$v \in H_0^m(\Omega)$, $x \mapsto f(x, u(x)) v(x)$ is integrable on $\Omega$ and
$a(\langle (A + \lambda_0 I)u, u \rangle)\,\langle (A + \lambda_0 I)u, v \rangle =
\int_\Omega f(x, u(x)) v(x)\,dx$. -/
def IsAutonomousNonlocalWeakSolution (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u : TauCeti.Wkp0 volume Ω 2 m) : Prop :=
  ∀ v : TauCeti.Wkp0 volume Ω 2 m,
    Integrable (fun x ↦ f x (wkp0ValueL2 N m Ω u x) * wkp0ValueL2 N m Ω v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
    a (ellipticForm N m Ω pA lam₀ u u) * ellipticForm N m Ω pA lam₀ u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        f x (wkp0ValueL2 N m Ω u x) * wkp0ValueL2 N m Ω v x

/-- Logical unfolding of `IsAutonomousNonlocalWeakSolution`. -/
@[simp, grind =]
theorem isAutonomousNonlocalWeakSolution_iff {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ : ℝ} {a : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u : TauCeti.Wkp0 volume Ω 2 m} :
    IsAutonomousNonlocalWeakSolution N m Ω pA lam₀ a f u ↔
      ∀ v : TauCeti.Wkp0 volume Ω 2 m,
        Integrable (fun x ↦ f x (wkp0ValueL2 N m Ω u x) * wkp0ValueL2 N m Ω v x)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
        a (ellipticForm N m Ω pA lam₀ u u) * ellipticForm N m Ω pA lam₀ u v =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            f x (wkp0ValueL2 N m Ω u x) * wkp0ValueL2 N m Ω v x := by
  rfl

/-- Kirchhoff-type variational energy functional (`\eqref{Eq01LocalEEESemt}`) on $H_0^m(\Omega)$:
$E(u) = \frac{1}{2} \int_0^{\langle (A + \lambda_0 I)u, u \rangle} a(s)\,ds -
\int_\Omega F(x, u(x))\,dx$. -/
noncomputable def nonlocalEnergy (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ) (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u : TauCeti.Wkp0 volume Ω 2 m) : ℝ :=
  (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), a s) -
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      F x (wkp0ValueL2 N m Ω u x)

/-- Definitional unfolding of `nonlocalEnergy`. -/
theorem nonlocalEnergy_def (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ) (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    nonlocalEnergy N m Ω pA lam₀ a F = fun u ↦
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), a s) -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          F x (wkp0ValueL2 N m Ω u x) := by
  rfl

/-- Evaluation of `nonlocalEnergy`. -/
theorem nonlocalEnergy_apply (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ) (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u : TauCeti.Wkp0 volume Ω 2 m) :
    nonlocalEnergy N m Ω pA lam₀ a F u =
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), a s) -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          F x (wkp0ValueL2 N m Ω u x) := by
  rfl

end EquilibriaAndStationary

end Papers.arxiv_2507_20257
