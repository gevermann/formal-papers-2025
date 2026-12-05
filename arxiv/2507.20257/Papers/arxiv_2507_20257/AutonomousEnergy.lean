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

public import PaperLib.Analysis.Sobolev.WkpReflexive
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2507_20257.SubcriticalNemytskii

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Autonomous Variational Energy and Rayleigh–Ritz Principal Eigenvalue

Variational analysis under standard Lean axioms for the Kirchhoff-type energy functional
$$E(u) = \frac{1}{2} \int_0^{\langle (A + \lambda_0 I)u, u \rangle} a(s)\,ds
  - \int_\Omega F(x, u(x))\,dx$$
and the Rayleigh–Ritz principal eigenvalue of $A + \lambda_0 I$ on $H_0^m(\Omega)$
(`TauCeti.Wkp0 volume Ω 2 m`):

1. Directional differentiation of `nonlocalEnergy` (`hasDerivAt_nonlocalEnergy_line`), convex
   variational inequality (`firstVariation_nonneg_of_isMinOn_convex`), and the Euler–Lagrange
   weak-solution theorem (`isAutonomousNonlocalWeakSolution_of_isLocalMin`).
2. Quadratic lower bounds and global norm coercivity (`nonlocalEnergy_ge_quadratic`,
   `isNormCoercive_nonlocalEnergy`, `isNormCoercive_nonlocalEnergy_of_ar_dissipative`).
3. Rellich–Kondrachov compactness of `wkp0ValueL2` for all $m \ge 1$ on bounded open sets
   (`isCompactOperator_wkp0ValueL2`, `tendsto_wkp0ValueL2_of_tendsto_toWeakSpace`) and weak
   sequential lower semicontinuity of `nonlocalEnergy`
   (`isWeakSeqLowerSemicontinuous_nonlocalEnergy`).
4. Rayleigh–Ritz variational characterization of the principal eigenvalue `firstEigenvalue`,
   strict positivity (`firstEigenvalue_pos`), Poincaré–Rayleigh inequality
   (`firstEigenvalue_mul_norm_sq_le`), and existence of a normalized principal eigenfunction
   satisfying the weak eigenvalue equation (`exists_firstEigenfunction`).

## Main declarations

- `Papers.arxiv_2507_20257.hasDerivAt_nonlocalEnergy_line`,
  `Papers.arxiv_2507_20257.isAutonomousNonlocalWeakSolution_of_isLocalMin`: first variation and
  Euler–Lagrange equation for `nonlocalEnergy`.
- `Papers.arxiv_2507_20257.isNormCoercive_nonlocalEnergy`,
  `Papers.arxiv_2507_20257.isNormCoercive_nonlocalEnergy_of_ar_dissipative`: global norm
  coercivity of `nonlocalEnergy` on $H_0^m(\Omega)$.
- `Papers.arxiv_2507_20257.isCompactOperator_wkp0ValueL2`,
  `Papers.arxiv_2507_20257.isWeakSeqLowerSemicontinuous_nonlocalEnergy`: compact Sobolev
  embedding into $L^2(\Omega)$ and weak sequential lower semicontinuity of `nonlocalEnergy`.
- `Papers.arxiv_2507_20257.firstEigenvalue`,
  `Papers.arxiv_2507_20257.exists_firstEigenfunction`: Rayleigh–Ritz principal eigenvalue and
  existence of a weak principal eigenfunction in $H_0^m(\Omega)$.

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 1, p. 3 (spectrum of $A + \lambda_0 I$ and principal eigenvalue $\mu_1 > 0$):
  `firstEigenvalue`, `firstEigenvalue_pos`, `exists_firstEigenfunction`.
- Section 3, pp. 13–14 (`\eqref{Eq01LocalEEESemt}`, `E'(u)` formula, coercivity display on
  lines 509–517, weak lower semicontinuity): `hasDerivAt_nonlocalEnergy_line`,
  `isAutonomousNonlocalWeakSolution_of_isLocalMin`, `isNormCoercive_nonlocalEnergy`,
  `isNormCoercive_nonlocalEnergy_of_ar_dissipative`,
  `isWeakSeqLowerSemicontinuous_nonlocalEnergy`.
-/

public section

namespace Papers.arxiv_2507_20257

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace

/-! ### 1. First variation and Euler–Lagrange equation -/

section FirstVariation

variable {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}

private lemma integral_sq_eq_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ 2 μ) : ∫ x, (g x) ^ 2 ∂μ = ‖g‖ ^ 2 := by
  have h1 : ⟪g, g⟫_ℝ = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
  have h2 : ⟪g, g⟫_ℝ = ∫ x, (g x) ^ 2 ∂μ :=
    (L2.inner_def g g).trans <|
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  exact h2.symm.trans h1

/-- If `F x 0 = 0` almost everywhere in `Ω`, then `nonlocalEnergy` vanishes at `0`. -/
theorem nonlocalEnergy_zero
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ) {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), F x 0 = 0) :
    nonlocalEnergy N m Ω pA lam₀ a F 0 = 0 := by
  rw [nonlocalEnergy_apply, ellipticForm_zero_left, intervalIntegral.integral_same, mul_zero,
    zero_sub, neg_eq_zero, map_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))),
    hF0] with x hx0 hFx0
  rw [hx0, Pi.zero_apply, hFx0]

/-- Directional derivative of `nonlocalEnergy` along the line `t ↦ u + t • v` at `t = 0`,
together with Lebesgue integrability of the reaction pairing `x ↦ f x (u x) * v x`. -/
theorem hasDerivAt_nonlocalEnergy_line
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ w₁ w₂, pA w₁ w₂ = pA w₂ w₁) {lam₀ : ℝ}
    {a : ℝ → ℝ} (ha : Continuous a)
    {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (u v : TauCeti.Wkp0 volume Ω 2 m)
    (hF_prim : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hF_meas : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      AEStronglyMeasurable (fun x ↦ F x (wkp0ValueL2 N m Ω w x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hF_int0 : Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω u x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {bound : EuclideanSpace ℝ (Fin N) → ℝ}
    (hbound_int : Integrable bound (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hbound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ t ∈ Icc (-1 : ℝ) 1,
        ‖f x (wkp0ValueL2 N m Ω u x + t * wkp0ValueL2 N m Ω v x) *
          wkp0ValueL2 N m Ω v x‖ ≤ bound x) :
    Integrable (fun x ↦ f x (wkp0ValueL2 N m Ω u x) * wkp0ValueL2 N m Ω v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
    HasDerivAt (fun t : ℝ ↦ nonlocalEnergy N m Ω pA lam₀ a F (u + t • v))
      (a (ellipticForm N m Ω pA lam₀ u u) * ellipticForm N m Ω pA lam₀ u v -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          f x (wkp0ValueL2 N m Ω u x) * wkp0ValueL2 N m Ω v x) 0 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let q : ℝ → ℝ := fun t ↦ ellipticForm N m Ω pA lam₀ (u + t • v) (u + t • v)
  have hq_eq : q = fun t : ℝ ↦ ellipticForm N m Ω pA lam₀ u u +
      t * (2 * ellipticForm N m Ω pA lam₀ u v) +
      t ^ 2 * ellipticForm N m Ω pA lam₀ v v := funext fun t ↦ by
    dsimp [q]
    rw [ellipticForm_add_left, ellipticForm_add_right, ellipticForm_add_right,
      ellipticForm_smul_left, ellipticForm_smul_right, ellipticForm_smul_left,
      ellipticForm_smul_right, ellipticForm_symm hpA lam₀ v u]
    ring
  have hq_deriv : HasDerivAt q (2 * ellipticForm N m Ω pA lam₀ u v) 0 := by
    rw [hq_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (2 * ellipticForm N m Ω pA lam₀ u v))
        (1 * (2 * ellipticForm N m Ω pA lam₀ u v)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const _
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ellipticForm N m Ω pA lam₀ v v)
        (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * ellipticForm N m Ω pA lam₀ v v) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
    exact ((h1.const_add (ellipticForm N m Ω pA lam₀ u u)).add h2).congr_deriv (by ring)
  have hq0 : q 0 = ellipticForm N m Ω pA lam₀ u u := by simp [q]
  have hA_deriv : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, a τ) (a (q 0)) (q 0) :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 (q 0))
      (ha.stronglyMeasurableAtFilter volume (𝓝 (q 0))) ha.continuousAt
  have hterm1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..(q t), a τ)
      (a (ellipticForm N m Ω pA lam₀ u u) * ellipticForm N m Ω pA lam₀ u v) 0 := by
    have hc : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..(q t), a τ)
        ((1 / 2 : ℝ) * (a (q 0) * (2 * ellipticForm N m Ω pA lam₀ u v))) 0 :=
      (hA_deriv.comp (0 : ℝ) hq_deriv).const_mul (1 / 2 : ℝ)
    exact hc.congr_deriv (by rw [hq0]; ring)
  let u₀ : EuclideanSpace ℝ (Fin N) → ℝ := wkp0ValueL2 N m Ω u
  let v₀ : EuclideanSpace ℝ (Fin N) → ℝ := wkp0ValueL2 N m Ω v
  let G : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦ F x (u₀ x + t * v₀ x)
  let G' : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦ f x (u₀ x + t * v₀ x) * v₀ x
  have hval_ae : ∀ t : ℝ,
      (wkp0ValueL2 N m Ω (u + t • v) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ]
        fun x ↦ u₀ x + t * v₀ x := fun t ↦ by
    have hmap : wkp0ValueL2 N m Ω (u + t • v) =
        wkp0ValueL2 N m Ω u + t • wkp0ValueL2 N m Ω v := by
      rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (wkp0ValueL2 N m Ω u) (t • wkp0ValueL2 N m Ω v),
      Lp.coeFn_smul t (wkp0ValueL2 N m Ω v)] with x hadd hsmul
    rw [hmap, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  have hint_eq : ∀ t : ℝ,
      (∫ x, F x (wkp0ValueL2 N m Ω (u + t • v) x) ∂μ) = ∫ x, G t x ∂μ := fun t ↦
    integral_congr_ae ((hval_ae t).mono fun x hx ↦ by dsimp only [G]; rw [hx])
  have hG_meas_all : ∀ t : ℝ, AEStronglyMeasurable (G t) μ := fun t ↦
    (hF_meas (u + t • v)).congr ((hval_ae t).mono fun x hx ↦ by dsimp only [G]; rw [hx])
  have hG_diff : ∀ᵐ x ∂μ, ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (G · x) (G' t x) t := by
    filter_upwards [hF_prim, hf_cont] with x hprim hcont t _
    have hfun : (fun s : ℝ ↦ G s x) = fun s : ℝ ↦ ∫ θ in (0 : ℝ)..(u₀ x + s * v₀ x), f x θ :=
      funext fun s ↦ hprim (u₀ x + s * v₀ x)
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ u₀ x + s * v₀ x) (v₀ x) t :=
      (((hasDerivAt_id t).mul_const (v₀ x)).const_add (u₀ x)).congr_deriv (one_mul (v₀ x))
    exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 _)
      (hcont.stronglyMeasurableAtFilter volume _) hcont.continuousAt).comp t hlin
  have hG'0_meas : AEStronglyMeasurable (G' 0) μ := by
    let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hseq_pos : ∀ n, 0 < seq n := fun _ ↦ by positivity
    have hseq_lim : Tendsto seq atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Filter.Eventually.of_forall fun n ↦ (hseq_pos n).ne')
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n x ↦ (seq n)⁻¹ * (G (seq n) x - G 0 x))
      (fun n ↦ ((hG_meas_all (seq n)).sub (hG_meas_all 0)).const_mul (seq n)⁻¹) ?_
    filter_upwards [hG_diff] with x hx
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (G t x - G 0 x)) (𝓝[≠] 0) (𝓝 (G' 0 x)) := by
      simpa [sub_zero, smul_eq_mul] using (hx 0 (by norm_num)).tendsto_slope_zero
    exact hslope.comp hseq_lim
  obtain ⟨hG'0_int, hleib⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall hG_meas_all)
    (by simpa [G, u₀] using hF_int0) hG'0_meas hbound hbound_int hG_diff
  have hG'0_simp : G' 0 = fun x ↦ f x (wkp0ValueL2 N m Ω u x) * wkp0ValueL2 N m Ω v x := by
    ext x
    simp [G', u₀, v₀]
  rw [hG'0_simp] at hG'0_int hleib
  have hterm2 : HasDerivAt
      (fun t : ℝ ↦ ∫ x, F x (wkp0ValueL2 N m Ω (u + t • v) x) ∂μ)
      (∫ x, f x (wkp0ValueL2 N m Ω u x) * wkp0ValueL2 N m Ω v x ∂μ) 0 := by
    rwa [← funext hint_eq] at hleib
  refine ⟨hG'0_int, ?_⟩
  rw [show (fun t : ℝ ↦ nonlocalEnergy N m Ω pA lam₀ a F (u + t • v)) =
      fun t : ℝ ↦ ((1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..(q t), a τ) -
        ∫ x, F x (wkp0ValueL2 N m Ω (u + t • v) x) ∂μ by
    ext t; exact nonlocalEnergy_apply N m Ω pA lam₀ a F (u + t • v)]
  exact hterm1.sub hterm2

private lemma deriv_nonneg_of_le_on_Ioc {φ : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt φ d 0) (hmin : ∀ t ∈ Ioc (0 : ℝ) 1, φ 0 ≤ φ t) : 0 ≤ d := by
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[≠] 0) (𝓝 d) := by
    simpa [sub_zero, smul_eq_mul] using hd.tendsto_slope_zero
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hseq_pos : ∀ n, 0 < seq n := fun _ ↦ by positivity
  have hseq_le : ∀ n, seq n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hseq_lim : Tendsto seq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Filter.Eventually.of_forall fun n ↦ (hseq_pos n).ne')
  exact ge_of_tendsto (hslope.comp hseq_lim) (Filter.Eventually.of_forall fun n ↦
    mul_nonneg (inv_nonneg.mpr (hseq_pos n).le)
      (sub_nonneg.mpr (hmin (seq n) ⟨hseq_pos n, hseq_le n⟩)))

/-- Variational inequality at a relative minimizer `u` of `nonlocalEnergy` on a convex subset `C`:
for every `w ∈ C`, the directional derivative in direction `w - u` is nonnegative. -/
theorem firstVariation_nonneg_of_isMinOn_convex
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ w₁ w₂, pA w₁ w₂ = pA w₂ w₁) {lam₀ : ℝ}
    {a : ℝ → ℝ} (ha : Continuous a)
    {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {C : Set (TauCeti.Wkp0 volume Ω 2 m)} (hC : Convex ℝ C)
    {u w : TauCeti.Wkp0 volume Ω 2 m} (huC : u ∈ C) (hwC : w ∈ C)
    (hmin : IsMinOn (nonlocalEnergy N m Ω pA lam₀ a F) C u)
    (hF_prim : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hF_meas : ∀ z : TauCeti.Wkp0 volume Ω 2 m,
      AEStronglyMeasurable (fun x ↦ F x (wkp0ValueL2 N m Ω z x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hF_int0 : Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω u x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {bound : EuclideanSpace ℝ (Fin N) → ℝ}
    (hbound_int : Integrable bound (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hbound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ t ∈ Icc (-1 : ℝ) 1,
        ‖f x (wkp0ValueL2 N m Ω u x + t * wkp0ValueL2 N m Ω (w - u) x) *
          wkp0ValueL2 N m Ω (w - u) x‖ ≤ bound x) :
    0 ≤ a (ellipticForm N m Ω pA lam₀ u u) * ellipticForm N m Ω pA lam₀ u (w - u) -
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        f x (wkp0ValueL2 N m Ω u x) * wkp0ValueL2 N m Ω (w - u) x := by
  have hd := (hasDerivAt_nonlocalEnergy_line (lam₀ := lam₀) hpA ha u (w - u) hF_prim hf_cont
    hF_meas hF_int0 hbound_int hbound).2
  refine deriv_nonneg_of_le_on_Ioc hd fun t ⟨ht0, ht1⟩ ↦ ?_
  have hcomb : u + t • (w - u) = (1 - t) • u + t • w := by
    rw [smul_sub, sub_smul, one_smul]; abel
  have hmem : u + t • (w - u) ∈ C :=
    hcomb ▸ hC huC hwC (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
  simpa using isMinOn_iff.mp hmin (u + t • (w - u)) hmem

/-- Euler–Lagrange equation for `nonlocalEnergy`: every local (or global) minimizer
`u ∈ H_0^m(Ω)` of `nonlocalEnergy` is a weak solution (`IsAutonomousNonlocalWeakSolution`). -/
theorem isAutonomousNonlocalWeakSolution_of_isLocalMin
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ w₁ w₂, pA w₁ w₂ = pA w₂ w₁) {lam₀ : ℝ}
    {a : ℝ → ℝ} (ha : Continuous a)
    {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u : TauCeti.Wkp0 volume Ω 2 m}
    (hmin : IsLocalMin (nonlocalEnergy N m Ω pA lam₀ a F) u)
    (hF_prim : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hF_meas : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      AEStronglyMeasurable (fun x ↦ F x (wkp0ValueL2 N m Ω w x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hF_int0 : Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω u x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hdom : ∀ v : TauCeti.Wkp0 volume Ω 2 m,
      ∃ bound : EuclideanSpace ℝ (Fin N) → ℝ,
        Integrable bound (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ∀ t ∈ Icc (-1 : ℝ) 1,
            ‖f x (wkp0ValueL2 N m Ω u x + t * wkp0ValueL2 N m Ω v x) *
              wkp0ValueL2 N m Ω v x‖ ≤ bound x) :
    IsAutonomousNonlocalWeakSolution N m Ω pA lam₀ a f u := by
  rw [isAutonomousNonlocalWeakSolution_iff]
  intro v
  obtain ⟨bound, hbound_int, hbound⟩ := hdom v
  obtain ⟨hprod_int, hd⟩ := hasDerivAt_nonlocalEnergy_line (lam₀ := lam₀) hpA ha u v hF_prim
    hf_cont hF_meas hF_int0 hbound_int hbound
  let γ : ℝ → TauCeti.Wkp0 volume Ω 2 m := fun t ↦ u + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hmin' : IsLocalMin (nonlocalEnergy N m Ω pA lam₀ a F) (γ 0) := by
    simpa [γ] using hmin
  have hmin0 : IsLocalMin ((nonlocalEnergy N m Ω pA lam₀ a F) ∘ γ) 0 :=
    hmin'.comp_continuous hγ_cont.continuousAt
  exact ⟨hprod_int, sub_eq_zero.mp (hmin0.hasDerivAt_eq_zero hd)⟩

end FirstVariation

/-! ### 2. Quadratic energy lower bound and norm coercivity -/

section Coercivity

variable {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}

/-- Quadratic coercivity lower bound for `nonlocalEnergy`: on a bounded open set `Ω`, under
elliptic coercivity `C₁ * ‖u‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ u u` (`C₁ > 0`), `0 < σ ≤ a s` for
`s ≥ 0`, and subquadratic upper bound `F x y ≤ c₂ * y ^ 2 + c₀` with
`c₂ * ‖wkp0ValueL2 N m Ω‖ ^ 2 < σ * C₁ / 2`, `nonlocalEnergy` grows quadratically in `‖u‖`. -/
theorem nonlocalEnergy_ge_quadratic
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ C₁ σ c₂ c₀ : ℝ} (hC₁ : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      C₁ * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w)
    {a : ℝ → ℝ} (ha : Continuous a) (hσ : 0 < σ) (ha_lb : ∀ s : ℝ, 0 ≤ s → σ ≤ a s)
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF_int : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω w x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hF_ub : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y ≤ c₂ * y ^ 2 + c₀)
    (hc₂ : c₂ * ‖wkp0ValueL2 N m Ω‖ ^ 2 < σ * C₁ / 2) :
    0 < σ * C₁ / 2 - max c₂ 0 * ‖wkp0ValueL2 N m Ω‖ ^ 2 ∧
      ∀ u : TauCeti.Wkp0 volume Ω 2 m,
        (σ * C₁ / 2 - max c₂ 0 * ‖wkp0ValueL2 N m Ω‖ ^ 2) * ‖u‖ ^ 2 -
          max c₀ 0 * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal ≤
          nonlocalEnergy N m Ω pA lam₀ a F u := by
  have hc₂_pos : 0 < σ * C₁ / 2 - max c₂ 0 * ‖wkp0ValueL2 N m Ω‖ ^ 2 := by
    rcases le_total c₂ 0 with hc₂_le | hc₂_ge
    · rw [max_eq_right hc₂_le, zero_mul, sub_zero]; positivity
    · rw [max_eq_left hc₂_ge]; linarith
  refine ⟨hc₂_pos, fun u ↦ ?_⟩
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  have hQ_ge : C₁ * ‖u‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ u u := hcoerc u
  have hQ_nn : 0 ≤ ellipticForm N m Ω pA lam₀ u u :=
    (mul_nonneg hC₁.le (sq_nonneg ‖u‖)).trans hQ_ge
  have hint_a : σ * ellipticForm N m Ω pA lam₀ u u ≤
      ∫ s in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), a s := by
    have hconst : ∫ _ in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), σ =
        σ * ellipticForm N m Ω pA lam₀ u u := by simp [intervalIntegral.integral_const, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hQ_nn intervalIntegrable_const
      (ha.intervalIntegrable 0 _) fun s hs ↦ ha_lb s hs.1
  have hkirch : (σ * C₁ / 2) * ‖u‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), a s := by
    linarith [mul_le_mul_of_nonneg_left hQ_ge hσ.le]
  let v := wkp0ValueL2 N m Ω u
  have hv_sq_int : Integrable (fun x ↦ (v x) ^ 2) μ :=
    (L2.integrable_inner (𝕜 := ℝ) v v).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  have hF_le_ae : (fun x ↦ F x (v x)) ≤ᵐ[μ] fun x ↦ max c₂ 0 * (v x) ^ 2 + max c₀ 0 := by
    filter_upwards [hF_ub] with x hx
    exact (hx (v x)).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left c₂ 0) (sq_nonneg _)) (le_max_left c₀ 0))
  have hint_F : ∫ x, F x (v x) ∂μ ≤
      max c₂ 0 * ‖v‖ ^ 2 + max c₀ 0 * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal := by
    calc ∫ x, F x (v x) ∂μ ≤ ∫ x, (max c₂ 0 * (v x) ^ 2 + max c₀ 0) ∂μ :=
          integral_mono_ae (hF_int u)
            ((hv_sq_int.const_mul (max c₂ 0)).add (integrable_const (max c₀ 0))) hF_le_ae
      _ = max c₂ 0 * (∫ x, (v x) ^ 2 ∂μ) + ∫ _, max c₀ 0 ∂μ := by
          rw [integral_add (hv_sq_int.const_mul _) (integrable_const _), integral_const_mul]
      _ = max c₂ 0 * ‖v‖ ^ 2 +
            max c₀ 0 * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal := by
          rw [integral_sq_eq_norm_sq v, integral_const, smul_eq_mul, mul_comm _ (max c₀ 0)]
          simp [μ, Measure.real]
  have hv_norm : ‖v‖ ^ 2 ≤ ‖wkp0ValueL2 N m Ω‖ ^ 2 * ‖u‖ ^ 2 := by
    calc ‖v‖ ^ 2 ≤ (‖wkp0ValueL2 N m Ω‖ * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg v) ((wkp0ValueL2 N m Ω).le_opNorm u) 2
      _ = ‖wkp0ValueL2 N m Ω‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
  rw [nonlocalEnergy_apply]
  change (σ * C₁ / 2 - max c₂ 0 * ‖wkp0ValueL2 N m Ω‖ ^ 2) * ‖u‖ ^ 2 -
      max c₀ 0 * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal ≤
    (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..ellipticForm N m Ω pA lam₀ u u, a s) - ∫ x, F x (v x) ∂μ
  linarith [mul_le_mul_of_nonneg_left hv_norm (le_max_right c₂ 0)]

/-- Global norm coercivity of `nonlocalEnergy`: under the quadratic coercivity hypotheses,
`u ↦ (nonlocalEnergy N m Ω pA lam₀ a F u : EReal)` is norm-coercive on $H_0^m(\Omega)$. -/
theorem isNormCoercive_nonlocalEnergy
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ C₁ σ c₂ c₀ : ℝ} (hC₁ : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      C₁ * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w)
    {a : ℝ → ℝ} (ha : Continuous a) (hσ : 0 < σ) (ha_lb : ∀ s : ℝ, 0 ≤ s → σ ≤ a s)
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF_int : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω w x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hF_ub : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y ≤ c₂ * y ^ 2 + c₀)
    (hc₂ : c₂ * ‖wkp0ValueL2 N m Ω‖ ^ 2 < σ * C₁ / 2) :
    TauCeti.IsNormCoercive (fun u ↦ (nonlocalEnergy N m Ω pA lam₀ a F u : EReal)) := by
  obtain ⟨hα, hgrowth⟩ := nonlocalEnergy_ge_quadratic hΩ hC₁ hcoerc ha hσ ha_lb hF_int hF_ub hc₂
  refine TauCeti.isNormCoercive_of_rpow_norm_le hα (p := 2) (by norm_num)
    (β := max c₀ 0 * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal) fun u ↦ ?_
  rw [Real.rpow_two]
  exact EReal.coe_le_coe_iff.mpr (hgrowth u)

/-- Global norm coercivity of `nonlocalEnergy` directly from Gårding coerciveness of `pA`,
positivity of `a`, reaction dissipativity, and the Ambrosetti–Rabinowitz condition. -/
theorem isNormCoercive_nonlocalEnergy_of_ar_dissipative
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ C₁ C₂ σ C₀ C₁_diss μ_ar R : ℝ} (hC₁ : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      C₁ * ‖w‖ ^ 2 ≤ pA w w + C₂ * ‖wkp0ValueL2 N m Ω w‖ ^ 2)
    (hQ_nn : ∀ w : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ ellipticForm N m Ω pA lam₀ w w)
    {a : ℝ → ℝ} (ha : Continuous a) (hσ : 0 < σ) (ha_lb : ∀ s : ℝ, 0 ≤ s → σ ≤ a s)
    {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hF_prim : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    (hF_int : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω w x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hμ : 0 < μ_ar) (hR : 0 < R) (hC₁_diss : 0 ≤ C₁_diss)
    (hdiss : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, y * f x y ≤ -C₀ * y ^ 2 + C₁_diss * y)
    (har : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, R ≤ |y| → 0 < μ_ar * F x y ∧ μ_ar * F x y ≤ y * f x y)
    (hc_ar : (-(C₀ / μ_ar) - σ * (lam₀ - C₂) / 2) * ‖wkp0ValueL2 N m Ω‖ ^ 2 < σ * C₁ / 2) :
    TauCeti.IsNormCoercive (fun u ↦ (nonlocalEnergy N m Ω pA lam₀ a F u : EReal)) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  let X : ℝ := -(C₀ / μ_ar) - σ * (lam₀ - C₂) / 2
  let Y : ℝ := ‖wkp0ValueL2 N m Ω‖ ^ 2
  have hY_nn : 0 ≤ Y := sq_nonneg _
  have hY1_pos : 0 < Y + 1 := by positivity
  have hgap : 0 < σ * C₁ / 2 - max X 0 * Y := by
    rcases le_total X 0 with hX | hX
    · rw [max_eq_right hX, zero_mul, sub_zero]; positivity
    · rw [max_eq_left hX]; exact sub_pos.mpr hc_ar
  let δ : ℝ := σ * C₁ / 2 - max X 0 * Y
  let ε : ℝ := δ / (2 * (Y + 1))
  have hε : 0 < ε := div_pos hgap (by positivity)
  have hεY : ε * Y ≤ δ / 2 := by
    have hle : Y ≤ Y + 1 := by linarith
    calc ε * Y = (δ / 2) * (Y / (Y + 1)) := by dsimp [ε]; field_simp [hY1_pos.ne']
      _ ≤ (δ / 2) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hY1_pos).mpr hle) (by positivity)
      _ = δ / 2 := mul_one _
  let c₀ : ℝ := max (|C₀ / μ_ar - C₀ / 2 - ε| * R ^ 2 + C₁_diss * R)
    ((C₁_diss / μ_ar) ^ 2 / (4 * ε))
  have hc₀_nn : 0 ≤ c₀ := le_max_of_le_right (div_nonneg (sq_nonneg _) (by positivity))
  have hF_ub : ∀ᵐ x ∂μ, ∀ y : ℝ, F x y ≤ (-(C₀ / μ_ar) + ε) * y ^ 2 + c₀ := by
    filter_upwards [hf_cont, hF_prim, hdiss, har] with x hcont hprim hd hx_ar y
    rw [hprim y]
    exact primitive_le_of_ar_and_dissipative hcont hμ hR hC₁_diss hε hd
      (fun z hz ↦ by simpa only [← hprim z] using hx_ar z hz) y
  have hα_pos : 0 < δ / 2 := half_pos hgap
  refine TauCeti.isNormCoercive_of_rpow_norm_le hα_pos (p := 2) (by norm_num)
    (β := c₀ * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal) fun u ↦ ?_
  rw [Real.rpow_two]
  refine EReal.coe_le_coe_iff.mpr ?_
  have hint_a : σ * ellipticForm N m Ω pA lam₀ u u ≤
      ∫ s in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), a s := by
    have hconst : ∫ _ in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), σ =
        σ * ellipticForm N m Ω pA lam₀ u u := by simp [intervalIntegral.integral_const, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (hQ_nn u) intervalIntegrable_const
      (ha.intervalIntegrable 0 _) fun s hs ↦ ha_lb s hs.1
  let v := wkp0ValueL2 N m Ω u
  have hQ_lb : C₁ * ‖u‖ ^ 2 + (lam₀ - C₂) * ‖v‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ u u := by
    rw [ellipticForm_apply, real_inner_self_eq_norm_sq]
    linarith [hcoerc u]
  have hkirch : (σ * C₁ / 2) * ‖u‖ ^ 2 + (σ * (lam₀ - C₂) / 2) * ‖v‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), a s := by
    linarith [mul_le_mul_of_nonneg_left hQ_lb hσ.le]
  have hv_sq_int : Integrable (fun x ↦ (v x) ^ 2) μ :=
    (L2.integrable_inner (𝕜 := ℝ) v v).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  have hint_F : ∫ x, F x (v x) ∂μ ≤
      (-(C₀ / μ_ar) + ε) * ‖v‖ ^ 2 +
        c₀ * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal := by
    calc ∫ x, F x (v x) ∂μ
        ≤ ∫ x, ((-(C₀ / μ_ar) + ε) * (v x) ^ 2 + c₀) ∂μ :=
          integral_mono_ae (hF_int u)
            ((hv_sq_int.const_mul _).add (integrable_const c₀))
            (hF_ub.mono fun x hx ↦ hx (v x))
      _ = (-(C₀ / μ_ar) + ε) * (∫ x, (v x) ^ 2 ∂μ) + ∫ _, c₀ ∂μ := by
          rw [integral_add (hv_sq_int.const_mul _) (integrable_const _), integral_const_mul]
      _ = (-(C₀ / μ_ar) + ε) * ‖v‖ ^ 2 +
            c₀ * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal := by
          rw [integral_sq_eq_norm_sq v, integral_const, smul_eq_mul, mul_comm _ c₀]
          simp [μ, Measure.real]
  have hv_norm : ‖v‖ ^ 2 ≤ Y * ‖u‖ ^ 2 := by
    dsimp only [Y]
    calc ‖v‖ ^ 2 ≤ (‖wkp0ValueL2 N m Ω‖ * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg v) ((wkp0ValueL2 N m Ω).le_opNorm u) 2
      _ = ‖wkp0ValueL2 N m Ω‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
  have hX_term : -(max X 0 + ε) * Y * ‖u‖ ^ 2 ≤ (-X - ε) * ‖v‖ ^ 2 := by
    have h1 : -(max X 0 + ε) * ‖v‖ ^ 2 ≤ (-X - ε) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [le_max_left X 0]) (sq_nonneg ‖v‖)
    have h2 : -(max X 0 + ε) * (Y * ‖u‖ ^ 2) ≤ -(max X 0 + ε) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonpos_left hv_norm (by linarith [le_max_right X 0])
    linarith
  have hcoef_u : (δ / 2) * ‖u‖ ^ 2 ≤ (σ * C₁ / 2 - (max X 0 + ε) * Y) * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp [δ] at hεY ⊢; linarith) (sq_nonneg ‖u‖)
  rw [nonlocalEnergy_apply]
  change (δ / 2) * ‖u‖ ^ 2 - c₀ * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal ≤
    (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..ellipticForm N m Ω pA lam₀ u u, a s) - ∫ x, F x (v x) ∂μ
  have hX_v : (-X - ε) * ‖v‖ ^ 2 =
      (σ * (lam₀ - C₂) / 2) * ‖v‖ ^ 2 - (-(C₀ / μ_ar) + ε) * ‖v‖ ^ 2 := by
    dsimp [X]; ring
  linarith [hc₀_nn]

end Coercivity

/-! ### 3. Compact Sobolev embedding and weak sequential lower semicontinuity -/

section WeakLowerSemicontinuity

variable {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}

private noncomputable def wkp0ToFirstOrderL (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    (k : ℕ) → TauCeti.Wkp0 volume Ω 2 (k + 1) →L[ℝ] TauCeti.Wkp0 volume Ω 2 1
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 => (wkp0ToFirstOrderL N Ω k).comp (TauCeti.Wkp0.lowerOrderL (k + 1))

private lemma wkp0ValueL2_wkp0ToFirstOrderL (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    ∀ (k : ℕ) (u : TauCeti.Wkp0 volume Ω 2 (k + 1)),
      wkp0ValueL2 N 1 Ω (wkp0ToFirstOrderL N Ω k u) = wkp0ValueL2 N (k + 1) Ω u
  | 0, _ => by dsimp [wkp0ToFirstOrderL]
  | k + 1, u => by
    dsimp [wkp0ToFirstOrderL]
    rw [wkp0ValueL2_wkp0ToFirstOrderL N Ω k, wkp0ValueL2_apply, wkp0ValueL2_apply,
      TauCeti.Wkp0.coe_lowerOrderL, TauCeti.Wkp.value_succ (k + 1)]

private noncomputable def wkp0OneToW1p0L (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    TauCeti.Wkp0 volume Ω 2 1 →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  (TauCeti.wkp0Submodule volume Ω 2 1).toSubmodule.subtypeL.codRestrict
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule fun u ↦ by
      let u1 : TauCeti.Wkp volume Ω 2 1 := u.1
      have hu : u1 ∈ TauCeti.wkp0Submodule volume Ω 2 1 := u.2
      rwa [TauCeti.wkp0Submodule_one] at hu

/-- Rellich–Kondrachov compactness of `wkp0ValueL2`: for every order `m ≥ 1` and every bounded
open set `Ω ⊆ ℝ^N`, the canonical embedding `wkp0ValueL2 N m Ω : H_0^m(Ω) →L[ℝ] L^2(Ω)` is a
compact operator. -/
theorem isCompactOperator_wkp0ValueL2 (hm : 1 ≤ m)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    IsCompactOperator (wkp0ValueL2 N m Ω) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_add_of_le' hm
  have hcomp_w1 : IsCompactOperator
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    TauCeti.W1p0.isCompactOperator_valueL (mu := volume) (Omega := Ω) (p := 2)
      ENNReal.ofNat_ne_top hΩ
  let J : TauCeti.Wkp0 volume Ω 2 (k + 1) →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
    (wkp0OneToW1p0L N Ω).comp (wkp0ToFirstOrderL N Ω k)
  have heq : (wkp0ValueL2 N (k + 1) Ω : TauCeti.Wkp0 volume Ω 2 (k + 1) → _) =
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) ∘ J := by
    funext u
    let u₁ : TauCeti.Wkp0 volume Ω 2 1 := wkp0ToFirstOrderL N Ω k u
    change wkp0ValueL2 N (k + 1) Ω u =
      TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) (wkp0OneToW1p0L N Ω u₁)
    rw [← wkp0ValueL2_wkp0ToFirstOrderL N Ω k u, wkp0ValueL2_apply, TauCeti.W1p0.valueL_apply]
    exact TauCeti.Wkp.value_one (mu := volume) (Omega := Ω) (p := 2) u₁.1
  exact heq ▸ hcomp_w1.comp_clm J

/-- Weak convergence in `H_0^m(Ω)` (`m ≥ 1`) on a bounded open set `Ω` implies strong convergence
in `L^2(Ω)` along the full sequence. -/
theorem tendsto_wkp0ValueL2_of_tendsto_toWeakSpace (hm : 1 ≤ m)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {u : ℕ → TauCeti.Wkp0 volume Ω 2 m} {u₀ : TauCeti.Wkp0 volume Ω 2 m}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.Wkp0 volume Ω 2 m) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.Wkp0 volume Ω 2 m) u₀))) :
    Tendsto (fun n ↦ wkp0ValueL2 N m Ω (u n)) atTop (𝓝 (wkp0ValueL2 N m Ω u₀)) := by
  let L2Ω := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))
  have hK : IsCompact (closure (wkp0ValueL2 N m Ω '' range u)) :=
    (isCompactOperator_wkp0ValueL2 hm hΩ).isCompact_closure_image_of_bounded
      hlim.isBounded_range_of_toWeakSpace
  have hmem : ∀ᶠ n in atTop, wkp0ValueL2 N m Ω (u n) ∈ closure (wkp0ValueL2 N m Ω '' range u) :=
    Filter.Eventually.of_forall fun n ↦ subset_closure ⟨u n, mem_range_self n, rfl⟩
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ L2Ω (wkp0ValueL2 N m Ω (u n))) atTop
      (𝓝 (toWeakSpace ℝ L2Ω (wkp0ValueL2 N m Ω u₀))) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun ℓ ↦
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (ℓ.comp (wkp0ValueL2 N m Ω))
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK hmem hweak

/-- Continuity of the Kirchhoff primitive `s ↦ ∫ τ in (0 : ℝ)..s, a τ`. -/
theorem continuous_kirchhoffPrimitive {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, a τ) :=
  intervalIntegral.continuous_primitive (fun b₁ b₂ ↦ ha.intervalIntegrable (μ := volume) b₁ b₂) 0

/-- Monotonicity of the Kirchhoff primitive `s ↦ ∫ τ in (0 : ℝ)..s, a τ` on `[0, ∞)` when
`0 ≤ a τ` for `τ ≥ 0`. -/
theorem monotoneOn_kirchhoffPrimitive {a : ℝ → ℝ} (ha : Continuous a)
    (ha_nn : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ a τ) :
    MonotoneOn (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, a τ) (Ici 0) := fun s₁ hs₁ s₂ _ hs₁₂ ↦ by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (ha.intervalIntegrable (μ := volume) 0 s₁) (ha.intervalIntegrable (μ := volume) s₁ s₂)
  have hnn : 0 ≤ ∫ τ in s₁..s₂, a τ :=
    intervalIntegral.integral_nonneg (μ := volume) hs₁₂ fun τ hτ ↦
      ha_nn τ ((mem_Ici.mp hs₁).trans hτ.1)
  linarith

private lemma convexOn_kirchhoffPrimitive {a : ℝ → ℝ} (ha : Continuous a)
    (ha_mono : MonotoneOn a (Ici 0)) :
    ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, a τ) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (continuous_kirchhoffPrimitive ha).continuousOn ?_ ?_
  · intro s _
    exact (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 s)
      (ha.stronglyMeasurableAtFilter volume (𝓝 s)) ha.continuousAt
    ).differentiableAt.differentiableWithinAt
  · intro s₁ hs₁ s₂ hs₂ hs₁₂
    have hs₁' : 0 ≤ s₁ := le_of_lt (by simpa [interior_Ici] using hs₁)
    have hs₂' : 0 ≤ s₂ := le_of_lt (by simpa [interior_Ici] using hs₂)
    rw [(intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 s₁)
      (ha.stronglyMeasurableAtFilter volume (𝓝 s₁)) ha.continuousAt).deriv,
      (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 s₂)
      (ha.stronglyMeasurableAtFilter volume (𝓝 s₂)) ha.continuousAt).deriv]
    exact ha_mono hs₁' hs₂' hs₁₂

/-- Convexity of the Kirchhoff principal functional
`u ↦ (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), a τ` on $H_0^m(\Omega)$ when
`pA` is symmetric, `ellipticForm` is nonnegative, and `a` is continuous, nonnegative, and
nondecreasing on `[0, ∞)`. -/
theorem convexOn_kirchhoffEnergy
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ u v, pA u v = pA v u) {lam₀ : ℝ}
    (hnonneg : ∀ w : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ ellipticForm N m Ω pA lam₀ w w)
    {a : ℝ → ℝ} (ha : Continuous a) (ha_nn : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ a τ)
    (ha_mono : MonotoneOn a (Ici 0)) :
    ConvexOn ℝ univ (fun u : TauCeti.Wkp0 volume Ω 2 m ↦
      (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), a τ) := by
  have hQ_conv := convexOn_ellipticForm_diag hpA hnonneg
  have hA_conv := convexOn_kirchhoffPrimitive ha ha_mono
  have hA_mono := monotoneOn_kirchhoffPrimitive ha ha_nn
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  have hQ_le := hQ_conv.2 (mem_univ u) (mem_univ v) hα hβ hαβ
  have hcomb_nn : 0 ≤ α * ellipticForm N m Ω pA lam₀ u u + β * ellipticForm N m Ω pA lam₀ v v :=
    add_nonneg (mul_nonneg hα (hnonneg u)) (mul_nonneg hβ (hnonneg v))
  have hstep1 := hA_mono (hnonneg _) hcomb_nn (by simpa [smul_eq_mul] using hQ_le)
  have hstep2 := hA_conv.2 (hnonneg u) (hnonneg v) hα hβ hαβ
  simp only [smul_eq_mul] at hstep2 ⊢
  linarith

private lemma isWeakSeqLowerSemicontinuous_comp_monotoneOn {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {Q : E → ℝ} {Ψ : ℝ → ℝ}
    (hQ_nn : ∀ u, 0 ≤ Q u)
    (hQ_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (Q u : EReal)))
    (hΨ_cont : Continuous Ψ) (hΨ_mono : MonotoneOn Ψ (Ici 0)) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (Ψ (Q u) : EReal)) := by
  rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
  intro x u hlim
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨c, hrc, hcΨ⟩ := EReal.lt_iff_exists_real_btwn.mp hr
  have hcΨ_real : c < Ψ (Q x) := EReal.coe_lt_coe_iff.mp hcΨ
  rcases eq_or_lt_of_le (hQ_nn x) with hQx0 | hQx_pos
  · have hev : ∀ᶠ n in atTop, (c : EReal) ≤ (Ψ (Q (u n)) : EReal) :=
      Filter.Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr <| by
        have hle : Ψ (Q x) ≤ Ψ (Q (u n)) := by
          rw [← hQx0]
          exact hΨ_mono (mem_Ici.mpr le_rfl) (hQ_nn (u n)) (hQ_nn (u n))
        exact hcΨ_real.le.trans hle
    exact hrc.trans_le (le_liminf_of_le (by isBoundedDefault) hev)
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hΨ_cont.continuousAt (Ψ (Q x) - c)
      (sub_pos.mpr hcΨ_real)
    let s₀ : ℝ := max 0 (Q x - δ / 2)
    have hs₀_lt : s₀ < Q x := max_lt hQx_pos (by linarith)
    have hdist : dist s₀ (Q x) < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₀_lt), neg_sub]
      linarith [le_max_right (0 : ℝ) (Q x - δ / 2)]
    have hc_lt_s₀ : c < Ψ s₀ := by
      have hd := Real.dist_eq (Ψ s₀) (Ψ (Q x)) ▸ hδ hdist
      linarith [abs_sub_comm (Ψ s₀) (Ψ (Q x)) ▸ le_abs_self (Ψ (Q x) - Ψ s₀)]
    have hQ_liminf : (Q x : EReal) ≤ liminf (fun n ↦ (Q (u n) : EReal)) atTop :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hQ_lsc hlim
    have hev_Q : ∀ᶠ n in atTop, s₀ < Q (u n) :=
      (eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hs₀_lt).trans_le hQ_liminf)).mono
        fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
    have hev_Ψ : ∀ᶠ n in atTop, (c : EReal) ≤ (Ψ (Q (u n)) : EReal) :=
      hev_Q.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr
        (hc_lt_s₀.le.trans (hΨ_mono (le_max_left 0 _) (hQ_nn (u n)) hn.le))
    exact hrc.trans_le (le_liminf_of_le (by isBoundedDefault) hev_Ψ)

private lemma isWeakSeqLowerSemicontinuous_neg_integral_F (hm : 1 ≤ m)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {c₂ c₀ : ℝ}
    (hF_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (F x))
    (hF_int : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω w x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hF_ub : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y ≤ c₂ * y ^ 2 + c₀) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun u : TauCeti.Wkp0 volume Ω 2 m ↦
      ((-∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        F x (wkp0ValueL2 N m Ω u x) : ℝ) : EReal)) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  let J : TauCeti.Wkp0 volume Ω 2 m → ℝ := fun w ↦ -∫ x, F x (wkp0ValueL2 N m Ω w x) ∂μ
  change TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (J u : EReal))
  rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
  intro u₀ u hlim
  have hv_lim := tendsto_wkp0ValueL2_of_tendsto_toWeakSpace hm hΩ hlim
  by_contra! hlt
  obtain ⟨r, hlr, hrJ⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hrJ_real : r < J u₀ := EReal.coe_lt_coe_iff.mp hrJ
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop <|
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hlr).mono
      fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  obtain ⟨ψ, hψ_mono, hae_conv⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hv_lim.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ_mono : StrictMono σ := hφ_mono.comp hψ_mono
  let v₀ := wkp0ValueL2 N m Ω u₀
  let v : ℕ → Lp ℝ 2 μ := fun j ↦ wkp0ValueL2 N m Ω (u (σ j))
  have hv_norm_lim : Tendsto (fun j ↦ ‖v j‖ ^ 2) atTop (𝓝 (‖v₀‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto v₀).comp (hv_lim.comp hσ_mono.tendsto_atTop)
  let h : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j x ↦ c₂ * (v j x) ^ 2 + c₀ - F x (v j x)
  let h₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ c₂ * (v₀ x) ^ 2 + c₀ - F x (v₀ x)
  have hh_nn : ∀ j, 0 ≤ᵐ[μ] h j := fun j ↦
    hF_ub.mono fun x hx ↦ by dsimp only [Pi.zero_apply, h]; linarith [hx (v j x)]
  have hh₀_nn : 0 ≤ᵐ[μ] h₀ :=
    hF_ub.mono fun x hx ↦ by dsimp only [Pi.zero_apply, h₀]; linarith [hx (v₀ x)]
  have hsq_int : ∀ g : Lp ℝ 2 μ, Integrable (fun x ↦ (g x) ^ 2) μ := fun g ↦
    (L2.integrable_inner (𝕜 := ℝ) g g).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  have hh_int : ∀ j, Integrable (h j) μ := fun j ↦
    (((hsq_int (v j)).const_mul c₂).add (integrable_const c₀)).sub (hF_int (u (σ j)))
  have hh₀_int : Integrable h₀ μ :=
    (((hsq_int v₀).const_mul c₂).add (integrable_const c₀)).sub (hF_int u₀)
  have hh_ae_lim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ ENNReal.ofReal (h j x)) atTop
      (𝓝 (ENNReal.ofReal (h₀ x))) := by
    filter_upwards [hae_conv, hF_cont] with x hx hcont
    exact (ENNReal.continuous_ofReal.tendsto _).comp <|
      (((((continuous_pow 2).tendsto (v₀ x)).comp hx).const_mul c₂).add tendsto_const_nhds).sub
        ((hcont.tendsto (v₀ x)).comp hx)
  have hfatou : ∫⁻ x, ENNReal.ofReal (h₀ x) ∂μ ≤
      liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal (h j x) ∂μ) atTop := by
    refine (lintegral_congr_ae (hh_ae_lim.mono fun x hx ↦ hx.liminf_eq.symm)).trans_le ?_
    exact lintegral_liminf_le' fun j ↦ (hh_int j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let V : ℝ := (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal
  have hint_eval : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      ∫ x, (c₂ * (wkp0ValueL2 N m Ω w x) ^ 2 + c₀ - F x (wkp0ValueL2 N m Ω w x)) ∂μ =
        c₂ * ‖wkp0ValueL2 N m Ω w‖ ^ 2 + c₀ * V + J w := fun w ↦ by
    have hq_int : Integrable (fun x ↦ c₂ * (wkp0ValueL2 N m Ω w x) ^ 2 + c₀) μ :=
      ((hsq_int _).const_mul c₂).add (integrable_const c₀)
    rw [integral_sub hq_int (hF_int w),
      integral_add ((hsq_int _).const_mul c₂) (integrable_const c₀),
      integral_const_mul, integral_sq_eq_norm_sq, integral_const, smul_eq_mul]
    have hμV : μ.real univ = V := by simp [μ, V, Measure.real]
    rw [hμV]; simp only [J]; ring
  have hle_j : ∀ j, ∫⁻ x, ENNReal.ofReal (h j x) ∂μ ≤
      ENNReal.ofReal (c₂ * ‖v j‖ ^ 2 + c₀ * V + r) := fun j ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hh_int j) (hh_nn j), hint_eval (u (σ j))]
    have hj_lt : J (u (σ j)) < r := hφ_lt (ψ j)
    exact ENNReal.ofReal_le_ofReal (by dsimp only [v]; linarith)
  have hrhs_real_lim : Tendsto (fun j ↦ c₂ * ‖v j‖ ^ 2 + c₀ * V + r) atTop
      (𝓝 (c₂ * ‖v₀‖ ^ 2 + c₀ * V + r)) :=
    ((hv_norm_lim.const_mul c₂).add tendsto_const_nhds).add tendsto_const_nhds
  have hlim_rhs : Tendsto (fun j ↦ ENNReal.ofReal (c₂ * ‖v j‖ ^ 2 + c₀ * V + r)) atTop
      (𝓝 (ENNReal.ofReal (c₂ * ‖v₀‖ ^ 2 + c₀ * V + r))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hrhs_real_lim
  have hineq_ofReal : ENNReal.ofReal (c₂ * ‖v₀‖ ^ 2 + c₀ * V + J u₀) ≤
      ENNReal.ofReal (c₂ * ‖v₀‖ ^ 2 + c₀ * V + r) := by
    rw [← hint_eval u₀, ofReal_integral_eq_lintegral_ofReal hh₀_int hh₀_nn]
    exact hfatou.trans ((liminf_le_liminf (Filter.Eventually.of_forall hle_j)).trans_eq
      hlim_rhs.liminf_eq)
  have hrhs_nn : 0 ≤ c₂ * ‖v₀‖ ^ 2 + c₀ * V + r := by
    refine ge_of_tendsto hrhs_real_lim (Filter.Eventually.of_forall fun j ↦ ?_)
    have hj_nn : 0 ≤ c₂ * ‖v j‖ ^ 2 + c₀ * V + J (u (σ j)) :=
      hint_eval (u (σ j)) ▸ integral_nonneg_of_ae (hh_nn j)
    have hj_lt : J (u (σ j)) < r := hφ_lt (ψ j)
    linarith
  linarith [(ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hineq_ofReal]

/-- Weak sequential lower semicontinuity of `nonlocalEnergy`: on any bounded open set `Ω` and
for any order `m ≥ 1`, if `pA` is symmetric with `0 ≤ ellipticForm`, `a` is continuous and
nonnegative on `[0, ∞)`, and `F(x, ·)` is continuous with `F x y ≤ c₂ * y ^ 2 + c₀`, then
`nonlocalEnergy` is sequentially weakly lower semicontinuous on $H_0^m(\Omega)$. -/
theorem isWeakSeqLowerSemicontinuous_nonlocalEnergy (hm : 1 ≤ m)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ u v, pA u v = pA v u) {lam₀ : ℝ}
    (hQ_nn : ∀ w : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ ellipticForm N m Ω pA lam₀ w w)
    {a : ℝ → ℝ} (ha : Continuous a) (ha_nn : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ a τ)
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {c₂ c₀ : ℝ}
    (hF_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (F x))
    (hF_int : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω w x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hF_ub : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y ≤ c₂ * y ^ 2 + c₀) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u ↦ (nonlocalEnergy N m Ω pA lam₀ a F u : EReal)) := by
  have hQ_lsc : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : TauCeti.Wkp0 volume Ω 2 m ↦ (ellipticForm N m Ω pA lam₀ u u : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp <|
      (convexOn_ellipticForm_diag hpA hQ_nn).isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
        ((continuous_ellipticForm_diag pA lam₀).lowerSemicontinuous.lowerSemicontinuousOn univ)
  have hΨ_cont : Continuous (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..s, a τ) :=
    continuous_const.mul (continuous_kirchhoffPrimitive ha)
  have hΨ_mono : MonotoneOn (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..s, a τ) (Ici 0) :=
    fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ mul_le_mul_of_nonneg_left
      (monotoneOn_kirchhoffPrimitive ha ha_nn hs₁ hs₂ hs₁₂) (by positivity)
  have hsum := (isWeakSeqLowerSemicontinuous_comp_monotoneOn hQ_nn hQ_lsc hΨ_cont hΨ_mono).add
    (isWeakSeqLowerSemicontinuous_neg_integral_F hm hΩ hF_cont hF_int hF_ub)
  have heq : (fun u : TauCeti.Wkp0 volume Ω 2 m ↦ (nonlocalEnergy N m Ω pA lam₀ a F u : EReal)) =
      fun u ↦
        (((1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ u u), a τ : ℝ) : EReal) +
          ((-∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            F x (wkp0ValueL2 N m Ω u x) : ℝ) : EReal) := by
    ext u
    rw [nonlocalEnergy_apply, sub_eq_add_neg, EReal.coe_add]
  rwa [heq]

end WeakLowerSemicontinuity

/-! ### 4. Rayleigh–Ritz principal eigenvalue and eigenfunction -/

section PrincipalEigenvalue

private lemma norm_add_smul_sq_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (t : ℝ) :
    ‖u + t • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * ⟪u, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  ring

/-- Rayleigh–Ritz variational principal eigenvalue $\mu_1$ of $A + \lambda_0 I$ on
$H_0^m(\Omega)$, defined as the infimum of `ellipticForm N m Ω pA lam₀ w w` over the unit
$L^2(\Omega)$-sphere `{w ∈ H_0^m(Ω) | ‖wkp0ValueL2 N m Ω w‖ = 1}`. -/
noncomputable def firstEigenvalue (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) : ℝ :=
  sInf {ellipticForm N m Ω pA lam₀ w w |
    (w : TauCeti.Wkp0 volume Ω 2 m) (_ : ‖wkp0ValueL2 N m Ω w‖ = 1)}

/-- Definitional unfolding of `firstEigenvalue`. -/
theorem firstEigenvalue_def (N m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ)
    (lam₀ : ℝ) :
    firstEigenvalue N m Ω pA lam₀ =
      sInf {ellipticForm N m Ω pA lam₀ w w |
        (w : TauCeti.Wkp0 volume Ω 2 m) (_ : ‖wkp0ValueL2 N m Ω w‖ = 1)} := by
  rfl

private lemma exists_norm_wkp0ValueL2_eq_one {N m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    ∃ w : TauCeti.Wkp0 volume Ω 2 m, ‖wkp0ValueL2 N m Ω w‖ = 1 := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsupp_sub : tsupport (χ : E → ℝ) ⊆ (Ω : Set E) := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [χ]; linarith)).trans hr_sub
  let φ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hsupp_sub⟩
  have hφ_x₀ : (φ : E → ℝ) x₀ = 1 :=
    χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have : (φ : E → ℝ) x₀ = 0 := by rw [h0]; rfl
    linarith
  let u₀ : TauCeti.Wkp0 volume Ω 2 m :=
    TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) m φ
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hφ_ne <|
    TauCeti.Wkp.ofTestFunctionₗ_injective (mu := volume) (Omega := Ω) (p := 2) m <| by
      have hsub : (u₀ : TauCeti.Wkp volume Ω 2 m) = 0 := congrArg Subtype.val h0
      rwa [TauCeti.Wkp0.coe_ofTestFunctionₗ, ← map_zero
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) m)] at hsub
  have hv₀_ne : wkp0ValueL2 N m Ω u₀ ≠ 0 := fun h0 ↦
    hu₀_ne (wkp0ValueL2_injective N m Ω (h0.trans (map_zero _).symm))
  have hnorm_pos : 0 < ‖wkp0ValueL2 N m Ω u₀‖ := norm_pos_iff.mpr hv₀_ne
  refine ⟨(‖wkp0ValueL2 N m Ω u₀‖)⁻¹ • u₀, ?_⟩
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
    inv_mul_cancel₀ hnorm_pos.ne']

/-- On any nonempty open set $\Omega \subset \mathbb{R}^N$, coercivity
$C_1 \|w\|_{H_0^m}^2 \le \langle (A + \lambda_0 I)w, w \rangle$ with $C_1 > 0$ implies
`0 < firstEigenvalue N m Ω pA lam₀`. -/
theorem firstEigenvalue_pos {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ C₁ : ℝ} (hC₁ : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      C₁ * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w) :
    0 < firstEigenvalue N m Ω pA lam₀ := by
  rw [firstEigenvalue_def]
  obtain ⟨w₀, hw₀⟩ := exists_norm_wkp0ValueL2_eq_one (m := m) hΩ_ne
  have hne : {ellipticForm N m Ω pA lam₀ w w |
      (w : TauCeti.Wkp0 volume Ω 2 m) (_ : ‖wkp0ValueL2 N m Ω w‖ = 1)}.Nonempty :=
    ⟨ellipticForm N m Ω pA lam₀ w₀ w₀, w₀, hw₀, rfl⟩
  have hlb : C₁ ≤ sInf {ellipticForm N m Ω pA lam₀ w w |
      (w : TauCeti.Wkp0 volume Ω 2 m) (_ : ‖wkp0ValueL2 N m Ω w‖ = 1)} := by
    refine le_csInf hne ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 : 1 ≤ ‖w‖ := hw ▸ norm_wkp0ValueL2_le w
    have hsq : 1 ≤ ‖w‖ ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hsq hC₁.le, hcoerc w]
  exact hC₁.trans_le hlb

/-- Variational Rayleigh inequality: if `0 ≤ ellipticForm N m Ω pA lam₀ w w` for all `w`, then
`firstEigenvalue N m Ω pA lam₀ * ‖wkp0ValueL2 N m Ω w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w`
for every `w ∈ H_0^m(Ω)`. -/
theorem firstEigenvalue_mul_norm_sq_le {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ : ℝ}
    (hQ_nn : ∀ w : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ ellipticForm N m Ω pA lam₀ w w)
    (w : TauCeti.Wkp0 volume Ω 2 m) :
    firstEigenvalue N m Ω pA lam₀ * ‖wkp0ValueL2 N m Ω w‖ ^ 2 ≤
      ellipticForm N m Ω pA lam₀ w w := by
  rw [firstEigenvalue_def]
  let S : Set ℝ := {ellipticForm N m Ω pA lam₀ z z |
    (z : TauCeti.Wkp0 volume Ω 2 m) (_ : ‖wkp0ValueL2 N m Ω z‖ = 1)}
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hQ_nn z⟩
  rcases eq_or_ne ‖wkp0ValueL2 N m Ω w‖ 0 with h0 | hne
  · rw [h0, sq, mul_zero, mul_zero]
    exact hQ_nn w
  · have hc_pos : 0 < ‖wkp0ValueL2 N m Ω w‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
    let c : ℝ := ‖wkp0ValueL2 N m Ω w‖
    let z : TauCeti.Wkp0 volume Ω 2 m := c⁻¹ • w
    have hz_norm : ‖wkp0ValueL2 N m Ω z‖ = 1 := by
      dsimp [z]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
        inv_mul_cancel₀ hne]
    have hz_mem : ellipticForm N m Ω pA lam₀ z z ∈ S := ⟨z, hz_norm, rfl⟩
    have hinf_le : sInf S ≤ ellipticForm N m Ω pA lam₀ z z := csInf_le hbdd hz_mem
    have hz_eval : ellipticForm N m Ω pA lam₀ z z =
        (c⁻¹) ^ 2 * ellipticForm N m Ω pA lam₀ w w := by
      dsimp [z]
      rw [ellipticForm_smul_left, ellipticForm_smul_right]
      ring
    rw [hz_eval] at hinf_le
    have hmul := mul_le_mul_of_nonneg_right hinf_le (sq_nonneg c)
    have hc_ne : c ≠ 0 := hne
    have hcancel : (c⁻¹) ^ 2 * ellipticForm N m Ω pA lam₀ w w * c ^ 2 =
        ellipticForm N m Ω pA lam₀ w w := by
      field_simp [hc_ne]
    rwa [hcancel] at hmul

/-- Existence of a normalized principal eigenfunction in $H_0^m(\Omega)$ ($m \ge 1$) on any
nonempty bounded open set $\Omega \subset \mathbb{R}^N$: there exists $\varphi_1 \in H_0^m(\Omega)$
with $\|\varphi_1\|_{L^2(\Omega)} = 1$ achieving `firstEigenvalue` and satisfying the weak
Euler–Lagrange eigenvalue equation
$\langle (A + \lambda_0 I)\varphi_1, v \rangle = \mu_1 \langle \varphi_1, v \rangle_{L^2(\Omega)}$
for all $v \in H_0^m(\Omega)$. -/
theorem exists_firstEigenfunction {N m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ u v, pA u v = pA v u) {lam₀ C₁ : ℝ} (hC₁ : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      C₁ * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w) :
    ∃ φ₁ : TauCeti.Wkp0 volume Ω 2 m,
      ‖wkp0ValueL2 N m Ω φ₁‖ = 1 ∧
      φ₁ ≠ 0 ∧
      ellipticForm N m Ω pA lam₀ φ₁ φ₁ = firstEigenvalue N m Ω pA lam₀ ∧
      ∀ v : TauCeti.Wkp0 volume Ω 2 m,
        ellipticForm N m Ω pA lam₀ φ₁ v =
          firstEigenvalue N m Ω pA lam₀ *
            ⟪wkp0ValueL2 N m Ω φ₁, wkp0ValueL2 N m Ω v⟫_ℝ := by
  let E := TauCeti.Wkp0 volume Ω 2 m
  let S₁ : Set E := {w : E | ‖wkp0ValueL2 N m Ω w‖ = 1}
  have hS₁_ne : S₁.Nonempty := exists_norm_wkp0ValueL2_eq_one hΩ_ne
  have hS₁_closed : TauCeti.IsWeakSeqClosed S₁ := by
    rw [TauCeti.isWeakSeqClosed_iff]
    intro u x hu hlim
    have hstrong := tendsto_wkp0ValueL2_of_tendsto_toWeakSpace hm hΩ hlim
    have hnorm_lim : Tendsto (fun n ↦ ‖wkp0ValueL2 N m Ω (u n)‖) atTop
        (𝓝 ‖wkp0ValueL2 N m Ω x‖) :=
      (continuous_norm.tendsto _).comp hstrong
    have hconst : (fun n ↦ ‖wkp0ValueL2 N m Ω (u n)‖) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ hu n
    rw [hconst] at hnorm_lim
    exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
  have hQ_nn : ∀ w : E, 0 ≤ ellipticForm N m Ω pA lam₀ w w := fun w ↦
    (mul_nonneg hC₁.le (sq_nonneg ‖w‖)).trans (hcoerc w)
  let Φ : E → EReal := fun w ↦ (ellipticForm N m Ω pA lam₀ w w : EReal)
  have hΦ_lsc : TauCeti.IsWeakSeqLowerSemicontinuousOn Φ S₁ :=
    (TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp <|
      (convexOn_ellipticForm_diag hpA hQ_nn).isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
        ((continuous_ellipticForm_diag pA lam₀).lowerSemicontinuous.lowerSemicontinuousOn univ)
    ).isWeakSeqLowerSemicontinuousOn S₁
  have hΦ_coerc : TauCeti.IsNormCoercive Φ := by
    refine TauCeti.isNormCoercive_of_rpow_norm_le hC₁ (p := 2) (by norm_num) (β := 0) fun w ↦ ?_
    rw [Real.rpow_two, sub_zero]
    exact EReal.coe_le_coe_iff.mpr (hcoerc w)
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.Wkp0.surjective_inclusionInDoubleDual (mu := volume) (Omega := Ω) (p := 2)
      (by norm_num) ENNReal.ofNat_ne_top m
  obtain ⟨φ₁, hφ₁_mem, hφ₁_min⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    hrefl hS₁_ne hS₁_closed hΦ_lsc (Or.inr (hΦ_coerc.isNormCoerciveOn S₁))
  have hφ₁_norm : ‖wkp0ValueL2 N m Ω φ₁‖ = 1 := hφ₁_mem
  have hφ₁_ne : φ₁ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, norm_zero] at hφ₁_norm
    norm_num at hφ₁_norm
  have hφ₁_le : ∀ w : E, ‖wkp0ValueL2 N m Ω w‖ = 1 →
      ellipticForm N m Ω pA lam₀ φ₁ φ₁ ≤ ellipticForm N m Ω pA lam₀ w w := fun w hw ↦
    EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hφ₁_min.1 w hw)
  have hφ₁_val : ellipticForm N m Ω pA lam₀ φ₁ φ₁ = firstEigenvalue N m Ω pA lam₀ := by
    rw [firstEigenvalue_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨ellipticForm N m Ω pA lam₀ φ₁ φ₁, φ₁, hφ₁_norm, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hφ₁_le w hw
    · exact csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact hQ_nn w⟩ ⟨φ₁, hφ₁_norm, rfl⟩
  refine ⟨φ₁, hφ₁_norm, hφ₁_ne, hφ₁_val, fun v ↦ ?_⟩
  let μ₁ : ℝ := firstEigenvalue N m Ω pA lam₀
  let uL : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    wkp0ValueL2 N m Ω φ₁
  let vL : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    wkp0ValueL2 N m Ω v
  let g : ℝ → ℝ := fun t ↦
    ellipticForm N m Ω pA lam₀ (φ₁ + t • v) (φ₁ + t • v) -
      μ₁ * ‖wkp0ValueL2 N m Ω (φ₁ + t • v)‖ ^ 2
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦
    sub_nonneg.mpr (firstEigenvalue_mul_norm_sq_le hQ_nn (φ₁ + t • v))
  have hg0 : g 0 = 0 := by
    dsimp [g, μ₁]
    rw [zero_smul, add_zero, hφ₁_val, hφ₁_norm, one_pow, mul_one, sub_self]
  have hg_min : IsLocalMin g 0 :=
    (isMinOn_univ_iff.mpr fun t ↦ by rw [hg0]; exact hg_nn t).isLocalMin Filter.univ_mem
  have hg_eq : g = fun t : ℝ ↦
      (ellipticForm N m Ω pA lam₀ φ₁ φ₁ - μ₁ * ‖uL‖ ^ 2) +
        t * (2 * ellipticForm N m Ω pA lam₀ φ₁ v - 2 * μ₁ * ⟪uL, vL⟫_ℝ) +
        t ^ 2 * (ellipticForm N m Ω pA lam₀ v v - μ₁ * ‖vL‖ ^ 2) := by
    ext t
    have hmap : wkp0ValueL2 N m Ω (φ₁ + t • v) = uL + t • vL := by
      rw [map_add, map_smul]
    dsimp [g]
    rw [ellipticForm_add_left, ellipticForm_add_right, ellipticForm_add_right,
      ellipticForm_smul_left, ellipticForm_smul_right, ellipticForm_smul_left,
      ellipticForm_smul_right, ellipticForm_symm hpA lam₀ v φ₁,
      hmap, norm_add_smul_sq_real uL vL t]
    ring
  have hg_deriv : HasDerivAt g
      (2 * ellipticForm N m Ω pA lam₀ φ₁ v - 2 * μ₁ * ⟪uL, vL⟫_ℝ) 0 := by
    rw [hg_eq]
    have h1 : HasDerivAt
        (fun t : ℝ ↦ t * (2 * ellipticForm N m Ω pA lam₀ φ₁ v - 2 * μ₁ * ⟪uL, vL⟫_ℝ))
        (1 * (2 * ellipticForm N m Ω pA lam₀ φ₁ v - 2 * μ₁ * ⟪uL, vL⟫_ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const _
    have h2 : HasDerivAt
        (fun t : ℝ ↦ t ^ 2 * (ellipticForm N m Ω pA lam₀ v v - μ₁ * ‖vL‖ ^ 2))
        (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) *
          (ellipticForm N m Ω pA lam₀ v v - μ₁ * ‖vL‖ ^ 2)) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
    exact ((h1.const_add _).add h2).congr_deriv (by ring)
  have hzero := hg_min.hasDerivAt_eq_zero hg_deriv
  dsimp [μ₁, uL, vL] at hzero
  linarith

end PrincipalEigenvalue

end Papers.arxiv_2507_20257
