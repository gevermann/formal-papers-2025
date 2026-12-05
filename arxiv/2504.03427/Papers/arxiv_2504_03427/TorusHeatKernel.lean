module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TorusHeatKernel
public import PaperLib.Geometry.Riemannian.FlatTorus
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2504_03427.ContinuousHodge

import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Canonical Heat Kernel on the `d`-Dimensional Flat Torus

This module constructs the two-variable heat kernel `torusKernel d` on the `d`-dimensional unit
flat torus `UnitAddTorus (Fin d)` equipped with `UnitAddTorus.flatMetric d`, and establishes the
heat-semigroup axioms, global Gaussian upper bound, and Fourier cosine eigenmode formulas required
by the flat-torus witnesses of `arXiv:2504.03427v2`.

## Main declarations

* `torusKernel`, `torusKernel_def`: two-point heat kernel `(t, x, y) ↦ p_t(x - y)` wrapping
  `UnitAddTorus.torusHeatKernel`.
* `torusKernel_isHeatKernel`: `torusKernel d` satisfies `IsHeatKernel` in every dimension `d : ℕ`.
* `torusGaussianConst`, `torusGaussianConst_pos`, `torusKernel_isGaussianHeatKernelBounded`:
  global Gaussian upper bound `IsGaussianHeatKernelBounded` with exponent constant `c₁ = 1 / 8` in
  every dimension `d : ℕ`.
* `contMDiff_mFourier_re`, `posLaplaceBeltrami_mFourier_re`, `heatOp_torusKernel_mFourier_re`:
  smoothness, Laplace--Beltrami eigenvalue `4π² ‖k‖²`, and heat-semigroup eigenvalue
  `exp(-4π² ‖k‖² t)` for real Fourier cosine modes `(UnitAddTorus.mFourier k ·).re`.

## Source correspondence

Supports verification of Assumptions `\label{Ass:MH}`, `\label{Ass:GHB}`, and `\label{Ass:SP}` on
flat tori `(𝕋^d, g_{\mathrm{flat}})` for Theorem `\label{thm:main:result}` and Section 5.2 of
`arXiv:2504.03427v2` under standard Lean axioms.
-/

public section

noncomputable section

open Bundle Filter Function Laplacian MeasureTheory Set TauCeti UnitAddTorus WithLp
open scoped BigOperators ComplexConjugate ContDiff Convolution FlatTorus Gradient InnerProductSpace
  Laplacian Manifold Real Topology

namespace Papers.arxiv_2504_03427

/-! ### 1. Borel measurability and heat-kernel characterization -/

/-- The canonical two-variable heat kernel on the `d`-dimensional unit flat torus
`UnitAddTorus (Fin d)`, defined by `k_t(x, y) = p_t(x - y)`. -/
def torusKernel (d : ℕ) (t : ℝ) (x y : UnitAddTorus (Fin d)) : ℝ :=
  UnitAddTorus.torusHeatKernel d t (x - y)

/-- Unfolding lemma for `torusKernel`. -/
theorem torusKernel_def (d : ℕ) (t : ℝ) (x y : UnitAddTorus (Fin d)) :
    torusKernel d t x y = UnitAddTorus.torusHeatKernel d t (x - y) :=
  (rfl)

/-- For every dimension `d : ℕ`, `torusKernel d` satisfies `IsHeatKernel` on the flat torus
`UnitAddTorus (Fin d)`. -/
theorem torusKernel_isHeatKernel (d : ℕ) :
    IsHeatKernel (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (torusKernel d) := by
  let I := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)
  rw [isHeatKernel_iff]
  refine ⟨fun t ht ↦ ?_, fun f hf ↦ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have hunc : Function.uncurry (torusKernel d t) =
          fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
            UnitAddTorus.torusHeatKernel d t (p.1 - p.2) :=
        funext fun ⟨x, y⟩ ↦ rfl
      rw [hunc]
      exact (UnitAddTorus.continuous_torusHeatKernel ht).comp (continuous_fst.sub continuous_snd)
    · intro x y
      rw [torusKernel_def, torusKernel_def, ← UnitAddTorus.torusHeatKernel_neg, neg_sub]
    · intro x y
      exact UnitAddTorus.torusHeatKernel_pos ht (x - y)
    · intro x
      rw [UnitAddTorus.riemannianVolume_flatMetric_eq_volume]
      simp_rw [torusKernel_def]
      rw [integral_sub_left_eq_self (UnitAddTorus.torusHeatKernel d t)
        (volume : Measure (UnitAddTorus (Fin d))) x]
      exact UnitAddTorus.integral_torusHeatKernel ht
  · let g : EuclideanSpace ℝ (Fin d) → ℝ := f ∘ UnitAddTorus.ofEuclidean d
    have hg_diff : ContDiff ℝ ∞ g :=
      UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean.mp hf
    have hf_cont : Continuous f := hf.continuous
    let M : ℝ := ‖ContinuousMap.mk f hf_cont‖
    have hM : ∀ w : EuclideanSpace ℝ (Fin d), ‖g w‖ ≤ M := fun w ↦
      (ContinuousMap.mk f hf_cont).norm_coe_le_norm (UnitAddTorus.ofEuclidean d w)
    have hg_eq : g = fun w : EuclideanSpace ℝ (Fin d) ↦
        f (fun i ↦ (w.ofLp i : UnitAddCircle)) :=
      funext fun w ↦ by dsimp only [g, Function.comp_apply]; rw [UnitAddTorus.ofEuclidean_def]
    have hconv : ∀ {s : ℝ}, 0 < s → ∀ x : EuclideanSpace ℝ (Fin d),
        heatOp I (torusKernel d) s f (UnitAddTorus.ofEuclidean d x) =
          (TauCeti.heatKernel s ⋆ g) x := fun hs x ↦ by
      rw [heatOp_def]
      dsimp only [I]
      rw [UnitAddTorus.riemannianVolume_flatMetric_eq_volume, hg_eq]
      simp_rw [torusKernel_def, UnitAddTorus.ofEuclidean_def]
      exact UnitAddTorus.torusHeatKernel_conv_eq_heatKernel_conv hs hf_cont x
    have hsm : ∀ t > 0, ContMDiff I 𝓘(ℝ) ∞ (heatOp I (torusKernel d) t f) := fun t ht ↦ by
      rw [UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean]
      have hfun : heatOp I (torusKernel d) t f ∘ UnitAddTorus.ofEuclidean d =
          TauCeti.heatKernel t ⋆ g := funext (hconv ht)
      rw [hfun]
      exact TauCeti.contDiff_heatKernel_convolution ht
        (Filter.Eventually.of_forall hM)
    refine ⟨hsm, fun t ht z ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean d z
      have hlap : -posLaplaceBeltrami I (heatOp I (torusKernel d) t f)
            (UnitAddTorus.ofEuclidean d x) = Δ (TauCeti.heatKernel t ⋆ g) x := by
        rw [posLaplaceBeltrami_def, neg_neg,
          UnitAddTorus.laplaceBeltrami_ofEuclidean ((hsm t ht).of_le (by simp)).contMDiffAt]
        have hfun : heatOp I (torusKernel d) t f ∘ UnitAddTorus.ofEuclidean d =
            TauCeti.heatKernel t ⋆ g := funext (hconv ht)
        rw [hfun]
      rw [hlap]
      refine (TauCeti.hasDerivAt_heatKernel_convolution ht
        (Filter.Eventually.of_forall hM) x).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hconv hs x
    · have heq : (fun t ↦ heatOp I (torusKernel d) t f z) =
          fun t ↦ ∫ y : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d t (z - y) * f y := by
        ext t
        rw [heatOp_def]
        dsimp only [I]
        rw [UnitAddTorus.riemannianVolume_flatMetric_eq_volume]
        simp only [torusKernel_def]
      rw [heq]
      exact UnitAddTorus.torusHeatSemigroup_tendsto_self hf_cont z

/-! ### 2. Global Gaussian heat-kernel bound -/

/-- Explicit prefactor constant for the global Gaussian heat-kernel upper bound on the
`d`-dimensional flat torus `UnitAddTorus (Fin d)` with exponent constant `c₁ = 1 / 8`. -/
def torusGaussianConst (d : ℕ) : ℝ :=
  (4 * π) ^ (-(d : ℝ) / 2) * (∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 32)) ^ d

/-- Unfolding lemma for `torusGaussianConst`. -/
theorem torusGaussianConst_def (d : ℕ) :
    torusGaussianConst d =
      (4 * π) ^ (-(d : ℝ) / 2) * (∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 32)) ^ d :=
  (rfl)

private lemma summable_exp_neg_sq_div_32 :
    Summable fun m : ℤ ↦ Real.exp (-(m : ℝ) ^ 2 / 32) := by
  have hle : ∀ k : ℤ, Real.exp (-(k : ℝ) ^ 2 / 32) ≤ Real.exp (-|(k : ℝ)| / 32) := fun k ↦ by
    rw [Real.exp_le_exp]
    have hk : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hkpos : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk0
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by rwa [Nat.cast_natAbs, Int.cast_abs] at hkpos
        nlinarith [abs_nonneg (k : ℝ), sq_abs (k : ℝ)]
    linarith
  have hnat : Summable fun n : ℕ ↦ Real.exp (-(n : ℝ) / 32) := by
    have hgeom : Summable fun n : ℕ ↦ (Real.exp (-1 / 32)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    refine hgeom.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hint : Summable fun k : ℤ ↦ Real.exp (-|(k : ℝ)| / 32) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · simpa using hnat
    · simpa [abs_neg] using hnat
  exact hint.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hle

/-- The Gaussian prefactor `torusGaussianConst d` is strictly positive in every dimension `d`. -/
theorem torusGaussianConst_pos (d : ℕ) : 0 < torusGaussianConst d := by
  rw [torusGaussianConst_def]
  have hsum_pos : 0 < ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 32) :=
    lt_of_lt_of_le (Real.exp_pos _)
      (summable_exp_neg_sq_div_32.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (pow_pos hsum_pos d)

private lemma addCircle_coe_int (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨k, by simp⟩

private lemma riemannianEDist_le_norm_of_add_ofEuclidean {d : ℕ}
    (y : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (Manifold.riemannianEDist (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (y + UnitAddTorus.ofEuclidean d v) y).toReal ≤ ‖v‖ := by
  let I := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)
  let γ : ℝ → UnitAddTorus (Fin d) := fun τ ↦ y + UnitAddTorus.ofEuclidean d (τ • v)
  have hγ_smooth : ContMDiff 𝓘(ℝ) I ∞ γ := by
    have hsmul : ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (fun τ : ℝ ↦ τ • v) := by
      rw [contMDiff_iff_contDiff]
      exact contDiff_id.smul contDiff_const
    have heucl := (UnitAddTorus.contMDiff_ofEuclidean (n := d) ∞).comp hsmul
    rw [contMDiff_pi_iff] at heucl ⊢
    intro i
    exact contMDiff_const.add (heucl i)
  have hγ0 : γ 0 = y := by simp [γ]
  have hγ1 : γ 1 = y + UnitAddTorus.ofEuclidean d v := by simp [γ]
  have hed : Manifold.riemannianEDist I y (y + UnitAddTorus.ofEuclidean d v) ≤
      Manifold.pathELength I γ 0 1 :=
    Manifold.riemannianEDist_le_pathELength (hγ_smooth.of_le (by simp)).contMDiffOn hγ0 hγ1
      zero_le_one
  have hvel : ∀ τ : ℝ, ‖mfderiv 𝓘(ℝ) I γ τ 1‖ = ‖v‖ := fun τ ↦ by
    obtain ⟨y₀, rfl⟩ := UnitAddTorus.surjective_ofEuclidean d y
    have hγ_eq : γ = fun s : ℝ ↦ UnitAddTorus.ofEuclidean d (y₀ + s • v) := funext fun s ↦ by
      simp [γ, UnitAddTorus.ofEuclidean_add]
    have haff : HasDerivAt (fun s : ℝ ↦ y₀ + s • v) v τ := by
      simpa using ((hasDerivAt_id' τ).smul_const v).const_add y₀
    have hcomp :=
      (UnitAddTorus.hasMFDerivAt_ofEuclidean (y₀ + τ • v)).comp τ haff.hasFDerivAt.hasMFDerivAt
    have hmf_eq : mfderiv 𝓘(ℝ) I γ τ =
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp
          (ContinuousLinearMap.toSpanSingleton ℝ v) := by
      rw [hγ_eq]
      exact hcomp.mfderiv
    have hval : (mfderiv 𝓘(ℝ) I γ τ 1 : Fin d → ℝ) = v.ofLp := by
      rw [hmf_eq]
      change (EuclideanSpace.equiv (Fin d) ℝ) ((1 : ℝ) • v) = v.ofLp
      rw [one_smul]
      rfl
    have hsq : ‖mfderiv 𝓘(ℝ) I γ τ 1‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [UnitAddTorus.norm_sq_flatTorus (γ τ) (mfderiv 𝓘(ℝ) I γ τ 1), hval,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (mfderiv 𝓘(ℝ) I γ τ 1), norm_nonneg v]
  have hlen : Manifold.pathELength I γ 0 1 = ENNReal.ofReal ‖v‖ := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hcongr : ∫⁻ τ in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ) I γ τ 1‖ₑ =
        ∫⁻ _τ in Icc (0 : ℝ) 1, ENNReal.ofReal ‖v‖ := by
      refine setLIntegral_congr_fun measurableSet_Icc fun τ _ ↦ ?_
      rw [← ofReal_norm, hvel τ]
    rw [hcongr, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  rw [Manifold.riemannianEDist_comm]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg v) (hed.trans_eq hlen)

private lemma sq_div_two_add_int_sq_div_eight_le {r' : ℝ} (hr' : |r'| ≤ 1 / 2) (k : ℤ) :
    r' ^ 2 / 2 + (k : ℝ) ^ 2 / 8 ≤ (r' + (k : ℝ)) ^ 2 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have hr2 : r' ≤ 1 / 2 := (abs_le.mp hr').2
    nlinarith [sq_nonneg (1 / 2 - r'), sq_nonneg (-(k : ℝ) - 1),
      mul_nonneg (by linarith : 0 ≤ 1 / 2 - r') (by linarith : 0 ≤ -(k : ℝ) - 1)]
  · simp
    nlinarith [sq_nonneg r']
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hr1 : -(1 / 2) ≤ r' := (abs_le.mp hr').1
    nlinarith [sq_nonneg (r' + 1 / 2), sq_nonneg ((k : ℝ) - 1),
      mul_nonneg (by linarith : 0 ≤ r' + 1 / 2) (by linarith : 0 ≤ (k : ℝ) - 1)]

private lemma summable_prod_fin_int {g : ℤ → ℝ} (hg_nn : ∀ k, 0 ≤ g k) (hg : Summable g) :
    ∀ d : ℕ, Summable (fun m : Fin d → ℤ ↦ ∏ i : Fin d, g (m i)) ∧
      (∑' m : Fin d → ℤ, ∏ i : Fin d, g (m i)) = (∑' k : ℤ, g k) ^ d
  | 0 => by
    have hfun : (fun m : Fin 0 → ℤ ↦ ∏ i : Fin 0, g (m i)) = fun _ ↦ (1 : ℝ) := by
      ext m; simp
    rw [hfun]
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]
    simp
  | d + 1 => by
    obtain ⟨ih_sum, ih_eq⟩ := summable_prod_fin_int hg_nn hg d
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun m ↦ (m 0, Fin.tail m)
        left_inv := fun ⟨a, m⟩ ↦ by simp
        right_inv := fun m ↦ Fin.cons_self_tail m }
    have hcomp : (fun p : ℤ × (Fin d → ℤ) ↦ ∏ i : Fin (d + 1), g (e p i)) =
        fun p ↦ g p.1 * ∏ i : Fin d, g (p.2 i) := by
      ext ⟨a, m⟩
      simp [e, Fin.prod_univ_succ]
    have hprod_sum : Summable (fun p : ℤ × (Fin d → ℤ) ↦ g p.1 * ∏ i : Fin d, g (p.2 i)) :=
      Summable.mul_of_nonneg hg ih_sum hg_nn (fun m ↦ Finset.prod_nonneg fun _ _ ↦ hg_nn _)
    have hsum_succ : Summable (fun m : Fin (d + 1) → ℤ ↦ ∏ i : Fin (d + 1), g (m i)) := by
      rw [← e.summable_iff]
      change Summable (fun p : ℤ × (Fin d → ℤ) ↦ ∏ i : Fin (d + 1), g (e p i))
      rwa [hcomp]
    refine ⟨hsum_succ, ?_⟩
    rw [← e.tsum_eq]
    change (∑' p : ℤ × (Fin d → ℤ), ∏ i : Fin (d + 1), g (e p i)) = _
    rw [hcomp, ← hg.tsum_mul_tsum ih_sum hprod_sum, ih_eq, pow_succ']

/-- For every dimension `d : ℕ`, `torusKernel d` satisfies the global Gaussian upper bound
`IsGaussianHeatKernelBounded` with exponent constant `1 / 8` and prefactor
`torusGaussianConst d`. -/
theorem torusKernel_isGaussianHeatKernelBounded (d : ℕ) :
    IsGaussianHeatKernelBounded (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (torusKernel d) (1 / 8 : ℝ) (torusGaussianConst d) := by
  let I := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)
  rw [isGaussianHeatKernelBounded_iff]
  refine ⟨by norm_num, torusGaussianConst_pos d, fun t ht x y ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ 1 := ht.2
  let r : Fin d → ℝ := fun i ↦ (QuotientAddGroup.mk_surjective ((x - y) i)).choose
  have hr : ∀ i : Fin d, ((r i : ℝ) : UnitAddCircle) = (x - y) i := fun i ↦
    (QuotientAddGroup.mk_surjective ((x - y) i)).choose_spec
  let r' : Fin d → ℝ := fun i ↦ r i - round (r i)
  have hr'_le : ∀ i : Fin d, |r' i| ≤ 1 / 2 := fun i ↦ abs_sub_round (r i)
  let v : EuclideanSpace ℝ (Fin d) := toLp 2 r'
  have hv_proj : UnitAddTorus.ofEuclidean d v = x - y := by
    ext i
    simp only [UnitAddTorus.ofEuclidean_apply, v, r', QuotientAddGroup.mk_sub,
      addCircle_coe_int, sub_zero, hr]
  have hx_eq : x = y + UnitAddTorus.ofEuclidean d v := by
    rw [hv_proj, add_sub_cancel]
  have hed : (Manifold.riemannianEDist I x y).toReal ≤ ‖v‖ := by
    rw [hx_eq]
    exact riemannianEDist_le_norm_of_add_ofEuclidean y v
  have hed_sq : (Manifold.riemannianEDist I x y).toReal ^ 2 ≤ ‖v‖ ^ 2 := by
    have hed_nn : 0 ≤ (Manifold.riemannianEDist I x y).toReal := ENNReal.toReal_nonneg
    nlinarith [norm_nonneg v]
  rw [torusKernel_def, ← hv_proj, UnitAddTorus.ofEuclidean_def, UnitAddTorus.torusHeatKernel_coe]
  let g32 : ℤ → ℝ := fun k ↦ Real.exp (-(k : ℝ) ^ 2 / 32)
  obtain ⟨hprod_sum, hprod_tsum⟩ :=
    summable_prod_fin_int (g := g32) (fun _ ↦ (Real.exp_pos _).le) summable_exp_neg_sq_div_32 d
  let pref : ℝ := (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (8 * t))
  have hpref_nn : 0 ≤ pref :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hterm_le : ∀ m : Fin d → ℤ,
      TauCeti.heatKernel t (v + toLp 2 (fun i ↦ (m i : ℝ))) ≤
        pref * ∏ i : Fin d, g32 (m i) := fun m ↦ by
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
    simp only [pref, g32, mul_assoc, ← Real.exp_sum, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by positivity) _)
    have hnorm_add : ‖v + toLp 2 (fun i ↦ (m i : ℝ))‖ ^ 2 =
        ∑ i : Fin d, (r' i + (m i : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v, Real.norm_eq_abs, sq_abs]
    have hnorm_v : ‖v‖ ^ 2 = ∑ i : Fin d, (r' i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v, Real.norm_eq_abs, sq_abs]
    have hsum_le : ‖v‖ ^ 2 / 2 + (∑ i : Fin d, (m i : ℝ) ^ 2) / 8 ≤
        ‖v + toLp 2 (fun i ↦ (m i : ℝ))‖ ^ 2 := by
      rw [hnorm_v, hnorm_add, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ sq_div_two_add_int_sq_div_eight_le (hr'_le i) (m i)
    have h32 : (∑ i : Fin d, (m i : ℝ) ^ 2) / 32 ≤
        (∑ i : Fin d, (m i : ℝ) ^ 2) / (32 * t) := by
      refine div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity) (by linarith)
    have hdiv : ‖v‖ ^ 2 / (8 * t) + ∑ i : Fin d, (m i : ℝ) ^ 2 / 32 ≤
        ‖v + toLp 2 (fun i ↦ (m i : ℝ))‖ ^ 2 / (4 * t) := by
      have hsum_neg : (∑ i : Fin d, (m i : ℝ) ^ 2 / 32) = (∑ i : Fin d, (m i : ℝ) ^ 2) / 32 :=
        (Finset.sum_div _ _ _).symm
      rw [hsum_neg]
      calc ‖v‖ ^ 2 / (8 * t) + (∑ i : Fin d, (m i : ℝ) ^ 2) / 32
          ≤ ‖v‖ ^ 2 / (8 * t) + (∑ i : Fin d, (m i : ℝ) ^ 2) / (32 * t) := by linarith
        _ = (‖v‖ ^ 2 / 2 + (∑ i : Fin d, (m i : ℝ) ^ 2) / 8) / (4 * t) := by
            field_simp [ht_pos.ne']
            ring
        _ ≤ ‖v + toLp 2 (fun i ↦ (m i : ℝ))‖ ^ 2 / (4 * t) :=
            div_le_div_of_nonneg_right hsum_le (by positivity)
    simp_rw [neg_div]
    rw [Finset.sum_neg_distrib]
    linarith
  have hhk_sum : Summable (fun m : Fin d → ℤ ↦
      TauCeti.heatKernel t (v + toLp 2 (fun i ↦ (m i : ℝ)))) :=
    Summable.of_nonneg_of_le (fun _ ↦ (TauCeti.heatKernel_pos ht_pos _).le) hterm_le
      (hprod_sum.mul_left pref)
  have htsum_le : (∑' m : Fin d → ℤ, TauCeti.heatKernel t (v + toLp 2 (fun i ↦ (m i : ℝ)))) ≤
      pref * (∑' k : ℤ, g32 k) ^ d := by
    calc (∑' m : Fin d → ℤ, TauCeti.heatKernel t (v + toLp 2 (fun i ↦ (m i : ℝ))))
        ≤ ∑' m : Fin d → ℤ, pref * ∏ i : Fin d, g32 (m i) :=
          hhk_sum.tsum_le_tsum hterm_le (hprod_sum.mul_left pref)
      _ = pref * ∑' m : Fin d → ℤ, ∏ i : Fin d, g32 (m i) := tsum_mul_left
      _ = pref * (∑' k : ℤ, g32 k) ^ d := by rw [hprod_tsum]
  have hd_fin : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  rw [hd_fin]
  have hrpow : (4 * π * t) ^ (-(d : ℝ) / 2) = (4 * π) ^ (-(d : ℝ) / 2) / t ^ ((d : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) ht_pos.le, neg_div, Real.rpow_neg ht_pos.le,
      ← div_eq_mul_inv]
  have hexp_ed : Real.exp (-‖v‖ ^ 2 / (8 * t)) ≤
      Real.exp (-(1 / 8 : ℝ) * (Manifold.riemannianEDist I x y).toReal ^ 2 / t) := by
    rw [Real.exp_le_exp]
    have h1 : -‖v‖ ^ 2 / (8 * t) = -(1 / 8 : ℝ) * ‖v‖ ^ 2 / t := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) ht_pos.le
  calc (∑' m : Fin d → ℤ, TauCeti.heatKernel t (v + toLp 2 (fun i ↦ (m i : ℝ))))
      ≤ pref * (∑' k : ℤ, g32 k) ^ d := htsum_le
    _ = torusGaussianConst d / t ^ ((d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (8 * t)) := by
        simp only [pref, torusGaussianConst_def, g32, hrpow]
        ring
    _ ≤ torusGaussianConst d / t ^ ((d : ℝ) / 2) *
          Real.exp (-(1 / 8 : ℝ) * (Manifold.riemannianEDist I x y).toReal ^ 2 / t) := by
        refine mul_le_mul_of_nonneg_left hexp_ed ?_
        exact div_nonneg (torusGaussianConst_pos d).le (Real.rpow_nonneg ht_pos.le _)

/-! ### 3. General Fourier cosine eigenmode formulas -/

private def waveVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 (fun i ↦ 2 * π * (k i : ℝ))

private lemma mFourier_re_comp_ofEuclidean (d : ℕ) (k : Fin d → ℤ) :
    (fun w : UnitAddTorus (Fin d) ↦ (UnitAddTorus.mFourier k w).re) ∘
        UnitAddTorus.ofEuclidean d =
      Real.cos ∘ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (waveVec k)) := by
  ext x
  simp only [Function.comp_apply, UnitAddTorus.ofEuclidean_def,
    TauCeti.UnitAddTorus.mFourier_coe_apply, InnerProductSpace.toDual_apply_apply]
  have harg : (2 * ↑π * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x.ofLp i : ℂ)) =
      ((inner ℝ (waveVec k) x : ℝ) : ℂ) * Complex.I := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [waveVec, ofLp_toLp, dotProduct, star_trivial]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [harg, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Every real Fourier cosine mode `z ↦ (UnitAddTorus.mFourier k z).re` is smooth (`C^∞`) on
`UnitAddTorus (Fin d)`. -/
theorem contMDiff_mFourier_re (d : ℕ) (k : Fin d → ℤ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : UnitAddTorus (Fin d) ↦ (UnitAddTorus.mFourier k z).re) := by
  rw [UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean, mFourier_re_comp_ofEuclidean]
  exact Real.contDiff_cos.comp
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (waveVec k)).contDiff

/-- Every real Fourier cosine mode `z ↦ (UnitAddTorus.mFourier k z).re` is an eigenfunction of
`posLaplaceBeltrami` on `UnitAddTorus (Fin d)` with eigenvalue `4 * π ^ 2 * ∑ i, (k i : ℝ) ^ 2`. -/
theorem posLaplaceBeltrami_mFourier_re (d : ℕ) (k : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    posLaplaceBeltrami (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (fun w ↦ (UnitAddTorus.mFourier k w).re) z =
      (4 * π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * (UnitAddTorus.mFourier k z).re := by
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean d z
  let u : UnitAddTorus (Fin d) → ℝ := fun w ↦ (UnitAddTorus.mFourier k w).re
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (waveVec k)
  rw [posLaplaceBeltrami_def,
    UnitAddTorus.laplaceBeltrami_ofEuclidean
      ((contMDiff_mFourier_re d k).of_le (by simp)).contMDiffAt,
    mFourier_re_comp_ofEuclidean]
  change -Δ (Real.cos ∘ L) x = (4 * π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * u (ofEuclidean d x)
  have hlap := ContDiffAt.laplacian_comp (F := Real.cos) (q := L) (x := x)
    (Real.contDiff_cos.contDiffAt.of_le le_top) (L.contDiff.contDiffAt.of_le le_top)
  have hgrad : ∇ (⇑L) x = waveVec k :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
      ((toDual_gradient (f := ⇑L) (x := x)).trans L.fderiv)
  have hlapL : Δ (⇑L) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    have hf1 : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [hf1, fderiv_const_apply, map_zero]
  have hd2 : deriv (deriv Real.cos) (L x) = -Real.cos (L x) := by
    rw [Real.deriv_cos']
    exact ((Real.hasDerivAt_sin (L x)).neg).deriv
  have hnorm_wv : ‖waveVec k‖ ^ 2 = 4 * π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [waveVec, ofLp_toLp, Real.norm_eq_abs, sq_abs]
    ring
  have hux : u (UnitAddTorus.ofEuclidean d x) = Real.cos (L x) :=
    congrFun (mFourier_re_comp_ofEuclidean d k) x
  rw [hlap, hgrad, hlapL, hd2, hnorm_wv, hux]
  ring

/-- The heat semigroup `heatOp` with `torusKernel d` multiplies every real Fourier cosine mode
`(UnitAddTorus.mFourier k ·).re` by `exp(-(4 * π ^ 2 * ∑ i, (k i : ℝ) ^ 2) * t)`. -/
theorem heatOp_torusKernel_mFourier_re {d : ℕ} {t : ℝ} (ht : 0 < t) (k : Fin d → ℤ)
    (z : UnitAddTorus (Fin d)) :
    heatOp (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (torusKernel d) t
        (fun w ↦ (UnitAddTorus.mFourier k w).re) z =
      Real.exp (-(4 * π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) * t) *
        (UnitAddTorus.mFourier k z).re := by
  rw [heatOp_def, UnitAddTorus.riemannianVolume_flatMetric_eq_volume]
  simp_rw [torusKernel_def]
  have hsub := integral_sub_left_eq_self
    (fun u : UnitAddTorus (Fin d) ↦
      UnitAddTorus.torusHeatKernel d t u * (UnitAddTorus.mFourier k (z - u)).re)
    (volume : Measure (UnitAddTorus (Fin d))) z
  simp only [sub_sub_cancel] at hsub
  rw [hsub]
  have hm_neg : ∀ u : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier k (-u) = UnitAddTorus.mFourier (-k) u := fun u ↦ by
    obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean d u
    rw [← UnitAddTorus.ofEuclidean_neg]
    simp_rw [UnitAddTorus.ofEuclidean_def, TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 1
    simp only [PiLp.neg_apply, Pi.neg_apply, Int.cast_neg, Complex.ofReal_neg]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpt : ∀ u : UnitAddTorus (Fin d),
      UnitAddTorus.torusHeatKernel d t u * (UnitAddTorus.mFourier k (z - u)).re =
        (UnitAddTorus.mFourier k z *
          (UnitAddTorus.mFourier (-k) u • (UnitAddTorus.torusHeatKernel d t u : ℂ))).re :=
    fun u ↦ by
      rw [sub_eq_add_neg, UnitAddTorus.mFourier_apply_add, hm_neg, smul_eq_mul]
      have hcomm : UnitAddTorus.mFourier k z *
          (UnitAddTorus.mFourier (-k) u * (UnitAddTorus.torusHeatKernel d t u : ℂ)) =
          (UnitAddTorus.torusHeatKernel d t u : ℂ) *
            (UnitAddTorus.mFourier k z * UnitAddTorus.mFourier (-k) u) := by ring
      rw [hcomm, Complex.re_ofReal_mul]
  simp_rw [hpt]
  let F : UnitAddTorus (Fin d) → ℂ := fun u ↦
    UnitAddTorus.mFourier k z *
      (UnitAddTorus.mFourier (-k) u • (UnitAddTorus.torusHeatKernel d t u : ℂ))
  have hF_cont : Continuous F :=
    continuous_const.mul ((UnitAddTorus.mFourier (-k)).continuous.smul
      (Complex.continuous_ofReal.comp (UnitAddTorus.continuous_torusHeatKernel ht)))
  have hF_int : Integrable F :=
    hF_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre : ∫ u : UnitAddTorus (Fin d), (F u).re = (∫ u : UnitAddTorus (Fin d), F u).re :=
    (Complex.reCLM.integral_comp_comm hF_int : _)
  change ∫ u : UnitAddTorus (Fin d), (F u).re = _
  rw [hre]
  simp only [F, integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    UnitAddTorus.mFourierCoeff_torusHeatKernel ht k]
  rw [mul_comm (UnitAddTorus.mFourier k z), Complex.re_ofReal_mul]
  congr 2
  ring

end Papers.arxiv_2504_03427
