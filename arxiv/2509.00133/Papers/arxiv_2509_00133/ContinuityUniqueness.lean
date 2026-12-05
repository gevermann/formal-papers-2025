module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwon Kim, Dongseok Lee, "Latent-Space
   Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
   Quantization and STE Limits", arXiv:2509.00133, https://arxiv.org/abs/2509.00133. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00133.MeanFieldLimit
public import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
public import TauCeti.Analysis.ODE.Gronwall
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Velocity Regularity, Global ODE Flows, and Dobrushin `W₁` Stability

This module formalizes Assumption A.1 (`ass:velocity-reg`, `main.tex:1064-1075`) and the
Dobrushin `W₁` stability and coupled continuity-equation uniqueness argument from Appendix A.4
(`thm:mf`, `main.tex:1159-1172`) of Dongwon Kim and Dongseok Lee, *Latent-Space Mean-Field Theory
for Deep BitNet-like Training: Constrained Gradient Flows with Smooth Quantization and STE Limits*
(`arXiv:2509.00133v1`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Function Metric
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_00133

/-! ### Assumption A.1: Velocity field regularity and uniform bound -/

/-- Assumption A.1 (`ass:velocity-reg`, `main.tex:1064-1075`): uniform `W₁`-Lipschitz dependence
on probability measures supported in `{w | vecMaxNorm w ≤ Mstar}` and spatial `Lv`-Lipschitz
regularity on that box. -/
structure VelocityFieldRegularity {L : ℕ} {m : Fin L → ℕ} (Mstar Lv : ℝ)
    (V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))) : Prop where
  /-- The box radius `Mstar` is nonnegative. -/
  Mstar_nonneg : 0 ≤ Mstar
  /-- The Lipschitz constant `Lv` is nonnegative. -/
  Lv_nonneg : 0 ≤ Lv
  /-- Lipschitz dependence on the tuple of layer probability measures in `W₁`. -/
  lipschitz_measure :
    ∀ (ℓ : Fin L) (μ ν : ∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j))))
      (w : EuclideanSpace ℝ (Fin (m ℓ))),
      (∀ j, (μ j : Measure (EuclideanSpace ℝ (Fin (m j)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0) →
      (∀ j, (ν j : Measure (EuclideanSpace ℝ (Fin (m j)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0) →
      vecMaxNorm w ≤ Mstar →
      ‖V ℓ μ w - V ℓ ν w‖ ≤
        Lv * ∑ j : Fin L,
          (TauCeti.wassersteinEDist 1
            (μ j : Measure (EuclideanSpace ℝ (Fin (m j))))
            (ν j : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal
  /-- Spatial `Lv`-Lipschitz regularity on `{w | vecMaxNorm w ≤ Mstar}`. -/
  lipschitz_space :
    ∀ (ℓ : Fin L) (μ : ∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j))))
      (w w' : EuclideanSpace ℝ (Fin (m ℓ))),
      (∀ j, (μ j : Measure (EuclideanSpace ℝ (Fin (m j)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0) →
      vecMaxNorm w ≤ Mstar → vecMaxNorm w' ≤ Mstar →
      ‖V ℓ μ w - V ℓ μ w'‖ ≤ Lv * ‖w - w'‖

private lemma wassersteinEDist_one_dirac_zero_le {m : ℕ} {Mstar : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ]
    (hsupp : μ {w | vecMaxNorm w ≤ Mstar}ᶜ = 0) :
    TauCeti.wassersteinEDist 1 μ (Measure.dirac 0) ≤ ENNReal.ofReal (√(m : ℝ) * Mstar) := by
  let π := μ.prod (Measure.dirac (0 : EuclideanSpace ℝ (Fin m)))
  have hπ : TauCeti.IsCoupling π μ (Measure.dirac 0) := ⟨Measure.fst_prod, Measure.snd_prod⟩
  have h1 : ∀ᵐ z ∂π, vecMaxNorm z.1 ≤ Mstar :=
    Measure.quasiMeasurePreserving_fst.ae (ae_iff.2 hsupp)
  have h2 : ∀ᵐ z ∂π, z.2 = 0 := Measure.quasiMeasurePreserving_snd.ae
    ((ae_dirac_iff (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin m)))).2 rfl)
  have hae : ∀ᵐ z ∂π, ‖edist z.1 z.2‖ₑ ≤ ‖ENNReal.ofReal (√(m : ℝ) * Mstar)‖ₑ :=
    (h1.and h2).mono fun z ⟨hx, hy⟩ ↦ by
      simpa [hy, edist_dist, dist_zero_right] using ENNReal.ofReal_le_ofReal
        ((norm_le_sqrt_mul_vecMaxNorm z.1).trans
          (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)))
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine (TauCeti.wassersteinEDist_le hπ 1).trans ((eLpNorm_mono_eNorm_ae
    (continuous_edist.comp_aestronglyMeasurable₂ continuous_fst.aestronglyMeasurable
      continuous_snd.aestronglyMeasurable) (g := fun _ ↦ ENNReal.ofReal (√(m : ℝ) * Mstar))
    hae).trans ?_)
  rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero π)]; simp

/-- Uniform velocity bound on `{w | vecMaxNorm w ≤ Mstar}` deduced directly from
`VelocityFieldRegularity`. -/
theorem norm_velocity_le_of_velocityFieldRegularity {L : ℕ} {m : Fin L → ℕ} {Mstar Lv : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V) :
    ∃ Mv ≥ 0, ∀ (ℓ : Fin L)
      (μ : ∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j))))
      (w : EuclideanSpace ℝ (Fin (m ℓ))),
      (∀ j, (μ j : Measure (EuclideanSpace ℝ (Fin (m j)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0) →
      vecMaxNorm w ≤ Mstar → ‖V ℓ μ w‖ ≤ Mv := by
  let δ₀ : ∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j))) :=
    fun j ↦ ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  have h0w : ∀ j, vecMaxNorm (0 : EuclideanSpace ℝ (Fin (m j))) ≤ Mstar :=
    fun j ↦ by simpa [vecMaxNorm_def] using hV.Mstar_nonneg
  have hδ₀_supp : ∀ j,
      (δ₀ j : Measure (EuclideanSpace ℝ (Fin (m j)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0 :=
    fun j ↦ by simp [δ₀, Measure.dirac_apply, h0w j]
  let S : ℝ := ∑ j : Fin L, √(m j : ℝ) * Mstar
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) hV.Mstar_nonneg
  have hLvS : 0 ≤ Lv * S := mul_nonneg hV.Lv_nonneg hS
  have hbase_nonneg : 0 ≤ ∑ k : Fin L, ‖V k δ₀ 0‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨(∑ ℓ : Fin L, ‖V ℓ δ₀ 0‖) + Lv * S + Lv * S, by linarith, fun ℓ μ w hμ hw ↦ ?_⟩
  have htri : ‖V ℓ μ w‖ ≤ ‖V ℓ μ w - V ℓ δ₀ w‖ + ‖V ℓ δ₀ w - V ℓ δ₀ 0‖ + ‖V ℓ δ₀ 0‖ := by
    have h1 := norm_add_le (V ℓ μ w - V ℓ δ₀ w) (V ℓ δ₀ w - V ℓ δ₀ 0)
    have h2 := norm_add_le ((V ℓ μ w - V ℓ δ₀ w) + (V ℓ δ₀ w - V ℓ δ₀ 0)) (V ℓ δ₀ 0)
    have heq : (V ℓ μ w - V ℓ δ₀ w) + (V ℓ δ₀ w - V ℓ δ₀ 0) + V ℓ δ₀ 0 = V ℓ μ w := by abel
    linarith [heq ▸ h2]
  have hmeas : ‖V ℓ μ w - V ℓ δ₀ w‖ ≤ Lv * S := by
    refine (hV.lipschitz_measure ℓ μ δ₀ w hμ hδ₀_supp hw).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hV.Lv_nonneg)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (wassersteinEDist_one_dirac_zero_le
      (μ j : Measure (EuclideanSpace ℝ (Fin (m j)))) (hμ j))).trans
      (ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) hV.Mstar_nonneg)).le
  have hspace : ‖V ℓ δ₀ w - V ℓ δ₀ 0‖ ≤ Lv * S := by
    refine (hV.lipschitz_space ℓ δ₀ w 0 hδ₀_supp hw (h0w ℓ)).trans
      (mul_le_mul_of_nonneg_left ?_ hV.Lv_nonneg)
    rw [sub_zero]
    exact ((norm_le_sqrt_mul_vecMaxNorm w).trans
      (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _))).trans
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Real.sqrt_nonneg (m j : ℝ)) hV.Mstar_nonneg)
        (Finset.mem_univ ℓ))
  have hbase : ‖V ℓ δ₀ 0‖ ≤ ∑ k : Fin L, ‖V k δ₀ 0‖ :=
    Finset.single_le_sum (fun k _ ↦ norm_nonneg (V k δ₀ 0)) (Finset.mem_univ ℓ)
  linarith

/-! ### Spatial box clamping and time interval clamping -/

/-- Coordinatewise clamping of a vector in `EuclideanSpace ℝ (Fin m)` onto `[-Mstar, Mstar]^m`. -/
def clampBox (m : ℕ) (Mstar : ℝ) (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ min Mstar (max (-Mstar) (w j))

theorem clampBox_def (m : ℕ) (Mstar : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    clampBox m Mstar w = WithLp.toLp 2 fun j ↦ min Mstar (max (-Mstar) (w j)) := by
  unfold clampBox; rfl

@[simp]
theorem clampBox_apply (m : ℕ) (Mstar : ℝ) (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    clampBox m Mstar w j = min Mstar (max (-Mstar) (w j)) := by rw [clampBox_def]

private lemma abs_clamp_sub_le (a b x y : ℝ) : |min b (max a x) - min b (max a y)| ≤ |x - y| := by
  have hmin : ∀ c u v : ℝ, |min c u - min c v| ≤ |u - v| := fun c u v ↦ by
    rw [abs_le]; rcases le_total c u with hcu | hcu <;> rcases le_total c v with hcv | hcv <;>
      simp only [min_eq_left, min_eq_right, hcu, hcv] <;> constructor <;>
      linarith [neg_le_abs (u - v), le_abs_self (u - v)]
  have hmax : ∀ c u v : ℝ, |max c u - max c v| ≤ |u - v| := fun c u v ↦ by
    rw [abs_le]; rcases le_total c u with hcu | hcu <;> rcases le_total c v with hcv | hcv <;>
      simp only [max_eq_left, max_eq_right, hcu, hcv] <;> constructor <;>
      linarith [neg_le_abs (u - v), le_abs_self (u - v)]
  exact (hmin b _ _).trans (hmax a x y)

/-- Spatial box clamping `clampBox m Mstar` is `1`-Lipschitz. -/
theorem lipschitzWith_one_clampBox (m : ℕ) (Mstar : ℝ) : LipschitzWith 1 (clampBox m Mstar) := by
  refine LipschitzWith.of_dist_le_mul fun w w' ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [PiLp.sub_apply, clampBox_apply, ← sq_abs (w j - w' j),
    ← sq_abs (min Mstar (max (-Mstar) (w j)) - min Mstar (max (-Mstar) (w' j)))]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le _ _ _ _) 2

/-- For `0 ≤ Mstar`, every clamped vector satisfies `vecMaxNorm (clampBox m Mstar w) ≤ Mstar`. -/
theorem vecMaxNorm_clampBox_le {m : ℕ} {Mstar : ℝ} (hM : 0 ≤ Mstar)
    (w : EuclideanSpace ℝ (Fin m)) : vecMaxNorm (clampBox m Mstar w) ≤ Mstar := by
  rw [vecMaxNorm_le_iff hM]; intro j; rw [clampBox_apply, abs_le]
  exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

/-- On `{w | vecMaxNorm w ≤ Mstar}`, `clampBox m Mstar` acts as the identity. -/
theorem clampBox_eq_self {m : ℕ} {Mstar : ℝ} {w : EuclideanSpace ℝ (Fin m)}
    (hw : vecMaxNorm w ≤ Mstar) : clampBox m Mstar w = w := by
  ext j; have hj := abs_le.1 ((abs_apply_le_vecMaxNorm w j).trans hw)
  simp [clampBox_apply, max_eq_right hj.1, min_eq_right hj.2]

/-- Temporal clamping onto `[0, T]`. -/
def clampTime (T t : ℝ) : ℝ := min T (max 0 t)

theorem clampTime_def (T t : ℝ) : clampTime T t = min T (max 0 t) := by unfold clampTime; rfl

/-- Temporal clamping `clampTime T` is `1`-Lipschitz. -/
theorem lipschitzWith_one_clampTime (T : ℝ) : LipschitzWith 1 (clampTime T) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, clampTime_def, clampTime_def]
    exact abs_clamp_sub_le _ _ _ _

/-- For `0 ≤ T`, `clampTime T t` lies in `Icc 0 T`. -/
theorem clampTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampTime T t ∈ Icc 0 T := by
  rw [clampTime_def]; exact ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩

/-- For `t ∈ Icc 0 T`, `clampTime T t = t`. -/
theorem clampTime_eq_self {T t : ℝ} (ht : t ∈ Icc 0 T) : clampTime T t = t := by
  simp [clampTime_def, max_eq_right ht.1, min_eq_right ht.2]

/-! ### Global ODE flow for bounded jointly continuous Lipschitz vector fields -/

/-- Global ODE flow for a uniformly bounded, jointly continuous, uniformly spatially `L`-Lipschitz
vector field `v : ℝ → E → E` on a Banach space `E`. -/
theorem exists_globalFlow_of_bounded_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : ℝ → E → E} {L : ℝ≥0} {M : ℝ}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∀ t x, ‖v t x‖ ≤ M) :
    ∃ Φ : ℝ → ℝ → E → E,
      (∀ s x, Φ s s x = x) ∧ (∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ) := by
  let M₀ : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hM₀ : ∀ t x, ‖v t x‖ ≤ (M₀ : ℝ) := fun t x ↦ (hv_bound t x).trans (le_max_left M 0)
  have hPL : ∀ (s : ℝ) (x : E) (N : ℕ), ∃ α : ℝ → E, α s = x ∧
      ∀ t ∈ Icc (s - ((N : ℝ) + 1)) (s + ((N : ℝ) + 1)),
        HasDerivWithinAt α (v t (α t)) (Icc (s - ((N : ℝ) + 1)) (s + ((N : ℝ) + 1))) t := by
    intro s x N; have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let t₀ : Icc (s - ((N : ℝ) + 1)) (s + ((N : ℝ) + 1)) := ⟨s, by linarith, by linarith⟩
    have hpl : IsPicardLindelof v t₀ x (M₀ * ((N : ℝ≥0) + 1) + 1) 0 M₀ L :=
      { lipschitzOnWith := fun t _ ↦ (hv_lip t).lipschitzOnWith
        continuousOn := fun y _ ↦
          (hv_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
        norm_le := fun t _ y _ ↦ hM₀ t y
        mul_max_le := by
          have hmax : max (s + ((N : ℝ) + 1) - t₀) (t₀ - (s - ((N : ℝ) + 1))) = (N : ℝ) + 1 := by
            simp [t₀]
          rw [hmax]; simp only [NNReal.coe_zero, sub_zero, NNReal.coe_add, NNReal.coe_mul,
            NNReal.coe_natCast, NNReal.coe_one]; linarith }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα_init hα_deriv using hPL
  have hα_derivAt : ∀ (s : ℝ) (x : E) (N : ℕ) {t : ℝ},
      t ∈ Ioo (s - ((N : ℝ) + 1)) (s + ((N : ℝ) + 1)) →
      HasDerivAt (α s x N) (v t (α s x N t)) t := fun s x N t ht ↦
    (hα_deriv s x N t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hagree : ∀ (s : ℝ) (x : E) {N₁ N₂ : ℕ}, N₁ ≤ N₂ →
      EqOn (α s x N₁) (α s x N₂) (Ioo (s - ((N₁ : ℝ) + 1)) (s + ((N₁ : ℝ) + 1))) :=
    fun s x {N₁ N₂} hle ↦
    let hN1pos : (0 : ℝ) < (N₁ : ℝ) + 1 := by positivity
    let hleR : (N₁ : ℝ) ≤ N₂ := Nat.cast_le.mpr hle
    ODE_solution_unique_of_mem_Ioo (K := L) (s := fun _ ↦ univ)
      (fun t _ ↦ (hv_lip t).lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun t ht ↦ ⟨hα_derivAt s x N₁ ht, trivial⟩)
      (fun t ht ↦ ⟨hα_derivAt s x N₂ ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩)
      ((hα_init s x N₁).trans (hα_init s x N₂).symm)
  let Φ : ℝ → ℝ → E → E := fun s r x ↦ α s x (Nat.ceil |r - s|) r
  refine ⟨Φ, fun s x ↦ by simp [Φ, hα_init], fun s x τ ↦ ?_⟩
  let N := Nat.ceil |τ - s|; have hceil := abs_le.1 (Nat.le_ceil |τ - s|)
  have hτ : τ ∈ Ioo (s - ((N : ℝ) + 1)) (s + ((N : ℝ) + 1)) := ⟨by linarith, by linarith⟩
  have hev : (fun r ↦ Φ s r x) =ᶠ[𝓝 τ] α s x N := by
    refine Filter.eventuallyEq_iff_exists_mem.2
      ⟨Ioo (s - ((N : ℝ) + 1)) (s + ((N : ℝ) + 1)), isOpen_Ioo.mem_nhds hτ, fun r hr ↦ ?_⟩
    let K := Nat.ceil |r - s|; have hceilK := abs_le.1 (Nat.le_ceil |r - s|)
    have hrK : r ∈ Ioo (s - ((K : ℝ) + 1)) (s + ((K : ℝ) + 1)) := ⟨by linarith, by linarith⟩
    exact (hagree s x (le_max_right N K) hrK).trans (hagree s x (le_max_left N K) hr).symm
  simpa only [hev.eq_of_nhds] using (hα_derivAt s x N hτ).congr_of_eventuallyEq hev

/-! ### Flow regularity, Benamou–Brenier Lipschitz bound, and Dobrushin `W₁` stability -/

private lemma dist_flow_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ≥0} {v : ℝ → E → E} (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    (s t : ℝ) (x y : E) : dist (Φ s t x) (Φ s t y) ≤ dist x y * Real.exp (L * |t - s|) := by
  rcases le_total s t with hst | hts
  · simpa [abs_of_nonneg (sub_nonneg.2 hst)] using dist_le_of_trajectories_ODE (v := v)
      (K := L) (a := s) (b := t) (f := fun τ ↦ Φ s τ x) (g := fun τ ↦ Φ s τ y) (δ := dist x y)
      hv_lip (continuous_iff_continuousAt.2 fun τ ↦ (hΦ_deriv s x τ).continuousAt).continuousOn
      (fun τ _ ↦ (hΦ_deriv s x τ).hasDerivWithinAt)
      (continuous_iff_continuousAt.2 fun τ ↦ (hΦ_deriv s y τ).continuousAt).continuousOn
      (fun τ _ ↦ (hΦ_deriv s y τ).hasDerivWithinAt) (by simp [hΦ_id]) t ⟨hst, le_rfl⟩
  · let w : ℝ → E → E := fun τ z ↦ -v (s - τ) z
    have hrev (z : E) (τ : ℝ) : HasDerivAt (fun r ↦ Φ s (s - r) z) (w τ (Φ s (s - τ) z)) τ := by
      simpa [w, Function.comp_def] using
        (hΦ_deriv s z (s - τ)).scomp τ ((hasDerivAt_const τ s).sub (hasDerivAt_id τ))
    have hd := dist_le_of_trajectories_ODE (v := w) (K := L) (a := 0) (b := s - t)
      (f := fun r ↦ Φ s (s - r) x) (g := fun r ↦ Φ s (s - r) y) (δ := dist x y)
      (fun τ ↦ (hv_lip (s - τ)).neg)
      (continuous_iff_continuousAt.2 fun r ↦ (hrev x r).continuousAt).continuousOn
      (fun r _ ↦ (hrev x r).hasDerivWithinAt)
      (continuous_iff_continuousAt.2 fun r ↦ (hrev y r).continuousAt).continuousOn
      (fun r _ ↦ (hrev y r).hasDerivWithinAt) (by simp [hΦ_id]) (s - t) ⟨sub_nonneg.2 hts, le_rfl⟩
    simpa [abs_of_nonpos (sub_nonpos.2 hts), neg_sub] using hd

private lemma continuous_flow_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ≥0} {v : ℝ → E → E} (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ) (s : ℝ) :
    Continuous fun p : ℝ × E ↦ Φ s p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨r, y⟩ ↦ ?_
  have hc : Continuous fun p : ℝ × E ↦ dist y p.2 * Real.exp (L * |p.1 - s|) := by fun_prop
  exact ((continuous_iff_continuousAt.2 fun r' ↦ (hΦ_deriv s y r').continuousAt).continuousAt.comp
    continuous_fst.continuousAt).congr_dist (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun p ↦ dist_flow_le_of_lipschitz hv_lip hΦ_id hΦ_deriv s p.1 y p.2)
      (by simpa using (hc.continuousAt (x := (r, y))).tendsto))

private lemma wassersteinEDist_one_le_of_isContinuityEquation {L : ℕ} {m : Fin L → ℕ}
    {Mstar T Mv : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hMv : 0 ≤ Mv)
    (hV_bd : ∀ (ℓ : Fin L) (μ : ∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j))))
      (w : EuclideanSpace ℝ (Fin (m ℓ))),
      (∀ j, (μ j : Measure (EuclideanSpace ℝ (Fin (m j)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0) →
      vecMaxNorm w ≤ Mstar → ‖V ℓ μ w‖ ≤ Mv)
    {μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T))
    (hμ_supp : ∀ ℓ, ∀ t ∈ Icc 0 T,
      (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0)
    (hμ_eq : ∀ ℓ, TauCeti.IsContinuityEquation
      (fun t ↦ (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
      (fun t w ↦ V ℓ (fun j ↦ μ j t) w) 0 T)
    (ℓ : Fin L) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    TauCeti.wassersteinEDist 1
      (μ ℓ s : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
      (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) ≤ ENNReal.ofReal (Mv * |t - s|) := by
  have aux : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      TauCeti.wassersteinEDist 1 (μ ℓ a : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
        (μ ℓ b : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) ≤ ENNReal.ofReal (Mv * (b - a)) := by
    intro a b ha hb hab
    let ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin (m ℓ))) := fun r ↦ (μ ℓ r).toFiniteMeasure
    have hν_cont : ContinuousOn ν (Icc a b) :=
      ProbabilityMeasure.toFiniteMeasure_continuous.comp_continuousOn
        ((hμ_cont ℓ).mono (Icc_subset_Icc ha.1 hb.2))
    have hprob : IsProbabilityMeasure (ν a : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) :=
      (inferInstance : IsProbabilityMeasure (μ ℓ a : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
    have hbb := TauCeti.IsContinuityEquation.wassersteinEDist_rpow_le (ν := ν)
      ((hμ_eq ℓ).mono ha.1 hb.2) hν_cont hab (p := 1) le_rfl (by simp)
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, sub_self, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul] at hbb
    have hset : ∫⁻ r in Ioo a b, ∫⁻ x, ‖V ℓ (fun j ↦ μ j r) x‖ₑ ∂(ν r : Measure _) ≤
        ∫⁻ _r in Ioo a b, ENNReal.ofReal Mv := by
      refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
      have hrT : r ∈ Icc 0 T := Icc_subset_Icc ha.1 hb.2 (Ioo_subset_Icc_self hr)
      have hae : ∀ᵐ w ∂(μ ℓ r : Measure _), ‖V ℓ (fun j ↦ μ j r) w‖ₑ ≤ ENNReal.ofReal Mv := by
        refine (ae_iff.2 (hμ_supp ℓ r hrT)).mono fun w hw ↦ ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hV_bd ℓ (fun j ↦ μ j r) w (fun j ↦ hμ_supp j r hrT) hw)
      exact (lintegral_mono_ae hae).trans_eq (by simp)
    refine hbb.trans (hset.trans_eq ?_)
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hMv]
  rcases le_total s t with hst | hts
  · simpa [abs_of_nonneg (sub_nonneg.2 hst)] using aux hs ht hst
  · rw [TauCeti.wassersteinEDist_comm measurable_edist]
    simpa [abs_of_nonpos (sub_nonpos.2 hts), neg_sub] using aux ht hs hts

private lemma clamped_velocity_properties {L : ℕ} {m : Fin L → ℕ} {Mstar Lv T Mv : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V) (hT : 0 ≤ T) (hMv : 0 ≤ Mv)
    (hV_bd : ∀ (ℓ : Fin L) (μ : ∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j))))
      (w : EuclideanSpace ℝ (Fin (m ℓ))),
      (∀ j, (μ j : Measure (EuclideanSpace ℝ (Fin (m j)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0) →
      vecMaxNorm w ≤ Mstar → ‖V ℓ μ w‖ ≤ Mv)
    {μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T))
    (hμ_supp : ∀ ℓ, ∀ t ∈ Icc 0 T,
      (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0)
    (hμ_eq : ∀ ℓ, TauCeti.IsContinuityEquation
      (fun t ↦ (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
      (fun t w ↦ V ℓ (fun j ↦ μ j t) w) 0 T) (ℓ : Fin L) :
    let v_ext : ℝ → EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ)) :=
      fun t w ↦ V ℓ (fun j ↦ μ j (clampTime T t)) (clampBox (m ℓ) Mstar w)
    Continuous (uncurry v_ext) ∧
      (∀ t, LipschitzWith Lv.toNNReal (v_ext t)) ∧ (∀ t w, ‖v_ext t w‖ ≤ Mv) ∧
      TauCeti.IsContinuityEquation (fun t ↦ (μ ℓ t : Measure _)) v_ext 0 T := by
  intro v_ext
  have hlip : ∀ t, LipschitzWith Lv.toNNReal (v_ext t) := fun t ↦
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [Real.coe_toNNReal Lv hV.Lv_nonneg, dist_eq_norm]
      have hbox : ‖clampBox (m ℓ) Mstar w₁ - clampBox (m ℓ) Mstar w₂‖ ≤ ‖w₁ - w₂‖ := by
        simpa [dist_eq_norm] using (lipschitzWith_one_clampBox (m ℓ) Mstar).dist_le_mul w₁ w₂
      exact (hV.lipschitz_space ℓ _ _ _ (fun j ↦ hμ_supp j _ (clampTime_mem_Icc hT t))
        (vecMaxNorm_clampBox_le hV.Mstar_nonneg w₁)
        (vecMaxNorm_clampBox_le hV.Mstar_nonneg w₂)).trans
        (mul_le_mul_of_nonneg_left hbox hV.Lv_nonneg)
  have hcont : Continuous (uncurry v_ext) := by
    let K : ℝ := Lv * (L : ℝ) * Mv + Lv
    have hLM : 0 ≤ Lv * (L : ℝ) * Mv :=
      mul_nonneg (mul_nonneg hV.Lv_nonneg (Nat.cast_nonneg L)) hMv
    refine LipschitzWith.continuous (K := K.toNNReal) (LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_)
    rw [Real.coe_toNNReal K (add_nonneg hLM hV.Lv_nonneg), dist_eq_norm]
    let t₁ := p₁.1; let w₁ := p₁.2; let t₂ := p₂.1; let w₂ := p₂.2
    have ht₁ := clampTime_mem_Icc hT t₁; have ht₂ := clampTime_mem_Icc hT t₂
    have h1 : ‖v_ext t₁ w₁ - v_ext t₂ w₁‖ ≤ Lv * (L : ℝ) * Mv * |t₁ - t₂| := by
      refine (hV.lipschitz_measure ℓ _ _ _ (fun j ↦ hμ_supp j _ ht₁)
        (fun j ↦ hμ_supp j _ ht₂) (vecMaxNorm_clampBox_le hV.Mstar_nonneg w₁)).trans ?_
      have hct : |clampTime T t₁ - clampTime T t₂| ≤ |t₁ - t₂| := by
        simpa [Real.dist_eq] using (lipschitzWith_one_clampTime T).dist_le_mul t₁ t₂
      have hsum : ∑ j : Fin L, (TauCeti.wassersteinEDist 1
          (μ j (clampTime T t₁) : Measure (EuclideanSpace ℝ (Fin (m j))))
          (μ j (clampTime T t₂) : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal ≤
          (L : ℝ) * Mv * |t₁ - t₂| := by
        calc ∑ j : Fin L, _ ≤ ∑ _j : Fin L, Mv * |t₁ - t₂| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hbd := wassersteinEDist_one_le_of_isContinuityEquation hMv hV_bd
                hμ_cont hμ_supp hμ_eq j ht₁ ht₂
              rw [abs_sub_comm (clampTime T t₂) (clampTime T t₁)] at hbd
              exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd).trans
                ((ENNReal.toReal_ofReal (mul_nonneg hMv (abs_nonneg _))).le.trans
                  (mul_le_mul_of_nonneg_left hct hMv))
          _ = (L : ℝ) * Mv * |t₁ - t₂| := by simp [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsum hV.Lv_nonneg).trans_eq (by ring)
    have h2 : ‖v_ext t₂ w₁ - v_ext t₂ w₂‖ ≤ Lv * ‖w₁ - w₂‖ := by
      simpa [dist_eq_norm, Real.coe_toNNReal Lv hV.Lv_nonneg] using (hlip t₂).dist_le_mul w₁ w₂
    have hdt : |t₁ - t₂| ≤ dist p₁ p₂ := by
      simpa [Real.dist_eq] using le_trans (le_max_left _ _) (Prod.dist_eq (x := p₁) (y := p₂)).ge
    have hdw : ‖w₁ - w₂‖ ≤ dist p₁ p₂ := by
      simpa [dist_eq_norm] using le_trans (le_max_right _ _) (Prod.dist_eq (x := p₁) (y := p₂)).ge
    exact ((norm_sub_le_norm_sub_add_norm_sub (v_ext t₁ w₁) (v_ext t₂ w₁) (v_ext t₂ w₂)).trans
      (add_le_add h1 h2)).trans ((add_le_add (mul_le_mul_of_nonneg_left hdt hLM)
        (mul_le_mul_of_nonneg_left hdw hV.Lv_nonneg)).trans_eq (by simp [K]; ring))
  have hbd : ∀ t w, ‖v_ext t w‖ ≤ Mv := fun t w ↦
    hV_bd ℓ _ _ (fun j ↦ hμ_supp j _ (clampTime_mem_Icc hT t))
      (vecMaxNorm_clampBox_le hV.Mstar_nonneg w)
  have heq : TauCeti.IsContinuityEquation (fun t ↦ (μ ℓ t : Measure _)) v_ext 0 T := by
    refine (hμ_eq ℓ).congr hcont.measurable (ae_of_all _ fun t ht ↦ ?_)
    have htIcc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    exact (ae_iff.2 (hμ_supp ℓ t htIcc)).mono fun w hw ↦ by
      simp [v_ext, clampTime_eq_self htIcc, clampBox_eq_self hw]
  exact ⟨hcont, hlip, hbd, heq⟩

private lemma eLpNorm_one_edist_eq_ofReal_integral {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {π : Measure (E × E)}
    (hint : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π) :
    eLpNorm (fun z : E × E ↦ edist z.1 z.2) 1 π = ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ∂π) := by
  have hed : (fun z : E × E ↦ ‖edist z.1 z.2‖ₑ) = fun z ↦ ENNReal.ofReal ‖z.1 - z.2‖ := by
    ext z; simp [edist_dist, dist_eq_norm]
  rw [eLpNorm_one_eq_lintegral_eNorm continuous_edist.aestronglyMeasurable, hed,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)]

private lemma integrable_norm_sub_of_box {m : ℕ} {Mstar : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ {w | vecMaxNorm w ≤ Mstar}ᶜ = 0) (hν : ν {w | vecMaxNorm w ≤ Mstar}ᶜ = 0)
    {π : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))}
    (hπ : TauCeti.IsCoupling π μ ν) :
    Integrable (fun z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ‖z.1 - z.2‖) π ∧
      (eLpNorm (fun z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ edist z.1 z.2)
        1 π).toReal = ∫ z, ‖z.1 - z.2‖ ∂π := by
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin m) × _ ↦ ‖z.1 - z.2‖) π := by
    refine (integrable_const (2 * (√(m : ℝ) * max Mstar 0))).mono'
      (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable ?_
    filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_iff.2 hμ),
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_iff.2 hν)] with z hz1 hz2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hz1' := (norm_le_sqrt_mul_vecMaxNorm z.1).trans
      (mul_le_mul_of_nonneg_left (hz1.trans (le_max_left Mstar 0)) (Real.sqrt_nonneg _))
    have hz2' := (norm_le_sqrt_mul_vecMaxNorm z.2).trans
      (mul_le_mul_of_nonneg_left (hz2.trans (le_max_left Mstar 0)) (Real.sqrt_nonneg _))
    linarith [norm_sub_le z.1 z.2]
  exact ⟨hint, by rw [eLpNorm_one_edist_eq_ofReal_integral hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]⟩

private lemma flow_pair_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {L_v : ℝ≥0} {v_μ v_ν : ℝ → E → E} {M Lv : ℝ}
    (hv_μ_cont : Continuous (uncurry v_μ)) (hv_μ_lip : ∀ t, LipschitzWith L_v (v_μ t))
    (hv_μ_bd : ∀ t x, ‖v_μ t x‖ ≤ M) (hv_ν_cont : Continuous (uncurry v_ν))
    (hv_ν_lip : ∀ t, LipschitzWith L_v (v_ν t)) (hv_ν_bd : ∀ t x, ‖v_ν t x‖ ≤ M)
    {Φ_μ Φ_ν : ℝ → ℝ → E → E} (hΦ_μ_id : ∀ s x, Φ_μ s s x = x)
    (hΦ_μ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ_μ s r x) (v_μ τ (Φ_μ s τ x)) τ)
    (hΦ_ν_id : ∀ s x, Φ_ν s s x = x)
    (hΦ_ν_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ_ν s r x) (v_ν τ (Φ_ν s τ x)) τ)
    {π : Measure (E × E)} (hπ : IsProbabilityMeasure π)
    (hint₀ : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π) :
    (∀ r, Integrable (fun z : E × E ↦ ‖Φ_μ 0 r z.1 - Φ_ν 0 r z.2‖) π) ∧
      (Continuous fun r ↦ ∫ z : E × E, ‖Φ_μ 0 r z.1 - Φ_ν 0 r z.2‖ ∂π) ∧
      (∀ {Ψ : ℝ → ℝ} (_hΨ_cont : Continuous Ψ) {r : ℝ} (_hr0 : 0 ≤ r),
        (∀ τ ∈ Icc 0 r, ∀ z : E × E,
          ‖v_μ τ (Φ_μ 0 τ z.1) - v_ν τ (Φ_ν 0 τ z.2)‖ ≤
            Lv * Ψ τ + Lv * ‖Φ_μ 0 τ z.1 - Φ_ν 0 τ z.2‖) →
        (∫ z : E × E, ‖Φ_μ 0 r z.1 - Φ_ν 0 r z.2‖ ∂π) ≤
          (∫ z : E × E, ‖z.1 - z.2‖ ∂π) +
            ∫ τ in 0..r, (Lv * Ψ τ + Lv * ∫ z : E × E, ‖Φ_μ 0 τ z.1 - Φ_ν 0 τ z.2‖ ∂π)) := by
  have hΦ_μ_cont := continuous_flow_snd hv_μ_lip hΦ_μ_id hΦ_μ_deriv 0
  have hΦ_ν_cont := continuous_flow_snd hv_ν_lip hΦ_ν_id hΦ_ν_deriv 0
  have hflow_disp : ∀ {v : ℝ → E → E}, Continuous (uncurry v) → (∀ t x, ‖v t x‖ ≤ M) →
      ∀ {Φ : ℝ → ℝ → E → E}, (∀ s x, Φ s s x = x) →
      (∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ) →
      ∀ s x, ‖Φ 0 s x - x‖ ≤ max M 0 * |s| := fun {v} hvc hvb {Φ} hid hder s x ↦ by
    have hc : Continuous fun τ ↦ v τ (Φ 0 τ x) := hvc.comp (continuous_id.prodMk
      (continuous_iff_continuousAt.2 fun τ ↦ (hder 0 x τ).continuousAt))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun τ _ ↦ hder 0 x τ) (hc.intervalIntegrable 0 s)
    rw [hid 0 x] at hftc; rw [← hftc, mul_comm]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦
      (hvb τ _).trans (le_max_left M 0)).trans_eq (by simp [mul_comm])
  have hdiff : ∀ s (z : E × E),
      ‖Φ_μ 0 s z.1 - Φ_ν 0 s z.2‖ ≤ ‖z.1 - z.2‖ + 2 * (max M 0 * |s|) := fun s z ↦ by
    have h1 := hflow_disp hv_μ_cont hv_μ_bd hΦ_μ_id hΦ_μ_deriv s z.1
    have h2 := hflow_disp hv_ν_cont hv_ν_bd hΦ_ν_id hΦ_ν_deriv s z.2
    have htri := norm_add_le ((Φ_μ 0 s z.1 - z.1) + (z.1 - z.2)) (z.2 - Φ_ν 0 s z.2)
    have htri2 := norm_add_le (Φ_μ 0 s z.1 - z.1) (z.1 - z.2)
    have heq : (Φ_μ 0 s z.1 - z.1) + (z.1 - z.2) + (z.2 - Φ_ν 0 s z.2) =
        Φ_μ 0 s z.1 - Φ_ν 0 s z.2 := by abel
    rw [norm_sub_rev z.2] at htri; linarith [heq ▸ htri]
  have hmeas_diff : Continuous fun p : ℝ × E × E ↦ Φ_μ 0 p.1 p.2.1 - Φ_ν 0 p.1 p.2.2 :=
    (hΦ_μ_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
      (hΦ_ν_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hint : ∀ r, Integrable (fun z : E × E ↦ ‖Φ_μ 0 r z.1 - Φ_ν 0 r z.2‖) π := fun r ↦
    (hint₀.add (integrable_const (2 * (max M 0 * |r|)))).mono'
      (hmeas_diff.comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdiff r z)
  have hcont : Continuous fun r ↦ ∫ z : E × E, ‖Φ_μ 0 r z.1 - Φ_ν 0 r z.2‖ ∂π :=
    continuous_iff_continuousAt.2 fun r₀ ↦ MeasureTheory.continuousAt_of_dominated
      (bound := fun z : E × E ↦ ‖z.1 - z.2‖ + 2 * (max M 0 * (|r₀| + 1)))
      (eventually_of_mem univ_mem fun r _ ↦
        (hmeas_diff.comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable)
      (eventually_of_mem (Metric.ball_mem_nhds r₀ one_pos) fun r hr ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; rw [Metric.mem_ball, Real.dist_eq] at hr
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (show |r| ≤ |r₀| + 1 by linarith [abs_sub_abs_le_abs_sub r r₀])
          (le_max_right M 0)) two_pos.le
        exact (hdiff r z).trans (by linarith))
      (hint₀.add (integrable_const _))
      (ae_of_all _ fun z ↦
        (hmeas_diff.comp (continuous_id.prodMk continuous_const)).norm.continuousAt)
  refine ⟨hint, hcont, fun {Ψ} hΨ_cont {r} hr0 hstep ↦ ?_⟩
  let F : ℝ → E × E → ℝ := fun τ z ↦ ‖v_μ τ (Φ_μ 0 τ z.1) - v_ν τ (Φ_ν 0 τ z.2)‖
  have hF_diff : Continuous fun p : ℝ × E × E ↦
      v_μ p.1 (Φ_μ 0 p.1 p.2.1) - v_ν p.1 (Φ_ν 0 p.1 p.2.2) :=
    (hv_μ_cont.comp (continuous_fst.prodMk
      (hΦ_μ_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))).sub
     (hv_ν_cont.comp (continuous_fst.prodMk
      (hΦ_ν_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  have hF_bd : ∀ τ z, ‖F τ z‖ ≤ 2 * M := fun τ z ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 := hv_μ_bd τ (Φ_μ 0 τ z.1); have h2 := hv_ν_bd τ (Φ_ν 0 τ z.2)
    exact (norm_sub_le _ _).trans (by linarith)
  have hF_int_prod : Integrable (uncurry F) ((volume.restrict (uIoc 0 r)).prod π) :=
    let _ : IsFiniteMeasure (volume.restrict (uIoc 0 r)) := ⟨by simp⟩
    (integrable_const (2 * M)).mono' hF_diff.norm.aestronglyMeasurable
      (ae_of_all _ fun p ↦ hF_bd p.1 p.2)
  have hpt : ∀ z, ‖Φ_μ 0 r z.1 - Φ_ν 0 r z.2‖ ≤ ‖z.1 - z.2‖ + ∫ τ in 0..r, F τ z := fun z ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
      (fun τ _ ↦ (hΦ_μ_deriv 0 z.1 τ).sub (hΦ_ν_deriv 0 z.2 τ))
      ((hF_diff.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 r)
    change ∫ τ in 0..r, v_μ τ (Φ_μ 0 τ z.1) - v_ν τ (Φ_ν 0 τ z.2) =
      (Φ_μ 0 r z.1 - Φ_ν 0 r z.2) - (Φ_μ 0 0 z.1 - Φ_ν 0 0 z.2) at hftc
    rw [hΦ_μ_id 0 z.1, hΦ_ν_id 0 z.2] at hftc
    have heq : Φ_μ 0 r z.1 - Φ_ν 0 r z.2 =
        (z.1 - z.2) + ∫ τ in 0..r, (v_μ τ (Φ_μ 0 τ z.1) - v_ν τ (Φ_ν 0 τ z.2)) := by
      rw [hftc]; abel
    rw [heq]; exact (norm_add_le _ _).trans
      (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hr0))
  have hint_int : Integrable (fun z ↦ ∫ τ in 0..r, F τ z) π := by
    simpa [intervalIntegral.integral_of_le hr0, uIoc_of_le hr0] using
      hF_int_prod.integral_prod_right
  have h1 : (∫ z, ‖Φ_μ 0 r z.1 - Φ_ν 0 r z.2‖ ∂π) ≤
      (∫ z, ‖z.1 - z.2‖ ∂π) + ∫ τ in 0..r, ∫ z, F τ z ∂π := by
    have hm : ∫ z, ‖Φ_μ 0 r z.1 - Φ_ν 0 r z.2‖ ∂π ≤
        ∫ z, (‖z.1 - z.2‖ + ∫ τ in 0..r, F τ z) ∂π :=
      integral_mono (hint r) (hint₀.add hint_int) hpt
    rwa [integral_add hint₀ hint_int, ← intervalIntegral_integral_swap hF_int_prod] at hm
  have hc_left : Continuous fun τ ↦ ∫ z, F τ z ∂π :=
    continuous_iff_continuousAt.2 fun _ ↦ MeasureTheory.continuousAt_of_dominated
      (bound := fun _ ↦ 2 * M) (F := F)
      (eventually_of_mem univ_mem fun τ _ ↦
        (hF_diff.norm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (eventually_of_mem univ_mem fun τ _ ↦ ae_of_all _ fun z ↦ hF_bd τ z) (integrable_const _)
      (ae_of_all _ fun z ↦ (hF_diff.norm.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have h2 : ∫ τ in 0..r, ∫ z, F τ z ∂π ≤
      ∫ τ in 0..r, (Lv * Ψ τ + Lv * ∫ z : E × E, ‖Φ_μ 0 τ z.1 - Φ_ν 0 τ z.2‖ ∂π) := by
    refine intervalIntegral.integral_mono_on hr0 (hc_left.intervalIntegrable 0 r)
      (((continuous_const.mul hΨ_cont).add (continuous_const.mul hcont)).intervalIntegrable
        0 r) fun τ hτ ↦ ?_
    have hint_Fτ : Integrable (fun z ↦ F τ z) π := (integrable_const (2 * M)).mono'
      (hF_diff.norm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ hF_bd τ z)
    refine (integral_mono hint_Fτ ((integrable_const (Lv * Ψ τ)).add ((hint τ).const_mul Lv))
      (hstep τ hτ)).trans_eq ?_
    change ∫ z : E × E, Lv * Ψ τ + Lv * ‖Φ_μ 0 τ z.1 - Φ_ν 0 τ z.2‖ ∂π = _
    rw [integral_add (integrable_const _) ((hint τ).const_mul Lv), integral_const, smul_eq_mul,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, integral_const_mul]
  linarith

private lemma map_wassersteinEDist_one_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {π : Measure (E × E)}
    {μ ν : Measure E} (hπ : TauCeti.IsCoupling π μ ν) {f g : E → E}
    (hf : Measurable f) (hg : Measurable g)
    (hint : Integrable (fun z : E × E ↦ ‖f z.1 - g z.2‖) π) :
    (TauCeti.wassersteinEDist 1 (μ.map f) (ν.map g)).toReal ≤ ∫ z, ‖f z.1 - g z.2‖ ∂π := by
  have hw_enn : TauCeti.wassersteinEDist 1 (μ.map f) (ν.map g) ≤
      ENNReal.ofReal (∫ z, ‖f z.1 - g z.2‖ ∂π) := by
    refine (TauCeti.wassersteinEDist_le (hπ.map hf hg) 1).trans_eq ?_
    rw [eLpNorm_one_edist_eq_ofReal_integral ((integrable_map_measure
      (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable
      (hf.prodMap hg).aemeasurable).2 hint)]
    congr 1; exact MeasureTheory.integral_map (hf.prodMap hg).aemeasurable
      (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_enn).trans
    (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)).le

/-- Dobrushin `W₁` stability for coupled continuity equations under Assumption A.1
(`thm:mf`, `main.tex:1159-1172`). -/
theorem dobrushin_wasserstein_one_stability {L : ℕ} {m : Fin L → ℕ} {Mstar Lv T : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V) (hT : 0 ≤ T)
    {μ ν : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T))
    (hμ_supp : ∀ ℓ, ∀ t ∈ Icc 0 T,
      (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0)
    (hμ_eq : ∀ ℓ, TauCeti.IsContinuityEquation
      (fun t ↦ (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
      (fun t w ↦ V ℓ (fun j ↦ μ j t) w) 0 T)
    (hν_cont : ∀ ℓ, ContinuousOn (ν ℓ) (Icc 0 T))
    (hν_supp : ∀ ℓ, ∀ t ∈ Icc 0 T,
      (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0)
    (hν_eq : ∀ ℓ, TauCeti.IsContinuityEquation
      (fun t ↦ (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
      (fun t w ↦ V ℓ (fun j ↦ ν j t) w) 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ ℓ : Fin L, (TauCeti.wassersteinEDist 1
      (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
      (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal ≤
      (∑ ℓ : Fin L, (TauCeti.wassersteinEDist 1
        (μ ℓ 0 : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
        (ν ℓ 0 : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal) *
        Real.exp (((L : ℝ) + 1) * Lv * t) := by
  obtain ⟨Mv, hMv, hV_bd⟩ := norm_velocity_le_of_velocityFieldRegularity hV
  let v_μ : ∀ ℓ : Fin L, ℝ → EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ)) :=
    fun ℓ t w ↦ V ℓ (fun j ↦ μ j (clampTime T t)) (clampBox (m ℓ) Mstar w)
  let v_ν : ∀ ℓ : Fin L, ℝ → EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ)) :=
    fun ℓ t w ↦ V ℓ (fun j ↦ ν j (clampTime T t)) (clampBox (m ℓ) Mstar w)
  have hμ_prop := fun ℓ ↦ clamped_velocity_properties hV hT hMv hV_bd hμ_cont hμ_supp hμ_eq ℓ
  have hν_prop := fun ℓ ↦ clamped_velocity_properties hV hT hMv hV_bd hν_cont hν_supp hν_eq ℓ
  choose Φ_μ hΦ_μ_id hΦ_μ_deriv using fun ℓ ↦
    exists_globalFlow_of_bounded_lipschitz (hμ_prop ℓ).1 (hμ_prop ℓ).2.1 (hμ_prop ℓ).2.2.1
  choose Φ_ν hΦ_ν_id hΦ_ν_deriv using fun ℓ ↦
    exists_globalFlow_of_bounded_lipschitz (hν_prop ℓ).1 (hν_prop ℓ).2.1 (hν_prop ℓ).2.2.1
  have hμ_map : ∀ (ℓ : Fin L) {r : ℝ}, r ∈ Icc 0 T → (μ ℓ r : Measure _) =
      (μ ℓ 0 : Measure (EuclideanSpace ℝ (Fin (m ℓ)))).map (Φ_μ ℓ 0 r) := fun ℓ {r} hr ↦
    MeasureTheory.eq_map_flow_of_isContinuityEquation (ν := fun s ↦ (μ ℓ s).toFiniteMeasure)
      (hμ_prop ℓ).1 (hμ_prop ℓ).2.1 (hΦ_μ_id ℓ) (hΦ_μ_deriv ℓ) (hμ_prop ℓ).2.2.2
      (ProbabilityMeasure.toFiniteMeasure_continuous.comp_continuousOn (hμ_cont ℓ)) hr
  have hν_map : ∀ (ℓ : Fin L) {r : ℝ}, r ∈ Icc 0 T → (ν ℓ r : Measure _) =
      (ν ℓ 0 : Measure (EuclideanSpace ℝ (Fin (m ℓ)))).map (Φ_ν ℓ 0 r) := fun ℓ {r} hr ↦
    MeasureTheory.eq_map_flow_of_isContinuityEquation (ν := fun s ↦ (ν ℓ s).toFiniteMeasure)
      (hν_prop ℓ).1 (hν_prop ℓ).2.1 (hΦ_ν_id ℓ) (hΦ_ν_deriv ℓ) (hν_prop ℓ).2.2.2
      (ProbabilityMeasure.toFiniteMeasure_continuous.comp_continuousOn (hν_cont ℓ)) hr
  choose π hπ_coup hπ_opt using fun ℓ : Fin L ↦
    TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := 1) one_ne_zero (by simp)
      (μ ℓ 0 : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
      (ν ℓ 0 : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
      ⟨(μ ℓ 0 : Measure _).prod (ν ℓ 0 : Measure _), ⟨Measure.fst_prod, Measure.snd_prod⟩⟩
  have hπ_int₀ : ∀ ℓ, Integrable (fun z : EuclideanSpace ℝ (Fin (m ℓ)) × _ ↦ ‖z.1 - z.2‖)
      (π ℓ) ∧ (TauCeti.wassersteinEDist 1
        (μ ℓ 0 : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
        (ν ℓ 0 : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal =
      ∫ z, ‖z.1 - z.2‖ ∂(π ℓ) := fun ℓ ↦
    let hbox := integrable_norm_sub_of_box (hμ_supp ℓ 0 (left_mem_Icc.2 hT))
      (hν_supp ℓ 0 (left_mem_Icc.2 hT)) (hπ_coup ℓ)
    ⟨hbox.1, by rw [← hπ_opt ℓ, hbox.2]⟩
  let ψ : Fin L → ℝ → ℝ := fun ℓ r ↦ ∫ z, ‖Φ_μ ℓ 0 r z.1 - Φ_ν ℓ 0 r z.2‖ ∂(π ℓ)
  have hψ_all := fun ℓ ↦ flow_pair_gronwall (Lv := Lv) (hμ_prop ℓ).1 (hμ_prop ℓ).2.1
    (hμ_prop ℓ).2.2.1 (hν_prop ℓ).1 (hν_prop ℓ).2.1 (hν_prop ℓ).2.2.1 (hΦ_μ_id ℓ)
    (hΦ_μ_deriv ℓ) (hΦ_ν_id ℓ) (hΦ_ν_deriv ℓ) (hπ_coup ℓ).isProbabilityMeasure (hπ_int₀ ℓ).1
  have hw_le_ψ : ∀ ℓ r, r ∈ Icc 0 T → (TauCeti.wassersteinEDist 1
      (μ ℓ r : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
      (ν ℓ r : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal ≤ ψ ℓ r := fun ℓ r hr ↦ by
    rw [hμ_map ℓ hr, hν_map ℓ hr]
    exact map_wassersteinEDist_one_le (hπ_coup ℓ)
      ((continuous_flow_snd (hμ_prop ℓ).2.1 (hΦ_μ_id ℓ) (hΦ_μ_deriv ℓ) 0).comp
        (continuous_const.prodMk continuous_id)).measurable
      ((continuous_flow_snd (hν_prop ℓ).2.1 (hΦ_ν_id ℓ) (hΦ_ν_deriv ℓ) 0).comp
        (continuous_const.prodMk continuous_id)).measurable ((hψ_all ℓ).1 r)
  let Ψ : ℝ → ℝ := fun r ↦ ∑ ℓ : Fin L, ψ ℓ r
  have hΨ_cont : Continuous Ψ := continuous_finsetSum _ fun ℓ _ ↦ (hψ_all ℓ).2.1
  have hΨ_gron : ∀ r ∈ Icc 0 T, Ψ r ≤ Ψ 0 + ((L : ℝ) + 1) * Lv * ∫ τ in 0..r, Ψ τ := fun r hr ↦ by
    have hψ_step : ∀ ℓ : Fin L, ψ ℓ r ≤ ψ ℓ 0 + ∫ τ in 0..r, (Lv * Ψ τ + Lv * ψ ℓ τ) := fun ℓ ↦ by
      rw [show ψ ℓ 0 = ∫ z, ‖z.1 - z.2‖ ∂(π ℓ) by simp [ψ, hΦ_μ_id, hΦ_ν_id]]
      refine (hψ_all ℓ).2.2 hΨ_cont hr.1 fun τ hτ z ↦ ?_
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hr.2⟩
      have hw1 := vecMaxNorm_clampBox_le hV.Mstar_nonneg (Φ_μ ℓ 0 τ z.1)
      have hw2 := vecMaxNorm_clampBox_le hV.Mstar_nonneg (Φ_ν ℓ 0 τ z.2)
      have hm1 : ‖v_μ ℓ τ (Φ_μ ℓ 0 τ z.1) - v_ν ℓ τ (Φ_μ ℓ 0 τ z.1)‖ ≤ Lv * Ψ τ := by
        simp only [v_μ, v_ν, clampTime_eq_self hτT]
        exact (hV.lipschitz_measure ℓ _ _ _ (fun j ↦ hμ_supp j τ hτT)
          (fun j ↦ hν_supp j τ hτT) hw1).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hw_le_ψ j τ hτT) hV.Lv_nonneg)
      have hm2 : ‖v_ν ℓ τ (Φ_μ ℓ 0 τ z.1) - v_ν ℓ τ (Φ_ν ℓ 0 τ z.2)‖ ≤
          Lv * ‖Φ_μ ℓ 0 τ z.1 - Φ_ν ℓ 0 τ z.2‖ := by
        simp only [v_ν, clampTime_eq_self hτT]
        refine (hV.lipschitz_space ℓ _ _ _ (fun j ↦ hν_supp j τ hτT) hw1 hw2).trans
          (mul_le_mul_of_nonneg_left ?_ hV.Lv_nonneg)
        simpa [dist_eq_norm] using (lipschitzWith_one_clampBox (m ℓ) Mstar).dist_le_mul
          (Φ_μ ℓ 0 τ z.1) (Φ_ν ℓ 0 τ z.2)
      exact (norm_sub_le_norm_sub_add_norm_sub _ (v_ν ℓ τ (Φ_μ ℓ 0 τ z.1)) _).trans
        (add_le_add hm1 hm2)
    have hsum_step : Ψ r ≤ Ψ 0 + ∫ τ in 0..r, ∑ ℓ : Fin L, (Lv * Ψ τ + Lv * ψ ℓ τ) := by
      have hs := (Finset.sum_le_sum (s := Finset.univ) fun ℓ _ ↦ hψ_step ℓ).trans_eq
        Finset.sum_add_distrib
      have hint : ∀ ℓ ∈ (Finset.univ : Finset (Fin L)), IntervalIntegrable
          (fun τ ↦ Lv * Ψ τ + Lv * ψ ℓ τ) volume 0 r := fun ℓ _ ↦
        ((continuous_const.mul hΨ_cont).add
          (continuous_const.mul (hψ_all ℓ).2.1)).intervalIntegrable 0 r
      rwa [← intervalIntegral.integral_finsetSum hint] at hs
    have hsum_fn : (fun τ ↦ ∑ ℓ : Fin L, (Lv * Ψ τ + Lv * ψ ℓ τ)) =
        fun τ ↦ ((L : ℝ) + 1) * Lv * Ψ τ := funext fun τ ↦ by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      change (L : ℝ) * (Lv * Ψ τ) + Lv * Ψ τ = ((L : ℝ) + 1) * Lv * Ψ τ; ring
    rwa [hsum_fn, intervalIntegral.integral_const_mul] at hsum_step
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral (φ := Ψ) (a := 0) (b := T)
    (c := Ψ 0) (K := ((L : ℝ) + 1) * Lv) hΨ_cont.continuousOn
    (mul_nonneg (by positivity) hV.Lv_nonneg) hΨ_gron t ht
  rw [sub_zero] at hgron
  exact (Finset.sum_le_sum fun ℓ _ ↦ hw_le_ψ ℓ t ht).trans (hgron.trans_eq (by
    rw [show Ψ 0 = ∑ ℓ : Fin L, (TauCeti.wassersteinEDist 1
      (μ ℓ 0 : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
      (ν ℓ 0 : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal from
      Finset.sum_congr rfl fun ℓ _ ↦ by simp [ψ, hΦ_μ_id, hΦ_ν_id, (hπ_int₀ ℓ).2]]))

/-- Coupled continuity equation uniqueness on `[0, T]` under Assumption A.1 (`thm:mf`). -/
theorem coupled_continuity_unique {L : ℕ} {m : Fin L → ℕ} {Mstar Lv T : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V) (hT : 0 ≤ T)
    {μ ν : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T))
    (hμ_supp : ∀ ℓ, ∀ t ∈ Icc 0 T,
      (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0)
    (hμ_eq : ∀ ℓ, TauCeti.IsContinuityEquation
      (fun t ↦ (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
      (fun t w ↦ V ℓ (fun j ↦ μ j t) w) 0 T)
    (hν_cont : ∀ ℓ, ContinuousOn (ν ℓ) (Icc 0 T))
    (hν_supp : ∀ ℓ, ∀ t ∈ Icc 0 T,
      (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0)
    (hν_eq : ∀ ℓ, TauCeti.IsContinuityEquation
      (fun t ↦ (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
      (fun t w ↦ V ℓ (fun j ↦ ν j t) w) 0 T)
    (h0 : ∀ ℓ, μ ℓ 0 = ν ℓ 0) :
    ∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t = ν ℓ t := by
  intro ℓ t ht
  have hstab := dobrushin_wasserstein_one_stability hV hT hμ_cont hμ_supp hμ_eq
    hν_cont hν_supp hν_eq ht
  have hsum0 : ∑ j : Fin L, (TauCeti.wassersteinEDist 1
      (μ j 0 : Measure (EuclideanSpace ℝ (Fin (m j))))
      (ν j 0 : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]
  rw [hsum0, zero_mul] at hstab
  have hsingle0 : (TauCeti.wassersteinEDist 1
        (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
        (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal ≤
      ∑ j : Fin L, (TauCeti.wassersteinEDist 1
        (μ j t : Measure (EuclideanSpace ℝ (Fin (m j))))
        (ν j t : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal :=
    Finset.single_le_sum (f := fun j : Fin L ↦ (TauCeti.wassersteinEDist 1
      (μ j t : Measure (EuclideanSpace ℝ (Fin (m j))))
      (ν j t : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ ℓ)
  have htoReal0 : (TauCeti.wassersteinEDist 1
      (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
      (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal = 0 :=
    le_antisymm (hsingle0.trans hstab) ENNReal.toReal_nonneg
  have hfin : TauCeti.wassersteinEDist 1
      (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
      (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) ≠ ∞ := by
    let π := (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))).prod
      (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
    have hπ : TauCeti.IsCoupling π (μ ℓ t : Measure _) (ν ℓ t : Measure _) :=
      ⟨Measure.fst_prod, Measure.snd_prod⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((TauCeti.wassersteinEDist_le hπ 1).trans_eq
      (eLpNorm_one_edist_eq_ofReal_integral
        (integrable_norm_sub_of_box (hμ_supp ℓ t ht) (hν_supp ℓ t ht) hπ).1))
  have hw0 : TauCeti.wassersteinEDist 1
      (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
      (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).1 htoReal0).resolve_right hfin
  exact ProbabilityMeasure.toMeasure_injective
    ((TauCeti.wassersteinEDist_eq_zero_iff (p := 1) one_ne_zero (by simp)
      (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))
      (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).1 hw0)

end Papers.arxiv_2509_00133
