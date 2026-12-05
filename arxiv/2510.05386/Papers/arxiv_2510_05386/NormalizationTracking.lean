module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2510_05386.OptimizationConstants

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Normalization Constant Tracking Error Analysis

This module establishes Lemma 11 (`lem:zError`) from Foss and Lamperski (`arXiv:2510.05386v1`),
bounding the expected normalization tracking error $\mathbb{E}[|z_k - z^\star(\theta_k)|]$.

## Main declarations

- `trajMeasure`, `trajMeasure_def`: infinite product probability measure generating i.i.d.
  sample pairs $\zeta_k = (x_k, y_k)$.
- `expected_abs_z_sub_zStar_le`: expected normalization-constant tracking error bound
  $\mathbb{E}[|z_k - z^\star(\theta_k)|] \le (1 - \alpha)^k D_{\mathcal{Z}} + r L_z G +
  \sqrt{\alpha}\nu$.

## Source correspondence

- `mainProof.tex` (`\label{lem:zError}`, `\label{eq:zErrorAbs}`).

## Formalization notes

In `mainProof.tex` (`\label{lem:zError}`), unrolling the recurrence for
$z_{k+1} - z^\star(\theta_{k+1})$ inadvertently places an extra factor of $\alpha$ in front of
$\sum_{i=0}^{k-1} (1 - \alpha)^{k-1-i} (z^\star(\theta_i) - z^\star(\theta_{i+1}))$; summing the
geometric series cancels one factor of $\alpha$, yielding the drift term $r L_z G$ rather than
$\alpha r L_z G$ in `expected_abs_z_sub_zStar_le`.
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped ENNReal

public section

/-! ### Normalization Constant Estimation Error -/

/-- Product probability measure $\bigotimes_{k=0}^\infty (\mathbb{P} \otimes \mathbb{Q})$
generating i.i.d. sample pairs $\zeta_k = (x_k, y_k)$. -/
noncomputable def trajMeasure {n : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  Measure.infinitePi (fun _ : ℕ ↦ P.prod Q)

lemma trajMeasure_def {n : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin n))) :
    trajMeasure P Q = Measure.infinitePi (fun _ : ℕ ↦ P.prod Q) := by
  unfold trajMeasure; rfl

private lemma measurable_boxProj {m : ℕ} (B : ℝ) :
    Measurable (boxProj (m := m) B) := by
  have heq : boxProj (m := m) B =
      fun θ ↦ WithLp.toLp 2 (fun i ↦ max (-B) (min B (θ.ofLp i))) := by
    ext θ i; simp
  rw [heq]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦
    continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 _ i)))).measurable

lemma measurable_algGradEst {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        algGradEst w b p.1 p.2.1 p.2.2) := by
  let P0 := EuclideanSpace ℝ (Fin m) × ℝ ×
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  have heq : (fun p : P0 ↦ algGradEst w b p.1 p.2.1 p.2.2) =
      fun p ↦ randomFeature w b p.2.2.1 -
        (p.2.1⁻¹ * Real.exp (inner ℝ (randomFeature w b p.2.2.2) p.1)) •
          randomFeature w b p.2.2.2 := by
    ext p; rw [algGradEst_def, rfNet_def]
  rw [heq]
  have h1 : Measurable (fun p : P0 ↦ randomFeature w b p.2.2.1) :=
    (continuous_randomFeature w b).measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h2 : Measurable (fun p : P0 ↦ randomFeature w b p.2.2.2) :=
    (continuous_randomFeature w b).measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hinv : Measurable (fun p : P0 ↦ p.2.1⁻¹) :=
    (measurable_fst.comp measurable_snd).inv
  have hexp : Measurable (fun p : P0 ↦
      Real.exp (inner ℝ (randomFeature w b p.2.2.2) p.1)) :=
    Real.measurable_exp.comp (continuous_inner.measurable.comp (h2.prodMk measurable_fst))
  exact h1.sub ((hinv.mul hexp).smul h2)

lemma measurable_algIter {n m : ℕ}
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ) (k : ℕ) :
    Measurable (fun ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      algIter CΘ α r w b θ₀ z₀ ζ k) := by
  induction k with
  | zero =>
    simp [algIter_zero]
  | succ k ih =>
    have hstep : (fun ζ ↦ algIter CΘ α r w b θ₀ z₀ ζ (k + 1)) =
        fun ζ ↦
          (boxProj (CΘ / (m : ℝ)) ((algIter CΘ α r w b θ₀ z₀ ζ k).1 +
            (α * r) • algGradEst w b (algIter CΘ α r w b θ₀ z₀ ζ k).1
              (algIter CΘ α r w b θ₀ z₀ ζ k).2 (ζ k)),
           (algIter CΘ α r w b θ₀ z₀ ζ k).2 +
             α * (Real.exp (inner ℝ (randomFeature w b (ζ k).2)
               (algIter CΘ α r w b θ₀ z₀ ζ k).1) -
               (algIter CΘ α r w b θ₀ z₀ ζ k).2)) := by
      funext ζ
      simp only [algIter_succ, algStepTheta_def, algStepZ_def, rfNet_def]
    rw [hstep]
    have hθ := ih.fst
    have hz := ih.snd
    have hζk : Measurable (fun ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ζ k) := measurable_pi_apply k
    have hgrad := (measurable_algGradEst w b).comp (hθ.prodMk (hz.prodMk hζk))
    have h1 := (measurable_boxProj (CΘ / (m : ℝ))).comp (hθ.add (hgrad.const_smul (α * r)))
    have hφ2 := (continuous_randomFeature w b).measurable.comp hζk.snd
    have hexp := Real.measurable_exp.comp (continuous_inner.measurable.comp (hφ2.prodMk hθ))
    have h2 := hz.add ((hexp.sub hz).const_mul α)
    exact h1.prodMk h2

lemma algIter_congr_of_lt {n m : ℕ}
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ)
    {ζ₁ ζ₂ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {k : ℕ} (h : ∀ i < k, ζ₁ i = ζ₂ i) :
    algIter CΘ α r w b θ₀ z₀ ζ₁ k = algIter CΘ α r w b θ₀ z₀ ζ₂ k := by
  induction k with
  | zero => simp [algIter_zero]
  | succ k ih =>
    simp only [algIter_succ]
    rw [ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)]

lemma ae_traj_mem_closedBall {n : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) :
    ∀ᵐ ζ ∂(trajMeasure P Q), ∀ k : ℕ,
      (ζ k).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∧
        (ζ k).2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  rw [trajMeasure_def, ae_all_iff]
  intro k
  have hmp : MeasurePreserving (fun ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ζ k) (Measure.infinitePi (fun _ : ℕ ↦ P.prod Q)) (P.prod Q) :=
    { measurable := measurable_pi_apply k
      map_eq := Measure.infinitePi_map_eval (fun _ : ℕ ↦ P.prod Q) k }
  have h1 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q))
    (ae_mem_closedBall_left hsupp)
  have h2 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q))
    (ae_mem_closedBall_right hsupp)
  exact hmp.quasiMeasurePreserving.ae (h1.and h2)

lemma continuous_zStar {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) :
    Continuous (zStar Q w b) := by
  have := hsupp.isProbability_right
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  let B : ℝ := ‖θ₀‖ + 1
  let L : ℝ := 2 * R * Real.sqrt m * Real.exp (2 * R * Real.sqrt m * B)
  have hL_pos : 0 < L + 1 := by positivity
  refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε hL_pos), fun θ hθ ↦ ?_⟩
  have hθ_ball : ‖θ‖ ≤ B := by
    have hd : ‖θ - θ₀‖ < 1 := by simpa [dist_eq_norm] using lt_of_lt_of_le hθ (min_le_left _ _)
    have htri : ‖θ‖ ≤ ‖θ - θ₀‖ + ‖θ₀‖ := by simpa using norm_add_le (θ - θ₀) θ₀
    linarith
  have hθ₀_ball : ‖θ₀‖ ≤ B := by simp [B]
  rw [Real.dist_eq, zStar_def, zStar_def]
  have hint₁ := integrable_exp_rfNet hsupp hR hw hb θ
  have hint₂ := integrable_exp_rfNet hsupp hR hw hb θ₀
  have hpt : ∀ᵐ y ∂Q,
      |Real.exp (rfNet w b θ y) - Real.exp (rfNet w b θ₀ y)| ≤ L * dist θ θ₀ := by
    filter_upwards [ae_mem_closedBall_right hsupp] with y hy
    have hfeat := norm_randomFeature_le hR hw hb hy
    have h1 : rfNet w b θ y ≤ 2 * R * Real.sqrt m * B := by
      rw [rfNet_def]
      calc
        inner ℝ (randomFeature w b y) θ ≤ |inner ℝ (randomFeature w b y) θ| := le_abs_self _
        _ ≤ ‖randomFeature w b y‖ * ‖θ‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * R * Real.sqrt m) * B :=
            mul_le_mul hfeat hθ_ball (norm_nonneg _) (by positivity)
    have h2 : rfNet w b θ₀ y ≤ 2 * R * Real.sqrt m * B := by
      rw [rfNet_def]
      calc
        inner ℝ (randomFeature w b y) θ₀ ≤ |inner ℝ (randomFeature w b y) θ₀| := le_abs_self _
        _ ≤ ‖randomFeature w b y‖ * ‖θ₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * R * Real.sqrt m) * B :=
            mul_le_mul hfeat hθ₀_ball (norm_nonneg _) (by positivity)
    have hdiff : |rfNet w b θ y - rfNet w b θ₀ y| ≤ 2 * R * Real.sqrt m * dist θ θ₀ := by
      rw [rfNet_def, rfNet_def, ← inner_sub_right, dist_eq_norm]
      calc
        |inner ℝ (randomFeature w b y) (θ - θ₀)|
          ≤ ‖randomFeature w b y‖ * ‖θ - θ₀‖ := abs_real_inner_le_norm _ _
        _ ≤ 2 * R * Real.sqrt m * ‖θ - θ₀‖ :=
            mul_le_mul_of_nonneg_right hfeat (norm_nonneg _)
    calc
      |Real.exp (rfNet w b θ y) - Real.exp (rfNet w b θ₀ y)|
        ≤ Real.exp (2 * R * Real.sqrt m * B) * |rfNet w b θ y - rfNet w b θ₀ y| :=
          abs_exp_sub_exp_le h1 h2
      _ ≤ Real.exp (2 * R * Real.sqrt m * B) * (2 * R * Real.sqrt m * dist θ θ₀) :=
          mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
      _ = L * dist θ θ₀ := by simp [L]; ring
  have hdist_le :
      |∫ y, Real.exp (rfNet w b θ y) ∂Q - ∫ y, Real.exp (rfNet w b θ₀ y) ∂Q| ≤
        L * dist θ θ₀ := by
    calc
      |∫ y, Real.exp (rfNet w b θ y) ∂Q - ∫ y, Real.exp (rfNet w b θ₀ y) ∂Q|
        = |∫ y, (Real.exp (rfNet w b θ y) - Real.exp (rfNet w b θ₀ y)) ∂Q| := by
          rw [integral_sub hint₁ hint₂]
      _ ≤ ∫ y, |Real.exp (rfNet w b θ y) - Real.exp (rfNet w b θ₀ y)| ∂Q :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y, L * dist θ θ₀ ∂Q :=
          integral_mono_ae (hint₁.sub hint₂).abs (integrable_const _) hpt
      _ = L * dist θ θ₀ := by simp
  have hlt : dist θ θ₀ < ε / (L + 1) := lt_of_lt_of_le hθ (min_le_right _ _)
  calc
    |∫ y, Real.exp (rfNet w b θ y) ∂Q - ∫ y, Real.exp (rfNet w b θ₀ y) ∂Q|
      ≤ L * dist θ θ₀ := hdist_le
    _ ≤ (L + 1) * dist θ θ₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hlt hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

lemma zStar_mem_zInterval {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R CΘ : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ paramBox m CΘ) :
    zStar Q w b θ ∈ zInterval R CΘ := by
  have := hsupp.isProbability_right
  rw [zStar_def, zInterval_def, mem_Icc]
  have hint := integrable_exp_rfNet hsupp hR hw hb θ
  refine ⟨?_, ?_⟩
  · calc
      Real.exp (-2 * R * CΘ) = ∫ _y, Real.exp (-2 * R * CΘ) ∂Q := by simp
      _ ≤ ∫ y, Real.exp (rfNet w b θ y) ∂Q := by
          refine integral_mono_ae (integrable_const _) hint ?_
          filter_upwards [ae_mem_closedBall_right hsupp] with y hy
          have hmem := exp_rfNet_mem_zInterval hm hR hC hw hb hy hθ
          rw [zInterval_def, mem_Icc] at hmem
          exact hmem.1
  · calc
      ∫ y, Real.exp (rfNet w b θ y) ∂Q ≤ ∫ _y, Real.exp (2 * R * CΘ) ∂Q := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [ae_mem_closedBall_right hsupp] with y hy
        have hmem := exp_rfNet_mem_zInterval hm hR hC hw hb hy hθ
        rw [zInterval_def, mem_Icc] at hmem
        exact hmem.2
      _ = Real.exp (2 * R * CΘ) := by simp

/-- Martingale difference noise $e^{\psi(y_i, \theta_i)} - z^\star(\theta_i)$ at step $i$. -/
noncomputable def zNoise {n m : ℕ}
    (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ) (i : ℕ)
    (ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (rfNet w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 (ζ i).2) -
    zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1

private lemma measurable_zNoise {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ) (i : ℕ) :
    Measurable (zNoise Q CΘ α r w b θ₀ z₀ i) := by
  have heq : zNoise Q CΘ α r w b θ₀ z₀ i =
      fun ζ ↦ Real.exp (inner ℝ (randomFeature w b (ζ i).2)
        (algIter CΘ α r w b θ₀ z₀ ζ i).1) -
        zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 := by
    ext ζ; simp [zNoise, rfNet_def]
  rw [heq]
  have hθi := (measurable_algIter CΘ α r w b θ₀ z₀ i).fst
  have hζi : Measurable (fun ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (ζ i).2) := (measurable_pi_apply i).snd
  have hφi := (continuous_randomFeature w b).measurable.comp hζi
  have hexpi := Real.measurable_exp.comp (continuous_inner.measurable.comp (hφi.prodMk hθi))
  exact hexpi.sub ((continuous_zStar hsupp hR hw hb).measurable.comp hθi)

private lemma ae_abs_zNoise_le {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R CΘ α r : ℝ}
    (hsupp : HasBallSupport P Q Ω R)
    (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    (hα0 : 0 < α) (hα1 : α < 1)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m CΘ) (hz₀ : z₀ ∈ zInterval R CΘ) (i : ℕ) :
    ∀ᵐ ζ ∂(trajMeasure P Q), |zNoise Q CΘ α r w b θ₀ z₀ i ζ| ≤ 2 * diamZ R CΘ := by
  have hd_nonneg : 0 ≤ diamZ R CΘ := by rw [diamZ_def]; positivity
  filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
  have hinv := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ i
  have h1 := exp_rfNet_mem_zInterval hm hR hC hw hb (hζ i).2 hinv.1
  have h2 := zStar_mem_zInterval hsupp hm hR hC hw hb hinv.1
  have hd := zInterval_diam_le h1 h2
  dsimp only [zNoise]
  linarith

lemma z_sub_zStar_eq {n m : ℕ}
    (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ)
    (ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (algIter CΘ α r w b θ₀ z₀ ζ k).2 - zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ k).1 =
      (1 - α) ^ k * (z₀ - zStar Q w b θ₀) +
        α * ∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) * zNoise Q CΘ α r w b θ₀ z₀ i ζ +
        ∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) *
          (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
            zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1) := by
  induction k with
  | zero =>
    simp [algIter_zero]
  | succ k ih =>
    have hstep : (algIter CΘ α r w b θ₀ z₀ ζ (k + 1)).2 -
        zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (k + 1)).1 =
        (1 - α) * ((algIter CΘ α r w b θ₀ z₀ ζ k).2 -
          zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ k).1) +
        α * zNoise Q CΘ α r w b θ₀ z₀ k ζ +
        (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ k).1 -
          zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (k + 1)).1) := by
      simp only [algIter_succ, algStepZ_def, zNoise]
      ring
    have hexp1 : ∀ i ∈ Finset.range k,
        (1 - α) * ((1 - α) ^ (k - 1 - i) * zNoise Q CΘ α r w b θ₀ z₀ i ζ) =
        (1 - α) ^ (k + 1 - 1 - i) * zNoise Q CΘ α r w b θ₀ z₀ i ζ := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hidx : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
      rw [hidx, pow_succ']
      ring
    have hexp2 : ∀ i ∈ Finset.range k,
        (1 - α) * ((1 - α) ^ (k - 1 - i) *
          (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
            zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1)) =
        (1 - α) ^ (k + 1 - 1 - i) *
          (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
            zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1) := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hidx : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
      rw [hidx, pow_succ']
      ring
    have hms1 : (1 - α) * ∑ i ∈ Finset.range k,
        (1 - α) ^ (k - 1 - i) * zNoise Q CΘ α r w b θ₀ z₀ i ζ =
        ∑ i ∈ Finset.range k, (1 - α) * ((1 - α) ^ (k - 1 - i) * zNoise Q CΘ α r w b θ₀ z₀ i ζ) :=
      Finset.mul_sum _ _ _
    have hms2 : (1 - α) * ∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) *
        (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
          zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1) =
        ∑ i ∈ Finset.range k, (1 - α) * ((1 - α) ^ (k - 1 - i) *
          (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
            zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1)) :=
      Finset.mul_sum _ _ _
    have hlast : k + 1 - 1 - k = 0 := by omega
    rw [hstep, ih, mul_add, mul_add, ← mul_assoc _ α, mul_comm (1 - α) α, mul_assoc α (1 - α),
      pow_succ', Finset.sum_range_succ, Finset.sum_range_succ,
      hms1, hms2,
      Finset.sum_congr rfl hexp1, Finset.sum_congr rfl hexp2,
      hlast, pow_zero, one_mul, one_mul]
    ring

lemma geom_sum_one_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) ≤ α⁻¹ := by
  rw [Finset.sum_range_reflect (fun i ↦ (1 - α) ^ i) k,
    geom_sum_eq (by linarith : 1 - α ≠ 1) k]
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hpow_le : (1 - α) ^ k ≤ 1 := pow_le_one₀ h1mα (by linarith)
  have hpow_nonneg : 0 ≤ (1 - α) ^ k := pow_nonneg h1mα k
  have hden : 1 - α - 1 = -α := by ring
  rw [hden]
  calc
    ((1 - α) ^ k - 1) / -α = (1 - (1 - α) ^ k) / α := by ring
    _ ≤ 1 / α := div_le_div_of_nonneg_right (by linarith) hα0.le
    _ = α⁻¹ := one_div α

lemma integrable_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (k : ℕ) (hf : ∀ i < k, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ Finset.range k, f i x) μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrew : (fun x ↦ ∑ i ∈ Finset.range (k + 1), f i x) =
        fun x ↦ (∑ i ∈ Finset.range k, f i x) + f k x := by
      ext x; rw [Finset.sum_range_succ]
    rw [hrew]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf k (Nat.lt_succ_self k))

lemma integral_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (k : ℕ) (hf : ∀ i < k, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ Finset.range k, f i x) ∂μ = ∑ i ∈ Finset.range k, ∫ x, f i x ∂μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrew : (fun x ↦ ∑ i ∈ Finset.range (k + 1), f i x) =
        fun x ↦ (∑ i ∈ Finset.range k, f i x) + f k x := by
      ext x; rw [Finset.sum_range_succ]
    rw [hrew, integral_add (integrable_sum_range f k fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
      (hf k (Nat.lt_succ_self k)), ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi),
      Finset.sum_range_succ]

lemma integral_traj_past_mul_step {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ) (j : ℕ)
    {Ψ : (ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hΨ_meas : Measurable Ψ)
    (hΨ_past : ∀ ζ₁ ζ₂, (∀ i < j, ζ₁ i = ζ₂ i) → Ψ ζ₁ = Ψ ζ₂)
    {Φ : EuclideanSpace ℝ (Fin m) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hΦ_meas : Measurable (Function.uncurry Φ))
    {B : ℝ}
    (hbound : ∀ (ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      (∀ k, (ζ k).1 ∈ Metric.closedBall 0 R ∧ (ζ k).2 ∈ Metric.closedBall 0 R) →
      (u.1 ∈ Metric.closedBall 0 R ∧ u.2 ∈ Metric.closedBall 0 R) →
      |Ψ ζ * Φ (algIter CΘ α r w b θ₀ z₀ ζ j).1 u| ≤ B) :
    ∫ ζ, Ψ ζ * Φ (algIter CΘ α r w b θ₀ z₀ ζ j).1 (ζ j) ∂(trajMeasure P Q) =
      ∫ ζ, Ψ ζ * (∫ u, Φ (algIter CΘ α r w b θ₀ z₀ ζ j).1 u ∂(P.prod Q))
        ∂(trajMeasure P Q) := by
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  let X := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let I : Finset ℕ := Finset.range (j + 1)
  let j₀ : I := ⟨j, Finset.self_mem_range_succ j⟩
  let μI : I → Measure X := fun _ ↦ P.prod Q
  let μ_eta := Measure.pi fun _ : {i : I // i ≠ j₀} ↦ P.prod Q
  let e : (I → X) ≃ᵐ X × ({i : I // i ≠ j₀} → X) :=
    { toFun := fun x ↦ (x j₀, fun i ↦ x i.1)
      invFun := fun p k ↦ if h : k = j₀ then p.1 else p.2 ⟨k, h⟩
      left_inv := fun x ↦ by
        funext k
        by_cases h : k = j₀
        · subst h; simp
        · simp [h]
      right_inv := fun p ↦ by
        rcases p with ⟨u, η⟩
        refine Prod.ext (by simp) ?_
        funext i
        simp [i.2]
      measurable_toFun :=
        (measurable_pi_apply j₀).prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
      measurable_invFun := Measurable.of_eval fun k ↦ by
        by_cases h : k = j₀
        · subst h
          simpa using measurable_fst
        · have hfun : (fun p : X × ({i : I // i ≠ j₀} → X) ↦ p.2 ⟨k, h⟩) =
              fun p ↦ if hk : k = j₀ then p.1 else p.2 ⟨k, hk⟩ := by
            funext p; simp [h]
          exact hfun ▸ ((measurable_pi_apply (⟨k, h⟩ : {i : I // i ≠ j₀})).comp measurable_snd) }
  have hmp_restr : MeasurePreserving I.restrict (trajMeasure P Q) (Measure.pi μI) :=
    { measurable := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      map_eq := by rw [trajMeasure_def, Measure.infinitePi_map_restrict] }
  have hmp_split : MeasurePreserving e (Measure.pi μI) ((P.prod Q).prod μ_eta) :=
    { measurable := e.measurable_toFun
      map_eq := (TauCeti.measurePreserving_piSplitAt μI j₀).map_eq }
  let extEta : ({i : I // i ≠ j₀} → X) → (ℕ → X) :=
    fun η k ↦ if hk : ∃ hmem : k ∈ I, (⟨k, hmem⟩ : I) ≠ j₀ then
      η ⟨⟨k, hk.1⟩, hk.2⟩
    else (0, 0)
  have hext_meas : Measurable extEta := by
    refine Measurable.of_eval fun k ↦ ?_
    dsimp only [extEta]
    split_ifs with hk
    · exact measurable_pi_apply _
    · exact measurable_const
  have hint_prod : Integrable
      (fun p : X × ({i : I // i ≠ j₀} → X) ↦
        Ψ (extEta p.2) * Φ (algIter CΘ α r w b θ₀ z₀ (extEta p.2) j).1 p.1)
      ((P.prod Q).prod μ_eta) := by
    refine Integrable.of_bound
      ((hΨ_meas.comp (hext_meas.comp measurable_snd)).mul
        (hΦ_meas.comp (((measurable_algIter CΘ α r w b θ₀ z₀ j).fst.comp
          (hext_meas.comp measurable_snd)).prodMk measurable_fst))).aestronglyMeasurable
      B ?_
    have hae_u : ∀ᵐ u ∂(P.prod Q),
        u.1 ∈ Metric.closedBall 0 R ∧ u.2 ∈ Metric.closedBall 0 R := by
      have h1 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q))
        (ae_mem_closedBall_left hsupp)
      have h2 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q))
        (ae_mem_closedBall_right hsupp)
      exact h1.and h2
    have hae_eta : ∀ᵐ η ∂μ_eta, ∀ r : {i : I // i ≠ j₀},
        (η r).1 ∈ Metric.closedBall 0 R ∧ (η r).2 ∈ Metric.closedBall 0 R := by
      rw [ae_all_iff]
      intro r
      exact (measurePreserving_eval
        (fun _ : {i : I // i ≠ j₀} ↦ P.prod Q) r).quasiMeasurePreserving.ae hae_u
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := P.prod Q) (ν := μ_eta)).ae hae_u
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := P.prod Q) (ν := μ_eta)).ae hae_eta
    filter_upwards [hfst, hsnd] with p hu hη
    rw [Real.norm_eq_abs]
    refine hbound (extEta p.2) p.1 (fun k ↦ ?_) hu
    dsimp only [extEta]
    split_ifs with hk
    · exact hη _
    · exact ⟨Metric.mem_closedBall_self hR, Metric.mem_closedBall_self hR⟩
  have hcongr_Ψ : ∀ ζ : ℕ → X, Ψ ζ = Ψ (extEta (e (I.restrict ζ)).2) := by
    intro ζ
    refine hΨ_past _ _ fun i hi ↦ ?_
    have hmem : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_lt hi)
    have hne : (⟨i, hmem⟩ : I) ≠ j₀ := fun h ↦ Nat.ne_of_lt hi (congrArg Subtype.val h)
    have hk : ∃ hmem : i ∈ I, (⟨i, hmem⟩ : I) ≠ j₀ := ⟨hmem, hne⟩
    simp [extEta, e, Finset.restrict, hk]
  have hcongr_θ : ∀ ζ : ℕ → X,
      (algIter CΘ α r w b θ₀ z₀ ζ j).1 =
        (algIter CΘ α r w b θ₀ z₀ (extEta (e (I.restrict ζ)).2) j).1 := by
    intro ζ
    refine congrArg Prod.fst (algIter_congr_of_lt CΘ α r w b θ₀ z₀ fun i hi ↦ ?_)
    have hmem : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_lt hi)
    have hne : (⟨i, hmem⟩ : I) ≠ j₀ := fun h ↦ Nat.ne_of_lt hi (congrArg Subtype.val h)
    have hk : ∃ hmem : i ∈ I, (⟨i, hmem⟩ : I) ≠ j₀ := ⟨hmem, hne⟩
    simp [extEta, e, Finset.restrict, hk]
  let F1 : X × ({i : I // i ≠ j₀} → X) → ℝ := fun p ↦
    Ψ (extEta p.2) * Φ (algIter CΘ α r w b θ₀ z₀ (extEta p.2) j).1 p.1
  let F2 : X × ({i : I // i ≠ j₀} → X) → ℝ := fun p ↦
    Ψ (extEta p.2) *
      (∫ u, Φ (algIter CΘ α r w b θ₀ z₀ (extEta p.2) j).1 u ∂(P.prod Q))
  have h1 : (fun ζ : ℕ → X ↦ Ψ ζ * Φ (algIter CΘ α r w b θ₀ z₀ ζ j).1 (ζ j)) =
      fun ζ : ℕ → X ↦ F1 ((e ∘ I.restrict) ζ) := by
    funext ζ
    dsimp only [F1, Function.comp_apply]
    rw [hcongr_Ψ ζ, hcongr_θ ζ]
    rfl
  have h2 : (fun ζ : ℕ → X ↦
      Ψ ζ * (∫ u, Φ (algIter CΘ α r w b θ₀ z₀ ζ j).1 u ∂(P.prod Q))) =
      fun ζ : ℕ → X ↦ F2 ((e ∘ I.restrict) ζ) := by
    funext ζ
    dsimp only [F2, Function.comp_apply]
    rw [hcongr_Ψ ζ, hcongr_θ ζ]
  have hmp_all : MeasurePreserving (e ∘ I.restrict) (trajMeasure P Q) ((P.prod Q).prod μ_eta) :=
    hmp_split.comp hmp_restr
  have hint_eta : Integrable
      (fun η : {i : I // i ≠ j₀} → X ↦
        Ψ (extEta η) *
          ∫ u, Φ (algIter CΘ α r w b θ₀ z₀ (extEta η) j).1 u ∂(P.prod Q))
      μ_eta :=
    hint_prod.integral_prod_right.congr (ae_of_all _ fun η ↦ by simp only [integral_const_mul]; rfl)
  have hint_inner : Integrable F2 ((P.prod Q).prod μ_eta) :=
    hint_eta.comp_snd (P.prod Q)
  have hlhs_mp : ∫ ζ, F1 ((e ∘ I.restrict) ζ) ∂(trajMeasure P Q) =
      ∫ p, F1 p ∂((P.prod Q).prod μ_eta) := by
    rw [← integral_map hmp_all.measurable.aemeasurable
      (hmp_all.map_eq ▸ hint_prod.aestronglyMeasurable), hmp_all.map_eq]
  have hrhs_mp : ∫ ζ, F2 ((e ∘ I.restrict) ζ) ∂(trajMeasure P Q) =
      ∫ p, F2 p ∂((P.prod Q).prod μ_eta) := by
    rw [← integral_map hmp_all.measurable.aemeasurable
      (hmp_all.map_eq ▸ hint_inner.aestronglyMeasurable), hmp_all.map_eq]
  rw [h1, h2, hlhs_mp, hrhs_mp, integral_prod_symm _ hint_prod, integral_prod_symm _ hint_inner]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [F2]
  rw [integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma integral_sq_weighted_zNoise_le {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R CΘ α r : ℝ}
    (hsupp : HasBallSupport P Q Ω R)
    (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    (hα0 : 0 < α) (hα1 : α < 1)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m CΘ) (hz₀ : z₀ ∈ zInterval R CΘ) (k : ℕ) :
    ∫ ζ, (∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) *
      zNoise Q CΘ α r w b θ₀ z₀ i ζ) ^ 2 ∂(trajMeasure P Q) ≤
      varBoundNu R CΘ ^ 2 * α⁻¹ := by
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  have : IsProbabilityMeasure (trajMeasure P Q) := by
    rw [trajMeasure_def]; infer_instance
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hnu_nonneg : 0 ≤ varBoundNu R CΘ := by rw [varBoundNu_def]; positivity
  have hd_nonneg : 0 ≤ diamZ R CΘ := by rw [diamZ_def]; positivity
  let ξ := zNoise Q CΘ α r w b θ₀ z₀
  have hξ_meas := measurable_zNoise hsupp hR CΘ α r w b hw hb θ₀ z₀
  have hξ_bdd := ae_abs_zNoise_le (r := r) hsupp hm hR hC hα0 hα1 hw hb hθ₀ hz₀
  have hξ_mul_int : ∀ i j, Integrable (fun ζ ↦ ξ i ζ * ξ j ζ) (trajMeasure P Q) := by
    intro i j
    refine Integrable.of_bound ((hξ_meas i).mul (hξ_meas j)).aestronglyMeasurable
      ((2 * diamZ R CΘ) ^ 2) ?_
    filter_upwards [hξ_bdd i, hξ_bdd j] with ζ hi hj
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul hi hj (abs_nonneg _) (by positivity)
  have horth_lt : ∀ i j, i < j → ∫ ζ, ξ i ζ * ξ j ζ ∂(trajMeasure P Q) = 0 := by
    intro i j hij
    let Φ : EuclideanSpace ℝ (Fin m) →
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun θ u ↦ Real.exp (rfNet w b θ u.2) - zStar Q w b θ
    have hΦ_meas : Measurable (Function.uncurry Φ) := by
      have heq : Function.uncurry Φ =
          fun p : EuclideanSpace ℝ (Fin m) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
            Real.exp (inner ℝ (randomFeature w b p.2.2) p.1) - zStar Q w b p.1 := by
        ext p; dsimp only [Function.uncurry, Φ]; rw [rfNet_def]
      rw [heq]
      have hsnd : Measurable (fun p : EuclideanSpace ℝ (Fin m) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ p.2.2) :=
        measurable_snd.comp measurable_snd
      have hφ := (continuous_randomFeature w b).measurable.comp hsnd
      have hexp := Real.measurable_exp.comp
        (continuous_inner.measurable.comp (hφ.prodMk measurable_fst))
      exact hexp.sub ((continuous_zStar hsupp hR hw hb).measurable.comp measurable_fst)
    have hstep := integral_traj_past_mul_step hsupp hR CΘ α r w b θ₀ z₀ j
      (Ψ := ξ i) (hξ_meas i)
      (fun ζ₁ ζ₂ h ↦ by
        have h1 := algIter_congr_of_lt CΘ α r w b θ₀ z₀
          (fun m' hm' ↦ h m' (Nat.lt_trans hm' hij))
        have h2 := h i hij
        simp only [ξ, zNoise, h1, h2])
      (Φ := Φ) hΦ_meas (B := (2 * diamZ R CΘ) ^ 2)
      (fun ζ u hζ hu ↦ by
        have hinvi := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ i
        have hinvj := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ j
        have hd1 : |ξ i ζ| ≤ 2 * diamZ R CΘ := by
          have hd := zInterval_diam_le
            (exp_rfNet_mem_zInterval hm hR hC hw hb (hζ i).2 hinvi.1)
            (zStar_mem_zInterval hsupp hm hR hC hw hb hinvi.1)
          dsimp only [ξ, zNoise]; linarith
        have hd2 : |Φ (algIter CΘ α r w b θ₀ z₀ ζ j).1 u| ≤ 2 * diamZ R CΘ := by
          have hd := zInterval_diam_le
            (exp_rfNet_mem_zInterval hm hR hC hw hb hu.2 hinvj.1)
            (zStar_mem_zInterval hsupp hm hR hC hw hb hinvj.1)
          dsimp only [Φ]; linarith
        rw [abs_mul, sq]
        exact mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity))
    change ∫ ζ, ξ i ζ * Φ (algIter CΘ α r w b θ₀ z₀ ζ j).1 (ζ j) ∂(trajMeasure P Q) = 0
    rw [hstep]
    have hzero : ∀ θ, ∫ u, Φ θ u ∂(P.prod Q) = 0 := by
      intro θ
      dsimp only [Φ]
      have hint_exp : Integrable (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Real.exp (rfNet w b θ u.2)) (P.prod Q) :=
        (integrable_exp_rfNet hsupp hR hw hb θ).comp_snd P
      rw [integral_sub hint_exp (integrable_const _), integral_prod _ hint_exp]
      dsimp only
      rw [integral_const, probReal_univ, one_smul,
        integral_const, probReal_univ, one_smul, ← zStar_def, sub_self]
    simp [hzero]
  have hdiag : ∀ i, ∫ ζ, ξ i ζ ^ 2 ∂(trajMeasure P Q) ≤ varBoundNu R CΘ ^ 2 := by
    intro i
    let Φ : EuclideanSpace ℝ (Fin m) →
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun θ u ↦ (Real.exp (rfNet w b θ u.2) - zStar Q w b θ) ^ 2
    have hPhi_meas : Measurable (Function.uncurry Φ) := by
      have heq : Function.uncurry Φ =
          fun p : EuclideanSpace ℝ (Fin m) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
            (Real.exp (inner ℝ (randomFeature w b p.2.2) p.1) - zStar Q w b p.1) ^ 2 := by
        ext p; dsimp only [Function.uncurry, Φ]; rw [rfNet_def]
      rw [heq]
      have hsnd : Measurable (fun p : EuclideanSpace ℝ (Fin m) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ p.2.2) :=
        measurable_snd.comp measurable_snd
      have hφ := (continuous_randomFeature w b).measurable.comp hsnd
      have hexp := Real.measurable_exp.comp
        (continuous_inner.measurable.comp (hφ.prodMk measurable_fst))
      exact (hexp.sub
        ((continuous_zStar hsupp hR hw hb).measurable.comp measurable_fst)).pow_const 2
    have hstep := integral_traj_past_mul_step hsupp hR CΘ α r w b θ₀ z₀ i
      (Ψ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ ↦ rfl)
      (Φ := Φ) hPhi_meas
      (fun ζ u hζ hu ↦ by
        have hinvi := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ i
        have hd := zInterval_diam_le
          (exp_rfNet_mem_zInterval hm hR hC hw hb hu.2 hinvi.1)
          (zStar_mem_zInterval hsupp hm hR hC hw hb hinvi.1)
        dsimp only [Φ]
        rw [one_mul, abs_of_nonneg (sq_nonneg _)]
        have hpos : 0 ≤ 2 * diamZ R CΘ := by positivity
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hpos]; linarith))
    have heq_diag : ∫ ζ, ξ i ζ ^ 2 ∂(trajMeasure P Q) =
        ∫ ζ, (1 : ℝ) * Φ (algIter CΘ α r w b θ₀ z₀ ζ i).1 (ζ i) ∂(trajMeasure P Q) := by
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      simp [ξ, zNoise, Φ]
    rw [heq_diag, hstep]
    simp only [one_mul]
    have hint_Φu : ∀ θ, Integrable (Φ θ) (P.prod Q) := by
      intro θ
      have hsub_int : Integrable (fun y ↦ (Real.exp (rfNet w b θ y) - zStar Q w b θ) ^ 2) Q := by
        refine Integrable.of_bound
          (((Real.continuous_exp.comp (continuous_rfNet_right w b θ)).sub
            continuous_const).pow 2).aestronglyMeasurable
          ((Real.exp (2 * R * Real.sqrt m * ‖θ‖) + |zStar Q w b θ|) ^ 2) ?_
        filter_upwards [ae_mem_closedBall_right hsupp] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |rfNet w b θ y| ≤ 2 * R * Real.sqrt m * ‖θ‖ := by
          rw [rfNet_def]
          calc
            |inner ℝ (randomFeature w b y) θ|
              ≤ ‖randomFeature w b y‖ * ‖θ‖ := abs_real_inner_le_norm _ _
            _ ≤ 2 * R * Real.sqrt m * ‖θ‖ :=
                mul_le_mul_of_nonneg_right (norm_randomFeature_le hR hw hb hy) (norm_nonneg θ)
        have hexp_le : |Real.exp (rfNet w b θ y)| ≤ Real.exp (2 * R * Real.sqrt m * ‖θ‖) := by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (abs_le.mp habs).2
        have h1 : |Real.exp (rfNet w b θ y) - zStar Q w b θ| ≤
            Real.exp (2 * R * Real.sqrt m * ‖θ‖) + |zStar Q w b θ| :=
          (abs_sub _ _).trans (add_le_add_left hexp_le _)
        have hpos : 0 ≤ Real.exp (2 * R * Real.sqrt m * ‖θ‖) + |zStar Q w b θ| := by positivity
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hpos]; exact h1)
      exact hsub_int.comp_snd P
    have hΦ_eval : ∀ θ, ∫ u, Φ θ u ∂(P.prod Q) =
        ∫ y, (Real.exp (rfNet w b θ y) - zStar Q w b θ) ^ 2 ∂Q := by
      intro θ
      rw [integral_prod _ (hint_Φu θ)]
      dsimp only [Φ]
      rw [integral_const, probReal_univ, one_smul]
    have hsm_int : StronglyMeasurable (fun θ ↦ ∫ u, Φ θ u ∂(P.prod Q)) :=
      hPhi_meas.stronglyMeasurable.integral_prod_right'
    have hint_outer : Integrable
        (fun ζ ↦ ∫ u, Φ (algIter CΘ α r w b θ₀ z₀ ζ i).1 u ∂(P.prod Q))
        (trajMeasure P Q) := by
      refine Integrable.of_bound
        (hsm_int.comp_measurable (measurable_algIter CΘ α r w b θ₀ z₀ i).fst).aestronglyMeasurable
        (varBoundNu R CΘ ^ 2) ?_
      filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
      have hinvi := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ i
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), hΦ_eval]
      exact variance_exp_rfNet_le hsupp hm hR hC hw hb hinvi.1
    calc
      ∫ ζ, ∫ u, Φ (algIter CΘ α r w b θ₀ z₀ ζ i).1 u ∂(P.prod Q) ∂(trajMeasure P Q)
        ≤ ∫ _ζ, varBoundNu R CΘ ^ 2 ∂(trajMeasure P Q) := by
          refine integral_mono_ae hint_outer (integrable_const _) ?_
          filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
          have hinvi := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ i
          rw [hΦ_eval]
          exact variance_exp_rfNet_le hsupp hm hR hC hw hb hinvi.1
      _ = varBoundNu R CΘ ^ 2 := by simp
  let c : ℕ → ℝ := fun i ↦ (1 - α) ^ (k - 1 - i)
  have hexp_sq : (fun ζ ↦ (∑ i ∈ Finset.range k, c i * ξ i ζ) ^ 2) =
      fun ζ ↦ ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        (c i * c j) * (ξ i ζ * ξ j ζ) := by
    ext ζ
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change ∫ ζ, (∑ i ∈ Finset.range k, c i * ξ i ζ) ^ 2 ∂(trajMeasure P Q) ≤ _
  rw [hexp_sq, integral_sum_range _ k (fun i _ ↦
    integrable_sum_range _ k fun j _ ↦ (hξ_mul_int i j).const_mul _)]
  have hsum_eq : ∑ i ∈ Finset.range k,
      ∫ ζ, ∑ j ∈ Finset.range k, (c i * c j) * (ξ i ζ * ξ j ζ) ∂(trajMeasure P Q) =
      ∑ i ∈ Finset.range k, c i ^ 2 * ∫ ζ, ξ i ζ ^ 2 ∂(trajMeasure P Q) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_sum_range _ k (fun j _ ↦ (hξ_mul_int i j).const_mul _)]
    have hinner_eq : ∀ j ∈ Finset.range k,
        ∫ ζ, (c i * c j) * (ξ i ζ * ξ j ζ) ∂(trajMeasure P Q) =
          if j = i then c i ^ 2 * ∫ ζ, ξ i ζ ^ 2 ∂(trajMeasure P Q) else 0 := by
      intro j _
      rw [integral_const_mul]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij.ne', horth_lt i j hij]
      · simp [sq]
      · have hcomm : (fun ζ ↦ ξ i ζ * ξ j ζ) = fun ζ ↦ ξ j ζ * ξ i ζ := by
          ext ζ; ring
        simp [hji.ne, hcomm, horth_lt j i hji]
    simp [Finset.sum_congr rfl hinner_eq, hi]
  rw [hsum_eq]
  have hsum_le : ∑ i ∈ Finset.range k, c i ^ 2 * ∫ ζ, ξ i ζ ^ 2 ∂(trajMeasure P Q) ≤
      (∑ i ∈ Finset.range k, c i ^ 2) * varBoundNu R CΘ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg _)
  have hc_sq : ∀ i ∈ Finset.range k, c i ^ 2 = (1 - (2 * α - α ^ 2)) ^ (k - 1 - i) := by
    intro i _
    dsimp only [c]
    rw [← pow_mul, mul_comm, pow_mul]
    congr 1
    ring
  have hgeom : ∑ i ∈ Finset.range k, c i ^ 2 ≤ α⁻¹ := by
    rw [Finset.sum_congr rfl hc_sq]
    have hβ0 : 0 < 2 * α - α ^ 2 := by nlinarith
    have hβ1 : 2 * α - α ^ 2 ≤ 1 := by nlinarith
    calc
      ∑ i ∈ Finset.range k, (1 - (2 * α - α ^ 2)) ^ (k - 1 - i)
        ≤ (2 * α - α ^ 2)⁻¹ := geom_sum_one_sub_le hβ0 hβ1 k
      _ ≤ α⁻¹ := inv_anti₀ hα0 (by nlinarith)
  calc
    (∑ i ∈ Finset.range k, c i ^ 2 * ∫ ζ, ξ i ζ ^ 2 ∂(trajMeasure P Q))
      ≤ (∑ i ∈ Finset.range k, c i ^ 2) * varBoundNu R CΘ ^ 2 := hsum_le
    _ ≤ α⁻¹ * varBoundNu R CΘ ^ 2 :=
        mul_le_mul_of_nonneg_right hgeom (sq_nonneg _)
    _ = varBoundNu R CΘ ^ 2 * α⁻¹ := by ring

/-- Expected normalization-constant tracking error bound: for all $\alpha \in (0, 1)$, $r > 0$,
and $k \ge 0$, $\mathbb{E}[|z_k - z^\star(\theta_k)|] \le
(1 - \alpha)^k D_{\mathcal{Z}} + r L_z G + \sqrt{\alpha}\nu$. -/
theorem expected_abs_z_sub_zStar_le {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R CΘ α r : ℝ}
    (hsupp : HasBallSupport P Q Ω R)
    (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m CΘ) (hz₀ : z₀ ∈ zInterval R CΘ) (k : ℕ) :
    ∫ ζ, |(algIter CΘ α r w b θ₀ z₀ ζ k).2 -
      zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ k).1| ∂(trajMeasure P Q) ≤
      (1 - α) ^ k * diamZ R CΘ + r * lipZ m R CΘ * gradBoundG m R CΘ +
        Real.sqrt α * varBoundNu R CΘ := by
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  have : IsProbabilityMeasure (trajMeasure P Q) := by
    rw [trajMeasure_def]; infer_instance
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hLz_nonneg : 0 ≤ lipZ m R CΘ := by rw [lipZ_def]; positivity
  have hG_nonneg : 0 ≤ gradBoundG m R CΘ := by rw [gradBoundG_def]; positivity
  have hnu_nonneg : 0 ≤ varBoundNu R CΘ := by rw [varBoundNu_def]; positivity
  have hd_nonneg : 0 ≤ diamZ R CΘ := by rw [diamZ_def]; positivity
  let ξ := zNoise Q CΘ α r w b θ₀ z₀
  let M : (ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun ζ ↦ ∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) * ξ i ζ
  have hξ_meas := measurable_zNoise hsupp hR CΘ α r w b hw hb θ₀ z₀
  have hξ_bdd := ae_abs_zNoise_le (r := r) hsupp hm hR hC hα0 hα1 hw hb hθ₀ hz₀
  have hM_meas : Measurable M :=
    Finset.measurable_sum _ fun i _ ↦ (hξ_meas i).const_mul _
  have hM_abs_meas : Measurable (fun ζ ↦ |M ζ|) := by
    simpa [Real.norm_eq_abs] using hM_meas.norm
  have hM_bdd : ∀ᵐ ζ ∂(trajMeasure P Q), |M ζ| ≤ α⁻¹ * (2 * diamZ R CΘ) := by
    rw [← ae_all_iff] at hξ_bdd
    filter_upwards [hξ_bdd] with ζ hζ
    calc
      |M ζ| ≤ ∑ i ∈ Finset.range k, |(1 - α) ^ (k - 1 - i) * ξ i ζ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) * |ξ i ζ| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg h1mα _)]
      _ ≤ ∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) * (2 * diamZ R CΘ) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hζ i) (pow_nonneg h1mα _)
      _ = (∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i)) * (2 * diamZ R CΘ) := by
          rw [Finset.sum_mul]
      _ ≤ α⁻¹ * (2 * diamZ R CΘ) :=
          mul_le_mul_of_nonneg_right (geom_sum_one_sub_le hα0 hα1.le k) (by positivity)
  have hB_nonneg : 0 ≤ α⁻¹ * (2 * diamZ R CΘ) := by positivity
  have hM_abs_int : Integrable (fun ζ ↦ |M ζ|) (trajMeasure P Q) := by
    refine Integrable.of_bound hM_abs_meas.aestronglyMeasurable (α⁻¹ * (2 * diamZ R CΘ)) ?_
    filter_upwards [hM_bdd] with ζ hζ
    rwa [Real.norm_eq_abs, abs_abs]
  have hM_sq_int : Integrable (fun ζ ↦ |M ζ| ^ 2) (trajMeasure P Q) := by
    refine Integrable.of_bound (hM_abs_meas.pow_const 2).aestronglyMeasurable
      ((α⁻¹ * (2 * diamZ R CΘ)) ^ 2) ?_
    filter_upwards [hM_bdd] with ζ hζ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hB_nonneg]; exact hζ)
  have hjensen : (∫ ζ, |M ζ| ∂(trajMeasure P Q)) ^ 2 ≤ varBoundNu R CΘ ^ 2 * α⁻¹ := by
    have hj := (Even.convexOn_pow even_two (𝕜 := ℝ)).map_integral_le
      (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _)
      hM_abs_int hM_sq_int
    simp only [sq_abs] at hj
    exact hj.trans (integral_sq_weighted_zNoise_le hsupp hm hR hC hα0 hα1 hw hb hθ₀ hz₀ k)
  have hnoise_bound : ∫ ζ, |α * M ζ| ∂(trajMeasure P Q) ≤ Real.sqrt α * varBoundNu R CΘ := by
    have hrew : (fun ζ ↦ |α * M ζ|) = fun ζ ↦ α * |M ζ| := by
      ext ζ; rw [abs_mul, abs_of_pos hα0]
    rw [hrew, integral_const_mul]
    have hsq : (α * ∫ ζ, |M ζ| ∂(trajMeasure P Q)) ^ 2 ≤
        (Real.sqrt α * varBoundNu R CΘ) ^ 2 := by
      calc
        (α * ∫ ζ, |M ζ| ∂(trajMeasure P Q)) ^ 2
          = α ^ 2 * (∫ ζ, |M ζ| ∂(trajMeasure P Q)) ^ 2 := by ring
        _ ≤ α ^ 2 * (varBoundNu R CΘ ^ 2 * α⁻¹) :=
            mul_le_mul_of_nonneg_left hjensen (sq_nonneg _)
        _ = α * varBoundNu R CΘ ^ 2 := by field_simp [hα0.ne']
        _ = (Real.sqrt α * varBoundNu R CΘ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hα0.le]
    have hlhs_nonneg : 0 ≤ α * ∫ ζ, |M ζ| ∂(trajMeasure P Q) :=
      mul_nonneg hα0.le (integral_nonneg fun _ ↦ abs_nonneg _)
    have hrhs_nonneg : 0 ≤ Real.sqrt α * varBoundNu R CΘ := by positivity
    nlinarith
  have hdet_bound : ∀ᵐ ζ ∂(trajMeasure P Q),
      |(algIter CΘ α r w b θ₀ z₀ ζ k).2 - zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ k).1| ≤
        (1 - α) ^ k * diamZ R CΘ + |α * M ζ| + r * lipZ m R CΘ * gradBoundG m R CΘ := by
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    rw [z_sub_zStar_eq Q CΘ α r w b θ₀ z₀ ζ k]
    have htri0 := abs_add_le ((1 - α) ^ k * (z₀ - zStar Q w b θ₀)) (α * M ζ)
    have htri1 : |(1 - α) ^ k * (z₀ - zStar Q w b θ₀) + α * M ζ +
        ∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) *
          (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
            zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1)| ≤
        |(1 - α) ^ k * (z₀ - zStar Q w b θ₀)| + |α * M ζ| +
          |∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) *
            (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
              zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1)| :=
      (abs_add_le _ _).trans (add_le_add_left htri0 _)
    have hterm1 : |(1 - α) ^ k * (z₀ - zStar Q w b θ₀)| ≤ (1 - α) ^ k * diamZ R CΘ := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg h1mα k)]
      exact mul_le_mul_of_nonneg_left
        (zInterval_diam_le hz₀ (zStar_mem_zInterval hsupp hm hR hC hw hb hθ₀))
        (pow_nonneg h1mα k)
    have hterm3 : |∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) *
        (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
          zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1)| ≤
        r * lipZ m R CΘ * gradBoundG m R CΘ := by
      calc
        |∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) *
            (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
              zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1)|
          ≤ ∑ i ∈ Finset.range k, |(1 - α) ^ (k - 1 - i) *
              (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
                zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) *
              (α * r * lipZ m R CΘ * gradBoundG m R CΘ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg h1mα _)]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1mα _)
            have hinvi := algIter_mem_invariantSet (r := r)
              hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ i
            have hinvi1 := algIter_mem_invariantSet (r := r)
              hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ (i + 1)
            have hlip := (lipschitzOnWith_zStar hsupp hm hR hC hw hb).dist_le_mul
              (algIter CΘ α r w b θ₀ z₀ ζ i).1 hinvi.1
              (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1 hinvi1.1
            rw [Real.coe_toNNReal _ hLz_nonneg, Real.dist_eq, dist_eq_norm] at hlip
            have hstep_norm : ‖(algIter CΘ α r w b θ₀ z₀ ζ i).1 -
                (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1‖ ≤ α * r * gradBoundG m R CΘ := by
              have hstep_eq : (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1 =
                  boxProj (CΘ / (m : ℝ)) ((algIter CΘ α r w b θ₀ z₀ ζ i).1 +
                    (α * r) • algGradEst w b (algIter CΘ α r w b θ₀ z₀ ζ i).1
                      (algIter CΘ α r w b θ₀ z₀ ζ i).2 (ζ i)) := by
                rw [algIter_succ, algStepTheta_def]
              rw [hstep_eq]
              conv_lhs =>
                arg 1
                arg 1
                rw [← boxProj_eq_self_of_mem_paramBox hinvi.1]
              have hnonexp := norm_boxProj_sub_le (CΘ / (m : ℝ))
                (algIter CΘ α r w b θ₀ z₀ ζ i).1
                ((algIter CΘ α r w b θ₀ z₀ ζ i).1 +
                  (α * r) • algGradEst w b (algIter CΘ α r w b θ₀ z₀ ζ i).1
                    (algIter CΘ α r w b θ₀ z₀ ζ i).2 (ζ i))
              have hsub_id : (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
                  ((algIter CΘ α r w b θ₀ z₀ ζ i).1 +
                    (α * r) • algGradEst w b (algIter CΘ α r w b θ₀ z₀ ζ i).1
                      (algIter CΘ α r w b θ₀ z₀ ζ i).2 (ζ i)) =
                  -((α * r) • algGradEst w b (algIter CΘ α r w b θ₀ z₀ ζ i).1
                    (algIter CΘ α r w b θ₀ z₀ ζ i).2 (ζ i)) := by abel
              rw [hsub_id, norm_neg, norm_smul,
                Real.norm_of_nonneg (mul_nonneg hα0.le hr.le)] at hnonexp
              exact hnonexp.trans (mul_le_mul_of_nonneg_left
                (norm_algGradEst_le hm hR hC hw hb hinvi.1 hinvi.2 (hζ i))
                (mul_nonneg hα0.le hr.le))
            calc
              |zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
                  zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1|
                ≤ lipZ m R CΘ * ‖(algIter CΘ α r w b θ₀ z₀ ζ i).1 -
                    (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1‖ := hlip
              _ ≤ lipZ m R CΘ * (α * r * gradBoundG m R CΘ) :=
                  mul_le_mul_of_nonneg_left hstep_norm hLz_nonneg
              _ = α * r * lipZ m R CΘ * gradBoundG m R CΘ := by ring
        _ = (∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i)) *
              (α * r * lipZ m R CΘ * gradBoundG m R CΘ) := by rw [Finset.sum_mul]
        _ ≤ α⁻¹ * (α * r * lipZ m R CΘ * gradBoundG m R CΘ) :=
            mul_le_mul_of_nonneg_right (geom_sum_one_sub_le hα0 hα1.le k) (by positivity)
        _ = r * lipZ m R CΘ * gradBoundG m R CΘ := by field_simp [hα0.ne']
    change |(1 - α) ^ k * (z₀ - zStar Q w b θ₀) + α * M ζ +
        ∑ i ∈ Finset.range k, (1 - α) ^ (k - 1 - i) *
          (zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ i).1 -
            zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ (i + 1)).1)| ≤ _
    linarith
  have hlhs_int : Integrable (fun ζ ↦ |(algIter CΘ α r w b θ₀ z₀ ζ k).2 -
      zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ k).1|) (trajMeasure P Q) := by
    have hmeas : Measurable (fun ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |(algIter CΘ α r w b θ₀ z₀ ζ k).2 -
          zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ k).1|) := by
      have hsub := (measurable_algIter CΘ α r w b θ₀ z₀ k).snd.sub
        ((continuous_zStar hsupp hR hw hb).measurable.comp
          (measurable_algIter CΘ α r w b θ₀ z₀ k).fst)
      simpa [Real.norm_eq_abs] using hsub.norm
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((1 - α) ^ k * diamZ R CΘ + α * (α⁻¹ * (2 * diamZ R CΘ)) +
        r * lipZ m R CΘ * gradBoundG m R CΘ) ?_
    filter_upwards [hdet_bound, hM_bdd] with ζ hdet hMb
    rw [Real.norm_eq_abs, abs_abs]
    have hαM : |α * M ζ| ≤ α * (α⁻¹ * (2 * diamZ R CΘ)) := by
      rw [abs_mul, abs_of_pos hα0]
      exact mul_le_mul_of_nonneg_left hMb hα0.le
    linarith
  have hαM_int : Integrable (fun ζ ↦ |α * M ζ|) (trajMeasure P Q) :=
    (hM_abs_int.const_mul α).congr (ae_of_all _ fun ζ ↦ by dsimp only; rw [abs_mul, abs_of_pos hα0])
  have hrhs_int : Integrable (fun ζ ↦ (1 - α) ^ k * diamZ R CΘ + |α * M ζ| +
      r * lipZ m R CΘ * gradBoundG m R CΘ) (trajMeasure P Q) :=
    ((integrable_const _).add hαM_int).add (integrable_const _)
  have h12 : Integrable (fun ζ ↦ (1 - α) ^ k * diamZ R CΘ + |α * M ζ|) (trajMeasure P Q) :=
    (integrable_const _).add hαM_int
  calc
    ∫ ζ, |(algIter CΘ α r w b θ₀ z₀ ζ k).2 -
        zStar Q w b (algIter CΘ α r w b θ₀ z₀ ζ k).1| ∂(trajMeasure P Q)
      ≤ ∫ ζ, ((1 - α) ^ k * diamZ R CΘ + |α * M ζ| +
          r * lipZ m R CΘ * gradBoundG m R CΘ) ∂(trajMeasure P Q) :=
        integral_mono_ae hlhs_int hrhs_int hdet_bound
    _ = (1 - α) ^ k * diamZ R CΘ + (∫ ζ, |α * M ζ| ∂(trajMeasure P Q)) +
          r * lipZ m R CΘ * gradBoundG m R CΘ := by
        rw [integral_add h12 (integrable_const _),
          integral_add (integrable_const _) hαM_int]
        simp
    _ ≤ (1 - α) ^ k * diamZ R CΘ + r * lipZ m R CΘ * gradBoundG m R CΘ +
          Real.sqrt α * varBoundNu R CΘ := by linarith


end

end Papers.arxiv_2510_05386
