module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Dubey, Mrinal Kanti Roychowdhury,
   Saurabh Verma, "Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated
   function system", arXiv:2503.11105 (v2), https://arxiv.org/abs/2503.11105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Subadditive
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2503_11105.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Conformal Topological Pressure, Dimension Roots, and Lemma 2.4

This module formalizes the conformal cylinder weights, topological pressure function $h(t)$,
dimension roots $d_r, l_r, k_r$, and Lemma 2.4 on the
canonical `Dynamics.IsConformalIFS` carrier from Sections 2 and 3 of Shivam Dubey, Mrinal Kanti
Roychowdhury, and Saurabh Verma, *"Quantization dimension for a generalized inhomogeneous
bi-Lipschitz iterated function system"* (`arXiv:2503.11105v2`).
-/

public section

namespace Papers.arxiv_2503_11105

open MeasureTheory Filter Topology Set Metric Dynamics

variable {E : Type*} {ι κ : Type*} [MeasurableSpace κ]

/-! ### 1. Conformal Cylinder Weights, Partition Sums, and Pressure Function $h(t)$ -/

/-- The conformal cylinder weight $\|g_\tau'\|^r \hat{\nu}([\tau])$ of order $r$ for a finite
word $\tau \in \Sigma_1^*$ appearing in Equations (8)–(9),
using the canonical derivative supremum norm `Dynamics.derivSupNorm g V τ`. -/
noncomputable def conformalCylinderWeight [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (τ : Word κ) : ℝ :=
  (derivSupNorm g V τ) ^ r * (ν_hat (PiNat.wordCylinder τ)).toReal

theorem conformalCylinderWeight_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (τ : Word κ) :
    conformalCylinderWeight g V ν_hat r τ =
      (derivSupNorm g V τ) ^ r * (ν_hat (PiNat.wordCylinder τ)).toReal := by rfl

@[simp]
theorem conformalCylinderWeight_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (τ : Word κ) :
    conformalCylinderWeight g V ν_hat r τ =
      (derivSupNorm g V τ) ^ r * (ν_hat (PiNat.wordCylinder τ)).toReal := by rfl

theorem conformalCylinderWeight_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : κ → E → E) (V : Set E) {ν_hat : Measure (ℕ → κ)} {L : ℝ}
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) (r : ℝ) (τ : Word κ) :
    0 ≤ conformalCylinderWeight g V ν_hat r τ :=
  mul_nonneg (Real.rpow_nonneg (derivSupNorm_nonneg g V τ) r) (hν.cylinder_nonneg τ)

/-- The level-$n$ conformal partition sum $\sum_{|\omega|=n} (\|g_\omega'\|^r
\hat{\nu}[\omega])^t$ appearing in Equations (8)–(9). -/
noncomputable def conformalPartitionSum [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r t : ℝ) (n : ℕ) : ℝ :=
  ∑ τ ∈ wordsOfLengthFinset κ n, (conformalCylinderWeight g V ν_hat r τ) ^ t

theorem conformalPartitionSum_def [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r t : ℝ) (n : ℕ) :
    conformalPartitionSum g V ν_hat r t n =
      ∑ τ ∈ wordsOfLengthFinset κ n, (conformalCylinderWeight g V ν_hat r τ) ^ t := by rfl

theorem conformalPartitionSum_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (g : κ → E → E) (V : Set E) {ν_hat : Measure (ℕ → κ)} {L : ℝ}
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) (r t : ℝ) (n : ℕ) :
    0 ≤ conformalPartitionSum g V ν_hat r t n :=
  Finset.sum_nonneg fun τ _ ↦ Real.rpow_nonneg (conformalCylinderWeight_nonneg g V hν r τ) t

theorem conformalPartitionSum_zero_exp [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) (n : ℕ) :
    conformalPartitionSum g V ν_hat r 0 n = (Fintype.card κ : ℝ) ^ n := by
  simp [conformalPartitionSum, card_wordsOfLengthFinset]

/-- The conformal topological pressure function $h(t) = \lim_{n \to \infty} \frac{1}{n} \log
\sum_{|\omega|=n} (\|g_\omega'\|^r \hat{\nu}[\omega])^t$ defined in Lemma 2.4. -/
noncomputable def conformalPressure [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r t : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ ↦ Real.log (conformalPartitionSum g V ν_hat r t n) / (n : ℝ))

theorem conformalPressure_def [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r t : ℝ) :
    conformalPressure g V ν_hat r t =
      Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ Real.log (conformalPartitionSum g V ν_hat r t n) / (n : ℝ)) := by rfl

theorem conformalPressure_zero [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) :
    conformalPressure g V ν_hat r 0 = Real.log (Fintype.card κ : ℝ) := by
  have h : Tendsto (fun n : ℕ ↦ Real.log (conformalPartitionSum g V ν_hat r 0 n) / (n : ℝ))
      atTop (𝓝 (Real.log (Fintype.card κ : ℝ))) :=
    tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun n hn ↦ by
      dsimp only; rw [conformalPartitionSum_zero_exp, Real.log_pow,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]
  rw [conformalPressure, h.limUnder_eq]

omit [MeasurableSpace κ] in
private theorem sum_wordsOfLengthFinset_add [Fintype κ] (F : Word κ → ℝ) (m n : ℕ) :
    ∑ w ∈ wordsOfLengthFinset κ (m + n), F w =
      ∑ u ∈ wordsOfLengthFinset κ m, ∑ v ∈ wordsOfLengthFinset κ n, F (u ++ v) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ p.1 ++ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨u, v⟩ hp; simp only [Finset.mem_product, mem_wordsOfLengthFinset_iff] at hp ⊢
    rw [List.length_append, hp.1, hp.2]
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hEq
    simp only [Finset.mem_product, mem_wordsOfLengthFinset_iff] at hp₁ hp₂
    obtain ⟨hu, hv⟩ := List.append_inj hEq (hp₁.1.trans hp₂.1.symm); exact Prod.ext hu hv
  · intro w hw; rw [mem_wordsOfLengthFinset_iff] at hw
    refine ⟨(w.take m, w.drop m), ?_, List.take_append_drop m w⟩
    simp only [Finset.mem_product, mem_wordsOfLengthFinset_iff, List.length_take,
      List.length_drop, hw]; omega

private theorem bddBelow_subadditive_div {u v : ℕ → ℝ} (hsum : ∀ n, 0 ≤ u n + v n)
    (hv_le : ∀ n ≥ 1, v n ≤ (n : ℝ) * v 1) : BddBelow (range fun n : ℕ ↦ u n / (n : ℝ)) := by
  refine ⟨min 0 (-v 1), ?_⟩; rintro _ ⟨n, rfl⟩; rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact (min_le_right 0 (-v 1)).trans
      ((le_div_iff₀ (Nat.cast_pos.mpr hn1)).mpr (by linarith [hsum n, hv_le n hn1]))

private theorem subadditive_apply_le_mul_one {v : ℕ → ℝ} (hv : Subadditive v)
    {n : ℕ} (hn : 1 ≤ n) : v n ≤ (n : ℝ) * v 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    exact (hv k 1).trans ((by linarith : v k + v 1 ≤ (k : ℝ) * v 1 + v 1).trans_eq
      (by push_cast; ring))

section ConformalPressureLemma24

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {g : κ → E → E} {S V : Set E} {ν_hat : Measure (ℕ → κ)} {L c : ℝ}

theorem conformalCylinderWeight_nil [Nontrivial E] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) (r : ℝ) :
    conformalCylinderWeight g V ν_hat r [] = 1 := by
  have := hν.isProbabilityMeasure
  simp [conformalCylinderWeight, derivSupNorm_nil g hg.nonempty_V, PiNat.wordCylinder_nil]

theorem conformalCylinderWeight_pos [Nontrivial E] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) (r : ℝ) (τ : Word κ) :
    0 < conformalCylinderWeight g V ν_hat r τ :=
  mul_pos (Real.rpow_pos_of_pos (hg.derivSupNorm_pos τ) r) (hν.cylinder_pos τ)

theorem conformalCylinderWeight_le_pow (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r ξ : ℝ} (hr : 0 < r) (hξ0 : 0 ≤ ξ)
    (hξ : ∀ j, ∀ y ∈ V, ‖fderiv ℝ (g j) y‖ ≤ ξ) (τ : Word κ) :
    conformalCylinderWeight g V ν_hat r τ ≤ (ξ ^ r) ^ τ.length := by
  have := hν.isProbabilityMeasure
  have hd : (derivSupNorm g V τ) ^ r ≤ (ξ ^ τ.length) ^ r :=
    Real.rpow_le_rpow (derivSupNorm_nonneg g V τ) (hg.derivSupNorm_le_pow hξ0 hξ τ) hr.le
  have hpow : (ξ ^ τ.length) ^ r = (ξ ^ r) ^ τ.length := by
    rw [← Real.rpow_natCast ξ τ.length, ← Real.rpow_mul hξ0, mul_comm (τ.length : ℝ) r,
      Real.rpow_mul hξ0, Real.rpow_natCast]
  have hν_le : (ν_hat (PiNat.wordCylinder τ)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (measure_ne_top ν_hat univ) (measure_mono (subset_univ _))
  exact (mul_le_mul (hd.trans_eq hpow) hν_le (hν.cylinder_nonneg τ)
    (pow_nonneg (Real.rpow_nonneg hξ0 r) _)).trans_eq (mul_one _)

theorem exists_conformalCylinderWeight_exp_decay (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ τ : Word κ, conformalCylinderWeight g V ν_hat r τ ≤ θ ^ τ.length := by
  obtain ⟨ξ, hξ, hξ_lt⟩ := hg.contraction_lt_one
  refine ⟨ξ ^ r, Real.rpow_pos_of_pos hξ.1 r, Real.rpow_lt_one hξ.1.le hξ.2 hr, fun τ ↦ ?_⟩
  exact conformalCylinderWeight_le_pow hg hν hr hξ.1.le (fun j y hy ↦ (hξ_lt j y hy).le) τ

theorem conformalCylinderWeight_singleton_lt_one (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) (j : κ) :
    conformalCylinderWeight g V ν_hat r [j] < 1 := by
  obtain ⟨θ, _, hθ1, hdec⟩ := exists_conformalCylinderWeight_exp_decay hg hν hr
  exact (hdec [j]).trans_lt (by simpa using hθ1)

theorem conformalCylinderWeight_append_upper (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) (u v : Word κ) :
    conformalCylinderWeight g V ν_hat r (u ++ v) ≤
      L * (conformalCylinderWeight g V ν_hat r u * conformalCylinderWeight g V ν_hat r v) := by
  have hdu := derivSupNorm_nonneg g V u; have hdv := derivSupNorm_nonneg g V v
  have hd_up : (derivSupNorm g V (u ++ v)) ^ r ≤
      (derivSupNorm g V u) ^ r * (derivSupNorm g V v) ^ r := by
    have h1 := Real.rpow_le_rpow (derivSupNorm_nonneg g V (u ++ v))
      (hg.derivSupNorm_append_le u v) hr.le
    rwa [Real.mul_rpow hdu hdv] at h1
  exact (mul_le_mul hd_up (hν.distortion_upper u v) (hν.cylinder_nonneg (u ++ v))
    (by positivity)).trans_eq (by simp only [conformalCylinderWeight_apply]; ring)

theorem conformalCylinderWeight_append_lower (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r : ℝ} (hr : 0 < r) (u v : Word κ) :
    (c ^ r * L)⁻¹ * (conformalCylinderWeight g V ν_hat r u *
        conformalCylinderWeight g V ν_hat r v) ≤
      conformalCylinderWeight g V ν_hat r (u ++ v) := by
  have hdu := derivSupNorm_nonneg g V u; have hdv := derivSupNorm_nonneg g V v
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hd_low : (c ^ r)⁻¹ * ((derivSupNorm g V u) ^ r * (derivSupNorm g V v) ^ r) ≤
      (derivSupNorm g V (u ++ v)) ^ r := by
    have h0 := hg.le_derivSupNorm_append hc_pos hbdp u v; rw [mul_assoc] at h0
    have h1 := Real.rpow_le_rpow (by positivity) h0 hr.le
    rwa [Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (mul_nonneg hdu hdv),
      Real.inv_rpow hc_pos.le, Real.mul_rpow hdu hdv] at h1
  have hmul := mul_le_mul hd_low (hν.distortion_lower u v)
    (mul_nonneg (inv_nonneg.mpr hν.L_pos.le)
      (mul_nonneg (hν.cylinder_nonneg u) (hν.cylinder_nonneg v)))
    (Real.rpow_nonneg (derivSupNorm_nonneg g V (u ++ v)) r)
  exact (by simp only [conformalCylinderWeight_apply, mul_inv]; ring : _ = _).trans_le hmul

theorem conformalPartitionSum_zero_level [Nontrivial E] [Fintype κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L) (r t : ℝ) :
    conformalPartitionSum g V ν_hat r t 0 = 1 := by
  rw [conformalPartitionSum_def, wordsOfLengthFinset_zero, Finset.sum_singleton,
    conformalCylinderWeight_nil hg hν, Real.one_rpow]

theorem conformalPartitionSum_pos [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (r t : ℝ) (n : ℕ) : 0 < conformalPartitionSum g V ν_hat r t n := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  exact Finset.sum_pos
    (fun τ _ ↦ Real.rpow_pos_of_pos (conformalCylinderWeight_pos hg hν r τ) t)
    ⟨List.replicate n j₀, mem_wordsOfLengthFinset_iff.mpr List.length_replicate⟩

theorem conformalPartitionSum_add_lower [Fintype κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (m n : ℕ) :
    (c ^ r * L) ^ (-t) *
        (conformalPartitionSum g V ν_hat r t m * conformalPartitionSum g V ν_hat r t n) ≤
      conformalPartitionSum g V ν_hat r t (m + n) := by
  have hcL : 0 < c ^ r * L := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hc) r) hν.L_pos
  rw [conformalPartitionSum_def g V ν_hat r t (m + n), sum_wordsOfLengthFinset_add,
    conformalPartitionSum_def, conformalPartitionSum_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hwu := conformalCylinderWeight_nonneg g V hν r u
  have hwv := conformalCylinderWeight_nonneg g V hν r v
  have hlow := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hcL.le) (mul_nonneg hwu hwv))
    (conformalCylinderWeight_append_lower hg hν hc hbdp hr u v) ht
  rwa [Real.mul_rpow (inv_nonneg.mpr hcL.le) (mul_nonneg hwu hwv),
    Real.inv_rpow hcL.le, ← Real.rpow_neg hcL.le, Real.mul_rpow hwu hwv] at hlow

theorem conformalPartitionSum_add_upper [Fintype κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (m n : ℕ) :
    conformalPartitionSum g V ν_hat r t (m + n) ≤
      L ^ t * (conformalPartitionSum g V ν_hat r t m * conformalPartitionSum g V ν_hat r t n) := by
  rw [conformalPartitionSum_def g V ν_hat r t (m + n), sum_wordsOfLengthFinset_add,
    conformalPartitionSum_def, conformalPartitionSum_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hwu := conformalCylinderWeight_nonneg g V hν r u
  have hwv := conformalCylinderWeight_nonneg g V hν r v
  have hup := Real.rpow_le_rpow (conformalCylinderWeight_nonneg g V hν r (u ++ v))
    (conformalCylinderWeight_append_upper hg hν hr u v) ht
  rwa [Real.mul_rpow hν.L_pos.le (mul_nonneg hwu hwv), Real.mul_rpow hwu hwv] at hup

private theorem subadditive_log_conformalPartitionSum_upper [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L) (hc : 1 ≤ c)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    Subadditive (fun n : ℕ ↦
      Real.log (conformalPartitionSum g V ν_hat r t n) + t * Real.log (c ^ r * L)) := fun m n ↦ by
  have hcL : 0 < c ^ r * L := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hc) r) hν.L_pos
  have hL_le : L ^ t ≤ (c ^ r * L) ^ t := Real.rpow_le_rpow hν.L_pos.le
    (le_mul_of_one_le_left hν.L_pos.le (Real.one_le_rpow hc hr.le)) ht
  have hSm := conformalPartitionSum_pos hg hν r t m
  have hSn := conformalPartitionSum_pos hg hν r t n
  have hlog := Real.log_le_log (conformalPartitionSum_pos hg hν r t (m + n))
    ((conformalPartitionSum_add_upper hg hν hr ht m n).trans
      (mul_le_mul_of_nonneg_right hL_le (mul_pos hSm hSn).le))
  rw [Real.log_mul (Real.rpow_pos_of_pos hcL t).ne' (mul_pos hSm hSn).ne',
    Real.log_mul hSm.ne' hSn.ne', Real.log_rpow hcL] at hlog; dsimp only; linarith

private theorem subadditive_log_conformalPartitionSum_lower [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L) (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    Subadditive (fun n : ℕ ↦
      -Real.log (conformalPartitionSum g V ν_hat r t n) + t * Real.log (c ^ r * L)) := fun m n ↦ by
  have hcL : 0 < c ^ r * L := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hc) r) hν.L_pos
  have hSm := conformalPartitionSum_pos hg hν r t m
  have hSn := conformalPartitionSum_pos hg hν r t n
  have hlow := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hcL (-t)) (mul_pos hSm hSn))
    (conformalPartitionSum_add_lower hg hν hc hbdp hr ht m n)
  rw [Real.log_mul (Real.rpow_pos_of_pos hcL (-t)).ne' (mul_pos hSm hSn).ne',
    Real.log_mul hSm.ne' hSn.ne', Real.log_rpow hcL] at hlow; dsimp only; linarith

/-- Existence of the conformal pressure limit $h(t) = \lim_{n \to \infty} \frac{1}{n} \log
\sum_{|\omega|=n} (\|g_\omega'\|^r \hat{\nu}[\omega])^t$ in Lemma 2.4 (`\label{lemma2.4}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:353`). -/
theorem tendsto_conformalPressure [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ Real.log (conformalPartitionSum g V ν_hat r t n) / (n : ℝ))
      atTop (𝓝 (conformalPressure g V ν_hat r t)) := by
  obtain ⟨K_bdp, hK_ge1, hbdp⟩ := hg.bdp; set K := t * Real.log (K_bdp ^ r * L)
  have hK : 0 ≤ K := mul_nonneg ht (Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hK_ge1 hr.le) hν.one_le_L))
  set u : ℕ → ℝ := fun n ↦ Real.log (conformalPartitionSum g V ν_hat r t n) + K
  set v : ℕ → ℝ := fun n ↦ -Real.log (conformalPartitionSum g V ν_hat r t n) + K
  have hu : Subadditive u := subadditive_log_conformalPartitionSum_upper hg hν hK_ge1 hr ht
  have hv : Subadditive v := subadditive_log_conformalPartitionSum_lower hg hν hK_ge1 hbdp hr ht
  have hbdd_u : BddBelow (range fun n : ℕ ↦ u n / (n : ℝ)) :=
    bddBelow_subadditive_div (fun n ↦ by dsimp [u, v]; linarith)
      (fun n hn ↦ subadditive_apply_le_mul_one hv hn)
  have htK : Tendsto (fun n : ℕ ↦ K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun n : ℕ ↦ Real.log (conformalPartitionSum g V ν_hat r t n) / (n : ℝ))
      atTop (𝓝 (hu.lim - 0)) :=
    ((hu.tendsto_lim hbdd_u).sub htK).congr fun n ↦ by dsimp [u]; ring
  rw [sub_zero] at hdiff; rwa [conformalPressure, hdiff.limUnder_eq]

/-- Lemma 2.4 (`\label{lemma2.4}`, Equation (9) `\label{eq96}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:348–353`): For every $n \ge 1$ and $t \ge 0$, $e^{n
h(t)} (c^r L)^{-t} \le \sum_{|\omega|=n} (\|g_\omega'\|^r \hat{\nu}[\omega])^t \le e^{n h(t)} (c^r
L)^t$. -/
theorem lemma2_4_conformalPartitionSum_bounds [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L) (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp ((n : ℝ) * conformalPressure g V ν_hat r t) * (c ^ r * L) ^ (-t) ≤
        conformalPartitionSum g V ν_hat r t n ∧
      conformalPartitionSum g V ν_hat r t n ≤
        Real.exp ((n : ℝ) * conformalPressure g V ν_hat r t) * (c ^ r * L) ^ t := by
  have hcL_pos : 0 < c ^ r * L :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hc) r) hν.L_pos
  set K := t * Real.log (c ^ r * L)
  have hK : 0 ≤ K := mul_nonneg ht (Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hc hr.le) hν.one_le_L))
  set u : ℕ → ℝ := fun m ↦ Real.log (conformalPartitionSum g V ν_hat r t m) + K
  set v : ℕ → ℝ := fun m ↦ -Real.log (conformalPartitionSum g V ν_hat r t m) + K
  have hu : Subadditive u := subadditive_log_conformalPartitionSum_upper hg hν hc hr ht
  have hv : Subadditive v := subadditive_log_conformalPartitionSum_lower hg hν hc hbdp hr ht
  have hbdd_u : BddBelow (range fun m : ℕ ↦ u m / (m : ℝ)) :=
    bddBelow_subadditive_div (fun m ↦ by dsimp [u, v]; linarith)
      (fun m hm ↦ subadditive_apply_le_mul_one hv hm)
  have hbdd_v : BddBelow (range fun m : ℕ ↦ v m / (m : ℝ)) :=
    bddBelow_subadditive_div (fun m ↦ by dsimp [u, v]; linarith)
      (fun m hm ↦ subadditive_apply_le_mul_one hu hm)
  have htK : Tendsto (fun m : ℕ ↦ K / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht_pressure := tendsto_conformalPressure hg hν hr ht
  have hu_lim : hu.lim = conformalPressure g V ν_hat r t :=
    tendsto_nhds_unique (hu.tendsto_lim hbdd_u)
      (by simpa using (ht_pressure.add htK).congr fun m ↦ by dsimp [u]; ring)
  have hv_lim : hv.lim = -conformalPressure g V ν_hat r t :=
    tendsto_nhds_unique (hv.tendsto_lim hbdd_v)
      (by simpa using (ht_pressure.neg.add htK).congr fun m ↦ by dsimp [v]; ring)
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle_u : conformalPressure g V ν_hat r t * (n : ℝ) ≤ u n :=
    (le_div_iff₀ hn_pos).mp (hu_lim ▸ hu.lim_le_div hbdd_u hn0)
  have hle_v : -conformalPressure g V ν_hat r t * (n : ℝ) ≤ v n :=
    (le_div_iff₀ hn_pos).mp (hv_lim ▸ hv.lim_le_div hbdd_v hn0)
  have hSn_pos := conformalPartitionSum_pos hg hν r t n; refine ⟨?_, ?_⟩
  · have hexp : Real.exp ((n : ℝ) * conformalPressure g V ν_hat r t - K) ≤
        conformalPartitionSum g V ν_hat r t n := by
      rw [← Real.exp_log hSn_pos]; exact Real.exp_le_exp.mpr (by dsimp [u] at hle_u; linarith)
    exact (by rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hcL_pos]; dsimp [K]; ring_nf :
      _ = _).trans_le hexp
  · have hexp : conformalPartitionSum g V ν_hat r t n ≤
        Real.exp ((n : ℝ) * conformalPressure g V ν_hat r t + K) := by
      rw [← Real.exp_log hSn_pos]; exact Real.exp_le_exp.mpr (by dsimp [v] at hle_v; linarith)
    exact hexp.trans_eq (by rw [Real.exp_add, Real.rpow_def_of_pos hcL_pos]; dsimp [K]; ring_nf)

/-- Lemma 2.4 (`\label{lemma2.4}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:353–356`): When $k_r
\ge 0$ satisfies $h(k_r / (r + k_r)) = 0$, for every $n \ge 1$, $(c^r L)^{-k_r / (r + k_r)} \le
\sum_{|\omega|=n} (\|g_\omega'\|^r \hat{\nu}[\omega])^{k_r / (r + k_r)} \le (c^r L)^{k_r / (r +
k_r)}$. -/
theorem lemma2_4_conformalPartitionSum_at_root [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L) (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r k_r : ℝ} (hr : 0 < r) (hk : 0 ≤ k_r)
    (hroot : conformalPressure g V ν_hat r (k_r / (r + k_r)) = 0) {n : ℕ} (hn : 1 ≤ n) :
    (c ^ r * L) ^ (-(k_r / (r + k_r))) ≤
        conformalPartitionSum g V ν_hat r (k_r / (r + k_r)) n ∧
      conformalPartitionSum g V ν_hat r (k_r / (r + k_r)) n ≤
        (c ^ r * L) ^ (k_r / (r + k_r)) := by
  have ht : 0 ≤ k_r / (r + k_r) := div_nonneg hk (by linarith)
  simpa [hroot] using lemma2_4_conformalPartitionSum_bounds hg hν hc hbdp hr ht hn

end ConformalPressureLemma24

/-! ### 2. Bi-Lipschitz Dimension Roots $d_r$ and $l_r$ -/

/-- The unique dimension root $d \ge 0$ satisfying $\sum_{i \in \iota} (p_i w_i^r)^{\frac{d}{r + d}}
= 1$ (Theorem 3.1, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:375, 380`: $d_r =
\mathrm{biLipschitzDimRoot}\ p\ a\ r$ and $l_r = \mathrm{biLipschitzDimRoot}\ p\ b\ r$). -/
noncomputable def biLipschitzDimRoot [Fintype ι] (p w : ι → ℝ) (r : ℝ) : ℝ :=
  r * similarityDim (fun i ↦ p i * (w i) ^ r) / (1 - similarityDim (fun i ↦ p i * (w i) ^ r))

theorem biLipschitzDimRoot_def [Fintype ι] (p w : ι → ℝ) (r : ℝ) :
    biLipschitzDimRoot p w r = r * similarityDim (fun i ↦ p i * (w i) ^ r) /
      (1 - similarityDim (fun i ↦ p i * (w i) ^ r)) := by rfl

theorem sum_mul_rpow_lt_one_of_isCondensationWeights [Fintype ι] {p₀ : ℝ} {p w : ι → ℝ}
    (hp : IsCondensationWeights p₀ p) (hw0 : ∀ i, 0 < w i) (hw1 : ∀ i, w i < 1)
    {r : ℝ} (hr : 0 < r) : ∑ i : ι, p i * (w i) ^ r < 1 := by
  have hle : ∑ i : ι, p i * (w i) ^ r ≤ ∑ i : ι, p i := Finset.sum_le_sum fun i _ ↦
    (mul_le_mul_of_nonneg_left (Real.rpow_le_one (hw0 i).le (hw1 i).le hr.le)
      (hp.p_nonneg i)).trans_eq (mul_one _)
  linarith [hp.sum_eq_one, hp.p₀_pos]

private theorem mul_rpow_pos_and_lt_one [Fintype ι] {p w : ι → ℝ} {r : ℝ}
    (hp0 : ∀ i, 0 < p i) (hw0 : ∀ i, 0 < w i) (hsum : ∑ i : ι, p i * (w i) ^ r < 1) :
    (∀ i, 0 < p i * (w i) ^ r) ∧ ∀ i, p i * (w i) ^ r < 1 := by
  have hq0 : ∀ i, 0 < p i * (w i) ^ r := fun i ↦ mul_pos (hp0 i) (Real.rpow_pos_of_pos (hw0 i) r)
  exact ⟨hq0, fun i ↦ (Finset.single_le_sum (fun j _ ↦ (hq0 j).le)
    (Finset.mem_univ i)).trans_lt hsum⟩

private theorem similarityDim_mul_rpow_lt_one [Fintype ι] [Nonempty ι] {p w : ι → ℝ} {r : ℝ}
    (hp0 : ∀ i, 0 < p i) (hw0 : ∀ i, 0 < w i) (hsum : ∑ i : ι, p i * (w i) ^ r < 1) :
    similarityDim (fun i ↦ p i * (w i) ^ r) < 1 := by
  obtain ⟨hq0, hq1⟩ := mul_rpow_pos_and_lt_one hp0 hw0 hsum
  have hanti := strictAnti_similarityPressure (I := Finset.univ) Finset.univ_nonempty
    (fun i _ ↦ hq0 i) (fun i _ ↦ hq1 i)
  by_contra! hge; have hle := hanti.antitone hge
  rw [similarityPressure_apply, sum_rpow_similarityDim_eq_one hq0 hq1,
    similarityPressure_apply] at hle
  simp only [Real.rpow_one] at hle; linarith

theorem biLipschitzDimRoot_nonneg [Fintype ι] [Nonempty ι] {p w : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hp0 : ∀ i, 0 < p i) (hw0 : ∀ i, 0 < w i) (hsum : ∑ i : ι, p i * (w i) ^ r < 1) :
    0 ≤ biLipschitzDimRoot p w r := by
  rw [biLipschitzDimRoot_def]; have hlt := similarityDim_mul_rpow_lt_one hp0 hw0 hsum
  exact div_nonneg (mul_nonneg hr.le (similarityDim_nonneg _)) (by linarith)

theorem biLipschitzDimRoot_pos [Fintype ι] {p w : ι → ℝ} {r : ℝ} (hcard : 2 ≤ Fintype.card ι)
    (hr : 0 < r) (hp0 : ∀ i, 0 < p i) (hw0 : ∀ i, 0 < w i) (hsum : ∑ i : ι, p i * (w i) ^ r < 1) :
    0 < biLipschitzDimRoot p w r := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hq0, hq1⟩ := mul_rpow_pos_and_lt_one hp0 hw0 hsum
  rw [biLipschitzDimRoot_def]; have hlt := similarityDim_mul_rpow_lt_one hp0 hw0 hsum
  exact div_pos (mul_pos hr (similarityDim_pos hcard hq0 hq1)) (by linarith)

theorem biLipschitzDimRoot_div_add_eq_similarityDim [Fintype ι] [Nonempty ι] {p w : ι → ℝ} {r : ℝ}
    (hr : 0 < r) (hp0 : ∀ i, 0 < p i) (hw0 : ∀ i, 0 < w i) (hsum : ∑ i : ι, p i * (w i) ^ r < 1) :
    biLipschitzDimRoot p w r / (r + biLipschitzDimRoot p w r) =
      similarityDim (fun i ↦ p i * (w i) ^ r) := by
  set t₀ := similarityDim (fun i ↦ p i * (w i) ^ r)
  have hlt : t₀ < 1 := similarityDim_mul_rpow_lt_one hp0 hw0 hsum
  have h1 : 1 - t₀ ≠ 0 := by linarith
  have hr0 : r ≠ 0 := hr.ne'; rw [biLipschitzDimRoot_def]
  change (r * t₀ / (1 - t₀)) / (r + r * t₀ / (1 - t₀)) = t₀; field_simp; ring

/-- The defining equation $\sum_{i \in \iota} (p_i w_i^r)^{\frac{d}{r + d}} = 1$ for $d =
\mathrm{biLipschitzDimRoot}\ p\ w\ r$ (Theorem 3.1,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:375, 380`). -/
theorem sum_rpow_biLipschitzDimRoot_eq_one [Fintype ι] [Nonempty ι]
    {p w : ι → ℝ} {r : ℝ} (hr : 0 < r) (hp0 : ∀ i, 0 < p i) (hw0 : ∀ i, 0 < w i)
    (hsum : ∑ i : ι, p i * (w i) ^ r < 1) : ∑ i : ι, (p i * (w i) ^ r) ^
      (biLipschitzDimRoot p w r / (r + biLipschitzDimRoot p w r)) = 1 := by
  obtain ⟨hq0, hq1⟩ := mul_rpow_pos_and_lt_one hp0 hw0 hsum
  rw [biLipschitzDimRoot_div_add_eq_similarityDim hr hp0 hw0 hsum]
  exact sum_rpow_similarityDim_eq_one hq0 hq1

/-- Uniqueness of `biLipschitzDimRoot`: any $d \ge 0$ satisfying $\sum_{i \in \iota} (p_i
w_i^r)^{\frac{d}{r + d}} = 1$ equals `biLipschitzDimRoot p w r`. -/
theorem eq_biLipschitzDimRoot_of_sum_rpow_eq_one [Fintype ι] [Nonempty ι]
    {p w : ι → ℝ} {r d : ℝ} (hr : 0 < r) (hp0 : ∀ i, 0 < p i) (hw0 : ∀ i, 0 < w i)
    (hsum : ∑ i : ι, p i * (w i) ^ r < 1) (hd : 0 ≤ d)
    (heq : ∑ i : ι, (p i * (w i) ^ r) ^ (d / (r + d)) = 1) : d = biLipschitzDimRoot p w r := by
  obtain ⟨hq0, hq1⟩ := mul_rpow_pos_and_lt_one hp0 hw0 hsum; have hrd : 0 < r + d := by linarith
  have hdiv : d / (r + d) = similarityDim (fun i ↦ p i * (w i) ^ r) :=
    eq_similarityDim_of_sum_rpow_eq_one hq0 hq1 (div_nonneg hd hrd.le) heq
  have hlt := similarityDim_mul_rpow_lt_one hp0 hw0 hsum
  rw [div_eq_iff hrd.ne'] at hdiv; rw [biLipschitzDimRoot_def, eq_div_iff (by linarith)]; linarith

/-- For $s > \mathrm{biLipschitzDimRoot}\ p\ w\ r$, $\sum_{i \in \iota} (p_i w_i^r)^{\frac{s}{r +
s}} < 1$ (Proposition 3.5, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:452`). -/
theorem sum_rpow_lt_one_of_gt_biLipschitzDimRoot [Fintype ι] [Nonempty ι] {p w : ι → ℝ} {r s : ℝ}
    (hr : 0 < r) (hp0 : ∀ i, 0 < p i) (hw0 : ∀ i, 0 < w i) (hsum : ∑ i : ι, p i * (w i) ^ r < 1)
    (hs : biLipschitzDimRoot p w r < s) : ∑ i : ι, (p i * (w i) ^ r) ^ (s / (r + s)) < 1 := by
  obtain ⟨hq0, hq1⟩ := mul_rpow_pos_and_lt_one hp0 hw0 hsum; set d := biLipschitzDimRoot p w r
  have hd0 : 0 ≤ d := biLipschitzDimRoot_nonneg hr hp0 hw0 hsum
  have hlt_div : d / (r + d) < s / (r + s) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h := strictAnti_similarityPressure (I := Finset.univ) Finset.univ_nonempty
    (fun i _ ↦ hq0 i) (fun i _ ↦ hq1 i) hlt_div
  rw [similarityPressure_apply, similarityPressure_apply] at h; dsimp [d] at h
  rwa [sum_rpow_biLipschitzDimRoot_eq_one hr hp0 hw0 hsum] at h

/-- For $0 \le s < \mathrm{biLipschitzDimRoot}\ p\ w\ r$, $1 < \sum_{i \in \iota} (p_i
w_i^r)^{\frac{s}{r + s}}$. -/
theorem one_lt_sum_rpow_of_lt_biLipschitzDimRoot [Fintype ι] [Nonempty ι]
    {p w : ι → ℝ} {r s : ℝ} (hr : 0 < r) (hp0 : ∀ i, 0 < p i) (hw0 : ∀ i, 0 < w i)
    (hsum : ∑ i : ι, p i * (w i) ^ r < 1) (hs0 : 0 ≤ s) (hs : s < biLipschitzDimRoot p w r) :
    1 < ∑ i : ι, (p i * (w i) ^ r) ^ (s / (r + s)) := by
  obtain ⟨hq0, hq1⟩ := mul_rpow_pos_and_lt_one hp0 hw0 hsum; set d := biLipschitzDimRoot p w r
  have hd0 : 0 ≤ d := biLipschitzDimRoot_nonneg hr hp0 hw0 hsum
  have hlt_div : s / (r + s) < d / (r + d) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h := strictAnti_similarityPressure (I := Finset.univ) Finset.univ_nonempty
    (fun i _ ↦ hq0 i) (fun i _ ↦ hq1 i) hlt_div
  rw [similarityPressure_apply, similarityPressure_apply] at h; dsimp [d] at h
  rwa [sum_rpow_biLipschitzDimRoot_eq_one hr hp0 hw0 hsum] at h

/-- Monotonicity of `biLipschitzDimRoot`: if $a_i \le b_i$ for all $i \in \iota$, then $d_r =
\mathrm{biLipschitzDimRoot}\ p\ a\ r \le \mathrm{biLipschitzDimRoot}\ p\ b\ r = l_r$. -/
theorem biLipschitzDimRoot_mono [Fintype ι] [Nonempty ι] {p a b : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hp0 : ∀ i, 0 < p i) (ha0 : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    (hsum_b : ∑ i : ι, p i * (b i) ^ r < 1) :
    biLipschitzDimRoot p a r ≤ biLipschitzDimRoot p b r := by
  have hb0 : ∀ i, 0 < b i := fun i ↦ (ha0 i).trans_le (hab i)
  have hsum_a : ∑ i : ι, p i * (a i) ^ r < 1 := lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha0 i).le (hab i) hr.le) (hp0 i).le) hsum_b
  by_contra! hlt; have h1 := sum_rpow_lt_one_of_gt_biLipschitzDimRoot hr hp0 hb0 hsum_b hlt
  have h2 := sum_rpow_biLipschitzDimRoot_eq_one hr hp0 ha0 hsum_a
  have hda : 0 ≤ biLipschitzDimRoot p a r := biLipschitzDimRoot_nonneg hr hp0 ha0 hsum_a
  have ht : 0 ≤ biLipschitzDimRoot p a r / (r + biLipschitzDimRoot p a r) :=
    div_nonneg hda (by linarith)
  have hle : ∑ i : ι, (p i * (a i) ^ r) ^
      (biLipschitzDimRoot p a r / (r + biLipschitzDimRoot p a r)) ≤ ∑ i : ι, (p i * (b i) ^ r) ^
      (biLipschitzDimRoot p a r / (r + biLipschitzDimRoot p a r)) :=
    Finset.sum_le_sum fun i _ ↦
      Real.rpow_le_rpow (mul_nonneg (hp0 i).le (Real.rpow_nonneg (ha0 i).le r))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha0 i).le (hab i) hr.le) (hp0 i).le) ht
  linarith

/-! ### 3. Unconditional Pressure Properties and Conformal Dimension Root `conformalDimRoot` -/

/-- Minimum single-symbol conformal cylinder weight $\xi_1 = \min_{j \in \kappa} w([j])$. -/
noncomputable def minConformalSingletonWeight [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] [Nonempty κ] (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ))
    (r : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : κ ↦ conformalCylinderWeight g V ν_hat r [j])

theorem minConformalSingletonWeight_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] [Nonempty κ] (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ))
    (r : ℝ) (j : κ) :
    minConformalSingletonWeight g V ν_hat r ≤ conformalCylinderWeight g V ν_hat r [j] :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- The unique positive conformal dimension root $k_r > 0$ satisfying Equation (8),
$h(k_r / (r + k_r)) = 0$ (defaults to `0` when no unique positive root exists). -/
noncomputable def conformalDimRoot [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r : ℝ) : ℝ := by
  classical
  exact if h : ∃! k_r : ℝ, 0 < k_r ∧ conformalPressure g V ν_hat r (k_r / (r + k_r)) = 0
    then h.choose else 0

omit [MeasurableSpace κ] in
theorem mem_wordCylinder_iff_seqRestrict_eq (w : Word κ) (σ : ℕ → κ) :
    σ ∈ PiNat.wordCylinder w ↔ seqRestrict σ w.length = w := by
  induction w generalizing σ with
  | nil => simp
  | cons a v ih =>
    simp only [PiNat.mem_wordCylinder_iff, List.length_cons, seqRestrict_succ,
      List.cons.injEq, ← ih (seqShift σ)]
    refine ⟨fun h ↦ ⟨h 0 (Nat.zero_lt_succ _), fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)⟩,
      fun ⟨h0, hv⟩ i hi ↦ ?_⟩
    cases i with | zero => exact h0 | succ k => exact hv k (Nat.lt_of_succ_lt_succ hi)

private theorem sum_wordCylinder_toReal_eq_one [Fintype κ] [MeasurableSingletonClass κ]
    (ν_hat : Measure (ℕ → κ)) [IsProbabilityMeasure ν_hat] (n : ℕ) :
    ∑ τ ∈ wordsOfLengthFinset κ n, (ν_hat (PiNat.wordCylinder τ)).toReal = 1 := by
  have hunion : (⋃ τ ∈ wordsOfLengthFinset κ n, PiNat.wordCylinder τ) = (univ : Set (ℕ → κ)) := by
    ext ω; simp only [mem_iUnion, mem_wordsOfLengthFinset_iff, mem_wordCylinder_iff_seqRestrict_eq,
      mem_univ, iff_true]
    exact ⟨seqRestrict ω n, length_seqRestrict ω n, by rw [length_seqRestrict]⟩
  have hdisj : (wordsOfLengthFinset κ n : Set (Word κ)).PairwiseDisjoint PiNat.wordCylinder := by
    intro τ₁ hτ₁ τ₂ hτ₂ hne
    rw [Finset.mem_coe, mem_wordsOfLengthFinset_iff] at hτ₁ hτ₂
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    rw [mem_wordCylinder_iff_seqRestrict_eq] at h₁ h₂; rw [← h₁, hτ₁, ← hτ₂, h₂]
  have hsum := measure_biUnion_finset (μ := ν_hat) hdisj
    (fun τ _ ↦ PiNat.measurableSet_wordCylinder τ)
  rw [hunion, measure_univ] at hsum
  have htr := congr_arg ENNReal.toReal hsum.symm
  rwa [ENNReal.toReal_sum (fun τ _ ↦ measure_ne_top ν_hat _), ENNReal.toReal_one] at htr

section ConformalDimRootSection

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {g : κ → E → E} {S V : Set E} {ν_hat : Measure (ℕ → κ)} {L c : ℝ}

theorem minConformalSingletonWeight_pos [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L) (r : ℝ) :
    0 < minConformalSingletonWeight g V ν_hat r :=
  (Finset.lt_inf'_iff _).mpr fun j _ ↦ conformalCylinderWeight_pos hg hν r [j]

theorem minConformalSingletonWeight_lt_one [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) : minConformalSingletonWeight g V ν_hat r < 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  exact (minConformalSingletonWeight_le g V ν_hat r j₀).trans_lt
    (conformalCylinderWeight_singleton_lt_one hg hν hr j₀)

theorem exists_conformalCylinderWeight_ge_pow [Nontrivial E] [Finite κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ τ : Word κ,
      α ^ τ.length ≤ conformalCylinderWeight g V ν_hat r τ := by
  cases nonempty_fintype κ; obtain ⟨K_bdp, hK_ge1, hbdp⟩ := hg.bdp
  have hcL : 0 < K_bdp ^ r * L :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hK_ge1) r) hν.L_pos
  set α := min 1 ((K_bdp ^ r * L)⁻¹ * minConformalSingletonWeight g V ν_hat r)
  have hα_pos : 0 < α := lt_min zero_lt_one
    (mul_pos (inv_pos.mpr hcL) (minConformalSingletonWeight_pos hg hν r))
  refine ⟨α, hα_pos, min_le_left _ _, fun τ ↦ ?_⟩
  induction τ with
  | nil => rw [List.length_nil, pow_zero, conformalCylinderWeight_nil hg hν]
  | cons j u ih =>
    rw [List.length_cons, pow_succ]
    have hα_le : α ≤ (K_bdp ^ r * L)⁻¹ * conformalCylinderWeight g V ν_hat r [j] :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
        (minConformalSingletonWeight_le g V ν_hat r j) (inv_nonneg.mpr hcL.le))
    exact ((mul_le_mul ih hα_le hα_pos.le (conformalCylinderWeight_nonneg g V hν r u)).trans_eq
      (by ring)).trans (conformalCylinderWeight_append_lower hg hν hK_ge1 hbdp hr [j] u)

/-- Unconditional negativity of the conformal pressure at $t = 1$: since every branch contracts
derivatives by $\xi < 1$ and $\hat{\nu}$ is a probability measure, $h(1) \le r \log \xi < 0$. -/
theorem conformalPressure_one_lt_zero [Nontrivial E] [Fintype κ] [Nonempty κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) :
    conformalPressure g V ν_hat r 1 < 0 := by
  have := hν.isProbabilityMeasure; obtain ⟨ξ, hξ, hξ_lt⟩ := hg.contraction_lt_one
  have hξ_le : ∀ j, ∀ y ∈ V, ‖fderiv ℝ (g j) y‖ ≤ ξ := fun j y hy ↦ (hξ_lt j y hy).le
  have hS_le : ∀ n : ℕ, conformalPartitionSum g V ν_hat r 1 n ≤ (ξ ^ r) ^ n := fun n ↦ by
    rw [conformalPartitionSum_def]
    calc
      ∑ τ ∈ wordsOfLengthFinset κ n, (conformalCylinderWeight g V ν_hat r τ) ^ (1 : ℝ)
        = ∑ τ ∈ wordsOfLengthFinset κ n, conformalCylinderWeight g V ν_hat r τ := by
            simp only [Real.rpow_one]
      _ ≤ ∑ τ ∈ wordsOfLengthFinset κ n, (ξ ^ r) ^ n * (ν_hat (PiNat.wordCylinder τ)).toReal := by
            refine Finset.sum_le_sum fun τ hτ ↦ ?_; rw [mem_wordsOfLengthFinset_iff] at hτ
            rw [conformalCylinderWeight_apply]
            have hd : (derivSupNorm g V τ) ^ r ≤ (ξ ^ r) ^ n := by
              have h1 := Real.rpow_le_rpow (derivSupNorm_nonneg g V τ)
                (hτ ▸ hg.derivSupNorm_le_pow hξ.1.le hξ_le τ) hr.le
              rwa [← Real.rpow_natCast ξ n, ← Real.rpow_mul hξ.1.le, mul_comm (n : ℝ) r,
                Real.rpow_mul hξ.1.le, Real.rpow_natCast] at h1
            exact mul_le_mul_of_nonneg_right hd (hν.cylinder_nonneg τ)
      _ = (ξ ^ r) ^ n * ∑ τ ∈ wordsOfLengthFinset κ n, (ν_hat (PiNat.wordCylinder τ)).toReal :=
            (Finset.mul_sum _ _ _).symm
      _ = (ξ ^ r) ^ n := by rw [sum_wordCylinder_toReal_eq_one ν_hat n, mul_one]
  have hle : conformalPressure g V ν_hat r 1 ≤ r * Real.log ξ := by
    refine le_of_tendsto (tendsto_conformalPressure hg hν hr zero_le_one) <|
      (eventually_ne_atTop 0).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlog := Real.log_le_log (conformalPartitionSum_pos hg hν r 1 n) (hS_le n)
    rw [Real.log_pow, Real.log_rpow hξ.1] at hlog
    rw [div_le_iff₀ hn_pos]; exact hlog.trans_eq (by ring)
  exact hle.trans_lt (mul_neg_of_pos_of_neg hr (Real.log_neg hξ.1 hξ.2))

theorem conformalPressure_sub_bounds_of_exp_decay [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r C₀ θ : ℝ} (hr : 0 < r) (hC₀ : 0 < C₀) (hθ0 : 0 < θ)
    (hdecay : ∀ τ : Word κ, conformalCylinderWeight g V ν_hat r τ ≤ C₀ * θ ^ τ.length)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    conformalPressure g V ν_hat r t₂ ≤
      conformalPressure g V ν_hat r t₁ + (t₂ - t₁) * Real.log θ := by
  have hdt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
  have hS_le : ∀ n : ℕ, conformalPartitionSum g V ν_hat r t₂ n ≤
      (C₀ * θ ^ n) ^ (t₂ - t₁) * conformalPartitionSum g V ν_hat r t₁ n := fun n ↦ by
    rw [conformalPartitionSum_def, conformalPartitionSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ hτ ↦ ?_; rw [mem_wordsOfLengthFinset_iff] at hτ
    have hw_pos := conformalCylinderWeight_pos hg hν r τ
    rw [show (conformalCylinderWeight g V ν_hat r τ) ^ t₂ =
      (conformalCylinderWeight g V ν_hat r τ) ^ (t₂ - t₁) *
        (conformalCylinderWeight g V ν_hat r τ) ^ t₁ by rw [← Real.rpow_add hw_pos, sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw_pos.le (hτ ▸ hdecay τ) hdt)
      (Real.rpow_nonneg hw_pos.le t₁)
  have hlim₁ := tendsto_conformalPressure hg hν hr ht₁
  have hrhs : Tendsto (fun n : ℕ ↦ Real.log (conformalPartitionSum g V ν_hat r t₁ n) / (n : ℝ) +
        (t₂ - t₁) * Real.log C₀ / (n : ℝ) + (t₂ - t₁) * Real.log θ) atTop
      (𝓝 (conformalPressure g V ν_hat r t₁ + (t₂ - t₁) * Real.log θ)) := by
    simpa using (hlim₁.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).add
      tendsto_const_nhds
  refine le_of_tendsto_of_tendsto (tendsto_conformalPressure hg hν hr (ht₁.trans ht₁₂)) hrhs <|
    (eventually_ne_atTop 0).mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hCθ_pos : 0 < C₀ * θ ^ n := mul_pos hC₀ (pow_pos hθ0 n)
  have hSn₁_pos := conformalPartitionSum_pos hg hν r t₁ n
  have hlog := Real.log_le_log (conformalPartitionSum_pos hg hν r t₂ n) (hS_le n)
  rw [Real.log_mul (Real.rpow_pos_of_pos hCθ_pos _).ne' hSn₁_pos.ne',
    Real.log_rpow hCθ_pos, Real.log_mul hC₀.ne' (pow_pos hθ0 n).ne', Real.log_pow] at hlog
  dsimp only; rw [div_le_iff₀ hn_pos]; exact hlog.trans_eq (by field_simp [hn_pos.ne']; ring)

theorem conformalPressure_ge_sub_of_ge_pow [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r α : ℝ} (hr : 0 < r) (hα0 : 0 < α)
    (hlow : ∀ τ : Word κ, α ^ τ.length ≤ conformalCylinderWeight g V ν_hat r τ)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    conformalPressure g V ν_hat r t₁ + (t₂ - t₁) * Real.log α ≤
      conformalPressure g V ν_hat r t₂ := by
  have hdt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
  have hS_ge : ∀ n : ℕ, (α ^ n) ^ (t₂ - t₁) * conformalPartitionSum g V ν_hat r t₁ n ≤
      conformalPartitionSum g V ν_hat r t₂ n := fun n ↦ by
    rw [conformalPartitionSum_def, conformalPartitionSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ hτ ↦ ?_; rw [mem_wordsOfLengthFinset_iff] at hτ
    have hw_pos := conformalCylinderWeight_pos hg hν r τ
    rw [show (conformalCylinderWeight g V ν_hat r τ) ^ t₂ =
      (conformalCylinderWeight g V ν_hat r τ) ^ (t₂ - t₁) *
        (conformalCylinderWeight g V ν_hat r τ) ^ t₁ by rw [← Real.rpow_add hw_pos, sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (pow_nonneg hα0.le n) (hτ ▸ hlow τ) hdt)
      (Real.rpow_nonneg hw_pos.le t₁)
  refine le_of_tendsto_of_tendsto ((tendsto_conformalPressure hg hν hr ht₁).add tendsto_const_nhds)
    (tendsto_conformalPressure hg hν hr (ht₁.trans ht₁₂)) <|
    (eventually_ne_atTop 0).mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hαn_pos : 0 < α ^ n := pow_pos hα0 n; have hSn₁_pos := conformalPartitionSum_pos hg hν r t₁ n
  have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hαn_pos _) hSn₁_pos) (hS_ge n)
  rw [Real.log_mul (Real.rpow_pos_of_pos hαn_pos _).ne' hSn₁_pos.ne',
    Real.log_rpow hαn_pos, Real.log_pow] at hlog
  dsimp only; rw [le_div_iff₀ hn_pos]
  exact (by field_simp [hn_pos.ne']; ring : _ = _).trans_le hlog

/-- Strict anti-monotonicity of the conformal pressure function $h(t)$ on $[0, \infty)$. -/
theorem conformalPressure_strictAntiOn [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) : StrictAntiOn (conformalPressure g V ν_hat r) (Ici 0) := by
  obtain ⟨θ, hθ0, hθ1, hdecay⟩ := exists_conformalCylinderWeight_exp_decay hg hν hr
  intro t₁ ht₁ t₂ _ ht₁₂
  have hle := conformalPressure_sub_bounds_of_exp_decay hg hν hr zero_lt_one hθ0
    (fun τ ↦ by simpa using hdecay τ) ht₁ ht₁₂.le
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht₁₂) (Real.log_neg hθ0 hθ1)]

/-- Continuity of the conformal pressure function $h(t)$ on $[0, \infty)$. -/
theorem conformalPressure_continuousOn [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r : ℝ} (hr : 0 < r) : ContinuousOn (conformalPressure g V ν_hat r) (Ici 0) := by
  obtain ⟨θ, hθ0, hθ1, hdecay⟩ := exists_conformalCylinderWeight_exp_decay hg hν hr
  obtain ⟨α, hα0, hα1, hlow⟩ := exists_conformalCylinderWeight_ge_pow hg hν hr
  set M := -Real.log α + 1; have hlogα : Real.log α ≤ 0 := Real.log_nonpos hα0.le hα1
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hle_case : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |conformalPressure g V ν_hat r b - conformalPressure g V ν_hat r a| ≤ M * |b - a| := by
    intro a b ha hab
    have hup := conformalPressure_sub_bounds_of_exp_decay hg hν hr zero_lt_one hθ0
      (fun τ ↦ by simpa using hdecay τ) ha hab
    have hdn := conformalPressure_ge_sub_of_ge_pow hg hν hr hα0 hlow ha hab
    have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
    rw [abs_of_nonpos (by nlinarith), abs_of_nonneg (sub_nonneg.mpr hab)]; dsimp [M]; nlinarith
  rw [Metric.continuousOn_iff]; intro t₁ ht₁ ε hε
  refine ⟨ε / M, div_pos hε hM_pos, fun t₂ ht₂ hdist ↦ ?_⟩; rw [Real.dist_eq] at hdist ⊢
  have hlip : |conformalPressure g V ν_hat r t₂ - conformalPressure g V ν_hat r t₁| ≤
      M * |t₂ - t₁| := by
    rcases le_total t₁ t₂ with h12 | h21
    · exact hle_case t₁ t₂ ht₁ h12
    · rw [abs_sub_comm (conformalPressure g V ν_hat r t₂), abs_sub_comm t₂ t₁]
      exact hle_case t₂ t₁ ht₂ h21
  exact hlip.trans_lt ((mul_lt_mul_of_pos_left hdist hM_pos).trans_eq
    (mul_div_cancel₀ ε hM_pos.ne'))

/-- When $k_r \ge 0$ satisfies $h(k_r / (r + k_r)) = 0$, for every $s > k_r$ we have $h(s / (r +
s)) < 0$ (used in Proposition 3.5, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:456–463`). -/
theorem conformalPressure_neg_of_gt [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r k_r s : ℝ} (hr : 0 < r) (hk : 0 ≤ k_r)
    (hroot : conformalPressure g V ν_hat r (k_r / (r + k_r)) = 0) (hs : k_r < s) :
    conformalPressure g V ν_hat r (s / (r + s)) < 0 := by
  have ht₀ : 0 ≤ k_r / (r + k_r) := div_nonneg hk (by linarith)
  have hlt : k_r / (r + k_r) < s / (r + s) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h := conformalPressure_strictAntiOn hg hν hr (mem_Ici.mpr ht₀)
    (mem_Ici.mpr (ht₀.trans hlt.le)) hlt
  rwa [hroot] at h

/-- When $k_r > 0$ satisfies $h(k_r / (r + k_r)) = 0$, for every $0 \le s < k_r$ we have $0 < h(s
/ (r + s))$. -/
theorem conformalPressure_pos_of_lt [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r k_r s : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s) (hs : s < k_r)
    (hroot : conformalPressure g V ν_hat r (k_r / (r + k_r)) = 0) :
    0 < conformalPressure g V ν_hat r (s / (r + s)) := by
  have hk : 0 < k_r := hs0.trans_lt hs; have ht₀ : 0 < k_r / (r + k_r) := div_pos hk (by linarith)
  have hlt : s / (r + s) < k_r / (r + k_r) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h := conformalPressure_strictAntiOn hg hν hr
    (mem_Ici.mpr (div_nonneg hs0 (by linarith))) (mem_Ici.mpr ht₀.le) hlt
  rwa [hroot] at h

/-- Uniqueness of the root $k_r \ge 0$ of $h(k_r / (r + k_r)) = 0$ in Lemma 2.3. -/
theorem eq_of_conformalPressure_div_add_eq_zero [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r k₁ k₂ : ℝ} (hr : 0 < r) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (h₁ : conformalPressure g V ν_hat r (k₁ / (r + k₁)) = 0)
    (h₂ : conformalPressure g V ν_hat r (k₂ / (r + k₂)) = 0) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · linarith [conformalPressure_neg_of_gt hg hν hr hk₁ h₁ hlt]
  · rfl
  · linarith [conformalPressure_pos_of_lt hg hν hr hk₂ hgt h₁]

/-- Unconditional existence and uniqueness of the root $k_r > 0$ satisfying Equation (8),
$\lim_{n \to \infty} \frac{1}{n} \log \sum_{|\omega|=n} (\|g_\omega'\|^r
\hat{\nu}[\omega])^{\frac{k_r}{r + k_r}} = 0$. -/
theorem existsUnique_conformalDimRoot [Nontrivial E] [Fintype κ] [Nontrivial κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) :
    ∃! k_r : ℝ, 0 < k_r ∧ conformalPressure g V ν_hat r (k_r / (r + k_r)) = 0 := by
  have hcont : ContinuousOn (conformalPressure g V ν_hat r) (Icc 0 1) :=
    (conformalPressure_continuousOn hg hν hr).mono Icc_subset_Ici_self
  have hcard : 2 ≤ Fintype.card κ := Fintype.one_lt_card
  have h0 : 0 < conformalPressure g V ν_hat r 0 := by
    rw [conformalPressure_zero]; exact Real.log_pos (by exact_mod_cast hcard)
  have h1 : conformalPressure g V ν_hat r 1 < 0 := conformalPressure_one_lt_zero hg hν hr
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' zero_le_one hcont ⟨h1.le, h0.le⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h ↦ by linarith [h.symm ▸ ht₀_eq]
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.2 fun h ↦ by linarith [h ▸ ht₀_eq]
  set k_r := r * t₀ / (1 - t₀); have hk_pos : 0 < k_r := div_pos (mul_pos hr ht₀_pos) (by linarith)
  have hdiv : k_r / (r + k_r) = t₀ := by
    have hden : r + k_r ≠ 0 := by linarith
    rw [div_eq_iff hden]
    dsimp [k_r]
    have h10 : 1 - t₀ ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨k_r, ⟨hk_pos, hdiv.symm ▸ ht₀_eq⟩, fun k' ⟨hk'_pos, hk'_eq⟩ ↦ ?_⟩
  exact (eq_of_conformalPressure_div_add_eq_zero hg hν hr hk_pos.le hk'_pos.le
    (hdiv.symm ▸ ht₀_eq) hk'_eq).symm

theorem conformalDimRoot_pos [Nontrivial E] [Fintype κ] [Nontrivial κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) :
    0 < conformalDimRoot g V ν_hat r := by
  classical
  have hex := existsUnique_conformalDimRoot hg hν hr
  simp only [conformalDimRoot, hex, ↓reduceDIte]; exact hex.choose_spec.1.1

theorem conformalPressure_conformalDimRoot [Nontrivial E] [Fintype κ] [Nontrivial κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) :
    conformalPressure g V ν_hat r
      (conformalDimRoot g V ν_hat r / (r + conformalDimRoot g V ν_hat r)) = 0 := by
  classical
  have hex := existsUnique_conformalDimRoot hg hν hr
  simp only [conformalDimRoot, hex, ↓reduceDIte]; exact hex.choose_spec.1.2

theorem eq_conformalDimRoot_of_conformalPressure_eq_zero [Nontrivial E] [Fintype κ] [Nontrivial κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r k_r : ℝ} (hr : 0 < r) (hk : 0 ≤ k_r)
    (hroot : conformalPressure g V ν_hat r (k_r / (r + k_r)) = 0) :
    k_r = conformalDimRoot g V ν_hat r :=
  eq_of_conformalPressure_div_add_eq_zero hg hν hr hk
    (conformalDimRoot_pos hg hν hr).le hroot (conformalPressure_conformalDimRoot hg hν hr)

theorem conformalPressure_neg_of_gt_conformalDimRoot [Nontrivial E] [Fintype κ] [Nontrivial κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r s : ℝ} (hr : 0 < r)
    (hs : conformalDimRoot g V ν_hat r < s) :
    conformalPressure g V ν_hat r (s / (r + s)) < 0 :=
  conformalPressure_neg_of_gt hg hν hr (conformalDimRoot_pos hg hν hr).le
    (conformalPressure_conformalDimRoot hg hν hr) hs

theorem lemma2_4_conformalPartitionSum_at_conformalDimRoot [Nontrivial E] [Fintype κ]
    [Nontrivial κ] [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    (c ^ r * L) ^ (-(conformalDimRoot g V ν_hat r / (r + conformalDimRoot g V ν_hat r))) ≤
        conformalPartitionSum g V ν_hat r
          (conformalDimRoot g V ν_hat r / (r + conformalDimRoot g V ν_hat r)) n ∧
      conformalPartitionSum g V ν_hat r
          (conformalDimRoot g V ν_hat r / (r + conformalDimRoot g V ν_hat r)) n ≤
        (c ^ r * L) ^ (conformalDimRoot g V ν_hat r / (r + conformalDimRoot g V ν_hat r)) :=
  lemma2_4_conformalPartitionSum_at_root hg hν hc hbdp hr (conformalDimRoot_pos hg hν hr).le
    (conformalPressure_conformalDimRoot hg hν hr) hn

/-- Uniform geometric bound for any finite set of words $\Lambda \subseteq \Sigma_1^*$ when $h(t)
< 0$: $\sum_{\tau \in \Lambda} (\|g_\tau'\|^r \hat{\nu}[\tau])^t \le \frac{(c^r L)^t}{1 -
e^{h(t)}}$. -/
theorem sum_conformalCylinderWeight_rpow_le_of_pressure_neg [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L) (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hneg : conformalPressure g V ν_hat r t < 0)
    (Λ : Finset (Word κ)) :
    ∑ τ ∈ Λ, (conformalCylinderWeight g V ν_hat r τ) ^ t ≤
      (c ^ r * L) ^ t / (1 - Real.exp (conformalPressure g V ν_hat r t)) := by
  classical
  have hcL : 1 ≤ c ^ r * L :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hc hr.le) hν.one_le_L
  have hβ1 : 1 ≤ (c ^ r * L) ^ t := Real.one_le_rpow hcL ht; set M := maxAntichainLen Λ
  have hsub : Λ ⊆ (Finset.range (M + 1)).biUnion (wordsOfLengthFinset κ) := fun τ hτ ↦
    Finset.mem_biUnion.mpr ⟨τ.length, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (le_maxAntichainLen hτ)), mem_wordsOfLengthFinset_iff.mpr rfl⟩
  have hle_sum : ∑ τ ∈ Λ, (conformalCylinderWeight g V ν_hat r τ) ^ t ≤
      ∑ k ∈ Finset.range (M + 1), conformalPartitionSum g V ν_hat r t k := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ _ _ ↦
      Real.rpow_nonneg (conformalCylinderWeight_nonneg g V hν r τ) t).trans_eq ?_
    exact Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hne ((mem_wordsOfLengthFinset_iff.mp hw₁).symm.trans (mem_wordsOfLengthFinset_iff.mp hw₂))
  set q := Real.exp (conformalPressure g V ν_hat r t)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le; have hq1 : q < 1 := Real.exp_lt_one_iff.mpr hneg
  have hSk_le : ∀ k : ℕ, conformalPartitionSum g V ν_hat r t k ≤ (c ^ r * L) ^ t * q ^ k := by
    intro k; rcases eq_or_ne k 0 with rfl | hk
    · rw [conformalPartitionSum_zero_level hg hν, pow_zero, mul_one]; exact hβ1
    · have h := (lemma2_4_conformalPartitionSum_bounds hg hν hc hbdp hr ht
        (Nat.one_le_iff_ne_zero.mpr hk)).2
      rw [show Real.exp ((k : ℝ) * conformalPressure g V ν_hat r t) = q ^ k by
        dsimp [q]; rw [Real.exp_nat_mul]] at h; linarith
  have hgeom : ∑ k ∈ Finset.range (M + 1), q ^ k ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub,
      div_le_div_iff_of_pos_right (by linarith)]; linarith [pow_nonneg hq0 (M + 1)]
  exact ((hle_sum.trans (Finset.sum_le_sum fun k _ ↦ hSk_le k)).trans_eq
    (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hgeom (zero_le_one.trans hβ1)).trans_eq (mul_one_div _ _))

end ConformalDimRootSection


end Papers.arxiv_2503_11105
