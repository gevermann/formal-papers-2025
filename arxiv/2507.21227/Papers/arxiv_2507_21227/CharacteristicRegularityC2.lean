module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.CharacteristicRegularityC1

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2507_21227.EnergyTethered

/-!
# C² Regularity of Characteristic Fixed Points and Compatibility Persistence

Upgrades fixed points `z = (u, v, w)` of `charOp` on `compactStrip τ₀ τ₁` (`τ₀ < τ₁`,
`τ₁ - τ₀ < 1/2`) to `C^2` classical solutions of `-ü + u'' = K e^{-2u}` whenever `K ∈ C^1` and
second-order compatibility (`\eqref{compatibility2}` or corner compatibility) holds. Also proves
slice persistence (`compat_slice_of_c2`) and `K(0, 0) = K(0, 1) = 0`.

## Source correspondence

- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`), `\eqref{compatibility2}`, `\eqref{IBVP4}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Topology

/-! ### 1. Second-Order Compatibility Conditions -/

/-- Second-order compatibility at `λ = 0, 1` for Cauchy data `(f, g)` at time `τ₀`:
`f''(0) = K(τ₀, 0) e^{-2 f(0)}` and `f''(1) = K(τ₀, 1) e^{-2 f(1)}` for Dirichlet (`IBVP`),
and `\eqref{compatibility2}` `g'(0) = σ g(0) cosh f(0)`, `g'(1) = -σ g(1) cosh f(1)` for Robin. -/
def CompatSecondOrder (bc : BdryCondition) (f g : ℝ → ℝ) (K : ℝ × ℝ → ℝ) (τ₀ : ℝ) : Prop :=
  match bc with
  | .dirichlet =>
      derivWithin (derivWithin f rodInterval) rodInterval 0 = K (τ₀, 0) * Real.exp (-2 * f 0) ∧
        derivWithin (derivWithin f rodInterval) rodInterval 1 = K (τ₀, 1) * Real.exp (-2 * f 1)
  | .robin σ =>
      derivWithin g rodInterval 0 = σ * g 0 * Real.cosh (f 0) ∧
        derivWithin g rodInterval 1 = -σ * g 1 * Real.cosh (f 1)

theorem compatSecondOrder_def (bc : BdryCondition) (f g : ℝ → ℝ) (K : ℝ × ℝ → ℝ) (τ₀ : ℝ) :
    CompatSecondOrder bc f g K τ₀ ↔ match bc with
      | .dirichlet => derivWithin (derivWithin f rodInterval) rodInterval 0 =
          K (τ₀, 0) * Real.exp (-2 * f 0) ∧ derivWithin (derivWithin f rodInterval) rodInterval 1 =
          K (τ₀, 1) * Real.exp (-2 * f 1)
      | .robin σ => derivWithin g rodInterval 0 = σ * g 0 * Real.cosh (f 0) ∧
          derivWithin g rodInterval 1 = -σ * g 1 * Real.cosh (f 1) := Iff.rfl

@[simp] theorem compatSecondOrder_dirichlet_iff {f g : ℝ → ℝ} {K : ℝ × ℝ → ℝ} {τ₀ : ℝ} :
    CompatSecondOrder .dirichlet f g K τ₀ ↔
      derivWithin (derivWithin f rodInterval) rodInterval 0 = K (τ₀, 0) * Real.exp (-2 * f 0) ∧
        derivWithin (derivWithin f rodInterval) rodInterval 1 =
          K (τ₀, 1) * Real.exp (-2 * f 1) := Iff.rfl

@[simp] theorem compatSecondOrder_robin_iff {σ : ℝ} {f g : ℝ → ℝ} {K : ℝ × ℝ → ℝ} {τ₀ : ℝ} :
    CompatSecondOrder (.robin σ) f g K τ₀ ↔
      derivWithin g rodInterval 0 = σ * g 0 * Real.cosh (f 0) ∧
        derivWithin g rodInterval 1 = -σ * g 1 * Real.cosh (f 1) := Iff.rfl

/-- Zero initial data `(0, 0)` always satisfies second-order Robin compatibility. -/
theorem compatSecondOrder_robin_zero :
    ∀ σ K τ₀, CompatSecondOrder (.robin σ) (fun _ ↦ 0) (fun _ ↦ 0) K τ₀ := fun σ K τ₀ ↦ by
  have hz : ∀ y ∈ rodInterval, derivWithin (fun _ : ℝ ↦ (0 : ℝ)) rodInterval y = 0 := fun y hy ↦
    (hasDerivWithinAt_const y rodInterval (0 : ℝ)).derivWithin (uniqueDiffOn_rodInterval y hy)
  simp [hz 0 zero_mem_rodInterval, hz 1 one_mem_rodInterval]

/-! ### 2. Piecewise `C^1` Gluing and Variable-Limit Parametric Integrals -/

/-- Gluing one-sided derivatives within `[a, c]` and `[c, b]` into a derivative within `[a, b]`
when the derivatives match at `x = c`. -/
theorem hasDerivWithinAt_piecewise_Icc {φ : ℝ → ℝ} {a b c x d₁ d₂ : ℝ}
    (hc : c ∈ Set.Icc a b) (_hx : x ∈ Set.Icc a b)
    (h1 : x ≤ c → HasDerivWithinAt φ d₁ (Set.Icc a c) x)
    (h2 : c ≤ x → HasDerivWithinAt φ d₂ (Set.Icc c b) x) (heq : x = c → d₁ = d₂) :
    HasDerivWithinAt φ (if x ≤ c then d₁ else d₂) (Set.Icc a b) x := by
  rcases lt_trichotomy x c with hlt | hxc | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt.le).elim]
    exact (h1 hlt.le).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio c, isOpen_Iio, hlt, fun _ hy ↦ ⟨hy.2.1, hy.1.le⟩⟩)
  · subst hxc
    rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, ← Set.Icc_union_Icc_eq_Icc hc.1 hc.2]
    exact (h1 le_rfl).union (heq rfl ▸ h2 le_rfl)
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim]
    exact (h2 hgt.le).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Ioi c, isOpen_Ioi, hgt, fun _ hy ↦ ⟨hy.1.le, hy.2.2⟩⟩)

private theorem abs_sub_le_uIcc {a b r : ℝ} (hr : r ∈ Set.uIcc a b) : |r - a| ≤ |b - a| := by
  rcases le_total a b with h | h <;> simp only [Set.uIcc_of_le, Set.uIcc_of_ge, h] at hr
  · rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr h)]; linarith [hr.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr h)]; linarith [hr.1]

private theorem hasDerivWithinAt_intervalIntegral_right {x₀ x₁ s_lo s_hi t b' : ℝ}
    {b : ℝ → ℝ} {G G₁ : ℝ × ℝ → ℝ} (ht : t ∈ Set.Icc x₀ x₁)
    (hb_mem : ∀ x ∈ Set.Icc x₀ x₁, b x ∈ Set.Icc s_lo s_hi)
    (hb : HasDerivWithinAt b b' (Set.Icc x₀ x₁) t)
    (hG : ContinuousOn G (Set.Icc x₀ x₁ ×ˢ Set.Icc s_lo s_hi))
    (hG₁ : ContinuousOn G₁ (Set.Icc x₀ x₁ ×ˢ Set.Icc s_lo s_hi))
    (hder : ∀ s ∈ Set.Icc s_lo s_hi, ∀ x ∈ Set.Icc x₀ x₁,
      HasDerivWithinAt (fun r ↦ G (r, s)) (G₁ (x, s)) (Set.Icc x₀ x₁) x) :
    HasDerivWithinAt (fun x ↦ ∫ s in s_lo..b x, G (x, s))
      (b' * G (t, b t) + ∫ s in s_lo..b t, G₁ (t, s)) (Set.Icc x₀ x₁) t := by
  let I := Set.Icc x₀ x₁; let J := Set.Icc s_lo s_hi
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  let M := max (b t - s_lo) 1; let Mb := |b'| + 1; let MG := max |G (t, b t)| 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMb : 0 < Mb := by positivity
  have hMG : 0 < MG := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε₀ := ε / (3 * M); let ε₁ := ε / (3 * Mb); let ε₂ := ε / (3 * MG)
  obtain ⟨δ₀, hδ₀p, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG₁) ε₀ (by positivity)
  obtain ⟨δ₁, hδ₁p, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hG (t, b t) ⟨ht, hb_mem t ht⟩) ε₁ (by positivity)
  obtain ⟨δ₂, hδ₂p, hδ₂⟩ := Metric.continuousWithinAt_iff.mp hb.continuousWithinAt δ₁ hδ₁p
  obtain ⟨δ₃, hδ₃p, hδ₃⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    ((hasDerivWithinAt_iff_isLittleO.mp hb).bound (lt_min zero_lt_one (by positivity : 0 < ε₂)))
  rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  refine ⟨min δ₀ (min δ₁ (min δ₂ δ₃)), lt_min hδ₀p (lt_min hδ₁p (lt_min hδ₂p hδ₃p)),
    fun x ⟨hxball, hxI⟩ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, lt_min_iff, lt_min_iff] at hxball
  rcases hxball with ⟨hx0, hx1, hx2, hx3⟩
  have hb_est : |b x - b t - b' * (x - t)| ≤ min 1 ε₂ * |x - t| := by
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hδ₃ ⟨hx3, hxI⟩
  have hbx_lip : |b x - b t| ≤ Mb * |x - t| := by
    have h := (abs_add_le (b x - b t - b' * (x - t)) (b' * (x - t))).trans
      (add_le_add hb_est le_rfl)
    rw [sub_add_cancel, abs_mul] at h
    nlinarith [min_le_left (1 : ℝ) ε₂, abs_nonneg (x - t), show Mb = |b'| + 1 by rfl]
  have hJlo : s_lo ∈ J := ⟨le_rfl, (hb_mem t ht).1.trans (hb_mem t ht).2⟩
  have hiiG {r u v : ℝ} (hr : r ∈ I) (hu : u ∈ J) (hv : v ∈ J) :
      IntervalIntegrable (fun s ↦ G (r, s)) volume u v := (hG.comp
    (continuousOn_const.prodMk continuousOn_id)
    fun _ hs ↦ ⟨hr, Set.uIcc_subset_Icc hu hv hs⟩).intervalIntegrable
  have hiiG1 : IntervalIntegrable (fun s ↦ G₁ (t, s)) volume s_lo (b t) := (hG₁.comp
    (continuousOn_const.prodMk continuousOn_id)
    fun _ hs ↦ ⟨ht, Set.uIcc_subset_Icc hJlo (hb_mem t ht) hs⟩).intervalIntegrable
  have h1 := hiiG hxI hJlo (hb_mem t ht); have h2 := hiiG ht hJlo (hb_mem t ht)
  have h3 := hiiG hxI (hb_mem t ht) (hb_mem x hxI)
  have hsplit : (∫ s in s_lo..b x, G (x, s)) - (∫ s in s_lo..b t, G (t, s)) -
      (x - t) • (b' * G (t, b t) + ∫ s in s_lo..b t, G₁ (t, s)) =
      (∫ s in s_lo..b t, (G (x, s) - G (t, s) - G₁ (t, s) * (x - t))) +
      (∫ s in b t..b x, (G (x, s) - G (t, b t))) + G (t, b t) * (b x - b t - b' * (x - t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h3,
      intervalIntegral.integral_sub h3 intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_sub (h1.sub h2) (hiiG1.mul_const _),
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const, smul_eq_mul]; ring
  have hp1 : |∫ s in s_lo..b t, (G (x, s) - G (t, s) - G₁ (t, s) * (x - t))| ≤
      ε / 3 * |x - t| := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := s_lo) (b := b t)
      (f := fun s ↦ G (x, s) - G (t, s) - G₁ (t, s) * (x - t)) (C := ε₀ * |x - t|) fun s hs ↦ by
        have hs' := Set.Ioc_subset_Icc_self (Set.uIoc_of_le (hb_mem t ht).1 ▸ hs)
        have hsJ : s ∈ J := ⟨hs'.1, hs'.2.trans (hb_mem t ht).2⟩
        have h := (convex_uIcc t x).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr ↦ ((hder s hsJ r (Set.uIcc_subset_Icc ht hxI hr)).mono
            (Set.uIcc_subset_Icc ht hxI)).sub
            (by simpa using ((hasDerivAt_id r).const_mul (G₁ (t, s))).hasDerivWithinAt))
          (fun r hr ↦ (hδ₀ (r, s) ⟨Set.uIcc_subset_Icc ht hxI hr, hsJ⟩ (t, s) ⟨ht, hsJ⟩ (by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
            exact max_lt ((abs_sub_le_uIcc hr).trans_lt hx0) hδ₀p)).le)
          Set.left_mem_uIcc Set.right_mem_uIcc
        simpa only [Pi.sub_apply, Real.norm_eq_abs, show G (x, s) - G₁ (t, s) * x -
          (G (t, s) - G₁ (t, s) * t) = G (x, s) - G (t, s) - G₁ (t, s) * (x - t) by ring] using h
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hb_mem t ht).1)] at hn
    exact hn.trans (by calc ε₀ * |x - t| * (b t - s_lo)
      _ ≤ ε / (3 * M) * |x - t| * M := by gcongr; exact le_max_left _ _
      _ = _ := by field_simp [hM.ne'])
  have hp2 : |∫ s in b t..b x, (G (x, s) - G (t, b t))| ≤ ε / 3 * |x - t| := by
    have hbx : |b x - b t| < δ₁ := by simpa [Real.dist_eq] using hδ₂ hxI hx2
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := b t) (b := b x)
      (f := fun s ↦ G (x, s) - G (t, b t)) (C := ε₁) fun s hs ↦
        (hδ₁ ⟨hxI, Set.uIcc_subset_Icc (hb_mem t ht) (hb_mem x hxI) (Set.uIoc_subset_uIcc hs)⟩
          (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
              exact max_lt hx1 ((abs_sub_le_uIcc (Set.uIoc_subset_uIcc hs)).trans_lt hbx))).le
    rw [Real.norm_eq_abs] at hn
    exact hn.trans (by calc ε₁ * |b x - b t|
      _ ≤ ε / (3 * Mb) * (Mb * |x - t|) := mul_le_mul_of_nonneg_left hbx_lip (by positivity)
      _ = _ := by field_simp [hMb.ne'])
  have hp3 : |G (t, b t) * (b x - b t - b' * (x - t))| ≤ ε / 3 * |x - t| := by
    rw [abs_mul]; calc _ ≤ MG * (min 1 ε₂ * |x - t|) := by gcongr; exact le_max_left _ _
      _ ≤ MG * (ε₂ * |x - t|) := by gcongr; exact min_le_right _ _
      _ = _ := by dsimp [ε₂]; field_simp [hMG.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hsplit]
  linarith [abs_add_le ((∫ s in s_lo..b t, (G (x, s) - G (t, s) - G₁ (t, s) * (x - t))) +
    ∫ s in b t..b x, (G (x, s) - G (t, b t))) (G (t, b t) * (b x - b t - b' * (x - t))),
    abs_add_le (∫ s in s_lo..b t, (G (x, s) - G (t, s) - G₁ (t, s) * (x - t)))
      (∫ s in b t..b x, (G (x, s) - G (t, b t)))]

/-- Leibniz rule for a variable-limit interval integral `x ↦ ∫ s in a x..b x, G (x, s)`
on a compact interval `Set.Icc x₀ x₁` up to endpoints. -/
theorem hasDerivWithinAt_intervalIntegral_two {x₀ x₁ s_lo s_hi t a' b' : ℝ}
    {a b : ℝ → ℝ} {G G₁ : ℝ × ℝ → ℝ} (ht : t ∈ Set.Icc x₀ x₁)
    (ha_le : ∀ x ∈ Set.Icc x₀ x₁, a x ≤ b x)
    (ha_lo : ∀ x ∈ Set.Icc x₀ x₁, s_lo ≤ a x) (hb_hi : ∀ x ∈ Set.Icc x₀ x₁, b x ≤ s_hi)
    (ha : HasDerivWithinAt a a' (Set.Icc x₀ x₁) t) (hb : HasDerivWithinAt b b' (Set.Icc x₀ x₁) t)
    (hG : ContinuousOn G (Set.Icc x₀ x₁ ×ˢ Set.Icc s_lo s_hi))
    (hG₁ : ContinuousOn G₁ (Set.Icc x₀ x₁ ×ˢ Set.Icc s_lo s_hi))
    (hder : ∀ s ∈ Set.Icc s_lo s_hi, ∀ x ∈ Set.Icc x₀ x₁,
      HasDerivWithinAt (fun r ↦ G (r, s)) (G₁ (x, s)) (Set.Icc x₀ x₁) x) :
    HasDerivWithinAt (fun x ↦ ∫ s in a x..b x, G (x, s))
      (b' * G (t, b t) - a' * G (t, a t) + ∫ s in a t..b t, G₁ (t, s)) (Set.Icc x₀ x₁) t := by
  have ha_m : ∀ x ∈ Set.Icc x₀ x₁, a x ∈ Set.Icc s_lo s_hi := fun x hx ↦
    ⟨ha_lo x hx, (ha_le x hx).trans (hb_hi x hx)⟩
  have hb_m : ∀ x ∈ Set.Icc x₀ x₁, b x ∈ Set.Icc s_lo s_hi := fun x hx ↦
    ⟨(ha_lo x hx).trans (ha_le x hx), hb_hi x hx⟩
  have hs_lo : s_lo ∈ Set.Icc s_lo s_hi := ⟨le_rfl, (ha_m t ht).1.trans (ha_m t ht).2⟩
  have hiiG (x) (hx : x ∈ Set.Icc x₀ x₁) {u v : ℝ} (hu : u ∈ Set.Icc s_lo s_hi)
      (hv : v ∈ Set.Icc s_lo s_hi) : IntervalIntegrable (fun s ↦ G (x, s)) volume u v :=
    (hG.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hs ↦ ⟨hx, Set.uIcc_subset_Icc hu hv hs⟩).intervalIntegrable
  have hiiG1 (u) (hu : u ∈ Set.Icc s_lo s_hi) :
      IntervalIntegrable (fun s ↦ G₁ (t, s)) volume s_lo u :=
    (hG₁.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hs ↦ ⟨ht, Set.uIcc_subset_Icc hs_lo hu hs⟩).intervalIntegrable
  refine (((hasDerivWithinAt_intervalIntegral_right ht hb_m hb hG hG₁ hder).sub
    (hasDerivWithinAt_intervalIntegral_right ht ha_m ha hG hG₁ hder)).congr
    (fun x hx ↦ (intervalIntegral.integral_interval_sub_left
      (hiiG x hx hs_lo (hb_m x hx)) (hiiG x hx hs_lo (ha_m x hx))).symm)
    (intervalIntegral.integral_interval_sub_left (hiiG t ht hs_lo (hb_m t ht))
      (hiiG t ht hs_lo (ha_m t ht))).symm).congr_deriv ?_
  linarith [intervalIntegral.integral_interval_sub_left (hiiG1 _ (hb_m t ht)) (hiiG1 _ (ha_m t ht))]

/-! ### 3. Spatial Extension and `C^1` Regularity of `v` -/

private def extRod (Φ : ℝ × ℝ → ℝ) (s y : ℝ) : ℝ :=
  Φ (s, clampIcc 0 1 y) + partialLambda Φ (s, clampIcc 0 1 y) * (y - clampIcc 0 1 y)

private theorem extRod_eq {Φ : ℝ × ℝ → ℝ} {s y : ℝ} (hy : y ∈ rodInterval) :
    extRod Φ s y = Φ (s, y) := by simp [extRod, clampIcc_eq_self_rod hy]

private theorem continuous_extRod_clamped {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ (compactStrip τ₀ τ₁)) :
    Continuous (fun q : ℝ × ℝ ↦ extRod Φ (clampIcc τ₀ τ₁ q.1) q.2) := by
  have hpl : ContinuousOn (partialLambda Φ) (compactStrip τ₀ τ₁) :=
    (compactStrip_def τ₀ τ₁ ▸ continuousOn_partialLambda (uniqueDiffOn_Icc hτ)
      (compactStrip_def τ₀ τ₁ ▸ hΦ))
  have hcl := ((continuous_clampIcc τ₀ τ₁).comp continuous_fst).prodMk
    ((continuous_clampIcc 0 1).comp continuous_snd)
  have hmem : ∀ q : ℝ × ℝ, (clampIcc τ₀ τ₁ q.1, clampIcc 0 1 q.2) ∈ compactStrip τ₀ τ₁ := fun q ↦
    mem_compactStrip_iff.mpr ⟨clampIcc_mem hτ.le q.1, clampIcc_mem_rodInterval q.2⟩
  exact (hΦ.continuousOn.comp_continuous hcl hmem).add ((hpl.comp_continuous hcl hmem).mul
    (continuous_snd.sub ((continuous_clampIcc 0 1).comp continuous_snd)))

private theorem hasDerivAt_extRod {τ₀ τ₁ s y : ℝ} {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ (compactStrip τ₀ τ₁)) (hs : s ∈ Set.Icc τ₀ τ₁) :
    HasDerivAt (fun r ↦ extRod Φ s r) (partialLambda Φ (s, clampIcc 0 1 y)) y := by
  have hΦ_p : ContDiffOn ℝ 1 Φ (Set.Icc τ₀ τ₁ ×ˢ rodInterval) := by rwa [← compactStrip_def]
  let a := -|y| - 1; let b := |y| + 2
  have ha0 : a < 0 := by dsimp [a]; linarith [abs_nonneg y]
  have hb1 : 1 < b := by dsimp [b]; linarith [abs_nonneg y]
  have hy_in : y ∈ Set.Ioo a b :=
    ⟨by dsimp [a]; linarith [neg_abs_le y], by dsimp [b]; linarith [le_abs_self y]⟩
  have h_le0 : y ≤ 0 → HasDerivWithinAt (fun t ↦ extRod Φ s t)
      (partialLambda Φ (s, 0)) (Set.Icc a 0) y := fun hr ↦
    (by simpa using (((hasDerivAt_id y).const_mul (partialLambda Φ (s, 0))).const_add
      (Φ (s, 0))).hasDerivWithinAt : HasDerivWithinAt (fun t ↦ Φ (s, 0) +
        partialLambda Φ (s, 0) * t) _ (Set.Icc a 0) y).congr
      (fun t ht ↦ by simp [extRod, clampIcc_def, ht.2.trans zero_le_one, ht.2])
      (by simp [extRod, clampIcc_def, hr.trans zero_le_one, hr])
  have h_rod : y ∈ Set.Icc (0 : ℝ) 1 → HasDerivWithinAt (fun t ↦ extRod Φ s t)
      (partialLambda Φ (s, clampIcc 0 1 y)) (Set.Icc 0 1) y := fun hr ↦ by
    have hrr := mem_rodInterval_iff.mpr hr
    rw [clampIcc_eq_self hr, ← rodInterval_def]
    exact (hasDerivWithinAt_partialLambda hΦ_p (p := (s, y)) ⟨hs, hrr⟩).congr
      (fun t _ ↦ extRod_eq ‹_›) (extRod_eq hrr)
  have h_ge1 : 1 ≤ y → HasDerivWithinAt (fun t ↦ extRod Φ s t)
      (partialLambda Φ (s, 1)) (Set.Icc 1 b) y := fun hr ↦
    (by simpa using ((((hasDerivAt_id y).sub_const 1).const_mul
      (partialLambda Φ (s, 1))).const_add (Φ (s, 1))).hasDerivWithinAt :
        HasDerivWithinAt (fun t ↦ Φ (s, 1) + partialLambda Φ (s, 1) * (t - 1)) _
          (Set.Icc 1 b) y).congr
      (fun t ht ↦ by simp [extRod, clampIcc_def, ht.1, zero_le_one])
      (by simp [extRod, clampIcc_def, hr, zero_le_one])
  have hy_a1 : y ≤ 1 → HasDerivWithinAt (fun t ↦ extRod Φ s t)
      (partialLambda Φ (s, clampIcc 0 1 y)) (Set.Icc a 1) y := fun hy1 ↦
    (hasDerivWithinAt_piecewise_Icc ⟨ha0.le, zero_le_one⟩ ⟨hy_in.1.le, hy1⟩ h_le0
      (fun h0 ↦ h_rod ⟨h0, hy1⟩) fun h0 ↦ by
        subst h0; rw [clampIcc_eq_self_rod zero_mem_rodInterval]).congr_deriv (by
      split_ifs with h0
      · rw [show clampIcc 0 1 y = 0 by simp [clampIcc_def, h0.trans zero_le_one, h0]]
      · rfl)
  refine ((hasDerivWithinAt_piecewise_Icc ⟨ha0.le.trans zero_le_one, hb1.le⟩
    (Set.Ioo_subset_Icc_self hy_in) hy_a1 h_ge1 fun h1 ↦ by
      subst h1; rw [clampIcc_eq_self_rod one_mem_rodInterval]).congr_deriv (by
    split_ifs with h1
    · rfl
    · rw [show clampIcc 0 1 y = 1 by
        have hge := (not_le.mp h1).le; simp [clampIcc_def, hge, zero_le_one]])).hasDerivAt
    (Icc_mem_nhds hy_in.1 hy_in.2)

private theorem hasDerivWithinAt_extRod_integral {τ₀ τ₁ x₀ x₁ t a' b' α' β : ℝ}
    (hτ : τ₀ < τ₁) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ (compactStrip τ₀ τ₁))
    {a b α : ℝ → ℝ} (ht : t ∈ Set.Icc x₀ x₁)
    (ha_le : ∀ x ∈ Set.Icc x₀ x₁, a x ≤ b x) (ha_lo : ∀ x ∈ Set.Icc x₀ x₁, τ₀ ≤ a x)
    (hb_hi : ∀ x ∈ Set.Icc x₀ x₁, b x ≤ τ₁)
    (ha : HasDerivWithinAt a a' (Set.Icc x₀ x₁) t) (hb : HasDerivWithinAt b b' (Set.Icc x₀ x₁) t)
    (hα : ∀ x ∈ Set.Icc x₀ x₁, HasDerivWithinAt α α' (Set.Icc x₀ x₁) x) :
    HasDerivWithinAt (fun x ↦ ∫ s in a x..b x, extRod Φ (clampIcc τ₀ τ₁ s) (α x + β * s))
      (b' * extRod Φ (b t) (α t + β * b t) - a' * extRod Φ (a t) (α t + β * a t) +
        ∫ s in a t..b t, α' * partialLambda Φ (clampIcc τ₀ τ₁ s, clampIcc 0 1 (α t + β * s)))
      (Set.Icc x₀ x₁) t := by
  have hpl : ContinuousOn (partialLambda Φ) (compactStrip τ₀ τ₁) :=
    compactStrip_def τ₀ τ₁ ▸ continuousOn_partialLambda (uniqueDiffOn_Icc hτ)
      (compactStrip_def τ₀ τ₁ ▸ hΦ)
  have hα_c : ContinuousOn α (Set.Icc x₀ x₁) := fun x hx ↦ (hα x hx).continuousWithinAt
  let R := Set.Icc x₀ x₁ ×ˢ Set.Icc τ₀ τ₁
  have harg2 : ContinuousOn (fun q : ℝ × ℝ ↦ α q.1 + β * q.2) R :=
    (hα_c.comp (continuousOn_fst (s := R)) fun _ hq ↦ hq.1).add
      (continuousOn_const.mul continuousOn_snd)
  have hG : ContinuousOn (fun q : ℝ × ℝ ↦ extRod Φ (clampIcc τ₀ τ₁ q.2) (α q.1 + β * q.2)) R :=
    (continuous_extRod_clamped hτ hΦ).comp_continuousOn (continuousOn_snd.prodMk harg2)
  have hG₁ : ContinuousOn (fun q : ℝ × ℝ ↦
      α' * partialLambda Φ (clampIcc τ₀ τ₁ q.2, clampIcc 0 1 (α q.1 + β * q.2))) R :=
    continuousOn_const.mul (hpl.comp (((continuous_clampIcc τ₀ τ₁).comp_continuousOn
      continuousOn_snd).prodMk ((continuous_clampIcc 0 1).comp_continuousOn harg2))
      fun _ _ ↦ mem_compactStrip_iff.mpr ⟨clampIcc_mem hτ.le _, clampIcc_mem_rodInterval _⟩)
  have hd : ∀ s ∈ Set.Icc τ₀ τ₁, ∀ x ∈ Set.Icc x₀ x₁,
      HasDerivWithinAt (fun r ↦ extRod Φ (clampIcc τ₀ τ₁ s) (α r + β * s))
        (α' * partialLambda Φ (clampIcc τ₀ τ₁ s, clampIcc 0 1 (α x + β * s)))
        (Set.Icc x₀ x₁) x := fun s hs x hx ↦ by
    rw [clampIcc_eq_self hs]; simpa only [Function.comp_def, mul_comm α'] using
      (hasDerivAt_extRod hΦ (y := α x + β * s) hs).comp_hasDerivWithinAt x
        ((hα x hx).add_const (β * s))
  refine (hasDerivWithinAt_intervalIntegral_two (G := fun q : ℝ × ℝ ↦
      extRod Φ (clampIcc τ₀ τ₁ q.2) (α q.1 + β * q.2)) (G₁ := fun q : ℝ × ℝ ↦
      α' * partialLambda Φ (clampIcc τ₀ τ₁ q.2, clampIcc 0 1 (α q.1 + β * q.2)))
    ht ha_le ha_lo hb_hi ha hb hG hG₁ hd).congr_deriv ?_
  dsimp only; rw [clampIcc_eq_self ⟨ha_lo t ht, (ha_le t ht).trans (hb_hi t ht)⟩,
    clampIcc_eq_self ⟨(ha_lo t ht).trans (ha_le t ht), hb_hi t ht⟩]

private theorem integral_kern_eq_extRod {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) {K : ℝ × ℝ → ℝ}
    {u : C(compactStrip τ₀ τ₁, ℝ)} {F : ℝ × ℝ → ℝ}
    (hF : ∀ q, F q = K q * Real.exp (-2 * stripExt hτ.le u q)) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → ℝ} (hs : ∀ s ∈ Set.Icc a b, (τ₀ ≤ s ∧ s ≤ τ₁) ∧ γ s ∈ rodInterval) :
    ∫ s in a..b, K (stripClamp τ₀ τ₁ hτ.le (s, γ s)).1 *
        Real.exp (-2 * stripExt hτ.le u (s, γ s)) =
      ∫ s in a..b, extRod F (clampIcc τ₀ τ₁ s) (γ s) :=
  intervalIntegral.integral_congr fun s hsm ↦ by
    have hm := hs s (Set.uIcc_of_le hab ▸ hsm)
    rw [stripClamp_coe_eq_self hτ.le (mem_compactStrip_iff.mpr hm),
      clampIcc_eq_self hm.1, extRod_eq hm.2, hF]

private theorem contDiffOn_deriv_rod {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f rodInterval) :
    ContDiffOn ℝ 1 (derivWithin f rodInterval) rodInterval :=
  ((hf.fderivWithin uniqueDiffOn_rodInterval (m := 1) (by norm_num)).clm_apply
    (contDiffOn_const (c := (1 : ℝ)))).congr fun _ _ ↦ fderivWithin_derivWithin

private theorem hasDerivWithinAt_rod {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ rodInterval) {y : ℝ}
    (hy : y ∈ rodInterval) : HasDerivWithinAt φ (derivWithin φ rodInterval y) rodInterval y := by
  have hd := (hφ.differentiableOn one_ne_zero y hy).hasDerivWithinAt
  rwa [hd.derivWithin (uniqueDiffOn_rodInterval y hy)]

private theorem contDiffOn_tau_lambda {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (J ×ˢ rodInterval)) :
    ContDiffOn ℝ 1 (partialTauOn J u) (J ×ˢ rodInterval) ∧
      ContDiffOn ℝ 1 (partialLambda u) (J ×ˢ rodInterval) := by
  have hu1 := hu.of_le one_le_two
  have hdf1 := hu.fderivWithin (hJ.prod uniqueDiffOn_rodInterval) (m := 1) (by norm_num)
  exact ⟨(hdf1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
      fun _ hq ↦ partialTauOn_eq_fderivWithin hJ hu1 hq,
    (hdf1.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr
      fun _ hq ↦ partialLambda_eq_fderivWithin hu1 hq⟩

private def dVLe (g df : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (τ₀ τ₁ τ ξ : ℝ) : ℝ :=
  derivWithin g rodInterval (clampIcc 0 1 (ξ - τ₀)) +
    derivWithin df rodInterval (clampIcc 0 1 (ξ - τ₀)) -
    ∫ s in τ₀..τ, partialLambda F (clampIcc τ₀ τ₁ s, clampIcc 0 1 (ξ - s))

private def dWRight (g df : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (τ₀ τ₁ ξ : ℝ) : ℝ :=
  -derivWithin g rodInterval (clampIcc 0 1 (2 - ξ + τ₀)) +
    derivWithin df rodInterval (clampIcc 0 1 (2 - ξ + τ₀)) - extRod F (clampIcc τ₀ τ₁ (ξ - 1)) 1 +
    ∫ s in τ₀..clampIcc τ₀ τ₁ (ξ - 1),
      partialLambda F (clampIcc τ₀ τ₁ s, clampIcc 0 1 (2 - ξ + s))

private def dVGe (bc : BdryCondition) (g df : ℝ → ℝ) (F u v w : ℝ × ℝ → ℝ)
    (τ₀ τ₁ τ ξ : ℝ) : ℝ :=
  (match bc with
    | .dirichlet => -dWRight g df F τ₀ τ₁ ξ
    | .robin σ => dWRight g df F τ₀ τ₁ ξ -
        σ * (v (clampIcc τ₀ τ₁ (ξ - 1), 1) + w (clampIcc τ₀ τ₁ (ξ - 1), 1)) *
          Real.cosh (u (clampIcc τ₀ τ₁ (ξ - 1), 1))) +
    extRod F (clampIcc τ₀ τ₁ (ξ - 1)) 1 -
    ∫ s in clampIcc τ₀ τ₁ (ξ - 1)..τ, partialLambda F (clampIcc τ₀ τ₁ s, clampIcc 0 1 (ξ - s))

private theorem dVLe_eq_dVGe (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) (hcompat2 : CompatSecondOrder bc f g K τ₀)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z)
    (τ : ℝ) :
    dVLe g (derivWithin f rodInterval)
        (fun q ↦ K q * Real.exp (-2 * stripExt hτ.le (z 0) q)) τ₀ τ₁ τ (1 + τ₀) =
      dVGe bc g (derivWithin f rodInterval)
        (fun q ↦ K q * Real.exp (-2 * stripExt hτ.le (z 0) q)) (stripExt hτ.le (z 0))
        (stripExt hτ.le (z 1)) (stripExt hτ.le (z 2)) τ₀ τ₁ τ (1 + τ₀) := by
  let F : ℝ × ℝ → ℝ := fun q ↦ K q * Real.exp (-2 * stripExt hτ.le (z 0) q)
  have h01 := init_of_isFixedPt bc f g hτ hsmall hK hinit hz one_mem_rodInterval
  have hgt01 : stripExt hτ.le (z 1) (τ₀, 1) + stripExt hτ.le (z 2) (τ₀, 1) = 2 * g 1 := by
    linarith [h01.2, partialTauOn_of_isFixedPt bc f g hτ hsmall hK hinit hz
      (mem_compactStrip_const_one ⟨le_rfl, hτ.le⟩)]
  have hF01 : extRod F τ₀ 1 = K (τ₀, 1) * Real.exp (-2 * f 1) := by
    rw [extRod_eq one_mem_rodInterval]; dsimp [F]; rw [h01.1]
  simp only [dVLe, dVGe, dWRight, add_sub_cancel_right, show 2 - (1 + τ₀) + τ₀ = 1 by ring,
    show 1 + τ₀ - 1 = τ₀ by ring, clampIcc_eq_self ⟨le_rfl, hτ.le⟩,
    clampIcc_eq_self_rod one_mem_rodInterval, intervalIntegral.integral_same, add_zero]
  cases bc with
  | dirichlet => rw [compatSecondOrder_dirichlet_iff] at hcompat2; dsimp only; linarith [hcompat2.2]
  | robin σ =>
      rw [compatSecondOrder_robin_iff] at hcompat2; dsimp only; rw [hgt01, h01.1]
      linarith [hcompat2.2]

private theorem continuousOn_dV_glued (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hK1 : ContDiffOn ℝ 1 K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) (hcompat2 : CompatSecondOrder bc f g K τ₀)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z) :
    ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 + p.2 ≤ 1 + τ₀
      then dVLe g (derivWithin f rodInterval)
        (fun q ↦ K q * Real.exp (-2 * stripExt hτ.le (z 0) q)) τ₀ τ₁ p.1 (p.1 + p.2)
      else dVGe bc g (derivWithin f rodInterval)
        (fun q ↦ K q * Real.exp (-2 * stripExt hτ.le (z 0) q)) (stripExt hτ.le (z 0))
        (stripExt hτ.le (z 1)) (stripExt hτ.le (z 2)) τ₀ τ₁ p.1 (p.1 + p.2))
      (compactStrip τ₀ τ₁) := by
  let u := stripExt hτ.le (z 0); let v := stripExt hτ.le (z 1); let w := stripExt hτ.le (z 2)
  let F : ℝ × ℝ → ℝ := fun q ↦ K q * Real.exp (-2 * u q)
  have hi := (compatibleInitData_def bc f g).mp hinit
  have hF1 : ContDiffOn ℝ 1 F (compactStrip τ₀ τ₁) := hK1.mul (ContDiffOn.exp
    (contDiffOn_const.mul (contDiffOn_one_of_isFixedPt bc f g hτ hsmall hK hinit hz)))
  have hpl : ContinuousOn (partialLambda F) (compactStrip τ₀ τ₁) :=
    compactStrip_def τ₀ τ₁ ▸ continuousOn_partialLambda (uniqueDiffOn_Icc hτ)
      (compactStrip_def τ₀ τ₁ ▸ hF1)
  have hpl_c : Continuous fun q : ℝ × ℝ ↦ partialLambda F (clampIcc τ₀ τ₁ q.1, clampIcc 0 1 q.2) :=
    hpl.comp_continuous (((continuous_clampIcc τ₀ τ₁).comp continuous_fst).prodMk
      ((continuous_clampIcc 0 1).comp continuous_snd))
      fun _ ↦ mem_compactStrip_iff.mpr ⟨clampIcc_mem hτ.le _, clampIcc_mem_rodInterval _⟩
  have hI {a b : ℝ × ℝ → ℝ} (γ : ℝ × ℝ → ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
      (hγ : Continuous (Function.uncurry γ)) : Continuous fun p : ℝ × ℝ ↦ ∫ s in a p..b p,
        partialLambda F (clampIcc τ₀ τ₁ s, clampIcc 0 1 (γ p s)) :=
    continuous_parametric_intervalIntegral_two (X := ℝ × ℝ)
      (F := fun p s ↦ partialLambda F (clampIcc τ₀ τ₁ s, clampIcc 0 1 (γ p s)))
      (hpl_c.comp (continuous_snd.prodMk hγ)) ha hb
  have hcl_rod {φ : ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ rodInterval) (hψ : Continuous ψ) :
      Continuous fun p : ℝ × ℝ ↦ φ (clampIcc 0 1 (ψ p)) :=
    hφ.comp_continuous ((continuous_clampIcc 0 1).comp hψ) fun _ ↦ clampIcc_mem_rodInterval _
  have hdg := hi.2.1.continuousOn_derivWithin uniqueDiffOn_rodInterval le_rfl
  have hddf := (contDiffOn_deriv_rod hi.1).continuousOn_derivWithin uniqueDiffOn_rodInterval le_rfl
  have hsum_c : Continuous (fun p : ℝ × ℝ ↦ p.1 + p.2) := continuous_fst.add continuous_snd
  let ξb : ℝ × ℝ → ℝ := fun p ↦ clampIcc τ₀ τ₁ (p.1 + p.2 - 1)
  have hξb : Continuous ξb := (continuous_clampIcc τ₀ τ₁).comp (hsum_c.sub continuous_const)
  have hFξ : Continuous fun p : ℝ × ℝ ↦ extRod F (ξb p) 1 :=
    ((continuous_extRod_clamped hτ hF1).comp (hξb.prodMk continuous_const)).congr fun p ↦ by
      dsimp; rw [clampIcc_eq_self (clampIcc_mem hτ.le _)]
  have hdVLe_c : Continuous fun p : ℝ × ℝ ↦
      dVLe g (derivWithin f rodInterval) F τ₀ τ₁ p.1 (p.1 + p.2) :=
    ((hcl_rod hdg (hsum_c.sub continuous_const)).add
      (hcl_rod hddf (hsum_c.sub continuous_const))).sub
      (hI (fun p s ↦ p.1 + p.2 - s) continuous_const continuous_fst (by fun_prop))
  have hwR : Continuous fun p : ℝ × ℝ ↦
      dWRight g (derivWithin f rodInterval) F τ₀ τ₁ (p.1 + p.2) :=
    (((hcl_rod hdg ((continuous_const.sub hsum_c).add continuous_const)).neg.add
      (hcl_rod hddf ((continuous_const.sub hsum_c).add continuous_const))).sub hFξ).add
      (hI (fun p s ↦ 2 - (p.1 + p.2) + s) continuous_const hξb (by fun_prop))
  have houter := hI (fun p s ↦ p.1 + p.2 - s) hξb continuous_fst (by fun_prop)
  have hdVGe_c : Continuous fun p : ℝ × ℝ ↦
      dVGe bc g (derivWithin f rodInterval) F u v w τ₀ τ₁ p.1 (p.1 + p.2) := by
    cases bc with
    | dirichlet => exact (hwR.neg.add hFξ).sub houter
    | robin σ =>
        have hξ1 : Continuous fun p : ℝ × ℝ ↦ (ξb p, (1 : ℝ)) := hξb.prodMk continuous_const
        exact ((hwR.sub ((continuous_const.mul (((continuous_stripExt hτ.le (z 1)).comp hξ1).add
          ((continuous_stripExt hτ.le (z 2)).comp hξ1))).mul (Real.continuous_cosh.comp
          ((continuous_stripExt hτ.le (z 0)).comp hξ1)))).add hFξ).sub houter
  refine (hdVLe_c.if_le hdVGe_c hsum_c continuous_const fun p hp ↦ ?_).continuousOn
  rw [hp]; exact dVLe_eq_dVGe bc f g hτ hsmall hK hinit hcompat2 hz p.1

private theorem hasDerivWithinAt_v_branch {bc : BdryCondition} {f g : ℝ → ℝ} {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hK1 : ContDiffOn ℝ 1 K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) {z : LocalCharSpace τ₀ τ₁}
    (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z)
    {x₀ x₁ t τ' : ℝ} {τOf ξOf : ℝ → ℝ} (ht : t ∈ Set.Icc x₀ x₁)
    (hτOf : ∀ x ∈ Set.Icc x₀ x₁, HasDerivWithinAt τOf τ' (Set.Icc x₀ x₁) x)
    (hξOf : ∀ x ∈ Set.Icc x₀ x₁, HasDerivWithinAt ξOf 1 (Set.Icc x₀ x₁) x)
    (hτ_mem : ∀ x ∈ Set.Icc x₀ x₁, τOf x ∈ Set.Icc τ₀ τ₁)
    (hlam_mem : ∀ x ∈ Set.Icc x₀ x₁, ξOf x - τOf x ∈ rodInterval) :
    ((∀ x ∈ Set.Icc x₀ x₁, ξOf x ≤ 1 + τ₀) →
      HasDerivWithinAt (fun x ↦ stripExt hτ.le (z 1) (τOf x, ξOf x - τOf x))
        (dVLe g (derivWithin f rodInterval)
          (fun q ↦ K q * Real.exp (-2 * stripExt hτ.le (z 0) q)) τ₀ τ₁ (τOf t) (ξOf t) -
          τ' * (K (τOf t, ξOf t - τOf t) *
            Real.exp (-2 * stripExt hτ.le (z 0) (τOf t, ξOf t - τOf t))))
        (Set.Icc x₀ x₁) t) ∧
    ((∀ x ∈ Set.Icc x₀ x₁, 1 + τ₀ ≤ ξOf x) →
      HasDerivWithinAt (fun x ↦ stripExt hτ.le (z 1) (τOf x, ξOf x - τOf x))
        (dVGe bc g (derivWithin f rodInterval)
          (fun q ↦ K q * Real.exp (-2 * stripExt hτ.le (z 0) q)) (stripExt hτ.le (z 0))
          (stripExt hτ.le (z 1)) (stripExt hτ.le (z 2)) τ₀ τ₁ (τOf t) (ξOf t) -
          τ' * (K (τOf t, ξOf t - τOf t) *
            Real.exp (-2 * stripExt hτ.le (z 0) (τOf t, ξOf t - τOf t))))
        (Set.Icc x₀ x₁) t) := by
  let u := stripExt hτ.le (z 0); let F : ℝ × ℝ → ℝ := fun q ↦ K q * Real.exp (-2 * u q)
  have hi := (compatibleInitData_def bc f g).mp hinit
  have hF1 : ContDiffOn ℝ 1 F (compactStrip τ₀ τ₁) := hK1.mul (ContDiffOn.exp
    (contDiffOn_const.mul (contDiffOn_one_of_isFixedPt bc f g hτ hsmall hK hinit hz)))
  constructor
  · intro hle
    have hξ_rod : ∀ x ∈ Set.Icc x₀ x₁, ξOf x - τ₀ ∈ rodInterval := fun x hx ↦
      mem_rodInterval_iff.mpr ⟨by linarith [(mem_rodInterval_iff.mp (hlam_mem x hx)).1,
        (hτ_mem x hx).1], by linarith [hle x hx]⟩
    have h_eq : ∀ x ∈ Set.Icc x₀ x₁, stripExt hτ.le (z 1) (τOf x, ξOf x - τOf x) =
        g (ξOf x - τ₀) + derivWithin f rodInterval (ξOf x - τ₀) -
        ∫ s in τ₀..τOf x, extRod F (clampIcc τ₀ τ₁ s) (ξOf x + (-1) * s) := fun x hx ↦ by
      let p : compactStrip τ₀ τ₁ :=
        ⟨(τOf x, ξOf x - τOf x), mem_compactStrip_iff.mpr ⟨hτ_mem x hx, hlam_mem x hx⟩⟩
      rw [stripExt_eq_apply hτ.le _ p.2, congrArg (fun φ ↦ φ 1 p) hz.eq.symm,
        charOp_apply_v_le bc f g hτ.le hsmall hK hinit z (by dsimp [p]; linarith [hle x hx])]
      dsimp [p]; simp only [sub_add_cancel]; congr 1
      rw [integral_kern_eq_extRod hτ (F := F) (fun _ ↦ rfl) (hτ_mem x hx).1
        (γ := fun s ↦ ξOf x - s) fun s hsm ↦ ⟨⟨hsm.1, hsm.2.trans (hτ_mem x hx).2⟩,
          mem_rodInterval_iff.mpr ⟨by linarith [(mem_rodInterval_iff.mp (hlam_mem x hx)).1,
            hsm.2], by linarith [hle x hx, hsm.1]⟩⟩]
      simp only [one_mul, neg_mul, sub_eq_add_neg]
    have hcomb := ((hasDerivWithinAt_rod hi.2.1 (hξ_rod t ht)).comp t
      ((hξOf t ht).sub_const τ₀) hξ_rod |>.add ((hasDerivWithinAt_rod
      (contDiffOn_deriv_rod hi.1) (hξ_rod t ht)).comp t ((hξOf t ht).sub_const τ₀) hξ_rod)).sub
      (hasDerivWithinAt_extRod_integral (β := -1) hτ hF1 ht (fun x hx ↦ (hτ_mem x hx).1)
        (fun _ _ ↦ le_rfl) (fun x hx ↦ (hτ_mem x hx).2) (hasDerivWithinAt_const t _ τ₀)
        (hτOf t ht) hξOf)
    refine (hcomb.congr h_eq (h_eq t ht)).congr_deriv ?_
    rw [dVLe, clampIcc_eq_self_rod (hξ_rod t ht), show ξOf t + (-1) * τOf t = ξOf t - τOf t by
      ring, extRod_eq (hlam_mem t ht)]
    simp only [zero_mul, sub_zero, one_mul, mul_one,
      show ∀ s, ξOf t + (-1) * s = ξOf t - s by intro; ring]; dsimp only [F, u]; ring
  · intro hge
    have hξb_m : ∀ x ∈ Set.Icc x₀ x₁, ξOf x - 1 ∈ Set.Icc τ₀ (τOf x) := fun x hx ↦
      ⟨by linarith [hge x hx], by linarith [(mem_rodInterval_iff.mp (hlam_mem x hx)).2]⟩
    have hξb_s : ∀ x ∈ Set.Icc x₀ x₁, ξOf x - 1 ∈ Set.Icc τ₀ τ₁ := fun x hx ↦
      ⟨(hξb_m x hx).1, (hξb_m x hx).2.trans (hτ_mem x hx).2⟩
    have hξ2_r : ∀ x ∈ Set.Icc x₀ x₁, 2 - ξOf x + τ₀ ∈ rodInterval := fun x hx ↦
      mem_rodInterval_iff.mpr ⟨by linarith [(hτ_mem x hx).2,
        (mem_rodInterval_iff.mp (hlam_mem x hx)).2, hsmall], by linarith [hge x hx]⟩
    have h_eq : ∀ x ∈ Set.Icc x₀ x₁, stripExt hτ.le (z 1) (τOf x, ξOf x - τOf x) =
        bdryTerm bc (u (ξOf x - 1, 1))
          (g (2 - ξOf x + τ₀) - derivWithin f rodInterval (2 - ξOf x + τ₀) -
            ∫ s in τ₀..(ξOf x - 1), extRod F (clampIcc τ₀ τ₁ s) (2 - ξOf x + 1 * s)) -
        ∫ s in (ξOf x - 1)..τOf x, extRod F (clampIcc τ₀ τ₁ s) (ξOf x + (-1) * s) := fun x hx ↦ by
      let p : compactStrip τ₀ τ₁ :=
        ⟨(τOf x, ξOf x - τOf x), mem_compactStrip_iff.mpr ⟨hτ_mem x hx, hlam_mem x hx⟩⟩
      have huR_eq : uRight f hτ.le (z 1) (z 2) p = u (ξOf x - 1, 1) := by
        have hu0 := congrArg (fun φ ↦ φ 0 ⟨(ξOf x - 1, 1),
          mem_compactStrip_const_one (hξb_s x hx)⟩) hz.eq
        rw [charOp_apply_u] at hu0
        rw [uRight_eq_of_ge f hτ.le _ _ (by dsimp [p]; linarith [hge x hx]),
          show p.1.1 + p.1.2 - 1 = ξOf x - 1 by dsimp [p]; ring]
        dsimp only [u]; rwa [stripExt_eq_apply hτ.le _ (mem_compactStrip_const_one (hξb_s x hx))]
      rw [stripExt_eq_apply hτ.le _ p.2, congrArg (fun φ ↦ φ 1 p) hz.eq.symm,
        charOp_apply_v_ge bc f g hτ.le hsmall hK hinit z (by dsimp [p]; linarith [hge x hx]),
        huR_eq, wRight_eq_of_ge _ K hτ.le hsmall (z 0) (by dsimp [p]; linarith [hge x hx])]
      dsimp [p]; simp only [show τOf x + (ξOf x - τOf x) - 1 = ξOf x - 1 by ring,
        show 2 - τOf x - (ξOf x - τOf x) = 2 - ξOf x by ring, sub_add_cancel]
      rw [integral_kern_eq_extRod hτ (F := F) (fun _ ↦ rfl) (hξb_m x hx).1
        (γ := fun s ↦ 2 - ξOf x + s) (fun s hsm ↦ ⟨⟨hsm.1, hsm.2.trans (hξb_s x hx).2⟩,
          mem_rodInterval_iff.mpr ⟨by linarith [(mem_rodInterval_iff.mp (hξ2_r x hx)).1, hsm.1],
            by linarith [hsm.2]⟩⟩),
        integral_kern_eq_extRod hτ (F := F) (fun _ ↦ rfl) (hξb_m x hx).2
        (γ := fun s ↦ ξOf x - s) (fun s hsm ↦ ⟨⟨(hξb_m x hx).1.trans hsm.1,
          hsm.2.trans (hτ_mem x hx).2⟩, mem_rodInterval_iff.mpr ⟨by
            linarith [(mem_rodInterval_iff.mp (hlam_mem x hx)).1, hsm.2], by linarith [hsm.1]⟩⟩)]
      simp only [one_mul, neg_mul, sub_eq_add_neg]
    have hξb_d : ∀ x ∈ Set.Icc x₀ x₁, HasDerivWithinAt (fun r ↦ ξOf r - 1) 1 (Set.Icc x₀ x₁) x :=
      fun x hx ↦ (hξOf x hx).sub_const 1
    have hd_wR : HasDerivWithinAt (fun x ↦ g (2 - ξOf x + τ₀) -
          derivWithin f rodInterval (2 - ξOf x + τ₀) -
          ∫ s in τ₀..(ξOf x - 1), extRod F (clampIcc τ₀ τ₁ s) (2 - ξOf x + 1 * s))
        (dWRight g (derivWithin f rodInterval) F τ₀ τ₁ (ξOf t)) (Set.Icc x₀ x₁) t := by
      have hξ2_d := ((hξOf t ht).const_sub 2).add_const τ₀
      refine (((hasDerivWithinAt_rod hi.2.1 (hξ2_r t ht)).comp t hξ2_d hξ2_r |>.sub
        ((hasDerivWithinAt_rod (contDiffOn_deriv_rod hi.1) (hξ2_r t ht)).comp t
          hξ2_d hξ2_r)).sub
        (hasDerivWithinAt_extRod_integral hτ hF1 (α := fun r ↦ 2 - ξOf r) (α' := -1) (β := 1) ht
          (fun x hx ↦ (hξb_s x hx).1) (fun _ _ ↦ le_rfl) (fun x hx ↦ (hξb_s x hx).2)
          (hasDerivWithinAt_const t _ τ₀) (hξb_d t ht)
          fun x hx ↦ (hξOf x hx).const_sub 2)).congr_deriv ?_
      dsimp only [dWRight]; rw [clampIcc_eq_self (hξb_s t ht), clampIcc_eq_self_rod (hξ2_r t ht),
        show 2 - ξOf t + 1 * (ξOf t - 1) = 1 by ring]
      simp only [one_mul, mul_neg, mul_one, zero_mul, neg_mul,
        intervalIntegral.integral_neg, sub_eq_add_neg]; ring
    have hd_out := hasDerivWithinAt_extRod_integral hτ hF1 (α := ξOf) (α' := 1) (β := -1) ht
      (fun x hx ↦ (hξb_m x hx).2) (fun x hx ↦ (hξb_s x hx).1) (fun x hx ↦ (hτ_mem x hx).2)
      (hξb_d t ht) (hτOf t ht) hξOf
    have hu1_p : ContDiffOn ℝ 1 u (Set.Icc τ₀ τ₁ ×ˢ rodInterval) := by
      rw [← compactStrip_def]
      exact contDiffOn_one_of_isFixedPt bc f g hτ hsmall hK hinit hz
    have hd_uR : HasDerivWithinAt (fun x ↦ u (ξOf x - 1, 1)) ((1 / 2) *
        (stripExt hτ.le (z 1) (ξOf t - 1, 1) + stripExt hτ.le (z 2) (ξOf t - 1, 1)))
        (Set.Icc x₀ x₁) t := by
      have hcomp := (hasDerivWithinAt_partialTauOn (uniqueDiffOn_Icc hτ) hu1_p
        (p := (ξOf t - 1, 1)) ⟨hξb_s t ht, one_mem_rodInterval⟩).comp t (hξb_d t ht) hξb_s
      change HasDerivWithinAt (fun x ↦ u (ξOf x - 1, 1))
        (partialTauOn (Set.Icc τ₀ τ₁) (stripExt hτ.le (z 0)) (ξOf t - 1, 1) * 1)
        (Set.Icc x₀ x₁) t at hcomp
      rwa [partialTauOn_of_isFixedPt bc f g hτ hsmall hK hinit hz
        (mem_compactStrip_const_one (hξb_s t ht)), mul_one] at hcomp
    have hd_bdry : HasDerivWithinAt (fun x ↦ bdryTerm bc (u (ξOf x - 1, 1))
          (g (2 - ξOf x + τ₀) - derivWithin f rodInterval (2 - ξOf x + τ₀) -
            ∫ s in τ₀..(ξOf x - 1), extRod F (clampIcc τ₀ τ₁ s) (2 - ξOf x + 1 * s)))
        (match bc with
          | .dirichlet => -dWRight g (derivWithin f rodInterval) F τ₀ τ₁ (ξOf t)
          | .robin σ => dWRight g (derivWithin f rodInterval) F τ₀ τ₁ (ξOf t) -
              σ * (stripExt hτ.le (z 1) (ξOf t - 1, 1) + stripExt hτ.le (z 2) (ξOf t - 1, 1)) *
                Real.cosh (u (ξOf t - 1, 1))) (Set.Icc x₀ x₁) t := by
      cases bc with
      | dirichlet =>
          exact hd_wR.neg.congr (fun _ _ ↦ by simp only [bdryTerm_dirichlet, Pi.neg_apply])
            (by simp only [bdryTerm_dirichlet, Pi.neg_apply])
      | robin σ =>
          exact ((hd_wR.sub (hd_uR.sinh.const_mul (2 * σ))).congr
            (fun _ _ ↦ by simp only [bdryTerm_robin, Pi.sub_apply])
            (by simp only [bdryTerm_robin, Pi.sub_apply])).congr_deriv (by ring)
    refine ((hd_bdry.sub hd_out).congr h_eq (h_eq t ht)).congr_deriv ?_
    cases bc <;> dsimp only [dVGe, F, u] <;> rw [clampIcc_eq_self (hξb_s t ht),
      show ξOf t + (-1) * (ξOf t - 1) = 1 by ring, show ξOf t + (-1) * τOf t = ξOf t - τOf t by
      ring, extRod_eq (hlam_mem t ht), extRod_eq one_mem_rodInterval] <;>
      simp only [one_mul, show ∀ s, ξOf t + (-1) * s = ξOf t - s by intro; ring] <;> ring

/-- Second component `v = stripExt hτ.le (z 1)` of a fixed point of `charOp` is `C^1` on
`compactStrip τ₀ τ₁` when `K ∈ C^1` and second-order compatibility holds. -/
theorem contDiffOn_one_v_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hK1 : ContDiffOn ℝ 1 K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) (hcompat2 : CompatSecondOrder bc f g K τ₀)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z) :
    ContDiffOn ℝ 1 (stripExt hτ.le (z 1)) (compactStrip τ₀ τ₁) := by
  let u := stripExt hτ.le (z 0); let v := stripExt hτ.le (z 1); let w := stripExt hτ.le (z 2)
  let F : ℝ × ℝ → ℝ := fun q ↦ K q * Real.exp (-2 * u q)
  let dV : ℝ × ℝ → ℝ := fun p ↦
    if p.1 + p.2 ≤ 1 + τ₀ then dVLe g (derivWithin f rodInterval) F τ₀ τ₁ p.1 (p.1 + p.2)
    else dVGe bc g (derivWithin f rodInterval) F u v w τ₀ τ₁ p.1 (p.1 + p.2)
  have hdV_c := continuousOn_dV_glued bc f g hτ hsmall hK hK1 hinit hcompat2 hz
  have hF_c : ContinuousOn F (compactStrip τ₀ τ₁) := hK.mul (Real.continuous_exp.comp_continuousOn
    ((contDiffOn_one_of_isFixedPt bc f g hτ hsmall hK hinit hz).continuousOn.const_smul (-2 : ℝ)))
  have h_glued : ∀ {x₀ x₁ c t τ' : ℝ} {τOf ξOf : ℝ → ℝ}, c ∈ Set.Icc x₀ x₁ → t ∈ Set.Icc x₀ x₁ →
      (∀ x ∈ Set.Icc x₀ x₁, HasDerivWithinAt τOf τ' (Set.Icc x₀ x₁) x) →
      (∀ x ∈ Set.Icc x₀ x₁, HasDerivWithinAt ξOf 1 (Set.Icc x₀ x₁) x) →
      (∀ x ∈ Set.Icc x₀ x₁, τOf x ∈ Set.Icc τ₀ τ₁) →
      (∀ x ∈ Set.Icc x₀ x₁, ξOf x - τOf x ∈ rodInterval) →
      (∀ x ∈ Set.Icc x₀ c, ξOf x ≤ 1 + τ₀) → (∀ x ∈ Set.Icc c x₁, 1 + τ₀ ≤ ξOf x) →
      ξOf c = 1 + τ₀ → HasDerivWithinAt (fun x ↦ v (τOf x, ξOf x - τOf x))
        (dV (τOf t, ξOf t - τOf t) - τ' * F (τOf t, ξOf t - τOf t)) (Set.Icc x₀ x₁) t := by
    intro x₀ x₁ c t τ' τOf ξOf hc ht hτOf hξOf hτm hlamm hle hge heqc
    refine (hasDerivWithinAt_piecewise_Icc hc ht
      (fun h ↦ (hasDerivWithinAt_v_branch hτ hsmall hK hK1 hinit hz ⟨ht.1, h⟩
        (fun x hx ↦ (hτOf x ⟨hx.1, hx.2.trans hc.2⟩).mono (Set.Icc_subset_Icc_right hc.2))
        (fun x hx ↦ (hξOf x ⟨hx.1, hx.2.trans hc.2⟩).mono (Set.Icc_subset_Icc_right hc.2))
        (fun x hx ↦ hτm x ⟨hx.1, hx.2.trans hc.2⟩)
        (fun x hx ↦ hlamm x ⟨hx.1, hx.2.trans hc.2⟩)).1 hle)
      (fun h ↦ (hasDerivWithinAt_v_branch hτ hsmall hK hK1 hinit hz ⟨h, ht.2⟩
        (fun x hx ↦ (hτOf x ⟨hc.1.trans hx.1, hx.2⟩).mono (Set.Icc_subset_Icc_left hc.1))
        (fun x hx ↦ (hξOf x ⟨hc.1.trans hx.1, hx.2⟩).mono (Set.Icc_subset_Icc_left hc.1))
        (fun x hx ↦ hτm x ⟨hc.1.trans hx.1, hx.2⟩)
        (fun x hx ↦ hlamm x ⟨hc.1.trans hx.1, hx.2⟩)).2 hge) fun heq ↦ by
        rw [heq, heqc, dVLe_eq_dVGe bc f g hτ hsmall hK hinit hcompat2 hz]).congr_deriv ?_
    dsimp only [dV, F, u, v, w]; rw [add_sub_cancel]
    by_cases h1 : t ≤ c <;> by_cases h2 : ξOf t ≤ 1 + τ₀ <;> simp only [h1, h2, ↓reduceIte]
    · exact absurd (hle t ⟨ht.1, h1⟩) h2
    · rw [le_antisymm h2 (hge t ⟨(not_le.mp h1).le, ht.2⟩),
        dVLe_eq_dVGe bc f g hτ hsmall hK hinit hcompat2 hz]
  refine (contDiffOn_one_compactStrip_of_partials hτ (hdV_c.sub hF_c) hdV_c ?_ ?_).1
  · intro p hp; have hpm := mem_compactStrip_iff.mp hp
    by_cases htop : τ₁ + p.2 ≤ 1 + τ₀
    · refine (((hasDerivWithinAt_v_branch hτ hsmall hK hK1 hinit hz hpm.1 (τOf := fun r ↦ r)
        (ξOf := fun r ↦ r + p.2) (fun x _ ↦ hasDerivWithinAt_id x _)
        (fun x _ ↦ by simpa using ((hasDerivAt_id x).add_const p.2).hasDerivWithinAt)
        (fun _ hx ↦ hx) (fun _ _ ↦ by simpa using hpm.2)).1 fun _ hx ↦ by
        linarith [hx.2, htop]).congr (fun _ _ ↦ by simp only [add_sub_cancel_left])
        (by simp only [add_sub_cancel_left])).congr_deriv ?_
      change _ = dV p - F p; dsimp only [dV, F, u]
      rw [ite_eq_left_iff.mpr fun h ↦ (h (by linarith [hpm.1.2, htop])).elim]; simp
    · push Not at htop
      refine ((h_glued (c := 1 + τ₀ - p.2)
        ⟨by linarith [(mem_rodInterval_iff.mp hpm.2).2], by linarith⟩ hpm.1
        (τOf := fun r ↦ r) (ξOf := fun r ↦ r + p.2) (fun x _ ↦ hasDerivWithinAt_id x _)
        (fun x _ ↦ by simpa using ((hasDerivAt_id x).add_const p.2).hasDerivWithinAt)
        (fun _ hx ↦ hx) (fun _ _ ↦ by simpa using hpm.2) (fun _ hx ↦ by linarith [hx.2])
        (fun _ hx ↦ by linarith [hx.1]) (by ring)).congr
        (fun _ _ ↦ by simp only [add_sub_cancel_left]; rfl)
        (by simp only [add_sub_cancel_left]; rfl)).congr_deriv ?_
      dsimp only [dV, F, u, v, w]; simp only [one_mul, add_sub_cancel_left]; rfl
  · intro p hp; have hpm := mem_compactStrip_iff.mp hp
    have hgl : HasDerivWithinAt (fun y ↦ v (p.1, y)) (dV p) (Set.Icc 0 1) p.2 :=
      ((h_glued (c := 1 + τ₀ - p.1)
        ⟨by linarith [hpm.1.2, hsmall], by linarith [hpm.1.1]⟩
        (mem_rodInterval_iff.mp hpm.2) (τOf := fun _ ↦ p.1) (ξOf := fun y ↦ p.1 + y)
        (fun x _ ↦ hasDerivWithinAt_const x _ p.1)
        (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_add p.1).hasDerivWithinAt)
        (fun _ _ ↦ hpm.1) (fun _ hx ↦ by simpa using mem_rodInterval_iff.mpr hx)
        (fun _ hx ↦ by linarith [hx.2]) (fun _ hx ↦ by linarith [hx.1]) (by ring)).congr
        (fun _ _ ↦ by simp only [add_sub_cancel_left])
        (by simp only [add_sub_cancel_left])).congr_deriv
        (by simp only [zero_mul, sub_zero, add_sub_cancel_left])
    rwa [← rodInterval_def] at hgl

/-! ### 4. Spatial Reflection Symmetry, `C^1` of `w`, `C^2` of `u`, and Wave PDE -/

private def revStrip (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 1 - p.2)

private theorem mem_rodInterval_one_sub {y : ℝ} : 1 - y ∈ rodInterval ↔ y ∈ rodInterval := by
  simp only [mem_rodInterval_iff]; constructor <;> intro h <;> exact ⟨by linarith, by linarith⟩

private theorem mem_compactStrip_rev {τ₀ τ₁ : ℝ} {p : ℝ × ℝ} :
    revStrip p ∈ compactStrip τ₀ τ₁ ↔ p ∈ compactStrip τ₀ τ₁ := by
  simp only [mem_compactStrip_iff, revStrip, mem_rodInterval_one_sub]

private theorem derivWithin_one_sub {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ rodInterval) {y : ℝ}
    (hy : y ∈ rodInterval) :
    derivWithin (fun z ↦ φ (1 - z)) rodInterval y = -derivWithin φ rodInterval (1 - y) := by
  have hd := (hasDerivWithinAt_rod hφ (mem_rodInterval_one_sub.mpr hy)).comp y
    (hasDerivAt_id y |>.const_sub 1).hasDerivWithinAt (fun _ hz ↦ mem_rodInterval_one_sub.mpr hz)
  simpa only [Function.comp_def, mul_neg, mul_one] using
    hd.derivWithin (uniqueDiffOn_rodInterval y hy)

private theorem compatInitData_reflect {bc : BdryCondition} {f g : ℝ → ℝ}
    (hinit : CompatibleInitData bc f g) :
    CompatibleInitData bc (fun y ↦ f (1 - y)) (fun y ↦ g (1 - y)) := by
  have hi := (compatibleInitData_def bc f g).mp hinit
  have hrev : ContDiffOn ℝ 2 (fun y : ℝ ↦ 1 - y) rodInterval := contDiffOn_const.sub contDiffOn_id
  refine (compatibleInitData_def bc _ _).mpr
    ⟨hi.1.comp hrev (fun _ hz ↦ mem_rodInterval_one_sub.mpr hz),
     hi.2.1.comp (hrev.of_le one_le_two) (fun _ hz ↦ mem_rodInterval_one_sub.mpr hz), ?_⟩
  cases bc with
  | dirichlet => simp [hi.2.2]
  | robin σ =>
      rw [derivWithin_one_sub (hi.1.of_le one_le_two) zero_mem_rodInterval,
        derivWithin_one_sub (hi.1.of_le one_le_two) one_mem_rodInterval]; simp [hi.2.2]

private theorem compatSecondOrder_reflect {bc : BdryCondition} {f g : ℝ → ℝ} {K : ℝ × ℝ → ℝ}
    {τ₀ : ℝ} (hc2 : CompatSecondOrder bc f g K τ₀) (hf : ContDiffOn ℝ 2 f rodInterval)
    (hg : ContDiffOn ℝ 1 g rodInterval) :
    CompatSecondOrder bc (fun y ↦ f (1 - y)) (fun y ↦ g (1 - y)) (fun p ↦ K (revStrip p)) τ₀ := by
  cases bc with
  | dirichlet =>
      rw [compatSecondOrder_dirichlet_iff] at hc2 ⊢
      have hcongr : ∀ y ∈ rodInterval,
          derivWithin (derivWithin (fun z ↦ f (1 - z)) rodInterval) rodInterval y =
            derivWithin (derivWithin f rodInterval) rodInterval (1 - y) := fun y hy ↦ by
        rw [derivWithin_congr (fun _ hz ↦ derivWithin_one_sub (hf.of_le one_le_two) hz)
          (derivWithin_one_sub (hf.of_le one_le_two) hy)]
        have hd := ((hasDerivWithinAt_rod (contDiffOn_deriv_rod hf)
          (mem_rodInterval_one_sub.mpr hy)).comp y (hasDerivAt_id y |>.const_sub 1).hasDerivWithinAt
            (fun _ hz ↦ mem_rodInterval_one_sub.mpr hz)).neg
        change HasDerivWithinAt (fun z ↦ -derivWithin f rodInterval (1 - z)) _ rodInterval y at hd
        simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using
          hd.derivWithin (uniqueDiffOn_rodInterval y hy)
      rw [hcongr 0 zero_mem_rodInterval, hcongr 1 one_mem_rodInterval]; simp [revStrip, hc2]
  | robin σ =>
      rw [compatSecondOrder_robin_iff] at hc2 ⊢
      rw [derivWithin_one_sub hg zero_mem_rodInterval, derivWithin_one_sub hg one_mem_rodInterval]
      simp [hc2]

private theorem isFixedPt_reflect (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z) :
    let revSub : C(compactStrip τ₀ τ₁, compactStrip τ₀ τ₁) :=
      ⟨fun p ↦ ⟨revStrip p.1, mem_compactStrip_rev.mpr p.2⟩,
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_const.sub (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
    have hK' : ContinuousOn (fun p ↦ K (revStrip p)) (compactStrip τ₀ τ₁) :=
      hK.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
        fun _ hp ↦ mem_compactStrip_rev.mpr hp
    IsFixedPt (charOp bc (fun y ↦ f (1 - y)) (fun y ↦ g (1 - y)) hτ.le hsmall hK'
      (compatInitData_reflect hinit))
      (mkCharTuple ((z 0).comp revSub) ((z 2).comp revSub) ((z 1).comp revSub)) := by
  intro revSub hK'; let J := Set.Icc τ₀ τ₁; let u := stripExt hτ.le (z 0)
  let u' : ℝ × ℝ → ℝ := fun p ↦ u (revStrip p)
  have hu1 := contDiffOn_one_of_isFixedPt bc f g hτ hsmall hK hinit hz
  have hu'1 : ContDiffOn ℝ 1 u' (compactStrip τ₀ τ₁) := hu1.comp
    (contDiffOn_fst.prodMk (contDiffOn_const.sub contDiffOn_snd))
    fun _ hp ↦ mem_compactStrip_rev.mpr hp
  have hu1p : ContDiffOn ℝ 1 u (J ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hJ := uniqueDiffOn_Icc hτ
  have hpt : ∀ p ∈ compactStrip τ₀ τ₁, partialTauOn J u' p = partialTauOn J u (revStrip p) :=
    fun p hp ↦ by
      have hp' := mem_compactStrip_iff.mp (mem_compactStrip_rev.mpr hp)
      rw [partialTauOn_def]; exact (hasDerivWithinAt_partialTauOn hJ hu1p (p := revStrip p)
        ⟨hp'.1, hp'.2⟩).derivWithin (hJ p.1 (mem_compactStrip_iff.mp hp).1)
  have hpl : ∀ p ∈ compactStrip τ₀ τ₁, partialLambda u' p = -partialLambda u (revStrip p) := by
    intro p hp; have hp' := mem_compactStrip_iff.mp (mem_compactStrip_rev.mpr hp)
    have hd := (hasDerivWithinAt_partialLambda hu1p (p := revStrip p) ⟨hp'.1, hp'.2⟩).comp p.2
      ((hasDerivWithinAt_id p.2 rodInterval).const_sub 1) fun _ hz ↦ mem_rodInterval_one_sub.mpr hz
    rw [partialLambda_def]; simpa only [Function.comp_def, id_eq, mul_neg, mul_one, u', revStrip]
      using hd.derivWithin (uniqueDiffOn_rodInterval p.2 (mem_compactStrip_iff.mp hp).2)
  have hnp : ∀ p ∈ compactStrip τ₀ τ₁, nullPlusOn J u' p = nullMinusOn J u (revStrip p) :=
    fun p hp ↦ by rw [nullPlusOn_def, nullMinusOn_def, hpt p hp, hpl p hp]; ring
  have hnm : ∀ p ∈ compactStrip τ₀ τ₁, nullMinusOn J u' p = nullPlusOn J u (revStrip p) :=
    fun p hp ↦ by rw [nullMinusOn_def, nullPlusOn_def, hpt p hp, hpl p hp]; ring
  have hw := characteristicWave_of_isFixedPt bc f g hτ hsmall hK hinit hz
  have hw' : SatisfiesCharacteristicWaveOn J (fun p ↦ K (revStrip p)) u' :=
    ⟨fun s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂ ↦ by
      rw [hnp _ (mem_compactStrip_iff.mpr ⟨⟨hs₂.1, hs₂.2⟩, hy₂⟩),
        hnp _ (mem_compactStrip_iff.mpr ⟨⟨hs₁.1, hs₁.2⟩, hy₁⟩)]
      simpa [revStrip, u', show ∀ s, 1 - (ξ - s) = (1 - ξ) + s by intro; ring] using
        hw.nullMinus_along_plus (η := 1 - ξ) hs hs₁ hs₂
          (by simpa [show 1 - ξ + s₁ = 1 - (ξ - s₁) by ring] using mem_rodInterval_one_sub.mpr hy₁)
          (by simpa [show 1 - ξ + s₂ = 1 - (ξ - s₂) by ring] using mem_rodInterval_one_sub.mpr hy₂),
     fun s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂ ↦ by
      rw [hnm _ (mem_compactStrip_iff.mpr ⟨⟨hs₂.1, hs₂.2⟩, hy₂⟩),
        hnm _ (mem_compactStrip_iff.mpr ⟨⟨hs₁.1, hs₁.2⟩, hy₁⟩)]
      simpa [revStrip, u', show ∀ s, 1 - (η + s) = (1 - η) - s by intro; ring] using
        hw.nullPlus_along_minus (ξ := 1 - η) hs hs₁ hs₂
          (by simpa [show 1 - η - s₁ = 1 - (η + s₁) by ring] using mem_rodInterval_one_sub.mpr hy₁)
          (by simpa [show 1 - η - s₂ = 1 - (η + s₂) by ring] using mem_rodInterval_one_sub.mpr hy₂)⟩
  have hu0' : ∀ y ∈ rodInterval, u' (τ₀, y) = f (1 - y) := fun y hy ↦ by
    simpa [u', revStrip] using
      (init_of_isFixedPt bc f g hτ hsmall hK hinit hz (mem_rodInterval_one_sub.mpr hy)).1
  have hut0' : ∀ y ∈ rodInterval, partialTauOn J u' (τ₀, y) = g (1 - y) := fun y hy ↦ by
    rw [hpt _ (mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ.le⟩, hy⟩)]
    exact (init_of_isFixedPt bc f g hτ hsmall hK hinit hz (mem_rodInterval_one_sub.mpr hy)).2
  let uC : C(compactStrip τ₀ τ₁, ℝ) := ⟨fun p ↦ u' p.1, hu'1.continuousOn.domRestrict⟩
  let vC : C(compactStrip τ₀ τ₁, ℝ) :=
    ⟨fun p ↦ nullPlusOn J u' p.1, (continuousOn_nullPlusOn_compactStrip hτ hu'1).domRestrict⟩
  let wC : C(compactStrip τ₀ τ₁, ℝ) :=
    ⟨fun p ↦ nullMinusOn J u' p.1, (continuousOn_nullMinusOn_compactStrip hτ hu'1).domRestrict⟩
  have heq_t : mkCharTuple uC vC wC =
      mkCharTuple ((z 0).comp revSub) ((z 2).comp revSub) ((z 1).comp revSub) := by
    ext i p; fin_cases i
    · dsimp; rw [mkCharTuple_zero, mkCharTuple_zero]
      exact stripExt_eq_apply hτ.le _ (mem_compactStrip_rev.mpr p.2)
    · dsimp; rw [mkCharTuple_one, mkCharTuple_one]
      change nullPlusOn J u' p.1 = (z 2) ⟨revStrip p.1, mem_compactStrip_rev.mpr p.2⟩
      rw [hnp p.1 p.2, nullMinusOn_of_isFixedPt bc f g hτ hsmall hK hinit hz
        (mem_compactStrip_rev.mpr p.2), stripExt_eq_apply hτ.le]
    · dsimp; rw [mkCharTuple_two, mkCharTuple_two]
      change nullMinusOn J u' p.1 = (z 1) ⟨revStrip p.1, mem_compactStrip_rev.mpr p.2⟩
      rw [hnm p.1 p.2, nullPlusOn_of_isFixedPt bc f g hτ hsmall hK hinit hz
        (mem_compactStrip_rev.mpr p.2), stripExt_eq_apply hτ.le]
  rw [← heq_t]
  cases bc with
  | dirichlet =>
      exact isFixedPt_of_characteristicWave .dirichlet _ _ hτ hsmall hK' hu'1 hw'
        (fun τ hτm ↦ let hb := bdry_dirichlet_of_isFixedPt f g hτ hsmall hK hinit hz hτm
          ⟨by simpa [u', revStrip] using hb.2, by simpa [u', revStrip] using hb.1⟩)
        (compatInitData_reflect hinit) hu0' hut0'
  | robin σ =>
      exact isFixedPt_of_characteristicWave (.robin σ) _ _ hτ hsmall hK' hu'1 hw'
        (fun τ hτm ↦ by
          have hb := bdry_robin_of_isFixedPt σ f g hτ hsmall hK hinit hz hτm
          rw [hpl _ (mem_compactStrip_const_zero hτm), hpl _ (mem_compactStrip_const_one hτm)]
          simp only [u', revStrip, sub_zero, sub_self]; constructor <;> linarith [hb.1, hb.2])
        (compatInitData_reflect hinit) hu0' hut0'

/-- Third component `w = stripExt hτ.le (z 2)` of a fixed point of `charOp` is `C^1` on
`compactStrip τ₀ τ₁` when `K ∈ C^1` and second-order compatibility holds. -/
theorem contDiffOn_one_w_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hK1 : ContDiffOn ℝ 1 K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) (hcompat2 : CompatSecondOrder bc f g K τ₀)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z) :
    ContDiffOn ℝ 1 (stripExt hτ.le (z 2)) (compactStrip τ₀ τ₁) := by
  have hi := (compatibleInitData_def bc f g).mp hinit
  have hrev_c : ContDiffOn ℝ 1 revStrip (compactStrip τ₀ τ₁) :=
    contDiffOn_fst.prodMk (contDiffOn_const.sub contDiffOn_snd)
  have hK'1 := hK1.comp hrev_c fun _ hp ↦ mem_compactStrip_rev.mpr hp
  have hv_rev := contDiffOn_one_v_of_isFixedPt bc (fun y ↦ f (1 - y)) (fun y ↦ g (1 - y))
    hτ hsmall hK'1.continuousOn hK'1 (compatInitData_reflect hinit)
    (compatSecondOrder_reflect hcompat2 hi.1 hi.2.1)
    (isFixedPt_reflect bc f g hτ hsmall hK hinit hz)
  refine (hv_rev.comp hrev_c fun _ hp ↦ mem_compactStrip_rev.mpr hp).congr fun p hp ↦ ?_
  dsimp only [Function.comp_def, mkCharTuple_one]
  rw [stripExt_eq_apply hτ.le _ (mem_compactStrip_rev.mpr hp), stripExt_eq_apply hτ.le _ hp]
  simp [revStrip]

/-- First component `u = stripExt hτ.le (z 0)` of a fixed point of `charOp` is `C^2` on
`compactStrip τ₀ τ₁` when `K ∈ C^1` and second-order compatibility holds. -/
theorem contDiffOn_two_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hK1 : ContDiffOn ℝ 1 K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) (hcompat2 : CompatSecondOrder bc f g K τ₀)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z) :
    ContDiffOn ℝ 2 (stripExt hτ.le (z 0)) (compactStrip τ₀ τ₁) := by
  let S := compactStrip τ₀ τ₁
  let u := stripExt hτ.le (z 0); let v := stripExt hτ.le (z 1); let w := stripExt hτ.le (z 2)
  have hu1 := contDiffOn_one_of_isFixedPt bc f g hτ hsmall hK hinit hz
  have hv1 := contDiffOn_one_v_of_isFixedPt bc f g hτ hsmall hK hK1 hinit hcompat2 hz
  have hw1 := contDiffOn_one_w_of_isFixedPt bc f g hτ hsmall hK hK1 hinit hcompat2 hz
  have hu1p : ContDiffOn ℝ 1 u (Set.Icc τ₀ τ₁ ×ˢ rodInterval) := by rwa [← compactStrip_def]
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    ((1 / 2 : ℝ) * (v p + w p)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((1 / 2 : ℝ) * (v p - w p)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (uniqueDiffOn_compactStrip hτ)]
  refine ⟨fun h ↦ by simp at h, L, ((contDiffOn_const.mul (hv1.add hw1)).smul contDiffOn_const).add
    ((contDiffOn_const.mul (hv1.sub hw1)).smul contDiffOn_const), fun p hp ↦ ?_⟩
  have hLeq : fderivWithin ℝ u S p = L p := by
    apply ContinuousLinearMap.ext; intro d
    rw [show S = Set.Icc τ₀ τ₁ ×ˢ rodInterval from compactStrip_def τ₀ τ₁,
      fderivWithin_apply_eq_partials (uniqueDiffOn_Icc hτ) hu1p (compactStrip_def τ₀ τ₁ ▸ hp) d,
      partialTauOn_of_isFixedPt bc f g hτ hsmall hK hinit hz hp,
      partialLambda_of_isFixedPt bc f g hτ hsmall hK hinit hz hp]
    dsimp [L]; simp [smul_eq_mul]; ring
  rw [← hLeq]; exact (hu1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt

/-- Classical pointwise wave PDE `-ü + u'' = K e^{-2u}` on `compactStrip τ₀ τ₁` for any fixed
point of `charOp` with `K ∈ C^1` and second-order compatibility. -/
theorem wavePDE_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hK1 : ContDiffOn ℝ 1 K (compactStrip τ₀ τ₁))
    (hinit : CompatibleInitData bc f g) (hcompat2 : CompatSecondOrder bc f g K τ₀)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z) :
    SatisfiesWavePDEOn (Set.Icc τ₀ τ₁) K (stripExt hτ.le (z 0)) := by
  let J := Set.Icc τ₀ τ₁; let u := stripExt hτ.le (z 0)
  have hu2 := contDiffOn_two_of_isFixedPt bc f g hτ hsmall hK hK1 hinit hcompat2 hz
  have hu2p : ContDiffOn ℝ 2 u (J ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hJ := uniqueDiffOn_Icc hτ
  obtain ⟨htau_c1, hlam_c1⟩ := contDiffOn_tau_lambda hJ hu2p
  have hplus_c1 : ContDiffOn ℝ 1 (nullPlusOn J u) (J ×ˢ rodInterval) := by
    rw [nullPlusOn_eq]; exact htau_c1.add hlam_c1
  have hJint : (interior J).Nonempty := by
    rw [interior_Icc]; exact ⟨(τ₀ + τ₁) / 2, by linarith, by linarith⟩
  have hw := characteristicWave_of_isFixedPt bc f g hτ hsmall hK hinit hz
  have h_int : Set.EqOn (fun p ↦ -partialTauSqOn J u p + partialLambdaSq u p)
      (fun p ↦ K p * Real.exp (-2 * u p)) (interior (J ×ˢ rodInterval)) := fun p hp ↦ by
    have hp' := hp; rw [interior_prod_eq, interior_Icc, rodInterval_def, interior_Icc] at hp'
    rcases hp' with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    let δ := min (min (p.1 - τ₀) (τ₁ - p.1)) (min p.2 (1 - p.2)) / 2
    have hδ : 0 < δ := by positivity
    have hδh : δ ≤ min (min (p.1 - τ₀) (τ₁ - p.1)) (min p.2 (1 - p.2)) :=
      div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 2)
    have hδ1 := hδh.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ2 := hδh.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hδ3 := hδh.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ4 := hδh.trans ((min_le_right _ _).trans (min_le_right _ _))
    let ξ := p.1 + p.2
    have hmaps : MapsTo (fun r ↦ (r, ξ - r)) (Set.Icc (p.1 - δ) (p.1 + δ)) (J ×ˢ rodInterval) :=
      fun r hr ↦ ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
        mem_rodInterval_iff.mpr ⟨by dsimp [ξ]; linarith [hr.2], by dsimp [ξ]; linarith [hr.1]⟩⟩
    have hd1 : HasDerivWithinAt (fun r ↦ nullPlusOn J u (r, ξ - r))
        (nullMinusOn J (nullPlusOn J u) p) (Set.Icc (p.1 - δ) (p.1 + δ)) p.1 := by
      simpa [ξ] using hasDerivWithinAt_along_nullMinus hJ hplus_c1 hmaps
        (⟨by linarith, by linarith⟩ : p.1 ∈ Set.Icc (p.1 - δ) (p.1 + δ))
    have hF_c : ContinuousOn (fun r ↦ -K (r, ξ - r) * Real.exp (-2 * u (r, ξ - r)))
        (Set.Icc (p.1 - δ) (p.1 + δ)) :=
      ((hK.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
        fun r hr ↦ by rw [compactStrip_def]; exact hmaps hr).neg).mul
        (Real.continuous_exp.comp_continuousOn (((hu2p.of_le one_le_two).continuousOn.comp
          (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id)) hmaps).const_smul
          (-2 : ℝ)))
    have hd2 : HasDerivWithinAt (fun x ↦ nullPlusOn J u (p.1 - δ, ξ - (p.1 - δ)) +
          ∫ s in (p.1 - δ)..x, (-K (s, ξ - s) * Real.exp (-2 * u (s, ξ - s))))
        (-K (p.1, ξ - p.1) * Real.exp (-2 * u (p.1, ξ - p.1)))
        (Set.Icc (p.1 - δ) (p.1 + δ)) p.1 :=
      ((intervalIntegral.integral_hasDerivAt_right
        ((hF_c.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
          (by linarith))
        ((hF_c.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo p.1
          ⟨by linarith, by linarith⟩)
        (hF_c.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))).const_add
        (nullPlusOn J u (p.1 - δ, ξ - (p.1 - δ)))).hasDerivWithinAt
    have h_eq_loc : ∀ r ∈ Set.Icc (p.1 - δ) (p.1 + δ), nullPlusOn J u (r, ξ - r) =
        nullPlusOn J u (p.1 - δ, ξ - (p.1 - δ)) +
          ∫ s in (p.1 - δ)..r, (-K (s, ξ - s) * Real.exp (-2 * u (s, ξ - s))) := fun r hr ↦ by
      have h1 := hmaps (x := p.1 - δ) ⟨le_rfl, by linarith⟩; have h2 := hmaps hr
      have hwv := hw.nullPlus_along_minus (s₁ := p.1 - δ) (s₂ := r) (ξ := ξ)
        (by linarith [hr.1]) h1.1 h2.1 h1.2 h2.2
      simp only [neg_mul, intervalIntegral.integral_neg] at hwv ⊢; linarith
    have hu_d := uniqueDiffOn_Icc (by linarith : p.1 - δ < p.1 + δ) p.1 ⟨by linarith, by linarith⟩
    have hder_eq : nullMinusOn J (nullPlusOn J u) p = -K p * Real.exp (-2 * u p) := by
      have h2 := hd2.congr h_eq_loc (h_eq_loc p.1 ⟨by linarith, by linarith⟩)
      rw [← hd1.derivWithin hu_d, h2.derivWithin hu_d]; simp [ξ]
    have hptau : partialTauOn J (nullPlusOn J u) p =
        partialTauSqOn J u p + partialTauOn J (partialLambda u) p := by
      rw [partialTauOn_def, partialTauSqOn_def, nullPlusOn_eq]
      exact ((hasDerivWithinAt_partialTauOn hJ htau_c1 (interior_subset hp)).add
        (hasDerivWithinAt_partialTauOn hJ hlam_c1 (interior_subset hp))).derivWithin
        (hJ p.1 (interior_subset hp).1)
    have hplam : partialLambda (nullPlusOn J u) p =
        partialLambda (partialTauOn J u) p + partialLambdaSq u p := by
      rw [partialLambda_def, partialLambdaSq_def, nullPlusOn_eq]
      exact ((hasDerivWithinAt_partialLambda htau_c1 (interior_subset hp)).add
        (hasDerivWithinAt_partialLambda hlam_c1 (interior_subset hp))).derivWithin
        (uniqueDiffOn_rodInterval p.2 (interior_subset hp).2)
    rw [nullMinusOn_def, hptau, hplam, mixed_partial_eq (convex_Icc τ₀ τ₁) hJint hu2p
      (interior_subset hp)] at hder_eq
    dsimp; linarith
  have hSint : (interior (J ×ˢ rodInterval)).Nonempty := by
    rw [interior_prod_eq]; exact hJint.prod (by
      rw [rodInterval_def, interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)
  have hScl : J ×ˢ rodInterval ⊆ closure (interior (J ×ˢ rodInterval)) := by
    rw [((convex_Icc τ₀ τ₁).prod
      convex_rodInterval).closure_interior_eq_closure_of_nonempty_interior hSint]
    exact subset_closure
  rw [satisfiesWavePDEOn_def]
  exact h_int.of_subset_closure
    (((continuousOn_partialTauOn hJ htau_c1).congr fun p _ ↦ partialTauSqOn_def J u p).neg.add
      ((continuousOn_partialLambda hJ hlam_c1).congr fun p _ ↦ partialLambdaSq_def u p))
    ((hK.mono (by rw [compactStrip_def])).mul (Real.continuous_exp.comp_continuousOn
      (hu2p.continuousOn.const_smul (-2 : ℝ)))) interior_subset hScl

/-! ### 5. Compatibility Persistence at Restart Time & Dirichlet Corner Obstruction -/

private theorem derivWithin_const_zero {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {x : ℝ} (hx : x ∈ S)
    {φ : ℝ → ℝ} (h0 : ∀ r ∈ S, φ r = 0) : derivWithin φ S x = 0 :=
  ((hasDerivWithinAt_const x S (0 : ℝ)).congr h0 (h0 x hx)).derivWithin (hS x hx)

/-- At any time `τ ∈ [τ₀, τ₁]` of a `C^2` solution `u` on `compactStrip τ₀ τ₁` (`τ₀ < τ₁`) with
Dirichlet or Robin boundary conditions, the Cauchy slice `(u(τ, ·), u̇(τ, ·))` satisfies both
first-order and second-order compatibility. -/
theorem compat_slice_of_c2 (bc : BdryCondition) {K u : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ < τ₁) (hu : ContDiffOn ℝ 2 u (compactStrip τ₀ τ₁))
    (hpde : SatisfiesWavePDEOn (Set.Icc τ₀ τ₁) K u)
    (hbdry : match bc with
      | .dirichlet => ∀ r ∈ Set.Icc τ₀ τ₁, u (r, 0) = 0 ∧ u (r, 1) = 0
      | .robin σ => ∀ r ∈ Set.Icc τ₀ τ₁,
          partialLambda u (r, 0) = σ * Real.sinh (u (r, 0)) ∧
            partialLambda u (r, 1) = -σ * Real.sinh (u (r, 1)))
    {τ : ℝ} (hτm : τ ∈ Set.Icc τ₀ τ₁) :
    CompatibleInitData bc (fun y ↦ u (τ, y)) (fun y ↦ partialTauOn (Set.Icc τ₀ τ₁) u (τ, y)) ∧
      CompatSecondOrder bc (fun y ↦ u (τ, y))
        (fun y ↦ partialTauOn (Set.Icc τ₀ τ₁) u (τ, y)) K τ := by
  let J := Set.Icc τ₀ τ₁; have hJ := uniqueDiffOn_Icc hτ
  have hu2p : ContDiffOn ℝ 2 u (J ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hslice_c : ContDiffOn ℝ 2 (fun y : ℝ ↦ (τ, y)) rodInterval :=
    contDiffOn_const.prodMk contDiffOn_id
  have hf2 : ContDiffOn ℝ 2 (fun y ↦ u (τ, y)) rodInterval :=
    hu2p.comp hslice_c fun _ hy ↦ ⟨hτm, hy⟩
  have hg1 : ContDiffOn ℝ 1 (fun y ↦ partialTauOn J u (τ, y)) rodInterval :=
    (contDiffOn_tau_lambda hJ hu2p).1.comp (hslice_c.of_le one_le_two) fun _ hy ↦ ⟨hτm, hy⟩
  have hJint : (interior J).Nonempty := by
    rw [interior_Icc]; exact ⟨(τ₀ + τ₁) / 2, by linarith, by linarith⟩
  cases bc with
  | dirichlet =>
      have hut : ∀ y : ℝ, (∀ r ∈ J, u (r, y) = 0) → ∀ r ∈ J, partialTauOn J u (r, y) = 0 :=
        fun y h0 r hr ↦ by rw [partialTauOn_def]; exact derivWithin_const_zero hJ hr h0
      have hut0 := hut 0 fun r hr ↦ (hbdry r hr).1
      have hut1 := hut 1 fun r hr ↦ (hbdry r hr).2
      have hutt0 : partialTauSqOn J u (τ, 0) = 0 := by
        rw [partialTauSqOn_def, partialTauOn_def]; exact derivWithin_const_zero hJ hτm hut0
      have hutt1 : partialTauSqOn J u (τ, 1) = 0 := by
        rw [partialTauSqOn_def, partialTauOn_def]; exact derivWithin_const_zero hJ hτm hut1
      have hp0 := (satisfiesWavePDEOn_def J K u).mp hpde (τ, 0) ⟨hτm, zero_mem_rodInterval⟩
      have hp1 := (satisfiesWavePDEOn_def J K u).mp hpde (τ, 1) ⟨hτm, one_mem_rodInterval⟩
      have hpl0 : derivWithin (derivWithin (fun y ↦ u (τ, y)) rodInterval) rodInterval 0 =
          partialLambdaSq u (τ, 0) := by
        rw [partialLambdaSq_def, partialLambda_def]; simp [partialLambda_def]
      have hpl1 : derivWithin (derivWithin (fun y ↦ u (τ, y)) rodInterval) rodInterval 1 =
          partialLambdaSq u (τ, 1) := by
        rw [partialLambdaSq_def, partialLambda_def]; simp [partialLambda_def]
      refine ⟨compatibleInitData_dirichlet_iff.mpr ⟨hf2, hg1, (hbdry τ hτm).1,
        (hbdry τ hτm).2, hut0 τ hτm, hut1 τ hτm⟩, ?_⟩
      rw [compatSecondOrder_dirichlet_iff, hpl0, hpl1]; exact ⟨by linarith, by linarith⟩
  | robin σ =>
      have hmix0 := mixed_partial_eq (convex_Icc τ₀ τ₁) hJint hu2p
        (p := (τ, 0)) ⟨hτm, zero_mem_rodInterval⟩
      have hmix1 := mixed_partial_eq (convex_Icc τ₀ τ₁) hJint hu2p
        (p := (τ, 1)) ⟨hτm, one_mem_rodInterval⟩
      have hd0 : HasDerivWithinAt (fun r ↦ partialLambda u (r, 0))
          (σ * partialTauOn J u (τ, 0) * Real.cosh (u (τ, 0))) J τ := by
        simpa only [mul_assoc, mul_comm (Real.cosh (u (τ, 0)))] using
          ((hasDerivWithinAt_partialTauOn hJ (hu2p.of_le one_le_two) (p := (τ, 0))
            ⟨hτm, zero_mem_rodInterval⟩).sinh.const_mul σ).congr
            (fun r hr ↦ (hbdry r hr).1) (hbdry τ hτm).1
      have hd1 : HasDerivWithinAt (fun r ↦ partialLambda u (r, 1))
          (-σ * partialTauOn J u (τ, 1) * Real.cosh (u (τ, 1))) J τ := by
        simpa only [mul_assoc, mul_comm (Real.cosh (u (τ, 1)))] using
          ((hasDerivWithinAt_partialTauOn hJ (hu2p.of_le one_le_two) (p := (τ, 1))
            ⟨hτm, one_mem_rodInterval⟩).sinh.const_mul (-σ)).congr
            (fun r hr ↦ (hbdry r hr).2) (hbdry τ hτm).2
      have hbd0 := (hbdry τ hτm).1; have hbd1 := (hbdry τ hτm).2
      rw [partialLambda_def] at hbd0 hbd1
      refine ⟨compatibleInitData_robin_iff.mpr ⟨hf2, hg1, hbd0, hbd1⟩, ?_⟩
      rw [compatSecondOrder_robin_iff, ← partialLambda_def (partialTauOn J u) (τ, 0),
        ← partialLambda_def (partialTauOn J u) (τ, 1), hmix0, hmix1]
      exact ⟨by simpa [partialTauOn_def] using hd0.derivWithin (hJ τ hτm),
        by simpa [partialTauOn_def] using hd1.derivWithin (hJ τ hτm)⟩

/-- Any `C^2` classical solution of the Dirichlet IBVP (`\label{IBVP}`) forces the corner
compatibility condition `K(0, 0) = 0 ∧ K(0, 1) = 0`. -/
theorem corner_curvature_zero_of_isC2SolutionIBVP {K : ℝ × ℝ → ℝ} {T : ℝ≥0∞} {u : ℝ × ℝ → ℝ}
    (hu : IsC2SolutionIBVP K T u) : K (0, 0) = 0 ∧ K (0, 1) = 0 := by
  let J := timeInterval T; have hJ := uniqueDiffOn_timeInterval hu.pos_T
  have h0m : (0 : ℝ) ∈ J := zero_mem_timeInterval_iff.mpr hu.pos_T
  have hutt : ∀ y, (∀ r ∈ J, u (r, y) = 0) → partialTauSqOn J u (0, y) = 0 := fun y hy ↦ by
    rw [partialTauSqOn_def, partialTauOn_def]
    exact derivWithin_const_zero hJ h0m fun r hr ↦ by
      rw [partialTauOn_def]; exact derivWithin_const_zero hJ hr hy
  have hul : ∀ y ∈ rodInterval, partialLambda u (0, y) = 0 := fun y hy ↦ by
    rw [partialLambda_def]; exact derivWithin_const_zero uniqueDiffOn_rodInterval hy hu.init_pos
  have hull : ∀ y ∈ rodInterval, partialLambdaSq u (0, y) = 0 := fun y hy ↦ by
    rw [partialLambdaSq_def, partialLambda_def]
    exact derivWithin_const_zero uniqueDiffOn_rodInterval hy hul
  have hp0 := (satisfiesWavePDEOn_def J K u).mp hu.pde (0, 0) ⟨h0m, zero_mem_rodInterval⟩
  have hp1 := (satisfiesWavePDEOn_def J K u).mp hu.pde (0, 1) ⟨h0m, one_mem_rodInterval⟩
  rw [hutt 0 hu.bdry_left, hull 0 zero_mem_rodInterval, hu.init_pos 0 zero_mem_rodInterval] at hp0
  rw [hutt 1 hu.bdry_right, hull 1 one_mem_rodInterval, hu.init_pos 1 one_mem_rodInterval] at hp1
  simp only [neg_zero, add_zero, mul_zero, Real.exp_zero, mul_one] at hp0 hp1
  exact ⟨hp0.symm, hp1.symm⟩

end Papers.arxiv_2507_21227
