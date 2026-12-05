module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Molodyk, "On the Complexity of Bicycle
   Unitracks", arXiv:2510.10388, https://arxiv.org/abs/2510.10388. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10388.Curves
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Natural Parametrization and the Space `Y` of Horizontal Unitracks

Formalization of natural (arc-length) parametrization, higher-order flatness transfer, and the
space `Y` of infinitely flat horizontal unitrack seed curves in Section 3 ("Horizontal Unitrack") of
Ivan Molodyk, *On the Complexity of Bicycle Unitracks* (`arXiv:2510.10388`).

## Main declarations

* `eq_zero_of_integral_eq_zero_of_nonneg`: non-negative continuous function with zero integral on
  `[a, b]` vanishes identically on `[a, b]`.
* `iteratedDerivWithin_unitTangent_eq_of_vel_eq`, `iteratedDerivWithin_comp_eq_zero_of_flat`:
  higher-order Leibniz and Faà di Bruno flatness transfer lemmas for `C^∞` functions on intervals.
* `ImmersedPlanarCurve.arcLength`, `ImmersedPlanarCurve.arcLengthInv`,
  `ImmersedPlanarCurve.naturalParam`: smooth arc-length reparametrization and its inverse on
  `[0, curveLength]`.
* `curveLength_bicycleMap_eq_integral_sqrt_one_add_curvature_sq`: exact curvature integral
  formula `∫ s in 0..γ.curveLength, Real.sqrt (1 + γ.curvature s ^ 2)` for
  `(bicycleMap γ).curveLength`.
* `flat_naturalParam_iff_flat_unitTangent_left`, `flat_naturalParam_iff_flat_unitTangent_right`:
  equivalence between vanishing of derivatives `≥ 2` in the natural parameter and vanishing of
  derivatives `≥ 1` of the unit tangent vector.
* `ImmersedPlanarCurve.IsHorizontalUnitrack`, `HorizontalUnitrack`: the space `Y` of smoothly
  immersed curves from `(0, 0)` to `(1, 0)` infinitely flat in the horizontal direction `(1, 0)` at
  both endpoints, together with `isHorizontalUnitrack_iff_unitTangent`.

## Source correspondence

* Section 2, Lemma 2.1 (curvature integral identity):
  `curveLength_bicycleMap_eq_integral_sqrt_one_add_curvature_sq`
* Section 3, natural parameter and flatness conditions: `ImmersedPlanarCurve.naturalParam`,
  `flat_naturalParam_iff_flat_unitTangent_left`, `flat_naturalParam_iff_flat_unitTangent_right`
* Section 3, space `Y` of horizontal unitracks: `ImmersedPlanarCurve.IsHorizontalUnitrack`,
  `HorizontalUnitrack`, `isHorizontalUnitrack_iff_unitTangent`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2510_10388

/-! ### Higher-order smoothness and flatness helpers -/

/-- A continuous non-negative function on `[a, b]` (`a < b`) whose integral vanishes is identically
zero on `[a, b]`. -/
theorem eq_zero_of_integral_eq_zero_of_nonneg {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hint : ∫ t in a..b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hnonneg t ht) (Ne.symm hne)
  have hint_on : IntegrableOn f (Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdiff_int : ∫ u in Ioc a b, f u = 0 := by
    rwa [← intervalIntegral.integral_of_le hab.le]
  have hae : f =ᶠ[ae (volume.restrict (Ioc a b))] fun _ ↦ 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ hnonneg u (Ioc_subset_Icc_self hu))
      hint_on).mp hdiff_int
  have hae' : ∀ᵐ x ∂volume, x ∈ Ioc a b → f x = 0 :=
    (ae_restrict_iff' measurableSet_Ioc).mp hae
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont t ht (f t) hpos
  have hopen : IsOpen (Metric.ball t δ ∩ Ioo a b) := Metric.isOpen_ball.inter isOpen_Ioo
  have hne_open : (Metric.ball t δ ∩ Ioo a b).Nonempty := by
    rcases lt_or_ge t b with htb | htb
    · rcases lt_or_ge a t with hat | hat
      · exact ⟨t, Metric.mem_ball_self hδ, hat, htb⟩
      · have hat' : t = a := le_antisymm hat ht.1
        subst hat'
        let v := t + min (δ / 2) ((b - t) / 2)
        have hmin : 0 < min (δ / 2) ((b - t) / 2) :=
          lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
        refine ⟨v, ?_, lt_add_of_pos_right t hmin, ?_⟩
        · rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg hmin.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ)
        · linarith [min_le_right (δ / 2) ((b - t) / 2)]
    · have htb' : t = b := le_antisymm ht.2 htb
      subst htb'
      let v := t - min (δ / 2) ((t - a) / 2)
      have hmin : 0 < min (δ / 2) ((t - a) / 2) :=
        lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
      refine ⟨v, ?_, ?_, sub_lt_self t hmin⟩
      · rw [Metric.mem_ball, Real.dist_eq]
        have hneg : v - t < 0 := by dsimp [v]; linarith
        rw [abs_of_neg hneg]
        have hsub : -(v - t) = min (δ / 2) ((t - a) / 2) := by dsimp [v]; ring
        rw [hsub]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      · linarith [min_le_right (δ / 2) ((t - a) / 2)]
  have hmeas : 0 < volume (Metric.ball t δ ∩ Ioo a b) := hopen.measure_pos volume hne_open
  have hfreq : ∃ᶠ x in ae volume, x ∈ Metric.ball t δ ∩ Ioo a b := by
    intro hnot
    have hzero_set : volume (Metric.ball t δ ∩ Ioo a b) = 0 := by
      simpa [Set.inter_def] using ae_iff.mp hnot
    exact hmeas.ne' hzero_set
  obtain ⟨x, hxmem, hx0⟩ := (hfreq.and_eventually hae').exists
  have hfx : f x = 0 := hx0 (Ioo_subset_Ioc_self hxmem.2)
  have hlt := hball x (Ioo_subset_Icc_self hxmem.2) hxmem.1
  rw [Real.dist_eq, hfx, zero_sub, abs_neg, abs_of_pos hpos] at hlt
  exact lt_irrefl _ hlt

private theorem contDiffOn_iteratedDerivWithin_infty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDerivWithin k f s) s := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    exact ih.derivWithin hs (by simp)

private theorem clm_iteratedDerivWithin_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ ∞ f s) :
    ∀ k : ℕ, ∀ t ∈ s, iteratedDerivWithin k (L ∘ f) s t = L (iteratedDerivWithin k f s t) := by
  intro k
  induction k with
  | zero =>
    intro t _
    simp
  | succ k ih =>
    intro t ht
    have hcont : ContDiffOn ℝ ∞ (iteratedDerivWithin k f s) s :=
      contDiffOn_iteratedDerivWithin_infty hs hf k
    have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin k f s) s t :=
      (hcont.differentiableOn (by simp)) t ht
    have hL : HasDerivWithinAt (fun u ↦ L (iteratedDerivWithin k f s u))
        (L (derivWithin (iteratedDerivWithin k f s) s t)) s t :=
      L.hasFDerivAt.comp_hasDerivWithinAt t hdiff.hasDerivWithinAt
    have hcongr : EqOn (iteratedDerivWithin k (L ∘ f) s)
        (fun u ↦ L (iteratedDerivWithin k f s u)) s := fun u hu ↦ ih u hu
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr hcongr (hcongr ht), hL.derivWithin (hs t ht)]

/-- Iterated `derivWithin` commutes with horizontal projection `planeX`. -/
theorem iteratedDerivWithin_planeX {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) (k : ℕ) {t : ℝ} (ht : t ∈ s) :
    iteratedDerivWithin k (fun u ↦ planeX (f u)) s t =
      planeX (iteratedDerivWithin k f s t) :=
  clm_iteratedDerivWithin_comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) hs hf k t ht

/-- Iterated `derivWithin` commutes with vertical projection `planeY`. -/
theorem iteratedDerivWithin_planeY {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) (k : ℕ) {t : ℝ} (ht : t ∈ s) :
    iteratedDerivWithin k (fun u ↦ planeY (f u)) s t =
      planeY (iteratedDerivWithin k f s t) :=
  clm_iteratedDerivWithin_comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) hs hf k t ht

/-- If two smooth nonvanishing velocity fields have identical iterated derivatives at `t₀`, then
their unit normalizations have identical iterated derivatives at `t₀`. -/
theorem iteratedDerivWithin_unitTangent_eq_of_vel_eq
    {v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hv₁ : ContDiffOn ℝ ∞ v₁ s) (hv₂ : ContDiffOn ℝ ∞ v₂ s)
    (hne₁ : ∀ t ∈ s, v₁ t ≠ 0) (hne₂ : ∀ t ∈ s, v₂ t ≠ 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (heq : ∀ k : ℕ, iteratedDerivWithin k v₁ s t₀ = iteratedDerivWithin k v₂ s t₀) :
    ∀ k : ℕ, iteratedDerivWithin k (fun t ↦ ‖v₁ t‖⁻¹ • v₁ t) s t₀ =
      iteratedDerivWithin k (fun t ↦ ‖v₂ t‖⁻¹ • v₂ t) s t₀ := by
  let fx₁ : ℝ → ℝ := fun t ↦ planeX (v₁ t)
  let fy₁ : ℝ → ℝ := fun t ↦ planeY (v₁ t)
  let fx₂ : ℝ → ℝ := fun t ↦ planeX (v₂ t)
  let fy₂ : ℝ → ℝ := fun t ↦ planeY (v₂ t)
  let n₁ : ℝ → ℝ := fun t ↦ fx₁ t * fx₁ t + fy₁ t * fy₁ t
  let n₂ : ℝ → ℝ := fun t ↦ fx₂ t * fx₂ t + fy₂ t * fy₂ t
  have hnx₁ : ContDiffOn ℝ ∞ fx₁ s := contDiff_planeX.comp_contDiffOn hv₁
  have hny₁ : ContDiffOn ℝ ∞ fy₁ s := contDiff_planeY.comp_contDiffOn hv₁
  have hnx₂ : ContDiffOn ℝ ∞ fx₂ s := contDiff_planeX.comp_contDiffOn hv₂
  have hny₂ : ContDiffOn ℝ ∞ fy₂ s := contDiff_planeY.comp_contDiffOn hv₂
  have hn₁ : ContDiffOn ℝ ∞ n₁ s := (hnx₁.mul hnx₁).add (hny₁.mul hny₁)
  have hn₂ : ContDiffOn ℝ ∞ n₂ s := (hnx₂.mul hnx₂).add (hny₂.mul hny₂)
  have hn_eq : ∀ j : ℕ, iteratedDerivWithin j n₁ s t₀ = iteratedDerivWithin j n₂ s t₀ := by
    intro j
    have hx_eq : ∀ i : ℕ, iteratedDerivWithin i fx₁ s t₀ = iteratedDerivWithin i fx₂ s t₀ :=
      fun i ↦ by
        rw [iteratedDerivWithin_planeX hs hv₁ i ht₀, iteratedDerivWithin_planeX hs hv₂ i ht₀,
          heq i]
    have hy_eq : ∀ i : ℕ, iteratedDerivWithin i fy₁ s t₀ = iteratedDerivWithin i fy₂ s t₀ :=
      fun i ↦ by
        rw [iteratedDerivWithin_planeY hs hv₁ i ht₀, iteratedDerivWithin_planeY hs hv₂ i ht₀,
          heq i]
    have hpx := hnx₁.mul hnx₁
    have hpy := hny₁.mul hny₁
    have hpx2 := hnx₂.mul hnx₂
    have hpy2 := hny₂.mul hny₂
    change iteratedDerivWithin j ((fun x ↦ fx₁ x * fx₁ x) + (fun x ↦ fy₁ x * fy₁ x)) s t₀ =
      iteratedDerivWithin j ((fun x ↦ fx₂ x * fx₂ x) + (fun x ↦ fy₂ x * fy₂ x)) s t₀
    rw [iteratedDerivWithin_add ht₀ hs ((hpx.contDiffWithinAt ht₀).of_le (by simp))
        ((hpy.contDiffWithinAt ht₀).of_le (by simp)),
      iteratedDerivWithin_add ht₀ hs ((hpx2.contDiffWithinAt ht₀).of_le (by simp))
        ((hpy2.contDiffWithinAt ht₀).of_le (by simp))]
    change iteratedDerivWithin j (fx₁ * fx₁) s t₀ + iteratedDerivWithin j (fy₁ * fy₁) s t₀ =
      iteratedDerivWithin j (fx₂ * fx₂) s t₀ + iteratedDerivWithin j (fy₂ * fy₂) s t₀
    rw [iteratedDerivWithin_mul ht₀ hs ((hnx₁.contDiffWithinAt ht₀).of_le (by simp))
        ((hnx₁.contDiffWithinAt ht₀).of_le (by simp)),
      iteratedDerivWithin_mul ht₀ hs ((hnx₂.contDiffWithinAt ht₀).of_le (by simp))
        ((hnx₂.contDiffWithinAt ht₀).of_le (by simp)),
      iteratedDerivWithin_mul ht₀ hs ((hny₁.contDiffWithinAt ht₀).of_le (by simp))
        ((hny₁.contDiffWithinAt ht₀).of_le (by simp)),
      iteratedDerivWithin_mul ht₀ hs ((hny₂.contDiffWithinAt ht₀).of_le (by simp))
        ((hny₂.contDiffWithinAt ht₀).of_le (by simp))]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · rw [hx_eq i, hx_eq (j - i)]
    · rw [hy_eq i, hy_eq (j - i)]
  have hn_pos₁ : ∀ t ∈ s, 0 < n₁ t := fun t ht ↦ by
    have hsq : n₁ t = ‖v₁ t‖ ^ 2 := by
      dsimp [n₁, fx₁, fy₁]
      rw [norm_sq_eq_planeX_sq_add_planeY_sq]
      ring
    rw [hsq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hne₁ t ht))
  have hn_pos₂ : ∀ t ∈ s, 0 < n₂ t := fun t ht ↦ by
    have hsq : n₂ t = ‖v₂ t‖ ^ 2 := by
      dsimp [n₂, fx₂, fy₂]
      rw [norm_sq_eq_planeX_sq_add_planeY_sq]
      ring
    rw [hsq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hne₂ t ht))
  let invSqrt : ℝ → ℝ := fun x ↦ (Real.sqrt x)⁻¹
  have hinvSqrt : ContDiffOn ℝ ∞ invSqrt (Ioi 0) := fun x hx ↦ by
    have hpos : (0 : ℝ) < x := hx
    exact ((Real.contDiffAt_sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne').contDiffWithinAt
  have hinv_eq : ∀ k : ℕ, iteratedDerivWithin k (invSqrt ∘ n₁) s t₀ =
      iteratedDerivWithin k (invSqrt ∘ n₂) s t₀ := fun k ↦ by
    have hn0 : n₁ t₀ = n₂ t₀ := by simpa using hn_eq 0
    rw [iteratedDerivWithin_comp_eq_sum_orderedFinpartition
        (hinvSqrt.contDiffWithinAt (hn_pos₁ t₀ ht₀)) (hn₁.contDiffWithinAt ht₀)
        isOpen_Ioi.uniqueDiffOn hs ht₀ (fun t ht ↦ hn_pos₁ t ht) (by simp),
      iteratedDerivWithin_comp_eq_sum_orderedFinpartition
        (hinvSqrt.contDiffWithinAt (hn_pos₂ t₀ ht₀)) (hn₂.contDiffWithinAt ht₀)
        isOpen_Ioi.uniqueDiffOn hs ht₀ (fun t ht ↦ hn_pos₂ t ht) (by simp)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hn0]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ hn_eq (c.partSize j)
  have hcongr₁ : EqOn (fun t ↦ ‖v₁ t‖⁻¹ • v₁ t) ((invSqrt ∘ n₁) • v₁) s := fun t ht ↦ by
    have hsq : n₁ t = ‖v₁ t‖ ^ 2 := by
      dsimp [n₁, fx₁, fy₁]
      rw [norm_sq_eq_planeX_sq_add_planeY_sq]
      ring
    change ‖v₁ t‖⁻¹ • v₁ t = (Real.sqrt (n₁ t))⁻¹ • v₁ t
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  have hcongr₂ : EqOn (fun t ↦ ‖v₂ t‖⁻¹ • v₂ t) ((invSqrt ∘ n₂) • v₂) s := fun t ht ↦ by
    have hsq : n₂ t = ‖v₂ t‖ ^ 2 := by
      dsimp [n₂, fx₂, fy₂]
      rw [norm_sq_eq_planeX_sq_add_planeY_sq]
      ring
    change ‖v₂ t‖⁻¹ • v₂ t = (Real.sqrt (n₂ t))⁻¹ • v₂ t
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  have hc₁ : ContDiffOn ℝ ∞ (invSqrt ∘ n₁) s := hinvSqrt.comp hn₁ fun t ht ↦ hn_pos₁ t ht
  have hc₂ : ContDiffOn ℝ ∞ (invSqrt ∘ n₂) s := hinvSqrt.comp hn₂ fun t ht ↦ hn_pos₂ t ht
  intro k
  rw [iteratedDerivWithin_congr hcongr₁ ht₀, iteratedDerivWithin_congr hcongr₂ ht₀,
    iteratedDerivWithin_smul ht₀ hs ((hc₁.contDiffWithinAt ht₀).of_le (by simp))
      ((hv₁.contDiffWithinAt ht₀).of_le (by simp)),
    iteratedDerivWithin_smul ht₀ hs ((hc₂.contDiffWithinAt ht₀).of_le (by simp))
      ((hv₂.contDiffWithinAt ht₀).of_le (by simp))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hinv_eq i, heq (k - i)]

/-- General smooth flatness transfer: if `φ` is `C^∞` mapping `s₁` to `s₂`, `g` is `C^∞` on `s₂`,
and all derivatives of order `≥ 1` of `g` vanish at `φ u₀`, then all derivatives of order `≥ 1`
of `g ∘ φ` vanish at `u₀`. -/
theorem iteratedDerivWithin_comp_eq_zero_of_flat {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {φ : ℝ → ℝ} {s₁ s₂ : Set ℝ}
    (hs₁ : UniqueDiffOn ℝ s₁) (hs₂ : UniqueDiffOn ℝ s₂)
    (hφ : ContDiffOn ℝ ∞ φ s₁) (hg : ContDiffOn ℝ ∞ g s₂)
    (hmaps : MapsTo φ s₁ s₂) {u₀ : ℝ} (hu₀ : u₀ ∈ s₁)
    (hflat : ∀ j ≥ 1, iteratedDerivWithin j g s₂ (φ u₀) = 0) :
    ∀ k ≥ 1, iteratedDerivWithin k (g ∘ φ) s₁ u₀ = 0 := by
  intro k hk
  rw [iteratedDerivWithin_scomp_eq_sum_orderedFinpartition
    (hg.contDiffWithinAt (hmaps hu₀)) (hφ.contDiffWithinAt hu₀) hs₂ hs₁ hu₀ hmaps (by simp)]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  obtain ⟨m, _⟩ := c.cover ⟨0, hk⟩
  have hlen : 1 ≤ c.length := Nat.succ_le_of_lt (Fin.pos m)
  rw [hflat c.length hlen, smul_zero]

/-! ### Natural (arc-length) parametrization -/

namespace ImmersedPlanarCurve

/-- The arc-length function `s(t) = ∫_{a}^{t} ‖γ'(u)‖ du` of an immersed planar curve. -/
noncomputable def arcLength (γ : ImmersedPlanarCurve) (t : ℝ) : ℝ :=
  ∫ u in γ.a..t, ‖γ.vel u‖

theorem arcLength_def (γ : ImmersedPlanarCurve) (t : ℝ) :
    γ.arcLength t = ∫ u in γ.a..t, ‖γ.vel u‖ :=
  rfl

@[simp]
theorem arcLength_a (γ : ImmersedPlanarCurve) : γ.arcLength γ.a = 0 := by
  simp [arcLength_def]

@[simp]
theorem arcLength_b (γ : ImmersedPlanarCurve) : γ.arcLength γ.b = γ.curveLength :=
  rfl

private theorem intervalIntegrable_norm_vel_of_mem (γ : ImmersedPlanarCurve) {t : ℝ}
    (ht : t ∈ γ.domain) : IntervalIntegrable (fun u ↦ ‖γ.vel u‖) volume γ.a t := by
  refine ContinuousOn.intervalIntegrable ?_
  have hu : uIcc γ.a t = Icc γ.a t := uIcc_of_le ht.1
  rw [hu]
  exact γ.continuousOn_norm_vel.mono fun u hu' ↦ ⟨hu'.1, hu'.2.trans ht.2⟩

/-- On `[γ.a, γ.b]`, the derivative of `γ.arcLength` is `‖γ.vel t‖ > 0`. -/
theorem hasDerivWithinAt_arcLength (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    HasDerivWithinAt γ.arcLength ‖γ.vel t‖ γ.domain t := by
  have hint := γ.intervalIntegrable_norm_vel_of_mem ht
  have hae : AEStronglyMeasurable (fun u ↦ ‖γ.vel u‖) (volume.restrict γ.domain) :=
    γ.continuousOn_norm_vel.aestronglyMeasurable measurableSet_Icc
  rcases eq_or_lt_of_le ht.1 with hta | hat
  · have hab' : t < γ.b := by
      have h0 : (↑γ : PlanarCurve).a < (↑γ : PlanarCurve).b := γ.hab
      exact hta ▸ h0
    have hsub : Iic γ.b ∩ Ioi t ⊆ γ.domain := fun u hu ↦ ⟨hta ▸ hu.2.le, hu.1⟩
    have hcont : ContinuousWithinAt (fun u ↦ ‖γ.vel u‖) (Ioi t) t := by
      have hc : ContinuousWithinAt (fun u ↦ ‖γ.vel u‖) γ.domain t :=
        γ.continuousOn_norm_vel t ht
      have hmem : Iic γ.b ∈ 𝓝[Ioi t] t := nhdsWithin_le_nhds (Iic_mem_nhds hab')
      change Tendsto (fun u ↦ ‖γ.vel u‖) (𝓝[Ioi t] t) (𝓝 ‖γ.vel t‖)
      rw [← nhdsWithin_inter_of_mem hmem]
      exact hc.mono hsub
    have hmeas : StronglyMeasurableAtFilter (fun u ↦ ‖γ.vel u‖) (𝓝[>] t) := by
      refine ⟨γ.domain, ?_, hae⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hab')] with
        u hu1 hu2
      exact ⟨hta ▸ hu1.le, hu2⟩
    have hd : HasDerivWithinAt (fun u ↦ ∫ x in γ.a..u, ‖γ.vel x‖) ‖γ.vel t‖ (Ici t) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
    exact hd.mono fun u hu ↦ hta ▸ hu.1
  · rcases eq_or_lt_of_le ht.2 with htb | htb
    · have hab' : γ.a < t := by
        have h0 : (↑γ : PlanarCurve).a < (↑γ : PlanarCurve).b := γ.hab
        exact htb ▸ h0
      have hcont : ContinuousWithinAt (fun u ↦ ‖γ.vel u‖) (Iic t) t := by
        have hc : ContinuousWithinAt (fun u ↦ ‖γ.vel u‖) γ.domain t :=
          γ.continuousOn_norm_vel t ht
        have hmem : Ici γ.a ∈ 𝓝[Iic t] t := nhdsWithin_le_nhds (Ici_mem_nhds hab')
        change Tendsto (fun u ↦ ‖γ.vel u‖) (𝓝[Iic t] t) (𝓝 ‖γ.vel t‖)
        rw [← nhdsWithin_inter_of_mem hmem]
        exact hc.mono fun u hu ↦ ⟨hu.1, htb ▸ hu.2⟩
      have hmeas : StronglyMeasurableAtFilter (fun u ↦ ‖γ.vel u‖) (𝓝[≤] t) := by
        refine ⟨γ.domain, ?_, hae⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ici_mem_nhds hab')] with
          u hu1 hu2
        exact ⟨hu2, htb ▸ hu1⟩
      have hd : HasDerivWithinAt (fun u ↦ ∫ x in γ.a..u, ‖γ.vel x‖) ‖γ.vel t‖ (Iic t) t :=
        intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
      exact hd.mono fun u hu ↦ htb ▸ hu.2
    · have hnhds : γ.domain ∈ 𝓝 t := Icc_mem_nhds hat htb
      have hcont : ContinuousAt (fun u ↦ ‖γ.vel u‖) t :=
        (γ.continuousOn_norm_vel t ht).continuousAt hnhds
      have hmeas : StronglyMeasurableAtFilter (fun u ↦ ‖γ.vel u‖) (𝓝 t) :=
        ⟨γ.domain, hnhds, hae⟩
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).hasDerivWithinAt

theorem derivWithin_arcLength (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    derivWithin γ.arcLength γ.domain t = ‖γ.vel t‖ :=
  (γ.hasDerivWithinAt_arcLength ht).derivWithin (γ.uniqueDiffOn_domain t ht)

theorem differentiableOn_arcLength (γ : ImmersedPlanarCurve) :
    DifferentiableOn ℝ γ.arcLength γ.domain := fun _ ht ↦
  (γ.hasDerivWithinAt_arcLength ht).differentiableWithinAt

theorem continuousOn_arcLength (γ : ImmersedPlanarCurve) :
    ContinuousOn γ.arcLength γ.domain :=
  γ.differentiableOn_arcLength.continuousOn

/-- The arc-length function is strictly increasing on `[γ.a, γ.b]`. -/
theorem strictMonoOn_arcLength (γ : ImmersedPlanarCurve) :
    StrictMonoOn γ.arcLength γ.domain := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 : IntervalIntegrable (fun u ↦ ‖γ.vel u‖) volume γ.a t₁ :=
    γ.intervalIntegrable_norm_vel_of_mem ht₁
  have h2 : IntervalIntegrable (fun u ↦ ‖γ.vel u‖) volume t₁ t₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hlt.le]
    exact γ.continuousOn_norm_vel.mono fun u hu ↦ ⟨ht₁.1.trans hu.1, hu.2.trans ht₂.2⟩
  have hsub : γ.arcLength t₂ - γ.arcLength t₁ = ∫ u in t₁..t₂, ‖γ.vel u‖ := by
    rw [arcLength_def, arcLength_def, sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hpos : 0 < ∫ u in t₁..t₂, ‖γ.vel u‖ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun u hu ↦ γ.norm_vel_pos ⟨ht₁.1.trans hu.1.le, hu.2.le.trans ht₂.2⟩) hlt
  linarith

/-- The arc-length function is `C^∞` on `[γ.a, γ.b]`. -/
theorem contDiffOn_arcLength (γ : ImmersedPlanarCurve) :
    ContDiffOn ℝ ∞ γ.arcLength γ.domain := by
  rw [contDiffOn_infty_iff_derivWithin γ.uniqueDiffOn_domain]
  refine ⟨γ.differentiableOn_arcLength, ?_⟩
  have hnorm : ContDiffOn ℝ ∞ (fun t ↦ ‖γ.vel t‖) γ.domain :=
    ContDiffOn.norm ℝ γ.contDiffOn_vel γ.immersed
  exact hnorm.congr fun t ht ↦ γ.derivWithin_arcLength ht

/-- The image of `[γ.a, γ.b]` under `γ.arcLength` is `[0, γ.curveLength]`. -/
theorem image_arcLength (γ : ImmersedPlanarCurve) :
    γ.arcLength '' γ.domain = Icc 0 γ.curveLength := by
  have himg := γ.continuousOn_arcLength.image_Icc_of_monotoneOn γ.hab.le
    γ.strictMonoOn_arcLength.monotoneOn
  change γ.arcLength '' Icc γ.a γ.b = Icc 0 γ.curveLength
  simpa [arcLength_a, arcLength_b] using himg

/-- The inverse of `γ.arcLength` on `[0, γ.curveLength]`. -/
noncomputable def arcLengthInv (γ : ImmersedPlanarCurve) (s : ℝ) : ℝ :=
  Function.invFunOn γ.arcLength γ.domain s

theorem mapsTo_arcLengthInv (γ : ImmersedPlanarCurve) :
    MapsTo γ.arcLengthInv (Icc 0 γ.curveLength) γ.domain := by
  intro s hs
  rw [← γ.image_arcLength] at hs
  exact (surjOn_image γ.arcLength γ.domain).mapsTo_invFunOn hs

theorem arcLength_arcLengthInv (γ : ImmersedPlanarCurve) {s : ℝ}
    (hs : s ∈ Icc 0 γ.curveLength) : γ.arcLength (γ.arcLengthInv s) = s := by
  rw [← γ.image_arcLength] at hs
  exact (surjOn_image γ.arcLength γ.domain).rightInvOn_invFunOn hs

theorem arcLengthInv_arcLength (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    γ.arcLengthInv (γ.arcLength t) = t :=
  γ.strictMonoOn_arcLength.injOn.leftInvOn_invFunOn ht

@[simp]
theorem arcLengthInv_zero (γ : ImmersedPlanarCurve) : γ.arcLengthInv 0 = γ.a := by
  rw [← γ.arcLength_a, γ.arcLengthInv_arcLength γ.a_mem_domain]

@[simp]
theorem arcLengthInv_curveLength (γ : ImmersedPlanarCurve) :
    γ.arcLengthInv γ.curveLength = γ.b := by
  rw [← γ.arcLength_b, γ.arcLengthInv_arcLength γ.b_mem_domain]

theorem continuousOn_arcLengthInv (γ : ImmersedPlanarCurve) :
    ContinuousOn γ.arcLengthInv (Icc 0 γ.curveLength) := by
  have : CompactSpace γ.domain := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : γ.domain ≃ Icc 0 γ.curveLength :=
    { toFun := fun t ↦ ⟨γ.arcLength t.1, by
        rw [← γ.image_arcLength]
        exact mem_image_of_mem γ.arcLength t.2⟩
      invFun := fun s ↦ ⟨γ.arcLengthInv s.1, γ.mapsTo_arcLengthInv s.2⟩
      left_inv := fun t ↦ Subtype.ext (γ.arcLengthInv_arcLength t.2)
      right_inv := fun s ↦ Subtype.ext (γ.arcLength_arcLengthInv s.2) }
  have hcont : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.mp γ.continuousOn_arcLength).subtype_mk _
  let h := hcont.homeoOfEquivCompactToT2
  have hsymm : Continuous (fun s : Icc 0 γ.curveLength ↦ (h.symm s).1) :=
    continuous_subtype_val.comp h.symm.continuous
  exact continuousOn_iff_continuous_domRestrict.mpr hsymm

/-- The derivative of `γ.arcLengthInv` on `[0, γ.curveLength]` is `‖γ.vel (γ.arcLengthInv s)‖⁻¹`. -/
theorem hasDerivWithinAt_arcLengthInv (γ : ImmersedPlanarCurve) {s : ℝ}
    (hs : s ∈ Icc 0 γ.curveLength) :
    HasDerivWithinAt γ.arcLengthInv ‖γ.vel (γ.arcLengthInv s)‖⁻¹ (Icc 0 γ.curveLength) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let t := γ.arcLengthInv s
  have ht : t ∈ γ.domain := γ.mapsTo_arcLengthInv hs
  have hd_arc : HasDerivWithinAt γ.arcLength ‖γ.vel t‖ γ.domain t :=
    γ.hasDerivWithinAt_arcLength ht
  have hsl_arc : Tendsto (slope γ.arcLength t) (𝓝[γ.domain \ {t}] t) (𝓝 ‖γ.vel t‖) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hd_arc
  have hsl_inv : Tendsto (fun u ↦ (slope γ.arcLength t u)⁻¹)
      (𝓝[γ.domain \ {t}] t) (𝓝 ‖γ.vel t‖⁻¹) :=
    hsl_arc.inv₀ (γ.norm_vel_pos ht).ne'
  have htend : Tendsto γ.arcLengthInv (𝓝[Icc 0 γ.curveLength \ {s}] s)
      (𝓝[γ.domain \ {t}] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (γ.continuousOn_arcLengthInv s hs).mono sdiff_subset
    · filter_upwards [self_mem_nhdsWithin] with s' hs'
      refine ⟨γ.mapsTo_arcLengthInv hs'.1, ?_⟩
      intro heq
      apply hs'.2
      have h1 : γ.arcLength (γ.arcLengthInv s') = γ.arcLength (γ.arcLengthInv s) := by
        rw [heq]
      rwa [γ.arcLength_arcLengthInv hs'.1, γ.arcLength_arcLengthInv hs] at h1
  have hcomp := hsl_inv.comp htend
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s' hs'
  have hs'_mem : s' ∈ Icc 0 γ.curveLength := hs'.1
  simp only [Function.comp_apply, slope_def_field]
  have ha1 : γ.arcLength (γ.arcLengthInv s') = s' := γ.arcLength_arcLengthInv hs'_mem
  have ha2 : γ.arcLength t = s := γ.arcLength_arcLengthInv hs
  rw [ha1, ha2, inv_div]

theorem derivWithin_arcLengthInv (γ : ImmersedPlanarCurve) {s : ℝ}
    (hs : s ∈ Icc 0 γ.curveLength) :
    derivWithin γ.arcLengthInv (Icc 0 γ.curveLength) s = ‖γ.vel (γ.arcLengthInv s)‖⁻¹ :=
  (γ.hasDerivWithinAt_arcLengthInv hs).derivWithin (uniqueDiffOn_Icc γ.curveLength_pos s hs)

theorem differentiableOn_arcLengthInv (γ : ImmersedPlanarCurve) :
    DifferentiableOn ℝ γ.arcLengthInv (Icc 0 γ.curveLength) := fun _ hs ↦
  (γ.hasDerivWithinAt_arcLengthInv hs).differentiableWithinAt

private theorem contDiffOn_arcLengthInv_nat (γ : ImmersedPlanarCurve) (n : ℕ) :
    ContDiffOn ℝ n γ.arcLengthInv (Icc 0 γ.curveLength) := by
  induction n with
  | zero => exact contDiffOn_zero.mpr γ.continuousOn_arcLengthInv
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc γ.curveLength_pos)]
    refine ⟨γ.differentiableOn_arcLengthInv, fun h ↦ absurd h (by simp), ?_⟩
    have hinv_norm : ContDiffOn ℝ ∞ (fun t ↦ ‖γ.vel t‖⁻¹) γ.domain :=
      (ContDiffOn.norm ℝ γ.contDiffOn_vel γ.immersed).inv fun t ht ↦ (γ.norm_vel_pos ht).ne'
    have hcomp : ContDiffOn ℝ n (fun s ↦ ‖γ.vel (γ.arcLengthInv s)‖⁻¹) (Icc 0 γ.curveLength) :=
      (hinv_norm.of_le (by simp)).comp ih γ.mapsTo_arcLengthInv
    exact hcomp.congr fun s hs ↦ γ.derivWithin_arcLengthInv hs

/-- The inverse arc-length map `arcLengthInv` is `C^∞` on `[0, γ.curveLength]`. -/
theorem contDiffOn_arcLengthInv (γ : ImmersedPlanarCurve) :
    ContDiffOn ℝ ∞ γ.arcLengthInv (Icc 0 γ.curveLength) :=
  contDiffOn_infty.mpr γ.contDiffOn_arcLengthInv_nat

/-- The natural (arc-length) parametrization domain `[0, γ.curveLength]`. -/
noncomputable def naturalParamDomain (γ : ImmersedPlanarCurve) : Set ℝ :=
  Icc 0 γ.curveLength

theorem uniqueDiffOn_naturalParamDomain (γ : ImmersedPlanarCurve) :
    UniqueDiffOn ℝ γ.naturalParamDomain :=
  uniqueDiffOn_Icc γ.curveLength_pos

/-- The natural (arc-length) parametrization `s ↦ γ(arcLengthInv γ s)` of `γ`. -/
noncomputable def naturalParam (γ : ImmersedPlanarCurve) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ.toFun (γ.arcLengthInv s)

theorem naturalParam_def (γ : ImmersedPlanarCurve) (s : ℝ) :
    γ.naturalParam s = γ.toFun (γ.arcLengthInv s) :=
  rfl

@[simp]
theorem naturalParam_zero (γ : ImmersedPlanarCurve) : γ.naturalParam 0 = γ.toFun γ.a := by
  simp [naturalParam]

@[simp]
theorem naturalParam_curveLength (γ : ImmersedPlanarCurve) :
    γ.naturalParam γ.curveLength = γ.toFun γ.b := by
  simp [naturalParam]

theorem contDiffOn_naturalParam (γ : ImmersedPlanarCurve) :
    ContDiffOn ℝ ∞ γ.naturalParam γ.naturalParamDomain :=
  γ.contDiffOn.comp γ.contDiffOn_arcLengthInv γ.mapsTo_arcLengthInv

theorem derivWithin_naturalParam_eq_unitTangent (γ : ImmersedPlanarCurve) {s : ℝ}
    (hs : s ∈ γ.naturalParamDomain) :
    derivWithin γ.naturalParam γ.naturalParamDomain s = γ.unitTangent (γ.arcLengthInv s) := by
  have ht := γ.mapsTo_arcLengthInv hs
  have hc : HasDerivWithinAt (γ.toFun ∘ γ.arcLengthInv)
      (‖γ.vel (γ.arcLengthInv s)‖⁻¹ • γ.vel (γ.arcLengthInv s))
      γ.naturalParamDomain s :=
    HasDerivWithinAt.scomp s
      (γ.hasDerivWithinAt_toFun ht) (γ.hasDerivWithinAt_arcLengthInv hs) γ.mapsTo_arcLengthInv
  change derivWithin (γ.toFun ∘ γ.arcLengthInv) γ.naturalParamDomain s = _
  rw [hc.derivWithin (γ.uniqueDiffOn_naturalParamDomain s hs), unitTangent_def]

theorem norm_derivWithin_naturalParam_eq_one (γ : ImmersedPlanarCurve) {s : ℝ}
    (hs : s ∈ γ.naturalParamDomain) :
    ‖derivWithin γ.naturalParam γ.naturalParamDomain s‖ = 1 := by
  rw [γ.derivWithin_naturalParam_eq_unitTangent hs]
  exact γ.norm_unitTangent (γ.mapsTo_arcLengthInv hs)

/-- The modulus of curvature `k_γ(s) = ‖γ''(s)‖` in the natural parameter `s`. -/
noncomputable def curvature (γ : ImmersedPlanarCurve) (s : ℝ) : ℝ :=
  ‖iteratedDerivWithin 2 γ.naturalParam γ.naturalParamDomain s‖

theorem curvature_def (γ : ImmersedPlanarCurve) (s : ℝ) :
    γ.curvature s = ‖iteratedDerivWithin 2 γ.naturalParam γ.naturalParamDomain s‖ :=
  rfl

/-- In the natural parameter `s`, the velocity `γ'(s)` and acceleration `γ''(s)` are
orthogonal (`⟪γ'(s), γ''(s)⟫ = 0`). -/
theorem inner_derivWithin_naturalParam_second_eq_zero (γ : ImmersedPlanarCurve) {s : ℝ}
    (hs : s ∈ γ.naturalParamDomain) :
    ⟪derivWithin γ.naturalParam γ.naturalParamDomain s,
      iteratedDerivWithin 2 γ.naturalParam γ.naturalParamDomain s⟫ = 0 := by
  have hv_cont : ContDiffOn ℝ ∞ (derivWithin γ.naturalParam γ.naturalParamDomain)
      γ.naturalParamDomain :=
    γ.contDiffOn_naturalParam.derivWithin γ.uniqueDiffOn_naturalParamDomain (by simp)
  have hv_diff : DifferentiableOn ℝ (derivWithin γ.naturalParam γ.naturalParamDomain)
      γ.naturalParamDomain :=
    hv_cont.differentiableOn (by simp)
  have hv_has : HasDerivWithinAt (derivWithin γ.naturalParam γ.naturalParamDomain)
      (iteratedDerivWithin 2 γ.naturalParam γ.naturalParamDomain s)
      γ.naturalParamDomain s := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hv_diff s hs).hasDerivWithinAt
  have h1 : HasDerivWithinAt
      (fun u ↦ ‖derivWithin γ.naturalParam γ.naturalParamDomain u‖ ^ 2)
      (2 * ⟪derivWithin γ.naturalParam γ.naturalParamDomain s,
        iteratedDerivWithin 2 γ.naturalParam γ.naturalParamDomain s⟫)
      γ.naturalParamDomain s :=
    hv_has.norm_sq
  have h2 : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 γ.naturalParamDomain s :=
    hasDerivWithinAt_const s γ.naturalParamDomain (1 : ℝ)
  have heq : EqOn (fun u ↦ ‖derivWithin γ.naturalParam γ.naturalParamDomain u‖ ^ 2)
      (fun _ ↦ (1 : ℝ)) γ.naturalParamDomain := by
    intro u hu
    dsimp only
    rw [γ.norm_derivWithin_naturalParam_eq_one hu, one_pow]
  have h2' : HasDerivWithinAt
      (fun u ↦ ‖derivWithin γ.naturalParam γ.naturalParamDomain u‖ ^ 2)
      0 γ.naturalParamDomain s :=
    h2.congr heq (heq hs)
  have hd1 := h1.derivWithin (γ.uniqueDiffOn_naturalParamDomain s hs)
  have hd2 := h2'.derivWithin (γ.uniqueDiffOn_naturalParamDomain s hs)
  linarith

end ImmersedPlanarCurve

/-- **Lemma 2.1 (curvature characterization)**: `(bicycleMap γ).curveLength = γ.curveLength`
if and only if the curvature `γ.curvature` vanishes identically on `[0, γ.curveLength]`. -/
theorem curveLength_bicycleMap_eq_iff_curvature_eq_zero (γ : ImmersedPlanarCurve) :
    (bicycleMap γ).curveLength = γ.curveLength ↔
      ∀ s ∈ γ.naturalParamDomain, γ.curvature s = 0 := by
  have hcongr : EqOn (derivWithin γ.naturalParam γ.naturalParamDomain)
      (γ.unitTangent ∘ γ.arcLengthInv) γ.naturalParamDomain := fun u hu ↦
    γ.derivWithin_naturalParam_eq_unitTangent hu
  have hacc : ∀ s ∈ γ.naturalParamDomain,
      iteratedDerivWithin 2 γ.naturalParam γ.naturalParamDomain s =
        ‖γ.vel (γ.arcLengthInv s)‖⁻¹ •
          derivWithin γ.unitTangent γ.domain (γ.arcLengthInv s) := by
    intro s hs
    have ht : γ.arcLengthInv s ∈ γ.domain := γ.mapsTo_arcLengthInv hs
    have hcomp : HasDerivWithinAt (γ.unitTangent ∘ γ.arcLengthInv)
        (‖γ.vel (γ.arcLengthInv s)‖⁻¹ •
          derivWithin γ.unitTangent γ.domain (γ.arcLengthInv s))
        γ.naturalParamDomain s :=
      HasDerivWithinAt.scomp s (γ.hasDerivWithinAt_unitTangent ht)
        (γ.hasDerivWithinAt_arcLengthInv hs) γ.mapsTo_arcLengthInv
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hcongr (hcongr hs)]
    exact hcomp.derivWithin (γ.uniqueDiffOn_naturalParamDomain s hs)
  rw [curveLength_bicycleMap_eq_iff]
  constructor
  · intro hderiv s hs
    rw [γ.curvature_def, hacc s hs, hderiv (γ.arcLengthInv s) (γ.mapsTo_arcLengthInv hs),
      smul_zero, norm_zero]
  · intro hcurv t ht
    have hs : γ.arcLength t ∈ γ.naturalParamDomain := by
      change γ.arcLength t ∈ Icc 0 γ.curveLength
      rw [← γ.image_arcLength]
      exact mem_image_of_mem γ.arcLength ht
    have h0 : γ.curvature (γ.arcLength t) = 0 := hcurv (γ.arcLength t) hs
    rw [γ.curvature_def, hacc (γ.arcLength t) hs, γ.arcLengthInv_arcLength ht,
      norm_eq_zero, smul_eq_zero] at h0
    rcases h0 with hinv | hderiv
    · exact absurd (inv_eq_zero.mp hinv) (γ.norm_vel_pos ht).ne'
    · exact hderiv

/-- **Lemma 2.1 (straight-line characterization)**:
`(bicycleMap γ).curveLength = γ.curveLength` if and only if `γ` parametrized by arc length is a
straight line segment `γ.naturalParam s = p + s • v`. -/
theorem curveLength_bicycleMap_eq_iff_straight_line (γ : ImmersedPlanarCurve) :
    (bicycleMap γ).curveLength = γ.curveLength ↔
      ∃ p v : EuclideanSpace ℝ (Fin 2),
        ∀ s ∈ γ.naturalParamDomain, γ.naturalParam s = p + s • v := by
  have hs₀ : (0 : ℝ) ∈ γ.naturalParamDomain := left_mem_Icc.mpr γ.curveLength_pos.le
  have hdiff_nat : DifferentiableOn ℝ γ.naturalParam γ.naturalParamDomain :=
    γ.contDiffOn_naturalParam.differentiableOn (by simp)
  rw [curveLength_bicycleMap_eq_iff_const_unitTangent]
  constructor
  · intro hconst
    refine ⟨γ.naturalParam 0, γ.unitTangent γ.a, fun s hs ↦ ?_⟩
    let v := γ.unitTangent γ.a
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ γ.naturalParam u - u • v
    have hg_diff : DifferentiableOn ℝ g γ.naturalParamDomain :=
      hdiff_nat.sub (differentiable_id.smul_const v).differentiableOn
    have hg_fderiv : ∀ u ∈ γ.naturalParamDomain,
        fderivWithin ℝ g γ.naturalParamDomain u = 0 := by
      intro u hu
      refine ContinuousLinearMap.ext_ring ?_
      have h1 : HasDerivWithinAt γ.naturalParam
          (derivWithin γ.naturalParam γ.naturalParamDomain u) γ.naturalParamDomain u :=
        (hdiff_nat u hu).hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun x : ℝ ↦ x • v) ((1 : ℝ) • v) γ.naturalParamDomain u :=
        (hasDerivWithinAt_id u γ.naturalParamDomain).smul_const v
      have hg_has : HasDerivWithinAt g 0 γ.naturalParamDomain u := by
        have hsub := h1.sub h2
        rw [γ.derivWithin_naturalParam_eq_unitTangent hu,
          hconst (γ.arcLengthInv u) (γ.mapsTo_arcLengthInv hu), one_smul, sub_self] at hsub
        exact hsub
      change (fderivWithin ℝ g γ.naturalParamDomain u) 1 =
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 1
      rw [hg_has.hasFDerivWithinAt.fderivWithin (γ.uniqueDiffOn_naturalParamDomain u hu)]
      simp
    have hg_const : g s = g 0 :=
      (convex_Icc 0 γ.curveLength).is_const_of_fderivWithin_eq_zero hg_diff hg_fderiv hs hs₀
    have hsub_eq : γ.naturalParam s - s • v = γ.naturalParam 0 := by
      simpa [g] using hg_const
    exact eq_add_of_sub_eq hsub_eq
  · rintro ⟨p, v, hline⟩ t ht
    have hT : ∀ u ∈ γ.domain, γ.unitTangent u = v := by
      intro u hu
      have hs : γ.arcLength u ∈ γ.naturalParamDomain := by
        change γ.arcLength u ∈ Icc 0 γ.curveLength
        rw [← γ.image_arcLength]
        exact mem_image_of_mem γ.arcLength hu
      have hlin_has : HasDerivWithinAt (fun x : ℝ ↦ p + x • v) v
          γ.naturalParamDomain (γ.arcLength u) := by
        have h := ((hasDerivWithinAt_id (γ.arcLength u)
          γ.naturalParamDomain).smul_const v).const_add p
        rwa [one_smul] at h
      have hnat_has : HasDerivWithinAt γ.naturalParam v
          γ.naturalParamDomain (γ.arcLength u) :=
        hlin_has.congr hline (hline (γ.arcLength u) hs)
      have hderiv := hnat_has.derivWithin (γ.uniqueDiffOn_naturalParamDomain (γ.arcLength u) hs)
      rwa [γ.derivWithin_naturalParam_eq_unitTangent hs, γ.arcLengthInv_arcLength hu] at hderiv
    rw [hT t ht, hT γ.a γ.a_mem_domain]

private theorem hasDerivWithinAt_intervalIntegral_Icc {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ x in a..u, g x) (g t) (Icc a b) t := by
  have hint : IntervalIntegrable g volume a t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1]
    exact hg.mono fun u hu ↦ ⟨hu.1, hu.2.trans ht.2⟩
  have hae : AEStronglyMeasurable g (volume.restrict (Icc a b)) :=
    hg.aestronglyMeasurable measurableSet_Icc
  rcases eq_or_lt_of_le ht.1 with hta | hat
  · have htb : t < b := hta ▸ hab
    have hsub : Iic b ∩ Ioi t ⊆ Icc a b := fun u hu ↦ ⟨hta ▸ hu.2.le, hu.1⟩
    have hcont : ContinuousWithinAt g (Ioi t) t := by
      have hc : ContinuousWithinAt g (Icc a b) t := hg t ht
      have hmem : Iic b ∈ 𝓝[Ioi t] t := nhdsWithin_le_nhds (Iic_mem_nhds htb)
      change Tendsto g (𝓝[Ioi t] t) (𝓝 (g t))
      rw [← nhdsWithin_inter_of_mem hmem]
      exact hc.mono hsub
    have hmeas : StronglyMeasurableAtFilter g (𝓝[>] t) := by
      refine ⟨Icc a b, ?_, hae⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds htb)] with u hu1 hu2
      exact ⟨hta ▸ hu1.le, hu2⟩
    have hd : HasDerivWithinAt (fun u ↦ ∫ x in a..u, g x) (g t) (Ici t) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
    exact hd.mono fun u hu ↦ hta ▸ hu.1
  · rcases eq_or_lt_of_le ht.2 with htb | htb
    · have hat' : a < t := htb ▸ hab
      have hcont : ContinuousWithinAt g (Iic t) t := by
        have hc : ContinuousWithinAt g (Icc a b) t := hg t ht
        have hmem : Ici a ∈ 𝓝[Iic t] t := nhdsWithin_le_nhds (Ici_mem_nhds hat')
        change Tendsto g (𝓝[Iic t] t) (𝓝 (g t))
        rw [← nhdsWithin_inter_of_mem hmem]
        exact hc.mono fun u hu ↦ ⟨hu.1, htb ▸ hu.2⟩
      have hmeas : StronglyMeasurableAtFilter g (𝓝[≤] t) := by
        refine ⟨Icc a b, ?_, hae⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ici_mem_nhds hat')] with u hu1 hu2
        exact ⟨hu2, htb ▸ hu1⟩
      have hd : HasDerivWithinAt (fun u ↦ ∫ x in a..u, g x) (g t) (Iic t) t :=
        intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
      exact hd.mono fun u hu ↦ htb ▸ hu.2
    · have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds hat htb
      have hcont : ContinuousAt g t := (hg t ht).continuousAt hnhds
      have hmeas : StronglyMeasurableAtFilter g (𝓝 t) := ⟨Icc a b, hnhds, hae⟩
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).hasDerivWithinAt

/-- **Lemma 2.1 (curvature integral identity)**: the arc length of `φ(γ)` equals
`∫ s in 0..γ.curveLength, √(1 + k_γ(s)^2)`. -/
theorem curveLength_bicycleMap_eq_integral_sqrt_one_add_curvature_sq (γ : ImmersedPlanarCurve) :
    (bicycleMap γ).curveLength =
      ∫ s in (0 : ℝ)..γ.curveLength, Real.sqrt (1 + γ.curvature s ^ 2) := by
  let f : ℝ → ℝ := fun s ↦ Real.sqrt (1 + γ.curvature s ^ 2)
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..(γ.arcLength t), f s
  let G : ℝ → ℝ := fun t ↦ ∫ u in γ.a..t, ‖(bicycleMap γ).vel u‖
  have hcurv_cont : ContinuousOn γ.curvature γ.naturalParamDomain := by
    have h2 : ContDiffOn ℝ ∞ (iteratedDerivWithin 2 γ.naturalParam γ.naturalParamDomain)
        γ.naturalParamDomain :=
      contDiffOn_iteratedDerivWithin_infty γ.uniqueDiffOn_naturalParamDomain
        γ.contDiffOn_naturalParam 2
    exact h2.continuousOn.norm
  have hf_cont : ContinuousOn f γ.naturalParamDomain :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hcurv_cont.pow 2))
  have hcongr_nat : EqOn (derivWithin γ.naturalParam γ.naturalParamDomain)
      (γ.unitTangent ∘ γ.arcLengthInv) γ.naturalParamDomain := fun u hu ↦
    γ.derivWithin_naturalParam_eq_unitTangent hu
  have hacc : ∀ s ∈ γ.naturalParamDomain,
      iteratedDerivWithin 2 γ.naturalParam γ.naturalParamDomain s =
        ‖γ.vel (γ.arcLengthInv s)‖⁻¹ •
          derivWithin γ.unitTangent γ.domain (γ.arcLengthInv s) := by
    intro s hs
    have ht : γ.arcLengthInv s ∈ γ.domain := γ.mapsTo_arcLengthInv hs
    have hcomp : HasDerivWithinAt (γ.unitTangent ∘ γ.arcLengthInv)
        (‖γ.vel (γ.arcLengthInv s)‖⁻¹ •
          derivWithin γ.unitTangent γ.domain (γ.arcLengthInv s))
        γ.naturalParamDomain s :=
      HasDerivWithinAt.scomp s (γ.hasDerivWithinAt_unitTangent ht)
        (γ.hasDerivWithinAt_arcLengthInv hs) γ.mapsTo_arcLengthInv
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hcongr_nat (hcongr_nat hs)]
    exact hcomp.derivWithin (γ.uniqueDiffOn_naturalParamDomain s hs)
  have hmaps : MapsTo γ.arcLength γ.domain γ.naturalParamDomain := by
    intro t ht
    change γ.arcLength t ∈ Icc 0 γ.curveLength
    rw [← γ.image_arcLength]
    exact mem_image_of_mem γ.arcLength ht
  have hspeed : ∀ t ∈ γ.domain, ‖γ.vel t‖ * f (γ.arcLength t) = ‖(bicycleMap γ).vel t‖ := by
    intro t ht
    have hs : γ.arcLength t ∈ γ.naturalParamDomain := hmaps ht
    have hcurv_eq : ‖γ.vel t‖ * γ.curvature (γ.arcLength t) =
        ‖derivWithin γ.unitTangent γ.domain t‖ := by
      rw [γ.curvature_def, hacc (γ.arcLength t) hs, γ.arcLengthInv_arcLength ht,
        norm_smul, norm_inv, norm_norm, ← mul_assoc,
        mul_inv_cancel₀ (γ.norm_vel_pos ht).ne', one_mul]
    have hsq_eq : (‖γ.vel t‖ * f (γ.arcLength t)) ^ 2 = ‖(bicycleMap γ).vel t‖ ^ 2 := by
      have hnonneg : 0 ≤ 1 + γ.curvature (γ.arcLength t) ^ 2 := by positivity
      calc
        (‖γ.vel t‖ * f (γ.arcLength t)) ^ 2
            = ‖γ.vel t‖ ^ 2 * (Real.sqrt (1 + γ.curvature (γ.arcLength t) ^ 2)) ^ 2 := by ring
        _ = ‖γ.vel t‖ ^ 2 * (1 + γ.curvature (γ.arcLength t) ^ 2) := by
              rw [Real.sq_sqrt hnonneg]
        _ = ‖γ.vel t‖ ^ 2 + (‖γ.vel t‖ * γ.curvature (γ.arcLength t)) ^ 2 := by ring
        _ = ‖γ.vel t‖ ^ 2 + ‖derivWithin γ.unitTangent γ.domain t‖ ^ 2 := by rw [hcurv_eq]
        _ = ‖(bicycleMap γ).vel t‖ ^ 2 := by
              change _ = ‖(bicycleMapCurve γ).vel t‖ ^ 2
              exact (norm_sq_vel_bicycleMapCurve γ ht).symm
    have hnonneg_lhs : 0 ≤ ‖γ.vel t‖ * f (γ.arcLength t) :=
      mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    exact (sq_eq_sq₀ hnonneg_lhs (norm_nonneg _)).mp hsq_eq
  let H : ℝ → ℝ := fun t ↦ F t - G t
  have hH_deriv : ∀ t ∈ γ.domain, HasDerivWithinAt H 0 γ.domain t := by
    intro t ht
    have hs : γ.arcLength t ∈ γ.naturalParamDomain := hmaps ht
    have hF_outer : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s)
        (f (γ.arcLength t)) γ.naturalParamDomain (γ.arcLength t) :=
      hasDerivWithinAt_intervalIntegral_Icc γ.curveLength_pos hf_cont hs
    have hF : HasDerivWithinAt F (‖γ.vel t‖ * f (γ.arcLength t)) γ.domain t := by
      have hcomp := HasDerivWithinAt.scomp t hF_outer (γ.hasDerivWithinAt_arcLength ht) hmaps
      rw [smul_eq_mul] at hcomp
      exact hcomp
    have hG : HasDerivWithinAt G ‖(bicycleMap γ).vel t‖ γ.domain t :=
      hasDerivWithinAt_intervalIntegral_Icc γ.hab (bicycleMap γ).continuousOn_norm_vel ht
    have hsub := hF.sub hG
    rwa [hspeed t ht, sub_self] at hsub
  have hH_diff : DifferentiableOn ℝ H γ.domain := fun t ht ↦
    (hH_deriv t ht).differentiableWithinAt
  have hH_fderiv : ∀ t ∈ γ.domain, fderivWithin ℝ H γ.domain t = 0 := by
    intro t ht
    refine ContinuousLinearMap.ext_ring ?_
    change (fderivWithin ℝ H γ.domain t) 1 = (0 : ℝ →L[ℝ] ℝ) 1
    rw [(hH_deriv t ht).hasFDerivWithinAt.fderivWithin (γ.uniqueDiffOn_domain t ht)]
    simp
  have hconst : H γ.b = H γ.a :=
    (convex_Icc γ.a γ.b).is_const_of_fderivWithin_eq_zero hH_diff hH_fderiv
      γ.b_mem_domain γ.a_mem_domain
  have hHa : H γ.a = 0 := by simp [H, F, G]
  have hHb : H γ.b = (∫ s in (0 : ℝ)..γ.curveLength, f s) - (bicycleMap γ).curveLength := by
    have hGb : G γ.b = (bicycleMap γ).curveLength := by
      rw [ImmersedPlanarCurve.curveLength_def, bicycleMap_a, bicycleMap_b]
    simp only [H, F, γ.arcLength_b, hGb]
  linarith [hconst, hHa, hHb]

/-- Flatness of all derivatives of order `≥ 2` of `γ.naturalParam` at `0`
is equivalent to flatness of all derivatives of order `≥ 1` of `γ.unitTangent` at `γ.a`. -/
theorem flat_naturalParam_iff_flat_unitTangent_left (γ : ImmersedPlanarCurve) :
    (∀ n ≥ 2, iteratedDerivWithin n γ.naturalParam γ.naturalParamDomain 0 = 0) ↔
      (∀ k ≥ 1, iteratedDerivWithin k γ.unitTangent γ.domain γ.a = 0) := by
  have hs₀ : (0 : ℝ) ∈ γ.naturalParamDomain := left_mem_Icc.mpr γ.curveLength_pos.le
  have hcongr_nat : EqOn (derivWithin γ.naturalParam γ.naturalParamDomain)
      (γ.unitTangent ∘ γ.arcLengthInv) γ.naturalParamDomain := fun s hs ↦
    γ.derivWithin_naturalParam_eq_unitTangent hs
  have hcongr_unit : EqOn γ.unitTangent
      (derivWithin γ.naturalParam γ.naturalParamDomain ∘ γ.arcLength) γ.domain := fun t ht ↦ by
    simp only [Function.comp_apply]
    have hmem : γ.arcLength t ∈ γ.naturalParamDomain := by
      change γ.arcLength t ∈ Icc 0 γ.curveLength
      rw [← γ.image_arcLength]
      exact mem_image_of_mem γ.arcLength ht
    rw [γ.derivWithin_naturalParam_eq_unitTangent hmem, γ.arcLengthInv_arcLength ht]
  have hderiv_nat : ContDiffOn ℝ ∞ (derivWithin γ.naturalParam γ.naturalParamDomain)
      γ.naturalParamDomain :=
    γ.contDiffOn_naturalParam.derivWithin γ.uniqueDiffOn_naturalParamDomain (by simp)
  constructor
  · intro hflat k hk
    rw [iteratedDerivWithin_congr hcongr_unit γ.a_mem_domain]
    refine iteratedDerivWithin_comp_eq_zero_of_flat γ.uniqueDiffOn_domain
      γ.uniqueDiffOn_naturalParamDomain γ.contDiffOn_arcLength hderiv_nat ?_
      γ.a_mem_domain ?_ k hk
    · intro t ht
      change γ.arcLength t ∈ Icc 0 γ.curveLength
      rw [← γ.image_arcLength]
      exact mem_image_of_mem γ.arcLength ht
    · intro j hj
      rw [γ.arcLength_a, ← iteratedDerivWithin_succ']
      exact hflat (j + 1) (by omega)
  · intro hflat n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hcongr_nat hs₀]
    have h := iteratedDerivWithin_comp_eq_zero_of_flat γ.uniqueDiffOn_naturalParamDomain
      γ.uniqueDiffOn_domain γ.contDiffOn_arcLengthInv γ.contDiffOn_unitTangent
      γ.mapsTo_arcLengthInv hs₀ (by simpa [γ.arcLengthInv_zero] using hflat) (k + 1) (by omega)
    simpa [Nat.add_comm] using h

/-- Right-endpoint version of `flat_naturalParam_iff_flat_unitTangent_left`. -/
theorem flat_naturalParam_iff_flat_unitTangent_right (γ : ImmersedPlanarCurve) :
    (∀ n ≥ 2, iteratedDerivWithin n γ.naturalParam γ.naturalParamDomain γ.curveLength = 0) ↔
      (∀ k ≥ 1, iteratedDerivWithin k γ.unitTangent γ.domain γ.b = 0) := by
  have hsL : γ.curveLength ∈ γ.naturalParamDomain := right_mem_Icc.mpr γ.curveLength_pos.le
  have hcongr_nat : EqOn (derivWithin γ.naturalParam γ.naturalParamDomain)
      (γ.unitTangent ∘ γ.arcLengthInv) γ.naturalParamDomain := fun s hs ↦
    γ.derivWithin_naturalParam_eq_unitTangent hs
  have hcongr_unit : EqOn γ.unitTangent
      (derivWithin γ.naturalParam γ.naturalParamDomain ∘ γ.arcLength) γ.domain := fun t ht ↦ by
    simp only [Function.comp_apply]
    have hmem : γ.arcLength t ∈ γ.naturalParamDomain := by
      change γ.arcLength t ∈ Icc 0 γ.curveLength
      rw [← γ.image_arcLength]
      exact mem_image_of_mem γ.arcLength ht
    rw [γ.derivWithin_naturalParam_eq_unitTangent hmem, γ.arcLengthInv_arcLength ht]
  have hderiv_nat : ContDiffOn ℝ ∞ (derivWithin γ.naturalParam γ.naturalParamDomain)
      γ.naturalParamDomain :=
    γ.contDiffOn_naturalParam.derivWithin γ.uniqueDiffOn_naturalParamDomain (by simp)
  constructor
  · intro hflat k hk
    rw [iteratedDerivWithin_congr hcongr_unit γ.b_mem_domain]
    refine iteratedDerivWithin_comp_eq_zero_of_flat γ.uniqueDiffOn_domain
      γ.uniqueDiffOn_naturalParamDomain γ.contDiffOn_arcLength hderiv_nat ?_
      γ.b_mem_domain ?_ k hk
    · intro t ht
      change γ.arcLength t ∈ Icc 0 γ.curveLength
      rw [← γ.image_arcLength]
      exact mem_image_of_mem γ.arcLength ht
    · intro j hj
      rw [γ.arcLength_b, ← iteratedDerivWithin_succ']
      exact hflat (j + 1) (by omega)
  · intro hflat n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hcongr_nat hsL]
    have h := iteratedDerivWithin_comp_eq_zero_of_flat γ.uniqueDiffOn_naturalParamDomain
      γ.uniqueDiffOn_domain γ.contDiffOn_arcLengthInv γ.contDiffOn_unitTangent
      γ.mapsTo_arcLengthInv hsL (by simpa [γ.arcLengthInv_curveLength] using hflat) (k + 1)
      (by omega)
    simpa [Nat.add_comm] using h

/-! ### The space `Y` of horizontal unitracks -/

/-- A smoothly immersed planar curve `γ : [a, b] → ℝ²` belongs to `Y` (`IsHorizontalUnitrack`) if
`γ(a) = (0, 0)`, `γ(b) = (1, 0)`, the natural-parameter velocity at both endpoints is `(1, 0)`,
and all natural-parameter derivatives of order `≥ 2` vanish at both endpoints. -/
def ImmersedPlanarCurve.IsHorizontalUnitrack (γ : ImmersedPlanarCurve) : Prop :=
  γ.toFun γ.a = planePt 0 0 ∧
  γ.toFun γ.b = planePt 1 0 ∧
  derivWithin γ.naturalParam γ.naturalParamDomain 0 = planePt 1 0 ∧
  derivWithin γ.naturalParam γ.naturalParamDomain γ.curveLength = planePt 1 0 ∧
  ∀ n ≥ 2,
    iteratedDerivWithin n γ.naturalParam γ.naturalParamDomain 0 = 0 ∧
    iteratedDerivWithin n γ.naturalParam γ.naturalParamDomain γ.curveLength = 0

theorem isHorizontalUnitrack_def (γ : ImmersedPlanarCurve) :
    γ.IsHorizontalUnitrack ↔
      γ.toFun γ.a = planePt 0 0 ∧
      γ.toFun γ.b = planePt 1 0 ∧
      derivWithin γ.naturalParam γ.naturalParamDomain 0 = planePt 1 0 ∧
      derivWithin γ.naturalParam γ.naturalParamDomain γ.curveLength = planePt 1 0 ∧
      ∀ n ≥ 2,
        iteratedDerivWithin n γ.naturalParam γ.naturalParamDomain 0 = 0 ∧
        iteratedDerivWithin n γ.naturalParam γ.naturalParamDomain γ.curveLength = 0 :=
  Iff.rfl

/-- Characterization of `IsHorizontalUnitrack` in terms of the original parameter `t` and the unit
tangent vector `γ.unitTangent`. -/
theorem isHorizontalUnitrack_iff_unitTangent (γ : ImmersedPlanarCurve) :
    γ.IsHorizontalUnitrack ↔
      γ.toFun γ.a = planePt 0 0 ∧
      γ.toFun γ.b = planePt 1 0 ∧
      γ.unitTangent γ.a = planePt 1 0 ∧
      γ.unitTangent γ.b = planePt 1 0 ∧
      ∀ k ≥ 1,
        iteratedDerivWithin k γ.unitTangent γ.domain γ.a = 0 ∧
        iteratedDerivWithin k γ.unitTangent γ.domain γ.b = 0 := by
  have h0 : derivWithin γ.naturalParam γ.naturalParamDomain 0 = γ.unitTangent γ.a := by
    rw [γ.derivWithin_naturalParam_eq_unitTangent (left_mem_Icc.mpr γ.curveLength_pos.le),
      γ.arcLengthInv_zero]
  have hL : derivWithin γ.naturalParam γ.naturalParamDomain γ.curveLength = γ.unitTangent γ.b := by
    rw [γ.derivWithin_naturalParam_eq_unitTangent (right_mem_Icc.mpr γ.curveLength_pos.le),
      γ.arcLengthInv_curveLength]
  have hleft := flat_naturalParam_iff_flat_unitTangent_left γ
  have hright := flat_naturalParam_iff_flat_unitTangent_right γ
  rw [isHorizontalUnitrack_def, h0, hL]
  constructor
  · rintro ⟨ha, hb, hta, htb, hflat⟩
    refine ⟨ha, hb, hta, htb, fun k hk ↦ ⟨?_, ?_⟩⟩
    · exact hleft.mp (fun n hn ↦ (hflat n hn).1) k hk
    · exact hright.mp (fun n hn ↦ (hflat n hn).2) k hk
  · rintro ⟨ha, hb, hta, htb, hflat⟩
    refine ⟨ha, hb, hta, htb, fun n hn ↦ ⟨?_, ?_⟩⟩
    · exact hleft.mpr (fun k hk ↦ (hflat k hk).1) n hn
    · exact hright.mpr (fun k hk ↦ (hflat k hk).2) n hn

/-- The space `Y` of horizontal unitrack seed curves. -/
def HorizontalUnitrack : Type :=
  { γ : ImmersedPlanarCurve // γ.IsHorizontalUnitrack }

instance : CoeOut HorizontalUnitrack ImmersedPlanarCurve := ⟨Subtype.val⟩

end Papers.arxiv_2510_10388
