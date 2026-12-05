module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Ngoc Kien, Nguyen Van Tuyen, Tran Van
   Nghi, "Directional Subdifferentials at Infinity and Its Applications", arXiv:2510.09179,
   https://arxiv.org/abs/2510.09179. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.DirectionalExtremumCalculus
public import Papers.arxiv_2510_09179.Section2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4.2: Error Bound at Infinity

Formalization of Section 4.2 of *Directional Subdifferentials at Infinity and Its Applications*
(`arXiv:2510.09179v1`, lines 989–1063) on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms:

1. **Error bound at infinity (`\label{equ-n-7}`, lines 996–1004)**: `HasErrorBoundAtInf` together
   with `hasErrorBoundAtInf_def`, `hasErrorBoundAtInf_iff`, and `hasErrorBoundAtInf_coe_iff`.
2. **Sufficient condition for error bounds at infinity (Theorem 4.8, `\label{theorem-3.2}`)**:
   `theorem_3_2`, proved directly via Ekeland's variational principle (`exists_ekeland_ereal`) and
   the directional limiting subdifferential sum rule (`innerDirInfLimitingSubdiff_add_subset`).
3. **One-dimensional exponential-linear example (lines 1026–1040)**: `example_after_theorem_3_2`.
4. **Error bound at infinity for finite inequality systems (Corollary 4.10, `\label{equa-21}`)**:
   `errorBoundAtInf_finset_ineq`, proved via `innerDirInfLimitingSubdiff_max_subset` and
   `innerDirInfHorizonSubdiff_max_subset` from `DirectionalExtremumCalculus` together with
   Theorem 4.8.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2510_09179

/-! ### Private Helpers -/

private lemma coe_max_ereal (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.2 h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.2 h)]

private lemma innerFrechetSubdiff_congr_nhds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : H → EReal} {x : H} (hfg : f =ᶠ[𝓝 x] g) :
    innerFrechetSubdiff f x = innerFrechetSubdiff g x := by
  ext v
  simp only [mem_innerFrechetSubdiff_iff_exists_pos, hfg.eq_of_nhds]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun ε hε ↦ ⟨fun ⟨δ, hδ, h⟩ ↦ ?_, fun ⟨δ, hδ, h⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff.1 hfg
    refine ⟨min δ r, lt_min hδ hr, fun y hy ↦ ?_⟩
    have hyr : dist y x < r := by simpa [dist_eq_norm] using hy.trans_le (min_le_right _ _)
    rw [← hr_sub hyr]
    exact h y (hy.trans_le (min_le_left _ _))
  · obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff.1 hfg
    refine ⟨min δ r, lt_min hδ hr, fun y hy ↦ ?_⟩
    have hyr : dist y x < r := by simpa [dist_eq_norm] using hy.trans_le (min_le_right _ _)
    rw [hr_sub hyr]
    exact h y (hy.trans_le (min_le_left _ _))

private lemma lowerSemicontinuous_add_ereal_eb {H : Type*} [TopologicalSpace H]
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥) :
    LowerSemicontinuous (f₁ + f₂) := by
  intro x y hy
  change y < f₁ x + f₂ x at hy
  cases y with
  | bot =>
    refine Filter.Eventually.of_forall fun z ↦ ?_
    change ⊥ < f₁ z + f₂ z
    rw [bot_lt_iff_ne_bot]
    exact EReal.add_ne_bot_iff.2 ⟨hbot₁ z, hbot₂ z⟩
  | top => exact absurd hy not_top_lt
  | coe r =>
    by_cases h1 : f₁ x = ⊤
    · obtain ⟨b, hb⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 (hbot₂ x))
      have h1' : ((r - b : ℝ) : EReal) < f₁ x := by rw [h1]; exact EReal.coe_lt_top _
      filter_upwards [hf₁ x ((r - b : ℝ) : EReal) h1', hf₂ x (b : EReal) hb.2] with z hz1 hz2
      change ((r : ℝ) : EReal) < f₁ z + f₂ z
      have hsum : ((r : ℝ) : EReal) = ((r - b : ℝ) : EReal) + (b : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
      rw [hsum]; exact EReal.add_lt_add hz1 hz2
    · by_cases h2 : f₂ x = ⊤
      · obtain ⟨a, ha⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 (hbot₁ x))
        have h2' : ((r - a : ℝ) : EReal) < f₂ x := by rw [h2]; exact EReal.coe_lt_top _
        filter_upwards [hf₁ x (a : EReal) ha.2, hf₂ x ((r - a : ℝ) : EReal) h2'] with z hz1 hz2
        change ((r : ℝ) : EReal) < f₁ z + f₂ z
        have hsum : ((r : ℝ) : EReal) = (a : EReal) + ((r - a : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
        rw [hsum]; exact EReal.add_lt_add hz1 hz2
      · have h1_eq : f₁ x = ((f₁ x).toReal : EReal) := (EReal.coe_toReal h1 (hbot₁ x)).symm
        have h2_eq : f₂ x = ((f₂ x).toReal : EReal) := (EReal.coe_toReal h2 (hbot₂ x)).symm
        have hr_lt : r < (f₁ x).toReal + (f₂ x).toReal := by
          rw [h1_eq, h2_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy; exact hy
        let ε : ℝ := ((f₁ x).toReal + (f₂ x).toReal - r) / 2
        have hε : 0 < ε := by positivity
        have h1_lt : (((f₁ x).toReal - ε : ℝ) : EReal) < f₁ x :=
          (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq h1_eq.symm
        have h2_lt : (((f₂ x).toReal - ε : ℝ) : EReal) < f₂ x :=
          (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq h2_eq.symm
        filter_upwards [hf₁ x _ h1_lt, hf₂ x _ h2_lt] with z hz1 hz2
        change ((r : ℝ) : EReal) < f₁ z + f₂ z
        have hsum : ((r : ℝ) : EReal) =
            (((f₁ x).toReal - ε : ℝ) : EReal) + (((f₂ x).toReal - ε : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; dsimp [ε]; ring
        rw [hsum]; exact EReal.add_lt_add hz1 hz2

private lemma isClosed_sublevel_of_lsc_eb {H : Type*} [TopologicalSpace H]
    {f : H → EReal} (hf : LowerSemicontinuous f) (c : EReal) :
    IsClosed {x : H | f x ≤ c} := by
  have heq : {x : H | f x ≤ c} = {x : H | c < f x}ᶜ := by ext x; simp
  rw [heq]
  exact (hf.isOpen_preimage c).isClosed_compl

private lemma exists_innerLimitingSubdiff_norm_le_of_ekeland_eb {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin n)} (hu : f u ≤ sInf (Set.range f) + (ε : EReal))
    (hu_top : f u ≠ ⊤) :
    ∃ (z ξ : EuclideanSpace ℝ (Fin n)),
      f z ≤ f u ∧ ‖z - u‖ ≤ lam ∧ ξ ∈ innerLimitingSubdiff f z ∧ ‖ξ‖ ≤ ε / lam := by
  obtain ⟨z, hfz_le, hzu, hmin⟩ := exists_ekeland_ereal hf hbot hbdd hε hlam hu
  have hfz_top : f z ≠ ⊤ := ne_top_of_le_ne_top hu_top hfz_le
  let c : ℝ := ε / lam
  have hc_pos : 0 < c := div_pos hε hlam
  let ψ : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ ((c * ‖x - z‖ : ℝ) : EReal)
  have hψ_cont : Continuous ψ := continuous_coe_real_ereal.comp
    (continuous_const.mul (continuous_id.sub continuous_const).norm)
  have hψ_bot : ∀ x, ψ x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hloc : IsLocalMin (f + ψ) z := Filter.Eventually.of_forall fun x ↦ by
    change f z + ψ z ≤ f x + ψ x
    have hψz : ψ z = 0 := by simp [ψ]
    rw [hψz, add_zero]
    exact hmin x
  have hsum_bot : (f + ψ) z ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hbot z, hψ_bot z⟩
  have hsum_top : (f + ψ) z ≠ ⊤ := by
    change f z + ψ z ≠ ⊤
    have hψz : ψ z = 0 := by simp [ψ]
    rw [hψz, add_zero]
    exact hfz_top
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ innerLimitingSubdiff (f + ψ) z :=
    zero_mem_innerLimitingSubdiff_of_isLocalMin hsum_bot hsum_top hloc
  have hψ_lip : IsLocallyLipschitzAt (fun x ↦ c * ‖x - z‖) z := by
    refine ⟨c, hc_pos.le, Set.univ, Filter.univ_mem, fun a _ b _ ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
    gcongr
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a - z) (b - z)
  have hψ_hor : innerHorizonSubdiff ψ z = {0} := by
    ext v
    rw [mem_innerHorizonSubdiff_iff,
      horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt hψ_lip,
      mem_singleton_iff, mem_singleton_iff]
    exact ⟨fun h ↦ by simpa [innerSL_apply_apply] using DFunLike.congr_fun h v,
      fun h ↦ by simp [h]⟩
  have hqual_z : innerHorizonSubdiff f z ∩ (-innerHorizonSubdiff ψ z) ⊆ {0} := by
    intro v hv
    have hv2 : -v ∈ innerHorizonSubdiff ψ z := hv.2
    rw [hψ_hor, mem_singleton_iff, neg_eq_zero] at hv2
    exact mem_singleton_iff.2 hv2
  obtain ⟨ξ, hξ, η, hη, hξ_eq⟩ :=
    innerLimitingSubdiff_add_subset_of_lowerSemicontinuous hf (hbot z) hfz_top
      hψ_cont.lowerSemicontinuous (hψ_bot z) (EReal.coe_ne_top _) hqual_z h0_mem
  have hψ_sub : innerLimitingSubdiff ψ z =
      c • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    have heq : ψ = fun x ↦ (c : EReal) * (‖x - z‖ : EReal) := by
      ext x; simp [ψ, EReal.coe_mul]
    rw [heq, innerLimitingSubdiff_smul_of_pos hc_pos,
      innerLimitingSubdiff_norm_sub_self_eq_closedBall]
  rw [hψ_sub, Set.mem_smul_set] at hη
  obtain ⟨w, hw_ball, rfl⟩ := hη
  have hξ_neg : ξ = -(c • w) := eq_neg_of_add_eq_zero_left hξ_eq
  refine ⟨z, ξ, hfz_le, hzu, hξ, ?_⟩
  rw [hξ_neg, norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
  have hw_le : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
  exact mul_le_of_le_one_right hc_pos.le hw_le

private lemma exists_dirTendstoAtInf_subseq_eb {n : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
      StrictMono φ ∧ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      dirTendstoAtInf (fun k ↦ x (φ k)) u := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_inf.eventually (eventually_gt_atTop (0 : ℝ)))
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x (k + N)‖⁻¹ • x (k + N)
  have hy_sph : ∀ k, y k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    have hpos : 0 < ‖x (k + N)‖ := hN (k + N) (Nat.le_add_left N k)
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨u, hu_sph, θ, hθ, hu_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hy_sph
  let φ : ℕ → ℕ := fun k ↦ θ k + N
  have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hθ hab) N
  exact ⟨u, φ, hφ, hu_sph, hx_inf.comp hφ.tendsto_atTop, hu_lim⟩

/-! ### Error Bound at Infinity (`\label{equ-n-7}`) and Theorem 4.8 (`\label{theorem-3.2}`) -/

section ErrorBoundDefinitionAndTheorem

variable {n : ℕ}

/-- **Error bound at infinity (`\label{equ-n-7}`, lines 996–1004)**: the constraint set `S` has an
error bound at infinity with respect to `g` on `Ω` if there exist `α > 0` and `R > 0` such that
`dist(x; S) ≤ α [g(x)]_+` for all `x ∈ Ω \ closedBall 0 R`. -/
@[expose] def HasErrorBoundAtInf (Ω S : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  ∃ α > (0 : ℝ), ∃ R > (0 : ℝ),
    ∀ x ∈ Ω \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ((Metric.infDist x S : ℝ) : EReal) ≤ (α : EReal) * max (g x) 0

theorem hasErrorBoundAtInf_def (Ω S : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EReal) :
    HasErrorBoundAtInf Ω S g =
      (∃ α > (0 : ℝ), ∃ R > (0 : ℝ),
        ∀ x ∈ Ω \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          ((Metric.infDist x S : ℝ) : EReal) ≤ (α : EReal) * max (g x) 0) := rfl

@[simp]
theorem hasErrorBoundAtInf_iff {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal} :
    HasErrorBoundAtInf Ω S g ↔
      ∃ α > (0 : ℝ), ∃ R > (0 : ℝ),
        ∀ x ∈ Ω \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          ((Metric.infDist x S : ℝ) : EReal) ≤ (α : EReal) * max (g x) 0 := Iff.rfl

/-- Real-valued characterization of `HasErrorBoundAtInf`: for `g : EuclideanSpace ℝ (Fin n) → ℝ`,
`HasErrorBoundAtInf Ω S (fun x ↦ (g x : EReal))` holds iff there exist `α > 0` and `R > 0` with
`Metric.infDist x S ≤ α * max (g x) 0` for all `x ∈ Ω \ closedBall 0 R`. -/
theorem hasErrorBoundAtInf_coe_iff {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasErrorBoundAtInf Ω S (fun x ↦ (g x : EReal)) ↔
      ∃ α > (0 : ℝ), ∃ R > (0 : ℝ),
        ∀ x ∈ Ω \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          Metric.infDist x S ≤ α * max (g x) 0 := by
  simp only [hasErrorBoundAtInf_iff]
  refine exists_congr fun α ↦ and_congr_right fun _ ↦
    exists_congr fun R ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ?_
  have hmax : max ((g x : EReal)) 0 = ((max (g x) 0 : ℝ) : EReal) := (coe_max_ereal (g x) 0).symm
  rw [hmax, ← EReal.coe_mul, EReal.coe_le_coe_iff]

/-- **Theorem 4.8 (`\label{theorem-3.2}`, lines 1005–1015)**: let `g` be proper lower
semicontinuous, `Ω` closed, and `S := {x ∈ Ω | g x ≤ 0}` nonempty. If for every
`u ∈ Ω^∞ ∩ 𝕊`, `∂^∞ g(∞; u) ∩ (-N_Ω(∞; u)) = {0}` and `0 ∉ ∂ g(∞; u) + N_Ω(∞; u)`, then `S`
has an error bound at infinity. Proved directly via Ekeland's variational principle
(`exists_ekeland_ereal`) and `innerDirInfLimitingSubdiff_add_subset` under standard Lean axioms. -/
theorem theorem_3_2 {g : EuclideanSpace ℝ (Fin n) → EReal}
    (hg : LowerSemicontinuous g) (hbot : ∀ x, g x ≠ ⊥)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω)
    (hS_ne : ({x ∈ Ω | g x ≤ 0}).Nonempty)
    (hqual : ∀ u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1,
      innerDirInfHorizonSubdiff g u ∩ (-innerDirInfNormalCone Ω u) = {0})
    (hreg : ∀ u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1,
      (0 : EuclideanSpace ℝ (Fin n)) ∉ innerDirInfLimitingSubdiff g u + innerDirInfNormalCone Ω u) :
    HasErrorBoundAtInf Ω {x ∈ Ω | g x ≤ 0} g := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | g x ≤ 0}
  have hS_ne' : S.Nonempty := hS_ne
  have hS_cl : IsClosed S := hΩ.inter (isClosed_sublevel_of_lsc_eb hg 0)
  obtain ⟨s₀, hs₀S⟩ := hS_ne'
  let gPos : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ max (g x) 0
  have hgPos_lsc : LowerSemicontinuous gPos :=
    LowerSemicontinuous.sup hg lowerSemicontinuous_const
  have hgPos_bot : ∀ x, gPos x ≠ ⊥ := fun x h ↦
    not_le.2 (EReal.bot_lt_coe 0) (h ▸ le_max_right (g x) 0)
  let φ : EuclideanSpace ℝ (Fin n) → EReal := gPos + charIndicator Ω
  have hφ_lsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_add_ereal_eb hgPos_lsc (isClosed_lowerSemicontinuous_charIndicator hΩ)
      hgPos_bot (charIndicator_ne_bot Ω)
  have hφ_bot : ∀ x, φ x ≠ ⊥ := fun x ↦
    EReal.add_ne_bot_iff.2 ⟨hgPos_bot x, charIndicator_ne_bot Ω x⟩
  have hφ_nonneg : ∀ x, (0 : EReal) ≤ φ x := fun x ↦ by
    change (0 : EReal) ≤ gPos x + charIndicator Ω x
    exact add_nonneg (le_max_right (g x) 0) (charIndicator_nonneg Ω x)
  have hinf_φ : sInf (Set.range φ) = 0 := by
    refine le_antisymm ?_ (le_sInf (by rintro _ ⟨x, rfl⟩; exact hφ_nonneg x))
    refine sInf_le ⟨s₀, ?_⟩
    change max (g s₀) 0 + charIndicator Ω s₀ = 0
    rw [charIndicator_of_mem hs₀S.1, add_zero, max_eq_right hs₀S.2]
  by_contra hnot_eb
  simp only [HasErrorBoundAtInf, not_exists, not_and, not_forall, not_le] at hnot_eb
  let α : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by dsimp [α]; positivity
  choose x hx_diff hx_gt using fun k : ℕ ↦ hnot_eb (α k) (hα_pos k) ((k : ℝ) + 1) (by positivity)
  have hxΩ : ∀ k : ℕ, x k ∈ Ω := fun k ↦ (hx_diff k).1
  have hx_norm : ∀ k : ℕ, (k : ℝ) + 1 < ‖x k‖ := fun k ↦ by
    have h1 := (hx_diff k).2
    simpa [Metric.mem_closedBall, dist_zero_right] using h1
  have hx_not_S : ∀ k : ℕ, x k ∉ S := fun k hxS ↦ by
    have hd0 : Metric.infDist (x k) S = 0 := Metric.infDist_zero_of_mem hxS
    have hgt := hx_gt k
    rw [hd0, EReal.coe_zero] at hgt
    have hnn : (0 : EReal) ≤ (α k : EReal) * max (g (x k)) 0 :=
      mul_nonneg (EReal.coe_nonneg.2 (hα_pos k).le) (le_max_right _ _)
    exact not_lt.2 hnn hgt
  have hgx_top : ∀ k : ℕ, g (x k) ≠ ⊤ := fun k htop ↦ by
    have hgt := hx_gt k
    rw [htop, max_eq_left le_top, EReal.coe_mul_top_of_pos (hα_pos k)] at hgt
    exact not_top_lt hgt
  have hgx_pos : ∀ k : ℕ, (0 : EReal) < g (x k) := fun k ↦ by
    by_contra hle
    push Not at hle
    exact hx_not_S k ⟨hxΩ k, hle⟩
  let r : ℕ → ℝ := fun k ↦ (g (x k)).toReal
  have hgx_eq : ∀ k : ℕ, g (x k) = (r k : EReal) := fun k ↦
    (EReal.coe_toReal (hgx_top k) (hbot (x k))).symm
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by
    have h1 := hgx_pos k
    rw [hgx_eq k, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h1
    exact h1
  let d : ℕ → ℝ := fun k ↦ Metric.infDist (x k) S
  have hd_pos : ∀ k : ℕ, 0 < d k := fun k ↦ (hS_cl.notMem_iff_infDist_pos hS_ne).1 (hx_not_S k)
  have hαr_lt_d : ∀ k : ℕ, α k * r k < d k := fun k ↦ by
    have hgt := hx_gt k
    rw [hgx_eq k, max_eq_left (EReal.coe_nonneg.2 (hr_pos k).le), ← EReal.coe_mul,
      EReal.coe_lt_coe_iff] at hgt
    exact hgt
  let lam : ℕ → ℝ := fun k ↦ d k / 2
  have hlam_pos : ∀ k : ℕ, 0 < lam k := fun k ↦ half_pos (hd_pos k)
  have hex_step : ∀ k : ℕ, ∃ (z ξ : EuclideanSpace ℝ (Fin n)),
      z ∈ Ω ∧ ‖z - x k‖ ≤ d k / 2 ∧
      ξ ∈ innerLimitingSubdiff (g + charIndicator Ω) z ∧ ‖ξ‖ ≤ 2 / α k := fun k ↦ by
    have hφx_eq : φ (x k) = (r k : EReal) := by
      change max (g (x k)) 0 + charIndicator Ω (x k) = (r k : EReal)
      rw [charIndicator_of_mem (hxΩ k), add_zero, hgx_eq k,
        max_eq_left (EReal.coe_nonneg.2 (hr_pos k).le)]
    have hu_le : φ (x k) ≤ sInf (Set.range φ) + (r k : EReal) := by
      rw [hφx_eq, hinf_φ, zero_add]
    obtain ⟨z, ξ, hφz_le, hzx, hξ_φ, hξ_norm⟩ :=
      exists_innerLimitingSubdiff_norm_le_of_ekeland_eb hφ_lsc hφ_bot ⟨0, hφ_nonneg⟩
        (hr_pos k) (hlam_pos k) hu_le (by rw [hφx_eq]; exact EReal.coe_ne_top _)
    have hφz_top : φ z ≠ ⊤ := ne_top_of_le_ne_top (by rw [hφx_eq]; exact EReal.coe_ne_top _) hφz_le
    have hzΩ : z ∈ Ω := by
      by_contra hnot
      have htop : φ z = ⊤ := by
        change gPos z + charIndicator Ω z = ⊤
        rw [charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hgPos_bot z)]
      exact hφz_top htop
    have hz_not_S : z ∉ S := fun hzS ↦ by
      obtain ⟨s, hsS, hdist_s⟩ := hS_cl.exists_infDist_eq_dist hS_ne (x k)
      have hds_le : dist (x k) s ≤ dist (x k) z :=
        hdist_s.symm.trans_le (Metric.infDist_le_dist_of_mem hzS)
      rw [dist_eq_norm] at hdist_s
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (x k) z] at hds_le
      dsimp [d, lam] at hzx
      linarith [hd_pos k]
    have hgz_pos : (0 : EReal) < g z := by
      by_contra hle
      push Not at hle
      exact hz_not_S ⟨hzΩ, hle⟩
    have hcongr : φ =ᶠ[𝓝 z] g + charIndicator Ω := by
      filter_upwards [hg z 0 hgz_pos] with w hw
      change max (g w) 0 + charIndicator Ω w = g w + charIndicator Ω w
      rw [max_eq_left hw.le]
    have hξ_sum : ξ ∈ innerLimitingSubdiff (g + charIndicator Ω) z := by
      rwa [← innerLimitingSubdiff_congr_nhds hcongr]
    have hdiv_le : r k / lam k ≤ 2 / α k := by
      dsimp [lam]
      have hdk : 0 < d k := hd_pos k
      have hαk : 0 < α k := hα_pos k
      have h1 : r k / (d k / 2) = 2 * r k / d k := by field_simp [hdk.ne']
      rw [h1, div_le_div_iff₀ hdk hαk]
      have h2 := hαr_lt_d k
      nlinarith
    exact ⟨z, ξ, hzΩ, hzx, hξ_sum, hξ_norm.trans hdiv_le⟩
  choose z ξ hzΩ hzx hξ_sum hξ_norm using hex_step
  have hd_upper : ∀ k : ℕ, d k ≤ ‖x k‖ + ‖s₀‖ := fun k ↦ by
    calc d k = Metric.infDist (x k) S := rfl
      _ ≤ dist (x k) s₀ := Metric.infDist_le_dist_of_mem hs₀S
      _ = ‖x k - s₀‖ := dist_eq_norm _ _
      _ ≤ ‖x k‖ + ‖s₀‖ := norm_sub_le _ _
  have hz_inf : Tendsto (fun k ↦ ‖z k‖) atTop atTop := by
    have hlow : ∀ k : ℕ, ((k : ℝ) + 1 - ‖s₀‖) / 2 ≤ ‖z k‖ := fun k ↦ by
      have htri : ‖x k‖ ≤ ‖z k‖ + ‖z k - x k‖ := by
        calc ‖x k‖ = ‖z k - (z k - x k)‖ := by congr 1; abel
          _ ≤ ‖z k‖ + ‖z k - x k‖ := norm_sub_le _ _
      have h1 : ‖z k - x k‖ ≤ d k / 2 := hzx k
      have h2 : d k ≤ ‖x k‖ + ‖s₀‖ := hd_upper k
      have h3 : (k : ℝ) + 1 < ‖x k‖ := hx_norm k
      linarith
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1 - ‖s₀‖) / 2) atTop atTop := by
      have hnum : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1 - ‖s₀‖) atTop atTop :=
        (tendsto_atTop_mono (fun k ↦ by linarith) tendsto_natCast_atTop_atTop).atTop_add
          tendsto_const_nhds
      simpa [div_eq_mul_inv] using hnum.atTop_mul_const (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))
    exact tendsto_atTop_mono hlow h1
  obtain ⟨u, φ_sub, hφ_sub, hu_sph, hz_dir⟩ := exists_dirTendstoAtInf_subseq_eb hz_inf
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
  have hu_cone : u ∈ asymptoticCone ℝ Ω :=
    (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm).2
      ⟨fun k ↦ z (φ_sub k), fun k ↦ hzΩ (φ_sub k), hz_dir.1, hz_dir.2⟩
  have hα_lim : Tendsto (fun k : ℕ ↦ 2 / α k) atTop (𝓝 0) := by
    simpa [α, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have hξ_lim : Tendsto (fun k ↦ ξ (φ_sub k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hξ_norm (φ_sub k))
        (hα_lim.comp hφ_sub.tendsto_atTop))
  have h0_sum : (0 : EuclideanSpace ℝ (Fin n)) ∈
      innerDirInfLimitingSubdiff (g + charIndicator Ω) u := by
    rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
    exact ⟨fun k ↦ z (φ_sub k), fun k ↦ ξ (φ_sub k), fun k ↦ hξ_sum (φ_sub k), hz_dir, hξ_lim⟩
  have hqual' : innerDirInfHorizonSubdiff g u ∩
      (-innerDirInfHorizonSubdiff (charIndicator Ω) u) ⊆ {0} := by
    rw [innerDirInfHorizonSubdiff_charIndicator_eq Ω u]
    exact (hqual u ⟨hu_cone, hu_sph⟩).subset
  have hsub := innerDirInfLimitingSubdiff_add_subset hg
    (isClosed_lowerSemicontinuous_charIndicator hΩ) hbot (charIndicator_ne_bot Ω) hu_norm hqual'
  rw [innerDirInfLimitingSubdiff_charIndicator_eq Ω u] at hsub
  exact hreg u ⟨hu_cone, hu_sph⟩ (hsub h0_sum)

end ErrorBoundDefinitionAndTheorem

/-! ### Example after Theorem 4.8 (lines 1026–1040) -/

section ExampleAfterTheorem48

/-- **Example after Theorem 4.8 (lines 1026–1040)**: on `ℝ¹`, let `Ω = [0, ∞)` and
`g(x) = x` if `x ≥ 0`, `e^x - 1` if `x < 0`. Then `S = {0}`, `Ω^∞ ∩ 𝕊 = {1}`,
`∂ g(∞; 1) = {1}`, `0 ∉ ∂ g(∞; 1) + N_Ω(∞; 1)`, and `S` has an error bound at infinity, whereas
`0 ∈ ∂ g(∞) + N_Ω(∞)` so non-directional criteria fail. -/
theorem example_after_theorem_3_2 :
    let R1 := EuclideanSpace ℝ (Fin 1)
    let u₁ : R1 := EuclideanSpace.single 0 (1 : ℝ)
    let Ω : Set R1 := {x : R1 | 0 ≤ x 0}
    let g : R1 → ℝ := fun x ↦ if 0 ≤ x 0 then x 0 else Real.exp (x 0) - 1
    {x ∈ Ω | (g x : EReal) ≤ 0} = {0} ∧
      asymptoticCone ℝ Ω ∩ Metric.sphere (0 : R1) 1 = {u₁} ∧
      innerDirInfLimitingSubdiff (fun x : R1 ↦ (g x : EReal)) u₁ = {u₁} ∧
      innerDirInfNormalCone Ω u₁ = {0} ∧
      (0 : R1) ∉ innerDirInfLimitingSubdiff (fun x : R1 ↦ (g x : EReal)) u₁ +
        innerDirInfNormalCone Ω u₁ ∧
      HasErrorBoundAtInf Ω {x ∈ Ω | (g x : EReal) ≤ 0} (fun x : R1 ↦ (g x : EReal)) ∧
      (0 : R1) ∈ limitingSubdiffAtInfinity (fun x : R1 ↦ (g x : EReal)) +
        normalConeAtInfinity Ω := by
  intro R1 u₁ Ω g
  have hu₁_zero : u₁ 0 = 1 := by simp [u₁]
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [hu₁_zero]
  have hS_eq : {x ∈ Ω | (g x : EReal) ≤ 0} = {0} := by
    ext x
    simp only [mem_ofPred_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxΩ, hgx⟩
      have hx0 : 0 ≤ x 0 := hxΩ
      dsimp [g] at hgx
      split_ifs at hgx with h
      · have h0 : x 0 = 0 := le_antisymm hgx hx0
        ext i; fin_cases i; exact h0
      · exact absurd hx0 h
    · rintro rfl
      refine ⟨by dsimp [Ω]; simp, by dsimp [g]; simp⟩
  have hu₁_cone : u₁ ∈ asymptoticCone ℝ Ω := by
    rw [mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu₁_norm]
    refine ⟨fun k ↦ ((k : ℝ) + 1) • u₁, fun k ↦ ?_, ?_, ?_⟩
    · change 0 ≤ ((k : ℝ) + 1) * u₁.ofLp 0; rw [hu₁_zero]; positivity
    · refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [norm_smul, Real.norm_of_nonneg hk.le, hu₁_norm, mul_one]; linarith
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [norm_smul, Real.norm_of_nonneg hk.le, hu₁_norm, mul_one, inv_smul_smul₀ hk.ne']
  have hcone_sph : asymptoticCone ℝ Ω ∩ Metric.sphere (0 : R1) 1 = {u₁} := by
    ext u
    simp only [mem_inter_iff, Metric.mem_sphere, dist_zero_right, mem_singleton_iff]
    constructor
    · rintro ⟨hu_cone, hu_norm⟩
      obtain ⟨x, hxΩ, _, hx_dir⟩ :=
        (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm).1 hu_cone
      have hu0_nn : 0 ≤ u 0 := by
        have hlim0 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 (u 0)) :=
          (((EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto u).comp hx_dir).congr fun _ ↦ rfl
        exact ge_of_tendsto' hlim0 fun k ↦ mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hxΩ k)
      have hsq : u 0 ^ 2 = 1 := by
        have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h1
        simpa [Real.norm_eq_abs] using h1
      have hu0 : u 0 = 1 := by
        rcases sq_eq_one_iff.1 hsq with h1 | hm1
        · exact h1
        · linarith
      ext i; fin_cases i; simp [hu0, hu₁_zero]
    · rintro rfl
      exact ⟨hu₁_cone, hu₁_norm⟩
  have hgrad_pos : ∀ z : R1, 0 < z 0 →
      innerFrechetSubdiff (fun w : R1 ↦ (g w : EReal)) z = {u₁} := fun z hz ↦ by
    have hcongr : (fun w : R1 ↦ (g w : EReal)) =ᶠ[𝓝 z] (fun w : R1 ↦ (w 0 : EReal)) := by
      have hopen : IsOpen {w : R1 | 0 < w 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous
      filter_upwards [hopen.mem_nhds hz] with w hw
      have hw' : 0 < w 0 := hw
      dsimp [g]; split_ifs with h
      · rfl
      · exact absurd hw'.le h
    have hd : HasFDerivAt (fun w : R1 ↦ w 0) (innerSL ℝ u₁) z := by
      refine (EuclideanSpace.proj (0 : Fin 1) : R1 →L[ℝ] ℝ).hasFDerivAt.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_one]
      simp [hu₁_zero]
    rw [innerFrechetSubdiff_congr_nhds hcongr]
    ext ξ
    rw [mem_innerFrechetSubdiff_iff, hd.frechetSubdiff_coe_eq_singleton,
      mem_singleton_iff, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have h0 := congrArg (· u₁) h
    rw [innerSL_apply_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_one] at h0
    simp only [hu₁_zero, one_mul, star_trivial] at h0
    ext i; fin_cases i; exact h0
  have hsub_u1 : innerDirInfLimitingSubdiff (fun x : R1 ↦ (g x : EReal)) u₁ = {u₁} := by
    rw [innerDirInfLimitingSubdiff_eq_limsup_frechet]
    ext ξ
    simp only [mem_singleton_iff]
    constructor
    · rintro ⟨x, ξs, hξs, hdir, hlim⟩
      have hdir0 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 1) := by
        have hc := ((EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto u₁).comp hdir.2
        change Tendsto (fun k ↦ ‖x k‖⁻¹ * (x k).ofLp 0) atTop (𝓝 (u₁.ofLp 0)) at hc
        rw [hu₁_zero] at hc
        exact hc
      have hev : ∀ᶠ k in atTop, ξs k = u₁ := by
        filter_upwards [hdir0.eventually (Ioi_mem_nhds zero_lt_one),
          hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk1 hk2
        have hx0_pos : 0 < x k 0 := (mul_pos_iff_of_pos_left (inv_pos.2 hk2)).1 hk1
        have hmem := hξs k
        rwa [hgrad_pos (x k) hx0_pos, mem_singleton_iff] at hmem
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    · rintro rfl
      refine ⟨fun k ↦ ((k : ℝ) + 1) • u₁, fun _ ↦ u₁, fun k ↦ ?_, ?_, tendsto_const_nhds⟩
      · have hx0 : 0 < (((k : ℝ) + 1) • u₁) 0 := by
          change 0 < ((k : ℝ) + 1) * u₁.ofLp 0; rw [hu₁_zero]; positivity
        rw [hgrad_pos _ hx0, mem_singleton_iff]
      · refine ⟨?_, ?_⟩
        · refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
          have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [norm_smul, Real.norm_of_nonneg hk.le, hu₁_norm, mul_one]; linarith
        · refine tendsto_const_nhds.congr fun k ↦ ?_
          have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [norm_smul, Real.norm_of_nonneg hk.le, hu₁_norm, mul_one, inv_smul_smul₀ hk.ne']
  have hnorm_u1 : innerDirInfNormalCone Ω u₁ = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      (zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu₁_norm hu₁_cone))
    rintro η ⟨x, d, hd, hx_dir, hd_lim⟩
    have hdir0 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 1) := by
      have hc := ((EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto u₁).comp hx_dir.2
      change Tendsto (fun k ↦ ‖x k‖⁻¹ * (x k).ofLp 0) atTop (𝓝 (u₁.ofLp 0)) at hc
      rw [hu₁_zero] at hc
      exact hc
    have hev0 : ∀ᶠ k in atTop, d k = 0 := by
      filter_upwards [hdir0.eventually (Ioi_mem_nhds zero_lt_one),
        hx_dir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk1 hk2
      have hx0_pos : 0 < x k 0 := (mul_pos_iff_of_pos_left (inv_pos.2 hk2)).1 hk1
      have hdk := hd k
      rw [mem_innerFrechetNormalCone_iff_exists_pos] at hdk
      obtain ⟨δ, hδ, hball⟩ := hdk.2 (1 : ℝ) zero_lt_one
      have hdk_le : |d k 0| ≤ ‖d k‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (d k) 0
      by_cases hdk0 : d k = 0
      · exact hdk0
      · exfalso
        have hnorm_pos : 0 < ‖d k‖ := norm_pos_iff.2 hdk0
        let s : ℝ := min (x k 0 / (2 * ‖d k‖)) (δ / (2 * ‖d k‖))
        have hs : 0 < s := by positivity
        have hy_mem : x k + s • d k ∈ Ω := by
          change 0 ≤ (x k).ofLp 0 + s * (d k).ofLp 0
          have h1 : s * |d k 0| ≤ x k 0 / 2 := by
            calc s * |d k 0| ≤ (x k 0 / (2 * ‖d k‖)) * ‖d k‖ :=
                  mul_le_mul (min_le_left _ _) hdk_le (abs_nonneg _) (by positivity)
              _ = x k 0 / 2 := by have := hnorm_pos.ne'; field_simp
          nlinarith [neg_abs_le (d k 0)]
        have hy_lt : ‖(x k + s • d k) - x k‖ < δ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
          calc s * ‖d k‖ ≤ (δ / (2 * ‖d k‖)) * ‖d k‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
            _ = δ / 2 := by have := hnorm_pos.ne'; field_simp
            _ < δ := half_lt_self hδ
        have hineq := hball (x k + s • d k) hy_mem hy_lt
        rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_smul, Real.norm_of_nonneg hs.le] at hineq
        have hsq : s * ‖d k‖ * ‖d k‖ ≤ s * ‖d k‖ * 1 := by linarith
        have hle1 : ‖d k‖ ≤ 1 := (mul_le_mul_iff_right₀ (by positivity)).1 hsq
        obtain ⟨δ', hδ', hball'⟩ := hdk.2 (‖d k‖ / 2) (half_pos hnorm_pos)
        let s' : ℝ := min (x k 0 / (2 * ‖d k‖)) (δ' / (2 * ‖d k‖))
        have hs' : 0 < s' := by positivity
        have hy_mem' : x k + s' • d k ∈ Ω := by
          change 0 ≤ (x k).ofLp 0 + s' * (d k).ofLp 0
          have h1 : s' * |d k 0| ≤ x k 0 / 2 := by
            calc s' * |d k 0| ≤ (x k 0 / (2 * ‖d k‖)) * ‖d k‖ :=
                  mul_le_mul (min_le_left _ _) hdk_le (abs_nonneg _) (by positivity)
              _ = x k 0 / 2 := by have := hnorm_pos.ne'; field_simp
          nlinarith [neg_abs_le (d k 0)]
        have hy_lt' : ‖(x k + s' • d k) - x k‖ < δ' := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs'.le]
          calc s' * ‖d k‖ ≤ (δ' / (2 * ‖d k‖)) * ‖d k‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
            _ = δ' / 2 := by have := hnorm_pos.ne'; field_simp
            _ < δ' := half_lt_self hδ'
        have hineq' := hball' (x k + s' • d k) hy_mem' hy_lt'
        rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_smul, Real.norm_of_nonneg hs'.le] at hineq'
        have hsq' : s' * ‖d k‖ * ‖d k‖ ≤ s' * ‖d k‖ * (‖d k‖ / 2) := by linarith
        have hle2 : ‖d k‖ ≤ ‖d k‖ / 2 := (mul_le_mul_iff_right₀ (by positivity)).1 hsq'
        linarith
    exact mem_singleton_iff.2
      (tendsto_nhds_unique hd_lim (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)))
  have hnot_mem : (0 : R1) ∉ innerDirInfLimitingSubdiff (fun x : R1 ↦ (g x : EReal)) u₁ +
      innerDirInfNormalCone Ω u₁ := by
    rw [hsub_u1, hnorm_u1]
    simp only [singleton_add, image_singleton, add_zero, mem_singleton_iff]
    intro h0
    have := congrArg (fun x : R1 ↦ x 0) h0
    simp [hu₁_zero] at this
  have heb : HasErrorBoundAtInf Ω {x ∈ Ω | (g x : EReal) ≤ 0} (fun x : R1 ↦ (g x : EReal)) := by
    rw [hasErrorBoundAtInf_coe_iff]
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x hx ↦ ?_⟩
    have hx0 : 0 ≤ x 0 := hx.1
    rw [hS_eq, Metric.infDist_singleton, dist_zero_right]
    have hnorm_eq : ‖x‖ = x 0 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hx0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, abs_of_nonneg hx0]
    have hgx_eq : g x = x 0 := by
      dsimp [g]; split_ifs with h
      · rfl
      · exact absurd hx0 h
    rw [hnorm_eq, hgx_eq, max_eq_left hx0, one_mul]
  have h0_inf_g : (0 : R1) ∈ limitingSubdiffAtInfinity (fun x : R1 ↦ (g x : EReal)) := by
    rw [mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff]
    let y : ℕ → R1 := fun k ↦ (-((k : ℝ) + 1)) • u₁
    let ξs : ℕ → R1 := fun k ↦ (Real.exp (-((k : ℝ) + 1))) • u₁
    have hy_inf : Tendsto (fun k ↦ ‖y k‖) atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hk, hu₁_norm, mul_one]
      linarith
    have hξ_lim : Tendsto ξs atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp (-((k : ℝ) + 1))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_atTop_mono (fun k : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop))
      simpa [ξs] using hexp0.smul_const u₁
    refine ⟨y, ξs, fun k ↦ ?_, hy_inf, hξ_lim⟩
    have hy0 : y k 0 < 0 := by
      change (-((k : ℝ) + 1)) * u₁.ofLp 0 < 0; rw [hu₁_zero]; linarith
    have hcongr : (fun w : R1 ↦ (g w : EReal)) =ᶠ[𝓝 (y k)]
        (fun w : R1 ↦ ((Real.exp (w 0) - 1 : ℝ) : EReal)) := by
      have hopen : IsOpen {w : R1 | w 0 < 0} :=
        isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const
      filter_upwards [hopen.mem_nhds hy0] with w hw
      have hw' : w 0 < 0 := hw
      dsimp [g]; split_ifs with h
      · exact absurd hw' (not_lt.2 h)
      · rfl
    have hd : HasFDerivAt (fun w : R1 ↦ Real.exp (w 0) - 1) (innerSL ℝ (ξs k)) (y k) := by
      have h1 := ((Real.hasDerivAt_exp (y k 0)).hasFDerivAt.comp (y k)
        (EuclideanSpace.proj (0 : Fin 1) : R1 →L[ℝ] ℝ).hasFDerivAt).sub_const (1 : ℝ)
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_one]
      change (EuclideanSpace.proj (0 : Fin 1)) v * Real.exp ((-((k : ℝ) + 1)) * u₁.ofLp 0) =
        v.ofLp 0 * (Real.exp (-((k : ℝ) + 1)) * u₁.ofLp 0)
      simp [hu₁_zero]
    rw [innerFrechetSubdiff_congr_nhds hcongr, mem_innerFrechetSubdiff_iff,
      hd.frechetSubdiff_coe_eq_singleton, mem_singleton_iff]
  have h0_inf_norm : (0 : R1) ∈ normalConeAtInfinity Ω := by
    rw [normalConeAtInfinity_eq_iUnion_innerDirInfNormalCone]
    exact mem_iUnion₂.2 ⟨u₁, ⟨hu₁_cone, by simp [hu₁_norm]⟩,
      zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu₁_norm hu₁_cone⟩
  exact ⟨hS_eq, hcone_sph, hsub_u1, hnorm_u1, hnot_mem, heb,
    ⟨0, h0_inf_g, 0, h0_inf_norm, add_zero 0⟩⟩

end ExampleAfterTheorem48

/-! ### Corollary 4.10 (`\label{equa-21}`): Error Bound at Infinity for Inequality Systems -/

section Corollary410

variable {n : ℕ}

private lemma finset_sup'_cons_eq {ι : Type*} {a : ι} {s : Finset ι} (ha : a ∉ s)
    (hs : s.Nonempty) (f : ι → ℝ) :
    (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) f = f a ⊔ s.sup' hs f := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro i hi
    rcases Finset.mem_cons.1 hi with rfl | his
    · exact le_sup_left
    · exact le_sup_of_le_right (Finset.le_sup' f his)
  · exact sup_le (Finset.le_sup' f (Finset.mem_cons_self a s))
      (Finset.sup'_le hs _ fun i his ↦ Finset.le_sup' f (Finset.mem_cons_of_mem his))

private lemma lowerSemicontinuous_finset_sup' {ι : Type*} {H : Type*} [TopologicalSpace H]
    (J : Finset ι) (hJ : J.Nonempty) {g : ι → H → ℝ}
    (hg : ∀ i ∈ J, LowerSemicontinuous (g i)) :
    LowerSemicontinuous (fun x ↦ J.sup' hJ (fun i ↦ g i x)) := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hg a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i ↦ g i x)) =
        fun x ↦ g a x ⊔ s.sup' hs (fun i ↦ g i x) :=
      funext fun x ↦ finset_sup'_cons_eq ha hs (fun i ↦ g i x)
    rw [hfun]
    exact (hg a (Finset.mem_cons_self a s)).sup
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma zero_mem_innerDirInfHorizonSubdiff_coe
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LowerSemicontinuous g)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ innerDirInfHorizonSubdiff (fun x ↦ (g x : EReal)) u := by
  have hf : LowerSemicontinuous (fun x ↦ (g x : EReal)) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hg EReal.coe_strictMono.monotone
  have hbot : ∀ x, (g x : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hu_dom : u ∈ asymptoticCone ℝ {x | (g x : EReal) ≠ ⊤} :=
    (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu).2
      ⟨fun k ↦ ((k : ℝ) + 1) • u, fun _ ↦ EReal.coe_ne_top _,
        (tendsto_atTop_mono
          (fun k : ℕ ↦ (le_add_of_nonneg_right zero_le_one : (k : ℝ) ≤ (k : ℝ) + 1))
          tendsto_natCast_atTop_atTop).congr fun k ↦ by
          have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [norm_smul, Real.norm_of_nonneg hk.le, hu, mul_one],
        tendsto_const_nhds.congr fun k ↦ by
          have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [norm_smul, Real.norm_of_nonneg hk.le, hu, mul_one, inv_smul_smul₀ hk.ne']⟩
  have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases nonempty_innerDirInfLimitingSubdiff_union_innerDirInfHorizonSubdiff hf hbot hu hu_dom with
    ⟨ξ, hξ | ⟨hξ, _⟩⟩
  · rw [innerDirInfLimitingSubdiff_eq_limsup_limiting] at hξ
    obtain ⟨x, ξs, hξs, hx_dir, hlim⟩ := hξ
    rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hf hbot]
    exact ⟨x, ξs, fun k ↦ (1 : ℝ) / ((k : ℝ) + 1), fun _ ↦ by positivity,
      hinv, hξs, hx_dir, by simpa [zero_smul] using hinv.smul hlim⟩
  · simpa [zero_smul] using smul_mem_innerDirInfHorizonSubdiff (le_refl (0 : ℝ)) hξ

private lemma innerDirInfHorizonSubdiff_finset_sup'_subset
    {ι : Type*} (I : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i ∈ I, LowerSemicontinuous (g i))
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hqual : ∀ (ξ : ι → EuclideanSpace ℝ (Fin n)),
      (∀ i ∈ I, ξ i ∈ innerDirInfHorizonSubdiff (fun x ↦ (g i x : EReal)) u) →
      ∑ i ∈ I, ξ i = 0 → ∀ i ∈ I, ξ i = 0) :
    ∀ (J : Finset ι) (hJ : J.Nonempty), J ⊆ I →
      innerDirInfHorizonSubdiff (fun x ↦ ((J.sup' hJ (fun i ↦ g i x) : ℝ) : EReal)) u ⊆
        {w : EuclideanSpace ℝ (Fin n) | ∃ ξ : ι → EuclideanSpace ℝ (Fin n),
          (∀ i ∈ J, ξ i ∈ innerDirInfHorizonSubdiff (fun x ↦ (g i x : EReal)) u) ∧
          ∑ i ∈ J, ξ i = w} := by
  classical
  intro J hJ hJI
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro w hw
    have hw' : w ∈ innerDirInfHorizonSubdiff (fun x ↦ (g a x : EReal)) u := by simpa using hw
    refine ⟨fun i ↦ if i = a then w else 0, fun i hi ↦ ?_, by simp⟩
    rw [Finset.mem_singleton] at hi; simpa [hi] using hw'
  | cons a s ha hs ih =>
    have haI : a ∈ I := hJI (Finset.mem_cons_self a s)
    have hsI : s ⊆ I := fun i hi ↦ hJI (Finset.mem_cons_of_mem hi)
    have ih_s := ih hsI
    let f₁ : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ (g a x : EReal)
    let f₂ : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ ((s.sup' hs (fun i ↦ g i x) : ℝ) : EReal)
    have hf₁ : LowerSemicontinuous f₁ :=
      continuous_coe_real_ereal.comp_lowerSemicontinuous (hg a haI) EReal.coe_strictMono.monotone
    have hf₂ : LowerSemicontinuous f₂ :=
      continuous_coe_real_ereal.comp_lowerSemicontinuous
        (lowerSemicontinuous_finset_sup' s hs fun i hi ↦ hg i (hsI hi))
        EReal.coe_strictMono.monotone
    have hqual_pair : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) ⊆ {0} := by
      rintro w ⟨hw₁, hw₂⟩
      rw [Set.mem_neg] at hw₂
      obtain ⟨ξs, hξs, hsum_s⟩ := ih_s hw₂
      let ξ : ι → EuclideanSpace ℝ (Fin n) :=
        fun i ↦ if i = a then w else if i ∈ s then ξs i else 0
      have hξ_mem : ∀ i ∈ I, ξ i ∈ innerDirInfHorizonSubdiff (fun x ↦ (g i x : EReal)) u := by
        intro i hiI
        by_cases hia : i = a
        · subst hia; simpa [ξ, f₁] using hw₁
        · by_cases his : i ∈ s
          · simpa [ξ, hia, his] using hξs i his
          · simp only [ξ, hia, his, ↓reduceIte]
            exact zero_mem_innerDirInfHorizonSubdiff_coe (hg i hiI) hu
      have hsum0 : ∑ j ∈ I, ξ j = 0 := by
        have hrest : ∀ j ∈ I, j ∉ Finset.cons a s ha → ξ j = 0 := fun j _ hnot ↦ by
          rw [Finset.mem_cons, not_or] at hnot
          simp [ξ, hnot.1, hnot.2]
        rw [← Finset.sum_subset hJI hrest, Finset.sum_cons]
        have hsum_eq : ∑ j ∈ s, ξ j = ∑ j ∈ s, ξs j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [ξ, hja, hj]
        simp only [ξ, ↓reduceIte, hsum_eq, hsum_s, add_neg_cancel]
      exact mem_singleton_iff.2 (hqual ξ hξ_mem hsum0 a haI ▸ by simp [ξ])
    intro w hw
    have hmax_eq : (fun x ↦ (((Finset.cons a s ha).sup' (Finset.cons_nonempty ha)
        (fun i ↦ g i x) : ℝ) : EReal)) = fun x ↦ max (f₁ x) (f₂ x) := by
      ext x; dsimp [f₁, f₂]; rw [finset_sup'_cons_eq ha hs, ← coe_max_ereal]
    rw [hmax_eq] at hw
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := innerDirInfHorizonSubdiff_max_subset
      hf₁ hf₂ (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) u hqual_pair hw
    obtain ⟨ξs, hξs, hsum_s⟩ := ih_s hv₂
    refine ⟨fun i ↦ if i = a then v₁ else ξs i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_cons.1 hi with rfl | his
      · simpa [f₁] using hv₁
      · have hia : i ≠ a := fun h ↦ ha (h ▸ his)
        simpa [hia] using hξs i his
    · rw [Finset.sum_cons]
      have hsum_eq : ∑ j ∈ s, (if j = a then v₁ else ξs j) = ∑ j ∈ s, ξs j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
        simp [hja]
      simp [hsum_eq, hsum_s]

private lemma innerDirInfLimitingSubdiff_finset_sup'_subset
    {ι : Type*} (I : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i ∈ I, LowerSemicontinuous (g i))
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hqual : ∀ (ξ : ι → EuclideanSpace ℝ (Fin n)),
      (∀ i ∈ I, ξ i ∈ innerDirInfHorizonSubdiff (fun x ↦ (g i x : EReal)) u) →
      ∑ i ∈ I, ξ i = 0 → ∀ i ∈ I, ξ i = 0) :
    ∀ (J : Finset ι) (hJ : J.Nonempty), J ⊆ I →
      innerDirInfLimitingSubdiff (fun x ↦ ((J.sup' hJ (fun i ↦ g i x) : ℝ) : EReal)) u ⊆
        {w : EuclideanSpace ℝ (Fin n) |
          ∃ (lam : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin n)),
            (∀ i ∈ J, 0 ≤ lam i) ∧ ∑ i ∈ J, lam i = 1 ∧
            (∀ i ∈ J,
              if 0 < lam i then v i ∈ lam i • innerDirInfLimitingSubdiff (fun x ↦ (g i x : EReal)) u
              else v i ∈ innerDirInfHorizonSubdiff (fun x ↦ (g i x : EReal)) u) ∧
            ∑ i ∈ J, v i = w} := by
  classical
  intro J hJ hJI
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro w hw
    have hw' : w ∈ innerDirInfLimitingSubdiff (fun x ↦ (g a x : EReal)) u := by simpa using hw
    refine ⟨fun i ↦ if i = a then 1 else 0, fun i ↦ if i = a then w else 0,
      fun i hi ↦ by rw [Finset.mem_singleton] at hi; simp [hi], by simp,
      fun i hi ↦ ?_, by simp⟩
    rw [Finset.mem_singleton] at hi; subst hi
    simp [hw']
  | cons a s ha hs ih =>
    have haI : a ∈ I := hJI (Finset.mem_cons_self a s)
    have hsI : s ⊆ I := fun i hi ↦ hJI (Finset.mem_cons_of_mem hi)
    have ih_s := ih hsI
    let f₁ : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ (g a x : EReal)
    let f₂ : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ ((s.sup' hs (fun i ↦ g i x) : ℝ) : EReal)
    have hf₁ : LowerSemicontinuous f₁ :=
      continuous_coe_real_ereal.comp_lowerSemicontinuous (hg a haI) EReal.coe_strictMono.monotone
    have hf₂ : LowerSemicontinuous f₂ :=
      continuous_coe_real_ereal.comp_lowerSemicontinuous
        (lowerSemicontinuous_finset_sup' s hs fun i hi ↦ hg i (hsI hi))
        EReal.coe_strictMono.monotone
    have hqual_pair : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) ⊆ {0} := by
      rintro w ⟨hw₁, hw₂⟩
      rw [Set.mem_neg] at hw₂
      obtain ⟨ξs, hξs, hsum_s⟩ :=
        innerDirInfHorizonSubdiff_finset_sup'_subset I hg hu hqual s hs hsI hw₂
      let ξ : ι → EuclideanSpace ℝ (Fin n) :=
        fun i ↦ if i = a then w else if i ∈ s then ξs i else 0
      have hξ_mem : ∀ i ∈ I, ξ i ∈ innerDirInfHorizonSubdiff (fun x ↦ (g i x : EReal)) u := by
        intro i hiI
        by_cases hia : i = a
        · subst hia; simpa [ξ, f₁] using hw₁
        · by_cases his : i ∈ s
          · simpa [ξ, hia, his] using hξs i his
          · simp only [ξ, hia, his, ↓reduceIte]
            exact zero_mem_innerDirInfHorizonSubdiff_coe (hg i hiI) hu
      have hsum0 : ∑ j ∈ I, ξ j = 0 := by
        have hrest : ∀ j ∈ I, j ∉ Finset.cons a s ha → ξ j = 0 := fun j _ hnot ↦ by
          rw [Finset.mem_cons, not_or] at hnot
          simp [ξ, hnot.1, hnot.2]
        rw [← Finset.sum_subset hJI hrest, Finset.sum_cons]
        have hsum_eq : ∑ j ∈ s, ξ j = ∑ j ∈ s, ξs j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [ξ, hja, hj]
        simp only [ξ, ↓reduceIte, hsum_eq, hsum_s, add_neg_cancel]
      exact mem_singleton_iff.2 (hqual ξ hξ_mem hsum0 a haI ▸ by simp [ξ])
    intro w hw
    have hmax_eq : (fun x ↦ (((Finset.cons a s ha).sup' (Finset.cons_nonempty ha)
        (fun i ↦ g i x) : ℝ) : EReal)) = fun x ↦ max (f₁ x) (f₂ x) := by
      ext x; dsimp [f₁, f₂]; rw [finset_sup'_cons_eq ha hs, ← coe_max_ereal]
    rw [hmax_eq] at hw
    obtain ⟨lam₁, lam₂, v₁, v₂, hlam₁, hlam₂, hlam_sum, hv₁, hv₂, rfl⟩ :=
      innerDirInfLimitingSubdiff_max_subset
        hf₁ hf₂ (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) u hqual_pair hw
    rcases eq_or_lt_of_le hlam₂ with rfl | hlam₂_pos
    · simp only [lt_self_iff_false, ↓reduceIte] at hv₂
      obtain ⟨ξs, hξs, hsum_s⟩ :=
        innerDirInfHorizonSubdiff_finset_sup'_subset I hg hu hqual s hs hsI hv₂
      refine ⟨fun i ↦ if i = a then lam₁ else 0, fun i ↦ if i = a then v₁ else ξs i,
        fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_cons.1 hi with rfl | his
        · simp [hlam₁]
        · have hia : i ≠ a := fun h ↦ ha (h ▸ his)
          simp [hia]
      · rw [Finset.sum_cons]
        have hsum0 : ∑ j ∈ s, (if j = a then lam₁ else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by have hja : j ≠ a := fun h ↦ ha (h ▸ hj); simp [hja]
        simp [hsum0, hlam_sum]
      · rcases Finset.mem_cons.1 hi with rfl | his
        · simpa [f₁] using hv₁
        · have hia : i ≠ a := fun h ↦ ha (h ▸ his)
          simp only [hia, ↓reduceIte, lt_self_iff_false]
          exact hξs i his
      · rw [Finset.sum_cons]
        have hsum_eq : ∑ j ∈ s, (if j = a then v₁ else ξs j) = ∑ j ∈ s, ξs j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [hja]
        simp [hsum_eq, hsum_s]
    · simp only [hlam₂_pos, ↓reduceIte, Set.mem_smul_set] at hv₂
      obtain ⟨w₂, hw₂, rfl⟩ := hv₂
      obtain ⟨lams, vs, hlams_nn, hlams_sum, hvs, hsum_vs⟩ := ih_s hw₂
      refine ⟨fun i ↦ if i = a then lam₁ else lam₂ * lams i,
        fun i ↦ if i = a then v₁ else lam₂ • vs i,
        fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_cons.1 hi with rfl | his
        · simp [hlam₁]
        · have hia : i ≠ a := fun h ↦ ha (h ▸ his)
          simp only [hia, ↓reduceIte]
          exact mul_nonneg hlam₂ (hlams_nn i his)
      · rw [Finset.sum_cons]
        have hsum_eq : ∑ j ∈ s, (if j = a then lam₁ else lam₂ * lams j) =
            lam₂ * ∑ j ∈ s, lams j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [hja]
        simp [hsum_eq, hlams_sum, hlam_sum]
      · rcases Finset.mem_cons.1 hi with rfl | his
        · simpa [f₁] using hv₁
        · have hia : i ≠ a := fun h ↦ ha (h ▸ his)
          simp only [hia, ↓reduceIte]
          split_ifs with hpos
          · have hlams_pos : 0 < lams i := (mul_pos_iff_of_pos_left hlam₂_pos).1 hpos
            have hvsi := hvs i his
            simp only [hlams_pos, ↓reduceIte, Set.mem_smul_set] at hvsi
            obtain ⟨z, hz, hz_eq⟩ := hvsi
            exact ⟨z, hz, by change (lam₂ * lams i) • z = lam₂ • vs i; rw [mul_smul, hz_eq]⟩
          · have hlams0 : lams i = 0 := by
              by_contra hne
              exact hpos (mul_pos hlam₂_pos (lt_of_le_of_ne (hlams_nn i his) (Ne.symm hne)))
            have hvsi := hvs i his
            simp only [hlams0, lt_self_iff_false, ↓reduceIte] at hvsi
            exact smul_mem_innerDirInfHorizonSubdiff hlam₂ hvsi
      · rw [Finset.sum_cons]
        have hsum_eq : ∑ j ∈ s, (if j = a then v₁ else lam₂ • vs j) =
            lam₂ • ∑ j ∈ s, vs j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [hja]
        simp [hsum_eq, hsum_vs]

/-- **Corollary 4.10 (`\label{equa-21}`, lines 1045–1062)**: error bound at infinity for finite
inequality systems `S := {x ∈ Ω | ∀ i ∈ I, g_i(x) ≤ 0}` with real-valued l.s.c. functions `g_i`
on a nonempty closed subset `Ω ⊆ ℝ^n`. Under the directional asymptotic constraint qualification
and regularity conditions for `u ∈ Ω^∞ ∩ 𝕊`, there exist `α > 0` and `R > 0` such that
`dist(x, S) ≤ α · ∑_{i ∈ I} [g_i(x)]_+` for all `x ∈ Ω \ closedBall 0 R`. -/
theorem errorBoundAtInf_finset_ineq {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i ∈ I, LowerSemicontinuous (g i))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω)
    (hS_ne : {x ∈ Ω | ∀ i ∈ I, g i x ≤ 0}.Nonempty)
    (hqual : ∀ u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1,
      ∀ (ξ : ι → EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin n)),
        (∀ i ∈ I, ξ i ∈ innerDirInfHorizonSubdiff (fun x ↦ (g i x : EReal)) u) →
        η ∈ innerDirInfNormalCone Ω u →
        ∑ i ∈ I, ξ i + η = 0 →
        (∀ i ∈ I, ξ i = 0) ∧ η = 0)
    (hreg : ∀ u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1,
      ∀ (lam : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin n)),
        (∀ i ∈ I, 0 ≤ lam i) → ∑ i ∈ I, lam i = 1 →
        (∀ i ∈ I,
          if 0 < lam i then v i ∈ lam i • innerDirInfLimitingSubdiff (fun x ↦ (g i x : EReal)) u
          else v i ∈ innerDirInfHorizonSubdiff (fun x ↦ (g i x : EReal)) u) →
        η ∈ innerDirInfNormalCone Ω u →
        ∑ i ∈ I, v i + η ≠ 0) :
    let S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | ∀ i ∈ I, g i x ≤ 0}
    ∃ α > (0 : ℝ), ∃ R > (0 : ℝ),
      ∀ x ∈ Ω \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        Metric.infDist x S ≤ α * ∑ i ∈ I, max (g i x) 0 := by
  classical
  intro S
  let gMax : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ I.sup' hI (fun i ↦ g i x)
  have hgMax_lsc : LowerSemicontinuous gMax := lowerSemicontinuous_finset_sup' I hI hg
  have hS_eq : S = {x ∈ Ω | (fun x ↦ (gMax x : EReal)) x ≤ 0} := by
    ext x
    simp only [S, gMax, mem_ofPred_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff, Finset.sup'_le_iff]
  have hqual_max : ∀ u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1,
      innerDirInfHorizonSubdiff (fun x ↦ (gMax x : EReal)) u ∩
        (-innerDirInfNormalCone Ω u) = {0} := by
    intro u hu
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu.2
    have hqual_I : ∀ (ξ : ι → EuclideanSpace ℝ (Fin n)),
        (∀ i ∈ I, ξ i ∈ innerDirInfHorizonSubdiff (fun x ↦ (g i x : EReal)) u) →
        ∑ i ∈ I, ξ i = 0 → ∀ i ∈ I, ξ i = 0 := fun ξ hξ hsum ↦
      (hqual u hu ξ 0 hξ
        (zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu_norm hu.1)
        (by simpa using hsum)).1
    refine Subset.antisymm (fun w ⟨hw1, hw2⟩ ↦ ?_) (singleton_subset_iff.2 ⟨?_, ?_⟩)
    · obtain ⟨ξ, hξ, hsum_w⟩ :=
        innerDirInfHorizonSubdiff_finset_sup'_subset I hg hu_norm hqual_I I hI Subset.rfl hw1
      have hsum0 : ∑ i ∈ I, ξ i + (-w) = 0 := by rw [hsum_w, add_neg_cancel]
      have h0 := (hqual u hu ξ (-w) hξ hw2 hsum0).2
      rw [neg_eq_zero] at h0
      exact mem_singleton_iff.2 h0
    · exact zero_mem_innerDirInfHorizonSubdiff_coe hgMax_lsc hu_norm
    · rw [Set.mem_neg, neg_zero]
      exact zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu_norm hu.1
  have hreg_max : ∀ u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1,
      (0 : EuclideanSpace ℝ (Fin n)) ∉
        innerDirInfLimitingSubdiff (fun x ↦ (gMax x : EReal)) u + innerDirInfNormalCone Ω u := by
    rintro u hu ⟨w, hw, η, hη, hwη⟩
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu.2
    have hqual_I : ∀ (ξ : ι → EuclideanSpace ℝ (Fin n)),
        (∀ i ∈ I, ξ i ∈ innerDirInfHorizonSubdiff (fun x ↦ (g i x : EReal)) u) →
        ∑ i ∈ I, ξ i = 0 → ∀ i ∈ I, ξ i = 0 := fun ξ hξ hsum ↦
      (hqual u hu ξ 0 hξ
        (zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu_norm hu.1)
        (by simpa using hsum)).1
    obtain ⟨lam, v, hlam_nn, hlam_sum, hv, hsum_w⟩ :=
      innerDirInfLimitingSubdiff_finset_sup'_subset I hg hu_norm hqual_I I hI Subset.rfl hw
    exact hreg u hu lam v η hlam_nn hlam_sum hv hη (by simpa [hsum_w] using hwη)
  have heb := theorem_3_2 (g := fun x ↦ (gMax x : EReal))
    (continuous_coe_real_ereal.comp_lowerSemicontinuous hgMax_lsc EReal.coe_strictMono.monotone)
    (fun _ ↦ EReal.coe_ne_bot _) hΩ (hS_eq ▸ hS_ne) hqual_max hreg_max
  rw [hasErrorBoundAtInf_coe_iff] at heb
  obtain ⟨α, hα, R, hR, hbound⟩ := heb
  refine ⟨α, hα, R, hR, fun x hx ↦ ?_⟩
  have h1 : Metric.infDist x S ≤ α * max (gMax x) 0 := by
    simpa [hS_eq] using hbound x hx
  have h2 : max (gMax x) 0 ≤ ∑ i ∈ I, max (g i x) 0 := by
    by_cases hle : gMax x ≤ 0
    · rw [max_eq_right hle]
      exact Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    · push Not at hle
      obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hI (fun i ↦ g i x)
      have hmax_eq : max (gMax x) 0 = max (g i₀ x) 0 := by
        dsimp [gMax]; rw [← hi₀_eq]
      rw [hmax_eq]
      exact Finset.single_le_sum (fun i _ ↦ le_max_right (g i x) 0) hi₀
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hα.le)

end Corollary410

end Papers.arxiv_2510_09179
