module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Laville, Théo Bertrand, "Dynamic
   off-the-grid untangling of curves by Riemannian metric", arXiv:2507.10359,
   https://arxiv.org/abs/2507.10359. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Papers.arxiv_2507_10359.Defs
public import Papers.arxiv_2507_10359.MetricDerivAndExtremal

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.MeasureTheory.Function.CurveAction.Basic
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Representer Theorem and Solutions of Balanced Recovery (`arXiv:2507.10359`)

Formalization of Section 2 of Bertrand and Laville, *Dynamic off-the-grid untangling of curves by
Riemannian metric* (`arXiv:2507.10359`), using only standard Lean axioms:

* `representer_theorem`: finite-dimensional Representer Theorem (`th:rpz`) for a seminorm with
  compact unit ball in a locally convex T2 real TVS.
* `cone_representer_theorem`: positive-cone Representer Theorem on `FiniteMeasure Γ`.
* `isCompact_unitWeightBall_actionWeight`: compactness of `unitWeightBall (actionWeight α β)` via
  Arzelà–Ascoli and Prokhorov's theorem.
* `exists_minimizer_dynamicEnergy` and `solutions_of_balanced_recovery`: existence of a sparse
  global minimizer supported on at most `m * finrank ℝ H` curves in `AC^2([0, 1], X)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2507_10359

/-! ### Finite-dimensional convex geometry helpers -/

/-- A point `z ∈ K` outside the intrinsic interior of a compact convex set `K` in a
finite-dimensional real normed space lies in a compact convex extreme face `F₀ ⊆ K` of strictly
smaller affine dimension. -/
private theorem exists_proper_extreme_face
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {K : Set H} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {z : H} (hz : z ∈ K) (hz_ni : z ∉ intrinsicInterior ℝ K) :
    ∃ F₀ : Set H, IsCompact F₀ ∧ Convex ℝ F₀ ∧ IsExtreme ℝ K F₀ ∧ z ∈ F₀ ∧
      vectorSpan ℝ F₀ < vectorSpan ℝ K := by
  obtain ⟨c, hc⟩ := Set.Nonempty.intrinsicInterior hK_conv ⟨z, hz⟩
  have hcK : c ∈ K := intrinsicInterior_subset hc
  let V := (affineSpan ℝ K).direction
  let C : Set V := {v : V | c + (v : H) ∈ K}
  have hC_conv : Convex ℝ C := TauCeti.convex_setOf_add_mem hK_conv
  have hC_closed : IsClosed C := TauCeti.isClosed_setOf_add_mem hK_comp.isClosed
  have h0_int : (0 : V) ∈ interior C :=
    mem_interior_iff_mem_nhds.mpr (TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hc)
  let v₀ : V := ⟨z - c,
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hz) (subset_affineSpan ℝ K hcK)⟩
  have hv₀_nint : v₀ ∉ interior C := fun hv₀_int ↦ by
    have hcl : intrinsicClosure ℝ K = K :=
      IsClosed.intrinsicClosure (hK_comp.isClosed.preimage continuous_subtype_val)
    have hfr : c + (v₀ : H) ∈ intrinsicFrontier ℝ K := by
      have h1 : z ∈ intrinsicClosure ℝ K \ intrinsicInterior ℝ K := ⟨hcl.symm ▸ hz, hz_ni⟩
      rw [intrinsicClosure_sdiff_intrinsicInterior] at h1
      simpa only [v₀, add_sub_cancel] using h1
    exact ((TauCeti.add_mem_intrinsicFrontier_iff v₀).mp hfr).2 hv₀_int
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hC_conv.interior isOpen_interior hv₀_nint
  obtain ⟨ψ, hψ_ext⟩ := LinearMap.exists_extend (p := V) φ.toLinearMap
  let ℓ : StrongDual ℝ H := ψ.toContinuousLinearMap
  have hℓ_eq : ∀ v : V, ℓ (v : H) = φ v := fun v ↦ DFunLike.congr_fun hψ_ext v
  have hcl_int : closure (interior C) = C := by
    rw [hC_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_int⟩, hC_closed.closure_eq]
  have hφ_le : ∀ v ∈ C, φ v ≤ φ v₀ := fun v hv ↦
    (isClosed_le φ.continuous continuous_const).closure_subset_iff.mpr
      (fun w hw ↦ (hφ w hw).le) (hcl_int.symm ▸ hv)
  have hℓ_le : ∀ y ∈ K, ℓ y ≤ ℓ z := fun y hy ↦ by
    let v : V := ⟨y - c,
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hy) (subset_affineSpan ℝ K hcK)⟩
    have h1 : ℓ (v : H) ≤ ℓ (v₀ : H) := by
      rw [hℓ_eq v, hℓ_eq v₀]
      exact hφ_le v (by change c + (y - c) ∈ K; rwa [add_sub_cancel])
    change ℓ (y - c) ≤ ℓ (z - c) at h1; rw [map_sub, map_sub] at h1; linarith
  have hℓ_lt : ℓ c < ℓ z := by
    have hlt : ℓ ((0 : V) : H) < ℓ (v₀ : H) := by rw [hℓ_eq 0, hℓ_eq v₀]; exact hφ 0 h0_int
    change ℓ 0 < ℓ (z - c) at hlt; rw [map_zero, map_sub] at hlt; linarith
  refine ⟨{y ∈ K | ℓ y = ℓ z}, hK_comp.inter_right (isClosed_singleton.preimage ℓ.continuous),
    fun a ha b hb u v hu hv huv ↦ ⟨hK_conv ha.1 hb.1 hu hv huv, by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha.2, hb.2, ← add_mul, huv,
        one_mul]⟩,
    ⟨fun _ hy ↦ hy.1, ?_⟩, ⟨hz, rfl⟩, ?_⟩
  · intro x hx y hy w ⟨_, hw_eq⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have hℓw : a * ℓ x + b * ℓ y = ℓ z := by
      rw [← hw_eq, ← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h2 : b * ℓ y ≤ b * ℓ z := mul_le_mul_of_nonneg_left (hℓ_le y hy) hb.le
    have hsum : a * ℓ z + b * ℓ z = ℓ z := by rw [← add_mul, hab, one_mul]
    exact ⟨hx, le_antisymm (hℓ_le x hx) (by
      by_contra hlt; have := mul_lt_mul_of_pos_left (lt_of_not_ge hlt) ha; linarith)⟩
  · refine lt_of_le_of_ne (vectorSpan_mono ℝ fun _ hy ↦ hy.1) fun heq ↦ ?_
    have hle_ker : vectorSpan ℝ {y ∈ K | ℓ y = ℓ z} ≤ LinearMap.ker ℓ.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩; change ℓ (a - b) = 0; rw [map_sub, ha.2, hb.2, sub_self]
    have hzero : ℓ (c - z) = 0 := hle_ker (heq ▸ vsub_mem_vectorSpan ℝ hcK hz)
    rw [map_sub, sub_eq_zero] at hzero; exact hℓ_lt.ne hzero

/-- Minkowski's theorem: in a finite-dimensional real normed space, every compact convex set
equals the convex hull of its extreme points. -/
private theorem convexHull_extremePoints_eq_of_isCompact
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {K : Set H} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  suffices h : ∀ d : ℕ, ∀ K : Set H, IsCompact K → Convex ℝ K →
      Module.finrank ℝ (vectorSpan ℝ K) ≤ d → K ⊆ convexHull ℝ (K.extremePoints ℝ) from
    subset_antisymm (convexHull_min extremePoints_subset hK_conv)
      (h (Module.finrank ℝ (vectorSpan ℝ K)) K hK_comp hK_conv le_rfl)
  intro d; induction d with
  | zero =>
    intro K _ _ hd x hx
    have hsub : K.Subsingleton := fun a ha b hb ↦ by
      have hab : a - b ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ ha hb
      rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd), Submodule.mem_bot] at hab
      exact sub_eq_zero.mp hab
    exact subset_convexHull ℝ (K.extremePoints ℝ)
      (mem_extremePoints.mpr ⟨hx, fun _ ha _ hb _ ↦ ⟨hsub ha hx, hsub hb hx⟩⟩)
  | succ d ih =>
    intro K hK_comp hK_conv hd x hx
    obtain ⟨e, he_ext⟩ := hK_comp.extremePoints_nonempty ⟨x, hx⟩
    by_cases hxe : x = e
    · subst hxe; exact subset_convexHull ℝ _ he_ext
    · obtain ⟨T, hT1, hfr⟩ := hK_comp.exists_lineMap_mem_intrinsicFrontier he_ext.1 hx hxe
      set z : H := AffineMap.lineMap e x T
      have hcl : intrinsicClosure ℝ K = K :=
        IsClosed.intrinsicClosure (hK_comp.isClosed.preimage continuous_subtype_val)
      have hz_diff : z ∈ K ∧ z ∉ intrinsicInterior ℝ K := by
        have h1 : z ∈ intrinsicClosure ℝ K \ intrinsicInterior ℝ K := by
          rwa [intrinsicClosure_sdiff_intrinsicInterior]
        exact ⟨hcl ▸ h1.1, h1.2⟩
      obtain ⟨F₀, hF₀_comp, hF₀_conv, hF₀_ext, hzF₀, hF₀_lt⟩ :=
        exists_proper_extreme_face hK_comp hK_conv hz_diff.1 hz_diff.2
      have hz_hull : z ∈ convexHull ℝ (K.extremePoints ℝ) :=
        convexHull_mono hF₀_ext.extremePoints_subset_extremePoints
          (ih F₀ hF₀_comp hF₀_conv
            (Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt hF₀_lt).trans_le hd)) hzF₀)
      have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT1
      have hcomb : (1 - T⁻¹) • e + T⁻¹ • z = x := by
        simp only [z, AffineMap.lineMap_apply_module, smul_add, smul_smul,
          inv_mul_cancel₀ hT_pos.ne', one_smul]
        rw [← add_assoc, ← add_smul, mul_sub, mul_one, inv_mul_cancel₀ hT_pos.ne']; simp
      rw [← hcomb]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ he_ext) hz_hull
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hT1)) (inv_nonneg.mpr hT_pos.le)
        (sub_add_cancel 1 T⁻¹)

/-- Carathéodory representation on the boundary of a compact convex set: any point `y₀ ∈ K`
outside `interior K` is a strictly positive convex combination of at most `finrank ℝ H` extreme
points of `K`. -/
private theorem exists_pos_convex_comb_extremePoints_of_not_mem_interior
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {K : Set H} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {y₀ : H} (hy₀ : y₀ ∈ K) (hy₀_nint : y₀ ∉ interior K) :
    ∃ (p : ℕ) (w : Fin p → ℝ) (y : Fin p → H),
      p ≤ Module.finrank ℝ H ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, y i ∈ K.extremePoints ℝ) ∧ ∑ i, w i • y i = y₀ := by
  have hface : ∃ F₀ : Set H, IsCompact F₀ ∧ Convex ℝ F₀ ∧ IsExtreme ℝ K F₀ ∧ y₀ ∈ F₀ ∧
      vectorSpan ℝ F₀ < ⊤ := by
    by_cases htop : vectorSpan ℝ K = ⊤
    · have hy₀_ni : y₀ ∉ intrinsicInterior ℝ K := fun hmem ↦ by
        have haff : affineSpan ℝ K = ⊤ := by
          rw [eq_top_iff]; intro y _
          have hdir : y -ᵥ y₀ ∈ (affineSpan ℝ K).direction := by
            rw [direction_affineSpan, htop]; trivial
          simpa using AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ K hy₀)
        rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hmem
        apply hy₀_nint; rw [mem_interior_iff_mem_nhds]
        filter_upwards [hmem.2] with y hy; exact hy (by rw [haff]; trivial)
      obtain ⟨F₀, h1, h2, h3, h4, h5⟩ := exists_proper_extreme_face hK_comp hK_conv hy₀ hy₀_ni
      exact ⟨F₀, h1, h2, h3, h4, htop ▸ h5⟩
    · exact ⟨K, hK_comp, hK_conv, IsExtreme.rfl, hy₀, lt_top_iff_ne_top.mpr htop⟩
  obtain ⟨F₀, hF₀_comp, hF₀_conv, hF₀_ext, hy₀F₀, hlt_top⟩ := hface
  have hdim : Module.finrank ℝ (vectorSpan ℝ F₀) + 1 ≤ Module.finrank ℝ H := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hlt_top; rwa [finrank_top] at hlt
  obtain ⟨ι, _, z, c, hrange, hind, hc_pos, hc_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull
      (by rw [convexHull_extremePoints_eq_of_isCompact hF₀_comp hF₀_conv]; exact hy₀F₀)
  have hcard_le : Fintype.card ι ≤ Module.finrank ℝ H :=
    hind.card_le_finrank_succ.trans ((Nat.add_le_add_right
      (Submodule.finrank_mono (vectorSpan_mono ℝ (hrange.trans extremePoints_subset))) 1).trans
      hdim)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, c ∘ e, z ∘ e, hcard_le, fun i ↦ hc_pos (e i), ?_,
    fun i ↦ hF₀_ext.extremePoints_subset_extremePoints (hrange (Set.mem_range_self (e i))), ?_⟩
  · simpa [Function.comp] using (Fintype.sum_equiv e (c ∘ e) c fun _ ↦ rfl).trans hc_sum
  · simpa [Function.comp] using
      (Fintype.sum_equiv e (fun i ↦ c (e i) • z (e i)) (fun i ↦ c i • z i)
        fun _ ↦ rfl).trans hcomb

/-- If `∀ t > 1, t • y₀ ∉ K`, then `y₀ ∉ interior K`. -/
private theorem not_mem_interior_of_ray_outside
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K : Set H} {y₀ : H} (hray : ∀ t : ℝ, 1 < t → t • y₀ ∉ K) : y₀ ∉ interior K := by
  intro hint
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) • y₀) atTop (𝓝 y₀) := by
    simpa only [add_zero, one_smul] using h1.smul_const y₀
  obtain ⟨n, hn⟩ := (htend.eventually (mem_interior_iff_mem_nhds.mp hint)).exists
  exact hray (1 + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    hn

/-- If `y₀ ≠ 0` is a boundary point of convex `K` with `∀ t > 1, t • y₀ ∉ K`, then no vertex in a
strictly positive convex combination equal to `y₀` can vanish. -/
private theorem ne_zero_of_pos_convex_comb_of_ray_outside
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K : Set H} (hK_conv : Convex ℝ K) {y₀ : H} (hy₀_ne : y₀ ≠ 0)
    (hray : ∀ t : ℝ, 1 < t → t • y₀ ∉ K)
    {p : ℕ} {w : Fin p → ℝ} {y : Fin p → H}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hyK : ∀ i, y i ∈ K)
    (hcomb : ∑ i, w i • y i = y₀) (i₀ : Fin p) : y i₀ ≠ 0 := by
  intro hzero
  classical
  let s : ℝ := ∑ i ∈ Finset.univ.erase i₀, w i
  have hs_lt : s < 1 := by
    have := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i₀); linarith [hw_pos i₀]
  have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, w i • y i = y₀ := by
    have := Finset.sum_erase_add Finset.univ (fun i ↦ w i • y i) (Finset.mem_univ i₀)
    rw [hzero, smul_zero, add_zero] at this; exact this.trans hcomb
  have hs_pos : 0 < s := by
    by_contra hle; push Not at hle
    have hs_eq : s = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ ↦ (hw_pos i).le)
    have hempty : Finset.univ.erase i₀ = ∅ := by
      ext j; simp only [Finset.notMem_empty, iff_false]; intro hj
      linarith [hw_pos j, Finset.single_le_sum (fun i _ ↦ (hw_pos i).le) hj]
    rw [hempty, Finset.sum_empty] at hsum_erase; exact hy₀_ne hsum_erase.symm
  have hmem : s⁻¹ • y₀ ∈ K := by
    rw [show s⁻¹ • y₀ = ∑ i ∈ Finset.univ.erase i₀, (s⁻¹ * w i) • y i by
      rw [← hsum_erase, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _]
    refine hK_conv.sum_mem (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hw_pos i).le) ?_
      (fun i _ ↦ hyK i)
    rw [← Finset.mul_sum, inv_mul_cancel₀ hs_pos.ne']
  exact hray s⁻¹ ((one_lt_inv₀ hs_pos).mpr hs_lt) hmem

/-- A finite measure whose `w`-integral vanishes for a positive measurable weight `w` is zero. -/
private theorem eq_zero_of_lintegral_eq_zero {Γ : Type*} [MeasurableSpace Γ] {w : Γ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_pos : ∀ γ, 0 < w γ) {σ : FiniteMeasure Γ}
    (h : ∫⁻ γ, w γ ∂(σ : Measure Γ) = 0) : σ = 0 :=
  FiniteMeasure.toMeasure_injective <| Measure.measure_univ_eq_zero.mp <|
    measure_mono_null (fun x _ ↦ (hw_pos x).ne') ((lintegral_eq_zero_iff hw_meas).mp h)

/-- Subadditivity of a seminorm over finite sums. -/
private theorem seminorm_sum_le {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (F : Seminorm ℝ Ω) {p : ℕ} (s : Finset (Fin p)) (f : Fin p → Ω) :
    F (∑ i ∈ s, f i) ≤ ∑ i ∈ s, F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add F _ _).trans (add_le_add_right ih _)

/-! ### Section 2: General Finite-Dimensional Representer Theorem (`th:rpz`) -/

/-- **Representer Theorem** (Section 2, `state_of_the_art.tex`):
for a locally convex Hausdorff real TVS `Ω`, finite-dimensional real normed space `H`,
continuous linear `Λ : Ω →L[ℝ] H`, seminorm `F : Seminorm ℝ Ω` with compact unit ball
`B = {u | F u ≤ 1}`, and `G : H → ℝ`, any minimizable `J(u) = G(Λ u) + F(u)` admits a minimizer
`ū = ∑ᵢ αᵢ uᵢ` with `p ≤ finrank ℝ H`, `αᵢ > 0`, `uᵢ ∈ B.extremePoints ℝ`, and `∑ᵢ αᵢ = F(ū)`. -/
theorem representer_theorem
    {Ω H : Type*} [AddCommGroup Ω] [Module ℝ Ω] [TopologicalSpace Ω] [T2Space Ω]
    [IsTopologicalAddGroup Ω] [ContinuousSMul ℝ Ω] [LocallyConvexSpace ℝ Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (Λ : Ω →L[ℝ] H) (F : Seminorm ℝ Ω) (G : H → ℝ) (hB : IsCompact {u : Ω | F u ≤ 1})
    {u₀ : Ω} (hu₀ : ∀ u : Ω, G (Λ u₀) + F u₀ ≤ G (Λ u) + F u) :
    ∃ (p : ℕ) (α : Fin p → ℝ) (u : Fin p → Ω),
      p ≤ Module.finrank ℝ H ∧ (∀ i, 0 < α i) ∧
      (∀ i, u i ∈ ({v : Ω | F v ≤ 1}).extremePoints ℝ) ∧
      (let ū : Ω := ∑ i, α i • u i
       (∀ v : Ω, G (Λ ū) + F ū ≤ G (Λ v) + F v) ∧ ∑ i, α i = F ū) := by
  let B : Set Ω := {v : Ω | F v ≤ 1}
  have hB_conv : Convex ℝ B := fun x hx y hy a b ha hb hab ↦ by
    change F (a • x + b • y) ≤ 1
    calc F (a • x + b • y) ≤ F (a • x) + F (b • y) := map_add_le_add F _ _
      _ = a * F x + b * F y := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  rcases eq_or_lt_of_le (apply_nonneg F u₀) with hF0 | hFpos
  · have hu₀_zero : u₀ = 0 := by
      by_contra hne
      obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_point (Ne.symm hne); rw [map_zero] at hφ
      obtain ⟨M, hM⟩ := (hB.image φ.continuous).bddAbove
      obtain ⟨n, hn⟩ := exists_nat_gt (M / φ u₀)
      have hle : φ ((n : ℝ) • u₀) ≤ M := hM ⟨(n : ℝ) • u₀, by
        change F ((n : ℝ) • u₀) ≤ 1; rw [map_smul_eq_mul, ← hF0, mul_zero]; exact zero_le_one, rfl⟩
      rw [map_smul, smul_eq_mul] at hle; linarith [(div_lt_iff₀ hφ).mp hn]
    refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero]
    exact ⟨fun v ↦ by simpa [hu₀_zero] using hu₀ v, trivial⟩
  · set r : ℝ := F u₀; let K : Set H := Λ '' B; let y₀ : H := r⁻¹ • Λ u₀
    have hy₀K : y₀ ∈ K := ⟨r⁻¹ • u₀, by
      change F (r⁻¹ • u₀) ≤ 1
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hFpos.le),
        inv_mul_cancel₀ hFpos.ne'], by rw [map_smul]⟩
    have hray : ∀ t : ℝ, 1 < t → t • y₀ ∉ K := fun t ht ⟨w, hwB, hwΛ⟩ ↦ by
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      let v : Ω := (r / t) • w
      have hΛv : Λ v = Λ u₀ := by
        simp only [v, map_smul, hwΛ, smul_smul, y₀]
        rw [show r / t * (t * r⁻¹) = 1 by field_simp [ht_pos.ne', hFpos.ne'], one_smul]
      have hFv : F v < F u₀ := by
        change F ((r / t) • w) < r
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hFpos.le ht_pos.le)]
        exact ((mul_le_mul_of_nonneg_left hwB (div_nonneg hFpos.le ht_pos.le)).trans
          (mul_one _).le).trans_lt ((div_lt_iff₀ ht_pos).mpr (by nlinarith))
      have hmin := hu₀ v; rw [hΛv] at hmin; linarith
    obtain ⟨p, w, y, hp, hw_pos, hw_sum, hy_ext, hy_comb⟩ :=
      exists_pos_convex_comb_extremePoints_of_not_mem_interior
        (hB.image Λ.continuous) (hB_conv.linear_image Λ.toLinearMap) hy₀K
        (not_mem_interior_of_ray_outside hray)
    choose u hu_ext hu_Λ using
      fun i : Fin p ↦ surjOn_extremePoints_image Λ.toContinuousAffineMap hB (hy_ext i)
    simp only [ContinuousLinearMap.coe_toContinuousAffineMap] at hu_Λ
    refine ⟨p, fun i ↦ r * w i, u, hp, fun i ↦ mul_pos hFpos (hw_pos i), hu_ext, ?_⟩
    dsimp only; set ū : Ω := ∑ i, (r * w i) • u i
    have hΛū : Λ ū = Λ u₀ := by
      simp only [ū, map_sum, map_smul, hu_Λ]
      calc ∑ i, (r * w i) • y i = r • ∑ i, w i • y i := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
        _ = Λ u₀ := by rw [hy_comb]; simp only [y₀, smul_smul, mul_inv_cancel₀ hFpos.ne', one_smul]
    have hsum_α : ∑ i, r * w i = r := by rw [← Finset.mul_sum, hw_sum, mul_one]
    have hFū_le : F ū ≤ r := by
      calc F ū ≤ ∑ i, F ((r * w i) • u i) := seminorm_sum_le F _ _
        _ = ∑ i, (r * w i) * F (u i) := Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_pos hFpos (hw_pos i)).le]
        _ ≤ ∑ i, (r * w i) * 1 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hu_ext i).1 (mul_pos hFpos (hw_pos i)).le
        _ = r := by simpa only [mul_one] using hsum_α
    have hFū_ge : r ≤ F ū := by have h := hu₀ ū; rw [hΛū] at h; linarith
    exact ⟨fun v ↦ (by rw [hΛū]; exact add_le_add_right hFū_le _ :
      G (Λ ū) + F ū ≤ G (Λ u₀) + F u₀).trans (hu₀ v),
      hsum_α.trans (le_antisymm hFū_le hFū_ge).symm⟩

/-! ### Cone Representer Theorem on `FiniteMeasure Γ` -/

/-- **Cone Representer Theorem** on `FiniteMeasure Γ`: for a positive lower semicontinuous weight
`w : Γ → ℝ≥0∞` whose unit ball `unitWeightBall w` is compact, a continuous `ℝ≥0`-linear map
`Λ : FiniteMeasure Γ → H` into a finite-dimensional real normed space `H`, and `G : H → ℝ`, if
`E(σ) = G(Λ σ) + ∫⁻ w dσ` has a finite-energy minimizer, then it admits a minimizer of the form
`∑ᵢ aᵢ • δ_{γᵢ}` with `p ≤ finrank ℝ H`, `aᵢ > 0`, and `w(γᵢ) ≠ ⊤`. -/
theorem cone_representer_theorem
    {Γ H : Type*} [MetricSpace Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {w : Γ → ℝ≥0∞} (hw_lsc : LowerSemicontinuous w) (hw_pos : ∀ γ, 0 < w γ)
    (hD : IsCompact (unitWeightBall w)) {Λ : FiniteMeasure Γ → H} (hΛ_cont : Continuous Λ)
    (hΛ_add : ∀ μ ν, Λ (μ + ν) = Λ μ + Λ ν) (hΛ_smul : ∀ (c : ℝ≥0) μ, Λ (c • μ) = (c : ℝ) • Λ μ)
    (G : H → ℝ) {σ₀ : FiniteMeasure Γ}
    (hσ₀_lt : (G (Λ σ₀) : EReal) + (∫⁻ γ, w γ ∂(σ₀ : Measure Γ) : EReal) < ⊤)
    (hσ₀_min : ∀ σ : FiniteMeasure Γ,
      (G (Λ σ₀) : EReal) + (∫⁻ γ, w γ ∂(σ₀ : Measure Γ) : EReal) ≤
      (G (Λ σ) : EReal) + (∫⁻ γ, w γ ∂(σ : Measure Γ) : EReal)) :
    ∃ (p : ℕ) (a : Fin p → ℝ≥0) (γ : Fin p → Γ),
      p ≤ Module.finrank ℝ H ∧ (∀ i, 0 < a i) ∧ (∀ i, w (γ i) ≠ ⊤) ∧
      (let σstar : FiniteMeasure Γ := ∑ i : Fin p, a i • diracFM (γ i)
       ∀ σ : FiniteMeasure Γ,
         (G (Λ σstar) : EReal) + (∫⁻ x, w x ∂(σstar : Measure Γ) : EReal) ≤
         (G (Λ σ) : EReal) + (∫⁻ x, w x ∂(σ : Measure Γ) : EReal)) := by
  have hw_meas : Measurable w := hw_lsc.measurable
  have hΛ_zero : Λ 0 = 0 := by simpa only [zero_smul, NNReal.coe_zero] using hΛ_smul 0 0
  have hΛ_sum : ∀ {p : ℕ} (s : Finset (Fin p)) (f : Fin p → FiniteMeasure Γ),
      Λ (∑ i ∈ s, f i) = ∑ i ∈ s, Λ (f i) := by
    classical intro p s f; induction s using Finset.induction_on with
    | empty => simpa using hΛ_zero
    | insert a s ha ih => rw [Finset.sum_insert ha, hΛ_add, ih, Finset.sum_insert ha]
  set I₀ : ℝ≥0∞ := ∫⁻ γ, w γ ∂(σ₀ : Measure Γ)
  have hI₀_ne_top : I₀ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hσ₀_lt
    exact lt_irrefl ⊤ hσ₀_lt
  rcases eq_or_ne I₀ 0 with hI₀_zero | hI₀_ne_zero
  · have hσ₀_zero : σ₀ = 0 := eq_zero_of_lintegral_eq_zero hw_meas hw_pos hI₀_zero
    refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    dsimp only; intro σ; simpa [hσ₀_zero, hI₀_zero] using hσ₀_min σ
  · let r : ℝ≥0 := I₀.toNNReal
    have hr_coe : (r : ℝ≥0∞) = I₀ := ENNReal.coe_toNNReal hI₀_ne_top
    have hr_pos_nn : 0 < r := pos_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, ENNReal.coe_zero] at hr_coe; exact hI₀_ne_zero hr_coe.symm
    have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr_pos_nn
    have hΛσ₀_ne : Λ σ₀ ≠ 0 := fun hzero ↦ by
      have h0 := hσ₀_min 0
      rw [hΛ_zero, hzero, FiniteMeasure.toMeasure_zero, lintegral_zero_measure,
        ENNReal.toEReal_zero, add_zero, ← hr_coe] at h0
      have hlt : (G 0 : EReal) < (G 0 : EReal) + ((r : ℝ≥0∞) : EReal) := by
        change (G 0 : EReal) < (G 0 : EReal) + ((r : ℝ) : EReal)
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
      exact hlt.not_ge h0
    let D : Set (FiniteMeasure Γ) := unitWeightBall w; let K : Set H := Λ '' D
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
      let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
      refine ⟨a' • μ₁ + b' • μ₂, ?_, by rw [hΛ_add, hΛ_smul, hΛ_smul]; rfl⟩
      rw [mem_unitWeightBall_iff, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
        FiniteMeasure.toMeasure_smul, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.smul_def, smul_eq_mul]
      have hab_nn : (a' : ℝ≥0∞) + (b' : ℝ≥0∞) = 1 := by
        exact_mod_cast (NNReal.coe_injective hab : a' + b' = 1)
      exact (add_le_add (mul_le_mul_right (mem_unitWeightBall_iff.mp hμ₁) _)
        (mul_le_mul_right (mem_unitWeightBall_iff.mp hμ₂) _)).trans_eq (by simp [hab_nn])
    let y₀ : H := (r : ℝ)⁻¹ • Λ σ₀
    have hy₀K : y₀ ∈ K := ⟨r⁻¹ • σ₀, by
      rw [mem_unitWeightBall_iff, FiniteMeasure.toMeasure_smul, lintegral_smul_measure,
        ENNReal.smul_def, smul_eq_mul]
      change ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * I₀ ≤ 1
      rw [← hr_coe, ENNReal.coe_inv hr_pos_nn.ne',
        ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hr_pos_nn.ne') ENNReal.coe_ne_top],
      by rw [hΛ_smul, NNReal.coe_inv]⟩
    have hray : ∀ t : ℝ, 1 < t → t • y₀ ∉ K := fun t ht ⟨μ, hμD, hμΛ⟩ ↦ by
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      let t' : ℝ≥0 := ⟨t, ht_pos.le⟩
      have ht'_coe : (t' : ℝ) = t := rfl
      let ν : FiniteMeasure Γ := (r / t') • μ
      have hΛν : Λ ν = Λ σ₀ := by
        rw [hΛ_smul, NNReal.coe_div, ht'_coe, hμΛ, smul_smul]
        change ((r : ℝ) / t * t) • ((r : ℝ)⁻¹ • Λ σ₀) = Λ σ₀
        rw [smul_smul, show (r : ℝ) / t * t * (r : ℝ)⁻¹ = 1 by field_simp [ht_pos.ne', hr_pos.ne'],
          one_smul]
      have hIν_lt : ∫⁻ x, w x ∂(ν : Measure Γ) < I₀ := by
        rw [FiniteMeasure.toMeasure_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
        calc ((r / t' : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, w x ∂(μ : Measure Γ)
            ≤ ((r / t' : ℝ≥0) : ℝ≥0∞) := (mul_le_mul_right (mem_unitWeightBall_iff.mp hμD) _).trans
              (mul_one _).le
          _ < (r : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (by
              rw [NNReal.coe_div, ht'_coe]; exact (div_lt_iff₀ ht_pos).mpr (by nlinarith)))
          _ = I₀ := hr_coe
      have hmin := hσ₀_min ν; rw [hΛν] at hmin
      let c₁ : ℝ≥0 := (∫⁻ x, w x ∂(ν : Measure Γ)).toNNReal
      have hc₁ : (c₁ : ℝ≥0∞) = ∫⁻ x, w x ∂(ν : Measure Γ) :=
        ENNReal.coe_toNNReal (ne_top_of_lt hIν_lt)
      have hcr : c₁ < r := ENNReal.coe_lt_coe.mp (by rw [hc₁, hr_coe]; exact hIν_lt)
      have hlt_ereal : (G (Λ σ₀) : EReal) + (∫⁻ x, w x ∂(ν : Measure Γ) : EReal) <
          (G (Λ σ₀) : EReal) + (I₀ : EReal) := by
        rw [← hc₁, ← hr_coe]
        change (G (Λ σ₀) : EReal) + ((c₁ : ℝ) : EReal) < (G (Λ σ₀) : EReal) + ((r : ℝ) : EReal)
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith [NNReal.coe_lt_coe.mpr hcr]
      exact hlt_ereal.not_ge hmin
    obtain ⟨p, c, y, hp, hc_pos, hc_sum, hy_ext, hy_comb⟩ :=
      exists_pos_convex_comb_extremePoints_of_not_mem_interior
        (hD.image hΛ_cont) hK_conv hy₀K (not_mem_interior_of_ray_outside hray)
    have hy_ne : ∀ i : Fin p, y i ≠ 0 :=
      ne_zero_of_pos_convex_comb_of_ray_outside hK_conv
        (smul_ne_zero (inv_ne_zero hr_pos.ne') hΛσ₀_ne) hray hc_pos hc_sum
        (fun j ↦ (hy_ext j).1) hy_comb
    have hlc_wd : LocallyConvexSpace ℝ (WeakDual ℝ (Γ →ᵇ ℝ)) :=
      (WeakDual.withSeminorms ℝ (Γ →ᵇ ℝ)).toLocallyConvexSpace
    have hlift : ∀ i : Fin p, ∃ γi : Γ,
        w γi ≠ ⊤ ∧ Λ (((w γi)⁻¹.toNNReal) • diracFM γi) = y i := fun i ↦ by
      obtain ⟨μ₀, hμ₀D, hμ₀Λ⟩ := (hy_ext i).1
      obtain ⟨_, ⟨μ, ⟨hμD, hμΛ⟩, rfl⟩, hμ_ext_S⟩ :=
        @IsCompact.extremePoints_nonempty (WeakDual ℝ (Γ →ᵇ ℝ)) _ _ _ _ _ _ hlc_wd _
          ((hD.inter_right (isClosed_singleton.preimage hΛ_cont)).image continuous_toWeakDualBC)
          ⟨toWeakDualBC μ₀, μ₀, ⟨hμ₀D, hμ₀Λ⟩, rfl⟩
      have hμ_ext_D : toWeakDualBC μ ∈ (toWeakDualBC '' D).extremePoints ℝ := by
        refine ⟨⟨μ, hμD, rfl⟩, ?_⟩
        rintro _ ⟨μ₁, hμ₁D, rfl⟩ _ ⟨μ₂, hμ₂D, rfl⟩ ⟨s, t, hs, ht, hst, hcomb⟩
        let s' : ℝ≥0 := ⟨s, hs.le⟩; let t' : ℝ≥0 := ⟨t, ht.le⟩
        have hμ_eq : s' • μ₁ + t' • μ₂ = μ := injective_toWeakDualBC (by
          rw [toWeakDualBC_add, toWeakDualBC_smul, toWeakDualBC_smul]; exact hcomb)
        have hΛ_eqs := (mem_extremePoints.mp (hy_ext i)).2 (Λ μ₁) ⟨μ₁, hμ₁D, rfl⟩
          (Λ μ₂) ⟨μ₂, hμ₂D, rfl⟩ ⟨s, t, hs, ht, hst, by
            rw [← hμΛ, ← hμ_eq, hΛ_add, hΛ_smul, hΛ_smul]; rfl⟩
        exact hμ_ext_S ⟨μ₁, ⟨hμ₁D, hΛ_eqs.1⟩, rfl⟩ ⟨μ₂, ⟨hμ₂D, hΛ_eqs.2⟩, rfl⟩
          ⟨s, t, hs, ht, hst, hcomb⟩
      rcases (extremePoints_unitWeightBall hw_meas hw_pos μ).mp hμ_ext_D with
        rfl | ⟨γi, hwt, hμ_dir⟩
      · exact absurd (hΛ_zero.symm.trans hμΛ).symm (hy_ne i)
      · exact ⟨γi, hwt, hμ_dir ▸ hμΛ⟩
    choose γ hγ_top hγ_Λ using hlift
    let c' : Fin p → ℝ≥0 := fun i ↦ ⟨c i, (hc_pos i).le⟩
    let a : Fin p → ℝ≥0 := fun i ↦ r * c' i * (w (γ i))⁻¹.toNNReal
    have ha_pos : ∀ i, 0 < a i := fun i ↦
      mul_pos (mul_pos hr_pos_nn (NNReal.coe_pos.mp (hc_pos i)))
        (ENNReal.toNNReal_pos (ENNReal.inv_ne_zero.mpr (hγ_top i))
          (ENNReal.inv_ne_top.mpr (hw_pos (γ i)).ne'))
    refine ⟨p, a, γ, hp, ha_pos, hγ_top, ?_⟩
    dsimp only; set σstar : FiniteMeasure Γ := ∑ i : Fin p, a i • diracFM (γ i)
    have hΛstar : Λ σstar = Λ σ₀ := by
      rw [show Λ σstar = ∑ i : Fin p, Λ (a i • diracFM (γ i)) from hΛ_sum Finset.univ _]
      calc ∑ i, Λ (a i • diracFM (γ i))
          = ∑ i, ((r : ℝ) * c i) • y i := Finset.sum_congr rfl fun i _ ↦ by
            rw [show a i • diracFM (γ i) = (r * c' i) • ((w (γ i))⁻¹.toNNReal • diracFM (γ i)) by
              simp only [a, smul_smul], hΛ_smul, hγ_Λ i, NNReal.coe_mul]; rfl
        _ = (r : ℝ) • ∑ i, c i • y i := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
        _ = Λ σ₀ := by rw [hy_comb]; simp only [y₀, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hlint_sum : ∀ (s : Finset (Fin p)) (f : Fin p → FiniteMeasure Γ),
        ∫⁻ x, w x ∂((∑ i ∈ s, f i : FiniteMeasure Γ) : Measure Γ) =
          ∑ i ∈ s, ∫⁻ x, w x ∂(f i : Measure Γ) := by
      classical
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, FiniteMeasure.toMeasure_add,
          lintegral_add_measure, ih]
    have hIstar : ∫⁻ x, w x ∂(σstar : Measure Γ) = I₀ := by
      rw [show ∫⁻ x, w x ∂(σstar : Measure Γ) =
            ∑ i : Fin p, ∫⁻ x, w x ∂((a i • diracFM (γ i) : FiniteMeasure Γ) : Measure Γ) from
          hlint_sum Finset.univ _]
      calc ∑ i : Fin p, ∫⁻ x, w x ∂((a i • diracFM (γ i) : FiniteMeasure Γ) : Measure Γ)
          = ∑ i : Fin p, (r : ℝ≥0∞) * (c' i : ℝ≥0∞) := Finset.sum_congr rfl fun i _ ↦ by
              rw [FiniteMeasure.toMeasure_smul, lintegral_smul_measure, lintegral_diracFM _ hw_meas,
                ENNReal.smul_def, smul_eq_mul]; simp only [a, ENNReal.coe_mul, mul_assoc]
              rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (hw_pos (γ i)).ne'),
                ENNReal.inv_mul_cancel (hw_pos (γ i)).ne' (hγ_top i), mul_one]
        _ = (r : ℝ≥0∞) * ∑ i : Fin p, (c' i : ℝ≥0∞) := (Finset.mul_sum _ _ _).symm
        _ = (r : ℝ≥0∞) * 1 := by
            congr 1; exact_mod_cast (NNReal.coe_injective
              (by rw [NNReal.coe_sum, NNReal.coe_one]; exact hc_sum) : ∑ i : Fin p, c' i = 1)
        _ = I₀ := by rw [mul_one, hr_coe]
    intro σ; rw [hΛstar, hIstar]; exact hσ₀_min σ

/-! ### Section 2.3: Compactness of the Action Unit Ball and Balanced Recovery -/

/-- Each `L^2` action sublevel is compact when `X` is a compact metric space (Arzelà–Ascoli). -/
private theorem isCompact_curveAction_sublevel {X : Type*} [MetricSpace X] [CompactSpace X]
    (n : ℕ) : IsCompact {γ : CurveSpace X |
      AbsolutelyContinuousOnInterval (extendCurve γ) 0 1 ∧
        TauCeti.curveAction 2 (extendCurve γ) 0 1 ≤ ((n + 1 : ℕ) : ℝ≥0∞)} := by
  let K : Set (CurveSpace X) := {γ | AbsolutelyContinuousOnInterval (extendCurve γ) 0 1 ∧
    TauCeti.curveAction 2 (extendCurve γ) 0 1 ≤ ((n + 1 : ℕ) : ℝ≥0∞)}
  have hK_closed : IsClosed K := by
    simpa only [K, extendCurve_def] using
      TauCeti.isClosed_setOfPred_absolutelyContinuousOnInterval_and_curveAction_le
        (X := X) zero_le_one (by norm_num : (1 : ℝ) < 2) (ENNReal.natCast_ne_top (n + 1))
  have hK_equi : Equicontinuous (fun γ : K ↦ (γ.1 : unitInterval → X)) := by
    refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    refine ⟨ε ^ 2 / (n + 1 : ℕ), div_pos (sq_pos_of_pos hε) hn_pos, fun s u hsu γ ↦ ?_⟩
    have hact_le : TauCeti.curveAction 2 (extendCurve γ.1) (s : ℝ) (u : ℝ) ≤
        ((n + 1 : ℕ) : ℝ≥0∞) := (TauCeti.curveAction_mono 2 (extendCurve γ.1) fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one]
      exact ⟨lt_of_le_of_lt (le_min s.2.1 u.2.1) ht.1, ht.2.trans (max_le s.2.2 u.2.2)⟩).trans γ.2.2
    have hed := γ.2.1.edist_rpow_le_mul_curveAction (by norm_num : (1 : ℝ) ≤ 2)
      (by rw [Set.uIcc_of_le zero_le_one]; exact s.2)
      (by rw [Set.uIcc_of_le zero_le_one]; exact u.2)
    rw [extendCurve_of_mem γ.1 s.2, extendCurve_of_mem γ.1 u.2, show (2 : ℝ) - 1 = 1 by norm_num,
      ENNReal.rpow_one] at hed
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (edist_ne_top _ _) (ENNReal.natCast_ne_top (n + 1)))
      (hed.trans (mul_le_mul_right hact_le _))
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, edist_dist, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_natCast, Real.rpow_two] at hreal
    have hsq_lt : dist (γ.1 s) (γ.1 u) ^ 2 < ε ^ 2 :=
      hreal.trans_lt ((mul_lt_mul_of_pos_right hsu hn_pos).trans_eq (div_mul_cancel₀ _ hn_pos.ne'))
    nlinarith [dist_nonneg (x := γ.1 s) (y := γ.1 u)]
  have hcomp_cl := ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (f := (Subtype.val : K → CurveSpace X)) hK_equi
    (fun _ ↦ ⟨Set.univ, isCompact_univ, fun _ ↦ Set.mem_univ _⟩)
  rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hK_closed.closure_eq] at hcomp_cl

/-- Compactness of the `L^2` Benamou–Brenier weighted unit ball `unitWeightBall (actionWeight α β)`
on a compact metric space `X` for `0 < α, β < ⊤` (Arzelà–Ascoli + Prokhorov). -/
theorem isCompact_unitWeightBall_actionWeight
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {α β : ℝ≥0∞} (hα : 0 < α) (hαtop : α ≠ ⊤) (hβ : 0 < β) (hβtop : β ≠ ⊤) :
    IsCompact (unitWeightBall (actionWeight (X := X) α β)) := by
  let K : ℕ → Set (CurveSpace X) := fun n ↦
    {γ : CurveSpace X |
      AbsolutelyContinuousOnInterval (extendCurve γ) 0 1 ∧
        TauCeti.curveAction 2 (extendCurve γ) 0 1 ≤ ((n + 1 : ℕ) : ℝ≥0∞)}
  let u : ℕ → ℝ≥0 := fun n ↦ β⁻¹.toNNReal / ((n + 1 : ℕ) : ℝ≥0)
  have hu_tend : Tendsto u atTop (𝓝 0) := NNReal.tendsto_coe.mp (by
    have h1 : Tendsto (fun n : ℕ ↦ (β⁻¹.toNNReal : ℝ) * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((β⁻¹.toNNReal : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    refine h1.congr' (Filter.Eventually.of_forall fun n ↦ ?_) |> fun h ↦ by simpa using h
    simp [u, div_eq_mul_inv])
  have hProk := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le α⁻¹.toNNReal hu_tend
    (fun n ↦ isCompact_curveAction_sublevel (X := X) n) (Or.inl inferInstance)
  refine hProk.of_isClosed_subset
    (isClosed_unitWeightBall (lowerSemicontinuous_actionWeight hβ hβtop))
    fun σ hσD ↦ ⟨?_, fun n ↦ ?_⟩
  · have hmass_le : α * (σ.mass : ℝ≥0∞) ≤ 1 := by
      rw [FiniteMeasure.ennreal_mass, ← lintegral_const]
      refine (lintegral_mono fun γ ↦ ?_).trans (mem_unitWeightBall_iff.mp hσD)
      by_cases hac : AbsolutelyContinuousOnInterval (extendCurve γ) 0 1
      · rw [actionWeight_of_ac α β hac]; exact le_self_add
      · rw [actionWeight_of_not_ac α β hac]; exact le_top
    apply ENNReal.coe_le_coe.mp; rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hα.ne')]
    calc (σ.mass : ℝ≥0∞) = α⁻¹ * (α * (σ.mass : ℝ≥0∞)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hα.ne' hαtop, one_mul]
      _ ≤ α⁻¹ := (mul_le_mul_right hmass_le _).trans (mul_one _).le
  · have hbound : ∀ γ ∈ (K n)ᶜ, β * ((n + 1 : ℕ) : ℝ≥0∞) ≤ actionWeight α β γ := fun γ hγ ↦ by
      by_cases hac : AbsolutelyContinuousOnInterval (extendCurve γ) 0 1
      · rw [actionWeight_of_ac α β hac]
        exact (mul_le_mul_right (lt_of_not_ge fun hle ↦ hγ ⟨hac, hle⟩).le β).trans le_add_self
      · rw [actionWeight_of_not_ac α β hac]; exact le_top
    have hmarkov : β * ((n + 1 : ℕ) : ℝ≥0∞) * (σ : Measure (CurveSpace X)) (K n)ᶜ ≤ 1 :=
      (setLIntegral_const _ _).symm.trans_le <|
        (setLIntegral_mono' (isCompact_curveAction_sublevel n).isClosed.measurableSet.compl
          hbound).trans <| (setLIntegral_le_lintegral _ _).trans (mem_unitWeightBall_iff.mp hσD)
    have hcoeff_ne0 : β * ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero hβ.ne' (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hcoeff_top : β * ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top hβtop (ENNReal.natCast_ne_top (n + 1))
    apply ENNReal.coe_le_coe.mp; rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    calc (σ : Measure (CurveSpace X)) (K n)ᶜ
        = (β * ((n + 1 : ℕ) : ℝ≥0∞))⁻¹ *
            (β * ((n + 1 : ℕ) : ℝ≥0∞) * (σ : Measure (CurveSpace X)) (K n)ᶜ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcoeff_ne0 hcoeff_top, one_mul]
      _ ≤ (β * ((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := (mul_le_mul_right hmarkov _).trans (mul_one _).le
      _ = (u n : ℝ≥0∞) := by
          rw [ENNReal.mul_inv (Or.inl hβ.ne') (Or.inl hβtop),
            ENNReal.coe_div (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
            ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hβ.ne'), ENNReal.coe_natCast,
            div_eq_mul_inv]

/-- Sum of a continuous real-valued function and a lower semicontinuous `ℝ≥0∞`-valued function is
lower semicontinuous into `EReal`. -/
private theorem lowerSemicontinuous_coe_real_add_ennreal {Y : Type*} [TopologicalSpace Y]
    {f : Y → ℝ} {g : Y → ℝ≥0∞} (hf : Continuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous fun y : Y ↦ (f y : EReal) + (g y : EReal) := by
  have hcoe : ∀ a : ℝ≥0∞, a ≠ ⊤ → (a : EReal) = (a.toReal : EReal) := fun a ha ↦ by
    conv_lhs => rw [← ENNReal.ofReal_toReal ha]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  intro y c hc
  by_cases hcbot : c = ⊥
  · subst hcbot
    exact Filter.Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.mpr
      (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ennreal_ne_bot _⟩)
  · let r : ℝ := c.toReal
    have hr : (r : EReal) = c := EReal.coe_toReal (ne_top_of_lt hc) hcbot
    rw [← hr] at hc ⊢
    by_cases hrf : r < f y
    · filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hrf)] with z hz
      exact (EReal.coe_lt_coe_iff.mpr hz).trans_le
        ((add_zero _).symm.trans_le (add_le_add_right (EReal.coe_ennreal_nonneg _) _))
    · push Not at hrf
      have hsub_lt : ENNReal.ofReal (r - f y) < g y := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
          max_eq_left (sub_nonneg.mpr hrf)]
        by_cases hgy : g y = ⊤
        · rw [hgy, EReal.coe_ennreal_top]; exact EReal.coe_lt_top _
        · dsimp only at hc; rw [hcoe _ hgy, ← EReal.coe_add] at hc
          have hlt_r : r < f y + (g y).toReal := EReal.coe_lt_coe_iff.mp hc
          rw [hcoe _ hgy, EReal.coe_lt_coe_iff]; linarith
      obtain ⟨t, ht1, ht2⟩ := exists_between hsub_lt
      have ht_ne_top : t ≠ ⊤ := ne_top_of_lt ht2
      have hlt_real : r - f y < t.toReal := by
        simpa only [ENNReal.toReal_ofReal (sub_nonneg.mpr hrf)] using
          ENNReal.toReal_strict_mono ht_ne_top ht1
      filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds (by linarith : r - t.toReal < f y)),
        hg y t ht2] with z hz1 hz2
      calc (r : EReal) < ((f z + t.toReal : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
        _ = (f z : EReal) + (t : EReal) := by rw [EReal.coe_add, hcoe _ ht_ne_top]
        _ ≤ (f z : EReal) + (g z : EReal) :=
            add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hz2.le) _

/-- Existence of a finite-energy global minimizer of `dynamicEnergy A t b (actionWeight α β)` on
a compact metric space `X` for `0 < α, β < ⊤` and continuous observation operators `A i`. -/
theorem exists_minimizer_dynamicEnergy
    {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] {m : ℕ} {A : Fin m → FiniteMeasure X → H}
    (hA_cont : ∀ i, Continuous (A i)) (t : Fin m → unitInterval) (b : Fin m → H)
    {α β : ℝ≥0∞} (hα : 0 < α) (hαtop : α ≠ ⊤) (hβ : 0 < β) (hβtop : β ≠ ⊤) :
    ∃ σ₀ : FiniteMeasure (CurveSpace X), dynamicEnergy A t b (actionWeight α β) σ₀ < ⊤ ∧
      ∀ σ, dynamicEnergy A t b (actionWeight α β) σ₀ ≤
        dynamicEnergy A t b (actionWeight α β) σ := by
  let E := dynamicEnergy A t b (actionWeight (X := X) α β)
  let M : ℝ≥0 := ⟨dataTerm A t b 0, dataTerm_nonneg A t b 0⟩
  let S : Set (FiniteMeasure (CurveSpace X)) := {σ | regTerm (actionWeight α β) σ ≤ (M : ℝ≥0∞)}
  have hE0 : E 0 = ((M : ℝ) : EReal) := by
    simp only [E, dynamicEnergy_def, regTerm_def, FiniteMeasure.toMeasure_zero,
      lintegral_zero_measure, ENNReal.toEReal_zero, add_zero, M]; rfl
  have h0S : (0 : FiniteMeasure (CurveSpace X)) ∈ S := by simp [S, regTerm_def]
  have hS_comp : IsCompact S := by
    rcases eq_or_ne M 0 with hM0 | hMpos
    · convert isCompact_singleton (x := (0 : FiniteMeasure (CurveSpace X)))
      ext σ; simp only [S, Set.mem_ofPred_eq, hM0, ENNReal.coe_zero, nonpos_iff_eq_zero,
        Set.mem_singleton_iff, regTerm_def]
      exact ⟨eq_zero_of_lintegral_eq_zero (lowerSemicontinuous_actionWeight hβ hβtop).measurable
        (actionWeight_pos hα β), fun h ↦ by simp [h]⟩
    · convert (isCompact_unitWeightBall_actionWeight (X := X) hα hαtop hβ hβtop).image
        (continuous_const_smul M)
      ext σ; constructor
      · intro hσS; rw [Set.mem_ofPred_eq, regTerm_def] at hσS
        refine ⟨M⁻¹ • σ, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hMpos, one_smul]⟩
        rw [mem_unitWeightBall_iff, FiniteMeasure.toMeasure_smul, lintegral_smul_measure,
          ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hMpos]
        exact (mul_le_mul_right hσS _).trans_eq
          (ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hMpos) ENNReal.coe_ne_top)
      · rintro ⟨μ, hμD, rfl⟩
        change regTerm (actionWeight (X := X) α β) (M • μ) ≤ (M : ℝ≥0∞)
        rw [regTerm_def, FiniteMeasure.toMeasure_smul, lintegral_smul_measure,
          ENNReal.smul_def, smul_eq_mul]
        exact (mul_le_mul_right (mem_unitWeightBall_iff.mp hμD) _).trans (mul_one _).le
  have hE_lsc : LowerSemicontinuous E := by
    have hfun : E = fun σ ↦ (dataTerm A t b σ : EReal) +
        ((∫⁻ γ, actionWeight α β γ ∂(σ : Measure (CurveSpace X))) : EReal) := by
      ext σ; simp only [E, dynamicEnergy_def, regTerm_def]
    rw [hfun]
    exact lowerSemicontinuous_coe_real_add_ennreal (continuous_dataTerm hA_cont t b)
      (TauCeti.lowerSemicontinuous_lintegral_finiteMeasure
        (lowerSemicontinuous_actionWeight hβ hβtop))
  obtain ⟨σ₀, _, hσ₀_minS⟩ := (hE_lsc.lowerSemicontinuousOn S).exists_isMinOn ⟨0, h0S⟩ hS_comp
  refine ⟨σ₀, lt_of_le_of_lt (hσ₀_minS h0S) (by rw [hE0]; exact EReal.coe_lt_top _), fun σ ↦ ?_⟩
  by_cases hσS : σ ∈ S
  · exact hσ₀_minS hσS
  · calc E σ₀ ≤ E 0 := hσ₀_minS h0S
      _ = ((M : ℝ≥0∞) : EReal) := hE0
      _ ≤ (regTerm (actionWeight (X := X) α β) σ : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lt_of_not_ge hσS).le
      _ ≤ E σ := by
          simp only [E, dynamicEnergy_def]
          exact (zero_add _).symm.trans_le
            (add_le_add_left (EReal.coe_nonneg.mpr (dataTerm_nonneg A t b σ)) _)

/-- **Solutions of Balanced Recovery** (Section 2.3, `state_of_the_art.tex:342-349`, Bredies–Fanzon
Theorem 10): on a compact metric space `X`, for `0 < α, β < ⊤` and continuous `ℝ≥0`-linear
`A i : FiniteMeasure X → H`, `dynamicEnergy A t b (actionWeight α β)` admits a sparse global
minimizer `σ* = ∑ᵢ aᵢ • δ_{ξᵢ}` with `p ≤ m * finrank ℝ H`, `aᵢ > 0`, `ξᵢ ∈ AC^2([0, 1], X)`, and
`σ*.map (evalAt s) = ∑ᵢ aᵢ • δ_{ξᵢ(s)}` for every `s ∈ [0, 1]`. -/
theorem solutions_of_balanced_recovery
    {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {m : ℕ} {A : Fin m → FiniteMeasure X → H} (hA_cont : ∀ i, Continuous (A i))
    (hA_add : ∀ i μ ν, A i (μ + ν) = A i μ + A i ν)
    (hA_smul : ∀ i (c : ℝ≥0) μ, A i (c • μ) = (c : ℝ) • A i μ)
    (t : Fin m → unitInterval) (b : Fin m → H)
    {α β : ℝ≥0∞} (hα : 0 < α) (hαtop : α ≠ ⊤) (hβ : 0 < β) (hβtop : β ≠ ⊤) :
    ∃ (p : ℕ) (a : Fin p → ℝ≥0) (ξ : Fin p → CurveSpace X),
      p ≤ m * Module.finrank ℝ H ∧ (∀ i, 0 < a i) ∧ (∀ i, IsACCurve 2 (ξ i)) ∧
      (let σstar : FiniteMeasure (CurveSpace X) := ∑ i : Fin p, a i • diracFM (ξ i)
       (∀ σ, dynamicEnergy A t b (actionWeight α β) σstar ≤
         dynamicEnergy A t b (actionWeight α β) σ) ∧
       ∀ s : unitInterval, σstar.map (evalAt s) = ∑ i : Fin p, a i • diracFM (ξ i s)) := by
  let Λ : FiniteMeasure (CurveSpace X) → (Fin m → H) := fun σ j ↦ A j (σ.map (evalAt (t j)))
  have hΛ_cont : Continuous Λ := continuous_pi fun j ↦
    (hA_cont j).comp (FiniteMeasure.mapCLM (continuous_evalAt (t j))).continuous
  have hΛ_add : ∀ μ ν, Λ (μ + ν) = Λ μ + Λ ν := fun μ ν ↦ funext fun j ↦ by
    change A j ((FiniteMeasure.mapCLM (continuous_evalAt (t j))) (μ + ν)) = _
    rw [map_add, hA_add]; rfl
  have hΛ_smul : ∀ (c : ℝ≥0) μ, Λ (c • μ) = (c : ℝ) • Λ μ := fun c μ ↦ funext fun j ↦ by
    change A j ((FiniteMeasure.mapCLM (continuous_evalAt (t j))) (c • μ)) = _
    rw [map_smul, hA_smul]; rfl
  let G : (Fin m → H) → ℝ := fun y ↦ ∑ j : Fin m, ‖y j - b j‖
  have hE_eq : ∀ σ, dynamicEnergy A t b (actionWeight α β) σ =
      (G (Λ σ) : EReal) + (∫⁻ γ, actionWeight α β γ ∂(σ : Measure (CurveSpace X)) : EReal) :=
    fun σ ↦ by rw [dynamicEnergy_def, dataTerm_def, regTerm_def]
  obtain ⟨σ₀, hσ₀_lt, hσ₀_min⟩ := exists_minimizer_dynamicEnergy hA_cont t b hα hαtop hβ hβtop
  obtain ⟨p, a, ξ, hp, ha_pos, hξ_top, hmin⟩ :=
    cone_representer_theorem (w := actionWeight (X := X) α β)
      (lowerSemicontinuous_actionWeight hβ hβtop) (actionWeight_pos hα β)
      (isCompact_unitWeightBall_actionWeight hα hαtop hβ hβtop)
      hΛ_cont hΛ_add hΛ_smul G (by rwa [← hE_eq]) (fun σ ↦ by simpa only [← hE_eq] using hσ₀_min σ)
  have hfin : Module.finrank ℝ (Fin m → H) = m * Module.finrank ℝ H := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hξ_ac : ∀ i, IsACCurve 2 (ξ i) := fun i ↦ by
    have htop := hξ_top i
    have hac : AbsolutelyContinuousOnInterval (extendCurve (ξ i)) 0 1 := by
      by_contra hnot; exact htop (actionWeight_of_not_ac α β hnot)
    refine (isACCurve_iff 2 (ξ i)).mpr ⟨hac, lt_top_iff_ne_top.mpr fun hact_top ↦ ?_⟩
    rw [actionWeight_of_ac α β hac, hact_top, ENNReal.mul_top hβ.ne', add_top] at htop
    exact htop rfl
  refine ⟨p, a, ξ, hfin ▸ hp, ha_pos, hξ_ac,
    fun σ ↦ by simpa only [← hE_eq] using hmin σ, fun s ↦ ?_⟩
  change (FiniteMeasure.mapCLM (continuous_evalAt s)) (∑ i : Fin p, a i • diracFM (ξ i)) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]; change a i • (diracFM (ξ i)).map (evalAt s) = a i • diracFM (ξ i s)
  rw [map_diracFM (measurable_evalAt s) (ξ i), evalAt_apply]

end Papers.arxiv_2507_10359
