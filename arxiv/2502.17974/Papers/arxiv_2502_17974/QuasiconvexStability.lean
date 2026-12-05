module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Van Nghi, Le Ngoc Kien, Nguyen Van
   Tuyen, "On the existence and the stability of solutions in nonconvex vector optimization",
   arXiv:2502.17974, https://arxiv.org/abs/2502.17974v2, DOI:
   https://doi.org/10.1007/s10957-025-02831-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17974.LinearStability
public import Papers.arxiv_2502_17974.QuasiconvexCase

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Perturbation Stability for Robustly Quasiconvex Vector Optimization (`arXiv:2502.17974v2`)

Persistence of the $q$-horizon-kernel qualification condition under linear perturbations,
boundedness from below, nonemptiness and compactness of perturbed weak Pareto sets, upper and
lower semicontinuity at `0` via quasiconvex ray combinations, necessary $q$-horizon-kernel
intersection conditions, and a concrete nonconvex $1$-robustly orthant-quasiconvex multiobjective
witness on an unbounded constraint set from `arXiv:2502.17974v2` under standard Lean axioms.

## Main declarations

- Robustly quasiconvex perturbation persistence and upper semicontinuity:
  `exists_pos_perturbed_qHorizonKernel_iUnion_eq_singleton_zero`,
  `exists_pos_isBoundedBelowOn_perturbedObj_of_qHorizonKernel_iUnion`,
  `exists_pos_nonempty_isCompact_perturbedSol_of_qHorizonKernel_iUnion`,
  `isSetValuedUscAt_perturbedWeakParetoSolSet_zero_of_qHorizonKernel_iUnion`,
  `exists_pos_robustly_quasiconvex_perturbation_stability`.
- Lower semicontinuity at `0` and necessary $q$-horizon-kernel condition:
  `isSetValuedLscAt_perturbedWeakParetoSolSet_zero_of_singleton_qHorizonKernel`,
  `asymptoticCone_inter_iInter_qHorizonKernel_eq_singleton_zero_of_lscAt`.
- Nonconvex $\alpha$-robustly quasiconvex multiobjective witness: `nonconvexRobustObj`,
  `lowerSemicontinuous_nonconvexRobustObj_coord`,
  `isOrthantRobustlyQuasiconvex_nonconvexRobustObj`, `not_isOrthantConvex_nonconvexRobustObj`,
  `perturbedWeakParetoSolSet_nonconvexRobustObj_zero`,
  `asymptoticCone_inter_qHorizonKernel_nonconvexRobustObj`,
  `isSetValuedContinuousAt_perturbedWeakParetoSolSet_nonconvexRobustObj`.

## Source correspondence

Anchored to `Arxiv_v2.tex` (`arXiv:2502.17974v2`):
- `\label{equa-CQq}` and `\label{q:assump}` (`Arxiv_v2.tex:821-910`):
  `exists_pos_perturbed_qHorizonKernel_iUnion_eq_singleton_zero`,
  `exists_pos_isBoundedBelowOn_perturbedObj_of_qHorizonKernel_iUnion`,
  `exists_pos_nonempty_isCompact_perturbedSol_of_qHorizonKernel_iUnion`,
  `isSetValuedUscAt_perturbedWeakParetoSolSet_zero_of_qHorizonKernel_iUnion`,
  `exists_pos_robustly_quasiconvex_perturbation_stability` (reusing
  `painleveOuterLimit_perturbedWeakParetoSolSet_zero_subset` and
  `isSetValuedClosedAt_perturbedWeakParetoSolSet_zero` from `LinearStability`).
- `\label{equa-new-2}` (`Arxiv_v2.tex:916-941`):
  `isSetValuedLscAt_perturbedWeakParetoSolSet_zero_of_singleton_qHorizonKernel`,
  `asymptoticCone_inter_iInter_qHorizonKernel_eq_singleton_zero_of_lscAt`.

## Formalization Notes

None in this module (see `QuasiconvexCase` and `README.md#formalization-notes` for Section 5
notes).
-/

public section

namespace Papers.arxiv_2502_17974

open Filter Set Topology VariationalAnalysis

/-! ### Perturbation Persistence and Stability under Robust Quasiconvexity -/

section PerturbationStability
variable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

private lemma exists_tendsto_sphere_of_pos_norm {zSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {rSeq : ℕ → ℝ} (hr_pos : ∀ k, 0 < rSeq k) (hr_norm : ∀ k, ‖zSeq k‖ = rSeq k) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ (∀ k, ‖(rSeq k)⁻¹ • zSeq k‖ = 1) ∧
        Tendsto (fun k ↦ (rSeq (φ k))⁻¹ • zSeq (φ k)) atTop (𝓝 u) := by
  have hnorm : ∀ k, ‖(rSeq k)⁻¹ • zSeq k‖ = 1 := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos k).le), hr_norm k,
      inv_mul_cancel₀ (hr_pos k).ne']
  rcases (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).isSeqCompact
      (fun k ↦ mem_sphere_zero_iff_norm.mpr (hnorm k)) with ⟨u, hu, φ, hφ, hlim⟩
  exact ⟨u, hu, φ, hφ, hnorm, hlim⟩

private lemma mem_horizonKernel_of_seq_le_const {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {tSeq : ℕ → ℝ} {dSeq : ℕ → EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (ht_pos : ∀ k, 0 < tSeq k) (ht_tend : Tendsto tSeq atTop atTop)
    (hd_tend : Tendsto dSeq atTop (𝓝 d)) (hle : ∀ k, g (tSeq k • dSeq k) ≤ C) :
    d ∈ horizonKernel (fun x ↦ (g x : EReal)) := by
  refine mem_horizonKernel_iff.mpr ((asymptoticFunction_le_liminf _ ht_tend hd_tend).trans ?_)
  have hq : ∀ k : ℕ, ((g (tSeq k • dSeq k) : EReal) / (tSeq k : EReal)) ≤
      (((C * (tSeq k)⁻¹ : ℝ)) : EReal) := fun k ↦ by
    rw [← EReal.coe_div, EReal.coe_le_coe_iff, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hle k) (inv_nonneg.mpr (ht_pos k).le)
  have hz : Tendsto (fun k ↦ (((C * (tSeq k)⁻¹ : ℝ)) : EReal)) atTop (𝓝 (0 : EReal)) :=
    EReal.tendsto_coe.mpr <| by simpa using ht_tend.inv_tendsto_atTop.const_mul C
  exact (liminf_le_liminf (Eventually.of_forall hq)).trans hz.liminf_eq.le

private lemma exists_strictMono_const_coord (iSeq : ℕ → Fin m) :
    ∃ (i₀ : Fin m) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ k, iSeq (ψ k) = i₀ := by
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber iSeq
  rcases Filter.extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hi₀_inf)) with ⟨ψ, hψ, heq⟩
  exact ⟨i₀, ψ, hψ, heq⟩

private lemma le_of_perturbed_le_tendsto {i₀ : Fin m}
    (hf_lsc : LowerSemicontinuous (fun x ↦ f x i₀))
    {uSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} {wSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {w₀ y₀ : EuclideanSpace ℝ (Fin n)} (hu : Tendsto uSeq atTop (𝓝 0))
    (hw : Tendsto wSeq atTop (𝓝 w₀))
    (hle : ∀ᶠ k in atTop, perturbedObj f (uSeq k) (wSeq k) i₀ ≤ perturbedObj f (uSeq k) y₀ i₀) :
    f w₀ i₀ ≤ f y₀ i₀ := by
  by_contra hlt; rw [not_le] at hlt
  let δ : ℝ := (f w₀ i₀ - f y₀ i₀) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hfw : ∀ᶠ k in atTop, f w₀ i₀ - δ < f (wSeq k) i₀ :=
    hw.eventually (hf_lsc w₀ (f w₀ i₀ - δ) (sub_lt_self _ hδ))
  have hui₀ : Tendsto (fun k ↦ uSeq k i₀) atTop (𝓝 0) :=
    ((continuous_apply i₀).tendsto (0 : Fin m → EuclideanSpace ℝ (Fin n))).comp hu
  have hin_w : Tendsto (fun k ↦ inner ℝ (uSeq k i₀) (wSeq k)) atTop (𝓝 (0 : ℝ)) := by
    simpa using Filter.Tendsto.inner hui₀ hw
  have hin_y : Tendsto (fun k ↦ inner ℝ (uSeq k i₀) y₀) atTop (𝓝 (0 : ℝ)) := by
    simpa using Filter.Tendsto.inner hui₀ tendsto_const_nhds
  rcases (hle.and (hfw.and ((hin_w.eventually (Iio_mem_nhds hδ)).and
      (hin_y.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hδ)))))).exists with
    ⟨k, hle_k, hfw_k, hinw_k, hiny_k⟩
  simp only [perturbedObj_apply] at hle_k
  change inner ℝ (uSeq k i₀) (wSeq k) < δ at hinw_k
  change -δ < inner ℝ (uSeq k i₀) y₀ at hiny_k
  dsimp [δ] at hfw_k hinw_k hiny_k; linarith

private lemma ereal_le_coe_of_sub_coe_nonpos {z : EReal} {r : ℝ} (h : z - (r : EReal) ≤ 0) :
    z ≤ (r : EReal) := by
  induction z with
  | bot => exact bot_le
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
    simp [sub_nonpos.mp h]
  | top => rw [EReal.top_sub_coe] at h; exact False.elim (not_le_of_gt EReal.zero_lt_top h)

private lemma ereal_nonpos_of_forall_pos_le {z : EReal}
    (h : ∀ δ : ℝ, 0 < δ → z ≤ (δ : EReal)) : z ≤ 0 := by
  induction z with
  | bot => exact bot_le
  | coe s =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; by_contra hs; rw [not_le] at hs
    linarith [EReal.coe_le_coe_iff.mp (h (s / 2) (half_pos hs))]
  | top => exact False.elim (not_lt_of_ge (h 1 one_pos) (EReal.coe_lt_top 1))

/-- Under componentwise lower semicontinuity of `f` on a nonempty set `X`, trivial intersection of
`asymptoticCone ℝ X` with the union of the coordinate $q$-horizon kernels persists under all
sufficiently small linear perturbations `u`. -/
theorem exists_pos_perturbed_qHorizonKernel_iUnion_eq_singleton_zero [NeZero m]
    (hX_ne : X.Nonempty) (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQq : asymptoticCone ℝ X ∩
      (⋃ i : Fin m, qHorizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    ∃ ε > 0, ∀ u : Fin m → EuclideanSpace ℝ (Fin n), ‖u‖ < ε →
      asymptoticCone ℝ X ∩
        (⋃ i : Fin m, qHorizonKernel (fun x ↦ (perturbedObj f u x i : EReal))) = {0} := by
  by_contra hnot; push Not at hnot
  have hstep : ∀ k : ℕ, ∃ (uk : Fin m → EuclideanSpace ℝ (Fin n)) (ik : Fin m)
      (dk : EuclideanSpace ℝ (Fin n)), ‖uk‖ < ((k : ℝ) + 1)⁻¹ ∧ dk ∈ asymptoticCone ℝ X ∧
        dk ≠ 0 ∧ dk ∈ qHorizonKernel (fun x ↦ (perturbedObj f uk x ik : EReal)) := fun k ↦ by
    rcases hnot (((k : ℝ) + 1)⁻¹) (by positivity) with ⟨uk, huk, hne⟩
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ X ∩
        (⋃ i : Fin m, qHorizonKernel (fun x ↦ (perturbedObj f uk x i : EReal))) :=
      ⟨zero_mem_asymptoticCone.mpr hX_ne, mem_iUnion.mpr ⟨(0 : Fin m), zero_mem_qHorizonKernel _⟩⟩
    rcases not_subset.mp (fun hsub ↦ hne (Subset.antisymm hsub (singleton_subset_iff.mpr h0_mem)))
      with ⟨dk, ⟨hdkX, hdkU⟩, hdk0⟩
    rcases mem_iUnion.mp hdkU with ⟨ik, hdkK⟩
    exact ⟨uk, ik, dk, huk, hdkX, mem_singleton_iff.not.mp hdk0, hdkK⟩
  choose uSeq iSeq dSeq hu_norm hd_cone hd_ne hd_kern using hstep
  have hd_pos : ∀ k : ℕ, 0 < ‖dSeq k‖ := fun k ↦ norm_pos_iff.mpr (hd_ne k)
  let hSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖dSeq k‖⁻¹ • dSeq k
  obtain ⟨h, hh_sph_lim, φ, hφ_mono, hh_norm, hφ_lim⟩ :=
    exists_tendsto_sphere_of_pos_norm hd_pos (fun _ ↦ rfl)
  obtain ⟨i₀, ψ, hψ_mono, hψ_eq⟩ := exists_strictMono_const_coord (fun k ↦ iSeq (φ k))
  let sub : ℕ → ℕ := φ ∘ ψ
  have hsub_mono : StrictMono sub := hφ_mono.comp hψ_mono
  have hh_tend : Tendsto (fun k ↦ hSeq (sub k)) atTop (𝓝 h) := hφ_lim.comp hψ_mono.tendsto_atTop
  have hh_cone : h ∈ asymptoticCone ℝ X := isClosed_asymptoticCone.mem_of_tendsto hh_tend <|
    Eventually.of_forall fun k ↦
      (smul_mem_asymptoticCone_iff (inv_pos.mpr (hd_pos (sub k)))).mpr (hd_cone (sub k))
  let φ₀ : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ (f x i₀ : EReal)
  have hprop : IsProperPotential φ₀ := ⟨fun x ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hlsc₀ : LowerSemicontinuous φ₀ :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous (hf_lsc i₀)
      fun _ _ hab ↦ EReal.coe_le_coe_iff.mpr hab
  have hinner_tend :
      Tendsto (fun k ↦ inner ℝ (uSeq (sub k) i₀) (hSeq (sub k))) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (((tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop).comp hsub_mono.tendsto_atTop)
    calc ‖inner ℝ (uSeq (sub k) i₀) (hSeq (sub k))‖
        ≤ ‖uSeq (sub k) i₀‖ * ‖hSeq (sub k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖uSeq (sub k)‖ * 1 := by
          rw [hh_norm (sub k)]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) zero_le_one
      _ ≤ ((sub k : ℝ) + 1)⁻¹ := by rw [mul_one]; exact (hu_norm (sub k)).le
  have hh_kern : h ∈ qHorizonKernel φ₀ := by
    refine mem_qHorizonKernel_iff.mpr (ereal_nonpos_of_forall_pos_le fun δ hδ ↦ ?_)
    refine ((lowerSemicontinuous_qAsymptoticFunction hprop hlsc₀).isClosed_preimage
      (δ : EReal)).mem_of_tendsto hh_tend ?_
    filter_upwards [hinner_tend.eventually (Iio_mem_nhds hδ)] with k hk
    have hhk_kern : hSeq (sub k) ∈
        qHorizonKernel (fun x ↦ (perturbedObj f (uSeq (sub k)) x i₀ : EReal)) := by
      simpa [sub, hψ_eq k] using
        (smul_mem_qHorizonKernel_iff (inv_pos.mpr (hd_pos (sub k)))).mpr (hd_kern (sub k))
    rw [mem_qHorizonKernel_iff,
      qAsymptoticFunction_perturbedObj_coord f (uSeq (sub k)) i₀ (hSeq (sub k))] at hhk_kern
    exact (ereal_le_coe_of_sub_coe_nonpos hhk_kern).trans (EReal.coe_le_coe_iff.mpr hk.le)
  have hh_zero : h = 0 :=
    mem_singleton_iff.mp (hCQq.subset ⟨hh_cone, mem_iUnion.mpr ⟨i₀, hh_kern⟩⟩)
  rw [hh_zero, mem_sphere_zero_iff_norm, norm_zero] at hh_sph_lim; exact zero_ne_one hh_sph_lim

/-- Under closedness of `X`, componentwise lower semicontinuity, $\alpha$-robust orthant
quasiconvexity ($\alpha > 0$), and the $q$-horizon-kernel qualification condition, all
sufficiently small linear perturbations `perturbedObj f u` remain bounded from below on `X`. -/
theorem exists_pos_isBoundedBelowOn_perturbedObj_of_qHorizonKernel_iUnion [NeZero m]
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i)) {α : ℝ} (hα : 0 < α)
    (hf_rob : IsOrthantRobustlyQuasiconvex α f)
    (hCQq : asymptoticCone ℝ X ∩
      (⋃ i : Fin m, qHorizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    ∃ ε > 0, ∀ u : Fin m → EuclideanSpace ℝ (Fin n), ‖u‖ < ε →
      IsBoundedBelowOn X (perturbedObj f u) := by
  rcases exists_pos_perturbed_qHorizonKernel_iUnion_eq_singleton_zero hX_ne hf_lsc hCQq with
    ⟨ε₁, hε₁, hpers⟩
  refine ⟨min ε₁ α, lt_min hε₁ hα, fun u hu ↦ ?_⟩
  have hu_lsc : ∀ i, LowerSemicontinuous (fun x ↦ perturbedObj f u x i) := fun i ↦ by
    rw [funext fun x ↦ perturbedObj_apply f u x i]
    exact (hf_lsc i).add (innerSL ℝ (u i)).continuous.neg.lowerSemicontinuous
  have hαu : 0 < α - ‖u‖ := sub_pos.mpr (lt_of_lt_of_le hu (min_le_right ε₁ α))
  have hCQu := hpers u (lt_of_lt_of_le hu (min_le_left ε₁ α))
  rw [iUnion_congr fun i ↦ qHorizonKernel_coord_eq_horizonKernel_of_isOrthantRobustlyQuasiconvex
    hαu hu_lsc (isOrthantRobustlyQuasiconvex_perturbedObj hf_rob u) i] at hCQu
  exact isBoundedBelowOn_of_horizonKernel_iUnion hX_cl hX_ne hu_lsc hCQu

/-- Under convexity and closedness of `X`, componentwise lower semicontinuity, $\alpha$-robust
orthant quasiconvexity ($\alpha > 0$), and the $q$-horizon-kernel qualification condition, the
perturbed weak Pareto solution set is nonempty and compact for all sufficiently small `u`. -/
theorem exists_pos_nonempty_isCompact_perturbedSol_of_qHorizonKernel_iUnion [NeZero m]
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i)) {α : ℝ} (hα : 0 < α)
    (hf_rob : IsOrthantRobustlyQuasiconvex α f)
    (hCQq : asymptoticCone ℝ X ∩
      (⋃ i : Fin m, qHorizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    ∃ ε > 0, ∀ u : Fin m → EuclideanSpace ℝ (Fin n), ‖u‖ < ε →
      (perturbedWeakParetoSolSet X f u).Nonempty ∧
        IsCompact (perturbedWeakParetoSolSet X f u) := by
  rcases exists_pos_perturbed_qHorizonKernel_iUnion_eq_singleton_zero hX_ne hf_lsc hCQq with
    ⟨ε₁, hε₁, hpers⟩
  refine ⟨min ε₁ α, lt_min hε₁ hα, fun u hu ↦ ?_⟩
  have hu_lsc : ∀ i, LowerSemicontinuous (fun x ↦ perturbedObj f u x i) := fun i ↦ by
    rw [funext fun x ↦ perturbedObj_apply f u x i]
    exact (hf_lsc i).add (innerSL ℝ (u i)).continuous.neg.lowerSemicontinuous
  rw [perturbedWeakParetoSolSet_def]
  exact (weakParetoSolSet_nonempty_and_isCompact_iff_qHorizonKernel_iUnion hX_cl hX_ne hX_conv
    hu_lsc (sub_pos.mpr (lt_of_lt_of_le hu (min_le_right ε₁ α)))
    (isOrthantRobustlyQuasiconvex_perturbedObj hf_rob u)).mpr
    (hpers u (lt_of_lt_of_le hu (min_le_left ε₁ α)))

private lemma exists_strictMono_norm_ge_of_not_isBounded_range
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hunbdd : ¬ Bornology.IsBounded (Set.range xSeq)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖xSeq (φ k)‖ := by
  have hex : ∀ (N : ℕ) (R : ℝ), ∃ j > N, R ≤ ‖xSeq j‖ := fun N R ↦ by
    by_contra! hlt
    refine hunbdd (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ?_)
    have hne_r : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    let B : ℝ := (Finset.range (N + 1)).sup' hne_r (fun i ↦ ‖xSeq i‖)
    refine ⟨max R B, ?_⟩; rintro _ ⟨j, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hj : j ≤ N
    · exact (Finset.le_sup' (fun i ↦ ‖xSeq i‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right R B)
    · exact (hlt j (Nat.lt_of_not_ge hj)).le.trans (le_max_left R B)
  let step : ℕ → ℕ := fun k ↦ Nat.recOn k (Classical.choose (hex 0 1))
    (fun m prev ↦ Classical.choose (hex prev ((m : ℝ) + 2)))
  refine ⟨step, strictMono_nat_of_lt_succ fun k ↦
      (Classical.choose_spec (hex (step k) ((k : ℝ) + 2))).1, fun k ↦ ?_⟩
  cases k with
  | zero => dsimp [step]; simpa using (Classical.choose_spec (hex 0 1)).2
  | succ m =>
    have h := (Classical.choose_spec (hex (step m) ((m : ℝ) + 2))).2
    push_cast; linarith

/-- Under closedness of `X`, componentwise lower semicontinuity, $\alpha$-robust orthant
quasiconvexity ($\alpha > 0$), and the $q$-horizon-kernel qualification condition, the perturbed
weak Pareto solution mapping is upper semicontinuous at `0`. -/
theorem isSetValuedUscAt_perturbedWeakParetoSolSet_zero_of_qHorizonKernel_iUnion
    (hX_cl : IsClosed X) (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    {α : ℝ} (hα : 0 < α) (hf_rob : IsOrthantRobustlyQuasiconvex α f)
    (hCQq : asymptoticCone ℝ X ∩
      (⋃ i : Fin m, qHorizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    IsSetValuedUscAt (perturbedWeakParetoSolSet X f) 0 := by
  by_contra hnot; rw [isSetValuedUscAt_iff_isOpen] at hnot; push Not at hnot
  rcases hnot with ⟨U, hU_open, hSol_sub_U, hbad⟩
  have hstep : ∀ k : ℕ, ∃ (uk : Fin m → EuclideanSpace ℝ (Fin n))
      (xk : EuclideanSpace ℝ (Fin n)), ‖uk‖ < ((k : ℝ) + 1)⁻¹ ∧
        xk ∈ perturbedWeakParetoSolSet X f uk ∧ xk ∉ U := fun k ↦ by
    rcases hbad (Metric.ball 0 (((k : ℝ) + 1)⁻¹)) (Metric.ball_mem_nhds 0 (by positivity)) with
      ⟨uk, huk, hnot_sub⟩
    rcases not_subset.mp hnot_sub with ⟨xk, hxkW, hxkU⟩
    exact ⟨uk, xk, by simpa using huk, hxkW, hxkU⟩
  choose uSeq xSeq hu_norm hxW hx_notU using hstep
  have hu_tend : Tendsto uSeq atTop (𝓝 0) := squeeze_zero_norm (fun k ↦ (hu_norm k).le)
    ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
  by_cases hbdd : Bornology.IsBounded (Set.range xSeq)
  · rcases (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).isSeqCompact
      (fun k ↦ subset_closure (mem_range_self k)) with ⟨xBar, _, φ, hφ_mono, hφ_lim⟩
    have hxBar_sol := isSetValuedClosedAt_iff.mp
      (isSetValuedClosedAt_perturbedWeakParetoSolSet_zero hX_cl hf_lsc)
      (uSeq ∘ φ) (xSeq ∘ φ) xBar (hu_tend.comp hφ_mono.tendsto_atTop) hφ_lim (fun k ↦ hxW (φ k))
    exact hU_open.isClosed_compl.mem_of_tendsto hφ_lim
      (Eventually.of_forall fun k ↦ hx_notU (φ k)) (hSol_sub_U hxBar_sol)
  · obtain ⟨φ₁, hφ₁_mono, hφ₁_norm⟩ := exists_strictMono_norm_ge_of_not_isBounded_range hbdd
    have hpos₁ : ∀ k : ℕ, 0 < ‖xSeq (φ₁ k)‖ := fun k ↦ lt_of_lt_of_le (by positivity) (hφ₁_norm k)
    obtain ⟨d, hd_sph, φ₂, hφ₂_mono, _, hφ₂_lim⟩ :=
      exists_tendsto_sphere_of_pos_norm hpos₁ (fun _ ↦ rfl)
    let y₀ : EuclideanSpace ℝ (Fin n) := xSeq 0
    have hy₀X : y₀ ∈ X :=
      weakParetoSolSet_subset X _ (mem_perturbedWeakParetoSolSet_iff.mp (hxW 0))
    choose iSeq hi_le using fun k : ℕ ↦ (mem_weakParetoSolSet_iff_exists_le.mp
      (mem_perturbedWeakParetoSolSet_iff.mp (hxW (φ₁ (φ₂ k))))).2 y₀ hy₀X
    obtain ⟨i₀, ψ, hψ_mono, hψ_eq⟩ := exists_strictMono_const_coord iSeq
    let sub : ℕ → ℕ := φ₁ ∘ φ₂ ∘ ψ
    have hsub_mono : StrictMono sub := hφ₁_mono.comp (hφ₂_mono.comp hψ_mono)
    let tSeq : ℕ → ℝ := fun k ↦ ‖xSeq (sub k)‖
    have ht_tend : Tendsto tSeq atTop atTop := tendsto_atTop_mono (fun k ↦ hφ₁_norm (φ₂ (ψ k)))
      (((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).comp
        hφ₂_mono.tendsto_atTop).comp hψ_mono.tendsto_atTop)
    have hd_tend : Tendsto (fun k ↦ (tSeq k)⁻¹ • xSeq (sub k)) atTop (𝓝 d) :=
      hφ₂_lim.comp hψ_mono.tendsto_atTop
    have hd_cone : d ∈ asymptoticCone ℝ X := mem_asymptoticCone_iff_seq.mpr
      ⟨tSeq, fun k ↦ xSeq (sub k),
        fun k ↦ weakParetoSolSet_subset X _ (mem_perturbedWeakParetoSolSet_iff.mp (hxW (sub k))),
        ht_tend, hd_tend⟩
    have hu_sub_tend : Tendsto (fun k ↦ uSeq (sub k)) atTop (𝓝 0) :=
      hu_tend.comp hsub_mono.tendsto_atTop
    have hray_le : ∀ t : ℝ, 0 < t → f (y₀ + t • d) i₀ ≤ f y₀ i₀ := fun t ht ↦ by
      let wSeq : ℕ → EuclideanSpace ℝ (Fin n) :=
        fun k ↦ (1 - t * (tSeq k)⁻¹) • y₀ + (t * (tSeq k)⁻¹) • xSeq (sub k)
      have hw_tend : Tendsto wSeq atTop (𝓝 (y₀ + t • d)) := by
        have h1 : Tendsto (fun k ↦ (1 - t * (tSeq k)⁻¹) • y₀) atTop (𝓝 y₀) := by
          have h0 : Tendsto (fun k ↦ 1 - t * (tSeq k)⁻¹) atTop (𝓝 (1 : ℝ)) := by
            simpa using tendsto_const_nhds.sub (ht_tend.inv_tendsto_atTop.const_mul t)
          simpa using h0.smul_const y₀
        have heq : (fun k ↦ (t * (tSeq k)⁻¹) • xSeq (sub k)) =
            fun k ↦ t • ((tSeq k)⁻¹ • xSeq (sub k)) := funext fun _ ↦ mul_smul _ _ _
        exact h1.add (heq ▸ hd_tend.const_smul t)
      refine le_of_perturbed_le_tendsto (hf_lsc i₀) hu_sub_tend hw_tend ?_
      filter_upwards [hu_sub_tend.eventually (Metric.ball_mem_nhds 0 hα),
        ht_tend.eventually_gt_atTop t] with k huk htk
      have hqc := isOrthantQuasiconvex_iff_forall_quasiconvexOn.mp
        (hf_rob.perturbedObj (by simpa using huk)) i₀
      have hθ_pos : 0 < t * (tSeq k)⁻¹ := mul_pos ht (inv_pos.mpr (lt_trans ht htk))
      have hθ_lt : t * (tSeq k)⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one (lt_trans ht htk)]
      have hstep_qc := (quasiconvexOn_iff_le_max.mp hqc).2 (mem_univ y₀)
        (mem_univ (xSeq (sub k))) (sub_nonneg.mpr hθ_lt.le) hθ_pos.le (sub_add_cancel 1 _)
      exact hstep_qc.trans (max_le le_rfl (by simpa [sub, hψ_eq k] using hi_le (ψ k)))
    have hd_kern : d ∈ qHorizonKernel (fun x ↦ (f x i₀ : EReal)) := by
      rw [qHorizonKernel_coord_eq_horizonKernel_of_isOrthantRobustlyQuasiconvex
        hα hf_lsc hf_rob i₀]
      have hs : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      have hd_seq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • y₀ + d) atTop (𝓝 d) := by
        simpa using (hs.inv_tendsto_atTop.smul_const y₀).add_const d
      exact mem_horizonKernel_of_seq_le_const (fun k ↦ by positivity) hs hd_seq fun k ↦ by
        have hk : 0 < (k : ℝ) + 1 := by positivity
        simpa [smul_add, smul_smul, mul_inv_cancel₀ hk.ne'] using hray_le ((k : ℝ) + 1) hk
    have hd_zero : d = 0 :=
      mem_singleton_iff.mp (hCQq.subset ⟨hd_cone, mem_iUnion.mpr ⟨i₀, hd_kern⟩⟩)
    rw [hd_zero, mem_sphere_zero_iff_norm, norm_zero] at hd_sph; exact zero_ne_one hd_sph

/-- Combined linear-perturbation stability for proper componentwise lower semicontinuous
$\alpha$-robustly orthant-quasiconvex vector optimization problems ($\alpha > 0$) under the
$q$-horizon-kernel qualification condition. -/
theorem exists_pos_robustly_quasiconvex_perturbation_stability [NeZero m]
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i)) {α : ℝ} (hα : 0 < α)
    (hf_rob : IsOrthantRobustlyQuasiconvex α f)
    (hCQq : asymptoticCone ℝ X ∩
      (⋃ i : Fin m, qHorizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    (∃ ε > 0, ∀ u : Fin m → EuclideanSpace ℝ (Fin n), ‖u‖ < ε →
      IsBoundedBelowOn X (perturbedObj f u) ∧
      (perturbedWeakParetoSolSet X f u).Nonempty ∧
      IsCompact (perturbedWeakParetoSolSet X f u)) ∧
    painleveOuterLimit (perturbedWeakParetoSolSet X f) 0 ⊆ perturbedWeakParetoSolSet X f 0 ∧
    IsSetValuedClosedAt (perturbedWeakParetoSolSet X f) 0 ∧
    IsSetValuedUscAt (perturbedWeakParetoSolSet X f) 0 := by
  rcases exists_pos_isBoundedBelowOn_perturbedObj_of_qHorizonKernel_iUnion
    hX_cl hX_ne hf_lsc hα hf_rob hCQq with ⟨ε₁, hε₁, hA⟩
  rcases exists_pos_nonempty_isCompact_perturbedSol_of_qHorizonKernel_iUnion
    hX_cl hX_ne hX_conv hf_lsc hα hf_rob hCQq with ⟨ε₂, hε₂, hB⟩
  exact ⟨⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u hu ↦
      ⟨hA u (lt_of_lt_of_le hu (min_le_left _ _)),
        hB u (lt_of_lt_of_le hu (min_le_right _ _))⟩⟩,
    painleveOuterLimit_perturbedWeakParetoSolSet_zero_subset hX_cl hf_lsc,
    isSetValuedClosedAt_perturbedWeakParetoSolSet_zero hX_cl hf_lsc,
    isSetValuedUscAt_perturbedWeakParetoSolSet_zero_of_qHorizonKernel_iUnion
      hX_cl hf_lsc hα hf_rob hCQq⟩

/-! ### Lower Semicontinuity at Zero and Necessary $q$-Horizon-Kernel Intersection -/

/-- When `perturbedWeakParetoSolSet X f 0` is a singleton and the $q$-horizon-kernel qualification
condition holds for a componentwise lower semicontinuous $\alpha$-robustly orthant-quasiconvex
mapping ($\alpha > 0$) on a closed convex set `X`, the perturbed weak Pareto solution mapping is
lower semicontinuous at `0`. -/
theorem isSetValuedLscAt_perturbedWeakParetoSolSet_zero_of_singleton_qHorizonKernel [NeZero m]
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i)) {α : ℝ} (hα : 0 < α)
    (hf_rob : IsOrthantRobustlyQuasiconvex α f)
    (hsing : ∃ x₀, perturbedWeakParetoSolSet X f 0 = {x₀})
    (hCQq : asymptoticCone ℝ X ∩
      (⋃ i : Fin m, qHorizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    IsSetValuedLscAt (perturbedWeakParetoSolSet X f) 0 := by
  rcases hsing with ⟨x₀, hx₀_eq⟩
  have hx₀W : x₀ ∈ weakParetoSolSet X f := by rw [← perturbedWeakParetoSolSet_zero, hx₀_eq]; rfl
  rcases exists_pos_nonempty_isCompact_perturbedSol_of_qHorizonKernel_iUnion
    hX_cl ⟨x₀, weakParetoSolSet_subset X f hx₀W⟩ hX_conv hf_lsc hα hf_rob hCQq with
    ⟨ε, hε, hne_sol⟩
  have husc := isSetValuedUscAt_perturbedWeakParetoSolSet_zero_of_qHorizonKernel_iUnion
    hX_cl hf_lsc hα hf_rob hCQq
  refine isSetValuedLscAt_iff_isOpen.mpr ⟨⟨x₀, by rw [hx₀_eq]; rfl⟩, fun V hV_open hV_inter ↦ ?_⟩
  rcases hV_inter with ⟨z, hz_sol, hzV⟩
  rw [hx₀_eq, mem_singleton_iff] at hz_sol; subst hz_sol
  rcases (isSetValuedUscAt_iff_isOpen.mp husc) V hV_open
    (by rw [hx₀_eq, singleton_subset_iff]; exact hzV) with ⟨U₁, hU₁, hU₁_sub⟩
  refine ⟨U₁ ∩ Metric.ball 0 ε, Filter.inter_mem hU₁ (Metric.ball_mem_nhds 0 hε), fun u hu ↦ ?_⟩
  rcases (hne_sol u (by simpa using hu.2)).1 with ⟨y, hy⟩
  exact ⟨y, hy, hU₁_sub u hu.1 hy⟩

/-- Lower semicontinuity of `perturbedWeakParetoSolSet X f` at `0` on a closed convex set `X`
forces `asymptoticCone ℝ X` to intersect the intersection of the coordinate $q$-horizon kernels
only at `0`. -/
theorem asymptoticCone_inter_iInter_qHorizonKernel_eq_singleton_zero_of_lscAt [NeZero m]
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (hlsc : IsSetValuedLscAt (perturbedWeakParetoSolSet X f) 0) :
    asymptoticCone ℝ X ∩ (⋂ i : Fin m, qHorizonKernel (fun x ↦ (f x i : EReal))) = {0} := by
  rcases hlsc.nonempty with ⟨xBar, hxBar⟩
  rw [perturbedWeakParetoSolSet_zero] at hxBar
  have hxBarX : xBar ∈ X := weakParetoSolSet_subset X f hxBar
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨zero_mem_asymptoticCone.mpr ⟨xBar, hxBarX⟩,
    mem_iInter.mpr fun _ ↦ zero_mem_qHorizonKernel _⟩)
  rintro d ⟨hdX, hdI⟩; rw [mem_singleton_iff]; by_contra hd0
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  rcases (isSetValuedLscAt_iff_isOpen.mp hlsc).2 Set.univ isOpen_univ
    ⟨xBar, by rw [perturbedWeakParetoSolSet_zero]; exact hxBar, mem_univ xBar⟩ with ⟨U, hU, hU_ne⟩
  let uSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k _ ↦ ((k : ℝ) + 1)⁻¹ • d
  have hu_tend : Tendsto uSeq atTop (𝓝 0) := tendsto_pi_nhds.mpr fun _ ↦ by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using hinv.smul_const d
  rcases (hu_tend.eventually hU).exists with ⟨k, hkU⟩
  rcases hU_ne (uSeq k) hkU with ⟨z, hzW, _⟩
  let ck : ℝ := ((k : ℝ) + 1)⁻¹ * ‖d‖ ^ 2
  have hck_pos : 0 < ck := mul_pos (by positivity) (sq_pos_of_pos hd_pos)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin m ↦ perturbedObj f (uSeq k) xBar i - perturbedObj f (uSeq k) z i)
  let t : ℝ := (max M 0 + 1) / ck
  have ht_pos : 0 < t := div_pos (by positivity) hck_pos
  have hxtX : xBar + t • d ∈ X :=
    (mem_asymptoticCone_iff_of_convex_isClosed hX_conv hX_cl hxBarX).mp hdX t ht_pos.le
  refine (mem_weakParetoSolSet_iff_forall_not_lt.mp
    (mem_perturbedWeakParetoSolSet_iff.mp hzW)).2 (xBar + t • d) hxtX fun i ↦ ?_
  have hfi : f (xBar + t • d) i ≤ f xBar i :=
    mem_qHorizonKernel_coe_iff.mp (mem_iInter.mp hdI i) xBar t ht_pos
  have hin : inner ℝ (uSeq k i) (xBar + t • d) = inner ℝ (uSeq k i) xBar + t * ck := by
    dsimp [uSeq, ck]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hM_le : perturbedObj f (uSeq k) xBar i - perturbedObj f (uSeq k) z i ≤ M :=
    Finset.le_sup' (fun j : Fin m ↦ perturbedObj f (uSeq k) xBar j - perturbedObj f (uSeq k) z j)
      (Finset.mem_univ i)
  have htck : t * ck = max M 0 + 1 := div_mul_cancel₀ _ hck_pos.ne'
  simp only [perturbedObj_apply] at hM_le ⊢; linarith [le_max_left M 0]

end PerturbationStability

/-! ### Nonconvex Robustly Quasiconvex Multiobjective Stability Witness -/

section NonconvexRobustWitness

/-- Concrete continuous nonconvex `1`-robustly orthant-quasiconvex bi-objective mapping
`x ↦ (2 * |x 0| + min |x 0| 1, 2 * |x 0| + min |x 0| 1)` on `EuclideanSpace ℝ (Fin 1)`. -/
def nonconvexRobustObj (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * |x 0| + min |x 0| 1, 2 * |x 0| + min |x 0| 1]
theorem nonconvexRobustObj_def :
    nonconvexRobustObj = fun x : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 ![2 * |x 0| + min |x 0| 1, 2 * |x 0| + min |x 0| 1] := by rfl
@[simp, grind =] theorem nonconvexRobustObj_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    nonconvexRobustObj x i = 2 * |x 0| + min |x 0| 1 := by fin_cases i <;> rfl

/-- Each coordinate of `nonconvexRobustObj` is lower semicontinuous. -/
theorem lowerSemicontinuous_nonconvexRobustObj_coord (i : Fin 2) :
    LowerSemicontinuous (fun x ↦ nonconvexRobustObj x i) := by
  rw [funext fun x ↦ nonconvexRobustObj_apply x i]
  have hc_abs : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) :=
    continuous_abs.comp (PiLp.continuous_apply 2 _ 0)
  exact ((continuous_const.mul hc_abs).add (hc_abs.min continuous_const)).lowerSemicontinuous

/-- `nonconvexRobustObj` is `1`-robustly orthant-quasiconvex. -/
theorem isOrthantRobustlyQuasiconvex_nonconvexRobustObj :
    IsOrthantRobustlyQuasiconvex 1 nonconvexRobustObj := by
  refine isOrthantRobustlyQuasiconvex_iff_forall_quasiconvexOn.mpr fun i v hv ↦ ?_
  have hv_norm : ‖v‖ < 1 := by simpa using hv
  have hv_le : |v 0| ≤ 1 := ((show |v 0| ≤ ‖v‖ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0)).trans hv_norm.le
  rcases abs_le.mp hv_le with ⟨hv_low, hv_high⟩
  let φ : ℝ → ℝ := fun t ↦ 2 * |t| + min |t| 1 + v 0 * t
  have hmono_pos : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → φ s ≤ φ t := fun s t hs hst ↦ by
    dsimp [φ]; rw [abs_of_nonneg hs, abs_of_nonneg (hs.trans hst)]
    linarith [mul_le_mul_of_nonneg_left hst (by linarith : 0 ≤ 2 + v 0), min_le_min_right 1 hst]
  have hanti_neg : ∀ ⦃s t : ℝ⦄, s ≤ t → t ≤ 0 → φ t ≤ φ s := fun s t hst ht ↦ by
    dsimp [φ]; rw [abs_of_nonpos (hst.trans ht), abs_of_nonpos ht]
    linarith [mul_le_mul_of_nonpos_left hst (by linarith : v 0 - 2 ≤ 0),
      min_le_min_right 1 (neg_le_neg hst)]
  rw [quasiconvexOn_iff_le_max]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have heq : ∀ z : EuclideanSpace ℝ (Fin 1), nonconvexRobustObj z i + inner ℝ v z = φ (z 0) :=
    fun z ↦ by simp [φ, nonconvexRobustObj_apply, PiLp.inner_apply, mul_comm]
  rw [heq, heq, heq, show (a • x + b • y) 0 = a * x 0 + b * y 0 by simp [smul_eq_mul]]
  rcases le_total 0 (a * x 0 + b * y 0) with hnn | hnp
  · have hle_max : a * x 0 + b * y 0 ≤ max (x 0) (y 0) := calc
      a * x 0 + b * y 0 ≤ a * max (x 0) (y 0) + b * max (x 0) (y 0) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = max (x 0) (y 0) := by linear_combination max (x 0) (y 0) * hab
    refine (hmono_pos hnn hle_max).trans ?_
    rcases le_total (x 0) (y 0) with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _
  · have hge_min : min (x 0) (y 0) ≤ a * x 0 + b * y 0 := calc
      min (x 0) (y 0) = a * min (x 0) (y 0) + b * min (x 0) (y 0) := by
        linear_combination -min (x 0) (y 0) * hab
      _ ≤ a * x 0 + b * y 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    refine (hanti_neg hge_min hnp).trans ?_
    rcases le_total (x 0) (y 0) with h | h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_max_right _ _

/-- `nonconvexRobustObj` is not orthant-convex, strictly separating the $\alpha$-robustly
quasiconvex class from the componentwise convex class. -/
theorem not_isOrthantConvex_nonconvexRobustObj : ¬ IsOrthantConvex nonconvexRobustObj := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  have hmid := (isOrthantConvex_iff_forall_convexOn.mp hconv 0).2 (mem_univ x) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hx : nonconvexRobustObj x 0 = 0 := by simp [x]
  have hy : nonconvexRobustObj y 0 = 5 := by rw [nonconvexRobustObj_apply]; dsimp [y]; norm_num
  have hxy : nonconvexRobustObj ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 = 3 := by
    have h0 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 = 1 := by simp [x, y]
    rw [nonconvexRobustObj_apply, h0]; norm_num
  simp only [smul_eq_mul] at hmid; linarith

/-- The unperturbed weak Pareto solution set of `nonconvexRobustObj` on `nonnegHalflineSet` is the
singleton `{0}`. -/
theorem perturbedWeakParetoSolSet_nonconvexRobustObj_zero :
    perturbedWeakParetoSolSet nonnegHalflineSet nonconvexRobustObj 0 = {0} := by
  rw [perturbedWeakParetoSolSet_zero]; ext x; rw [mem_singleton_iff]
  constructor
  · intro hx
    have hx_nn : 0 ≤ x 0 := mem_nonnegHalflineSet_iff.mp (weakParetoSolSet_subset _ _ hx)
    by_contra hx0
    have hx0_pos : 0 < x 0 :=
      lt_of_le_of_ne hx_nn fun h ↦ hx0 (by ext i; fin_cases i; simpa using h.symm)
    refine (mem_weakParetoSolSet_iff_forall_not_lt.mp hx).2 0 (by simp) fun i ↦ ?_
    rw [nonconvexRobustObj_apply, nonconvexRobustObj_apply]
    simp only [PiLp.zero_apply, abs_zero, mul_zero, min_eq_left zero_le_one, add_zero,
      abs_of_pos hx0_pos]
    linarith [le_min hx0_pos.le zero_le_one]
  · rintro rfl
    refine mem_weakParetoSolSet_iff_exists_le.mpr ⟨by simp, fun y _ ↦ ⟨0, ?_⟩⟩
    rw [nonconvexRobustObj_apply, nonconvexRobustObj_apply]
    simp only [PiLp.zero_apply, abs_zero, mul_zero, min_eq_left zero_le_one, add_zero]
    linarith [abs_nonneg (y 0), le_min (abs_nonneg (y 0)) zero_le_one]

/-- On `nonnegHalflineSet`, the asymptotic cone meets the union of the coordinate $q$-horizon
kernels of `nonconvexRobustObj` only at `0`. -/
theorem asymptoticCone_inter_qHorizonKernel_nonconvexRobustObj :
    asymptoticCone ℝ nonnegHalflineSet ∩
      (⋃ i : Fin 2, qHorizonKernel (fun x ↦ (nonconvexRobustObj x i : EReal))) = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨zero_mem_asymptoticCone.mpr nonnegHalflineSet_nonempty,
      mem_iUnion.mpr ⟨0, zero_mem_qHorizonKernel _⟩⟩)
  rintro d ⟨_, hdU⟩; rw [mem_singleton_iff]; by_contra hd0
  rcases mem_iUnion.mp hdU with ⟨i, hdi⟩
  have hstep := mem_qHorizonKernel_coe_iff.mp hdi 0 1 one_pos
  rw [nonconvexRobustObj_apply, nonconvexRobustObj_apply, zero_add, one_smul] at hstep
  simp only [PiLp.zero_apply, abs_zero, mul_zero, min_eq_left zero_le_one, add_zero] at hstep
  have hd_pos : 0 < |d 0| := abs_pos.mpr fun h ↦ hd0 (by ext j; fin_cases j; simpa using h)
  linarith [le_min hd_pos.le zero_le_one]

/-- Jointly instantiating the upper and lower semicontinuity theorems on the unbounded nonconvex
`1`-robustly orthant-quasiconvex witness yields full set-valued continuity of
`perturbedWeakParetoSolSet nonnegHalflineSet nonconvexRobustObj` at `0`. -/
theorem isSetValuedContinuousAt_perturbedWeakParetoSolSet_nonconvexRobustObj :
    IsSetValuedContinuousAt (perturbedWeakParetoSolSet nonnegHalflineSet nonconvexRobustObj) 0 :=
  isSetValuedContinuousAt_iff.mpr
    ⟨isSetValuedUscAt_perturbedWeakParetoSolSet_zero_of_qHorizonKernel_iUnion
        isClosed_nonnegHalflineSet lowerSemicontinuous_nonconvexRobustObj_coord zero_lt_one
        isOrthantRobustlyQuasiconvex_nonconvexRobustObj
        asymptoticCone_inter_qHorizonKernel_nonconvexRobustObj,
      isSetValuedLscAt_perturbedWeakParetoSolSet_zero_of_singleton_qHorizonKernel
        isClosed_nonnegHalflineSet convex_nonnegHalflineSet
        lowerSemicontinuous_nonconvexRobustObj_coord zero_lt_one
        isOrthantRobustlyQuasiconvex_nonconvexRobustObj
        ⟨0, perturbedWeakParetoSolSet_nonconvexRobustObj_zero⟩
        asymptoticCone_inter_qHorizonKernel_nonconvexRobustObj⟩

end NonconvexRobustWitness

end Papers.arxiv_2502_17974
