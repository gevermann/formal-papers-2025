module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.VClosedPlanar

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# General-Dimension $V$-Closed Subset-Sum Theorem (`arXiv:2512.03273`, Sections 2–3)

Formalizes the convex-geometric characterizations and main subset-sum theorem `\label{th:vclos}`
from Sections 1–3 of Imre Bárány and Jeck Lim, *"Balancing games on unbounded sets"*
(`arXiv:2512.03273`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_03273.nonempty_extremePoints_iff_no_line` (`main.tex:134`).
- `Papers.arxiv_2512_03273.zonotope_vadd_subset_of_mem_toExposed`,
  `Papers.arxiv_2512_03273.vadd_subsetSums_subset_of_mem_toExposed`,
  `Papers.arxiv_2512_03273.exists_vadd_subsetSums_of_isExposed` (`main.tex:215, 283-305`).
- `Papers.arxiv_2512_03273.mem_of_isClosed_of_mem_extremePoints_closure_convexHull`,
  `Papers.arxiv_2512_03273.exists_vadd_zonotope_subset_of_mem_extremePoints`,
  `Papers.arxiv_2512_03273.exists_vadd_subsetSums_of_mem_extremePoints`,
  `Papers.arxiv_2512_03273.th_vclos_pi`, `Papers.arxiv_2512_03273.th_vclos_euclidean`
  (`\label{th:vclos}`, `main.tex:136-137, 215-221`).
- `Papers.arxiv_2512_03273.not_exists_vadd_subsetSums_strip_fin_two` (`main.tex:139-140`).

## Source correspondence

Formalizes Section 1 (`\label{th:vclos}` and Figure 1 left), Section 2 (extreme-point existence
and extreme-to-exposed reduction), and Section 3 (general case `n > 2`) of
`main.tex` (`arXiv:2512.03273`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset Filter Topology
open scoped Pointwise RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section LineFreeExtreme

private lemma closure_convexHull_image_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (T : Set E) :
    _root_.closure (convexHull ℝ (e '' T)) = e '' _root_.closure (convexHull ℝ T) := by
  rw [show (e : E → F) '' T = e.toLinearMap '' T from rfl, ← e.toLinearMap.image_convexHull T,
    show (e.toLinearMap : E → F) '' convexHull ℝ T = e.toHomeomorph '' convexHull ℝ T from rfl,
    show (e : E → F) '' _root_.closure (convexHull ℝ T) =
      e.toHomeomorph '' _root_.closure (convexHull ℝ T) from rfl, ← e.toHomeomorph.image_closure]

private lemma zonotope_image_le {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [DecidableEq F] (e : E ≃ₗ[ℝ] F) (V : Finset E) :
    Convex.zonotope (V.image e) id = e '' Convex.zonotope V id := by
  rw [show V.image e = V.map e.toEquiv.toEmbedding by
      ext x
      simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv],
    Convex.zonotope_map]
  exact (Convex.image_linearMap_zonotope e.toLinearMap V id).symm

private lemma mem_extremePoints_of_exposedHalfspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (φ : E →ₗ[ℝ] ℝ) {c : ℝ} (hC_le : ∀ y ∈ C, φ y ≤ c) {x : E}
    (hx : x ∈ ({y ∈ C | φ y = c}).extremePoints ℝ) : x ∈ C.extremePoints ℝ := by
  rw [mem_extremePoints_iff_forall_segment] at hx ⊢
  refine ⟨hx.1.1, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · exact Or.inr (by simpa [show b = 1 by linarith] using hcomb)
  · rcases hb.eq_or_lt with rfl | hb_pos
    · exact Or.inl (by simpa [show a = 1 by linarith] using hcomb)
    · have hφ : a * φ x₁ + b * φ x₂ = c := by
        have h := congrArg φ hcomb
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h; linarith [hx.1.2]
      have hac : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      exact hx.2 x₁ ⟨hx₁, by nlinarith [hC_le x₁ hx₁, hC_le x₂ hx₂]⟩ x₂
        ⟨hx₂, by nlinarith [hC_le x₁ hx₁, hC_le x₂ hx₂]⟩
        ⟨a, b, ha_pos.le, hb_pos.le, hab, hcomb⟩

private lemma nonempty_extremePoints_euclidean_of_no_line :
    ∀ d : ℕ, ∀ {C : Set (EuclideanSpace ℝ (Fin d))}, C.Nonempty → IsClosed C → Convex ℝ C →
      (∀ x v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ¬ ∀ t : ℝ, x + t • v ∈ C) →
      (C.extremePoints ℝ).Nonempty
  | 0, _, ⟨x₀, hx₀⟩, _, _, _ => ⟨x₀, mem_extremePoints_iff_forall_segment.mpr
      ⟨hx₀, fun x₁ _ _ _ _ ↦ Or.inl (Subsingleton.elim x₁ x₀)⟩⟩
  | k + 1, C, ⟨x₀, hx₀⟩, hCc, hC, hnoline => by
    have he₀ : (PiLp.single 2 (0 : Fin (k + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 :=
      fun h ↦ by simpa [PiLp.single_eq_same] using congrArg (· (0 : Fin (k + 1))) h
    obtain ⟨z, hzC⟩ : ∃ z : EuclideanSpace ℝ (Fin (k + 1)), z ∉ C := by_contra fun hall ↦ by
      push Not at hall; exact hnoline 0 _ he₀ fun _ ↦ hall _
    obtain ⟨p, hpK, hp_min⟩ := ((isCompact_closedBall z ‖x₀ - z‖).inter_left hCc).exists_isMinOn
      ⟨x₀, hx₀, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
      (by fun_prop : ContinuousOn (fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦ ‖y - z‖ ^ 2) _)
    have hp_all (y) (hyC : y ∈ C) : ‖p - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
      by_cases hyK : y ∈ C ∩ Metric.closedBall z ‖x₀ - z‖
      · exact hp_min hyK
      · nlinarith [norm_nonneg (p - z), norm_nonneg (x₀ - z),
          show ‖x₀ - z‖ < ‖y - z‖ by simpa [hyC, Metric.mem_closedBall, dist_eq_norm] using hyK,
          show ‖p - z‖ ≤ ‖x₀ - z‖ by simpa [Metric.mem_closedBall, dist_eq_norm] using hpK.2]
    have hzp_ne : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hzC (h ▸ hpK.1)
    have hsupport (y) (hyC : y ∈ C) : ⟪z - p, y⟫ ≤ ⟪z - p, p⟫ := by_contra fun hlt ↦ by
      push Not at hlt
      have hneg : ⟪p - z, y - p⟫ < 0 := by
        rw [show p - z = -(z - p) by abel, inner_neg_left, inner_sub_right]; linarith
      let t : ℝ := min 1 (-⟪p - z, y - p⟫ / (‖y - p‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) (by positivity))
      have hsq : ‖(1 - t) • p + t • y - z‖ ^ 2 =
          ‖p - z‖ ^ 2 + 2 * t * ⟪p - z, y - p⟫ + t ^ 2 * ‖y - p‖ ^ 2 := by
        rw [show (1 - t) • p + t • y - z = (p - z) + t • (y - p) by
            rw [sub_smul, one_smul, smul_sub]; abel,
          norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_smul_right]; ring
      have hdiv : t * ‖y - p‖ ^ 2 ≤ -⟪p - z, y - p⟫ :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht_pos.le).trans
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
            (div_mul_cancel₀ _ (by positivity)))
      have hquad := hp_all _ (hC hpK.1 hyC (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le
        (sub_add_cancel 1 t))
      rw [hsq] at hquad; nlinarith
    let f : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ (z - p)
    have hf_apply (y) : f y = ⟪z - p, y⟫ := InnerProductSpace.toDual_apply_apply
    have hf_ne : f.toLinearMap ≠ 0 := fun h0 ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hzp_ne)
      (by simpa [hf_apply, real_inner_self_eq_norm_sq] using
        congrArg (fun g : _ →ₗ[ℝ] ℝ ↦ g (z - p)) h0)
    have hker_dim : Module.finrank ℝ (LinearMap.ker f.toLinearMap) = k := by
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf_ne
      simp only [finrank_euclideanSpace_fin] at h; omega
    let ι : LinearMap.ker f.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [hker_dim])).toContinuousLinearEquiv
    let φ : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      { toFun := fun w ↦ p + (ι.symm w : EuclideanSpace ℝ (Fin (k + 1)))
        linear := (LinearMap.ker f.toLinearMap).subtype.comp ι.symm.toLinearMap
        map_vadd' := fun _ _ ↦ by simp; abel }
    let C' : Set (EuclideanSpace ℝ (Fin (k + 1))) := {y ∈ C | ⟪z - p, y⟫ = ⟪z - p, p⟫}
    obtain ⟨u₀, hu₀⟩ := nonempty_extremePoints_euclidean_of_no_line k
      ⟨0, by change p + ↑(ι.symm 0) ∈ C'; simp [C', hpK.1]⟩
      ((hCc.inter (isClosed_eq f.continuous continuous_const)).preimage
        (continuous_const.add (continuous_subtype_val.comp ι.symm.continuous)))
      (((show C' = C ∩ f.toLinearMap ⁻¹' {⟪z - p, p⟫} from rfl) ▸
        hC.inter ((convex_singleton _).linear_preimage f.toLinearMap)).affine_preimage φ)
      fun x v hv hline ↦ hnoline (φ x) (φ.linear v)
        (fun h0 ↦ hv (ι.symm.injective (Subtype.ext (by simpa [φ] using h0)))) fun t ↦ by
          have hm : φ (x + t • v) ∈ C := (hline t).1
          rwa [show φ (x + t • v) = φ x + t • φ.linear v by
            change p + ↑(ι.symm (x + t • v)) = (p + ↑(ι.symm x)) + t • ↑(ι.symm v)
            rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, add_assoc]] at hm
    refine ⟨φ u₀, mem_extremePoints_of_exposedHalfspace f.toLinearMap hsupport ?_⟩
    rw [mem_extremePoints_iff_forall_segment] at hu₀ ⊢
    refine ⟨hu₀.1, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hpre (y) (hy : y ∈ C') : ∃ u, φ u = y := ⟨ι ⟨y - p, by
      rw [LinearMap.mem_ker]; change f (y - p) = 0; rw [hf_apply, inner_sub_right, hy.2, sub_self]⟩,
      by simp [φ]⟩
    obtain ⟨u₁, hu₁⟩ := hpre x₁ hx₁; obtain ⟨u₂, hu₂⟩ := hpre x₂ hx₂
    have hcomb' : φ (a • u₁ + b • u₂) = φ u₀ := by
      rw [← hcomb, ← hu₁, ← hu₂]; change p + ↑(ι.symm (a • u₁ + b • u₂)) =
        a • (p + ↑(ι.symm u₁)) + b • (p + ↑(ι.symm u₂))
      rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
        smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rcases hu₀.2 u₁ (by change φ u₁ ∈ C'; rwa [hu₁]) u₂ (by change φ u₂ ∈ C'; rwa [hu₂])
      ⟨a, b, ha, hb, hab, ι.symm.injective (Subtype.ext (add_left_cancel hcomb'))⟩ with rfl | rfl
    · exact Or.inl hu₁.symm
    · exact Or.inr hu₂.symm

/-- A nonempty closed convex set `C` in a finite-dimensional real normed space has an extreme point
if and only if `C` contains no affine line (`main.tex:134`). -/
theorem nonempty_extremePoints_iff_no_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hne : C.Nonempty) (hCc : IsClosed C) (hC : Convex ℝ C) :
    (C.extremePoints ℝ).Nonempty ↔ ∀ x v : E, v ≠ 0 → ¬ ∀ t : ℝ, x + t • v ∈ C := by
  refine ⟨fun ⟨x₀, hx₀⟩ x v hv0 hline ↦ ?_, fun hnoline ↦ ?_⟩
  · have hp : x₀ + v ∈ C := by
      simpa using Set.mem_recessionCone.mp
        (mem_recessionCone_of_ray_subset hC hCc fun t _ ↦ hline t) x₀ hx₀.1 1 zero_le_one
    have hm : x₀ - v ∈ C := by
      simpa [sub_eq_add_neg] using Set.mem_recessionCone.mp (mem_recessionCone_of_ray_subset hC hCc
        fun t _ ↦ by simpa [neg_smul, ← smul_neg] using hline (-t)) x₀ hx₀.1 1 zero_le_one
    exact hv0 (add_eq_left.mp ((mem_extremePoints_iff_left.mp hx₀).2 (x₀ + v) hp (x₀ - v) hm
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_add, smul_sub]; module⟩))
  · let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
      (LinearEquiv.ofFinrankEq _ E (by simp)).toContinuousLinearEquiv
    obtain ⟨y, hy⟩ := nonempty_extremePoints_euclidean_of_no_line _ (hne.image e.symm)
      (e.symm.toHomeomorph.isClosed_image.mpr hCc) (hC.linear_image e.symm.toLinearMap)
      fun x v hv hline ↦ hnoline (e x) (e v) (fun h ↦ hv (e.injective (by simpa using h)))
        fun t ↦ by
          obtain ⟨z, hzC, hz⟩ := hline t
          rwa [show e x + t • e v = z by rw [← map_smul, ← map_add, ← hz, e.apply_symm_apply]]
    refine ⟨e y, ?_⟩
    rw [show C = e.toLinearEquiv '' (e.symm '' C) by ext z; simp,
      ← image_extremePoints e.toLinearEquiv]
    exact ⟨y, hy, rfl⟩

end LineFreeExtreme

section GeneralExposed

private lemma transport_zonotope_of_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    {V : Finset E} {T : Set E} {l : StrongDual ℝ E} {x : E}
    (hx : x ∈ l.toExposed (_root_.closure (convexHull ℝ T)))
    (huniq : ∀ y ∈ _root_.closure (convexHull ℝ T), l x ≤ l y → y = x)
    (hf : ∀ (V' : Finset F), IsNonParallel (V' : Set F) → ∀ {T' : Set F}, IsClosed T' →
      IsVClosed (V' : Set F) T' → ∀ {l' : StrongDual ℝ F} {x' : F},
      x' ∈ l'.toExposed (_root_.closure (convexHull ℝ T')) →
      (∀ y' ∈ _root_.closure (convexHull ℝ T'), l' x' ≤ l' y' → y' = x') →
      (x' - ∑ v' ∈ V'.filter (fun v' ↦ 0 < l' v'), v') +ᵥ Convex.zonotope V' id ⊆
        _root_.closure (convexHull ℝ T'))
    (hV : IsNonParallel (V : Set E)) (hTc : IsClosed T) (hT : IsVClosed (V : Set E) T) :
    let p := ∑ v ∈ V.filter (fun v ↦ 0 < l v), v
    x ∈ (x - p) +ᵥ Convex.subsetSums V id ∧
      (x - p) +ᵥ Convex.zonotope V id ⊆ _root_.closure (convexHull ℝ T) := by
  classical
  let V' : Finset F := V.image e; let T' : Set F := e '' T
  let l' : StrongDual ℝ F := l.comp e.symm.toContinuousLinearMap
  have hC' := closure_convexHull_image_cle e T
  have hx' : e x ∈ l'.toExposed (_root_.closure (convexHull ℝ T')) := by
    rw [hC']; exact ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; simpa [l'] using hx.2 y hy⟩
  have huniq' : ∀ y' ∈ _root_.closure (convexHull ℝ T'), l' (e x) ≤ l' y' → y' = e x := by
    rw [hC']; rintro _ ⟨y, hy, rfl⟩ hle; exact congrArg e (huniq y hy (by simpa [l'] using hle))
  have hsub' := hf V' (by rw [coe_image]; exact hV.image_linearEquiv e.toLinearEquiv)
    (e.toHomeomorph.isClosed_image.mpr hTc)
    (by rw [coe_image]; exact hT.linearMap_image e.toLinearMap) hx' huniq'
  have hfilt : V'.filter (fun v' ↦ 0 < l' v') = (V.filter (fun v ↦ 0 < l v)).image e := by
    ext v'; simp only [V', l', mem_filter, Finset.mem_image]
    exact ⟨by rintro ⟨⟨v, hv, rfl⟩, hp⟩; exact ⟨v, ⟨hv, by simpa using hp⟩, rfl⟩,
      by rintro ⟨v, ⟨hv, hp⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, by simpa using hp⟩⟩
  have hp' : ∑ v' ∈ V'.filter (fun v' ↦ 0 < l' v'), v' =
      e (∑ v ∈ V.filter (fun v ↦ 0 < l v), v) := by
    rw [hfilt, sum_image (fun _ _ _ _ h ↦ e.injective h), map_sum]
  let p := ∑ v ∈ V.filter (fun v ↦ 0 < l v), v
  refine ⟨⟨p, Convex.mem_subsetSums_iff.mpr ⟨_, filter_subset _ V, rfl⟩,
    by dsimp only [p]; rw [vadd_eq_add, sub_add_cancel]⟩, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := hy
  have hz' : e ((x - p) +ᵥ z) ∈ (e x - ∑ v' ∈ V'.filter (fun v' ↦ 0 < l' v'), v') +ᵥ
      Convex.zonotope V' id := by
    rw [vadd_eq_add, hp', ← map_sub, map_add]; refine ⟨e z, ?_, rfl⟩
    change e z ∈ Convex.zonotope (V.image e.toLinearEquiv) id
    rw [zonotope_image_le e.toLinearEquiv]; exact ⟨z, hz, rfl⟩
  obtain ⟨y₀, hyC, hy_eq⟩ := hC' ▸ hsub' hz'
  dsimp only; rwa [← e.injective hy_eq]

private lemma exists_subseq_recessionCone_of_not_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C)
    (h0 : (0 : E) ∈ C) {y : ℕ → E} (hyC : ∀ n, y n ∈ C)
    (hy_unb : ¬ ∃ M : ℝ, ∀ n : ℕ, ‖y n‖ ≤ M) :
    ∃ (u : E) (φ : ℕ → ℕ), StrictMono φ ∧ ‖u‖ = 1 ∧ u ∈ Set.recessionCone ℝ C ∧
      Tendsto (fun k ↦ (‖y (φ k)‖⁻¹ : ℝ) • y (φ k)) atTop (𝓝 u) ∧
      ∀ k : ℕ, (k : ℝ) + 1 < ‖y (φ k)‖ := by
  have hfreq (M N : ℕ) : ∃ n, N ≤ n ∧ (M : ℝ) + 1 < ‖y n‖ := by_contra fun hno ↦ by
    push Not at hno
    refine hy_unb ⟨max ((M : ℝ) + 1) (∑ i ∈ Finset.range N, ‖y i‖), fun n ↦ ?_⟩
    by_cases hn : n < N
    · exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)).trans
        (le_max_right _ _)
    · exact (hno n (not_lt.mp hn)).trans (le_max_left _ _)
  let ψ : ℕ → ℕ := Nat.rec (hfreq 0 0).choose fun k prev ↦ (hfreq (k + 1) (prev + 1)).choose
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    (hfreq (k + 1) (ψ k + 1)).choose_spec.1
  have hψ_norm : ∀ k : ℕ, (k : ℝ) + 1 < ‖y (ψ k)‖
    | 0 => (hfreq 0 0).choose_spec.2
    | k + 1 => (hfreq (k + 1) (ψ k + 1)).choose_spec.2
  let useq : ℕ → E := fun k ↦ (‖y (ψ k)‖⁻¹ : ℝ) • y (ψ k)
  obtain ⟨u, hu_sph, χ, hχ_mono, hχ_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq (x := useq) fun k ↦ by
      have hpos : 0 < ‖y (ψ k)‖ := lt_trans (by positivity) (hψ_norm k)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  refine ⟨u, ψ ∘ χ, hψ_mono.comp hχ_mono,
    by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph,
    mem_recessionCone_of_ray_subset hC hCc (b := 0) fun t ht ↦ ?_, hχ_lim, fun k ↦
      lt_of_le_of_lt (by exact_mod_cast Nat.succ_le_succ (hχ_mono.id_le k)) (hψ_norm (χ k))⟩
  rw [zero_add]; rcases ht.eq_or_lt with rfl | ht_pos
  · simpa using h0
  · have hθ : Tendsto (fun k ↦ t / ‖y (ψ (χ k))‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t)
        (fun _ ↦ div_nonneg ht_pos.le (norm_nonneg _)) fun k ↦ by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
            (le_trans (by exact_mod_cast Nat.succ_le_succ (hχ_mono.id_le k))
              (hψ_norm (χ k)).le)) ht_pos.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hθ.eventually (Iic_mem_nhds zero_lt_one))
    have hlim : Tendsto (fun k ↦ (t / ‖y (ψ (χ (k + N)))‖) • y (ψ (χ (k + N))))
        atTop (𝓝 (t • u)) := by
      rw [show (fun k ↦ (t / ‖y (ψ (χ (k + N)))‖) • y (ψ (χ (k + N)))) =
          fun k ↦ t • useq (χ (k + N)) by ext k; dsimp [useq]; rw [div_eq_mul_inv, mul_smul]]
      exact tendsto_const_nhds.smul (hχ_lim.comp (tendsto_add_atTop_nat N))
    refine hCc.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    simpa only [smul_zero, zero_add] using hC h0 (hyC (ψ (χ (k + N))))
      (sub_nonneg.mpr (hN (k + N) (Nat.le_add_left N k)))
      (div_nonneg ht_pos.le (norm_nonneg _)) (sub_add_cancel 1 _)

private lemma exists_mem_open_forall_inner_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F : Finset E) (hF : ∀ f ∈ F, f ≠ 0) {U : Set E} (hUo : IsOpen U)
    (hUne : U.Nonempty) : ∃ aStar ∈ U, ∀ f ∈ F, ⟪f, aStar⟫ ≠ 0 := by
  classical
  induction F using Finset.induction_on generalizing U with
  | empty => exact ⟨hUne.some, hUne.some_mem, fun f hf ↦ by simp at hf⟩
  | @insert f F _ ih =>
    obtain ⟨x, hxU, hxF⟩ := ih (fun g hg ↦ hF g (mem_insert_of_mem hg)) hUo hUne
    by_cases hfx : ⟪f, x⟫ = 0
    · obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hUo.inter (isOpen_biInter_finset fun _ _ ↦
        isClosed_singleton.isOpen_compl.preimage (continuous_const.inner continuous_id)))
        x ⟨hxU, mem_iInter₂.mpr hxF⟩
      have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr (hF f (mem_insert_self _ _))
      have hyU' := hball (show x + (δ / (2 * ‖f‖)) • f ∈ Metric.ball x δ by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        linarith [show δ / (2 * ‖f‖) * ‖f‖ = δ / 2 by field_simp [hfnorm.ne']])
      refine ⟨x + (δ / (2 * ‖f‖)) • f, hyU'.1, fun g hg ↦ ?_⟩
      rcases mem_insert.mp hg with rfl | hgF
      · rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hfx, zero_add]
        exact (by positivity : 0 < (δ / (2 * ‖g‖)) * ‖g‖ ^ 2).ne'
      · exact mem_iInter₂.mp hyU'.2 g hgF
    · exact ⟨x, hxU, fun g hg ↦ (mem_insert.mp hg).elim (fun h ↦ h ▸ hfx) (hxF g)⟩

private lemma zonotope_vadd_subset_of_mem_toExposed_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E ≤ 1)
    {V : Finset E} (hV : IsNonParallel (V : Set E)) {T : Set E} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set E) T) {l : StrongDual ℝ E} {x : E}
    (hx : x ∈ l.toExposed (_root_.closure (convexHull ℝ T)))
    (huniq : ∀ y ∈ _root_.closure (convexHull ℝ T), l x ≤ l y → y = x) :
    let p := ∑ v ∈ V.filter (fun v ↦ 0 < l v), v
    x ∈ (x - p) +ᵥ Convex.subsetSums V id ∧
      (x - p) +ᵥ Convex.zonotope V id ⊆ _root_.closure (convexHull ℝ T) := by
  classical
  let p : E := ∑ v ∈ V.filter (fun v ↦ 0 < l v), v
  refine ⟨⟨p, Convex.mem_subsetSums_iff.mpr ⟨_, filter_subset _ V, rfl⟩,
    by dsimp only [p]; rw [vadd_eq_add, sub_add_cancel]⟩, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
  · have : Subsingleton E := Module.finrank_zero_iff.mp h0
    rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; dsimp only
    rw [sum_eq_zero fun v _ ↦ Subsingleton.elim v 0,
      sum_eq_zero fun v _ ↦ by simp [Subsingleton.elim v 0], vadd_eq_add, sub_zero, add_zero]
    exact hx.1
  · rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; simpa using hx.1
    · have hV_eq : V = {v₀} := eq_singleton_iff_unique_mem.mpr ⟨hv₀, fun v hv ↦ by_contra
        fun hne ↦ by
          have hcard := ((isNonParallel_iff.mp hV).2 v hv v₀ hv₀ hne).fintype_card_le_finrank
          simp [h1] at hcard⟩
      subst hV_eq; by_cases hv₀0 : v₀ = 0
      · subst hv₀0; rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; dsimp only
        rw [sum_eq_zero fun v hv ↦ Finset.mem_singleton.mp (filter_subset _ _ hv),
          sum_singleton, id_eq, smul_zero, vadd_eq_add, sub_zero, add_zero]; exact hx.1
      · have hl_ne := apply_ne_zero_of_mem_toExposed_of_isVClosed hTc hT hx huniq
          (mem_singleton_self _) hv₀0
        have hxT := mem_of_isClosed_of_mem_exposedPoints_closure_convexHull hTc
          (exposed_point_def.mpr ⟨hx.1, l, fun y hy ↦ ⟨hx.2 y hy, huniq y hy⟩⟩)
        have hxp : x - p ∈ _root_.closure (convexHull ℝ T) ∧
            (x - p) + v₀ ∈ _root_.closure (convexHull ℝ T) := by
          rcases lt_or_gt_of_ne hl_ne with hl_neg | hl_pos
          · have hp0 : p = 0 := by
              simp [p, filter_singleton,
                ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hl_neg.le)]
            rw [hp0, sub_zero]
            exact ⟨hx.1, subset_closure (subset_convexHull ℝ T (((isVClosed_iff.mp hT) x hxT v₀
              (mem_singleton_self _)).resolve_right fun hm ↦ by
                have hle := hx.2 (x - v₀) (subset_closure (subset_convexHull ℝ T hm))
                simp only [map_sub] at hle; linarith))⟩
          · have hpv : p = v₀ := by
              simp [p, filter_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hl_pos h]
            rw [hpv, sub_add_cancel]
            exact ⟨subset_closure (subset_convexHull ℝ T (((isVClosed_iff.mp hT) x hxT v₀
              (mem_singleton_self _)).resolve_left fun hp ↦ by
                have hle := hx.2 (x + v₀) (subset_closure (subset_convexHull ℝ T hp))
                simp only [map_add] at hle; linarith)), hx.1⟩
        rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩; dsimp only; have hc01 := hc v₀ (mem_singleton_self _)
        rw [vadd_eq_add, show (x - p) + ∑ v ∈ ({v₀} : Finset E), c v • id v =
            (1 - c v₀) • (x - p) + c v₀ • ((x - p) + v₀) by
          simp only [sum_singleton, id_eq, sub_smul, one_smul, smul_add]; abel]
        exact (convex_convexHull ℝ T).closure hxp.1 hxp.2 (sub_nonneg.mpr hc01.2) hc01.1
          (sub_add_cancel _ _)

private lemma exists_planar_proj_of_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E) {V : Finset E}
    (hV : IsNonParallel (V : Set E)) {a : E} (ha0 : a ≠ 0) (haV : ∀ v ∈ V, ⟪a, v⟫ ≠ 0)
    {a₁ : E} {r : ℝ} (hr : 0 < r) :
    ∃ aStar ∈ Metric.ball a₁ r, ∃ proj2 : E →L[ℝ] E2,
      (∀ y, (proj2 y) 1 = ‖a‖⁻¹ * ⟪a, y⟫) ∧ (∀ y, ⟪proj2 aStar, proj2 y⟫ = ⟪aStar, y⟫) ∧
      IsNonParallel ((V.image proj2 : Finset E2) : Set E2) ∧ Set.InjOn proj2 (V : Set E) := by
  classical
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker
      (InnerProductSpace.toDual ℝ E a).toLinearMap) := by
    have ha_dual_ne : (InnerProductSpace.toDual ℝ E a).toLinearMap ≠ 0 := fun h0 ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0) (by
        have h1 : (InnerProductSpace.toDual ℝ E a).toLinearMap a = 0 := by rw [h0]; rfl
        simpa [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] using h1)
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero ha_dual_ne; omega
  have : Nontrivial (LinearMap.ker (InnerProductSpace.toDual ℝ E a).toLinearMap) :=
    Module.finrank_pos_iff.mp hker_pos
  obtain ⟨⟨e₀, he₀_ker⟩, he₀_ne⟩ :=
    exists_ne (0 : LinearMap.ker (InnerProductSpace.toDual ℝ E a).toLinearMap)
  have ha_e₀ : ⟪a, e₀⟫ = 0 := by
    simpa [InnerProductSpace.toDual_apply_apply] using LinearMap.mem_ker.mp he₀_ker
  let F : Finset E := insert e₀ (((V ×ˢ V).filter fun p ↦ p.1 ≠ p.2).image
    fun p ↦ ⟪a, p.2⟫ • p.1 - ⟪a, p.1⟫ • p.2)
  obtain ⟨aStar, haStar_ball, haStar_ne⟩ := exists_mem_open_forall_inner_ne_zero F
    (fun f hf ↦ by
      rcases mem_insert.mp hf with rfl | hf_img
      · exact fun h ↦ he₀_ne (Subtype.ext h)
      · obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hf_img
        obtain ⟨huvV, hne⟩ := mem_filter.mp huv
        obtain ⟨huV, hvV⟩ := mem_product.mp huvV
        intro hzero
        exact haV v hvV ((LinearIndependent.pair_iff.mp ((isNonParallel_iff.mp hV).2 u huV v hvV
          hne)) ⟪a, v⟫ (-⟪a, u⟫) (by simpa [sub_eq_add_neg, neg_smul] using hzero)).1)
    Metric.isOpen_ball ⟨a₁, Metric.mem_ball_self hr⟩
  let b' : E := aStar - (⟪a, aStar⟫ / ‖a‖ ^ 2) • a
  have hb'_ne : b' ≠ 0 := fun hb'0 ↦ haStar_ne e₀ (mem_insert_self _ _) (by
    have h1 := congrArg (⟪e₀, ·⟫) hb'0; dsimp only [b'] at h1
    rwa [inner_sub_right, real_inner_smul_right, real_inner_comm a e₀, ha_e₀, mul_zero,
      sub_zero, inner_zero_right] at h1)
  let b : E := (‖b'‖⁻¹ : ℝ) • b'
  have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
  have haStar_eq : aStar = ‖b'‖ • b + (⟪a, aStar⟫ / ‖a‖ ^ 2) • a := by
    simp [b, b', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb'_ne)]
  have hab : ⟪a, b⟫ = 0 := by
    simp [b, b', real_inner_smul_right, inner_sub_right, div_mul_cancel₀ _ ha_sq]
  have hbaStar : ⟪b, aStar⟫ = ‖b'‖ := by
    have hbb' : ⟪b, b'⟫ = ‖b'‖ := by
      simp [b, real_inner_smul_left, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hb'_ne)]
    have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
    have haStar_sub : aStar = b' + (⟪a, aStar⟫ / ‖a‖ ^ 2) • a := by simp [b']
    rw [haStar_sub, inner_add_right, real_inner_smul_right, hba, mul_zero, add_zero, hbb']
  let proj2L : E →ₗ[ℝ] E2 :=
    { toFun := fun y ↦ !₂[⟪b, y⟫, ‖a‖⁻¹ * ⟪a, y⟫]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [inner_add_right]; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [real_inner_smul_right]; ring }
  let proj2 : E →L[ℝ] E2 := ⟨proj2L, LinearMap.continuous_of_finiteDimensional proj2L⟩
  have hcross_ne (u) (huV : u ∈ V) (v) (hvV : v ∈ V) (hne : u ≠ v) :
      (proj2 u) 0 * (proj2 v) 1 - (proj2 u) 1 * (proj2 v) 0 ≠ 0 := by
    have hne_cross := haStar_ne (⟪a, v⟫ • u - ⟪a, u⟫ • v) (mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨huV, hvV⟩, hne⟩, rfl⟩))
    have hb_cross : ⟪b, ⟪a, v⟫ • u - ⟪a, u⟫ • v⟫ =
        ‖b'‖⁻¹ * ⟪aStar, ⟪a, v⟫ • u - ⟪a, u⟫ • v⟫ := by
      simp only [b, b', real_inner_smul_left, inner_sub_left]
      rw [show ⟪a, ⟪a, v⟫ • u - ⟪a, u⟫ • v⟫ = 0 by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring,
        mul_zero, sub_zero]
    have hcalc : (proj2 u) 0 * (proj2 v) 1 - (proj2 u) 1 * (proj2 v) 0 =
        ‖a‖⁻¹ * (‖b'‖⁻¹ * ⟪aStar, ⟪a, v⟫ • u - ⟪a, u⟫ • v⟫) := by
      rw [← hb_cross]; change ⟪b, u⟫ * (‖a‖⁻¹ * ⟪a, v⟫) - (‖a‖⁻¹ * ⟪a, u⟫) * ⟪b, v⟫ = _
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
    rw [hcalc, real_inner_comm]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr ha0))
      (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hb'_ne)) hne_cross)
  refine ⟨aStar, haStar_ball, proj2, fun _ ↦ rfl, fun y ↦ ?_, ?_, fun u hu v hv heq ↦
    by_contra fun hne ↦ hcross_ne u hu v hv hne (by rw [heq]; ring)⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial]; change ⟪b, y⟫ * ⟪b, aStar⟫ + ‖a‖⁻¹ * ⟪a, y⟫ * (‖a‖⁻¹ * ⟪a, aStar⟫) = _
    rw [hbaStar, show ‖a‖⁻¹ * ⟪a, y⟫ * (‖a‖⁻¹ * ⟪a, aStar⟫) = (⟪a, aStar⟫ / ‖a‖ ^ 2) * ⟪a, y⟫ by
        field_simp [norm_ne_zero_iff.mpr ha0],
      mul_comm ⟪b, y⟫, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left,
      ← haStar_eq]
  · rw [isNonParallel_iff]; refine ⟨(V.image proj2).finite_toSet, fun u' hu' v' hv' huv ↦ ?_⟩
    obtain ⟨u, huV, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hu')
    obtain ⟨v, hvV, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hv')
    have hcross := hcross_ne u huV v hvV fun h ↦ huv (congrArg proj2 h)
    rw [LinearIndependent.pair_iff]; intro s t hst
    have h0 := congrArg (· (0 : Fin 2)) hst; have h1 := congrArg (· (1 : Fin 2)) hst
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    exact ⟨(mul_eq_zero.mp (show s * ((proj2 u) 0 * (proj2 v) 1 - (proj2 u) 1 * (proj2 v) 0) =
        0 by linear_combination (proj2 v) 1 * h0 - (proj2 v) 0 * h1)).resolve_right hcross,
      (mul_eq_zero.mp (show t * ((proj2 u) 0 * (proj2 v) 1 - (proj2 u) 1 * (proj2 v) 0) = 0 by
        linear_combination (proj2 u) 0 * h1 - (proj2 u) 1 * h0)).resolve_right hcross⟩

private lemma exists_ball_strict_sep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C₁ : Set E} (hC₁_conv : Convex ℝ C₁) (hC₁_cl : IsClosed C₁)
    (h0C₁ : (0 : E) ∈ C₁) {a : E} (hl_C₁ : ∀ y ∈ C₁, ⟪a, y⟫ ≤ 0 ∧ (0 ≤ ⟪a, y⟫ → y = 0))
    {z₀ : E} (hz₀C₁ : z₀ ∉ C₁) :
    ∃ a₁ : E, ∃ c₁ : ℝ, ∃ r > 0, ∀ aStar ∈ Metric.ball a₁ r,
      (∀ y ∈ C₁, ⟪aStar, y⟫ ≤ c₁) ∧ c₁ < ⟪aStar, z₀⟫ := by
  obtain ⟨f₀, c₀, hf₀_lt, hcf₀_z₀⟩ := geometric_hahn_banach_closed_point hC₁_conv hC₁_cl hz₀C₁
  let a₀ : E := (InnerProductSpace.toDual ℝ E).symm f₀
  have ha₀_lt (y) (hy : y ∈ C₁) : ⟪a₀, y⟫ < c₀ := by
    simpa [a₀, InnerProductSpace.toDual_symm_apply] using hf₀_lt y hy
  have hc₀_pos : 0 < c₀ := by simpa using ha₀_lt 0 h0C₁
  have hc₀_lt_z₀ : c₀ < ⟪a₀, z₀⟫ := by
    simpa [a₀, InnerProductSpace.toDual_symm_apply] using hcf₀_z₀
  let ε : ℝ := (⟪a₀, z₀⟫ - c₀) / (2 * (|⟪a, z₀⟫| + 1))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hc₀_lt_z₀) (by positivity)
  let a₁ : E := a₀ + ε • a
  have ha₁_lt (y) (hy : y ∈ C₁) : ⟪a₁, y⟫ < c₀ := by
    rw [inner_add_left, real_inner_smul_left]; nlinarith [ha₀_lt y hy, (hl_C₁ y hy).1]
  have ha₁_z₀ : c₀ < ⟪a₁, z₀⟫ := by
    rw [inner_add_left, real_inner_smul_left]
    have h1 : ε * |⟪a, z₀⟫| ≤ (⟪a₀, z₀⟫ - c₀) / 2 := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg ⟪a, z₀⟫, sub_pos.mpr hc₀_lt_z₀]
    nlinarith [neg_abs_le ⟪a, z₀⟫, sub_pos.mpr hc₀_lt_z₀]
  let c₁ : ℝ := (c₀ + ⟪a₁, z₀⟫) / 2
  have hc₀₁ : c₀ < c₁ := by dsimp [c₁]; linarith
  have ha₁_rec : ∀ u ∈ Set.recessionCone ℝ C₁, u ≠ 0 → ⟪a₁, u⟫ < 0 := fun u hu hu0 ↦ by
    have ha₀_u : ⟪a₀, u⟫ ≤ 0 := by_contra fun hpos ↦ by
      push Not at hpos; let t : ℝ := max 0 (c₀ / ⟪a₀, u⟫) + 1
      have h1 := ha₀_lt (t • u)
        (by simpa using Set.mem_recessionCone.mp hu 0 h0C₁ t (by positivity))
      rw [real_inner_smul_right] at h1
      have h3 := mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) (c₀ / ⟪a₀, u⟫)) hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at h3; nlinarith [le_max_left (0 : ℝ) (c₀ / ⟪a₀, u⟫)]
    have huC₁ : u ∈ C₁ := by simpa using Set.mem_recessionCone.mp hu 0 h0C₁ 1 zero_le_one
    have hau : ⟪a, u⟫ < 0 :=
      lt_of_le_of_ne (hl_C₁ u huC₁).1 fun h ↦ hu0 ((hl_C₁ u huC₁).2 h.symm.le)
    rw [inner_add_left, real_inner_smul_left]; nlinarith
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hz₀C₁ (h ▸ h0C₁)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :
      ∃ r₂ > 0, ∀ aStar ∈ Metric.ball a₁ r₂, ∀ y ∈ C₁, ⟪aStar, y⟫ ≤ c₁ := by_contra fun hno ↦ by
    push Not at hno
    choose an han yn hynC₁ hyn_gt using fun n : ℕ ↦ hno ((n : ℝ) + 1)⁻¹ (by positivity)
    have han0 : Tendsto an atTop (𝓝 a₁) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using han n))
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    by_cases hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖yn n‖ ≤ M
    · obtain ⟨M, hM⟩ := hbdd
      obtain ⟨y, hy_mem, φ, hφ_mono, hφ_lim⟩ :=
        ((isCompact_closedBall (0 : E) M).inter_left hC₁_cl).tendsto_subseq (x := yn) fun n ↦
          ⟨hynC₁ n, by rw [Metric.mem_closedBall, dist_zero_right]; exact hM n⟩
      linarith [ge_of_tendsto (Tendsto.inner (𝕜 := ℝ) (han0.comp hφ_mono.tendsto_atTop) hφ_lim)
        (Eventually.of_forall fun k ↦ (hyn_gt (φ k)).le), ha₁_lt y hy_mem.1]
    · obtain ⟨u, φ, hφ_mono, hu_norm, hu_rec, hu_lim, hφ_norm⟩ :=
        exists_subseq_recessionCone_of_not_bounded hC₁_conv hC₁_cl h0C₁ hynC₁ hbdd
      have hge := ge_of_tendsto (Tendsto.inner (𝕜 := ℝ) (han0.comp hφ_mono.tendsto_atTop) hu_lim)
        (Eventually.of_forall fun k ↦ (by
          rw [real_inner_smul_right]
          exact (mul_pos (inv_pos.mpr (lt_trans (by positivity) (hφ_norm k)))
            (lt_trans (lt_trans hc₀_pos hc₀₁) (hyn_gt (φ k)))).le))
      linarith [ha₁_rec u hu_rec (fun h ↦ by simp [h] at hu_norm)]
  let r₁ : ℝ := (⟪a₁, z₀⟫ - c₁) / ‖z₀‖
  refine ⟨a₁, c₁, min r₁ r₂,
    lt_min (div_pos (by dsimp [c₁]; linarith) (norm_pos_iff.mpr hz₀_ne)) hr₂_pos,
    fun aStar haStar ↦ ⟨hr₂ aStar (Metric.ball_subset_ball (min_le_right _ _) haStar), ?_⟩⟩
  have hlt : ‖aStar - a₁‖ < r₁ :=
    lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using haStar) (min_le_left _ _)
  have hcs := abs_real_inner_le_norm (aStar - a₁) z₀
  have hbd : ‖aStar - a₁‖ * ‖z₀‖ < ⟪a₁, z₀⟫ - c₁ :=
    (mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hz₀_ne)).trans_eq
      (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz₀_ne))
  rw [inner_sub_left] at hcs; linarith [(abs_lt.mp (lt_of_le_of_lt hcs hbd)).1]

private lemma zonotope_vadd_subset_of_mem_toExposed_ge_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E)
    {V : Finset E} (hV : IsNonParallel (V : Set E)) {T : Set E} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set E) T) {l : StrongDual ℝ E} {x : E}
    (hx : x ∈ l.toExposed (_root_.closure (convexHull ℝ T)))
    (huniq : ∀ y ∈ _root_.closure (convexHull ℝ T), l x ≤ l y → y = x) :
    let p := ∑ v ∈ V.filter (fun v ↦ 0 < l v), v
    x ∈ (x - p) +ᵥ Convex.subsetSums V id ∧
      (x - p) +ᵥ Convex.zonotope V id ⊆ _root_.closure (convexHull ℝ T) := by
  classical
  let C : Set E := _root_.closure (convexHull ℝ T); let p : E := ∑ v ∈ V.filter (0 < l ·), v
  refine ⟨⟨p, Convex.mem_subsetSums_iff.mpr ⟨_, filter_subset _ V, rfl⟩,
    by dsimp only [p]; rw [vadd_eq_add, sub_add_cancel]⟩, ?_⟩
  by_cases hV0 : ∀ v ∈ V, v = 0
  · rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; dsimp only
    rw [sum_eq_zero fun v hv ↦ hV0 v (filter_subset _ V hv),
      sum_eq_zero fun v hv ↦ by simp [hV0 v hv], vadd_eq_add, sub_zero, add_zero]; exact hx.1
  · push Not at hV0; obtain ⟨v₀, hv₀, hv₀_ne⟩ := hV0
    have hl_ne0 (v : E) (hv : v ∈ V) : l v ≠ 0 :=
      apply_ne_zero_of_mem_toExposed_of_isVClosed hTc hT hx huniq hv fun hv_eq ↦ by
        subst hv_eq; exact hV.ne_zero_of_one_lt_ncard
          (by rw [Set.ncard_coe_finset]; exact one_lt_card.mpr ⟨0, hv, v₀, hv₀, hv₀_ne.symm⟩) hv rfl
    let a : E := (InnerProductSpace.toDual ℝ E).symm l
    have hla (y : E) : l y = ⟪a, y⟫ := (InnerProductSpace.toDual_symm_apply).symm
    have ha0 : a ≠ 0 := fun ha ↦ hl_ne0 v₀ hv₀ (by rw [hla v₀, ha, inner_zero_left])
    let T₁ : Set E := (-x) +ᵥ T; let C₁ : Set E := _root_.closure (convexHull ℝ T₁)
    have hC₁_conv : Convex ℝ C₁ := (convex_convexHull ℝ T₁).closure
    have hC₁_eq : C₁ = (-x) +ᵥ C := by
      dsimp only [C₁, T₁, C]; rw [convexHull_vadd]
      exact ((Homeomorph.addLeft (-x)).image_closure (convexHull ℝ T)).symm
    have h0C₁ : (0 : E) ∈ C₁ := by rw [hC₁_eq]; exact ⟨x, hx.1, by simp [vadd_eq_add]⟩
    have hl_C₁ : ∀ y ∈ C₁, ⟪a, y⟫ ≤ 0 ∧ (0 ≤ ⟪a, y⟫ → y = 0) := by
      rw [hC₁_eq]; rintro _ ⟨y, hy, rfl⟩; simp only [vadd_eq_add, ← hla, map_add, map_neg]
      exact ⟨by linarith [hx.2 y hy], fun hge ↦ by simp [huniq y hy (by linarith)]⟩
    have hsub_C₁ : (-p) +ᵥ Convex.subsetSums V id ⊆ C₁ := fun z₀ hz₀ ↦ by_contra fun hz₀C₁ ↦ by
      obtain ⟨a₁, c₁, r, hr_pos, hr_prop⟩ :=
        exists_ball_strict_sep hC₁_conv isClosed_closure h0C₁ hl_C₁ hz₀C₁
      obtain ⟨aStar, haStar_ball, proj2, hproj2_snd, hproj2_inner, hV', hproj2_inj⟩ :=
        exists_planar_proj_of_ball hdim hV ha0 (fun v hv ↦ hla v ▸ hl_ne0 v hv) hr_pos
      let V' : Finset E2 := V.image proj2
      let T' : Set E2 := _root_.closure (proj2 '' T₁)
      let C' : Set E2 := _root_.closure (convexHull ℝ T')
      have hC'_eq : C' = _root_.closure (proj2 '' C₁) := Subset.antisymm
        (closure_minimal (convexHull_min (closure_mono (Set.image_mono
          ((subset_convexHull ℝ T₁).trans subset_closure)))
          (hC₁_conv.linear_image proj2.toLinearMap).closure) isClosed_closure)
        (closure_minimal ((image_closure_subset_closure_image proj2.continuous).trans (closure_mono
          (by rw [show (proj2 : E → E2) '' convexHull ℝ T₁ = convexHull ℝ (proj2 '' T₁) from
                proj2.toLinearMap.image_convexHull T₁]
              exact convexHull_mono subset_closure))) isClosed_closure)
      have hseq_C' (z) (hz : z ∈ C') :
          ∃ y : ℕ → E, (∀ k, y k ∈ C₁) ∧ Tendsto (fun k ↦ proj2 (y k)) atTop (𝓝 z) := by
        obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp (hC'_eq ▸ hz)
        choose y hyC₁ hy_eq using hw_mem; exact ⟨y, hyC₁, by simpa [hy_eq] using hw_lim⟩
      let l' : StrongDual ℝ E2 := InnerProductSpace.toDual ℝ E2 !₂[0, 1]
      have hl'_apply (w : E2) : l' w = w 1 := by
        rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_two]; simp
      have hC'_le (z) (hz : z ∈ C') : l' z ≤ l' 0 ∧ ⟪proj2 aStar, z⟫ ≤ c₁ := by
        obtain ⟨y, hyC₁, hy_lim⟩ := hseq_C' z hz
        refine ⟨le_of_tendsto (l'.continuous.tendsto z |>.comp hy_lim)
          (Eventually.of_forall fun k ↦ ?_),
          le_of_tendsto ((continuous_const.inner continuous_id).tendsto z |>.comp hy_lim)
            (Eventually.of_forall fun k ↦ ?_)⟩
        · dsimp only [Function.comp_apply]; rw [hl'_apply, hl'_apply, hproj2_snd, PiLp.zero_apply]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hl_C₁ _ (hyC₁ k)).1
        · dsimp only [Function.comp_apply, id_eq]; rw [hproj2_inner]
          exact (hr_prop aStar haStar_ball).1 _ (hyC₁ k)
      have hC'_uniq (z) (hz : z ∈ C') (hge : l' 0 ≤ l' z) : z = 0 := by
        obtain ⟨y, hyC₁, hy_lim⟩ := hseq_C' z hz
        obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k : ℕ, ‖y k‖ ≤ M := by_contra fun hub ↦ by
          obtain ⟨u, φ, hφ_mono, hu_norm, hu_rec, hu_lim, hφ_norm⟩ :=
            exists_subseq_recessionCone_of_not_bounded hC₁_conv isClosed_closure h0C₁ hyC₁ hub
          have hinv_lim : Tendsto (fun k ↦ (‖y (φ k)‖⁻¹ : ℝ)) atTop (𝓝 0) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              (fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) fun k ↦
                inv_anti₀ (by positivity) (hφ_norm k).le
          have hzero : Tendsto (fun k ↦ proj2 ((‖y (φ k)‖⁻¹ : ℝ) • y (φ k))) atTop (𝓝 0) := by
            simpa only [Function.comp_apply, map_smul, zero_smul] using
              hinv_lim.smul (hy_lim.comp hφ_mono.tendsto_atTop)
          have hpu1 := congrArg (· (1 : Fin 2))
            (tendsto_nhds_unique (proj2.continuous.tendsto u |>.comp hu_lim) hzero)
          rw [hproj2_snd, PiLp.zero_apply] at hpu1
          have hau0 := (mul_eq_zero.mp hpu1).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr ha0))
          have huC₁ : u ∈ C₁ := by simpa using Set.mem_recessionCone.mp hu_rec 0 h0C₁ 1 zero_le_one
          exact (fun h ↦ by simp [h] at hu_norm) ((hl_C₁ u huC₁).2 hau0.ge)
        obtain ⟨y₀, hy₀_mem, ψ, hψ_mono, hψ_lim⟩ :=
          ((isCompact_closedBall (0 : E) M).inter_left isClosed_closure).tendsto_subseq (x := y)
            fun k ↦ ⟨hyC₁ k, by rw [Metric.mem_closedBall, dist_zero_right]; exact hM k⟩
        have hz_eq : z = proj2 y₀ := tendsto_nhds_unique (hy_lim.comp hψ_mono.tendsto_atTop)
          (proj2.continuous.tendsto y₀ |>.comp hψ_lim)
        rw [hz_eq, hl'_apply, hl'_apply, hproj2_snd, PiLp.zero_apply] at hge
        rw [hz_eq, (hl_C₁ y₀ hy₀_mem.1).2
          (nonneg_of_mul_nonneg_right hge (inv_pos.mpr (norm_pos_iff.mpr ha0))), map_zero]
      have hplan := vadd_subsetSums_subset_of_mem_toExposed_planar hV' isClosed_closure
        (by rw [show (V' : Set E2) = proj2 '' (V : Set E) by simp [V']]
            exact ((hT.vadd (-x)).linearMap_image proj2.toLinearMap).closure)
        ⟨show (0 : E2) ∈ C' from hC'_eq ▸ subset_closure ⟨0, h0C₁, map_zero proj2⟩,
          fun z hz ↦ (hC'_le z hz).1⟩ hC'_uniq
      have hfilt : V'.filter (fun v' ↦ 0 < l' v') = (V.filter (fun v ↦ 0 < l v)).image proj2 := by
        ext v'; simp only [V', mem_filter, Finset.mem_image]; constructor
        · rintro ⟨⟨v, hv, rfl⟩, hp⟩; rw [hl'_apply, hproj2_snd] at hp
          exact ⟨v, ⟨hv, hla v ▸ pos_of_mul_pos_right hp (by positivity)⟩, rfl⟩
        · rintro ⟨v, ⟨hv, hp⟩, rfl⟩; refine ⟨⟨v, hv, rfl⟩, ?_⟩
          rw [hl'_apply, hproj2_snd]
          exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr ha0)) (hla v ▸ hp)
      have hp' : ∑ v' ∈ V'.filter (fun v' ↦ 0 < l' v'), v' = proj2 p := by
        rw [hfilt, sum_image (fun u hu w hw ↦
          hproj2_inj (filter_subset _ V hu) (filter_subset _ V hw)), map_sum]
      obtain ⟨q, hq, hz₀_eq⟩ := Set.mem_vadd_set.mp hz₀
      obtain ⟨W, hWV, rfl⟩ := Convex.mem_subsetSums_iff.mp hq
      have hz₀' : proj2 z₀ ∈ C' := hplan.2 (by
        rw [hp', ← hz₀_eq, vadd_eq_add, map_add, map_neg, zero_sub]
        refine ⟨proj2 (∑ v ∈ W, id v), Convex.mem_subsetSums_iff.mpr
          ⟨W.image proj2, image_subset_image hWV, ?_⟩, rfl⟩
        rw [sum_image (fun u hu w hw ↦ hproj2_inj (hWV hu) (hWV hw)), map_sum]; rfl)
      have hle_c₁ := (hC'_le (proj2 z₀) hz₀').2
      rw [hproj2_inner] at hle_c₁; linarith [(hr_prop aStar haStar_ball).2]
    have hzon_shift := Convex.zonotope_subset_of_convex
      ((convex_convexHull ℝ T).closure.vadd (-(x - p))) fun q hq ↦ by
        obtain ⟨y, hyC, hy_eq⟩ := hC₁_eq ▸ hsub_C₁ ⟨q, hq, rfl⟩
        simp only [vadd_eq_add] at hy_eq
        refine ⟨(x - p) + q, ?_, by dsimp only; rw [vadd_eq_add]; abel⟩
        rwa [show (x - p) + q = y by
          rw [show (x - p) + q = x + (-p + q) by abel, ← hy_eq]; abel]
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨y, hyC, hy_eq⟩ := hzon_shift hz
    dsimp only at hy_eq ⊢; rw [vadd_eq_add] at hy_eq ⊢
    rwa [show x - p + z = y by rw [← hy_eq]; abel]

/-- General-dimension zonotope inclusion at a uniquely exposed point (`main.tex:283-305`): if `V`
is non-parallel, `T` is closed and `V`-closed, and `l` uniquely exposes `x` in
`C = closure (convexHull ℝ T)`, then with `p = ∑ v ∈ V.filter (0 < l ·), v`,
`x ∈ (x - p) +ᵥ Convex.subsetSums V id` and `(x - p) +ᵥ Convex.zonotope V id ⊆ C`. -/
theorem zonotope_vadd_subset_of_mem_toExposed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Finset E}
    (hV : IsNonParallel (V : Set E)) {T : Set E} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set E) T) {l : StrongDual ℝ E} {x : E}
    (hx : x ∈ l.toExposed (_root_.closure (convexHull ℝ T)))
    (huniq : ∀ y ∈ _root_.closure (convexHull ℝ T), l x ≤ l y → y = x) :
    let p := ∑ v ∈ V.filter (fun v ↦ 0 < l v), v
    x ∈ (x - p) +ᵥ Convex.subsetSums V id ∧
      (x - p) +ᵥ Convex.zonotope V id ⊆ _root_.closure (convexHull ℝ T) := by
  classical
  rcases lt_trichotomy (Module.finrank ℝ E) 2 with hlt | heq | hgt
  · exact zonotope_vadd_subset_of_mem_toExposed_le_one (Nat.lt_succ_iff.mp hlt) hV hTc hT hx huniq
  · let e : E ≃L[ℝ] E2 := (LinearEquiv.ofFinrankEq E E2 (by simp [heq])).toContinuousLinearEquiv
    exact transport_zonotope_of_cle e hx huniq
      (fun _ hV' _ hTc' hT' _ _ hx' huniq' ↦
        (zonotope_vadd_subset_of_mem_toExposed_planar hV' hTc' hT' hx' huniq').2) hV hTc hT
  · exact zonotope_vadd_subset_of_mem_toExposed_ge_three hgt hV hTc hT hx huniq

/-- General-dimension subset-sum inclusion at a uniquely exposed point (the Claim at
`main.tex:295-296`). -/
theorem vadd_subsetSums_subset_of_mem_toExposed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Finset E}
    (hV : IsNonParallel (V : Set E)) {T : Set E} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set E) T) {l : StrongDual ℝ E} {x : E}
    (hx : x ∈ l.toExposed (_root_.closure (convexHull ℝ T)))
    (huniq : ∀ y ∈ _root_.closure (convexHull ℝ T), l x ≤ l y → y = x) :
    let p := ∑ v ∈ V.filter (fun v ↦ 0 < l v), v
    x ∈ (x - p) +ᵥ Convex.subsetSums V id ∧
      (x - p) +ᵥ Convex.subsetSums V id ⊆ _root_.closure (convexHull ℝ T) := by
  obtain ⟨hmem, hsub⟩ := zonotope_vadd_subset_of_mem_toExposed hV hTc hT hx huniq
  exact ⟨hmem, (Set.vadd_set_mono (Convex.subsetSums_subset_zonotope V id)).trans hsub⟩

end GeneralExposed

section MainTheorem

private lemma exists_subset_vadd_zonotope_of_isExposed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Finset E}
    (hV : IsNonParallel (V : Set E)) {T : Set E} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set E) T) {x : E}
    (hx : x ∈ (_root_.closure (convexHull ℝ T)).exposedPoints ℝ) :
    ∃ S ⊆ V, let t := x - ∑ v ∈ S, v
      x ∈ t +ᵥ Convex.subsetSums V id ∧
        t +ᵥ Convex.zonotope V id ⊆ _root_.closure (convexHull ℝ T) := by
  classical
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (LinearEquiv.ofFinrankEq E _ (by simp)).toContinuousLinearEquiv
  obtain ⟨hxC, l, hl⟩ := exposed_point_def.mp hx
  have hres := transport_zonotope_of_cle e ⟨hxC, fun y hy ↦ (hl y hy).1⟩ (fun y hy ↦ (hl y hy).2)
    (fun _ hV' _ hTc' hT' _ _ hx' huniq' ↦
      (zonotope_vadd_subset_of_mem_toExposed hV' hTc' hT' hx' huniq').2) hV hTc hT
  exact ⟨V.filter (fun v ↦ 0 < l v), filter_subset _ V, hres.1, hres.2⟩

/-- Exposed-point version of `\label{th:vclos}` in any finite-dimensional real normed space
(`main.tex:215`). -/
theorem exists_vadd_subsetSums_of_isExposed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Finset E}
    (hV : IsNonParallel (V : Set E)) {T : Set E} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set E) T) {x : E}
    (hx : x ∈ (_root_.closure (convexHull ℝ T)).exposedPoints ℝ) :
    ∃ t : E, x ∈ t +ᵥ Convex.subsetSums V id ∧
      t +ᵥ Convex.subsetSums V id ⊆ _root_.closure (convexHull ℝ T) := by
  obtain ⟨S, _, hmem, hsub⟩ := exists_subset_vadd_zonotope_of_isExposed hV hTc hT hx
  exact ⟨x - ∑ v ∈ S, v, hmem,
    (Set.vadd_set_mono (Convex.subsetSums_subset_zonotope V id)).trans hsub⟩

/-- Every extreme point of `closure (convexHull ℝ T)` for a closed set `T` in a finite-dimensional
real normed space belongs to `T` (`main.tex:218`, via `\label{l:expos}` and `\label{l:xinT}`). -/
theorem mem_of_isClosed_of_mem_extremePoints_closure_convexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T : Set E}
    (hTc : IsClosed T) {x : E} (hx : x ∈ (_root_.closure (convexHull ℝ T)).extremePoints ℝ) :
    x ∈ T := by
  have hsub : (_root_.closure (convexHull ℝ T)).exposedPoints ℝ ⊆ T :=
    fun _ ↦ mem_of_isClosed_of_mem_exposedPoints_closure_convexHull hTc
  exact hTc.closure_eq ▸ closure_mono hsub
    (mem_closure_exposedPoints_of_mem_extremePoints isClosed_closure
      (convex_convexHull ℝ T).closure hx)

/-- **Theorem `th:vclos` (zonotope version)** (`main.tex:136-137`, `215-221`): in any
finite-dimensional real normed space, if `V` is non-parallel, `T` is closed and `V`-closed, and
`x` is an extreme point of `C = closure (convexHull ℝ T)`, then there exists `t` such that
`x ∈ t +ᵥ Convex.subsetSums V id` and `t +ᵥ Convex.zonotope V id ⊆ C`. -/
theorem exists_vadd_zonotope_subset_of_mem_extremePoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Finset E}
    (hV : IsNonParallel (V : Set E)) {T : Set E} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set E) T) {x : E}
    (hx : x ∈ (_root_.closure (convexHull ℝ T)).extremePoints ℝ) :
    ∃ t : E, x ∈ t +ᵥ Convex.subsetSums V id ∧
      t +ᵥ Convex.zonotope V id ⊆ _root_.closure (convexHull ℝ T) := by
  classical
  obtain ⟨xseq, hxseq_mem, hxseq_lim⟩ := mem_closure_iff_seq_limit.mp
    (mem_closure_exposedPoints_of_mem_extremePoints isClosed_closure
      (convex_convexHull ℝ T).closure hx)
  choose S hSV _ hS_sub using fun m : ℕ ↦
    exists_subset_vadd_zonotope_of_isExposed hV hTc hT (hxseq_mem m)
  let f : ℕ → V.powerset := fun m ↦ ⟨S m, mem_powerset.mpr (hSV m)⟩
  obtain ⟨S₀, hS₀_inf⟩ := Finite.exists_infinite_fiber f
  let p : E := ∑ v ∈ S₀.1, v
  refine ⟨x - p, ⟨p, Convex.mem_subsetSums_iff.mpr ⟨S₀.1, mem_powerset.mp S₀.2, rfl⟩,
    by dsimp only; rw [vadd_eq_add, sub_add_cancel]⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; dsimp only
  rw [← isClosed_closure.closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hxseq_lim ε hε
  obtain ⟨m, hm_fib, hm_gt⟩ := (Set.infinite_coe_iff.mp hS₀_inf).exists_gt N
  have hm_S : S m = S₀.1 := congrArg Subtype.val (Set.mem_singleton_iff.mp hm_fib)
  refine ⟨(xseq m - p) + z, by dsimp [p]; rw [← hm_S]; exact hS_sub m ⟨z, hz, rfl⟩, ?_⟩
  rw [vadd_eq_add, dist_add_right, dist_sub_right, dist_comm]; exact hN m hm_gt.le

/-- **Theorem `th:vclos`** (`main.tex:136-137`): in any finite-dimensional real normed space, if
`V` is non-parallel, `T` is closed and `V`-closed, and `x` is an extreme point of
`C = closure (convexHull ℝ T)`, then there exists `t` with
`x ∈ t +ᵥ Convex.subsetSums V id ⊆ C`. -/
theorem exists_vadd_subsetSums_of_mem_extremePoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Finset E}
    (hV : IsNonParallel (V : Set E)) {T : Set E} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set E) T) {x : E}
    (hx : x ∈ (_root_.closure (convexHull ℝ T)).extremePoints ℝ) :
    ∃ t : E, x ∈ t +ᵥ Convex.subsetSums V id ∧
      t +ᵥ Convex.subsetSums V id ⊆ _root_.closure (convexHull ℝ T) := by
  obtain ⟨t, hmem, hsub⟩ := exists_vadd_zonotope_subset_of_mem_extremePoints hV hTc hT hx
  exact ⟨t, hmem, (Set.vadd_set_mono (Convex.subsetSums_subset_zonotope V id)).trans hsub⟩

/-- Corollary of `\label{th:vclos}` specialized to `Fin n → ℝ`. -/
theorem th_vclos_pi {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : IsNonParallel (V : Set (Fin n → ℝ))) {T : Set (Fin n → ℝ)} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set (Fin n → ℝ)) T) {x : Fin n → ℝ}
    (hx : x ∈ (_root_.closure (convexHull ℝ T)).extremePoints ℝ) :
    ∃ t : Fin n → ℝ, x ∈ t +ᵥ Convex.subsetSums V id ∧
      t +ᵥ Convex.subsetSums V id ⊆ _root_.closure (convexHull ℝ T) :=
  exists_vadd_subsetSums_of_mem_extremePoints hV hTc hT hx

/-- Corollary of `\label{th:vclos}` specialized to `EuclideanSpace ℝ (Fin n)`. -/
theorem th_vclos_euclidean {n : ℕ} {V : Finset (EuclideanSpace ℝ (Fin n))}
    (hV : IsNonParallel (V : Set (EuclideanSpace ℝ (Fin n))))
    {T : Set (EuclideanSpace ℝ (Fin n))} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set (EuclideanSpace ℝ (Fin n))) T) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (_root_.closure (convexHull ℝ T)).extremePoints ℝ) :
    ∃ t : EuclideanSpace ℝ (Fin n), x ∈ t +ᵥ Convex.subsetSums V id ∧
      t +ᵥ Convex.subsetSums V id ⊆ _root_.closure (convexHull ℝ T) :=
  exists_vadd_subsetSums_of_mem_extremePoints hV hTc hT hx

/-- Figure 1 (left) sharpness example (`main.tex:139-140`): for `V = {![1, 0], ![0, 1]}` and
`T = {(k₁, k₂) ∈ ℤ² | 0 ≤ k₂ - k₁ ≤ 1}` in `Fin 2 → ℝ`, `V` is non-parallel, `T` is closed and
`V`-closed, `0 ∈ T`, yet no translate of `Convex.subsetSums V id` is contained in
`closure (convexHull ℝ T)`. -/
theorem not_exists_vadd_subsetSums_strip_fin_two :
    let V : Finset (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let T : Set (Fin 2 → ℝ) :=
      {x : Fin 2 → ℝ | (∃ k₁ k₂ : ℤ, x 0 = k₁ ∧ x 1 = k₂) ∧ 0 ≤ x 1 - x 0 ∧ x 1 - x 0 ≤ 1}
    IsNonParallel (V : Set (Fin 2 → ℝ)) ∧ IsClosed T ∧ IsVClosed (V : Set (Fin 2 → ℝ)) T ∧
      (0 : Fin 2 → ℝ) ∈ T ∧
      ¬ ∃ t : Fin 2 → ℝ, t +ᵥ Convex.subsetSums V id ⊆ _root_.closure (convexHull ℝ T) := by
  intro V T
  refine ⟨?_, ?_, ?_, ⟨⟨0, 0, by simp⟩, by simp, by norm_num⟩, ?_⟩
  · rw [isNonParallel_iff]; refine ⟨V.finite_toSet, fun u hu v hv huv ↦ ?_⟩
    have hli : LinearIndependent ℝ ![(![1, 0] : Fin 2 → ℝ), ![0, 1]] := by
      rw [LinearIndependent.pair_iff]; intro s t hst
      exact ⟨by simpa using congrArg (· (0 : Fin 2)) hst,
             by simpa using congrArg (· (1 : Fin 2)) hst⟩
    simp only [V, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hli
    · exact LinearIndependent.pair_symm_iff.mp hli
    · exact absurd rfl huv
  · rw [show T = ((fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' Set.range ((↑) : ℤ → ℝ)) ∩
        ((fun x : Fin 2 → ℝ ↦ x 1) ⁻¹' Set.range ((↑) : ℤ → ℝ)) ∩
        {x : Fin 2 → ℝ | 0 ≤ x 1 - x 0} ∩ {x : Fin 2 → ℝ | x 1 - x 0 ≤ 1} by
      ext x; simp only [T, Set.mem_inter_iff, Set.mem_preimage, Set.mem_range,
        Set.mem_ofPred_eq, eq_comm]; tauto]
    exact (((Real.isClosed_range_intCast.preimage (continuous_apply 0)).inter
      (Real.isClosed_range_intCast.preimage (continuous_apply 1))).inter
      (isClosed_le continuous_const ((continuous_apply 1).sub (continuous_apply 0)))).inter
      (isClosed_le ((continuous_apply 1).sub (continuous_apply 0)) continuous_const)
  · rw [isVClosed_iff]; rintro t ⟨⟨k₁, k₂, ht0, ht1⟩, h0le, hle1⟩ v hv
    have hk1 : k₁ ≤ k₂ := Int.cast_le (R := ℝ).mp (by linarith [ht0, ht1, h0le])
    have hk2 : k₂ ≤ k₁ + 1 := Int.cast_le (R := ℝ).mp (by push_cast; linarith [ht0, ht1, hle1])
    have h12 : k₂ = k₁ ∨ k₂ = k₁ + 1 := by omega
    simp only [V, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    have hmem (a b : ℤ) {y : Fin 2 → ℝ} (hy0 : y 0 = a) (hy1 : y 1 = b)
        (h0 : a ≤ b) (h1 : b ≤ a + 1) : y ∈ T :=
      ⟨⟨a, b, hy0, hy1⟩, by rw [hy0, hy1]; exact sub_nonneg.mpr (Int.cast_le.mpr h0),
        by rw [hy0, hy1]; linarith [show (b : ℝ) ≤ a + 1 by exact_mod_cast h1]⟩
    rcases hv with rfl | rfl <;> rcases h12 with h | h
    · exact Or.inr (hmem (k₁ - 1) k₂ (by simp [ht0]) (by simp [ht1]) (by omega) (by omega))
    · exact Or.inl (hmem (k₁ + 1) k₂ (by simp [ht0]) (by simp [ht1]) (by omega) (by omega))
    · exact Or.inl (hmem k₁ (k₂ + 1) (by simp [ht0]) (by simp [ht1]) (by omega) (by omega))
    · exact Or.inr (hmem k₁ (k₂ - 1) (by simp [ht0]) (by simp [ht1]) (by omega) (by omega))
  · rintro ⟨t, hsub⟩
    let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x 1 - x 0
        map_add' := fun _ _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ by simp; ring }
    have hC_sub : _root_.closure (convexHull ℝ T) ⊆ φ ⁻¹' Set.Icc 0 1 :=
      closure_minimal (convexHull_min (fun _ hx ↦ hx.2) ((convex_Icc 0 1).linear_preimage φ))
        ((isClosed_le continuous_const ((continuous_apply 1).sub (continuous_apply 0))).inter
          (isClosed_le ((continuous_apply 1).sub (continuous_apply 0)) continuous_const))
    have h1 := hC_sub (hsub ⟨![1, 0], Convex.apply_mem_subsetSums (mem_insert_self _ _), rfl⟩)
    have h2 := hC_sub (hsub ⟨![0, 1],
      Convex.apply_mem_subsetSums (mem_insert_of_mem (mem_singleton_self _)), rfl⟩)
    simp only [φ, vadd_eq_add, Set.mem_preimage, Set.mem_Icc, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h1 h2
    linarith

end MainTheorem

end Papers.arxiv_2512_03273
