module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Di Marco, Gianluca Somma, Davide
   Vittone, "A note on the diameter of small sub-Riemannian balls", arXiv:2505.02790,
   https://arxiv.org/abs/2505.02790, DOI: https://doi.org/10.1515/agms-2025-0037. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02790.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Papers.arxiv_2505_02790.Mollification

/-!
# `C^{1,1}` Closure Properties and Local Orthonormal Frames

This module develops closure properties of `IsC11On`, `IsC11FunOn`, and `IsC11VectorFieldOn` on
open domains, together with finite Gram–Schmidt orthonormalization for `C^{1,1}` sub-Riemannian
structures `IsC11SubRiemannian I m Δ g` for `arXiv:2505.02790` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_02790.IsC11On.exists_ball_lip_bound`, `isC11On_const`, `IsC11On.neg`,
  `IsC11On.add`, `IsC11On.sub`, `isC11On_finset_sum`, `IsC11On.smul`, `IsC11On.mul`,
  `IsC11On.comp_of_contDiffOn_two`, `IsC11On.inv`, `IsC11On.sqrt`, `IsC11On.comp_clm`.
- `Papers.arxiv_2505_02790.isC11FunOn_const`, `IsC11FunOn.neg`, `IsC11FunOn.add`,
  `IsC11FunOn.sub`, `IsC11FunOn.mul`, `IsC11FunOn.inv`, `IsC11FunOn.sqrt`,
  `isC11FunOn_finset_sum`.
- `Papers.arxiv_2505_02790.IsC11VectorFieldOn.isC11On_chartPullbackVF`,
  `IsC11VectorFieldOn.smul_fun`, `isC11VectorFieldOn_finset_sum`.
- `Papers.arxiv_2505_02790.exists_local_orthonormal_c11_frame`.

## Source correspondence

- `QUINQUIES.tex:129-143`, `QUINQUIES.tex:250` (local `C^{1,1}` orthonormal
  frame reduction in Appendix A)
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Manifold Metric Set TauCeti
open TauCeti.Manifold
open scoped ContDiff Manifold NNReal Real Topology

namespace Papers.arxiv_2505_02790

/-! ### 1. Euclidean `IsC11On` Closure on Open Sets -/

section C11OnClosure

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Around any point `x` in an open set `s`, a `C^{1,1}` map `f` is bounded and Lipschitz together
with `fderiv ℝ f` on a small open ball `ball x r ⊆ s`. -/
theorem IsC11On.exists_ball_lip_bound {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : IsC11On f s) {x : E} (hx : x ∈ s) :
    ∃ (r : ℝ) (K₀ K₁ M₀ M₁ : ℝ≥0), 0 < r ∧ ball x r ⊆ s ∧
      LipschitzOnWith K₀ f (ball x r) ∧ LipschitzOnWith K₁ (fderiv ℝ f) (ball x r) ∧
      (∀ y ∈ ball x r, ‖f y‖ ≤ (M₀ : ℝ)) ∧
      (∀ y ∈ ball x r, ‖fderiv ℝ f y‖ ≤ (M₁ : ℝ)) := by
  rw [isC11On_iff] at hf
  obtain ⟨r_s, hrs, hball_s⟩ := Metric.isOpen_iff.mp hs x hx
  have hf_lip0 : LocallyLipschitzOn (ball x r_s) f :=
    (hf.1.mono hball_s).locallyLipschitzOn (convex_ball x r_s)
  obtain ⟨K₀, t₀, ht₀, hL₀⟩ := hf_lip0 (mem_ball_self hrs)
  rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds (mem_ball_self hrs)), Metric.mem_nhds_iff]
    at ht₀
  obtain ⟨r₀, hr₀, hball₀⟩ := ht₀
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := hf.2 hx
  rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx), Metric.mem_nhds_iff] at ht₁
  obtain ⟨r₁, hr₁, hball₁⟩ := ht₁
  let r : ℝ := min r_s (min r₀ r₁)
  have hr : 0 < r := lt_min hrs (lt_min hr₀ hr₁)
  have hsub_s : ball x r ⊆ s := (ball_subset_ball (min_le_left _ _)).trans hball_s
  have hsub₀ : ball x r ⊆ t₀ :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hball₀
  have hsub₁ : ball x r ⊆ t₁ :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hball₁
  let M₀ : ℝ≥0 := ⟨‖f x‖ + (K₀ : ℝ) * r, by positivity⟩
  let M₁ : ℝ≥0 := ⟨‖fderiv ℝ f x‖ + (K₁ : ℝ) * r, by positivity⟩
  refine ⟨r, K₀, K₁, M₀, M₁, hr, hsub_s, hL₀.mono hsub₀, hL₁.mono hsub₁, ?_, ?_⟩
  · intro y hy
    have hd : dist (f y) (f x) ≤ (K₀ : ℝ) * dist y x :=
      (hL₀.mono hsub₀).dist_le_mul y hy x (mem_ball_self hr)
    have hdx : dist y x < r := mem_ball.mp hy
    calc ‖f y‖ = ‖f x + (f y - f x)‖ := by abel_nf
      _ ≤ ‖f x‖ + ‖f y - f x‖ := norm_add_le _ _
      _ = ‖f x‖ + dist (f y) (f x) := by rw [dist_eq_norm]
      _ ≤ ‖f x‖ + (K₀ : ℝ) * r := by gcongr; exact hd.trans (by gcongr)
  · intro y hy
    have hd : dist (fderiv ℝ f y) (fderiv ℝ f x) ≤ (K₁ : ℝ) * dist y x :=
      (hL₁.mono hsub₁).dist_le_mul y hy x (mem_ball_self hr)
    have hdx : dist y x < r := mem_ball.mp hy
    calc ‖fderiv ℝ f y‖ = ‖fderiv ℝ f x + (fderiv ℝ f y - fderiv ℝ f x)‖ := by abel_nf
      _ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ f y - fderiv ℝ f x‖ := norm_add_le _ _
      _ = ‖fderiv ℝ f x‖ + dist (fderiv ℝ f y) (fderiv ℝ f x) := by rw [dist_eq_norm]
      _ ≤ ‖fderiv ℝ f x‖ + (K₁ : ℝ) * r := by gcongr; exact hd.trans (by gcongr)

/-- Every constant map is `C^{1,1}` on any set `s`. -/
theorem isC11On_const (c : F) (s : Set E) : IsC11On (fun _ : E ↦ c) s := by
  rw [isC11On_iff]
  refine ⟨contDiffOn_const, fun x _ ↦ ⟨0, Set.univ, Filter.univ_mem, ?_⟩⟩
  refine LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ ?_
  have h0 : ∀ z : E, fderiv ℝ (fun _ : E ↦ c) z = 0 := fun z ↦ (hasFDerivAt_const c z).fderiv
  simp [h0 a, h0 b]

/-- Negation preserves `IsC11On` on an open set `s`. -/
theorem IsC11On.neg {f : E → F} {s : Set E} (hs : IsOpen s) (hf : IsC11On f s) :
    IsC11On (fun x ↦ -f x) s := by
  rw [isC11On_iff] at hf ⊢
  refine ⟨hf.1.neg, fun x hx ↦ ?_⟩
  obtain ⟨K, t, ht, hlip⟩ := hf.2 hx
  refine ⟨K, t ∩ s, inter_mem ht (nhdsWithin_le_nhds (hs.mem_nhds hx)), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  have hdy : fderiv ℝ (fun x ↦ -f x) y = -fderiv ℝ f y :=
    ((hf.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hy.2)).hasFDerivAt.neg.fderiv
  have hdz : fderiv ℝ (fun x ↦ -f x) z = -fderiv ℝ f z :=
    ((hf.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hz.2)).hasFDerivAt.neg.fderiv
  rw [hdy, hdz, dist_neg_neg]
  exact hlip.dist_le_mul y hy.1 z hz.1

/-- Addition preserves `IsC11On` on an open set `s`. -/
theorem IsC11On.add {f g : E → F} {s : Set E} (hs : IsOpen s) (hf : IsC11On f s)
    (hg : IsC11On g s) : IsC11On (fun x ↦ f x + g x) s := by
  rw [isC11On_iff] at hf hg ⊢
  refine ⟨hf.1.add hg.1, fun x hx ↦ ?_⟩
  obtain ⟨Kf, tf, htf, hLf⟩ := hf.2 hx
  obtain ⟨Kg, tg, htg, hLg⟩ := hg.2 hx
  refine ⟨Kf + Kg, tf ∩ tg ∩ s,
    inter_mem (inter_mem htf htg) (nhdsWithin_le_nhds (hs.mem_nhds hx)), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  have hfy := ((hf.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hy.2)).hasFDerivAt
  have hfz := ((hf.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hz.2)).hasFDerivAt
  have hgy := ((hg.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hy.2)).hasFDerivAt
  have hgz := ((hg.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hz.2)).hasFDerivAt
  have hay : fderiv ℝ (fun x ↦ f x + g x) y = fderiv ℝ f y + fderiv ℝ g y := (hfy.add hgy).fderiv
  have haz : fderiv ℝ (fun x ↦ f x + g x) z = fderiv ℝ f z + fderiv ℝ g z := (hfz.add hgz).fderiv
  rw [hay, haz, dist_eq_norm]
  calc ‖fderiv ℝ f y + fderiv ℝ g y - (fderiv ℝ f z + fderiv ℝ g z)‖
      = ‖(fderiv ℝ f y - fderiv ℝ f z) + (fderiv ℝ g y - fderiv ℝ g z)‖ := by abel_nf
    _ ≤ ‖fderiv ℝ f y - fderiv ℝ f z‖ + ‖fderiv ℝ g y - fderiv ℝ g z‖ := norm_add_le _ _
    _ ≤ (Kf : ℝ) * dist y z + (Kg : ℝ) * dist y z :=
        add_le_add (by simpa [dist_eq_norm] using hLf.dist_le_mul y hy.1.1 z hz.1.1)
          (by simpa [dist_eq_norm] using hLg.dist_le_mul y hy.1.2 z hz.1.2)
    _ = ((Kf + Kg : ℝ≥0) : ℝ) * dist y z := by push_cast; ring

/-- Subtraction preserves `IsC11On` on an open set `s`. -/
theorem IsC11On.sub {f g : E → F} {s : Set E} (hs : IsOpen s) (hf : IsC11On f s)
    (hg : IsC11On g s) : IsC11On (fun x ↦ f x - g x) s := by
  simpa only [sub_eq_add_neg] using hf.add hs (hg.neg hs)

/-- Finite sums preserve `IsC11On` on an open set `s`. -/
theorem isC11On_finset_sum {ι : Type*} {f : ι → E → F} {s : Set E} (hs : IsOpen s)
    (S : Finset ι) (hf : ∀ i ∈ S, IsC11On (f i) s) :
    IsC11On (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isC11On_const 0 s
  | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).add hs
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Scalar multiplication of a `C^{1,1}` map by a `C^{1,1}` real function is `C^{1,1}` on an
open set `s`. -/
theorem IsC11On.smul {c : E → ℝ} {f : E → F} {s : Set E} (hs : IsOpen s)
    (hc : IsC11On c s) (hf : IsC11On f s) : IsC11On (fun x ↦ c x • f x) s := by
  have hc_cd : ContDiffOn ℝ 1 c s := (isC11On_iff.mp hc).1
  have hf_cd : ContDiffOn ℝ 1 f s := (isC11On_iff.mp hf).1
  rw [isC11On_iff]
  refine ⟨hc_cd.smul hf_cd, fun x hx ↦ ?_⟩
  obtain ⟨rc, Kc0, Kc1, Mc0, Mc1, hrc, hsubc, hLc0, hLc1, hMc0, hMc1⟩ :=
    hc.exists_ball_lip_bound hs hx
  obtain ⟨rf, Kf0, Kf1, Mf0, Mf1, hrf, hsubf, hLf0, hLf1, hMf0, hMf1⟩ :=
    hf.exists_ball_lip_bound hs hx
  let r : ℝ := min rc rf
  have hr : 0 < r := lt_min hrc hrf
  have hbr_c : ball x r ⊆ ball x rc := ball_subset_ball (min_le_left _ _)
  have hbr_f : ball x r ⊆ ball x rf := ball_subset_ball (min_le_right _ _)
  let K : ℝ≥0 :=
    ⟨(Mc0 : ℝ) * Kf1 + Kc0 * Mf1 + Mc1 * Kf0 + Kc1 * Mf0, by positivity⟩
  refine ⟨K, ball x r, nhdsWithin_le_nhds (ball_mem_nhds x hr),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hcy := ((hc_cd.differentiableOn one_ne_zero).differentiableAt
    (hs.mem_nhds (hsubc (hbr_c hy)))).hasFDerivAt
  have hcz := ((hc_cd.differentiableOn one_ne_zero).differentiableAt
    (hs.mem_nhds (hsubc (hbr_c hz)))).hasFDerivAt
  have hfy := ((hf_cd.differentiableOn one_ne_zero).differentiableAt
    (hs.mem_nhds (hsubf (hbr_f hy)))).hasFDerivAt
  have hfz := ((hf_cd.differentiableOn one_ne_zero).differentiableAt
    (hs.mem_nhds (hsubf (hbr_f hz)))).hasFDerivAt
  have hsy : fderiv ℝ (fun x ↦ c x • f x) y =
      c y • fderiv ℝ f y + (fderiv ℝ c y).smulRight (f y) := (hcy.smul hfy).fderiv
  have hsz : fderiv ℝ (fun x ↦ c x • f x) z =
      c z • fderiv ℝ f z + (fderiv ℝ c z).smulRight (f z) := (hcz.smul hfz).fderiv
  rw [hsy, hsz, dist_eq_norm]
  have hsplit : c y • fderiv ℝ f y + (fderiv ℝ c y).smulRight (f y) -
      (c z • fderiv ℝ f z + (fderiv ℝ c z).smulRight (f z)) =
      (c y • fderiv ℝ f y - c z • fderiv ℝ f z) +
        ((fderiv ℝ c y).smulRight (f y) - (fderiv ℝ c z).smulRight (f z)) := by abel
  rw [hsplit]
  have hT1 : ‖c y • fderiv ℝ f y - c z • fderiv ℝ f z‖ ≤
      ((Mc0 : ℝ) * Kf1 + Kc0 * Mf1) * dist y z := by
    calc ‖c y • fderiv ℝ f y - c z • fderiv ℝ f z‖
        ≤ |c y - c z| * ‖fderiv ℝ f y‖ + |c z| * ‖fderiv ℝ f y - fderiv ℝ f z‖ :=
          norm_smul_sub_smul_le _ _ _ _
      _ ≤ ((Kc0 : ℝ) * dist y z) * Mf1 + Mc0 * ((Kf1 : ℝ) * dist y z) := by
          gcongr
          · simpa only [Real.dist_eq] using hLc0.dist_le_mul y (hbr_c hy) z (hbr_c hz)
          · exact hMf1 y (hbr_f hy)
          · rw [← Real.norm_eq_abs]; exact hMc0 z (hbr_c hz)
          · simpa only [dist_eq_norm] using hLf1.dist_le_mul y (hbr_f hy) z (hbr_f hz)
      _ = ((Mc0 : ℝ) * Kf1 + Kc0 * Mf1) * dist y z := by ring
  have hT2 : ‖(fderiv ℝ c y).smulRight (f y) - (fderiv ℝ c z).smulRight (f z)‖ ≤
      ((Mc1 : ℝ) * Kf0 + Kc1 * Mf0) * dist y z := by
    have hs2 : (fderiv ℝ c y).smulRight (f y) - (fderiv ℝ c z).smulRight (f z) =
        (fderiv ℝ c y).smulRight (f y - f z) +
          (fderiv ℝ c y - fderiv ℝ c z).smulRight (f z) := by
      apply ContinuousLinearMap.ext; intro v; simp [sub_smul, smul_sub]
    rw [hs2]
    calc ‖(fderiv ℝ c y).smulRight (f y - f z) +
            (fderiv ℝ c y - fderiv ℝ c z).smulRight (f z)‖
        ≤ ‖fderiv ℝ c y‖ * ‖f y - f z‖ + ‖fderiv ℝ c y - fderiv ℝ c z‖ * ‖f z‖ :=
          (norm_add_le _ _).trans (add_le_add (opNorm_smulRight_le' _ _) (opNorm_smulRight_le' _ _))
      _ ≤ (Mc1 : ℝ) * ((Kf0 : ℝ) * dist y z) + ((Kc1 : ℝ) * dist y z) * Mf0 := by
          gcongr
          · exact hMc1 y (hbr_c hy)
          · simpa only [dist_eq_norm] using hLf0.dist_le_mul y (hbr_f hy) z (hbr_f hz)
          · simpa only [dist_eq_norm] using hLc1.dist_le_mul y (hbr_c hy) z (hbr_c hz)
          · exact hMf0 z (hbr_f hz)
      _ = ((Mc1 : ℝ) * Kf0 + Kc1 * Mf0) * dist y z := by ring
  exact (norm_add_le _ _).trans
    (by change _ ≤ ((Mc0 : ℝ) * Kf1 + Kc0 * Mf1 + Mc1 * Kf0 + Kc1 * Mf0) * dist y z; linarith)

/-- Multiplication of two `C^{1,1}` real functions is `C^{1,1}` on an open set `s`. -/
theorem IsC11On.mul {f g : E → ℝ} {s : Set E} (hs : IsOpen s) (hf : IsC11On f s)
    (hg : IsC11On g s) : IsC11On (fun x ↦ f x * g x) s := hf.smul hs hg

/-- Composition of a `C²` map on an open set `u` with a `C^{1,1}` map on an open set `s` is
`C^{1,1}` on `s`. -/
theorem IsC11On.comp_of_contDiffOn_two {φ : F → G} {f : E → F} {s : Set E} {u : Set F}
    (hs : IsOpen s) (hu : IsOpen u) (hφ : ContDiffOn ℝ 2 φ u) (hf : IsC11On f s)
    (hmaps : MapsTo f s u) : IsC11On (φ ∘ f) s := by
  have hφ_c11 : IsC11On φ u := isC11On_of_contDiffOn_two hu hφ
  have hφ_cd : ContDiffOn ℝ 1 φ u := (isC11On_iff.mp hφ_c11).1
  have hf_cd : ContDiffOn ℝ 1 f s := (isC11On_iff.mp hf).1
  rw [isC11On_iff]
  refine ⟨(hφ.of_le (by norm_num)).comp hf_cd hmaps, fun x hx ↦ ?_⟩
  obtain ⟨rφ, _, Kφ1, _, Mφ1, hrφ, hsubu, _, hLφ1, _, hMφ1⟩ :=
    hφ_c11.exists_ball_lip_bound hu (hmaps hx)
  obtain ⟨rf, Kf0, Kf1, _, Mf1, hrf, hsubf, hLf0, hLf1, _, hMf1⟩ :=
    hf.exists_ball_lip_bound hs hx
  have hf_cont : ContinuousAt f x := hf_cd.continuousOn.continuousAt (hs.mem_nhds hx)
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.mem_nhds_iff.mp (hf_cont.preimage_mem_nhds (ball_mem_nhds _ hrφ))
  let r : ℝ := min rf r₀
  have hr : 0 < r := lt_min hrf hr₀
  have hbr_f : ball x r ⊆ ball x rf := ball_subset_ball (min_le_left _ _)
  have hbr_0 : MapsTo f (ball x r) (ball (f x) rφ) :=
    fun y hy ↦ hball₀ (ball_subset_ball (min_le_right _ _) hy)
  let K : ℝ≥0 := ⟨(Kφ1 : ℝ) * Kf0 * Mf1 + Mφ1 * Kf1, by positivity⟩
  refine ⟨K, ball x r, nhdsWithin_le_nhds (ball_mem_nhds x hr),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hfy := ((hf_cd.differentiableOn one_ne_zero).differentiableAt
    (hs.mem_nhds (hsubf (hbr_f hy)))).hasFDerivAt
  have hfz := ((hf_cd.differentiableOn one_ne_zero).differentiableAt
    (hs.mem_nhds (hsubf (hbr_f hz)))).hasFDerivAt
  have hφy := ((hφ_cd.differentiableOn one_ne_zero).differentiableAt
    (hu.mem_nhds (hsubu (hbr_0 hy)))).hasFDerivAt
  have hφz := ((hφ_cd.differentiableOn one_ne_zero).differentiableAt
    (hu.mem_nhds (hsubu (hbr_0 hz)))).hasFDerivAt
  rw [(hφy.comp y hfy).fderiv, (hφz.comp z hfz).fderiv, dist_eq_norm]
  calc ‖(fderiv ℝ φ (f y)).comp (fderiv ℝ f y) - (fderiv ℝ φ (f z)).comp (fderiv ℝ f z)‖
      ≤ ‖fderiv ℝ φ (f y) - fderiv ℝ φ (f z)‖ * ‖fderiv ℝ f y‖ +
          ‖fderiv ℝ φ (f z)‖ * ‖fderiv ℝ f y - fderiv ℝ f z‖ :=
        norm_clm_comp_sub_le _ _ _ _
    _ ≤ ((Kφ1 : ℝ) * dist (f y) (f z)) * Mf1 + Mφ1 * ((Kf1 : ℝ) * dist y z) := by
        gcongr
        · simpa only [dist_eq_norm] using hLφ1.dist_le_mul (f y) (hbr_0 hy) (f z) (hbr_0 hz)
        · exact hMf1 y (hbr_f hy)
        · exact hMφ1 (f z) (hbr_0 hz)
        · simpa only [dist_eq_norm] using hLf1.dist_le_mul y (hbr_f hy) z (hbr_f hz)
    _ ≤ ((Kφ1 : ℝ) * ((Kf0 : ℝ) * dist y z)) * Mf1 + Mφ1 * ((Kf1 : ℝ) * dist y z) := by
        gcongr; exact hLf0.dist_le_mul y (hbr_f hy) z (hbr_f hz)
    _ = (K : ℝ) * dist y z := by
        change _ = ((Kφ1 : ℝ) * Kf0 * Mf1 + Mφ1 * Kf1) * dist y z; ring

/-- Reciprocal of a nowhere-vanishing `C^{1,1}` real function is `C^{1,1}` on an open set `s`. -/
theorem IsC11On.inv {f : E → ℝ} {s : Set E} (hs : IsOpen s) (hf : IsC11On f s)
    (hf0 : ∀ x ∈ s, f x ≠ 0) : IsC11On (fun x ↦ (f x)⁻¹) s :=
  hf.comp_of_contDiffOn_two hs isOpen_compl_singleton (contDiffOn_inv ℝ) fun x hx ↦ hf0 x hx

/-- Square root of a strictly positive `C^{1,1}` real function is `C^{1,1}` on an open set `s`. -/
theorem IsC11On.sqrt {f : E → ℝ} {s : Set E} (hs : IsOpen s) (hf : IsC11On f s)
    (hf_pos : ∀ x ∈ s, 0 < f x) : IsC11On (fun x ↦ Real.sqrt (f x)) s :=
  hf.comp_of_contDiffOn_two hs isOpen_Ioi
    (contDiffOn_id.sqrt fun _ hx ↦ ne_of_gt hx) fun x hx ↦ hf_pos x hx

/-- Precomposition of a `C^{1,1}` map with a continuous linear map `L` is `C^{1,1}`. -/
theorem IsC11On.comp_clm {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {f : E → F} {s : Set E} {s₀ : Set E₀} (hs : IsOpen s) (hs₀ : IsOpen s₀)
    (hf : IsC11On f s) (L : E₀ →L[ℝ] E) (hmaps : MapsTo L s₀ s) :
    IsC11On (fun x ↦ f (L x)) s₀ := by
  rw [isC11On_iff] at hf ⊢
  refine ⟨hf.1.comp L.contDiff.contDiffOn hmaps, fun x hx ↦ ?_⟩
  obtain ⟨K, t, ht, hlip⟩ := hf.2 (hmaps hx)
  rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds (hmaps hx))] at ht
  refine ⟨K * ‖L‖₊ ^ 2, s₀ ∩ L ⁻¹' t,
    inter_mem (nhdsWithin_le_nhds (hs₀.mem_nhds hx))
      (nhdsWithin_le_nhds (L.continuous.continuousAt.preimage_mem_nhds ht)), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  have hfy :=
    ((hf.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds (hmaps hy.1))).hasFDerivAt
  have hfz :=
    ((hf.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds (hmaps hz.1))).hasFDerivAt
  have hcy : fderiv ℝ (fun x ↦ f (L x)) y = (fderiv ℝ f (L y)).comp L :=
    (hfy.comp y L.hasFDerivAt).fderiv
  have hcz : fderiv ℝ (fun x ↦ f (L x)) z = (fderiv ℝ f (L z)).comp L :=
    (hfz.comp z L.hasFDerivAt).fderiv
  rw [hcy, hcz, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
  calc ‖(fderiv ℝ f (L y) - fderiv ℝ f (L z)).comp L‖
      ≤ ‖fderiv ℝ f (L y) - fderiv ℝ f (L z)‖ * ‖L‖ := opNorm_comp_le _ _
    _ ≤ ((K : ℝ) * dist (L y) (L z)) * ‖L‖ := by
        gcongr; simpa [dist_eq_norm] using hlip.dist_le_mul (L y) hy.2 (L z) hz.2
    _ ≤ ((K : ℝ) * (‖L‖ * dist y z)) * ‖L‖ := by
        gcongr; exact (L.lipschitzWith.dist_le_mul y z).trans_eq (by rw [coe_nnNorm])
    _ = ((K * ‖L‖₊ ^ 2 : ℝ≥0) : ℝ) * dist y z := by
        push_cast; ring

end C11OnClosure

/-! ### 2. Manifold `IsC11FunOn` and `IsC11VectorFieldOn` Closure on Open Sets -/

section ManifoldC11Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [ChartedSpace H M] in
private theorem isOpen_chart_dom [I.Boundaryless] {e : OpenPartialHomeomorph M H} {U : Set M}
    (hU : IsOpen U) : IsOpen ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U) := by
  have htarg : IsOpen (e.extend I).target := by
    rw [e.extend_target, I.range_eq_univ, inter_univ]
    exact e.open_target.preimage I.continuous_symm
  have hcont : ContinuousOn (e.extend I).symm (e.extend I).target := by
    rw [e.extend_target, I.range_eq_univ, inter_univ]
    exact e.continuousOn_invFun.comp I.continuous_symm.continuousOn fun _ hz ↦ hz
  exact hcont.isOpen_inter_preimage htarg hU

private theorem isC11FunOn_chart [IsManifold I ∞ M]
    {f : M → ℝ} {U : Set M} (hf : IsC11FunOn I f U)
    {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) :
    IsC11On (f ∘ (e.extend I).symm) ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U) := by
  rw [isC11FunOn_iff] at hf
  rw [isC11On_iff]
  have he_inv : ContMDiffOn 𝓘(ℝ, E) I ∞ (e.extend I).symm (e.extend I).target := by
    rw [e.extend_target, ← I.image_eq]
    exact contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas (n := ∞) he)
  have hcd := contMDiffOn_iff_contDiffOn.mp
    (hf.1.comp ((he_inv.of_le (by norm_num)).mono inter_subset_left) fun _ hz ↦ hz.2)
  exact ⟨hcd, hf.2 e he⟩

/-- Every constant function on `M` is `C^{1,1}` on any subset `U`. -/
theorem isC11FunOn_const (I : ModelWithCorners ℝ E H) (c : ℝ) (U : Set M) :
    IsC11FunOn I (fun _ ↦ c) U := by
  rw [isC11FunOn_iff]
  refine ⟨contMDiffOn_const, fun e _ ↦ ?_⟩
  exact (isC11On_iff.mp (isC11On_const c ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U))).2

/-- Negation preserves `IsC11FunOn` on an open set `U`. -/
theorem IsC11FunOn.neg [I.Boundaryless] [IsManifold I ∞ M] {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : IsC11FunOn I f U) : IsC11FunOn I (fun x ↦ -f x) U := by
  rw [isC11FunOn_iff]
  exact ⟨(isC11FunOn_iff.mp hf).1.neg, fun _ he ↦
    (isC11On_iff.mp ((isC11FunOn_chart hf he).neg (isOpen_chart_dom hU))).2⟩

/-- Addition preserves `IsC11FunOn` on an open set `U`. -/
theorem IsC11FunOn.add [I.Boundaryless] [IsManifold I ∞ M] {f g : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : IsC11FunOn I f U) (hg : IsC11FunOn I g U) :
    IsC11FunOn I (fun x ↦ f x + g x) U := by
  rw [isC11FunOn_iff]
  exact ⟨(isC11FunOn_iff.mp hf).1.add (isC11FunOn_iff.mp hg).1, fun _ he ↦
    (isC11On_iff.mp ((isC11FunOn_chart hf he).add (isOpen_chart_dom hU)
      (isC11FunOn_chart hg he))).2⟩

/-- Subtraction preserves `IsC11FunOn` on an open set `U`. -/
theorem IsC11FunOn.sub [I.Boundaryless] [IsManifold I ∞ M] {f g : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : IsC11FunOn I f U) (hg : IsC11FunOn I g U) :
    IsC11FunOn I (fun x ↦ f x - g x) U := by
  rw [isC11FunOn_iff]
  exact ⟨(isC11FunOn_iff.mp hf).1.sub (isC11FunOn_iff.mp hg).1, fun _ he ↦
    (isC11On_iff.mp ((isC11FunOn_chart hf he).sub (isOpen_chart_dom hU)
      (isC11FunOn_chart hg he))).2⟩

/-- Multiplication preserves `IsC11FunOn` on an open set `U`. -/
theorem IsC11FunOn.mul [I.Boundaryless] [IsManifold I ∞ M] {f g : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : IsC11FunOn I f U) (hg : IsC11FunOn I g U) :
    IsC11FunOn I (fun x ↦ f x * g x) U := by
  have hchart : ∀ e ∈ atlas H M,
      IsC11On ((fun x ↦ f x * g x) ∘ (e.extend I).symm)
        ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U) := fun _ he ↦
    (isC11FunOn_chart hf he).mul (isOpen_chart_dom hU) (isC11FunOn_chart hg he)
  rw [isC11FunOn_iff]
  refine ⟨fun p hp ↦ ?_, fun e he ↦ (isC11On_iff.mp (hchart e he)).2⟩
  let e := chartAt H p
  have he_atlas : e ∈ atlas H M := chart_mem_atlas H p
  have hs_open : IsOpen (U ∩ (e.extend I).source) := by
    rw [e.extend_source]; exact hU.inter e.open_source
  have hp_mem : p ∈ U ∩ (e.extend I).source := by
    refine ⟨hp, ?_⟩; rw [e.extend_source]; exact mem_chart_source H p
  have he_cd : ContMDiffOn I 𝓘(ℝ, E) ∞ (e.extend I) (e.extend I).source := by
    rw [e.extend_source]
    exact e.contMDiffOn_extend (IsManifold.subset_maximalAtlas (n := ∞) he_atlas)
  have hcomp_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1
      ((fun x ↦ f x * g x) ∘ (e.extend I).symm)
      ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.mpr (isC11On_iff.mp (hchart e he_atlas)).1
  have hprod : ContMDiffOn I 𝓘(ℝ, ℝ) 1
      (((fun x ↦ f x * g x) ∘ (e.extend I).symm) ∘ (e.extend I))
      (U ∩ (e.extend I).source) := by
    refine hcomp_cd.comp ((he_cd.of_le (by norm_num)).mono inter_subset_right) fun x hx ↦ ?_
    refine ⟨(e.extend I).map_source hx.2, ?_⟩
    change (e.extend I).symm ((e.extend I) x) ∈ U
    rw [(e.extend I).left_inv hx.2]
    exact hx.1
  have hlocal : ContMDiffOn I 𝓘(ℝ, ℝ) 1 (fun x ↦ f x * g x) (U ∩ (e.extend I).source) :=
    hprod.congr fun x hx ↦ by
      dsimp only [Function.comp_def]
      rw [(e.extend I).left_inv hx.2]
  exact (hlocal p hp_mem).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (hs_open.mem_nhds hp_mem))

/-- Reciprocal preserves `IsC11FunOn` for nowhere-vanishing functions on an open set `U`. -/
theorem IsC11FunOn.inv [I.Boundaryless] [IsManifold I ∞ M] {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : IsC11FunOn I f U) (hf0 : ∀ x ∈ U, f x ≠ 0) :
    IsC11FunOn I (fun x ↦ (f x)⁻¹) U := by
  rw [isC11FunOn_iff]
  exact ⟨(isC11FunOn_iff.mp hf).1.inv₀ hf0, fun _ he ↦
    (isC11On_iff.mp ((isC11FunOn_chart hf he).inv (isOpen_chart_dom hU) fun _ hz ↦ hf0 _ hz.2)).2⟩

/-- Square root preserves `IsC11FunOn` for strictly positive functions on an open set `U`. -/
theorem IsC11FunOn.sqrt [I.Boundaryless] [IsManifold I ∞ M] {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : IsC11FunOn I f U) (hf_pos : ∀ x ∈ U, 0 < f x) :
    IsC11FunOn I (fun x ↦ Real.sqrt (f x)) U := by
  rw [isC11FunOn_iff]
  refine ⟨fun x hx ↦ ?_, fun _ he ↦ ?_⟩
  · exact (Real.contDiffAt_sqrt (ne_of_gt (hf_pos x hx))).contMDiffAt.comp_contMDiffWithinAt x
      ((isC11FunOn_iff.mp hf).1 x hx)
  · exact (isC11On_iff.mp ((isC11FunOn_chart hf he).sqrt (isOpen_chart_dom hU)
      fun _ hz ↦ hf_pos _ hz.2)).2

/-- Finite sums preserve `IsC11FunOn` on an open set `U`. -/
theorem isC11FunOn_finset_sum [I.Boundaryless] [IsManifold I ∞ M] {ι : Type*}
    {f : ι → M → ℝ} {U : Set M} (hU : IsOpen U) (S : Finset ι)
    (hf : ∀ i ∈ S, IsC11FunOn I (f i) U) : IsC11FunOn I (fun x ↦ ∑ i ∈ S, f i x) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isC11FunOn_const I 0 U
  | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).add hU
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The coordinate pullback `chartPullbackVF I e X` of a `C^{1,1}` vector field `X` on an open
set `U` is `IsC11On` on `(e.extend I).target ∩ (e.extend I).symm ⁻¹' U`. -/
theorem IsC11VectorFieldOn.isC11On_chartPullbackVF [IsManifold I ∞ M]
    {X : (p : M) → TangentSpace I p} {U : Set M}
    (hX : IsC11VectorFieldOn I X U) {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) :
    IsC11On (chartPullbackVF I e X) ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U) := by
  rw [isC11VectorFieldOn_iff] at hX
  rw [isC11On_iff]
  let s := (e.extend I).target ∩ (e.extend I).symm ⁻¹' U
  have he_cd : ContMDiffOn I 𝓘(ℝ, E) ∞ (e.extend I) (e.extend I).source := by
    rw [e.extend_source]; exact e.contMDiffOn_extend (IsManifold.subset_maximalAtlas (n := ∞) he)
  have he_inv : ContMDiffOn 𝓘(ℝ, E) I ∞ (e.extend I).symm (e.extend I).target := by
    rw [e.extend_target, ← I.image_eq]
    exact contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas (n := ∞) he)
  have hopen_src : IsOpen (e.extend I).source := by rw [e.extend_source]; exact e.open_source
  have htm : ContMDiffOn I.tangent 𝓘(ℝ, E).tangent 1
      (tangentMapWithin I 𝓘(ℝ, E) (e.extend I) (e.extend I).source)
      (Bundle.TotalSpace.proj ⁻¹' (e.extend I).source) :=
    he_cd.contMDiffOn_tangentMapWithin (m := 1) (by norm_num) hopen_src.uniqueMDiffOn
  have hlift : ContMDiffOn 𝓘(ℝ, E) I.tangent 1
      (fun z ↦ (TotalSpace.mk' E ((e.extend I).symm z) (X ((e.extend I).symm z)) :
        TangentBundle I M)) s :=
    hX.1.comp ((he_inv.of_le (by norm_num)).mono inter_subset_left) fun _ hz ↦ hz.2
  have hsnd : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) 1
      (fun z : TangentBundle 𝓘(ℝ, E) E ↦ z.2) :=
    contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := 1)
  have hcomp_md : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1
      (fun z ↦ (tangentMapWithin I 𝓘(ℝ, E) (e.extend I) (e.extend I).source
        (TotalSpace.mk' E ((e.extend I).symm z) (X ((e.extend I).symm z)))).2) s :=
    hsnd.comp_contMDiffOn (htm.comp hlift fun _ hz ↦ by
      rw [mem_preimage]; exact (e.extend I).map_target hz.1)
  have hcomp_cd : ContDiffOn ℝ 1 (chartPullbackVF I e X) s := by
    refine (contMDiffOn_iff_contDiffOn.mp hcomp_md).congr fun z hz ↦ ?_
    have hsrc : (e.extend I).symm z ∈ (e.extend I).source := (e.extend I).map_target hz.1
    change chartPullbackVF I e X z =
      mfderivWithin I 𝓘(ℝ, E) (e.extend I) (e.extend I).source ((e.extend I).symm z)
        (X ((e.extend I).symm z))
    rw [chartPullbackVF_apply, mfderivWithin_eq_mfderiv (hopen_src.uniqueMDiffOn _ hsrc)
      ((he_cd.mdifferentiableOn (by norm_num)).mdifferentiableAt (hopen_src.mem_nhds hsrc))]
  exact ⟨hcomp_cd, hX.2 e he⟩

/-- Scalar multiplication of a `C^{1,1}` vector field by a `C^{1,1}` function is `C^{1,1}` on
an open set `U`. -/
theorem IsC11VectorFieldOn.smul_fun [I.Boundaryless] [IsManifold I ∞ M]
    {c : M → ℝ} {X : (p : M) → TangentSpace I p} {U : Set M} (hU : IsOpen U)
    (hc : IsC11FunOn I c U) (hX : IsC11VectorFieldOn I X U) :
    IsC11VectorFieldOn I (fun p ↦ c p • X p) U := by
  rw [isC11VectorFieldOn_iff]
  refine ⟨(isC11FunOn_iff.mp hc).1.smul_section (isC11VectorFieldOn_iff.mp hX).1, fun e he ↦ ?_⟩
  have heq : chartPullbackVF I e (fun p ↦ c p • X p) =
      fun z ↦ (c ∘ (e.extend I).symm) z • chartPullbackVF I e X z := by
    funext z
    simp only [chartPullbackVF_apply, Function.comp_apply]
    exact (mfderiv I 𝓘(ℝ, E) (e.extend I) _).map_smul _ _
  rw [heq]
  exact (isC11On_iff.mp ((isC11FunOn_chart hc he).smul (isOpen_chart_dom hU)
    (hX.isC11On_chartPullbackVF he))).2

/-- Finite sums of `C^{1,1}` vector fields are `C^{1,1}` on an open set `U`. -/
theorem isC11VectorFieldOn_finset_sum [I.Boundaryless] [IsManifold I ∞ M] {ι : Type*}
    {X : ι → (p : M) → TangentSpace I p} {U : Set M} (hU : IsOpen U) (S : Finset ι)
    (hX : ∀ i ∈ S, IsC11VectorFieldOn I (X i) U) :
    IsC11VectorFieldOn I (fun p ↦ ∑ i ∈ S, X i p) U := by
  rw [isC11VectorFieldOn_iff]
  refine ⟨ContMDiffOn.sum_section (fun i hi ↦ (isC11VectorFieldOn_iff.mp (hX i hi)).1),
    fun e he ↦ ?_⟩
  have heq : chartPullbackVF I e (fun p ↦ ∑ i ∈ S, X i p) =
      fun z ↦ ∑ i ∈ S, chartPullbackVF I e (X i) z := by
    funext z
    simp only [chartPullbackVF_apply]
    exact map_sum (mfderiv I 𝓘(ℝ, E) (e.extend I) _) _ _
  rw [heq]
  exact (isC11On_iff.mp (isC11On_finset_sum (isOpen_chart_dom hU) S
    fun i hi ↦ (hX i hi).isC11On_chartPullbackVF he)).2

end ManifoldC11Closure

/-! ### 3. Local `C^{1,1}` Gram–Schmidt Orthonormalization (`QUINQUIES.tex:250`) -/

section LocalGramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem bilinear_sum_left_right {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : Fin n → V) (a b : Fin n → ℝ) :
    B (∑ i : Fin n, a i • v i) (∑ j : Fin n, b j • v j) =
      ∑ i : Fin n, ∑ j : Fin n, a i * b j * B (v i) (v j) := by
  simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem gram_schmidt_step [I.Boundaryless] [IsManifold I ∞ M]
    {m : ℕ} {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ}
    (hg_symm : ∀ (p : M) (u v : Δ p), g p u v = g p v u)
    (hg_pos : ∀ (p : M) (v : Δ p), v ≠ 0 → 0 < g p v v)
    {U : Set M} (hU : IsOpen U)
    {X : Fin m → (y : M) → TangentSpace I y}
    (hFrame : IsDistributionFrameOn I 1 Δ X U)
    {G : Fin m → Fin m → M → ℝ} (hG_c11 : ∀ i j, IsC11FunOn I (G i j) U)
    (hG_eq : ∀ i j, ∀ y ∈ U, ∀ (hi : X i y ∈ Δ y) (hj : X j y ∈ Δ y),
      G i j y = g y ⟨X i y, hi⟩ ⟨X j y, hj⟩) :
    ∀ k ≤ m, ∃ A : Fin k → Fin m → M → ℝ,
      (∀ i l, IsC11FunOn I (A i l) U) ∧
      (∀ (i : Fin k) (l : Fin m), i.1 < l.1 → ∀ y ∈ U, A i l y = 0) ∧
      (∀ (i j : Fin k), ∀ y ∈ U,
        let e : Fin k → (y : M) → TangentSpace I y := fun r z ↦ ∑ l : Fin m, A r l z • X l z
        ∀ (hi : e i y ∈ Δ y) (hj : e j y ∈ Δ y),
          g y ⟨e i y, hi⟩ ⟨e j y, hj⟩ = if i = j then 1 else 0) := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
      intro hk
      obtain ⟨A₀, hA₀_c11, hA₀_tri, hA₀_orth⟩ := ih (Nat.le_of_succ_le hk)
      have hX_mem : ∀ l : Fin m, ∀ y ∈ U, X l y ∈ Δ y := fun l y hy ↦ by
        rw [← hFrame.span_eq hy]; exact Submodule.subset_span ⟨l, rfl⟩
      let kFin : Fin m := ⟨k, hk⟩
      let c : Fin k → M → ℝ := fun j y ↦ ∑ l : Fin m, A₀ j l y * G kFin l y
      have hc_c11 : ∀ j : Fin k, IsC11FunOn I (c j) U := fun j ↦
        isC11FunOn_finset_sum hU Finset.univ fun l _ ↦ (hA₀_c11 j l).mul hU (hG_c11 kFin l)
      let B : Fin m → M → ℝ := fun l y ↦
        (if l = kFin then (1 : ℝ) else 0) - ∑ j : Fin k, c j y * A₀ j l y
      have hB_c11 : ∀ l : Fin m, IsC11FunOn I (B l) U := fun l ↦
        (isC11FunOn_const I _ U).sub hU
          (isC11FunOn_finset_sum hU Finset.univ fun j _ ↦ (hc_c11 j).mul hU (hA₀_c11 j l))
      let w : (y : M) → TangentSpace I y := fun y ↦ ∑ l : Fin m, B l y • X l y
      have hw_mem : ∀ y ∈ U, w y ∈ Δ y := fun y hy ↦
        Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (hX_mem l y hy)
      let normSq : M → ℝ := fun y ↦
        ∑ a : Fin m, ∑ b : Fin m, B a y * B b y * G a b y
      have hnormSq_c11 : IsC11FunOn I normSq U :=
        isC11FunOn_finset_sum hU Finset.univ fun a _ ↦
          isC11FunOn_finset_sum hU Finset.univ fun b _ ↦
            ((hB_c11 a).mul hU (hB_c11 b)).mul hU (hG_c11 a b)
      have hnormSq_eq : ∀ y (hy : y ∈ U),
          normSq y = g y ⟨w y, hw_mem y hy⟩ ⟨w y, hw_mem y hy⟩ := by
        intro y hy
        have hweq : (⟨w y, hw_mem y hy⟩ : Δ y) =
            ∑ l : Fin m, B l y • ⟨X l y, hX_mem l y hy⟩ := by
          apply Subtype.ext; simp [w]
        rw [hweq, bilinear_sum_left_right (g y)]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hG_eq a b y hy (hX_mem a y hy) (hX_mem b y hy)]
      have hBk_one : ∀ y ∈ U, B kFin y = 1 := fun y hy ↦ by
        dsimp only [B]
        simp only [↓reduceIte]
        rw [Finset.sum_eq_zero]
        · ring
        · intro j _
          rw [hA₀_tri j kFin j.2 y hy, mul_zero]
      have hnormSq_pos : ∀ y ∈ U, 0 < normSq y := fun y hy ↦ by
        rw [hnormSq_eq y hy]
        refine hg_pos y ⟨w y, hw_mem y hy⟩ ?_
        intro hw0
        have hw_vec : ∑ l : Fin m, B l y • X l y = 0 := by
          simpa [w] using congrArg Subtype.val hw0
        have hcoef := (Fintype.linearIndependent_iff.mp (hFrame.linearIndependent hy))
          (fun l ↦ B l y) hw_vec kFin
        linarith [hBk_one y hy]
      let invNorm : M → ℝ := fun y ↦ (Real.sqrt (normSq y))⁻¹
      have hinvNorm_c11 : IsC11FunOn I invNorm U :=
        (hnormSq_c11.sqrt hU hnormSq_pos).inv hU fun y hy ↦
          ne_of_gt (Real.sqrt_pos.mpr (hnormSq_pos y hy))
      let A : Fin (k + 1) → Fin m → M → ℝ :=
        Fin.snoc A₀ (fun l y ↦ invNorm y * B l y)
      refine ⟨A, ?_, ?_, ?_⟩
      · intro i l
        refine Fin.lastCases ?_ ?_ i
        · simp only [A, Fin.snoc_last]; exact hinvNorm_c11.mul hU (hB_c11 l)
        · intro j; simp only [A, Fin.snoc_castSucc]; exact hA₀_c11 j l
      · intro i l hil y hy
        revert hil
        refine Fin.lastCases (fun hil' ↦ ?_) (fun j hil' ↦ ?_) i
        · simp only [A, Fin.snoc_last]
          have hne : l ≠ kFin := Fin.ne_of_gt hil'
          have hsum0 : ∑ j : Fin k, c j y * A₀ j l y = 0 := Finset.sum_eq_zero fun j _ ↦ by
            rw [hA₀_tri j l (lt_trans j.2 hil') y hy, mul_zero]
          simp [B, hne, hsum0]
        · simpa only [A, Fin.snoc_castSucc] using hA₀_tri j l hil' y hy
      · intro i j y hy hi hj
        let e₀ : Fin k → (y : M) → TangentSpace I y := fun r z ↦ ∑ l : Fin m, A₀ r l z • X l z
        have he₀_mem : ∀ r : Fin k, e₀ r y ∈ Δ y := fun r ↦
          Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (hX_mem l y hy)
        have hc_eq : ∀ r : Fin k,
            g y ⟨X kFin y, hX_mem kFin y hy⟩ ⟨e₀ r y, he₀_mem r⟩ = c r y := fun r ↦ by
          have hr_sub : (⟨e₀ r y, he₀_mem r⟩ : Δ y) =
              ∑ l : Fin m, A₀ r l y • ⟨X l y, hX_mem l y hy⟩ := by
            apply Subtype.ext; simp [e₀]
          rw [hr_sub, map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_smul, smul_eq_mul,
            ← hG_eq kFin l y hy (hX_mem kFin y hy) (hX_mem l y hy), mul_comm]
        have hw_orth : ∀ r : Fin k, g y ⟨w y, hw_mem y hy⟩ ⟨e₀ r y, he₀_mem r⟩ = 0 := fun r ↦ by
          have hweq : (⟨w y, hw_mem y hy⟩ : Δ y) =
              ⟨X kFin y, hX_mem kFin y hy⟩ -
                ∑ j' : Fin k, c j' y • ⟨e₀ j' y, he₀_mem j'⟩ := by
            apply Subtype.ext
            simp only [AddSubgroupClass.coe_sub, Submodule.coe_sum, SetLike.val_smul, w, e₀]
            have hsum_eq1 : (∑ l : Fin m, B l y • X l y) =
                (∑ l : Fin m, (if l = kFin then (1 : ℝ) else 0) • X l y) -
                  ∑ l : Fin m, (∑ j' : Fin k, c j' y * A₀ j' l y) • X l y := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [B]; rw [sub_smul]
            have hsum_eq2 : (∑ l : Fin m, (if l = kFin then (1 : ℝ) else 0) • X l y) =
                X kFin y := by simp
            have hsum_eq3 : (∑ l : Fin m, (∑ j' : Fin k, c j' y * A₀ j' l y) • X l y) =
                ∑ j' : Fin k, c j' y • ∑ l : Fin m, A₀ j' l y • X l y := by
              simp_rw [Finset.sum_smul, Finset.smul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
              rw [smul_smul]
            rw [hsum_eq1, hsum_eq2, hsum_eq3]
          rw [hweq, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, hc_eq r]
          have hsum_eq : ∑ j' : Fin k, (g y) (c j' y • ⟨e₀ j' y, he₀_mem j'⟩) ⟨e₀ r y, he₀_mem r⟩ =
              c r y := by
            simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
            have hterm : ∀ j' : Fin k,
                c j' y * g y ⟨e₀ j' y, he₀_mem j'⟩ ⟨e₀ r y, he₀_mem r⟩ =
                  if j' = r then c r y else 0 := fun j' ↦ by
              rw [hA₀_orth j' r y hy (he₀_mem j') (he₀_mem r)]
              split_ifs with hjr
              · subst hjr; ring
              · ring
            simp [hterm]
          rw [hsum_eq, sub_self]
        have he_last : (∑ l : Fin m, A (Fin.last k) l y • X l y) = invNorm y • w y := by
          simp only [A, Fin.snoc_last, w, Finset.smul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]
        revert hi hj
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases (fun hi' hj' ↦ ?_) (fun j₀ hi' hj' ↦ ?_) j
          · simp only [↓reduceIte]
            have he_sub : (⟨∑ l : Fin m, A (Fin.last k) l y • X l y, hi'⟩ : Δ y) =
                invNorm y • ⟨w y, hw_mem y hy⟩ := Subtype.ext he_last
            simp only [he_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hnormSq_eq y hy]
            dsimp only [invNorm]
            have hp := hnormSq_pos y hy
            rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le]
            exact inv_mul_cancel₀ hp.ne'
          · have hne : Fin.last k ≠ j₀.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last j₀)
            simp only [hne, ↓reduceIte]
            have he1 : (⟨∑ l : Fin m, A (Fin.last k) l y • X l y, hi'⟩ : Δ y) =
                invNorm y • ⟨w y, hw_mem y hy⟩ := Subtype.ext he_last
            have he2 : (⟨∑ l : Fin m, A j₀.castSucc l y • X l y, hj'⟩ : Δ y) =
                ⟨e₀ j₀ y, he₀_mem j₀⟩ := Subtype.ext (by simp [A, e₀])
            rw [he1, he2, map_smul, LinearMap.smul_apply, smul_eq_mul, hw_orth j₀, mul_zero]
        · intro i₀
          refine Fin.lastCases (fun hi' hj' ↦ ?_) (fun j₀ hi' hj' ↦ ?_) j
          · have hne : i₀.castSucc ≠ Fin.last k := Fin.ne_of_lt (Fin.castSucc_lt_last i₀)
            simp only [hne, ↓reduceIte]
            rw [hg_symm]
            have he1 : (⟨∑ l : Fin m, A (Fin.last k) l y • X l y, hj'⟩ : Δ y) =
                invNorm y • ⟨w y, hw_mem y hy⟩ := Subtype.ext he_last
            have he2 : (⟨∑ l : Fin m, A i₀.castSucc l y • X l y, hi'⟩ : Δ y) =
                ⟨e₀ i₀ y, he₀_mem i₀⟩ := Subtype.ext (by simp [A, e₀])
            rw [he1, he2, map_smul, LinearMap.smul_apply, smul_eq_mul, hw_orth i₀, mul_zero]
          · have hcast : (i₀.castSucc = j₀.castSucc) ↔ (i₀ = j₀) := Fin.castSucc_inj
            simp only [hcast]
            have he1 : (⟨∑ l : Fin m, A i₀.castSucc l y • X l y, hi'⟩ : Δ y) =
                ⟨e₀ i₀ y, he₀_mem i₀⟩ := Subtype.ext (by simp [A, e₀])
            have he2 : (⟨∑ l : Fin m, A j₀.castSucc l y • X l y, hj'⟩ : Δ y) =
                ⟨e₀ j₀ y, he₀_mem j₀⟩ := Subtype.ext (by simp [A, e₀])
            rw [he1, he2]
            exact hA₀_orth i₀ j₀ y hy (he₀_mem i₀) (he₀_mem j₀)

/-- Every `C^{1,1}` sub-Riemannian structure `(M, Δ, g)` of rank `m` admits around any `p ∈ M` an
open neighborhood `W` carrying a `C^{1,1}` local frame `Xtilde` of `Δ` that is `g`-orthonormal at
every `q ∈ W`. -/
theorem exists_local_orthonormal_c11_frame [I.Boundaryless] [IsManifold I ∞ M]
    {m : ℕ} {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} (hg : IsC11SubRiemannian I m Δ g) (p : M) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      ∃ Xtilde : Fin m → (q : M) → TangentSpace I q,
        IsDistributionFrameOn I 1 Δ Xtilde W ∧
        (∀ i, IsC11VectorFieldOn I (Xtilde i) W) ∧
        (∀ (i j : Fin m) (q : M) (_ : q ∈ W)
          (hi : Xtilde i q ∈ Δ q) (hj : Xtilde j q ∈ Δ q),
          g q ⟨Xtilde i q, hi⟩ ⟨Xtilde j q, hj⟩ = if i = j then 1 else 0) := by
  obtain ⟨U, hU, hpU, X, hFrame, hXc11, hG⟩ := hg.local_frame p
  choose G hG_c11 hG_eq using hG
  obtain ⟨A, hA_c11, _, hA_orth⟩ :=
    gram_schmidt_step hg.symm hg.pos hU hFrame hG_c11 hG_eq m le_rfl
  let Xtilde : Fin m → (q : M) → TangentSpace I q := fun i q ↦ ∑ l : Fin m, A i l q • X l q
  have hXt_c11 : ∀ i, IsC11VectorFieldOn I (Xtilde i) U := fun i ↦
    isC11VectorFieldOn_finset_sum hU Finset.univ fun l _ ↦
      (hXc11 l).smul_fun hU (hA_c11 i l)
  have hX_mem : ∀ l : Fin m, ∀ q ∈ U, X l q ∈ Δ q := fun l q hq ↦ by
    rw [← hFrame.span_eq hq]; exact Submodule.subset_span ⟨l, rfl⟩
  have hXt_mem : ∀ i : Fin m, ∀ q ∈ U, Xtilde i q ∈ Δ q := fun i q hq ↦
    Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (hX_mem l q hq)
  have hXt_li : ∀ {q : M}, q ∈ U → LinearIndependent ℝ (fun i ↦ Xtilde i q) := by
    intro q hq
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmem_sum : ∑ j : Fin m, c j • Xtilde j q ∈ Δ q :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hXt_mem j q hq)
    have hsub0 : (⟨∑ j : Fin m, c j • Xtilde j q, hmem_sum⟩ : Δ q) = 0 := Subtype.ext hc
    have h0 : g q ⟨∑ j : Fin m, c j • Xtilde j q, hmem_sum⟩ ⟨Xtilde i q, hXt_mem i q hq⟩ = 0 := by
      rw [hsub0, map_zero, LinearMap.zero_apply]
    have hsub_eq : (⟨∑ j : Fin m, c j • Xtilde j q, hmem_sum⟩ : Δ q) =
        ∑ j : Fin m, c j • ⟨Xtilde j q, hXt_mem j q hq⟩ := by
      apply Subtype.ext; simp
    rw [hsub_eq, map_sum, LinearMap.sum_apply] at h0
    have hsum_ci : ∑ j : Fin m, (g q) (c j • ⟨Xtilde j q, hXt_mem j q hq⟩)
        ⟨Xtilde i q, hXt_mem i q hq⟩ = c i := by
      simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hterm : ∀ j : Fin m,
          c j * g q ⟨Xtilde j q, hXt_mem j q hq⟩ ⟨Xtilde i q, hXt_mem i q hq⟩ =
            if j = i then c i else 0 := fun j ↦ by
        rw [hA_orth j i q hq (hXt_mem j q hq) (hXt_mem i q hq)]
        split_ifs with hji
        · subst hji; ring
        · ring
      simp [hterm]
    linarith
  have hXt_span : ∀ {q : M}, q ∈ U → Submodule.span ℝ (Set.range (fun i ↦ Xtilde i q)) = Δ q := by
    intro q hq
    let S_Xt := Submodule.span ℝ (Set.range (fun i ↦ Xtilde i q))
    have hle : S_Xt ≤ Δ q := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hXt_mem i q hq)
    have hfd : FiniteDimensional ℝ (Δ q) := by
      rw [← hFrame.span_eq hq]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hrank_Δ : Module.finrank ℝ (Δ q) = m := by
      rw [← hFrame.span_eq hq, finrank_span_eq_card (hFrame.linearIndependent hq),
        Fintype.card_fin]
    have hrank_S : Module.finrank ℝ S_Xt = m := by
      rw [finrank_span_eq_card (hXt_li hq), Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank_S, hrank_Δ])
  exact ⟨U, hU, hpU, Xtilde,
    { contMDiffOn := fun i ↦ (isC11VectorFieldOn_iff.mp (hXt_c11 i)).1
      linearIndependent := fun hq ↦ hXt_li hq
      span_eq := fun hq ↦ hXt_span hq },
    hXt_c11, fun i j q hq hi hj ↦ hA_orth i j q hq hi hj⟩

end LocalGramSchmidt

end Papers.arxiv_2505_02790
