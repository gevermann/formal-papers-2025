module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsen Galstyan, Alexey Tuzhilin, "Curves in
   hyperspaces obtained by intersection of $r$-neighborhoods with a fixed subset",
   arXiv:2512.06327, https://arxiv.org/abs/2512.06327. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06327.Preliminaries
public import Mathlib.Analysis.Convex.Function

import TauCeti.Topology.MetricSpace.Thickening

/-!
# Continuity Criterion for $r$-Neighborhood Intersections in Normed Spaces

Formalization under standard Lean axioms of Section 2.2.2 of Galstyan and Tuzhilin, *Curves in
hyperspaces obtained by intersection of $r$-neighborhoods with a fixed subset* (`arXiv:2512.06327`,
`sn-article.tex` lines 378–441):

- **Convexity of `r ↦ |x F_r(A, B)|`**: for nonempty convex sets `A` and
  `B` in a real normed space `X` and every `x : X`, the function `r ↦ Metric.infDist x
  (thickeningInter A B r)` is convex on `Set.Ioi (Metric.setDist A B)`
  (`convexOn_infDist_thickeningInter`).
- **Lipschitz continuity on compact subintervals**: if pairwise Hausdorff
  extended distances `Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂)`
  are finite on `(Q, T)` or `(Q, ∞)` (with `Metric.setDist A B ≤ Q`), then `r ↦ F_r(A, B)` is
  `M`-Lipschitz for some `M > 0` on every `[q, t]` inside the interval
  (`lipschitz_thickeningInter_Icc_of_Ioo`, `lipschitzOnWith_thickeningInterHyperspace_Ioo`,
  `lipschitz_thickeningInter_Icc_of_Ioi`, `lipschitzOnWith_thickeningInterHyperspace_Ioi`).
- **Continuity and equivalence criterion**: for
  nonempty convex `A` and `B` in a real normed space, continuity of `thickeningInterHyperspace` on
  `(Q, T)`, `(Q, ∞)`, or the full domain `Set.Ioi (Metric.setDist A B)` is equivalent to
  finiteness of all pairwise extended Hausdorff distances on that interval
  (`continuousOn_thickeningInterHyperspace_Ioo_iff`,
  `continuousOn_thickeningInterHyperspace_Ioi_iff`, `continuous_thickeningInterHyperspace_iff`).

## Main declarations

- `convexOn_infDist_thickeningInter`, `infDist_thickeningInter_combo_le`
- `lipschitz_thickeningInter_Icc_of_lt`, `lipschitz_thickeningInter_Icc_of_Ioo`,
  `lipschitzOnWith_thickeningInterHyperspace_Ioo`, `lipschitz_thickeningInter_Icc_of_Ioi`,
  `lipschitzOnWith_thickeningInterHyperspace_Ioi`
- `continuousOn_thickeningInterHyperspace_Ioo`, `continuousOn_thickeningInterHyperspace_Ioi`,
  `continuous_thickeningInterHyperspace_of_ne_top`, `edist_ne_top_of_continuousOn_Icc`
- `continuousOn_thickeningInterHyperspace_Ioo_iff`,
  `continuousOn_thickeningInterHyperspace_Ioi_iff`, `continuous_thickeningInterHyperspace_iff`,
  `lipschitz_paper_const_zero_counterexample`

## Source correspondence

In `sn-article.tex` (Section 2.2.2 `\label{sec:cont_normed}`, lines
378–441):
- `\label{conv_func}`: `convexOn_infDist_thickeningInter`, `infDist_thickeningInter_combo_le`.
- `\label{Lipschitz}`: `lipschitz_thickeningInter_Icc_of_lt`,
  `lipschitz_thickeningInter_Icc_of_Ioo`, `lipschitzOnWith_thickeningInterHyperspace_Ioo`,
  `lipschitz_thickeningInter_Icc_of_Ioi`, `lipschitzOnWith_thickeningInterHyperspace_Ioi`,
  `lipschitz_paper_const_zero_counterexample`.
- `\label{cont}`: `continuousOn_thickeningInterHyperspace_Ioo`,
  `continuousOn_thickeningInterHyperspace_Ioi`, `continuous_thickeningInterHyperspace_of_ne_top`.
- `\label{cont_criterion}`: `edist_ne_top_of_continuousOn_Icc`,
  `continuousOn_thickeningInterHyperspace_Ioo_iff`,
  `continuousOn_thickeningInterHyperspace_Ioi_iff`, `continuous_thickeningInterHyperspace_iff`.

## Formalization Notes

- In the proof of `\label{Lipschitz}` (`arXiv:2512.06327`, lines 410 and 414), the source defines
  `M = d / (q - q')` and writes the strict inequality `|x F_r| < (d / (q - q')) (r' - r)`,
  requiring `M > 0`. Whenever `d = 0` (for example when `A = B = {0} ⊂ ℝ`), `M = 0 ⊁ 0` and
  the strict inequality `0 < 0` fails (`lipschitz_paper_const_zero_counterexample`). Taking
  `M = d / (q - q') + 1` ensures `0 < M` unconditionally while preserving both the strict point
  bound and the Lipschitz estimate.
-/

@[expose] public section

open Filter Metric PaperLib Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2512_06327

section NormedContinuityCriterion

section ConvexCriterion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma dist_combo_le (x₁ x₂ y₁ y₂ : X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (a • x₁ + b • x₂) (a • y₁ + b • y₂) ≤ a * dist x₁ y₁ + b * dist x₂ y₂ := by
  have hsub : (a • x₁ + b • x₂) - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) := by module
  calc dist (a • x₁ + b • x₂) (a • y₁ + b • y₂)
      = ‖a • (x₁ - y₁) + b • (x₂ - y₂)‖ := by rw [dist_eq_norm, hsub]
    _ ≤ ‖a • (x₁ - y₁)‖ + ‖b • (x₂ - y₂)‖ := norm_add_le _ _
    _ = a * dist x₁ y₁ + b * dist x₂ y₂ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          ← dist_eq_norm, ← dist_eq_norm]

omit [NormedSpace ℝ X] in
private lemma hausdorffEDist_le_of_subset_subset {K S T : Set X} (hKS : K ⊆ S) (hST : S ⊆ T) :
    Metric.hausdorffEDist S K ≤ Metric.hausdorffEDist T K := by
  by_cases htop : Metric.hausdorffEDist T K = ⊤
  · simp [htop]
  · let r : ℝ := (Metric.hausdorffEDist T K).toReal
    have hr_eq : ENNReal.ofReal r = Metric.hausdorffEDist T K := ENNReal.ofReal_toReal htop
    have hTK := (hausdorffEDist_le_ofReal_iff_subset_cthickening T K r).mp hr_eq.ge
    rw [← hr_eq]; exact (hausdorffEDist_le_ofReal_iff_subset_cthickening S K r).mpr
      ⟨hST.trans hTK.1, hKS.trans (Metric.self_subset_cthickening _)⟩

/-- **Convexity of `r ↦ Metric.infDist x (thickeningInter A B r)`** on
`Set.Ioi (Metric.setDist A B)` for nonempty convex `A` and `B` in a real normed space. -/
theorem convexOn_infDist_thickeningInter {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    (x : X) :
    ConvexOn ℝ (Set.Ioi (Metric.setDist A B))
      (fun r ↦ Metric.infDist x (thickeningInter A B r)) := by
  refine ⟨convex_Ioi (Metric.setDist A B), fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show a = 1 by linarith]
  set r : ℝ := a * r₁ + b * r₂
  have hr_gt : Metric.setDist A B < r := by
    rw [show Metric.setDist A B = a * Metric.setDist A B + b * Metric.setDist A B from
      by rw [← add_mul, hab, one_mul]]
    exact add_lt_add (mul_lt_mul_of_pos_left hr₁ ha_pos) (mul_lt_mul_of_pos_left hr₂ hb_pos)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have approx (ρ : ℝ) (hρ : Metric.setDist A B < ρ) :
      ∃ y ∈ Metric.thickening ρ A ∩ B, dist x y < Metric.infDist x (thickeningInter A B ρ) + ε := by
    have hρ_pos : 0 < ρ := (Metric.setDist_nonneg A B).trans_lt hρ
    obtain ⟨y', hy', hxy'⟩ := (Metric.infDist_lt_iff (x := x)
      (thickeningInter_nonempty hA_ne hB_ne hρ)).mp (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨z, _, hzB⟩ := thickening_inter_nonempty hA_ne hB_ne hρ
    have hseg := halfOpenSegmentRight_subset_interior (convex_cthickening hA_conv ρ)
      (by rwa [← thickening_eq_interior_cthickening hA_ne hA_conv hρ_pos])
      (subset_closure (mem_thickeningInter.mp hy').1)
    let δ : ℝ := min (1 / 2) ((ε / 4) / (dist z y' + 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    let y : X := (1 - (1 - δ)) • z + (1 - δ) • y'
    have hy_thick : y ∈ Metric.thickening ρ A := by
      rw [thickening_eq_interior_cthickening hA_ne hA_conv hρ_pos]
      exact hseg ⟨1 - δ, ⟨by linarith, by linarith⟩, rfl⟩
    have hy_B : y ∈ B := hB_conv hzB (mem_thickeningInter.mp hy').2
      (sub_nonneg.mpr (by linarith)) (by linarith) (sub_add_cancel 1 (1 - δ))
    have hy_dist : dist y' y < ε / 2 := by
      rw [dist_eq_norm, show y' - y = δ • (y' - z) from by dsimp [y]; module, norm_smul,
        Real.norm_of_nonneg hδ_pos.le, ← dist_eq_norm, dist_comm y' z]
      have h1 : δ * dist z y' ≤ ((ε / 4) / (dist z y' + 1)) * dist z y' :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
      have h2 : ((ε / 4) / (dist z y' + 1)) * dist z y' < ε / 4 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [dist_nonneg (x := z) (y := y')]
      linarith
    exact ⟨y, ⟨hy_thick, hy_B⟩, (dist_triangle x y' y).trans_lt (by linarith)⟩
  obtain ⟨y₁, ⟨hy₁t, hy₁B⟩, hxy₁⟩ := approx r₁ hr₁
  obtain ⟨y₂, ⟨hy₂t, hy₂B⟩, hxy₂⟩ := approx r₂ hr₂
  obtain ⟨a₁, ha₁, hya₁⟩ := Metric.mem_thickening_iff.mp hy₁t
  obtain ⟨a₂, ha₂, hya₂⟩ := Metric.mem_thickening_iff.mp hy₂t
  let y : X := a • y₁ + b • y₂; let p : X := a • a₁ + b • a₂
  have hy_mem : y ∈ thickeningInter A B r :=
    ⟨Metric.thickening_subset_cthickening r A (Metric.mem_thickening_iff.mpr ⟨p,
      hA_conv ha₁ ha₂ ha hb hab, (dist_combo_le y₁ y₂ a₁ a₂ ha hb).trans_lt
        (add_lt_add (mul_lt_mul_of_pos_left hya₁ ha_pos) (mul_lt_mul_of_pos_left hya₂ hb_pos))⟩),
      hB_conv hy₁B hy₂B ha hb hab⟩
  have hxy_le : dist x y ≤ a * dist x y₁ + b * dist x y₂ := by
    conv_lhs => rw [show x = a • x + b • x from by rw [← add_smul, hab, one_smul]]
    exact dist_combo_le x x y₁ y₂ ha hb
  have hid : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  linarith [Metric.infDist_le_dist_of_mem (x := x) hy_mem,
    mul_le_mul_of_nonneg_left hxy₁.le ha, mul_le_mul_of_nonneg_left hxy₂.le hb]

/-- Convex combination inequality for `r ↦ Metric.infDist x (thickeningInter A B r)`. -/
theorem infDist_thickeningInter_combo_le {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    (x : X) {r₁ r₂ a b : ℝ} (hr₁ : Metric.setDist A B < r₁) (hr₂ : Metric.setDist A B < r₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Metric.infDist x (thickeningInter A B (a * r₁ + b * r₂)) ≤
      a * Metric.infDist x (thickeningInter A B r₁) +
        b * Metric.infDist x (thickeningInter A B r₂) :=
  (convexOn_infDist_thickeningInter hA_ne hB_ne hA_conv hB_conv x).2 hr₁ hr₂ ha hb hab

/-- Quantitative Lipschitz estimate on `[q, t]` whenever `Metric.setDist A B < q' < q` and
`Metric.hausdorffEDist (thickeningInter A B q') (thickeningInter A B t) ≠ ⊤`. -/
theorem lipschitz_thickeningInter_Icc_of_lt {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    {q' q t : ℝ} (hq' : Metric.setDist A B < q') (hq'q : q' < q)
    (hfin : Metric.hausdorffEDist (thickeningInter A B q') (thickeningInter A B t) ≠ ⊤) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Set.Icc q t, ∀ r' ∈ Set.Icc q t,
      Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B r') ≤
        ENNReal.ofReal (M * |r - r'|) ∧
      Metric.hausdorffDist (thickeningInter A B r) (thickeningInter A B r') ≤ M * |r - r'| := by
  let d : ℝ := (Metric.hausdorffEDist (thickeningInter A B q') (thickeningInter A B t)).toReal
  let M : ℝ := d / (q - q') + 1
  have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg; have hqq'_pos : 0 < q - q' := sub_pos.mpr hq'q
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hstep {r r' : ℝ} (hqr : q ≤ r) (hrr' : r < r') (hr't : r' ≤ t) :
      Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B r') ≤
        ENNReal.ofReal (M * (r' - r)) := by
    have hq'r' : q' < r' := hq'q.trans (hqr.trans_lt hrr')
    have hFr_ne := thickeningInter_nonempty hA_ne hB_ne (hq'.trans (hq'q.trans_le hqr))
    have hnest : Metric.hausdorffEDist (thickeningInter A B r') (thickeningInter A B q') ≤
        ENNReal.ofReal d := by
      rw [← show Metric.hausdorffEDist (thickeningInter A B t) (thickeningInter A B q') =
          ENNReal.ofReal d from by rw [Metric.hausdorffEDist_comm]; exact
          (ENNReal.ofReal_toReal hfin).symm]
      exact hausdorffEDist_le_of_subset_subset
        (thickeningInter_mono A B (hq'q.le.trans (hqr.trans hrr'.le)))
        (thickeningInter_mono A B hr't)
    let δ : ℝ := (r' - r) / (r' - q')
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hrr') (sub_pos.mpr hq'r')
    have hδ_lt : δ < 1 := (div_lt_one (sub_pos.mpr hq'r')).mpr (by linarith)
    refine (hausdorffEDist_le_ofReal_iff_subset_cthickening _ _ (M * (r' - r))).mpr
      ⟨(thickeningInter_mono A B hrr'.le).trans (Metric.self_subset_cthickening _), fun x hx ↦ ?_⟩
    rw [TauCeti.mem_cthickening_iff_infDist_le hFr_ne (by nlinarith [hrr'])]
    have hinf_q' : Metric.infDist x (thickeningInter A B q') ≤ d := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((Metric.infEDist_le_hausdorffEDist_of_mem hx).trans hnest)
      rwa [ENNReal.toReal_ofReal hd_nn] at hto
    have hconv := infDist_thickeningInter_combo_le hA_ne hB_ne hA_conv hB_conv x (hq'.trans hq'r')
      hq' (sub_nonneg.mpr hδ_lt.le) hδ_pos.le (sub_add_cancel 1 δ)
    rw [show (1 - δ) * r' + δ * q' = r from by dsimp [δ]; field_simp; ring,
      Metric.infDist_zero_of_mem hx, mul_zero, zero_add] at hconv
    calc Metric.infDist x (thickeningInter A B r)
        ≤ δ * Metric.infDist x (thickeningInter A B q') := hconv
      _ ≤ δ * d := mul_le_mul_of_nonneg_left hinf_q' hδ_pos.le
      _ ≤ (d / (q - q')) * (r' - r) := by
        simpa [div_mul_eq_mul_div, mul_comm d] using mul_le_mul_of_nonneg_right
          (show δ ≤ (r' - r) / (q - q') from by dsimp [δ]; gcongr; linarith) hd_nn
      _ ≤ M * (r' - r) := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by linarith)
  refine ⟨M, hM_pos, fun r hr r' hr' ↦ ?_⟩
  have hed : Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B r') ≤
      ENNReal.ofReal (M * |r - r'|) := by
    rcases lt_trichotomy r r' with hlt | rfl | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact hstep hr.1 hlt hr'.2
    · simp
    · rw [abs_of_pos (sub_pos.mpr hgt), Metric.hausdorffEDist_comm]; exact hstep hr'.1 hgt hr.2
  refine ⟨hed, ?_⟩; change (Metric.hausdorffEDist _ _).toReal ≤ M * |r - r'|
  simpa [ENNReal.toReal_ofReal (mul_nonneg hM_pos.le (abs_nonneg _))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hed

/-- **Lipschitz property on `[q, t]`** for `q, t ∈ (Q, T)` whenever all pairwise extended
Hausdorff distances on `(Q, T)` are finite (`Metric.setDist A B ≤ Q`). -/
theorem lipschitz_thickeningInter_Icc_of_Ioo {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    {Q T : ℝ} (hQ : Metric.setDist A B ≤ Q)
    (hfin : ∀ s₁ ∈ Set.Ioo Q T, ∀ s₂ ∈ Set.Ioo Q T,
      Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤)
    {q t : ℝ} (hq : q ∈ Set.Ioo Q T) (ht : t ∈ Set.Ioo Q T) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Set.Icc q t, ∀ r' ∈ Set.Icc q t,
      Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B r') ≤
        ENNReal.ofReal (M * |r - r'|) ∧
      Metric.hausdorffDist (thickeningInter A B r) (thickeningInter A B r') ≤ M * |r - r'| :=
  let q' : ℝ := (Q + q) / 2
  have hq'_mem : q' ∈ Set.Ioo Q T :=
    ⟨by dsimp [q']; linarith [hq.1], by dsimp [q']; linarith [hq.1, hq.2]⟩
  lipschitz_thickeningInter_Icc_of_lt hA_ne hB_ne hA_conv hB_conv (hQ.trans_lt hq'_mem.1)
    (by dsimp [q']; linarith [hq.1]) (hfin q' hq'_mem t ht)

omit [NormedSpace ℝ X] in
private lemma lipschitzOnWith_of_hausdorffEDist_bound {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) {q t M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ r ∈ Set.Icc q t, ∀ r' ∈ Set.Icc q t,
      Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B r') ≤
        ENNReal.ofReal (M * |r - r'|)) :
    ∃ K : ℝ≥0, 0 < K ∧
      LipschitzOnWith K (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Icc q t) := by
  let K : ℝ≥0 := ⟨M, hM_pos.le⟩; refine ⟨K, hM_pos, fun r hr r' hr' ↦ ?_⟩
  rw [Hyperspace.edist_eq, coe_thickeningInterHyperspace, coe_thickeningInterHyperspace,
    Subtype.edist_eq, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal]
  rw [show (K : ℝ) = M from rfl, ← ENNReal.ofReal_mul hM_pos.le]; exact hM r.1 hr r'.1 hr'

/-- `LipschitzOnWith` formulation on `Subtype.val ⁻¹' Set.Icc q t` for `q, t ∈ (Q, T)`. -/
theorem lipschitzOnWith_thickeningInterHyperspace_Ioo {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    {Q T : ℝ} (hQ : Metric.setDist A B ≤ Q)
    (hfin : ∀ s₁ ∈ Set.Ioo Q T, ∀ s₂ ∈ Set.Ioo Q T,
      Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤)
    {q t : ℝ} (hq : q ∈ Set.Ioo Q T) (ht : t ∈ Set.Ioo Q T) :
    ∃ M : ℝ≥0, 0 < M ∧
      LipschitzOnWith M (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Icc q t) :=
  let ⟨_, hM_pos, hM⟩ :=
    lipschitz_thickeningInter_Icc_of_Ioo hA_ne hB_ne hA_conv hB_conv hQ hfin hq ht
  lipschitzOnWith_of_hausdorffEDist_bound hA_ne hB_ne hM_pos fun r hr r' hr' ↦ (hM r hr r' hr').1

/-- Lipschitz property on `[q, t]` for `q, t ∈ (Q, ∞)` whenever all pairwise extended Hausdorff
distances on `(Q, ∞)` are finite (`Metric.setDist A B ≤ Q`). -/
theorem lipschitz_thickeningInter_Icc_of_Ioi {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    {Q : ℝ} (hQ : Metric.setDist A B ≤ Q) (hfin : ∀ s₁ ∈ Set.Ioi Q, ∀ s₂ ∈ Set.Ioi Q,
      Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤)
    {q t : ℝ} (hq : q ∈ Set.Ioi Q) (ht : t ∈ Set.Ioi Q) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Set.Icc q t, ∀ r' ∈ Set.Icc q t,
      Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B r') ≤
        ENNReal.ofReal (M * |r - r'|) ∧
      Metric.hausdorffDist (thickeningInter A B r) (thickeningInter A B r') ≤ M * |r - r'| :=
  let T : ℝ := max q t + 1
  lipschitz_thickeningInter_Icc_of_Ioo hA_ne hB_ne hA_conv hB_conv hQ
    (fun s₁ hs₁ s₂ hs₂ ↦ hfin s₁ hs₁.1 s₂ hs₂.1)
    ⟨hq, show q < T by dsimp [T]; linarith [le_max_left q t]⟩
    ⟨ht, show t < T by dsimp [T]; linarith [le_max_right q t]⟩

/-- `LipschitzOnWith` formulation on `Subtype.val ⁻¹' Set.Icc q t` for `q, t ∈ (Q, ∞)`. -/
theorem lipschitzOnWith_thickeningInterHyperspace_Ioi {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    {Q : ℝ} (hQ : Metric.setDist A B ≤ Q) (hfin : ∀ s₁ ∈ Set.Ioi Q, ∀ s₂ ∈ Set.Ioi Q,
      Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤)
    {q t : ℝ} (hq : q ∈ Set.Ioi Q) (ht : t ∈ Set.Ioi Q) :
    ∃ M : ℝ≥0, 0 < M ∧
      LipschitzOnWith M (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Icc q t) :=
  let ⟨_, hM_pos, hM⟩ :=
    lipschitz_thickeningInter_Icc_of_Ioi hA_ne hB_ne hA_conv hB_conv hQ hfin hq ht
  lipschitzOnWith_of_hausdorffEDist_bound hA_ne hB_ne hM_pos fun r hr r' hr' ↦ (hM r hr r' hr').1

omit [NormedSpace ℝ X] in
private lemma continuousWithinAt_of_lipschitzOnWith_Icc {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) {s : Set (Set.Ioi (Metric.setDist A B))}
    {r : Set.Ioi (Metric.setDist A B)} {a b : ℝ} {K : ℝ≥0} (ha : a < r.1) (hb : r.1 < b)
    (hLip : LipschitzOnWith K (thickeningInterHyperspace hA_ne hB_ne)
      (Subtype.val ⁻¹' Set.Icc a b)) :
    ContinuousWithinAt (thickeningInterHyperspace hA_ne hB_ne) s r :=
  (hLip.continuousOn.continuousAt (Filter.mem_of_superset
    ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨ha, hb⟩)
    fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)).continuousWithinAt

/-- Continuity of `thickeningInterHyperspace` on `(Q, T)` from pairwise finite extended
Hausdorff distances (`Metric.setDist A B ≤ Q`). -/
theorem continuousOn_thickeningInterHyperspace_Ioo {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    {Q T : ℝ} (hQ : Metric.setDist A B ≤ Q)
    (hfin : ∀ s₁ ∈ Set.Ioo Q T, ∀ s₂ ∈ Set.Ioo Q T,
      Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤) :
    ContinuousOn (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Ioo Q T) := by
  intro r hr
  obtain ⟨_, _, hLip⟩ := lipschitzOnWith_thickeningInterHyperspace_Ioo hA_ne hB_ne hA_conv hB_conv
    hQ hfin (⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩ : (Q + r.1) / 2 ∈ Set.Ioo Q T)
    (⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩ : (r.1 + T) / 2 ∈ Set.Ioo Q T)
  exact continuousWithinAt_of_lipschitzOnWith_Icc hA_ne hB_ne
    (by linarith [hr.1]) (by linarith [hr.2]) hLip

/-- Continuity of `thickeningInterHyperspace` on `(Q, ∞)` from pairwise finite extended
Hausdorff distances (`Metric.setDist A B ≤ Q`). -/
theorem continuousOn_thickeningInterHyperspace_Ioi {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    {Q : ℝ} (hQ : Metric.setDist A B ≤ Q) (hfin : ∀ s₁ ∈ Set.Ioi Q, ∀ s₂ ∈ Set.Ioi Q,
      Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤) :
    ContinuousOn (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Ioi Q) := by
  intro r hr; have hr' : Q < r.1 := hr
  obtain ⟨_, _, hLip⟩ := lipschitzOnWith_thickeningInterHyperspace_Ioi hA_ne hB_ne hA_conv hB_conv
    hQ hfin (by change Q < (Q + r.1) / 2; linarith) (by change Q < r.1 + 1; linarith)
  exact continuousWithinAt_of_lipschitzOnWith_Icc hA_ne hB_ne (by linarith) (by linarith) hLip

/-- Global continuity of `thickeningInterHyperspace` on `Set.Ioi (Metric.setDist A B)` when all
pairwise extended Hausdorff distances are finite. -/
theorem continuous_thickeningInterHyperspace_of_ne_top {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    (hfin : ∀ s₁ ∈ Set.Ioi (Metric.setDist A B), ∀ s₂ ∈ Set.Ioi (Metric.setDist A B),
      Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤) :
    Continuous (thickeningInterHyperspace hA_ne hB_ne) := by
  rw [← continuousOn_univ, show (Set.univ : Set (Set.Ioi (Metric.setDist A B))) =
    Subtype.val ⁻¹' Set.Ioi (Metric.setDist A B) from by ext r; simp]
  exact continuousOn_thickeningInterHyperspace_Ioi hA_ne hB_ne hA_conv hB_conv le_rfl hfin

end ConvexCriterion

private lemma isClopen_setOf_edist_ne_top {Y : Type*} [PseudoEMetricSpace Y] (y₀ : Y) :
    IsClopen { y : Y | edist y₀ y ≠ ⊤ } := ⟨by
  rw [← isOpen_compl_iff, EMetric.isOpen_iff]; intro y hy
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hy
  refine ⟨1, one_pos, fun z hz ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, not_not]; by_contra hne; rw [Metric.mem_eball] at hz
    have htri := (edist_triangle y₀ z y).trans_lt (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr hne, hz.trans ENNReal.one_lt_top⟩)
    rw [hy] at htri; exact htri.ne rfl⟩,
  EMetric.isOpen_iff.mpr fun y hy ↦ ⟨1, one_pos, fun z hz ↦ by
    simp only [mem_ofPred_eq] at hy ⊢; rw [Metric.mem_eball, edist_comm] at hz
    exact ((edist_triangle y₀ y z).trans_lt (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr hy, hz.trans ENNReal.one_lt_top⟩)).ne⟩⟩

/-- Connectedness of `[s₁, s₂]` forces `Metric.hausdorffEDist F_{s₁} F_{s₂} ≠ ⊤` whenever
`thickeningInterHyperspace` is continuous on `I ⊇ [s₁, s₂]`. -/
theorem edist_ne_top_of_continuousOn_Icc {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) {I : Set ℝ} (hI : I ⊆ Set.Ioi (Metric.setDist A B))
    (hcont : ContinuousOn (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' I))
    {s₁ s₂ : ℝ} (hIcc : Set.Icc s₁ s₂ ⊆ I) (hs₁₂ : s₁ ≤ s₂) :
    Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤ := by
  have : ConnectedSpace (Set.Icc s₁ s₂) := Subtype.connectedSpace (isConnected_Icc hs₁₂)
  let F : Set.Icc s₁ s₂ → Hyperspace X := fun t ↦
    thickeningInterHyperspace hA_ne hB_ne ⟨t.1, hI (hIcc t.2)⟩
  let t₁ : Set.Icc s₁ s₂ := ⟨s₁, left_mem_Icc.mpr hs₁₂⟩
  let t₂ : Set.Icc s₁ s₂ := ⟨s₂, right_mem_Icc.mpr hs₁₂⟩
  let S : Set (Set.Icc s₁ s₂) := F ⁻¹' { y : Hyperspace X | edist (F t₁) y ≠ ⊤ }
  have hS_univ : S = Set.univ := (isClopen_iff.mp ((isClopen_setOf_edist_ne_top
    (F t₁)).preimage (hcont.comp_continuous (continuous_subtype_val.subtype_mk _)
    fun t ↦ hIcc t.2))).resolve_left (Set.Nonempty.ne_empty ⟨t₁, by
      change edist (F t₁) (F t₁) ≠ ⊤; rw [edist_self]; exact ENNReal.zero_ne_top⟩)
  simpa [S, F, t₁, t₂, Hyperspace.edist_eq] using (hS_univ ▸ Set.mem_univ t₂ : t₂ ∈ S)

section CriterionEquiv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma edist_ne_top_of_ordConnected {A B : Set X} (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    {I : Set ℝ} (hI : I ⊆ Set.Ioi (Metric.setDist A B)) (hOrd : I.OrdConnected)
    (hcont : ContinuousOn (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' I))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤ := by
  rcases le_or_gt s₁ s₂ with hle | hgt
  · exact edist_ne_top_of_continuousOn_Icc hA_ne hB_ne hI hcont (hOrd.out hs₁ hs₂) hle
  · rw [Metric.hausdorffEDist_comm]
    exact edist_ne_top_of_continuousOn_Icc hA_ne hB_ne hI hcont (hOrd.out hs₂ hs₁) hgt.le

/-- **Continuity criterion on `(Q, T)`**: for nonempty convex `A, B` in a real normed space and
`Metric.setDist A B ≤ Q`, `thickeningInterHyperspace` is continuous on `(Q, T)` if and only if
`Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤` for all
`s₁, s₂ ∈ (Q, T)`. -/
theorem continuousOn_thickeningInterHyperspace_Ioo_iff {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    {Q T : ℝ} (hQ : Metric.setDist A B ≤ Q) :
    ContinuousOn (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Ioo Q T) ↔
      ∀ s₁ ∈ Set.Ioo Q T, ∀ s₂ ∈ Set.Ioo Q T,
        Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤ :=
  ⟨fun hcont _ hs₁ _ hs₂ ↦ edist_ne_top_of_ordConnected hA_ne hB_ne
      (fun _ hx ↦ hQ.trans_lt (Set.mem_Ioo.mp hx).1) Set.ordConnected_Ioo hcont hs₁ hs₂,
    continuousOn_thickeningInterHyperspace_Ioo hA_ne hB_ne hA_conv hB_conv hQ⟩

/-- **Continuity criterion on `(Q, ∞)`** for `Metric.setDist A B ≤ Q`. -/
theorem continuousOn_thickeningInterHyperspace_Ioi_iff {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    {Q : ℝ} (hQ : Metric.setDist A B ≤ Q) :
    ContinuousOn (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Ioi Q) ↔
      ∀ s₁ ∈ Set.Ioi Q, ∀ s₂ ∈ Set.Ioi Q,
        Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤ :=
  ⟨fun hcont _ hs₁ _ hs₂ ↦ edist_ne_top_of_ordConnected hA_ne hB_ne
      (fun _ hx ↦ hQ.trans_lt hx) Set.ordConnected_Ioi hcont hs₁ hs₂,
    continuousOn_thickeningInterHyperspace_Ioi hA_ne hB_ne hA_conv hB_conv hQ⟩

/-- **Global continuity criterion** on `Set.Ioi (Metric.setDist A B)`: for nonempty convex `A, B`
in a real normed space, `thickeningInterHyperspace` is continuous if and only if all pairwise
extended Hausdorff distances are finite. -/
theorem continuous_thickeningInterHyperspace_iff {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B) :
    Continuous (thickeningInterHyperspace hA_ne hB_ne) ↔
      ∀ s₁ ∈ Set.Ioi (Metric.setDist A B), ∀ s₂ ∈ Set.Ioi (Metric.setDist A B),
        Metric.hausdorffEDist (thickeningInter A B s₁) (thickeningInter A B s₂) ≠ ⊤ := by
  rw [← continuousOn_univ, show (Set.univ : Set (Set.Ioi (Metric.setDist A B))) =
    Subtype.val ⁻¹' Set.Ioi (Metric.setDist A B) from by ext r; simp]
  exact continuousOn_thickeningInterHyperspace_Ioi_iff hA_ne hB_ne hA_conv hB_conv le_rfl

end CriterionEquiv

section ProofStepCounterexample

/-- Counterexample to the proof-step definition `M = d / (q - q')` when `d = 0`: for the
nonempty convex sets `A = {0}` and `B = {0}` in `ℝ` (`Metric.setDist A B = 0`), choosing
`Q = 0 < q' = 1 < q = 2 < r = 2 < r' = 3 ≤ t = 3 < T = 4` gives `thickeningInter A B ρ = {0}`
for every `ρ > 0`, hence `d = Metric.hausdorffDist F_{q'} F_t = 0`, so `M := d / (q - q') = 0`
fails both `0 < M` and the strict point inequality `|x F_r| < M * (r' - r)`. Adding `+ 1`
(as in `lipschitz_thickeningInter_Icc_of_Ioo`) restores `0 < M`. -/
theorem lipschitz_paper_const_zero_counterexample :
    let A : Set ℝ := {0}
    let B : Set ℝ := {0}
    A.Nonempty ∧ Convex ℝ A ∧ B.Nonempty ∧ Convex ℝ B ∧ Metric.setDist A B = 0 ∧
      (∀ ρ : ℝ, 0 < ρ → thickeningInter A B ρ = {0}) ∧
      let d : ℝ := Metric.hausdorffDist (thickeningInter A B 1) (thickeningInter A B 3)
      let M : ℝ := d / (2 - 1)
      d = 0 ∧ M = 0 ∧ ¬ (0 < M) ∧
        ¬ (Metric.infDist (0 : ℝ) (thickeningInter A B 2) < M * (3 - 2)) := by
  let A : Set ℝ := {0}
  let B : Set ℝ := {0}
  have hF (ρ : ℝ) (hρ : 0 < ρ) : thickeningInter A B ρ = {0} := by
    ext x
    rw [mem_thickeningInter_iff_infDist_le (Set.singleton_nonempty 0) hρ.le]
    simp only [Metric.infDist_singleton, mem_singleton_iff, and_iff_right_iff_imp, B]
    rintro rfl
    simpa using hρ.le
  have hd : Metric.hausdorffDist (thickeningInter A B 1) (thickeningInter A B 3) = 0 := by
    rw [hF 1 zero_lt_one, hF 3 (by norm_num), Metric.hausdorffDist_self_zero]
  refine ⟨Set.singleton_nonempty 0, convex_singleton 0, Set.singleton_nonempty 0,
    convex_singleton 0, by simp, hF, hd, by rw [hd]; norm_num, ?_, ?_⟩
  · rw [hd]; norm_num
  · rw [hd, hF 2 (by norm_num), Metric.infDist_singleton]; norm_num

end ProofStepCounterexample

end NormedContinuityCriterion

end Papers.arxiv_2512_06327
