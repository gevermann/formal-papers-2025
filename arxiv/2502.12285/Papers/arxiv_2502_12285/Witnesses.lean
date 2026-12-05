module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Lan Dinh, G. S. Matthijs Jansen, D.
   Russell Luke, "Cyclic Relaxed Douglas-Rachford Splitting for Inconsistent Nonconvex
   Feasibility", arXiv:2502.12285 (v1), https://arxiv.org/abs/2502.12285, DOI:
   https://doi.org/10.1007/s10957-026-02996-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12285.CyclicConvergence
public import Papers.arxiv_2502_12285.Shadows

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

/-!
# Planar Witnesses for Inconsistent Nonconvex and Affine Cyclic Relaxed Douglas--Rachford

Constructive, non-degenerate two-dimensional Euclidean witnesses (`EuclideanSpace ℝ (Fin 2)`,
`m = 3`, `lam = 1 / 2`) demonstrating joint satisfiability of the hypotheses and conclusions of the
fixed-point characterization, convex-hull bound, affine shadow inclusions, linear-tangent-cone
shadow almost-fixed-point theorem, hybrid cyclic-projection cleanup, quantitative almost
$\alpha$-firm nonexpansiveness, local gauge and R-linear convergence, and positive shadow-gap
inconsistency certification (`main.tex`, Sections 3 and 4).

## Main declarations

- **Three non-concurrent affine lines witness**: `witnessFarPoint`,
  `affineWitnessDir`, `affineWitnessBase`,
  `affineWitnessLine`, `instNonemptyAffineWitnessLine`,
  `witness_affine_inconsistent_shadow_inclusion`.
- **Inconsistent nonconvex linear-tangent-cone shadow witness**: `lineWitnessSet`,
  `lineWitnessMatrix`, `witness_nonconvex_inconsistent_shadow_approx`.
- **Inconsistent nonconvex cyclic convergence and shadow-gap witness**:
  `pointWitnessRef`, `pointWitnessSet`, `pointWitnessNbhd`,
  `witness_nonconvex_inconsistent_cyclic_convergence`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.12285v1`):
- `\label{prop:shadow.fixed.point.subset.CP}`, `\label{rem:fix.CP.bar.eq.fix.CP}`:
  `witness_affine_inconsistent_shadow_inclusion`.
- `\label{theo:shadow.fixed.point.subset.CP.noise}`, `\eqref{eq:hybrid.CDRl.CP}`:
  `witness_nonconvex_inconsistent_shadow_approx`.
- `\label{theo:characterization.fix.T}`,
  `\label{rm:use.of.gap}`: `witness_nonconvex_inconsistent_cyclic_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Metric Set
open scoped BigOperators InnerProductSpace Matrix Pointwise Topology

namespace Papers.arxiv_2502_12285

/-! ### Planar vector helpers and three-scale global fixed-point confinement -/

section PlanarHelpers

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
private noncomputable def vec2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

@[simp] private lemma vec2_apply_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] private lemma vec2_apply_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma ext_vec2 {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i; exacts [h0, h1]

@[simp] private lemma vec2_zero_zero : vec2 0 0 = 0 := ext_vec2 rfl rfl
@[simp] private lemma vec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ + vec2 a₂ b₂ = vec2 (a₁ + a₂) (b₁ + b₂) := ext_vec2 rfl rfl
@[simp] private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ - vec2 a₂ b₂ = vec2 (a₁ - a₂) (b₁ - b₂) := ext_vec2 rfl rfl
@[simp] private lemma vec2_smul (c a b : ℝ) : c • vec2 a b = vec2 (c * a) (c * b) :=
  ext_vec2 rfl rfl

private lemma norm_sq_eq_coords (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_le_abs_add_abs (x : E2) : ‖x‖ ≤ |x 0| + |x 1| :=
  nonneg_le_nonneg_of_sq_le_sq (by positivity) <| by
    have h := norm_sq_eq_coords x
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]

private lemma abs_coord_zero_le_norm (x : E2) : |x 0| ≤ ‖x‖ :=
  nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) <| by
    have h := norm_sq_eq_coords x; nlinarith [sq_abs (x 0), sq_nonneg (x 1)]

private lemma abs_coord_one_le_norm (x : E2) : |x 1| ≤ ‖x‖ :=
  nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) <| by
    have h := norm_sq_eq_coords x; nlinarith [sq_abs (x 1), sq_nonneg (x 0)]

private lemma inner_eq_coords (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_smul_add_smul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : E2) :
    ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
  (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb])

private lemma norm_half_add_half_le (u v : E2) :
    ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ≤ (1 / 2) * ‖u‖ + (1 / 2) * ‖v‖ :=
  norm_smul_add_smul_le (by norm_num) (by norm_num) u v

private lemma norm_three_comb_le (u v w : E2) :
    ‖(4 / 7 : ℝ) • u + (2 / 7 : ℝ) • v + (1 / 7 : ℝ) • w‖ ≤
      (4 / 7) * ‖u‖ + (2 / 7) * ‖v‖ + (1 / 7) * ‖w‖ :=
  (norm_add_le _ _).trans <| add_le_add
    (norm_smul_add_smul_le (a := 4 / 7) (b := 2 / 7) (by norm_num) (by norm_num) u v)
    (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 7)])

private lemma not_convex_of_midpoint_notMem {S : Set E2} {a b : E2} (ha : a ∈ S) (hb : b ∈ S)
    (hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∉ S) : ¬ Convex ℝ S := fun hconv ↦
  hmid (hconv ha hb (by norm_num) (by norm_num) (by norm_num))

private lemma metricProjSet_union_singleton_of_dist_lt {B : Set E2} {y₀ f x : E2} (hy₀ : y₀ ∈ B)
    (hlt : dist x y₀ < dist x f) :
    NormedSpace.metricProjSet (B ∪ {f}) x = NormedSpace.metricProjSet B x := by
  ext p
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨y₀, mem_union_left _ hy₀⟩,
    NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨y₀, hy₀⟩]
  refine ⟨fun ⟨hp, hmin⟩ ↦ ?_, fun ⟨hpB, hmin⟩ ↦ ⟨mem_union_left _ hpB, fun z hz ↦ ?_⟩⟩
  · exact hp.elim (fun hpB ↦ ⟨hpB, fun z hz ↦ hmin z (mem_union_left _ hz)⟩) fun hpf ↦
      absurd (mem_singleton_iff.mp hpf ▸ hmin y₀ (mem_union_left _ hy₀)) (not_le_of_gt hlt)
  · exact hz.elim (hmin z) fun hzf ↦ (hmin y₀ hy₀).trans (mem_singleton_iff.mp hzf ▸ hlt.le)

private lemma metricReflSet_union_singleton_of_dist_lt {B : Set E2} {y₀ f x : E2} (hy₀ : y₀ ∈ B)
    (hlt : dist x y₀ < dist x f) :
    metricReflSet (B ∪ {f}) x = metricReflSet B x := by
  rw [metricReflSet_def, metricReflSet_def, metricProjSet_union_singleton_of_dist_lt hy₀ hlt]

/-- Three-scale distant planar points `(1000, 10)`, `(100000, 10)`, and `(10000000, 10)` in
`EuclideanSpace ℝ (Fin 2)` used as isolated nonconvex components. -/
noncomputable def witnessFarPoint : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1000, 10]
  | 1 => WithLp.toLp 2 ![100000, 10]
  | 2 => WithLp.toLp 2 ![10000000, 10]

theorem witnessFarPoint_def (j : Fin 3) : witnessFarPoint j = match j with
    | 0 => WithLp.toLp 2 ![1000, 10] | 1 => WithLp.toLp 2 ![100000, 10]
    | 2 => WithLp.toLp 2 ![10000000, 10] := rfl

private def farScale : Fin 3 → ℝ | 0 => 1000 | 1 => 100000 | 2 => 10000000

private lemma norm_witnessFarPt_bounds (j : Fin 3) :
    farScale j ≤ ‖witnessFarPoint j‖ ∧ ‖witnessFarPoint j‖ ≤ farScale j + 10 := by
  refine ⟨?_, ?_⟩
  · have hc := abs_coord_zero_le_norm (witnessFarPoint j)
    fin_cases j
    · change |(1000 : ℝ)| ≤ _ at hc; norm_num at hc; exact hc
    · change |(100000 : ℝ)| ≤ _ at hc; norm_num at hc; exact hc
    · change |(10000000 : ℝ)| ≤ _ at hc; norm_num at hc; exact hc
  · fin_cases j
    · exact (norm_le_abs_add_abs _).trans (by change |(1000 : ℝ)| + |10| ≤ 1000 + 10; norm_num)
    · exact (norm_le_abs_add_abs _).trans (by change |(100000 : ℝ)| + |10| ≤ 100000 + 10; norm_num)
    · refine (norm_le_abs_add_abs _).trans ?_
      change |(10000000 : ℝ)| + |10| ≤ 10000000 + 10
      norm_num

private lemma dist_lt_witnessFarPt_of_two_mul_norm {o w : E2} (ho : ‖o‖ ≤ 7) (j : Fin 3)
    (hw : 2 * ‖w‖ + 7 < farScale j) : dist w o < dist w (witnessFarPoint j) := by
  have h1 : dist w o ≤ ‖w‖ + 7 :=
    (dist_eq_norm w o).trans_le ((norm_sub_le w o).trans (by linarith))
  have h2 : farScale j - ‖w‖ ≤ dist w (witnessFarPoint j) := by
    rw [dist_eq_norm, norm_sub_rev]
    linarith [(norm_witnessFarPt_bounds j).1, norm_sub_norm_le (witnessFarPoint j) w]
  linarith

private lemma mem_core_of_mem_fixSet_union_farPt {core : Fin 3 → Set E2}
    (ho : ∀ j, ∃ o ∈ core j, ‖o‖ ≤ 7) (hbdd : ∀ j, ∀ y ∈ core j, ‖y‖ ≤ 10) {x : E2}
    (hx : x ∈ fixSet (cyclicRelaxedDROp (by decide : 0 < 3)
      (fun j ↦ core j ∪ {witnessFarPoint j}) (1 / 2))) :
    ∃ q : Fin 3 → E2, (∀ j, q j ∈ core j) ∧
      x = (4 / 7 : ℝ) • q 0 + (2 / 7 : ℝ) • q 1 + (1 / 7 : ℝ) • q 2 := by
  set hm : 0 < 3 := by decide
  set A : Fin 3 → Set E2 := fun j ↦ core j ∪ {witnessFarPoint j}
  choose o ho_mem ho_norm using ho
  obtain ⟨xSeq, hlast, hx0, hstep⟩ := mem_cyclicRelaxedDROp_iff.mp (mem_fixSet_iff.mp hx)
  have hlin_ex : ∀ j : Fin 3, ∃ p ∈ NormedSpace.metricProjSet (A (cyclicNext hm j)) (xSeq j.succ),
      ∃ q ∈ NormedSpace.metricProjSet (A j) ((2 : ℝ) • p - xSeq j.succ),
      xSeq j.castSucc = (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • xSeq j.succ := fun j ↦ by
    have hj := hstep j; rw [relaxedDROp_eq_linear_comb, Set.mem_ofPred_eq] at hj
    obtain ⟨p, hp, q, hq, heq⟩ := hj
    exact ⟨p, hp, q, hq, by rw [heq, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_smul,
      add_zero]⟩
  choose p hp q hq hrec using hlin_ex
  have hLast3 : xSeq 3 = x := hlast
  have hz2 : xSeq 2 = (1 / 2 : ℝ) • q 2 + (1 / 2 : ℝ) • x := hLast3 ▸ hrec 2
  have hz1 : xSeq 1 = (1 / 2 : ℝ) • q 1 + (1 / 2 : ℝ) • xSeq 2 := hrec 1
  have hz0 : x = (1 / 2 : ℝ) • q 0 + (1 / 2 : ℝ) • xSeq 1 := hx0 ▸ hrec 0
  have hx_comb : x = (4 / 7 : ℝ) • q 0 + (2 / 7 : ℝ) • q 1 + (1 / 7 : ℝ) • q 2 := by
    refine ext_vec2 ?_ ?_
    · have e0 := congrArg (fun v : E2 ↦ v 0) hz0; have e1 := congrArg (fun v : E2 ↦ v 0) hz1
      have e2 := congrArg (fun v : E2 ↦ v 0) hz2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1 e2 ⊢; linarith
    · have e0 := congrArg (fun v : E2 ↦ v 1) hz0; have e1 := congrArg (fun v : E2 ↦ v 1) hz1
      have e2 := congrArg (fun v : E2 ↦ v 1) hz2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1 e2 ⊢; linarith
  have hA_norm : ∀ j : Fin 3, ∀ y ∈ A j, ‖y‖ ≤ farScale j + 10 := fun j y hy ↦
    hy.elim (fun hyc ↦ by have h10 := hbdd j y hyc; fin_cases j <;> (dsimp [farScale]; linarith))
      fun hyf ↦ mem_singleton_iff.mp hyf ▸ (norm_witnessFarPt_bounds j).2
  have hcore_of : ∀ (j : Fin 3) {w u : E2}, 2 * ‖w‖ + 7 < farScale j →
      u ∈ NormedSpace.metricProjSet (A j) w → u ∈ core j := fun j {w u} hw hu ↦ by
    rw [metricProjSet_union_singleton_of_dist_lt (ho_mem j)
      (dist_lt_witnessFarPt_of_two_mul_norm (ho_norm j) j hw)] at hu
    exact NormedSpace.metricProjSet_subset _ _ hu
  have hrefl_n : ∀ p' z' : E2, ‖(2 : ℝ) • p' - z'‖ ≤ 2 * ‖p'‖ + ‖z'‖ := fun p' z' ↦
    (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg zero_le_two])
  have hq0_A := hA_norm 0 _ (NormedSpace.metricProjSet_subset _ _ (hq 0))
  have hq1_A := hA_norm 1 _ (NormedSpace.metricProjSet_subset _ _ (hq 1))
  have hq2_A := hA_norm 2 _ (NormedSpace.metricProjSet_subset _ _ (hq 2))
  have hp2_A := hA_norm 0 _ (NormedSpace.metricProjSet_subset _ _ (hp 2))
  dsimp only [farScale] at hq0_A hq1_A hq2_A hp2_A
  have hq2_c : q 2 ∈ core 2 := by
    have hx_n : ‖x‖ ≤ 1500000 := hx_comb ▸ (norm_three_comb_le _ _ _).trans (by linarith)
    have hr2 := hrefl_n (p 2) x
    exact hcore_of 2 (w := (2 : ℝ) • p 2 - xSeq (2 : Fin 3).succ)
      (by change 2 * ‖(2 : ℝ) • p 2 - xSeq 3‖ + 7 < 10000000; rw [hLast3]; linarith) (hq 2)
  have hq2_n := hbdd 2 _ hq2_c
  have hq1_c : q 1 ∈ core 1 := by
    have hx_n : ‖x‖ ≤ 30000 := hx_comb ▸ (norm_three_comb_le _ _ _).trans (by linarith)
    have hz2_n : ‖xSeq 2‖ ≤ 15100 := hz2 ▸ (norm_half_add_half_le _ _).trans (by linarith)
    have hp1_n := hbdd 2 _ (hcore_of 2 (w := xSeq (1 : Fin 3).succ)
      (by change 2 * ‖xSeq 2‖ + 7 < 10000000; linarith) (hp 1))
    have hr1 := hrefl_n (p 1) (xSeq 2)
    exact hcore_of 1 (w := (2 : ℝ) • p 1 - xSeq (1 : Fin 3).succ)
      (by change 2 * ‖(2 : ℝ) • p 1 - xSeq 2‖ + 7 < 100000; linarith) (hq 1)
  have hq1_n := hbdd 1 _ hq1_c
  have hq0_c : q 0 ∈ core 0 := by
    have hx_n : ‖x‖ ≤ 600 := hx_comb ▸ (norm_three_comb_le _ _ _).trans (by linarith)
    have hz2_n : ‖xSeq 2‖ ≤ 310 := hz2 ▸ (norm_half_add_half_le _ _).trans (by linarith)
    have hz1_n : ‖xSeq 1‖ ≤ 160 := hz1 ▸ (norm_half_add_half_le _ _).trans (by linarith)
    have hp0_n := hbdd 1 _ (hcore_of 1 (w := xSeq (0 : Fin 3).succ)
      (by change 2 * ‖xSeq 1‖ + 7 < 100000; linarith) (hp 0))
    have hr0 := hrefl_n (p 0) (xSeq 1)
    exact hcore_of 0 (w := (2 : ℝ) • p 0 - xSeq (0 : Fin 3).succ)
      (by change 2 * ‖(2 : ℝ) • p 0 - xSeq 1‖ + 7 < 1000; linarith) (hq 0)
  exact ⟨q, fun j ↦ by fin_cases j; exacts [hq0_c, hq1_c, hq2_c], hx_comb⟩

end PlanarHelpers

/-! ### Three non-concurrent affine lines witness for affine shadow inclusions -/

section AffineLinesWitness

/-- Direction subspaces in `EuclideanSpace ℝ (Fin 2)` for three non-concurrent lines: the
horizontal axis (`v 1 = 0`), the vertical axis (`v 0 = 0`), and the antidiagonal (`v 0 + v 1 = 0`).
-/
noncomputable def affineWitnessDir : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  | 1 => LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  | 2 => LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap)

theorem affineWitnessDir_def (j : Fin 3) : affineWitnessDir j = match j with
    | 0 => LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
    | 1 => LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
    | 2 => LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap) := rfl

/-- Basepoints `(0, 0)`, `(0, 1)`, and `(1, 1)` in `EuclideanSpace ℝ (Fin 2)` for the three
non-concurrent affine lines `x 1 = 0`, `x 0 = 0`, and `x 0 + x 1 = 2`. -/
noncomputable def affineWitnessBase : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![0, 1] | 2 => WithLp.toLp 2 ![1, 1]

theorem affineWitnessBase_def (j : Fin 3) : affineWitnessBase j = match j with
    | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![0, 1]
    | 2 => WithLp.toLp 2 ![1, 1] := rfl

/-- Three non-concurrent affine lines `x 1 = 0`, `x 0 = 0`, and `x 0 + x 1 = 2` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def affineWitnessLine (j : Fin 3) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' (affineWitnessBase j) (affineWitnessDir j)

theorem affineWitnessLine_def (j : Fin 3) :
    affineWitnessLine j = AffineSubspace.mk' (affineWitnessBase j) (affineWitnessDir j) := rfl

private lemma base_mem_affineWitnessLine (j : Fin 3) :
    affineWitnessBase j ∈ affineWitnessLine j := by
  rw [affineWitnessLine_def]; exact AffineSubspace.self_mem_mk' _ _

/-- Each `affineWitnessLine j` is nonempty, witnessed by `affineWitnessBase j`. -/
instance instNonemptyAffineWitnessLine (j : Fin 3) : Nonempty (affineWitnessLine j) :=
  ⟨⟨affineWitnessBase j, base_mem_affineWitnessLine j⟩⟩

private lemma mem_affineWitnessDir_zero_iff {v : E2} : v ∈ affineWitnessDir 0 ↔ v 1 = 0 := Iff.rfl
private lemma mem_affineWitnessDir_one_iff {v : E2} : v ∈ affineWitnessDir 1 ↔ v 0 = 0 := Iff.rfl
private lemma mem_affineWitnessDir_two_iff {v : E2} :
    v ∈ affineWitnessDir 2 ↔ v 0 + v 1 = 0 := Iff.rfl

private lemma mem_affineWitnessLine_iff {x : E2} :
    (x ∈ (affineWitnessLine 0 : Set E2) ↔ x 1 = 0) ∧
      (x ∈ (affineWitnessLine 1 : Set E2) ↔ x 0 = 0) ∧
      (x ∈ (affineWitnessLine 2 : Set E2) ↔ x 0 + x 1 = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · change x ∈ affineWitnessLine 0 ↔ _
    rw [affineWitnessLine_def, AffineSubspace.mem_mk', vsub_eq_sub, mem_affineWitnessDir_zero_iff]
    change x 1 - 0 = 0 ↔ x 1 = 0; simp
  · change x ∈ affineWitnessLine 1 ↔ _
    rw [affineWitnessLine_def, AffineSubspace.mem_mk', vsub_eq_sub, mem_affineWitnessDir_one_iff]
    change x 0 - 0 = 0 ↔ x 0 = 0; simp
  · change x ∈ affineWitnessLine 2 ↔ _
    rw [affineWitnessLine_def, AffineSubspace.mem_mk', vsub_eq_sub, mem_affineWitnessDir_two_iff]
    change (x 0 - 1) + (x 1 - 1) = 0 ↔ x 0 + x 1 = 2
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma dist_affineStarProjection_le {s : AffineSubspace ℝ E2} [Nonempty s] (w : E2)
    {p₀ : E2} (hp₀ : p₀ ∈ s) : dist (affineStarProjection s w) p₀ ≤ dist w p₀ := by
  rw [dist_eq_norm, dist_eq_norm, affineStarProjection_apply_of_mem hp₀ w, add_sub_cancel_right]
  exact Submodule.norm_starProjection_apply_le _ (w - p₀)

private lemma starProjection_congr {K₁ K₂ : Submodule ℝ E2} (h : K₁ = K₂) (z : E2) :
    (K₁.starProjection z : E2) = (K₂.starProjection z : E2) := by subst h; rfl

private lemma affineStarProjection_witness (x : E2) :
    affineStarProjection (affineWitnessLine 0) x = vec2 (x 0) 0 ∧
      affineStarProjection (affineWitnessLine 1) x = vec2 0 (x 1) ∧
      affineStarProjection (affineWitnessLine 2) x =
        vec2 (1 + (x 0 - x 1) / 2) (1 - (x 0 - x 1) / 2) := by
  have hproj0 : ∀ z : E2, ((affineWitnessDir 0).starProjection z : E2) = vec2 (z 0) 0 := fun z ↦ by
    have hp : vec2 (z 0) 0 ∈ affineWitnessDir 0 := mem_affineWitnessDir_zero_iff.mpr rfl
    have ho : z - vec2 (z 0) 0 ∈ (affineWitnessDir 0)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      rw [inner_eq_coords, mem_affineWitnessDir_zero_iff.mp hu]; simp
    exact Submodule.eq_starProjection_of_mem_orthogonal hp ho
  have hproj1 : ∀ z : E2, ((affineWitnessDir 1).starProjection z : E2) = vec2 0 (z 1) := fun z ↦ by
    have hp : vec2 0 (z 1) ∈ affineWitnessDir 1 := mem_affineWitnessDir_one_iff.mpr rfl
    have ho : z - vec2 0 (z 1) ∈ (affineWitnessDir 1)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      rw [inner_eq_coords, mem_affineWitnessDir_one_iff.mp hu]; simp
    exact Submodule.eq_starProjection_of_mem_orthogonal hp ho
  have hproj2 : ∀ z : E2, ((affineWitnessDir 2).starProjection z : E2) =
      vec2 ((z 0 - z 1) / 2) ((z 1 - z 0) / 2) := fun z ↦ by
    have hp : vec2 ((z 0 - z 1) / 2) ((z 1 - z 0) / 2) ∈ affineWitnessDir 2 :=
      mem_affineWitnessDir_two_iff.mpr (by simp; ring)
    have ho : z - vec2 ((z 0 - z 1) / 2) ((z 1 - z 0) / 2) ∈ (affineWitnessDir 2)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      rw [inner_eq_coords, eq_neg_of_add_eq_zero_right (mem_affineWitnessDir_two_iff.mp hu)]
      simp only [PiLp.sub_apply, vec2_apply_zero, vec2_apply_one]; ring
    exact Submodule.eq_starProjection_of_mem_orthogonal hp ho
  have hdir : ∀ j : Fin 3, (affineWitnessLine j).direction = affineWitnessDir j := fun j ↦ by
    rw [affineWitnessLine_def]; exact AffineSubspace.direction_mk' _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [affineStarProjection_apply_of_mem (base_mem_affineWitnessLine 0),
      starProjection_congr (hdir 0), hproj0]
    exact ext_vec2 (by change (x 0 - 0) + 0 = x 0; ring) (by change (0 : ℝ) + 0 = 0; ring)
  · rw [affineStarProjection_apply_of_mem (base_mem_affineWitnessLine 1),
      starProjection_congr (hdir 1), hproj1]
    exact ext_vec2 (by change (0 : ℝ) + 0 = 0; ring) (by change (x 1 - 1) + 1 = x 1; ring)
  · rw [affineStarProjection_apply_of_mem (base_mem_affineWitnessLine 2),
      starProjection_congr (hdir 2), hproj2]
    exact ext_vec2 (by change ((x 0 - 1) - (x 1 - 1)) / 2 + 1 = 1 + (x 0 - x 1) / 2; ring)
      (by change ((x 1 - 1) - (x 0 - 1)) / 2 + 1 = 1 - (x 0 - x 1) / 2; ring)

private lemma relaxedDROp_affineWitnessLine (x : E2) :
    relaxedDROp (affineWitnessLine 2 : Set E2) (affineWitnessLine 0 : Set E2) (1 / 2) x =
      {vec2 (1 / 2 + (3 * x 0 + x 1) / 4) (1 / 2 + (x 1 - x 0) / 4)} ∧
    relaxedDROp (affineWitnessLine 1 : Set E2) (affineWitnessLine 2 : Set E2) (1 / 2) x =
      {vec2 (x 0 / 2) (1 + (x 1 - x 0) / 2)} ∧
    relaxedDROp (affineWitnessLine 0 : Set E2) (affineWitnessLine 1 : Set E2) (1 / 2) x =
      {vec2 0 (x 1 / 2)} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [relaxedDROp_affineSubspace_eq_singleton, (affineStarProjection_witness x).1,
      (affineStarProjection_witness _).2.2]; congr 1; refine ext_vec2 ?_ ?_ <;> (simp; ring)
  · rw [relaxedDROp_affineSubspace_eq_singleton, (affineStarProjection_witness x).2.2,
      (affineStarProjection_witness _).2.1]; congr 1; refine ext_vec2 ?_ ?_ <;> (simp; ring)
  · rw [relaxedDROp_affineSubspace_eq_singleton, (affineStarProjection_witness x).2.1,
      (affineStarProjection_witness _).1]; congr 1; exact ext_vec2 (by simp) (by simp; ring)

private lemma cyclicRelaxedDROp_affineWitnessLine_apply (x : E2) :
    cyclicRelaxedDROp (by decide : 0 < 3) (fun j ↦ (affineWitnessLine j : Set E2)) (1 / 2) x =
      {vec2 0 (1 / 2 - x 0 / 4)} := by
  rw [cyclicRelaxedDROp_apply, chainComp_succ]
  have h2 : chainComp 2 (fun i : Fin 2 ↦ relaxedDROp (affineWitnessLine i.succ : Set E2)
      (affineWitnessLine (cyclicNext (by decide : 0 < 3) i.succ) : Set E2) (1 / 2)) =
      setComp (relaxedDROp (affineWitnessLine 1 : Set E2) (affineWitnessLine 2 : Set E2) (1 / 2))
        (relaxedDROp (affineWitnessLine 2 : Set E2) (affineWitnessLine 0 : Set E2) (1 / 2)) :=
    funext (chainComp_two _)
  rw [h2]
  change setComp (relaxedDROp (affineWitnessLine 0 : Set E2) (affineWitnessLine 1 : Set E2) (1 / 2))
    (setComp (relaxedDROp (affineWitnessLine 1 : Set E2) (affineWitnessLine 2 : Set E2) (1 / 2))
      (relaxedDROp (affineWitnessLine 2 : Set E2) (affineWitnessLine 0 : Set E2) (1 / 2))) x = _
  ext w
  simp only [mem_setComp_iff, (relaxedDROp_affineWitnessLine _).1, mem_singleton_iff,
    exists_eq_left, (relaxedDROp_affineWitnessLine _).2.1, (relaxedDROp_affineWitnessLine _).2.2,
    vec2_apply_zero, vec2_apply_one]
  rw [show vec2 0 ((1 + (1 / 2 + (x 1 - x 0) / 4 - (1 / 2 + (3 * x 0 + x 1) / 4)) / 2) / 2) =
    vec2 0 (1 / 2 - x 0 / 4) from ext_vec2 rfl (by simp; ring)]

private lemma fixSet_cyclicRelaxedDROp_affineWitnessLine :
    fixSet (cyclicRelaxedDROp (by decide : 0 < 3)
      (fun j ↦ (affineWitnessLine j : Set E2)) (1 / 2)) = {vec2 0 (1 / 2)} := by
  ext x; rw [mem_fixSet_iff, cyclicRelaxedDROp_affineWitnessLine_apply, mem_singleton_iff,
    mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ext_vec2 rfl (by norm_num)⟩
  have hx0 : x 0 = 0 := by simpa using congrArg (fun v : E2 ↦ v 0) hx
  have hx1 : x 1 = 1 / 2 - x 0 / 4 := by simpa using congrArg (fun v : E2 ↦ v 1) hx
  exact ext_vec2 hx0 (by simp [hx1, hx0])

private lemma iInter_affineWitnessLine_eq_empty :
    (⋂ j : Fin 3, (affineWitnessLine j : Set E2)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx
  linarith [mem_affineWitnessLine_iff.1.mp (mem_iInter.mp hx 0),
    mem_affineWitnessLine_iff.2.1.mp (mem_iInter.mp hx 1),
    mem_affineWitnessLine_iff.2.2.mp (mem_iInter.mp hx 2)]

/-- Non-degenerate inconsistent planar affine witness (`m = 3`, `lam = 1 / 2` in
`EuclideanSpace ℝ (Fin 2)`): the three non-concurrent lines `x 1 = 0`, `x 0 = 0`, and
`x 0 + x 1 = 2` have empty common intersection while `cyclicRelaxedDROp` admits the unique fixed
point `(0, 1 / 2)`, jointly witnessing the finite-dimensional affine shadow inclusions and extended
cyclic projection fixed-point equivalence. -/
theorem witness_affine_inconsistent_shadow_inclusion :
    let hm : 0 < 3 := by decide
    let S : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦ (affineWitnessLine j : Set _)
    (⋂ j : Fin 3, S j) = ∅ ∧
      fixSet (cyclicRelaxedDROp hm S (1 / 2)) = {WithLp.toLp 2 ![0, 1 / 2]} ∧
      (fixSet (extCyclicProjOp hm S)).Nonempty ∧
      SetValuedMap.image (NormedSpace.metricProjSet (S 0))
        (fixSet (cyclicRelaxedDROp hm S (1 / 2))) ⊆ fixSet (extCyclicProjOp hm S) ∧
      SetValuedMap.image (extCyclicProjOp hm S)
        (fixSet (cyclicRelaxedDROp hm S (1 / 2))) ⊆ fixSet (extCyclicProjOp hm S) ∧
      SetValuedMap.image (setComp (NormedSpace.metricProjSet (S 0)) (cyclicRelaxedDROp hm S 0))
        (fixSet (cyclicRelaxedDROp hm S (1 / 2))) ⊆
        fixSet (setComp (NormedSpace.metricProjSet (S 0)) (cyclicRelaxedDROp hm S 0)) ∧
      fixSet (extCyclicProjOp hm S) = fixSet (cyclicProjOp 3 S) := by
  dsimp only
  have hFix := fixSet_cyclicRelaxedDROp_affineWitnessLine
  exact ⟨iInter_affineWitnessLine_eq_empty, hFix,
    fixSet_extCyclicProjOp_nonempty_of_finiteDimensional (by decide : 0 < 3) affineWitnessLine
      (hFix ▸ singleton_nonempty _),
    shadow_fixSet_cyclicRelaxedDROp_subset_of_finiteDimensional (by decide : 0 < 3)
      affineWitnessLine (1 / 2),
    image_extCyclicProjOp_fixSet_subset_of_finiteDimensional (by decide : 0 < 3)
      affineWitnessLine (1 / 2),
    shadow_cyclicRelaxedDROp_zero_fixSet_subset_of_finiteDimensional (by decide : 0 < 3)
      affineWitnessLine (1 / 2),
    fixSet_extCyclicProjOp_eq_fixSet_cyclicProjOp (by decide : 0 < 3) _⟩

end AffineLinesWitness

/-! ### Inconsistent nonconvex linear-tangent-cone shadow witness -/

section LinearTangentShadowWitness

/-- Three inconsistent, closed, strictly nonconvex planar constraint sets
`(affineWitnessLine j : Set _) ∪ {witnessFarPoint j}` with proper 1D linear tangent subspaces at
`affineWitnessBase j`. -/
noncomputable def lineWitnessSet (j : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (affineWitnessLine j : Set _) ∪ {witnessFarPoint j}

theorem lineWitnessSet_def (j : Fin 3) :
    lineWitnessSet j = (affineWitnessLine j : Set _) ∪ {witnessFarPoint j} := rfl

/-- Full-row-rank `1 × 2` row matrices `[0, 1]`, `[1, 0]`, and `[1, 1]` characterizing the proper
1D linear tangent subspaces `affineWitnessDir j` in `EuclideanSpace ℝ (Fin 2)`. -/
def lineWitnessMatrix : Fin 3 → Matrix (Fin 1) (Fin 2) ℝ
  | 0 => Matrix.of fun _ k ↦ ![0, 1] k | 1 => Matrix.of fun _ k ↦ ![1, 0] k
  | 2 => Matrix.of fun _ k ↦ ![1, 1] k

theorem lineWitnessMatrix_def (j : Fin 3) : lineWitnessMatrix j = match j with
    | 0 => Matrix.of fun _ k ↦ ![0, 1] k | 1 => Matrix.of fun _ k ↦ ![1, 0] k
    | 2 => Matrix.of fun _ k ↦ ![1, 1] k := rfl

private lemma norm_affineWitnessBase_le (j : Fin 3) : ‖affineWitnessBase j‖ ≤ 2 := by
  fin_cases j
  · exact (norm_le_abs_add_abs _).trans (by change |(0 : ℝ)| + |0| ≤ 2; norm_num)
  · exact (norm_le_abs_add_abs _).trans (by change |(0 : ℝ)| + |1| ≤ 2; norm_num)
  · exact (norm_le_abs_add_abs _).trans (by change |(1 : ℝ)| + |1| ≤ 2; norm_num)

private lemma lineWitnessSet_basic :
    (∀ j, (lineWitnessSet j).Nonempty) ∧ (∀ j, IsClosed (lineWitnessSet j)) ∧
      (∀ j, ¬ Convex ℝ (lineWitnessSet j)) ∧ (⋂ j, lineWitnessSet j) = ∅ := by
  refine ⟨fun j ↦ ⟨affineWitnessBase j, mem_union_left _ (base_mem_affineWitnessLine j)⟩,
    fun j ↦ (affineWitnessLine j).isClosed_of_finiteDimensional.union isClosed_singleton,
    fun j ↦ not_convex_of_midpoint_notMem (mem_union_left _ (base_mem_affineWitnessLine j))
      (mem_union_right _ (mem_singleton _)) fun hmid ↦ ?_, ?_⟩
  · fin_cases j
    · refine hmid.elim (fun hL ↦ ?_) fun hf ↦ ?_
      · have h := mem_affineWitnessLine_iff.1.mp hL
        change (1 / 2 : ℝ) * 0 + (1 / 2) * 10 = 0 at h; norm_num at h
      · have h := congrArg (fun v : E2 ↦ v 0) (mem_singleton_iff.mp hf)
        change (1 / 2 : ℝ) * 0 + (1 / 2) * 1000 = 1000 at h; norm_num at h
    · refine hmid.elim (fun hL ↦ ?_) fun hf ↦ ?_
      · have h := mem_affineWitnessLine_iff.2.1.mp hL
        change (1 / 2 : ℝ) * 0 + (1 / 2) * 100000 = 0 at h; norm_num at h
      · have h := congrArg (fun v : E2 ↦ v 0) (mem_singleton_iff.mp hf)
        change (1 / 2 : ℝ) * 0 + (1 / 2) * 100000 = 100000 at h; norm_num at h
    · refine hmid.elim (fun hL ↦ ?_) fun hf ↦ ?_
      · have h := mem_affineWitnessLine_iff.2.2.mp hL
        change ((1 / 2 : ℝ) * 1 + (1 / 2) * 10000000) + ((1 / 2) * 1 + (1 / 2) * 10) = 2 at h
        norm_num at h
      · have h := congrArg (fun v : E2 ↦ v 0) (mem_singleton_iff.mp hf)
        change (1 / 2 : ℝ) * 1 + (1 / 2) * 10000000 = 10000000 at h; norm_num at h
  · rw [eq_empty_iff_forall_notMem]; intro x hx
    have h0 := mem_iInter.mp hx 0; have h1 := mem_iInter.mp hx 1; have h2 := mem_iInter.mp hx 2
    rcases h0 with hL0 | hf0
    · rcases h1 with hL1 | hf1
      · rcases h2 with hL2 | hf2
        · linarith [mem_affineWitnessLine_iff.1.mp hL0, mem_affineWitnessLine_iff.2.1.mp hL1,
            mem_affineWitnessLine_iff.2.2.mp hL2]
        · have h := mem_affineWitnessLine_iff.1.mp (mem_singleton_iff.mp hf2 ▸ hL0)
          change (10 : ℝ) = 0 at h; norm_num at h
      · have h := mem_affineWitnessLine_iff.1.mp (mem_singleton_iff.mp hf1 ▸ hL0)
        change (10 : ℝ) = 0 at h; norm_num at h
    · rw [mem_singleton_iff.mp hf0] at h1
      refine h1.elim (fun hL1 ↦ ?_) fun hf1 ↦ ?_
      · have h := mem_affineWitnessLine_iff.2.1.mp hL1; change (1000 : ℝ) = 0 at h; norm_num at h
      · have h := congrArg (fun v : E2 ↦ v 0) hf1; change (1000 : ℝ) = 100000 at h; norm_num at h

private lemma metricProjSet_lineWitnessSet_of_norm_le (j : Fin 3) {x : E2} (hx : ‖x‖ ≤ 36) :
    NormedSpace.metricProjSet (lineWitnessSet j) x =
      {affineStarProjection (affineWitnessLine j) x} := by
  have hlt := dist_lt_witnessFarPt_of_two_mul_norm
    ((norm_affineWitnessBase_le j).trans (by norm_num)) j
    (by fin_cases j <;> (dsimp [farScale]; linarith))
  rw [lineWitnessSet_def, metricProjSet_union_singleton_of_dist_lt
    (base_mem_affineWitnessLine j) hlt, metricProjSet_affineSubspace_eq_singleton]

private lemma relaxedDROp_lineWitnessSet_of_norm_le (j : Fin 3) {x : E2} (hx : ‖x‖ ≤ 9) :
    relaxedDROp (lineWitnessSet j) (lineWitnessSet (cyclicNext (by decide : 0 < 3) j)) (1 / 2) x =
      relaxedDROp (affineWitnessLine j : Set E2)
        (affineWitnessLine (cyclicNext (by decide : 0 < 3) j) : Set E2) (1 / 2) x := by
  set jN := cyclicNext (by decide : 0 < 3) j
  set p := affineStarProjection (affineWitnessLine jN) x
  have hlip : ‖p - affineWitnessBase jN‖ ≤ ‖x - affineWitnessBase jN‖ := by
    simpa only [dist_eq_norm] using dist_affineStarProjection_le x (base_mem_affineWitnessLine jN)
  have hp_le : ‖p‖ ≤ 13 := by
    have h1 : ‖p‖ ≤ ‖p - affineWitnessBase jN‖ + ‖affineWitnessBase jN‖ := by
      simpa only [sub_add_cancel] using norm_add_le (p - affineWitnessBase jN)
        (affineWitnessBase jN)
    linarith [norm_sub_le x (affineWitnessBase jN), norm_affineWitnessBase_le jN]
  have hr_le : ‖(2 : ℝ) • p - x‖ ≤ 36 :=
    (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith)
  rw [relaxedDROp_eq_linear_comb, relaxedDROp_eq_linear_comb,
    metricProjSet_lineWitnessSet_of_norm_le jN (hx.trans (by norm_num)),
    metricProjSet_affineSubspace_eq_singleton]
  ext w; simp only [Set.mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
  rw [metricProjSet_lineWitnessSet_of_norm_le j hr_le, metricProjSet_affineSubspace_eq_singleton]

private lemma fixSet_lineWitnessSet_inter_ball :
    fixSet (cyclicRelaxedDROp (by decide : 0 < 3) lineWitnessSet (1 / 2)) ∩
      ball (vec2 0 (1 / 2)) 1 = {vec2 0 (1 / 2)} := by
  set hm : 0 < 3 := by decide
  have hT_eq : ∀ {x : E2}, x ∈ ball (vec2 0 (1 / 2)) 1 →
      cyclicRelaxedDROp hm lineWitnessSet (1 / 2) x = {vec2 0 (1 / 2 - x 0 / 4)} := fun {x} hx ↦ by
    have hx_n : ‖x‖ ≤ 2 := by
      have hd := mem_ball.mp hx; rw [dist_eq_norm] at hd
      have hc : ‖vec2 0 (1 / 2)‖ ≤ 1 := (norm_le_abs_add_abs _).trans (by simp; norm_num)
      linarith [norm_sub_norm_le x (vec2 0 (1 / 2))]
    have hx0 := abs_le.mp ((abs_coord_zero_le_norm x).trans hx_n)
    have hx1 := abs_le.mp ((abs_coord_one_le_norm x).trans hx_n)
    set w2 := vec2 (1 / 2 + (3 * x 0 + x 1) / 4) (1 / 2 + (x 1 - x 0) / 4)
    have hw2_n : ‖w2‖ ≤ 9 := (norm_le_abs_add_abs w2).trans <| by
      simp only [w2, vec2_apply_zero, vec2_apply_one]
      linarith [abs_le.mpr (⟨by linarith, by linarith⟩ : -3 ≤ 1 / 2 + (3 * x 0 + x 1) / 4 ∧
          1 / 2 + (3 * x 0 + x 1) / 4 ≤ 3),
        abs_le.mpr (⟨by linarith, by linarith⟩ : -2 ≤ 1 / 2 + (x 1 - x 0) / 4 ∧
          1 / 2 + (x 1 - x 0) / 4 ≤ 2)]
    set w1 := vec2 (w2 0 / 2) (1 + (w2 1 - w2 0) / 2)
    have hw1_n : ‖w1‖ ≤ 9 := (norm_le_abs_add_abs w1).trans <| by
      simp only [w1, w2, vec2_apply_zero, vec2_apply_one]
      linarith [abs_le.mpr (⟨by linarith, by linarith⟩ :
          -2 ≤ (1 / 2 + (3 * x 0 + x 1) / 4) / 2 ∧ (1 / 2 + (3 * x 0 + x 1) / 4) / 2 ≤ 2),
        abs_le.mpr (⟨by linarith, by linarith⟩ :
          -2 ≤ 1 + (1 / 2 + (x 1 - x 0) / 4 - (1 / 2 + (3 * x 0 + x 1) / 4)) / 2 ∧
            1 + (1 / 2 + (x 1 - x 0) / 4 - (1 / 2 + (3 * x 0 + x 1) / 4)) / 2 ≤ 2)]
    rw [cyclicRelaxedDROp_apply, chainComp_succ]
    have h2 : chainComp 2 (fun i : Fin 2 ↦ relaxedDROp (lineWitnessSet i.succ)
        (lineWitnessSet (cyclicNext hm i.succ)) (1 / 2)) =
        setComp (relaxedDROp (lineWitnessSet 1) (lineWitnessSet 2) (1 / 2))
          (relaxedDROp (lineWitnessSet 2) (lineWitnessSet 0) (1 / 2)) := funext (chainComp_two _)
    rw [h2]; ext u; simp only [mem_setComp_iff, show cyclicNext hm 0 = 1 from rfl]
    have hs2 : relaxedDROp (lineWitnessSet 2) (lineWitnessSet 0) (1 / 2) x = {w2} := by
      simpa only [show cyclicNext hm 2 = 0 from rfl, (relaxedDROp_affineWitnessLine x).1] using
        relaxedDROp_lineWitnessSet_of_norm_le 2 (hx_n.trans (by norm_num))
    have hs1 : relaxedDROp (lineWitnessSet 1) (lineWitnessSet 2) (1 / 2) w2 = {w1} := by
      simpa only [show cyclicNext hm 1 = 2 from rfl, (relaxedDROp_affineWitnessLine w2).2.1] using
        relaxedDROp_lineWitnessSet_of_norm_le 1 hw2_n
    have hs0 : relaxedDROp (lineWitnessSet 0) (lineWitnessSet 1) (1 / 2) w1 =
        {vec2 0 (1 / 2 - x 0 / 4)} := by
      have h0 := relaxedDROp_lineWitnessSet_of_norm_le 0 hw1_n
      rw [show cyclicNext hm 0 = 1 from rfl, (relaxedDROp_affineWitnessLine w1).2.2] at h0
      exact h0.trans (congrArg singleton (ext_vec2 rfl (by simp [w1, w2]; ring)))
    simp only [hs2, mem_singleton_iff, exists_eq_left, hs1, hs0]
  ext x; simp only [mem_inter_iff, mem_fixSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨hxFix, hxBall⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [hT_eq hxBall, mem_singleton_iff] at hxFix
    have hx0 : x 0 = 0 := by simpa using congrArg (fun v : E2 ↦ v 0) hxFix
    have hx1 : x 1 = 1 / 2 - x 0 / 4 := by simpa using congrArg (fun v : E2 ↦ v 1) hxFix
    exact ext_vec2 hx0 (by simp [hx1, hx0])
  · subst hx; have hb : vec2 0 (1 / 2) ∈ ball (vec2 0 (1 / 2)) 1 := mem_ball_self zero_lt_one
    exact ⟨by rw [hT_eq hb, mem_singleton_iff]; exact ext_vec2 rfl (by norm_num), hb⟩

private lemma posTangentConeAt_lineWitnessSet (i : Fin 3) :
    posTangentConeAt (lineWitnessSet i) (affineWitnessBase i) = (affineWitnessDir i : Set E2) := by
  have hne : affineWitnessBase i ∉ closure ({witnessFarPoint i} : Set E2) := by
    rw [closure_singleton, mem_singleton_iff]; intro heq
    fin_cases i
    · have h1 := norm_affineWitnessBase_le 0; have h2 := (norm_witnessFarPt_bounds 0).1
      dsimp only [Fin.zero_eta] at heq; rw [heq] at h1; dsimp [farScale] at h2; linarith
    · have h1 := norm_affineWitnessBase_le 1; have h2 := (norm_witnessFarPt_bounds 1).1
      dsimp only [Fin.mk_one] at heq; rw [heq] at h1; dsimp [farScale] at h2; linarith
    · have h1 := norm_affineWitnessBase_le 2; have h2 := (norm_witnessFarPt_bounds 2).1
      dsimp only [Fin.reduceFinMk] at heq; rw [heq] at h1; dsimp [farScale] at h2; linarith
  have htrans : (affineWitnessLine i : Set E2) =
      (affineWitnessBase i + ·) '' (affineWitnessDir i : Set E2) := by
    ext y; change y ∈ affineWitnessLine i ↔ _
    rw [affineWitnessLine_def, AffineSubspace.mem_mk', vsub_eq_sub, mem_image]
    exact ⟨fun hy ↦ ⟨y - affineWitnessBase i, hy, add_sub_cancel _ _⟩,
      fun ⟨v, hv, hvy⟩ ↦ hvy ▸ (add_sub_cancel_left (affineWitnessBase i) v).symm ▸ hv⟩
  rw [lineWitnessSet_def, VariationalAnalysis.posTangentConeAt_union_eq_left hne, htrans,
    VariationalAnalysis.posTangentConeAt_add_left]
  exact VariationalAnalysis.posTangentConeAt_submodule_of_isClosed (affineWitnessDir i)
    (Submodule.isClosed_of_finiteDimensional _) (affineWitnessDir i).zero_mem

private lemma lineWitnessMatrix_and_dir_props (i : Fin 3) :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    affineWitnessDir i ≠ ⊤ ∧ IsFullRowRankMatrix (lineWitnessMatrix i) ∧
      (affineWitnessDir i : Set E2) = {x : E2 | lineWitnessMatrix i *ᵥ (b.repr x) = 0} := by
  dsimp only; refine ⟨?_, isFullRowRankMatrix_iff.mpr fun y ↦ ?_, ?_⟩
  · fin_cases i
    · exact fun h ↦ one_ne_zero (mem_affineWitnessDir_zero_iff.mp (h ▸ Submodule.mem_top :
        vec2 0 1 ∈ _))
    · exact fun h ↦ one_ne_zero (mem_affineWitnessDir_one_iff.mp (h ▸ Submodule.mem_top :
        vec2 1 0 ∈ _))
    · intro h; have hm := mem_affineWitnessDir_two_iff.mp (h ▸ Submodule.mem_top : vec2 1 0 ∈ _)
      simp at hm
  · fin_cases i
    · exact ⟨![0, y 0], funext fun r ↦ by fin_cases r; simp [lineWitnessMatrix, Matrix.mulVec,
        dotProduct]⟩
    · exact ⟨![y 0, 0], funext fun r ↦ by fin_cases r; simp [lineWitnessMatrix, Matrix.mulVec,
        dotProduct]⟩
    · exact ⟨![y 0, 0], funext fun r ↦ by fin_cases r; simp [lineWitnessMatrix, Matrix.mulVec,
        dotProduct]⟩
  · ext x
    fin_cases i
    · change x ∈ affineWitnessDir 0 ↔ lineWitnessMatrix 0 *ᵥ (fun k ↦ x k) = 0
      rw [mem_affineWitnessDir_zero_iff]
      exact ⟨fun h ↦ funext fun r ↦ by fin_cases r; simp [lineWitnessMatrix, Matrix.mulVec,
        dotProduct, h], fun h ↦ by
          have h0 := congrFun h 0
          simpa [lineWitnessMatrix, Matrix.mulVec, dotProduct] using h0⟩
    · change x ∈ affineWitnessDir 1 ↔ lineWitnessMatrix 1 *ᵥ (fun k ↦ x k) = 0
      rw [mem_affineWitnessDir_one_iff]
      exact ⟨fun h ↦ funext fun r ↦ by fin_cases r; simp [lineWitnessMatrix, Matrix.mulVec,
        dotProduct, h], fun h ↦ by
          have h0 := congrFun h 0
          simpa [lineWitnessMatrix, Matrix.mulVec, dotProduct] using h0⟩
    · change x ∈ affineWitnessDir 2 ↔ lineWitnessMatrix 2 *ᵥ (fun k ↦ x k) = 0
      rw [mem_affineWitnessDir_two_iff]
      exact ⟨fun h ↦ funext fun r ↦ by fin_cases r; simp [lineWitnessMatrix, Matrix.mulVec,
        dotProduct, h], fun h ↦ by
          have h0 := congrFun h 0
          simpa [lineWitnessMatrix, Matrix.mulVec, dotProduct] using h0⟩

/-- Non-degenerate inconsistent planar nonconvex witness (`m = 3`, `lam = 1 / 2` in
`EuclideanSpace ℝ (Fin 2)`): `lineWitnessSet` consists of three nonempty, closed, strictly nonconvex
sets with empty common intersection, proper 1D linear tangent subspaces `affineWitnessDir i ≠ ⊤`,
and unique local relaxed Douglas--Rachford fixed point `(0, 1 / 2)` on `Metric.ball (0, 1 / 2) 1`,
jointly witnessing the linear-tangent-cone shadow almost-fixed-point theorem and hybrid
cyclic-projection cleanup inclusions. -/
theorem witness_nonconvex_inconsistent_shadow_approx :
    let hm : 0 < 3 := by decide
    let A := lineWitnessSet
    let U := ball (WithLp.toLp 2 ![0, 1 / 2]) 1
    let x₀ := affineWitnessBase
    let K := affineWitnessDir
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let εBar : Fin 3 → ℝ := ![24, 15, 9]
    let err :=
      4 * ∑ i : Fin 3, prefixAffineErr εBar (fun j ↦ translateStarProjection (K j) (x₀ j)) i
    (∀ j, (A j).Nonempty) ∧ (∀ j, IsClosed (A j)) ∧ (∀ j, ¬ Convex ℝ (A j)) ∧
      (⋂ j, A j) = ∅ ∧ (∀ i, K i ≠ ⊤) ∧ (∀ i, posTangentConeAt (A i) (x₀ i) = (K i : Set _)) ∧
      (∀ i, IsFullRowRankMatrix (lineWitnessMatrix i) ∧
        (K i : Set _) = {x | lineWitnessMatrix i *ᵥ (b.repr x) = 0}) ∧
      fixSet (cyclicRelaxedDROp hm A (1 / 2)) ∩ U = {WithLp.toLp 2 ![0, 1 / 2]} ∧
      SetValuedMap.image (NormedSpace.metricProjSet (A 0))
        (fixSet (cyclicRelaxedDROp hm A (1 / 2)) ∩ U) ⊆
        approxFixSet err (extCyclicProjOp hm A) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ approxFixSet err (extCyclicProjOp hm A) ∧
      (∀ n ≥ 1, SetValuedMap.image (iterSetComp (extCyclicProjOp hm A) n)
          (fixSet (cyclicRelaxedDROp hm A (1 / 2)) ∩ U) ⊆
          SetValuedMap.image (iterSetComp (extCyclicProjOp hm A) n)
            (approxFixSet err (extCyclicProjOp hm A)) ∧
        fixSet (extCyclicProjOp hm A) = fixSet (cyclicProjOp 3 A)) := by
  dsimp only
  obtain ⟨hne, hcl, hnconv, hempty⟩ := lineWitnessSet_basic
  have hx₀ : ∀ i, affineWitnessBase i ∈ lineWitnessSet i :=
    fun i ↦ mem_union_left _ (base_mem_affineWitnessLine i)
  have hK_ne : ∀ i, affineWitnessDir i ≠ ⊤ := fun i ↦ (lineWitnessMatrix_and_dir_props i).1
  have htan := posTangentConeAt_lineWitnessSet
  have h𝒜 : ∀ i, IsFullRowRankMatrix (lineWitnessMatrix i) :=
    fun i ↦ (lineWitnessMatrix_and_dir_props i).2.1
  have hK_char : ∀ i, (affineWitnessDir i : Set E2) =
      {x : E2 | lineWitnessMatrix i *ᵥ ((EuclideanSpace.basisFun (Fin 2) ℝ).repr x) = 0} :=
    fun i ↦ (lineWitnessMatrix_and_dir_props i).2.2
  let fixU := fixSet (cyclicRelaxedDROp (by decide : 0 < 3) lineWitnessSet (1 / 2)) ∩
    ball (WithLp.toLp 2 ![0, 1 / 2]) 1
  have hFix : fixU = {WithLp.toLp 2 ![0, 1 / 2]} := fixSet_lineWitnessSet_inter_ball
  let zFix : Fin 4 → E2 := ![vec2 0 (1 / 2), vec2 (5 / 16) 1, vec2 (5 / 8) (5 / 8), vec2 0 (1 / 2)]
  have hzFix_le : ∀ k : Fin 4, ‖zFix k‖ ≤ 9 := fun k ↦ by
    fin_cases k <;> exact (norm_le_abs_add_abs _).trans (by simp [zFix]; norm_num)
  have htraj : ∀ k : Fin 4, cyclicRelaxedDRSuffix (by decide : 0 < 3) lineWitnessSet (1 / 2) k
      (vec2 0 (1 / 2)) = {zFix k} := by
    refine Fin.reverseInduction ?_ (fun j ih ↦ ?_)
    · simpa [zFix] using congrFun (cyclicRelaxedDRSuffix_last (by decide : 0 < 3) lineWitnessSet
        (1 / 2)) (vec2 0 (1 / 2))
    · rw [cyclicRelaxedDRSuffix_castSucc, setComp_def]; simp only [ih, mem_singleton_iff,
        iUnion_iUnion_eq_left, relaxedDROp_lineWitnessSet_of_norm_le j (hzFix_le j.succ)]
      fin_cases j
      · change relaxedDROp (affineWitnessLine 0 : Set E2) (affineWitnessLine 1 : Set E2) (1 / 2)
          (zFix 1) = {zFix 0}
        rw [(relaxedDROp_affineWitnessLine _).2.2]
        exact congrArg singleton (ext_vec2 rfl (by simp [zFix]))
      · change relaxedDROp (affineWitnessLine 1 : Set E2) (affineWitnessLine 2 : Set E2) (1 / 2)
          (zFix 2) = {zFix 1}
        rw [(relaxedDROp_affineWitnessLine _).2.1]
        exact congrArg singleton (ext_vec2 (by simp [zFix]; norm_num) (by simp [zFix]))
      · change relaxedDROp (affineWitnessLine 2 : Set E2) (affineWitnessLine 0 : Set E2) (1 / 2)
          (zFix 3) = {zFix 2}
        rw [(relaxedDROp_affineWitnessLine _).1]
        exact congrArg singleton (ext_vec2 (by simp [zFix]; norm_num) (by simp [zFix]; norm_num))
  have himg_zFix : ∀ k : Fin 4, SetValuedMap.image
      (cyclicRelaxedDRSuffix (by decide : 0 < 3) lineWitnessSet (1 / 2) k) fixU = {zFix k} :=
    fun k ↦ by
      rw [hFix]; ext u; simp only [SetValuedMap.mem_image_iff, mem_singleton_iff, exists_eq_left]
      exact Set.ext_iff.mp (htraj k) u
  have hSV_U : ∀ i : Fin 3, IsSingleValuedOn
      (relaxedDROp (lineWitnessSet i) (lineWitnessSet (cyclicNext (by decide : 0 < 3) i)) (1 / 2))
      (SetValuedMap.image (cyclicRelaxedDRSuffix (by decide : 0 < 3) lineWitnessSet (1 / 2) i.succ)
        fixU) := fun i ↦ by
    rw [himg_zFix i.succ]; refine isSingleValuedOn_iff.mpr fun y hy ↦ ?_
    rw [mem_singleton_iff.mp hy, isSingleValuedAt_iff,
      relaxedDROp_lineWitnessSet_of_norm_le i (hzFix_le i.succ)]
    exact isSingleValuedAt_relaxedDROp_affineSubspace _ _ _ _
  let rad : Fin 3 → ℝ := fun i ↦ match i with | 0 => 8 | 1 => 5 | 2 => 3
  have hrad1 : ∀ i : Fin 3, tangentApproxRadius 0 1 ((![24, 15, 9] : Fin 3 → ℝ) i) = rad i :=
    fun i ↦ by
      rw [tangentApproxRadius_apply, projHatEps_apply, mul_zero, zero_div, add_zero, Real.sqrt_one]
      fin_cases i <;> (dsimp [rad]; norm_num)
  have hrad : ∀ i : Fin 3, tangentApproxRadius 0
      (shapiroMatrixConst (EuclideanSpace.basisFun (Fin 2) ℝ) (lineWitnessMatrix i))
      ((![24, 15, 9] : Fin 3 → ℝ) i) = rad i := fun i ↦ by
    rw [shapiroMatrixConst_eq_one_of_ne_top _ (h𝒜 i) (hK_ne i) (hK_char i)]; exact hrad1 i
  have hε_pos : ∀ i : Fin 3, 0 < (![24, 15, 9] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hε_ne : ∀ i : Fin 3, 0 < i.val → (![24, 15, 9] : Fin 3 → ℝ) i ≠ 1 := fun i _ ↦ by
    fin_cases i <;> norm_num
  let ballR (i : Fin 3) : Set E2 := (univ : Set E2) ∩ univ ∩ ball (affineWitnessBase i) (rad i)
  have hU_step : ∀ i : Fin 3, (h : i.val + 1 < 3) →
      SetValuedMap.image (NormedSpace.metricProjSet (lineWitnessSet ⟨i.val + 1, h⟩))
        (ballR ⟨i.val + 1, h⟩) ⊆ ballR i := by
    intro i; fin_cases i <;> intro h z hz
    · dsimp only [Fin.zero_eta] at h hz ⊢
      obtain ⟨w, hw, hzw⟩ := SetValuedMap.mem_image_iff.mp hz
      have hw_b : dist w (affineWitnessBase 1) < 5 := mem_ball.mp hw.2
      have hw36 : ‖w‖ ≤ 36 := by
        rw [dist_eq_norm] at hw_b
        linarith [norm_sub_norm_le w (affineWitnessBase 1), norm_affineWitnessBase_le 1]
      rw [show (⟨(0 : Fin 3).val + 1, h⟩ : Fin 3) = 1 from rfl,
        metricProjSet_lineWitnessSet_of_norm_le 1 hw36, mem_singleton_iff] at hzw; subst hzw
      have hlip := dist_affineStarProjection_le w (base_mem_affineWitnessLine 1)
      have hbd : dist (affineWitnessBase 1) (affineWitnessBase 0) ≤ 1 :=
        (dist_eq_norm _ _).trans_le ((norm_le_abs_add_abs _).trans
          (by change |(0 : ℝ) - 0| + |(1 : ℝ) - 0| ≤ 1; norm_num))
      have htri := dist_triangle (affineStarProjection (affineWitnessLine 1) w)
        (affineWitnessBase 1) (affineWitnessBase 0)
      exact ⟨⟨mem_univ _, mem_univ _⟩, mem_ball.mpr (by dsimp [rad]; linarith)⟩
    · dsimp only [Fin.mk_one] at h hz ⊢
      obtain ⟨w, hw, hzw⟩ := SetValuedMap.mem_image_iff.mp hz
      have hw_b : dist w (affineWitnessBase 2) < 3 := mem_ball.mp hw.2
      have hw36 : ‖w‖ ≤ 36 := by
        rw [dist_eq_norm] at hw_b
        linarith [norm_sub_norm_le w (affineWitnessBase 2), norm_affineWitnessBase_le 2]
      rw [show (⟨(1 : Fin 3).val + 1, h⟩ : Fin 3) = 2 from rfl,
        metricProjSet_lineWitnessSet_of_norm_le 2 hw36, mem_singleton_iff] at hzw; subst hzw
      have hlip := dist_affineStarProjection_le w (base_mem_affineWitnessLine 2)
      have hbd : dist (affineWitnessBase 2) (affineWitnessBase 1) ≤ 1 :=
        (dist_eq_norm _ _).trans_le ((norm_le_abs_add_abs _).trans
          (by change |(1 : ℝ) - 0| + |(1 : ℝ) - 1| ≤ 1; norm_num))
      have htri := dist_triangle (affineStarProjection (affineWitnessLine 2) w)
        (affineWitnessBase 2) (affineWitnessBase 1)
      exact ⟨⟨mem_univ _, mem_univ _⟩, mem_ball.mpr (by dsimp [rad]; linarith)⟩
    · exact absurd h (by decide)
  have hmem_ball : ∀ (i : Fin 3) {u : E2},
      |u 0 - affineWitnessBase i 0| + |u 1 - affineWitnessBase i 1| < rad i → u ∈ ballR i :=
    fun i {u} hu ↦ ⟨⟨mem_univ u, mem_univ u⟩, mem_ball.mpr ((dist_eq_norm _ _).trans_lt
      ((norm_le_abs_add_abs _).trans_lt (by simpa only [PiLp.sub_apply] using hu)))⟩
  have hU_traj' : ∀ i : Fin 3, SetValuedMap.image
      (cyclicRelaxedDRSuffix (by decide : 0 < 3) lineWitnessSet (1 / 2) i.castSucc) fixU ⊆
      ballR i := fun i u hu ↦ by
    rw [himg_zFix i.castSucc, mem_singleton_iff] at hu; rw [hu]
    fin_cases i
    · exact hmem_ball 0 (by change |(0 : ℝ) - 0| + |(1 / 2 : ℝ) - 0| < 8; norm_num)
    · exact hmem_ball 1 (by change |(5 / 16 : ℝ) - 0| + |(1 : ℝ) - 1| < 5; norm_num)
    · exact hmem_ball 2 (by change |(5 / 8 : ℝ) - 1| + |(5 / 8 : ℝ) - 1| < 3; norm_num)
  have hU_proj' : ∀ i : Fin 3, SetValuedMap.image
      (NormedSpace.metricProjSet (lineWitnessSet (cyclicNext (by decide : 0 < 3) i)))
      (SetValuedMap.image (cyclicRelaxedDRSuffix (by decide : 0 < 3) lineWitnessSet (1 / 2) i.succ)
        fixU) ⊆ ballR i := fun i u hu ↦ by
    rw [himg_zFix i.succ] at hu; obtain ⟨w, hw, huw⟩ := SetValuedMap.mem_image_iff.mp hu
    rw [mem_singleton_iff.mp hw, metricProjSet_lineWitnessSet_of_norm_le _
      ((hzFix_le i.succ).trans (by norm_num)), mem_singleton_iff] at huw; rw [huw]
    fin_cases i
    · change affineStarProjection (affineWitnessLine 1) (zFix 1) ∈ _
      rw [(affineStarProjection_witness _).2.1]
      exact hmem_ball 0 (by change |(0 : ℝ) - 0| + |(1 : ℝ) - 0| < 8; norm_num)
    · change affineStarProjection (affineWitnessLine 2) (zFix 2) ∈ _
      rw [(affineStarProjection_witness _).2.2]
      exact hmem_ball 1 (by change |1 + ((5 / 8 : ℝ) - 5 / 8) / 2 - 0| +
        |1 - ((5 / 8 : ℝ) - 5 / 8) / 2 - 1| < 5; norm_num)
    · change affineStarProjection (affineWitnessLine 0) (zFix 3) ∈ _
      rw [(affineStarProjection_witness _).1]
      exact hmem_ball 2 (by change |(0 : ℝ) - 1| + |(0 : ℝ) - 1| < 3; norm_num)
  have hU_refl' : ∀ i : Fin 3, SetValuedMap.image
      (metricReflSet (lineWitnessSet (cyclicNext (by decide : 0 < 3) i)))
      (SetValuedMap.image (cyclicRelaxedDRSuffix (by decide : 0 < 3) lineWitnessSet (1 / 2) i.succ)
        fixU) ⊆ ballR i := fun i u hu ↦ by
    rw [himg_zFix i.succ] at hu; obtain ⟨w, hw, huw⟩ := SetValuedMap.mem_image_iff.mp hu
    rw [mem_singleton_iff.mp hw, mem_metricReflSet_iff, metricProjSet_lineWitnessSet_of_norm_le _
      ((hzFix_le i.succ).trans (by norm_num))] at huw
    obtain ⟨p, hp, rfl⟩ := huw; rw [mem_singleton_iff] at hp; rw [hp]
    fin_cases i
    · change (2 : ℝ) • affineStarProjection (affineWitnessLine 1) (zFix 1) - zFix 1 ∈ _
      rw [(affineStarProjection_witness _).2.1]
      exact hmem_ball 0 (by change |2 * (0 : ℝ) - 5 / 16 - 0| + |2 * (1 : ℝ) - 1 - 0| < 8; norm_num)
    · change (2 : ℝ) • affineStarProjection (affineWitnessLine 2) (zFix 2) - zFix 2 ∈ _
      rw [(affineStarProjection_witness _).2.2]
      exact hmem_ball 1 (by change |2 * (1 + ((5 / 8 : ℝ) - 5 / 8) / 2) - 5 / 8 - 0| +
        |2 * (1 - ((5 / 8 : ℝ) - 5 / 8) / 2) - 5 / 8 - 1| < 5; norm_num)
    · change (2 : ℝ) • affineStarProjection (affineWitnessLine 0) (zFix 3) - zFix 3 ∈ _
      rw [(affineStarProjection_witness _).1]
      exact hmem_ball 2 (by change |2 * (0 : ℝ) - 0 - 1| + |2 * (0 : ℝ) - 1 / 2 - 1| < 3; norm_num)
  have hU_proj_refl' : ∀ i : Fin 3, SetValuedMap.image
      (setComp (NormedSpace.metricProjSet (lineWitnessSet i))
        (metricReflSet (lineWitnessSet (cyclicNext (by decide : 0 < 3) i))))
      (SetValuedMap.image (cyclicRelaxedDRSuffix (by decide : 0 < 3) lineWitnessSet (1 / 2) i.succ)
        fixU) ⊆ ballR i := fun i u hu ↦ by
    rw [image_setComp] at hu; obtain ⟨r, hr, hur⟩ := SetValuedMap.mem_image_iff.mp hu
    have hr_ball := (hU_refl' i hr).2
    have hr_le36 : ‖r‖ ≤ 36 := by
      have hb2 := norm_affineWitnessBase_le i
      have h8 : rad i ≤ 8 := by fin_cases i <;> (dsimp [rad]; norm_num)
      rw [mem_ball, dist_eq_norm] at hr_ball; linarith [norm_sub_norm_le r (affineWitnessBase i)]
    rw [metricProjSet_lineWitnessSet_of_norm_le i hr_le36, mem_singleton_iff] at hur; subst hur
    exact ⟨⟨mem_univ _, mem_univ _⟩, mem_ball.mpr ((dist_affineStarProjection_le r
      (base_mem_affineWitnessLine i)).trans_lt (mem_ball.mp hr_ball))⟩
  have hshadow := shadow_fixSet_subset_approxFixSet_of_ne_top (by decide : 0 < 3) hne hcl
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1) hx₀
    (W := fun _ ↦ univ) (V := fun _ ↦ univ) (εW := fun _ ↦ 0) (εBar := ![24, 15, 9])
    hK_ne htan hSV_U hε_pos hε_ne
    (fun i h ↦ by simpa only [hrad1] using hU_step i h)
    (fun i ↦ by simpa only [hrad1] using hU_traj' i)
    (fun i ↦ by simpa only [hrad1] using hU_proj_refl' i)
    (fun i ↦ by simpa only [hrad1] using hU_refl' i)
    (fun i ↦ by simpa only [hrad1] using hU_proj' i)
  have h0_mem : (0 : E2) ∈ approxFixSet
      (4 * ∑ i : Fin 3, prefixAffineErr ![24, 15, 9]
        (fun j ↦ translateStarProjection (affineWitnessDir j) (affineWitnessBase j)) i)
      (extCyclicProjOp (by decide : 0 < 3) lineWitnessSet) := by
    refine hshadow (SetValuedMap.mem_image_iff.mpr ⟨vec2 0 (1 / 2),
      by change vec2 0 (1 / 2) ∈ fixU; rw [hFix]; exact mem_singleton _, ?_⟩)
    rw [show (⟨0, (by decide : 0 < 3)⟩ : Fin 3) = 0 from rfl,
      metricProjSet_lineWitnessSet_of_norm_le 0
        ((norm_le_abs_add_abs (vec2 0 (1 / 2))).trans (by simp; norm_num)),
      (affineStarProjection_witness _).1]
    simp
  exact ⟨hne, hcl, hnconv, hempty, hK_ne, htan, fun i ↦ ⟨h𝒜 i, hK_char i⟩, hFix, hshadow, h0_mem,
    fun n hn ↦ hybrid_iterSetComp_extCyclicProjOp_subset_and_fixSet_eq (by decide : 0 < 3) hne hcl
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1) hx₀
      (W := fun _ ↦ univ) (V := fun _ ↦ univ) (εW := fun _ ↦ 0) (εBar := ![24, 15, 9])
      htan (EuclideanSpace.basisFun (Fin 2) ℝ) h𝒜 hK_char hSV_U hε_pos hε_ne
      (fun i h ↦ by simpa only [hrad] using hU_step i h)
      (fun i ↦ by simpa only [hrad] using hU_traj' i)
      (fun i ↦ by simpa only [hrad] using hU_proj_refl' i)
      (fun i ↦ by simpa only [hrad] using hU_refl' i)
      (fun i ↦ by simpa only [hrad] using hU_proj' i) hn⟩

end LinearTangentShadowWitness

/-! ### Inconsistent nonconvex cyclic convergence and positive shadow-gap witness -/

section CyclicConvergenceWitness

/-- Non-collinear planar anchor points `(-3, 4)`, `(0, 0)`, and `(3, 4)` in
`EuclideanSpace ℝ (Fin 2)` for `pointWitnessSet`. -/
noncomputable def pointWitnessRef : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-3, 4] | 1 => WithLp.toLp 2 ![0, 0] | 2 => WithLp.toLp 2 ![3, 4]

theorem pointWitnessRef_def (j : Fin 3) : pointWitnessRef j = match j with
    | 0 => WithLp.toLp 2 ![-3, 4] | 1 => WithLp.toLp 2 ![0, 0]
    | 2 => WithLp.toLp 2 ![3, 4] := rfl

/-- Three pairwise disjoint, closed, two-point disconnected nonconvex planar constraint sets
`{pointWitnessRef j} ∪ {witnessFarPoint j}`. -/
noncomputable def pointWitnessSet (j : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {pointWitnessRef j} ∪ {witnessFarPoint j}

theorem pointWitnessSet_def (j : Fin 3) :
    pointWitnessSet j = {pointWitnessRef j} ∪ {witnessFarPoint j} := rfl

/-- Open neighborhoods `Metric.ball (-6, 0) 100`, `Metric.ball (6, 0) 100`, and
`Metric.ball (0, 8) 100` in `EuclideanSpace ℝ (Fin 2)` forming a reflector cycle around
`pointWitnessRef`. -/
noncomputable def pointWitnessNbhd : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => ball (WithLp.toLp 2 ![-6, 0]) 100 | 1 => ball (WithLp.toLp 2 ![6, 0]) 100
  | 2 => ball (WithLp.toLp 2 ![0, 8]) 100

theorem pointWitnessNbhd_def (j : Fin 3) : pointWitnessNbhd j = match j with
    | 0 => ball (WithLp.toLp 2 ![-6, 0]) 100 | 1 => ball (WithLp.toLp 2 ![6, 0]) 100
    | 2 => ball (WithLp.toLp 2 ![0, 8]) 100 := rfl

private noncomputable def nbhdCenter : Fin 3 → E2
  | 0 => vec2 (-6) 0 | 1 => vec2 6 0 | 2 => vec2 0 8

private lemma pointWitness_norms (j : Fin 3) :
    ‖pointWitnessRef j‖ ≤ 7 ∧ ‖nbhdCenter j‖ ≤ 8 := by
  refine ⟨?_, ?_⟩
  · fin_cases j
    · exact (norm_le_abs_add_abs _).trans (by change |(-3 : ℝ)| + |4| ≤ 7; norm_num)
    · exact (norm_le_abs_add_abs _).trans (by change |(0 : ℝ)| + |0| ≤ 7; norm_num)
    · exact (norm_le_abs_add_abs _).trans (by change |(3 : ℝ)| + |4| ≤ 7; norm_num)
  · fin_cases j
    · exact (norm_le_abs_add_abs _).trans (by change |(-6 : ℝ)| + |0| ≤ 8; norm_num)
    · exact (norm_le_abs_add_abs _).trans (by change |(6 : ℝ)| + |0| ≤ 8; norm_num)
    · exact (norm_le_abs_add_abs _).trans (by change |(0 : ℝ)| + |8| ≤ 8; norm_num)

private lemma pointWitness_basic :
    (∀ j, (pointWitnessSet j).Nonempty) ∧ (∀ j, IsClosed (pointWitnessSet j)) ∧
      (∀ j, ¬ Convex ℝ (pointWitnessSet j)) ∧ (⋂ j, pointWitnessSet j) = ∅ := by
  refine ⟨fun j ↦ ⟨pointWitnessRef j, mem_union_left _ (mem_singleton _)⟩,
    fun _ ↦ isClosed_singleton.union isClosed_singleton,
    fun j ↦ not_convex_of_midpoint_notMem (mem_union_left _ (mem_singleton _))
      (mem_union_right _ (mem_singleton _)) fun hmid ↦ ?_, ?_⟩
  · fin_cases j
    · refine hmid.elim (fun hp ↦ ?_) fun hf ↦ ?_
      · have h := congrArg (fun v : E2 ↦ v 0) (mem_singleton_iff.mp hp)
        change (1 / 2 : ℝ) * (-3) + (1 / 2) * 1000 = -3 at h; norm_num at h
      · have h := congrArg (fun v : E2 ↦ v 0) (mem_singleton_iff.mp hf)
        change (1 / 2 : ℝ) * (-3) + (1 / 2) * 1000 = 1000 at h; norm_num at h
    · refine hmid.elim (fun hp ↦ ?_) fun hf ↦ ?_
      · have h := congrArg (fun v : E2 ↦ v 0) (mem_singleton_iff.mp hp)
        change (1 / 2 : ℝ) * 0 + (1 / 2) * 100000 = 0 at h; norm_num at h
      · have h := congrArg (fun v : E2 ↦ v 0) (mem_singleton_iff.mp hf)
        change (1 / 2 : ℝ) * 0 + (1 / 2) * 100000 = 100000 at h; norm_num at h
    · refine hmid.elim (fun hp ↦ ?_) fun hf ↦ ?_
      · have h := congrArg (fun v : E2 ↦ v 0) (mem_singleton_iff.mp hp)
        change (1 / 2 : ℝ) * 3 + (1 / 2) * 10000000 = 3 at h; norm_num at h
      · have h := congrArg (fun v : E2 ↦ v 0) (mem_singleton_iff.mp hf)
        change (1 / 2 : ℝ) * 3 + (1 / 2) * 10000000 = 10000000 at h; norm_num at h
  · rw [eq_empty_iff_forall_notMem]; intro x hx
    have h0 := mem_iInter.mp hx 0; have h1 := mem_iInter.mp hx 1
    rcases h0 with hp0 | hf0 <;> rcases h1 with hp1 | hf1
    · have h := congrArg (fun v : E2 ↦ v 0) ((mem_singleton_iff.mp hp0).symm.trans
        (mem_singleton_iff.mp hp1))
      change (-3 : ℝ) = 0 at h; norm_num at h
    · have h := congrArg (fun v : E2 ↦ v 0) ((mem_singleton_iff.mp hp0).symm.trans
        (mem_singleton_iff.mp hf1))
      change (-3 : ℝ) = 100000 at h; norm_num at h
    · have h := congrArg (fun v : E2 ↦ v 0) ((mem_singleton_iff.mp hf0).symm.trans
        (mem_singleton_iff.mp hp1))
      change (1000 : ℝ) = 0 at h; norm_num at h
    · have h := congrArg (fun v : E2 ↦ v 0) ((mem_singleton_iff.mp hf0).symm.trans
        (mem_singleton_iff.mp hf1))
      change (1000 : ℝ) = 100000 at h; norm_num at h

private lemma metricProjSet_pointWitness_of_mem_nbhd {k : Fin 3} {x : E2}
    (hx : x ∈ pointWitnessNbhd k) (j : Fin 3) :
    NormedSpace.metricProjSet (pointWitnessSet j) x = {pointWitnessRef j} ∧
      metricReflSet (pointWitnessSet j) x = {(2 : ℝ) • pointWitnessRef j - x} := by
  have hx_lt : dist x (nbhdCenter k) < 100 := by fin_cases k <;> exact mem_ball.mp hx
  have hx_n : ‖x‖ ≤ 108 := by
    rw [dist_eq_norm] at hx_lt
    linarith [norm_sub_norm_le x (nbhdCenter k), (pointWitness_norms k).2]
  have hlt := dist_lt_witnessFarPt_of_two_mul_norm (pointWitness_norms j).1 j
    (by fin_cases j <;> (dsimp [farScale]; linarith))
  have hp : NormedSpace.metricProjSet ({pointWitnessRef j} : Set E2) x = {pointWitnessRef j} :=
    eq_singleton_iff_unique_mem.mpr ⟨(NormedSpace.mem_metricProjSet_iff_forall_dist_le
      (singleton_nonempty _)).mpr ⟨mem_singleton _, fun _ hz ↦ mem_singleton_iff.mp hz ▸ le_rfl⟩,
      fun _ hz ↦ mem_singleton_iff.mp (NormedSpace.metricProjSet_subset _ _ hz)⟩
  have hproj : NormedSpace.metricProjSet (pointWitnessSet j) x = {pointWitnessRef j} := by
    rw [pointWitnessSet_def, metricProjSet_union_singleton_of_dist_lt (mem_singleton _) hlt, hp]
  exact ⟨hproj, by rw [metricReflSet_def, hproj, image_singleton]⟩

private lemma superRegRelSet_pointWitness (j : Fin 3) :
    superRegRelSet (pointWitnessSet j) (pointWitnessNbhd j) = pointWitnessNbhd j := by
  refine Subset.antisymm (superRegRelSet_subset _ _) fun z hz ↦ ⟨hz, ?_⟩
  have hpU : pointWitnessRef j ∈ pointWitnessNbhd j := by
    have hd : dist (pointWitnessRef j) (nbhdCenter j) < 100 :=
      (dist_eq_norm _ _).trans_lt ((norm_sub_le _ _).trans_lt
        (by linarith [(pointWitness_norms j).1, (pointWitness_norms j).2]))
    fin_cases j <;> exact mem_ball.mpr hd
  exact ⟨pointWitnessRef j, (metricProjSet_pointWitness_of_mem_nbhd hz j).1 ▸ mem_singleton _,
    mem_union_left _ (mem_singleton _), hpU⟩

private lemma hasCyclicSuperRegFull_pointWitness :
    HasCyclicSuperRegFull (by decide : 2 ≤ 3) pointWitnessSet pointWitnessNbhd pointWitnessRef
      (fun _ ↦ 0) (1 / 2) ∧
    ∀ i : Fin 3, SetValuedMap.image
      (NormedSpace.metricProjSet (pointWitnessSet (cyclicNext (by decide : 0 < 3) i)))
      (pointWitnessNbhd (cyclicNext (by decide : 0 < 3) i)) ⊆ pointWitnessNbhd i := by
  set hm0 : 0 < 3 := by decide
  obtain ⟨hne, hcl, _, _⟩ := pointWitness_basic
  have hnbhd_eq : ∀ j : Fin 3, pointWitnessNbhd j = ball (nbhdCenter j) 100 := fun j ↦ by
    fin_cases j <;> rfl
  have href_U : ∀ i k : Fin 3, pointWitnessRef i ∈ pointWitnessNbhd k := fun i k ↦ by
    rw [hnbhd_eq k, mem_ball, dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt
      (by linarith [(pointWitness_norms i).1, (pointWitness_norms k).2])
  have hrefl_center : ∀ j : Fin 3,
      (2 : ℝ) • pointWitnessRef (cyclicNext hm0 j) - nbhdCenter (cyclicNext hm0 j) =
        nbhdCenter j := fun j ↦ by
    fin_cases j
    · exact ext_vec2 (by change 2 * (0 : ℝ) - 6 = -6; norm_num)
        (by change 2 * (0 : ℝ) - 0 = 0; norm_num)
    · exact ext_vec2 (by change 2 * (3 : ℝ) - 0 = 6; norm_num)
        (by change 2 * (4 : ℝ) - 8 = 0; norm_num)
    · exact ext_vec2 (by change 2 * (-3 : ℝ) - (-6) = 0; norm_num)
        (by change 2 * (4 : ℝ) - 0 = 8; norm_num)
  have hrefl_sub : ∀ j : Fin 3,
      SetValuedMap.image (metricReflSet (pointWitnessSet (cyclicNext hm0 j)))
        (pointWitnessNbhd (cyclicNext hm0 j)) ⊆ pointWitnessNbhd j := fun j u hu ↦ by
    obtain ⟨w, hw, huw⟩ := SetValuedMap.mem_image_iff.mp hu
    rw [(metricProjSet_pointWitness_of_mem_nbhd hw _).2, mem_singleton_iff] at huw; subst huw
    rw [hnbhd_eq] at hw ⊢; rw [mem_ball, dist_eq_norm] at hw ⊢
    have heq : ((2 : ℝ) • pointWitnessRef (cyclicNext hm0 j) - w) - nbhdCenter j =
        -(w - nbhdCenter (cyclicNext hm0 j)) := by rw [← hrefl_center j]; abel
    rwa [heq, norm_neg]
  have hreg : ∀ j : Fin 3, IsEpsSuperRegularOn (pointWitnessSet j)
      (superRegRelSet (pointWitnessSet j) (pointWitnessNbhd j)) (pointWitnessNbhd j)
      (pointWitnessRef j) 0 := fun j ↦ by
    rw [isEpsSuperRegularOn_iff]
    refine ⟨hnbhd_eq j ▸ isOpen_ball, href_U j j, fun y' hy' y hy x v _ hxv hxP ↦ ?_⟩
    rw [(metricProjSet_pointWitness_of_mem_nbhd hy'.1 j).1, mem_singleton_iff] at hy
    rw [(metricProjSet_pointWitness_of_mem_nbhd hxv j).1, mem_singleton_iff] at hxP
    rw [hy, hxP, sub_self, inner_zero_right, norm_zero, mul_zero]
  have hstep_sub : ∀ j : Fin 3, SetValuedMap.image
      (relaxedDROp (pointWitnessSet j) (pointWitnessSet (cyclicNext hm0 j)) (1 / 2))
      (pointWitnessNbhd (cyclicNext hm0 j)) ⊆ pointWitnessNbhd j := fun j y hy ↦ by
    obtain ⟨w, hw, hyw⟩ := SetValuedMap.mem_image_iff.mp hy
    rw [relaxedDROp_eq_linear_comb, Set.mem_ofPred_eq] at hyw
    obtain ⟨p, hp, q, hq, rfl⟩ := hyw
    have hr_mem := hrefl_sub j (SetValuedMap.mem_image_iff.mpr ⟨w, hw,
      two_smul_sub_mem_metricReflSet hp⟩)
    rw [(metricProjSet_pointWitness_of_mem_nbhd hr_mem j).1, mem_singleton_iff] at hq; subst hq
    have hw_d : ‖w - nbhdCenter (cyclicNext hm0 j)‖ < 100 := by
      rw [← dist_eq_norm]; exact mem_ball.mp (hnbhd_eq _ ▸ hw)
    have hsplit : (1 / 2 : ℝ) • pointWitnessRef j + (1 / 2 : ℝ) • w - nbhdCenter j =
        (1 / 2 : ℝ) • (pointWitnessRef j - nbhdCenter j) + (1 / 2 : ℝ) • (w - nbhdCenter j) :=
      ext_vec2 (by simp; ring) (by simp; ring)
    rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_smul, add_zero, hnbhd_eq, mem_ball,
      dist_eq_norm, hsplit]
    have h1 := norm_half_add_half_le (pointWitnessRef j - nbhdCenter j) (w - nbhdCenter j)
    have h2 := norm_sub_le (pointWitnessRef j) (nbhdCenter j)
    have h3 : ‖w - nbhdCenter j‖ ≤ ‖w - nbhdCenter (cyclicNext hm0 j)‖ +
        (‖nbhdCenter (cyclicNext hm0 j)‖ + ‖nbhdCenter j‖) := by
      simpa only [sub_add_sub_cancel] using (norm_add_le (w - nbhdCenter (cyclicNext hm0 j))
        (nbhdCenter (cyclicNext hm0 j) - nbhdCenter j)).trans
        (add_le_add le_rfl (norm_sub_le _ _))
    linarith [(pointWitness_norms j).1, (pointWitness_norms j).2,
      (pointWitness_norms (cyclicNext hm0 j)).2]
  have hproj_sub : ∀ i : Fin 3, SetValuedMap.image
      (NormedSpace.metricProjSet (pointWitnessSet (cyclicNext hm0 i)))
      (pointWitnessNbhd (cyclicNext hm0 i)) ⊆ pointWitnessNbhd i := fun i q hq ↦ by
    obtain ⟨w, hw, hqw⟩ := SetValuedMap.mem_image_iff.mp hq
    rw [(metricProjSet_pointWitness_of_mem_nbhd hw _).1, mem_singleton_iff] at hqw
    exact hqw ▸ href_U _ i
  refine ⟨hasCyclicSuperRegFull_iff.mpr ⟨hasCyclicSuperRegBase_iff.mpr ⟨hne, hcl,
    fun j ↦ mem_union_left _ (mem_singleton _), hreg, fun j ↦ ?_⟩, fun j ↦ ?_⟩, hproj_sub⟩
  · rw [superRegRelSet_pointWitness, superRegRelSet_pointWitness]; exact ⟨hrefl_sub j, hrefl_sub j⟩
  · rw [superRegRelSet_pointWitness, superRegRelSet_pointWitness]; exact ⟨hstep_sub j, hstep_sub j⟩

private noncomputable def pointStar : E2 :=
  (4 / 7 : ℝ) • pointWitnessRef 0 + (2 / 7 : ℝ) • pointWitnessRef 1 +
    (1 / 7 : ℝ) • pointWitnessRef 2

private lemma relaxedDROp_pointWitness_eq_on_nbhd (j : Fin 3) {w : E2}
    (hw : w ∈ pointWitnessNbhd (cyclicNext (by decide : 0 < 3) j)) :
    relaxedDROp (pointWitnessSet j) (pointWitnessSet (cyclicNext (by decide : 0 < 3) j)) (1 / 2) w =
      {(1 / 2 : ℝ) • pointWitnessRef j + (1 / 2 : ℝ) • w} := by
  set hm0 : 0 < 3 := by decide
  have hr_mem : (2 : ℝ) • pointWitnessRef (cyclicNext hm0 j) - w ∈ pointWitnessNbhd j := by
    refine ((hasCyclicSuperRegBase_iff.mp (hasCyclicSuperRegFull_iff.mp
      hasCyclicSuperRegFull_pointWitness.1).1).2.2.2.2 j).1
      (SetValuedMap.mem_image_iff.mpr ⟨w, hw, ?_⟩)
    rw [(metricProjSet_pointWitness_of_mem_nbhd hw _).2]; exact mem_singleton _
  rw [relaxedDROp_eq_linear_comb]
  ext z; simp only [Set.mem_ofPred_eq, (metricProjSet_pointWitness_of_mem_nbhd hw _).1,
    mem_singleton_iff, exists_eq_left, (metricProjSet_pointWitness_of_mem_nbhd hr_mem j).1,
    show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_smul, add_zero]

private lemma cyclicRelaxedDROp_pointWitness_eq_on_nbhd {x : E2} (hx : x ∈ pointWitnessNbhd 0) :
    cyclicRelaxedDROp (by decide : 0 < 3) pointWitnessSet (1 / 2) x =
      {(7 / 8 : ℝ) • pointStar + (1 / 8 : ℝ) • x} := by
  set hm0 : 0 < 3 := by decide
  have hw2 : (1 / 2 : ℝ) • pointWitnessRef 2 + (1 / 2 : ℝ) • x ∈ pointWitnessNbhd 2 :=
    ((hasCyclicSuperRegFull_iff.mp hasCyclicSuperRegFull_pointWitness.1).2 2).2
      (SetValuedMap.mem_image_iff.mpr ⟨x, hx, relaxedDROp_pointWitness_eq_on_nbhd 2 hx ▸
        mem_singleton _⟩)
  have hw1 : (1 / 2 : ℝ) • pointWitnessRef 1 +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • pointWitnessRef 2 + (1 / 2 : ℝ) • x) ∈ pointWitnessNbhd 1 :=
    ((hasCyclicSuperRegFull_iff.mp hasCyclicSuperRegFull_pointWitness.1).2 1).2
      (SetValuedMap.mem_image_iff.mpr ⟨_, hw2, relaxedDROp_pointWitness_eq_on_nbhd 1 hw2 ▸
        mem_singleton _⟩)
  rw [cyclicRelaxedDROp_apply, chainComp_succ]
  have h2 : chainComp 2 (fun i : Fin 2 ↦ relaxedDROp (pointWitnessSet i.succ)
      (pointWitnessSet (cyclicNext hm0 i.succ)) (1 / 2)) =
      setComp (relaxedDROp (pointWitnessSet 1) (pointWitnessSet 2) (1 / 2))
        (relaxedDROp (pointWitnessSet 2) (pointWitnessSet 0) (1 / 2)) := funext (chainComp_two _)
  rw [h2]; ext z; simp only [mem_setComp_iff, show cyclicNext hm0 0 = 1 from rfl]
  rw [show relaxedDROp (pointWitnessSet 2) (pointWitnessSet 0) (1 / 2) x = _ from
    relaxedDROp_pointWitness_eq_on_nbhd 2 hx]
  simp only [mem_singleton_iff, exists_eq_left]
  rw [show relaxedDROp (pointWitnessSet 1) (pointWitnessSet 2) (1 / 2) _ = _ from
    relaxedDROp_pointWitness_eq_on_nbhd 1 hw2]
  simp only [mem_singleton_iff, exists_eq_left]
  rw [show relaxedDROp (pointWitnessSet 0) (pointWitnessSet 1) (1 / 2) _ = _ from
    relaxedDROp_pointWitness_eq_on_nbhd 0 hw1, mem_singleton_iff]
  refine iff_of_eq (congrArg (z = ·) (ext_vec2 ?_ ?_)) <;>
    (dsimp only [pointStar]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)

private lemma fixSet_pointWitness_eq :
    pointStar ∈ pointWitnessNbhd 0 ∧
      fixSet (cyclicRelaxedDROp (by decide : 0 < 3) pointWitnessSet (1 / 2)) = {pointStar} := by
  have hpS_n : ‖pointStar‖ ≤ 7 := by
    dsimp only [pointStar]
    linarith [norm_three_comb_le (pointWitnessRef 0) (pointWitnessRef 1) (pointWitnessRef 2),
      (pointWitness_norms 0).1, (pointWitness_norms 1).1, (pointWitness_norms 2).1]
  have hpS_U0 : pointStar ∈ pointWitnessNbhd 0 := by
    change pointStar ∈ ball (nbhdCenter 0) 100; rw [mem_ball, dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith [(pointWitness_norms 0).2])
  refine ⟨hpS_U0, Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · obtain ⟨q, hq, hx_comb⟩ := mem_core_of_mem_fixSet_union_farPt
      (core := fun j ↦ {pointWitnessRef j})
      (fun j ↦ ⟨pointWitnessRef j, mem_singleton _, (pointWitness_norms j).1⟩)
      (fun j y hy ↦ mem_singleton_iff.mp hy ▸ (pointWitness_norms j).1.trans (by norm_num)) hx
    rw [mem_singleton_iff, hx_comb, mem_singleton_iff.mp (hq 0), mem_singleton_iff.mp (hq 1),
      mem_singleton_iff.mp (hq 2), pointStar]
  · rw [mem_singleton_iff.mp hx, mem_fixSet_iff, cyclicRelaxedDROp_pointWitness_eq_on_nbhd hpS_U0,
      mem_singleton_iff]
    exact ext_vec2 (by simp; ring) (by simp; ring)

/-- Non-degenerate inconsistent planar nonconvex witness (`m = 3`, `lam = 1 / 2`, `εU = 0` in
`EuclideanSpace ℝ (Fin 2)`): `pointWitnessSet` consists of three pairwise disjoint, closed,
strictly nonconvex sets satisfying `HasCyclicSuperRegFull` on `pointWitnessNbhd` with unique global
fixed point `xStar = (-9 / 7, 16 / 7) ∈ pointWitnessNbhd 0` and linear metric subregularity
(`κ = 2`), jointly witnessing the fixed-point characterization, convex-hull bound, `(3 / 4)`-firm
nonexpansiveness, one-step gauge contraction, summable-gauge local convergence, R-linear
convergence along a concrete non-stationary orbit `xSeq 0 ≠ xStar`, and positive limiting shadow
gap `g > 0`. -/
theorem witness_nonconvex_inconsistent_cyclic_convergence :
    let hm2 : 2 ≤ 3 := by decide
    let hm0 : 0 < 3 := by decide
    let A := pointWitnessSet
    let U := pointWitnessNbhd
    let xRef := pointWitnessRef
    let εU : Fin 3 → ℝ := fun _ ↦ 0
    let T := cyclicRelaxedDROp hm0 A (1 / 2)
    let Λ₀ := superRegRelSet (A 0) (U 0)
    let ρ : ℝ → ℝ := fun s ↦ 2 * s
    let θ := thetaGauge ρ ((3 : ℝ) / ((3 : ℝ) + 1)) (cyclicDRViolation hm0 (1 / 2) εU)
    (∀ j, (A j).Nonempty) ∧ (∀ j, IsClosed (A j)) ∧ (∀ j, ¬ Convex ℝ (A j)) ∧
      (⋂ j, A j) = ∅ ∧ HasCyclicSuperRegFull hm2 A U xRef εU (1 / 2) ∧
      fixSet T = fixPointSetM1 hm0 A (1 / 2) ∧ fixSet T ⊆ convexHull ℝ (⋃ j, A j) ∧
      (∀ y ∈ Λ₀, IsPointwiseAlmostAlphaFNEWith (U 0) y (3 / 4) 0 T) ∧
      HasSummableThetaCond θ 1 ∧
      (∀ x ∈ U 0 ∩ Λ₀, ∀ xPlus ∈ T x, infDist xPlus (fixSet T ∩ Λ₀) ≤
        θ (infDist x (fixSet T ∩ Λ₀))) ∧
      ∃ xStar ∈ U 0, fixSet T = {xStar} ∧
        ∃ xSeq : ℕ → EuclideanSpace ℝ (Fin 2),
          xSeq 0 ∈ U 0 ∧ xSeq 0 ≠ xStar ∧ (∀ k, xSeq (k + 1) ∈ T (xSeq k)) ∧
          Summable (fun j : ℕ ↦ θ^[j] (infDist (xSeq 0) (fixSet T ∩ Λ₀))) ∧
          Tendsto xSeq atTop (𝓝 xStar) ∧
          (∃ cBar ∈ Ioo (0 : ℝ) 1, ∃ C ≥ 0, ∀ k, ‖xSeq k - xStar‖ ≤ C * cBar ^ k) ∧
          ∃ sSeq : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2),
            (∀ k, IsShadowChain hm0 A (xSeq k) (sSeq k)) ∧
            ∃ g > 0, Tendsto (fun k ↦ shadowCycleGap (sSeq k)) atTop (𝓝 g) := by
  dsimp only
  obtain ⟨hne, hcl, hnconv, hempty⟩ := pointWitness_basic
  obtain ⟨hFull, hProj_U⟩ := hasCyclicSuperRegFull_pointWitness
  obtain ⟨hxStar_U0, hFix_eq⟩ := fixSet_pointWitness_eq
  let T₀ := cyclicRelaxedDROp (by decide : 0 < 3) pointWitnessSet (1 / 2)
  let Λ₀ := superRegRelSet (pointWitnessSet 0) (pointWitnessNbhd 0)
  have hΛ₀ : Λ₀ = pointWitnessNbhd 0 := superRegRelSet_pointWitness 0
  have hFix_inter : fixSet T₀ ∩ Λ₀ = {pointStar} := by
    rw [hFix_eq, hΛ₀]; exact inter_eq_left.mpr (singleton_subset_iff.mpr hxStar_U0)
  have hne_inter : (fixSet T₀ ∩ Λ₀).Nonempty := hFix_inter ▸ singleton_nonempty pointStar
  have hcl_inter : IsClosed (fixSet T₀ ∩ Λ₀) := hFix_inter ▸ isClosed_singleton
  have hsuf_U : ∀ k : Fin 4, SetValuedMap.image
      (cyclicRelaxedDRSuffix (by decide : 0 < 3) pointWitnessSet (1 / 2) k) (fixSet T₀) ⊆
      pointWitnessNbhd ⟨k.val % 3, Nat.mod_lt _ (by decide : 0 < 3)⟩ := by
    refine Fin.reverseInduction ?_ (fun j ih u hu ↦ ?_)
    · intro u hu; change u ∈ SetValuedMap.image _ (fixSet T₀) at hu; rw [hFix_eq] at hu
      obtain ⟨_, hx, hu'⟩ := SetValuedMap.mem_image_iff.mp hu
      rw [mem_singleton_iff.mp hx, cyclicRelaxedDRSuffix_last, mem_singleton_iff] at hu'
      rw [hu', show (⟨(Fin.last 3).val % 3, Nat.mod_lt _ (by decide : 0 < 3)⟩ : Fin 3) = 0 from rfl]
      exact hxStar_U0
    · rw [cyclicRelaxedDRSuffix_castSucc, image_setComp] at hu
      obtain ⟨w, hw, huw⟩ := SetValuedMap.mem_image_iff.mp hu
      have hwU : w ∈ pointWitnessNbhd (cyclicNext (by decide : 0 < 3) j) := ih hw
      rw [show (⟨j.castSucc.val % 3, Nat.mod_lt _ (by decide : 0 < 3)⟩ : Fin 3) = j from
        Fin.ext (Nat.mod_eq_of_lt j.isLt)]
      exact ((hasCyclicSuperRegFull_iff.mp hFull).2 j).2
        (SetValuedMap.mem_image_iff.mpr ⟨w, hwU, huw⟩)
  have hSV : ∀ i : Fin 3, IsSingleValuedOn
      (relaxedDROp (pointWitnessSet i) (pointWitnessSet (cyclicNext (by decide : 0 < 3) i)) (1 / 2))
      (SetValuedMap.image
        (cyclicRelaxedDRSuffix (by decide : 0 < 3) pointWitnessSet (1 / 2) i.succ) (fixSet T₀)) :=
    fun i ↦ isSingleValuedOn_iff.mpr fun y hy ↦
      ⟨_, relaxedDROp_pointWitness_eq_on_nbhd i (hsuf_U i.succ hy)⟩
  have hε_Ico : ∀ _ : Fin 3, (0 : ℝ) ∈ Ico (0 : ℝ) 1 := fun _ ↦ ⟨le_rfl, zero_lt_one⟩
  have hviol0 : cyclicDRViolation (by decide : 0 < 3) (1 / 2) (fun _ ↦ 0) = 0 :=
    cyclicDRViolation_zero_eps (by decide : 0 < 3) (1 / 2)
  have hfne : ∀ y ∈ Λ₀, IsPointwiseAlmostAlphaFNEWith (pointWitnessNbhd 0) y (3 / 4) 0 T₀ :=
    fun y hy ↦ by
      have h := cyclicRelaxedDROp_isPointwiseAlmostAlphaFNEWith
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1) hFull hε_Ico hy
      rwa [show ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1) = 3 / 4 by norm_num, hviol0] at h
  have hmsr : ∀ x ∈ pointWitnessNbhd 0 ∩ Λ₀,
      infDist x (fixSet T₀ ∩ Λ₀) ≤ 2 * infDist x (T₀ x) := fun x hx ↦ by
    change infDist x (fixSet T₀ ∩ Λ₀) ≤ 2 * infDist x (cyclicRelaxedDROp _ _ _ x)
    rw [hFix_inter, cyclicRelaxedDROp_pointWitness_eq_on_nbhd hx.1, infDist_singleton,
      infDist_singleton, dist_eq_norm, dist_eq_norm]
    have hdiff : x - ((7 / 8 : ℝ) • pointStar + (1 / 8 : ℝ) • x) =
        (7 / 8 : ℝ) • (x - pointStar) := ext_vec2 (by simp; ring) (by simp; ring)
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8)]
    linarith [norm_nonneg (x - pointStar)]
  have hSum : HasSummableThetaCond (thetaGauge (fun s ↦ 2 * s) ((3 : ℝ) / ((3 : ℝ) + 1))
      (cyclicDRViolation (by decide : 0 < 3) (1 / 2) (fun _ ↦ 0))) 1 := by
    have hγ : √(1 + cyclicDRViolation (by decide : 0 < 3) (1 / 2) (fun _ ↦ 0) -
        (1 - (3 : ℝ) / ((3 : ℝ) + 1)) / (((3 : ℝ) / ((3 : ℝ) + 1)) * 2 ^ 2)) ∈ Ioo (0 : ℝ) 1 := by
      rw [hviol0, show 1 + (0 : ℝ) - (1 - (3 : ℝ) / ((3 : ℝ) + 1)) /
        (((3 : ℝ) / ((3 : ℝ) + 1)) * 2 ^ 2) = 11 / 12 by norm_num]
      exact ⟨Real.sqrt_pos.mpr (by norm_num), (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)⟩
    exact hasSummableThetaCond_linear (by norm_num : (0 : ℝ) < 2) zero_lt_one hγ
  have htheta_step := fun x hx xPlus hxP ↦
    (cyclicRelaxedDROp_infDist_le_thetaGauge ⟨by norm_num, by norm_num⟩ hFull hε_Ico hne_inter
      hcl_inter (isGaugeFun_mul_left (by norm_num)) hmsr (x := x) hx (xPlus := xPlus) hxP).1
  have hU0_nhds : pointWitnessNbhd 0 ∈ nhdsSet (fixSet T₀ ∩ Λ₀) :=
    (isOpen_ball : IsOpen (pointWitnessNbhd 0)).mem_nhdsSet.mpr
      (hFix_inter ▸ singleton_subset_iff.mpr hxStar_U0)
  obtain ⟨V_sum, hV_sum, hConv_sum⟩ :=
    cyclicRelaxedDROp_tendsto_of_summableTheta ⟨by norm_num, by norm_num⟩ hFull hε_Ico
      hcl_inter (isGaugeFun_mul_left (by norm_num)) hmsr hSum
  obtain ⟨_, _, _, _, cBar, hcBar_Ioo, _, V, hV, hRlin⟩ :=
    cyclicRelaxedDROp_rLinear_convergence hFull hcl_inter
      (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Ioo 0 1) (by norm_num : (0 : ℝ) < 2) hmsr
      fun εB hεB ↦ ⟨pointWitnessNbhd 0, hU0_nhds, fun y hy ↦ (hfne y hy.2).mono_eps hεB.le⟩
  obtain ⟨δ, hδ_pos, hball_V⟩ := Metric.mem_nhds_iff.mp
    (mem_nhdsSet_iff_forall.mp (Filter.inter_mem hV hV_sum) pointStar
      (hFix_inter ▸ mem_singleton pointStar))
  set r₀ := min (δ / 2) 1
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ_pos) zero_lt_one
  set x₀ := pointStar + vec2 r₀ 0
  have hx₀_VV : x₀ ∈ V ∩ V_sum := hball_V <| mem_ball.mpr <| by
    rw [dist_eq_norm, add_sub_cancel_left]
    have hn : ‖vec2 r₀ 0‖ ≤ r₀ := (norm_le_abs_add_abs _).trans (by simp [abs_of_pos hr₀_pos])
    linarith [min_le_left (δ / 2) 1, half_lt_self hδ_pos]
  have hx₀_U0 : x₀ ∈ pointWitnessNbhd 0 := by
    change x₀ ∈ ball (nbhdCenter 0) 100; rw [mem_ball, dist_eq_norm]
    have hpS_n : ‖pointStar‖ ≤ 7 := by
      dsimp only [pointStar]
      linarith [norm_three_comb_le (pointWitnessRef 0) (pointWitnessRef 1) (pointWitnessRef 2),
        (pointWitness_norms 0).1, (pointWitness_norms 1).1, (pointWitness_norms 2).1]
    have hr_n : ‖vec2 r₀ 0‖ ≤ 1 := (norm_le_abs_add_abs _).trans (by
      simp only [vec2_apply_zero, vec2_apply_one, abs_zero, add_zero, abs_of_pos hr₀_pos]
      exact min_le_right _ _)
    have ht1 : ‖x₀ - nbhdCenter 0‖ ≤ ‖pointStar‖ + ‖vec2 r₀ 0‖ + ‖nbhdCenter 0‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [(pointWitness_norms 0).2]
  have hx₀_ne : x₀ ≠ pointStar := fun heq ↦ by
    have h0 := congrArg (fun v : E2 ↦ v 0) heq
    simp only [x₀, PiLp.add_apply, vec2_apply_zero] at h0; linarith
  let stepFn : E2 → E2 := fun z ↦ (7 / 8 : ℝ) • pointStar + (1 / 8 : ℝ) • z
  let xSeq : ℕ → E2 := fun k ↦ stepFn^[k] x₀
  have hxSeq_U0 : ∀ k, xSeq k ∈ pointWitnessNbhd 0 := fun k ↦ by
    induction k with
    | zero => exact hx₀_U0
    | succ k ih =>
      dsimp only [xSeq]; rw [Function.iterate_succ_apply']
      exact image_cyclicRelaxedDROp_domain_subset hFull (SetValuedMap.mem_image_iff.mpr
        ⟨xSeq k, ih, cyclicRelaxedDROp_pointWitness_eq_on_nbhd ih ▸ mem_singleton _⟩)
  have hxSeq_step : ∀ k, xSeq (k + 1) ∈ T₀ (xSeq k) := fun k ↦ by
    change xSeq (k + 1) ∈ cyclicRelaxedDROp _ _ _ _
    rw [cyclicRelaxedDROp_pointWitness_eq_on_nbhd (hxSeq_U0 k), mem_singleton_iff]
    exact Function.iterate_succ_apply' stepFn k x₀
  have hx₀_Λ₀ : xSeq 0 ∈ Λ₀ := by change x₀ ∈ Λ₀; rw [hΛ₀]; exact hx₀_U0
  have hxStar_Λ₀ : pointStar ∈ Λ₀ := by rw [hΛ₀]; exact hxStar_U0
  have hsum_orbit := (hConv_sum xSeq ⟨hx₀_VV.2, hx₀_Λ₀⟩ hxSeq_step).2.1
  obtain ⟨_, xBar, hxBar_mem, hxSeq_lim, ⟨C, hC_nn, hrate⟩, -⟩ :=
    hRlin xSeq ⟨hx₀_VV.1, hx₀_Λ₀⟩ hxSeq_step
  have hxBar_eq : xBar = pointStar := mem_singleton_iff.mp (hFix_inter ▸ hxBar_mem)
  subst hxBar_eq
  choose sSeq hsSeq using fun k ↦
    exists_isShadowChain_of_isClosed (by decide : 0 < 3) hne hcl (xSeq k)
  have hProj_full : ∀ i : Fin 3,
      SetValuedMap.image
        (NormedSpace.metricProjSet (pointWitnessSet (cyclicNext (by decide : 0 < 3) i)))
        (superRegRelSet (pointWitnessSet (cyclicNext (by decide : 0 < 3) i))
          (pointWitnessNbhd (cyclicNext (by decide : 0 < 3) i))) ⊆
        superRegRelSet (pointWitnessSet i) (pointWitnessNbhd i) ∧
      SetValuedMap.image
        (NormedSpace.metricProjSet (pointWitnessSet (cyclicNext (by decide : 0 < 3) i)))
        (pointWitnessNbhd (cyclicNext (by decide : 0 < 3) i)) ⊆ pointWitnessNbhd i := fun i ↦ by
    rw [superRegRelSet_pointWitness, superRegRelSet_pointWitness]
    exact ⟨hProj_U i, hProj_U i⟩
  obtain ⟨g, hg_pos, hg_lim⟩ := shadowCycleGap_limit_pos_of_iInter_eq_empty
    (hasCyclicSuperRegFull_iff.mp hFull).1 hε_Ico hProj_full hxStar_Λ₀ hxSeq_lim
    hsSeq hempty
  exact ⟨hne, hcl, hnconv, hempty, hFull,
    fixSet_cyclicRelaxedDROp_eq_fixPointSetM1 (by decide : 0 < 3) hne hcl
      ⟨by norm_num, by norm_num⟩ hSV,
    fixSet_cyclicRelaxedDROp_subset_convexHull_iUnion (by decide : 0 < 3) hne hcl
      ⟨by norm_num, by norm_num⟩ hSV,
    hfne, hSum, htheta_step, pointStar, hxStar_U0, hFix_eq, xSeq, hx₀_U0, hx₀_ne, hxSeq_step,
    hsum_orbit, hxSeq_lim, ⟨cBar, hcBar_Ioo, C, hC_nn, hrate⟩, sSeq, hsSeq, g, hg_pos, hg_lim⟩

end CyclicConvergenceWitness

/-! ### Simp and grind evaluation APIs for witness definitions -/

/-- Evaluation formula for `affineWitnessLine`. -/
@[simp, grind =] theorem affineWitnessLine_apply (j : Fin 3) :
    affineWitnessLine j = AffineSubspace.mk' (affineWitnessBase j) (affineWitnessDir j) := rfl

/-- Evaluation formula for `lineWitnessSet`. -/
@[simp, grind =] theorem lineWitnessSet_apply (j : Fin 3) :
    lineWitnessSet j = (affineWitnessLine j : Set _) ∪ {witnessFarPoint j} := rfl

/-- Evaluation formula for `pointWitnessSet`. -/
@[simp, grind =] theorem pointWitnessSet_apply (j : Fin 3) :
    pointWitnessSet j = {pointWitnessRef j} ∪ {witnessFarPoint j} := rfl

end Papers.arxiv_2502_12285
