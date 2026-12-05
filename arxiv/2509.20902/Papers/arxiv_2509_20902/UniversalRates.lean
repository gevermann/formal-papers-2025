module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Universal Complexity
   Bounds for Universal Gradient Methods in Nonlinear Optimization", arXiv:2509.20902,
   https://arxiv.org/abs/2509.20902. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_20902.DualUniversalGM
public import Papers.arxiv_2509_20902.FastUniversalRate
public import Papers.arxiv_2509_20902.NonconvexGGM

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2509_20902.HolderSumExamples

/-!
# Universal Convergence Rates, Uniform Convexity Supplements, and 2D Composite Witnesses

Formalizes Section 2 convexity/regularity supplements (`\label{sc-Mod}`), Section 7 universal
convergence-rate consequences (`\label{sc-Conc}`), and a joint 2D constrained composite witness.

## Source correspondence
Read against `SelfGMArXiv.tex` (`arXiv:2509.20902v1`):
- Section 2 (`\label{sc-Mod}`, lines 277, 295–305, 345): `\label{def-UConv}`, `\label{eq-ModUC}`,
  `\label{ass-Dom}`.
- Section 7 (`\label{sc-Conc}`, lines 1562–1592): Items 1 (`\label{eq-Worst}`), 2
  (`\label{eq-SufNu}`), 3 (`C^{1,1}` and `C^{1,0}` rate comparisons), and 4 (`\label{ex-Sum}`).

## Formalization notes

- Statement note on `SelfGMArXiv.tex:345`: `‖∇f(x)‖_* ≤ G` on convex `D` yields
  `globalCurvatureBound f D t ≤ 2 * G * t`, while `\label{ass-Dom}` additionally requires
  vanishing local gradient oscillation (`hasGlobalCurvatureDom_of_uniformContinuousOn_grad`).
-/

public section
noncomputable section
namespace Papers.arxiv_2509_20902
open Filter Metric Optimization Set Topology
open scoped InnerProductSpace

section ConvexityAndRegularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `f` is convex on `D`, the absolute value in `globalCurvatureBound f D t` can be dropped. -/
theorem globalCurvatureBound_eq_sSup_of_convexOn {f : E → ℝ} {D : Set E}
    (hconv : ConvexOn ℝ D f) (t : ℝ) :
    globalCurvatureBound f D t =
      sSup {d : ℝ | ∃ x ∈ D, ∃ y ∈ D, ∃ α ∈ Ioo (0 : ℝ) 1, ‖x - y‖ ≤ t ∧
        d = (α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)) / (α * (1 - α))} := by
  rw [globalCurvatureBound_def]; congr 1; ext d
  simp only [mem_globalCurvatureSet_iff, mem_ofPred_eq]
  constructor <;> rintro ⟨x, hx, y, hy, α, hα, hxy, rfl⟩ <;>
    (have hc := hconv.2 hx hy hα.1.le (sub_nonneg.2 hα.2.le) (by ring); simp at hc
     exact ⟨x, hx, y, hy, α, hα, hxy, by rw [abs_of_nonneg (by linarith)]⟩)

/-- Set of secant-midpoint convexity quotients over `x, y ∈ D` with `t ≤ ‖x - y‖`, `α ∈ (0, 1)`. -/
def uniformConvexitySet (f : E → ℝ) (D : Set E) (t : ℝ) : Set ℝ :=
  {d : ℝ | ∃ x ∈ D, ∃ y ∈ D, ∃ α ∈ Ioo (0 : ℝ) 1, t ≤ ‖x - y‖ ∧
    d = (α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)) / (α * (1 - α))}

/-- Definitional unfolding of `uniformConvexitySet`. -/
theorem uniformConvexitySet_def (f : E → ℝ) (D : Set E) (t : ℝ) :
    uniformConvexitySet f D t =
      {d : ℝ | ∃ x ∈ D, ∃ y ∈ D, ∃ α ∈ Ioo (0 : ℝ) 1, t ≤ ‖x - y‖ ∧
        d = (α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)) / (α * (1 - α))} := by rfl

/-- Membership characterization of `uniformConvexitySet`. -/
@[simp, grind =]
theorem mem_uniformConvexitySet_iff {f : E → ℝ} {D : Set E} {t d : ℝ} :
    d ∈ uniformConvexitySet f D t ↔
      ∃ x ∈ D, ∃ y ∈ D, ∃ α ∈ Ioo (0 : ℝ) 1, t ≤ ‖x - y‖ ∧
        d = (α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)) / (α * (1 - α)) := by rfl

/-- Exact modulus of uniform convexity $\mu(t)$ of `f : E → ℝ` on `D : Set E` at scale `t : ℝ`. -/
def uniformConvexityModulus (f : E → ℝ) (D : Set E) (t : ℝ) : ℝ := sInf (uniformConvexitySet f D t)

/-- Definitional unfolding of `uniformConvexityModulus`. -/
theorem uniformConvexityModulus_def (f : E → ℝ) (D : Set E) (t : ℝ) :
    uniformConvexityModulus f D t = sInf (uniformConvexitySet f D t) := by rfl

private lemma uniformConvexitySet_nonneg_of_convexOn {f : E → ℝ} {D : Set E}
    (hconv : ConvexOn ℝ D f) {t d : ℝ} (hd : d ∈ uniformConvexitySet f D t) : 0 ≤ d := by
  rcases hd with ⟨x, hx, y, hy, α, hα, _, rfl⟩
  have hc := hconv.2 hx hy hα.1.le (sub_nonneg.2 hα.2.le) (by ring); simp at hc
  exact div_nonneg (by linarith) (mul_pos hα.1 (sub_pos.2 hα.2)).le

/-- Nonnegativity of `uniformConvexityModulus f D t` for any function `f` convex on `D`. -/
theorem uniformConvexityModulus_nonneg_of_convexOn {f : E → ℝ} {D : Set E}
    (hconv : ConvexOn ℝ D f) (t : ℝ) : 0 ≤ uniformConvexityModulus f D t :=
  uniformConvexityModulus_def f D t ▸
    Real.sInf_nonneg fun _ hd ↦ uniformConvexitySet_nonneg_of_convexOn hconv hd

/-- At scale `t = 0`, `uniformConvexityModulus f D 0 = 0` for any convex `f` on nonempty `D`. -/
@[simp]
theorem uniformConvexityModulus_zero_of_convexOn {f : E → ℝ} {D : Set E}
    (hconv : ConvexOn ℝ D f) (hD : D.Nonempty) : uniformConvexityModulus f D 0 = 0 := by
  refine le_antisymm ?_ (uniformConvexityModulus_nonneg_of_convexOn hconv 0)
  obtain ⟨x₀, hx₀⟩ := hD; rw [uniformConvexityModulus_def]
  refine csInf_le ⟨0, fun _ ↦ uniformConvexitySet_nonneg_of_convexOn hconv⟩
    ⟨x₀, hx₀, x₀, hx₀, 1 / 2, ⟨by norm_num, by norm_num⟩, norm_nonneg _, ?_⟩
  rw [show (1 / 2 : ℝ) • x₀ + (1 - 1 / 2 : ℝ) • x₀ = x₀ by module]; ring

private lemma mul_uniformConvexityModulus_le {f : E → ℝ} {D : Set E} (hconv : ConvexOn ℝ D f)
    {r t : ℝ} {x y : E} (hx : x ∈ D) (hy : y ∈ D) (ht : t ∈ Ioo (0 : ℝ) 1) (hxy : r ≤ ‖x - y‖) :
    t * (1 - t) * uniformConvexityModulus f D r ≤
      t * f x + (1 - t) * f y - f (t • x + (1 - t) • y) := by
  rw [mul_comm _ (uniformConvexityModulus f D r), ← le_div_iff₀ (mul_pos ht.1 (sub_pos.2 ht.2)),
    uniformConvexityModulus_def]
  exact csInf_le ⟨0, fun _ ↦ uniformConvexitySet_nonneg_of_convexOn hconv⟩
    ⟨x, hx, y, hy, t, ht, hxy, rfl⟩

private lemma uniformConvexityModulus_smul_le_gt_half {f : E → ℝ} {D : Set E}
    (hconv : ConvexOn ℝ D f) {s η : ℝ} (hdom_s : ∃ x ∈ D, ∃ y ∈ D, s ≤ ‖x - y‖)
    (hη_gt : 1 / 2 < η) (hη_le : η ≤ 1) :
    uniformConvexityModulus f D (η * s) ≤ η ^ 2 * uniformConvexityModulus f D s := by
  rcases hη_le.eq_or_lt with rfl | hη_lt
  · simp
  · have hη_pos : 0 < η := by linarith
    have hη_half : 0 < η - 1 / 2 := by linarith
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set δ : ℝ := ε * (η - 1 / 2) / (2 * η ^ 2)
    have hδ : 0 < δ := div_pos (mul_pos hε hη_half) (mul_pos zero_lt_two (sq_pos_of_pos hη_pos))
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hdom_s
    obtain ⟨_, ⟨u₁, hu₁, u₂, hu₂, α₀, hα₀, hnorm₀, rfl⟩, hdm⟩ := exists_lt_of_csInf_lt
      (⟨_, x₀, hx₀, y₀, hy₀, 1 / 2, ⟨by norm_num, by norm_num⟩, hxy₀, rfl⟩ :
        (uniformConvexitySet f D s).Nonempty)
      (show sInf (uniformConvexitySet f D s) < uniformConvexityModulus f D s + δ by
        rw [← uniformConvexityModulus_def]; linarith)
    obtain ⟨v₁, hv₁, v₂, hv₂, α, hα, hnorm, hgap⟩ :
        ∃ v₁ ∈ D, ∃ v₂ ∈ D, ∃ α ∈ Ioc (0 : ℝ) (1 / 2), s ≤ ‖v₁ - v₂‖ ∧
          (α * f v₁ + (1 - α) * f v₂ - f (α • v₁ + (1 - α) • v₂)) / (α * (1 - α)) <
            uniformConvexityModulus f D s + δ := by
      by_cases hle : α₀ ≤ 1 / 2
      · exact ⟨u₁, hu₁, u₂, hu₂, α₀, ⟨hα₀.1, hle⟩, hnorm₀, hdm⟩
      · refine ⟨u₂, hu₂, u₁, hu₁, 1 - α₀, ⟨sub_pos.2 hα₀.2, by linarith⟩, by rwa [norm_sub_rev], ?_⟩
        rw [show 1 - (1 - α₀) = α₀ by ring, add_comm ((1 - α₀) • u₂) (α₀ • u₁),
          show (1 - α₀) * f u₂ + α₀ * f u₁ = α₀ * f u₁ + (1 - α₀) * f u₂ by ring,
          mul_comm (1 - α₀) α₀]; exact hdm
    have hα_lt : α < η := hα.2.trans_lt hη_gt
    set γ : ℝ := α / η; let vη : E := η • v₁ + (1 - η) • v₂; let vα : E := α • v₁ + (1 - α) • v₂
    have hγ : γ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hα.1 hη_pos, (div_lt_one hη_pos).2 hα_lt⟩
    have hvη_mem : vη ∈ D := hconv.1 hv₁ hv₂ hη_pos.le (sub_nonneg.2 hη_lt.le) (by ring)
    have hnorm_vη : η * s ≤ ‖vη - v₂‖ := by
      rw [show vη - v₂ = η • (v₁ - v₂) by dsimp only [vη]; module, norm_smul,
        Real.norm_of_nonneg hη_pos.le]; exact mul_le_mul_of_nonneg_left hnorm hη_pos.le
    have hγε : γ * η = α := div_mul_cancel₀ α hη_pos.ne'
    have hε2 : γ * (1 - η) + (1 - γ) = 1 - α := by
      linarith [show γ * (1 - η) + (1 - γ) = 1 - γ * η by ring]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_uniformConvexityModulus_le hconv hv₁ hv₂ ⟨hη_pos, hη_lt⟩ hnorm) hγ.1.le
    have h2 := mul_uniformConvexityModulus_le hconv hvη_mem hv₂ hγ hnorm_vη
    rw [show γ • vη + (1 - γ) • v₂ = vα by dsimp only [vη, vα]; rw [show
      γ • (η • v₁ + (1 - η) • v₂) + (1 - γ) • v₂ = (γ * η) • v₁ + (γ * (1 - η) + (1 - γ)) • v₂
        by module, hγε, hε2], show γ * (1 - γ) = α * (η - α) / η ^ 2 by
      dsimp only [γ]; field_simp [hη_pos.ne']] at h2
    rw [← mul_assoc, show γ * (η * (1 - η)) = α * (1 - η) by
      dsimp only [γ]; field_simp [hη_pos.ne']] at h1
    have hsplit : α * f v₁ + (1 - α) * f v₂ - f vα =
        γ * (η * f v₁ + (1 - η) * f v₂ - f vη) + (γ * f vη + (1 - γ) * f v₂ - f vα) := by
      linear_combination -f v₁ * hγε - f v₂ * hε2
    rw [div_lt_iff₀ (mul_pos hα.1 (by linarith [hα.2])), mul_comm _ (α * (1 - α))] at hgap
    have h2' := mul_lt_mul_of_pos_left (show α * (1 - η) * uniformConvexityModulus f D s +
      (α * (η - α) / η ^ 2) * uniformConvexityModulus f D (η * s) <
        α * (1 - α) * (uniformConvexityModulus f D s + δ) by linarith) (sq_pos_of_pos hη_pos)
    rw [mul_add, show η ^ 2 * ((α * (η - α) / η ^ 2) * uniformConvexityModulus f D (η * s)) =
      α * (η - α) * uniformConvexityModulus f D (η * s) by field_simp [hη_pos.ne']] at h2'
    have hdiv_step : uniformConvexityModulus f D (η * s) <
        η ^ 2 * uniformConvexityModulus f D s + η ^ 2 * (1 - α) / (η - α) * δ := by
      rw [show η ^ 2 * uniformConvexityModulus f D s + η ^ 2 * (1 - α) / (η - α) * δ =
          (α * (η - α) * (η ^ 2 * uniformConvexityModulus f D s) + η ^ 2 * (α * (1 - α) * δ)) /
            (α * (η - α)) by field_simp [hα.1.ne', (sub_pos.2 hα_lt).ne'],
        lt_div_iff₀' (mul_pos hα.1 (sub_pos.2 hα_lt))]; nlinarith
    have hsep : η ^ 2 * (1 - α) / (η - α) * δ ≤ ε / 2 := by
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one
        (by linarith [hα.1]) hη_half (by linarith [hα.2])) (sq_nonneg η)) hδ.le).trans_eq ?_
      dsimp only [δ]; rw [show η ^ 2 * (1 / (η - 1 / 2)) * (ε * (η - 1 / 2) / (2 * η ^ 2)) =
        (η ^ 2 / η ^ 2) * ((η - 1 / 2) / (η - 1 / 2)) * (ε / 2) by ring,
        div_self (pow_ne_zero 2 hη_pos.ne'), div_self hη_half.ne']; ring
    linarith

/-- Sub-quadratic scaling of the exact modulus of uniform convexity: for `f` convex on `D`,
`0 ≤ t` attained by some pair in `D`, and `β ∈ [0, 1]`,
`uniformConvexityModulus f D (β * t) ≤ β ^ 2 * uniformConvexityModulus f D t`. -/
theorem uniformConvexityModulus_smul_le {f : E → ℝ} {D : Set E} (hconv : ConvexOn ℝ D f)
    {t β : ℝ} (ht : 0 ≤ t) (hdom_t : ∃ x ∈ D, ∃ y ∈ D, t ≤ ‖x - y‖)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    uniformConvexityModulus f D (β * t) ≤ β ^ 2 * uniformConvexityModulus f D t := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hdom_t
  rcases hβ₀.eq_or_lt with rfl | hβ_pos
  · simp [uniformConvexityModulus_zero_of_convexOn hconv ⟨x₀, hx₀⟩]
  · rcases lt_or_ge (1 / 2 : ℝ) β with hgt | _
    · exact uniformConvexityModulus_smul_le_gt_half hconv ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ hgt hβ₁
    · have h0 : Tendsto (fun n : ℕ ↦ β ^ ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (β ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hβ_pos.ne').tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.rpow_zero] at h0
      obtain ⟨N, hN⟩ := (h0.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
      let k : ℕ := N + 1; let η : ℝ := β ^ (1 / (k : ℝ))
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hη_gt : 1 / 2 < η := by simpa [k, η] using hN
      have hη_le : η ≤ 1 := Real.rpow_le_one hβ_pos.le hβ₁ (div_nonneg zero_le_one hk_pos.le)
      have hη_pow : η ^ k = β := by
        dsimp only [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le,
          one_div_mul_cancel hk_pos.ne', Real.rpow_one]
      have hind : ∀ m : ℕ, uniformConvexityModulus f D (η ^ m * t) ≤
          (η ^ m) ^ 2 * uniformConvexityModulus f D t := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [show η ^ (m + 1) * t = η * (η ^ m * t) by ring]
          exact (uniformConvexityModulus_smul_le_gt_half hconv ⟨x₀, hx₀, y₀, hy₀,
            (mul_le_of_le_one_left ht (pow_le_one₀ (by linarith) hη_le)).trans hxy₀⟩ hη_gt
            hη_le).trans ((mul_le_mul_of_nonneg_left ihm (sq_nonneg η)).trans_eq (by ring))
      simpa [hη_pow] using hind k

private lemma mem_globalCurvatureSet_le_of_grad_osc {f : E → ℝ} {g : E → StrongDual ℝ E}
    {D : Set E} (hD_conv : Convex ℝ D) (hf' : ∀ x ∈ D, HasFDerivWithinAt f (g x) D x)
    {M t d : ℝ} (hM : 0 ≤ M) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ t → ‖g x - g y‖ ≤ M)
    (hd : d ∈ globalCurvatureSet f D t) : d ≤ 2 * M * t := by
  rcases hd with ⟨x, hx, y, hy, α, hα, hxy, rfl⟩
  have hprod : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.2 hα.2)
  set z : E := α • x + (1 - α) • y
  have hz : z ∈ D := hD_conv hx hy hα.1.le (sub_nonneg.2 hα.2.le) (by ring)
  have hseg : ∀ u ∈ D, ‖u - z‖ ≤ t → |f u - f z - g z (u - z)| ≤ M * ‖u - z‖ := fun u hu huz ↦
    (Real.norm_eq_abs _).symm.trans_le <| Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (s := D ∩ closedBall z t) (f := f) (f' := g) (φ := g z) (C := M)
      (fun w hw ↦ (hf' w hw.1).mono inter_subset_left)
      (fun w hw ↦ hosc w hw.1 z hz (mem_closedBall_iff_norm.mp hw.2))
      (hD_conv.inter (convex_closedBall z t))
      ⟨hz, mem_closedBall_self ((norm_nonneg (u - z)).trans huz)⟩
      ⟨hu, mem_closedBall_iff_norm.mpr huz⟩
  have hnx : ‖x - z‖ = (1 - α) * ‖x - y‖ := by
    rw [show x - z = (1 - α) • (x - y) by dsimp only [z]; module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 hα.2.le)]
  have hny : ‖y - z‖ = α * ‖x - y‖ := by
    rw [show y - z = (-α) • (x - y) by dsimp only [z]; module, norm_smul, norm_neg,
      Real.norm_of_nonneg hα.1.le]
  have h1 := hseg x hx (hnx ▸ (mul_le_of_le_one_left (norm_nonneg _)
    (by linarith [hα.1])).trans hxy)
  have h2 := hseg y hy (hny ▸ (mul_le_of_le_one_left (norm_nonneg _) hα.2.le).trans hxy)
  rw [hnx] at h1; rw [hny] at h2
  have hlin0 : α * g z (x - z) + (1 - α) * g z (y - z) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add,
      show α • (x - z) + (1 - α) • (y - z) = 0 by dsimp only [z]; module, map_zero]
  rw [div_le_iff₀ hprod, show α * f x + (1 - α) * f y - f z =
    α * (f x - f z - g z (x - z)) + (1 - α) * (f y - f z - g z (y - z)) by linarith]
  have habs := abs_add_le (α * (f x - f z - g z (x - z))) ((1 - α) * (f y - f z - g z (y - z)))
  simp only [abs_mul, abs_of_nonneg hα.1.le, abs_of_nonneg (sub_nonneg.2 hα.2.le)] at habs
  exact habs.trans <| (by nlinarith [mul_le_mul_of_nonneg_left h1 hα.1.le,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hα.2.le)] : _ ≤ 2 * M * ‖x - y‖ * (α * (1 - α)))
    |>.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxy (mul_nonneg zero_le_two hM)) hprod.le)

/-- If `f` has Fréchet derivative `g x` within convex `D` at every `x ∈ D` with `‖g x‖ ≤ G`, then
`globalCurvatureSet f D t` is bounded above and `globalCurvatureBound f D t ≤ 2 * G * t` (`t ≥ 0`).
-/
theorem globalCurvatureBound_le_of_norm_grad_le {f : E → ℝ} {g : E → StrongDual ℝ E} {D : Set E}
    (hD_conv : Convex ℝ D) (hf' : ∀ x ∈ D, HasFDerivWithinAt f (g x) D x)
    {G : ℝ} (hG : 0 ≤ G) (hgrad : ∀ x ∈ D, ‖g x‖ ≤ G) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (globalCurvatureSet f D t) ∧ globalCurvatureBound f D t ≤ 2 * G * t := by
  have hosc : ∀ x ∈ D, ∀ y ∈ D, ‖g x - g y‖ ≤ 2 * G := fun x hx y hy ↦
    (norm_sub_le (g x) (g y)).trans (by linarith [hgrad x hx, hgrad y hy])
  refine ⟨⟨2 * (2 * G) * t, fun _ hd ↦ mem_globalCurvatureSet_le_of_grad_osc hD_conv hf'
    (by positivity) (fun x hx y hy _ ↦ hosc x hx y hy) hd⟩, ?_⟩
  simpa only [add_zero, div_one, Real.rpow_one] using globalCurvatureBound_le_of_holderGrad hD_conv
    hf' (ν := 0) (L := 2 * G) le_rfl (by positivity)
    (fun x hx y hy ↦ by simpa using hosc x hx y hy) ht

/-- On a nonempty convex set `D`, if `f` has Fréchet derivative `g x` within `D` at every `x ∈ D`
with `‖g x‖ ≤ G` and `UniformContinuousOn g D`, then `HasGlobalCurvatureDom f D` holds. -/
theorem hasGlobalCurvatureDom_of_uniformContinuousOn_grad {f : E → ℝ} {g : E → StrongDual ℝ E}
    {D : Set E} (hD_conv : Convex ℝ D) (hD_ne : D.Nonempty)
    (hf' : ∀ x ∈ D, HasFDerivWithinAt f (g x) D x) {G : ℝ} (hG : 0 ≤ G)
    (hgrad : ∀ x ∈ D, ‖g x‖ ≤ G) (hunif : UniformContinuousOn g D) :
    HasGlobalCurvatureDom f D := by
  rw [hasGlobalCurvatureDom_iff]
  refine ⟨hD_conv, hD_ne, fun t ht ↦ (globalCurvatureBound_le_of_norm_grad_le hD_conv hf' hG hgrad
    (mem_curvatureDomain_iff.mp ht).1).1, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 4) (by linarith)
  refine ⟨δ, hδ, fun τ hτ_pos hτ_dist ↦ ?_⟩
  rw [mem_Ioi] at hτ_pos; rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hτ_dist
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (globalCurvatureBound_nonneg f D τ) hτ_pos.le), div_lt_iff₀ hτ_pos]
  have hμ : globalCurvatureBound f D τ ≤ 2 * (ε / 4) * τ := globalCurvatureBound_def f D τ ▸
    Real.sSup_le (fun d hd ↦ mem_globalCurvatureSet_le_of_grad_osc hD_conv hf' (by positivity)
      (fun x hx y hy hxy ↦ dist_eq_norm (g x) (g y) ▸
        (hosc x hx y hy (dist_eq_norm x y ▸ hxy.trans_lt hτ_dist)).le) hd) (by positivity)
  nlinarith
end ConvexityAndRegularity

section UniversalConsequences
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma two_mul_rpow_three_halves :
    (2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (5 / 2 : ℝ) := by
  rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]

private lemma rpow_three_halves_sq_div {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D) :
    (2 * (2 / u) ^ (3 / 2 : ℝ) * Real.sqrt D) ^ 2 = 32 * D / u ^ 3 := by
  have hp : ((2 / u) ^ (3 / 2 : ℝ)) ^ 2 = (2 / u) ^ 3 := by
    rw [← Real.rpow_natCast ((2 / u) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]; norm_num
  rw [show (2 * (2 / u) ^ (3 / 2 : ℝ) * Real.sqrt D) ^ 2 =
    4 * ((2 / u) ^ (3 / 2 : ℝ)) ^ 2 * (Real.sqrt D) ^ 2 by ring, hp, Real.sq_sqrt hD]; ring

private lemma u_mul_two_div_rpow_three_halves {u : ℝ} (hu : 0 < u) :
    u * (2 / u) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt u := by
  have hu_pow : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [Real.div_rpow zero_le_two hu.le, hu_pow]; field_simp [hu.ne', (Real.sqrt_pos.mpr hu).ne']

/-- Problem-class-free worst-case upper bound on the fast universal rate term for convex `f` with
`HasGlobalCurvatureDom f univ`, `D ≥ 0`, and `k ≥ 1`. -/
theorem ufgm_rate_le_worst_case {f : E → ℝ} (hdom : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) {D : ℝ} (hD : 0 ≤ D) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) *
        globalCurvatureBound f univ (2 * (2 / ((k : ℝ) + 1)) ^ (3 / 2 : ℝ) * Real.sqrt D) ≤
      ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt ((k : ℝ) + 1)) *
        globalCurvatureBound f univ (2 * Real.sqrt D) := by
  set u : ℝ := (k : ℝ) + 1; have hu_ge : 2 ≤ u := by linarith [Nat.one_le_cast (α := ℝ).mpr hk]
  have hu_pos : 0 < u := by linarith
  set β : ℝ := (2 / u) ^ (3 / 2 : ℝ)
  have hsmul := globalCurvatureBound_smul_le_of_convexOn hdom hconv (r := 2 * Real.sqrt D) (β := β)
    (mul_nonneg zero_le_two (Real.sqrt_eq_rpow D ▸ Real.rpow_nonneg hD (1 / 2)))
    (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_le_one (by positivity) ((div_le_one hu_pos).mpr hu_ge) (by norm_num))
  rw [show β * (2 * Real.sqrt D) = 2 * (2 / u) ^ (3 / 2 : ℝ) * Real.sqrt D by
    dsimp only [β]; ring] at hsmul
  exact (mul_le_mul_of_nonneg_left hsmul hu_pos.le).trans_eq (by
    rw [← mul_assoc]; dsimp only [β]; rw [u_mul_two_div_rpow_three_halves hu_pos])

/-- Upper bound on the fast universal rate term for functions with `(ν, Lν)`-Hölder continuous
gradients (`0 ≤ ν`, `0 ≤ Lν`, `0 ≤ D`, `k : ℕ`). -/
theorem ufgm_rate_le_holderGrad {f : E → ℝ} {g : E → StrongDual ℝ E}
    (hf' : ∀ x : E, HasFDerivAt f (g x) x) {ν Lν D : ℝ} (hν₀ : 0 ≤ ν) (hL : 0 ≤ Lν)
    (hhold : ∀ x y : E, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν) (hD : 0 ≤ D) (k : ℕ) :
    ((k : ℝ) + 1) *
        globalCurvatureBound f univ (2 * (2 / ((k : ℝ) + 1)) ^ (3 / 2 : ℝ) * Real.sqrt D) ≤
      (Lν / (1 + ν)) * ((2 : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt D) ^ (1 + ν) *
        (1 / ((k : ℝ) + 1)) ^ ((1 + 3 * ν) / 2) := by
  set u : ℝ := (k : ℝ) + 1; have hu_pos : 0 < u := by positivity
  have hsqrtD_nn : 0 ≤ Real.sqrt D := Real.sqrt_eq_rpow D ▸ Real.rpow_nonneg hD (1 / 2)
  set t : ℝ := 2 * (2 / u) ^ (3 / 2 : ℝ) * Real.sqrt D
  have hcurv := globalCurvatureBound_le_of_holderGrad convex_univ
    (fun x _ ↦ (hf' x).hasFDerivWithinAt) hν₀ hL (fun x _ y _ ↦ hhold x y) (t := t)
    (mul_nonneg (by positivity) hsqrtD_nn)
  have ht_pow : t ^ (1 + ν) = ((2 : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt D) ^ (1 + ν) *
      (1 / u) ^ ((3 / 2 : ℝ) * (1 + ν)) := by
    have ht_eq : t = ((2 : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt D) * (1 / u) ^ (3 / 2 : ℝ) := by
      dsimp only [t]
      rw [show (2 : ℝ) / u = 2 * (1 / u) by ring, Real.mul_rpow zero_le_two (by positivity)]
      linear_combination (Real.sqrt D * (1 / u) ^ (3 / 2 : ℝ)) * two_mul_rpow_three_halves
    rw [ht_eq, Real.mul_rpow (mul_nonneg (by positivity) hsqrtD_nn) (by positivity),
      ← Real.rpow_mul (by positivity)]
  have hu_pow : u * (1 / u) ^ ((3 / 2 : ℝ) * (1 + ν)) = (1 / u) ^ ((1 + 3 * ν) / 2) := by
    calc u * (1 / u) ^ ((3 / 2 : ℝ) * (1 + ν))
        = (1 / u) ^ (-1 : ℝ) * (1 / u) ^ ((3 / 2 : ℝ) * (1 + ν)) := by
          rw [Real.rpow_neg_one, one_div, inv_inv]
      _ = (1 / u) ^ (-1 + (3 / 2 : ℝ) * (1 + ν)) :=
          (Real.rpow_add (one_div_pos.mpr hu_pos) _ _).symm
      _ = (1 / u) ^ ((1 + 3 * ν) / 2) := by congr 1; ring
  exact (mul_le_mul_of_nonneg_left hcurv hu_pos.le).trans_eq (by rw [ht_pow, ← hu_pow]; ring)

/-- Dominance of the Universal Fast Gradient Method rate over the simple universal gradient rate
for convex `f` satisfying `HasGlobalCurvatureDom f univ`, `D ≥ 0`, and `k ≥ 1`. -/
theorem ufgm_rate_le_simple_rate {f : E → ℝ} (hdom : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) {D : ℝ} (hD : 0 ≤ D) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) *
        globalCurvatureBound f univ (2 * (2 / ((k : ℝ) + 1)) ^ (3 / 2 : ℝ) * Real.sqrt D) ≤
      2 * globalCurvatureBound f univ (2 * Real.sqrt (2 * D / ((k : ℝ) + 1))) := by
  set u : ℝ := (k : ℝ) + 1; have hu_ge : 2 ≤ u := by linarith [Nat.one_le_cast (α := ℝ).mpr hk]
  have hu_pos : 0 < u := by linarith
  set r : ℝ := 2 * Real.sqrt (2 * D / u)
  have hsmul := globalCurvatureBound_smul_le_of_convexOn hdom hconv (r := r) (β := 2 / u)
    (mul_nonneg zero_le_two (Real.sqrt_eq_rpow (2 * D / u) ▸
      Real.rpow_nonneg (div_nonneg (mul_nonneg zero_le_two hD) hu_pos.le) (1 / 2)))
    (by positivity) ((div_le_one hu_pos).mpr hu_ge)
  rw [show (2 / u) * r = 2 * (2 / u) ^ (3 / 2 : ℝ) * Real.sqrt D by
    have hpow : (2 / u) * (2 / u) ^ (1 / 2 : ℝ) = (2 / u) ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (div_pos zero_lt_two hu_pos),
        Real.rpow_one]
    dsimp only [r]; rw [show 2 * D / u = (2 / u) * D by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow]; linear_combination (2 * Real.sqrt D) * hpow] at hsmul
  exact (mul_le_mul_of_nonneg_left hsmul hu_pos.le).trans_eq (by field_simp [hu_pos.ne'])

/-- Explicit `C^{1,1}` comparison between the Universal Fast Gradient Method rate
(`≤ 16 * L₁ * D / (k + 1) ^ 2`) and the simple universal gradient rate (`≤ 8 * L₁ * D / (k + 1)`).
-/
theorem ufgm_and_simple_rate_lipschitzGrad {f : E → ℝ} {g : E → StrongDual ℝ E}
    (hf' : ∀ x : E, HasFDerivAt f (g x) x) {L₁ D : ℝ} (hL₁ : 0 ≤ L₁)
    (hhold : ∀ x y : E, ‖g x - g y‖ ≤ L₁ * ‖x - y‖) (hD : 0 ≤ D) (k : ℕ) :
    ((k : ℝ) + 1) *
        globalCurvatureBound f univ (2 * (2 / ((k : ℝ) + 1)) ^ (3 / 2 : ℝ) * Real.sqrt D) ≤
      16 * L₁ * D / ((k : ℝ) + 1) ^ 2 ∧
    2 * globalCurvatureBound f univ (2 * Real.sqrt (2 * D / ((k : ℝ) + 1))) ≤
      8 * L₁ * D / ((k : ℝ) + 1) := by
  set u : ℝ := (k : ℝ) + 1; have hu_pos : 0 < u := by positivity
  have hquad : ∀ t : ℝ, 0 ≤ t → globalCurvatureBound f univ t ≤ (L₁ / 2) * t ^ 2 := fun t ht ↦ by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using
      globalCurvatureBound_le_of_holderGrad convex_univ (fun x _ ↦ (hf' x).hasFDerivWithinAt)
        zero_le_one hL₁ (fun x _ y _ ↦ by simpa only [Real.rpow_one] using hhold x y) ht
  refine ⟨(mul_le_mul_of_nonneg_left (hquad _ (by positivity)) hu_pos.le).trans_eq (by
      rw [rpow_three_halves_sq_div hu_pos hD]; field_simp [hu_pos.ne']; ring),
    (mul_le_mul_of_nonneg_left (hquad _ (by positivity)) zero_le_two).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)⟩

/-- Explicit `C^{1,0}` comparison between the Universal Fast Gradient Method rate and the simple
universal gradient rate: both are at most `2 ^ (5 / 2) * L₀ * √D / √(k + 1)`. -/
theorem ufgm_and_simple_rate_boundedGradOsc {f : E → ℝ} {g : E → StrongDual ℝ E}
    (hf' : ∀ x : E, HasFDerivAt f (g x) x) {L₀ D : ℝ} (hL₀ : 0 ≤ L₀)
    (hhold : ∀ x y : E, ‖g x - g y‖ ≤ L₀) (hD : 0 ≤ D) (k : ℕ) :
    ((k : ℝ) + 1) *
        globalCurvatureBound f univ (2 * (2 / ((k : ℝ) + 1)) ^ (3 / 2 : ℝ) * Real.sqrt D) ≤
      (2 : ℝ) ^ (5 / 2 : ℝ) * L₀ * Real.sqrt D / Real.sqrt ((k : ℝ) + 1) ∧
    2 * globalCurvatureBound f univ (2 * Real.sqrt (2 * D / ((k : ℝ) + 1))) ≤
      (2 : ℝ) ^ (5 / 2 : ℝ) * L₀ * Real.sqrt D / Real.sqrt ((k : ℝ) + 1) := by
  set u : ℝ := (k : ℝ) + 1; have hu_pos : 0 < u := by positivity
  refine ⟨(ufgm_rate_le_holderGrad hf' (ν := 0) le_rfl hL₀
      (fun x y ↦ by simpa using hhold x y) hD k).trans_eq (by
    rw [add_zero, div_one, Real.rpow_one, show (1 + 3 * (0 : ℝ)) / 2 = 1 / 2 by norm_num,
      Real.div_rpow zero_le_one hu_pos.le, Real.one_rpow, ← Real.sqrt_eq_rpow]; ring), ?_⟩
  set t₂ : ℝ := 2 * Real.sqrt (2 * D / u)
  have hlin : globalCurvatureBound f univ t₂ ≤ L₀ * t₂ := by
    simpa only [add_zero, div_one, Real.rpow_one] using globalCurvatureBound_le_of_holderGrad
      convex_univ (fun x _ ↦ (hf' x).hasFDerivWithinAt) le_rfl hL₀
      (fun x _ y _ ↦ by simpa using hhold x y) (t := t₂) (by positivity)
  have h4 : (4 : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ (5 / 2 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.sqrt_eq_rpow,
      ← Real.rpow_add zero_lt_two]; norm_num
  exact (mul_le_mul_of_nonneg_left hlin zero_le_two).trans_eq (by
    dsimp only [t₂]; rw [Real.sqrt_div (mul_nonneg zero_le_two hD), Real.sqrt_mul zero_le_two,
      ← h4]; ring)

private lemma add_holderGrad_direct_cond {f₀ f₁ : E → ℝ} {g₀ g₁ : E → StrongDual ℝ E}
    (hf₀ : ∀ x : E, HasFDerivAt f₀ (g₀ x) x) (hf₁ : ∀ x : E, HasFDerivAt f₁ (g₁ x) x)
    {L₀ L₁ ε D : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD_nn : 0 ≤ D)
    (hhold₀ : ∀ x y : E, ‖g₀ x - g₀ y‖ ≤ L₀) (hhold₁ : ∀ x y : E, ‖g₁ x - g₁ y‖ ≤ L₁ * ‖x - y‖)
    {k : ℕ} (hk : 1 ≤ k) (hSuff : 4 * L₀ * Real.sqrt (D / (k : ℝ)) + 4 * L₁ * D / (k : ℝ) ≤ ε) :
    2 * globalCurvatureBound (f₀ + f₁) univ (2 * Real.sqrt (D / (k : ℝ))) ≤ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk; set r : ℝ := 2 * Real.sqrt (D / (k : ℝ))
  exact ((mul_le_mul_of_nonneg_left (globalCurvatureBound_add_le_linear_add_quad hf₀ hf₁ hL₀ hL₁
    hhold₀ hhold₁ (r := r) (by positivity)) zero_le_two).trans_eq (by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt (div_nonneg hD_nn hk_pos.le)]; ring)).trans hSuff

section CompositeEndToEnd
variable [FiniteDimensional ℝ E] {Q : Set E} {d Ψ : E → ℝ} {ε D : ℝ} {x₀ xStar : E}
variable (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
variable (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
variable (hΨ_lsc : LowerSemicontinuousOn Ψ Q)
include hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc

private lemma ufgm_sub_le_of_bound {f : E → ℝ} {L₀ : ℝ} {k : ℕ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q)
    (hD : bregmanDivergence d xStar x₀ ≤ D) (hRate : ((k : ℝ) + 1) *
      globalCurvatureBound f univ (2 * (2 / ((k : ℝ) + 1)) ^ (3 / 2 : ℝ) * Real.sqrt D) ≤ ε) :
    f (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) -
      (f xStar + Ψ xStar) ≤ ε :=
  ufgm_sub_le_of_rate_le hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hL₀ hε hL₀_le hx₀
    hxStar k ((mul_le_mul_of_nonneg_left (hdom.mono (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hD) (by positivity))) (by positivity)).trans hRate)

/-- End-to-end Universal Fast Gradient Method convergence under the problem-class-free worst-case
rate condition `(2 ^ (3 / 2) / √(k + 1)) * globalCurvatureBound f univ (2 * √D) ≤ ε` (`k ≥ 1`). -/
theorem ufgm_sub_le_of_worst_case {f : E → ℝ} {L₀ : ℝ} (hdom : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q)
    (hD : bregmanDivergence d xStar x₀ ≤ D) {k : ℕ} (hk : 1 ≤ k)
    (hWorst : ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt ((k : ℝ) + 1)) *
      globalCurvatureBound f univ (2 * Real.sqrt D) ≤ ε) :
    f (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) -
      (f xStar + Ψ xStar) ≤ ε :=
  ufgm_sub_le_of_bound hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hL₀ hε hL₀_le hx₀ hxStar
    hD ((ufgm_rate_le_worst_case hdom hconv
      ((bregmanDivergence_nonneg_of_strongConvex hd_sc hx₀ hxStar (hd_diff x₀ hx₀)).trans hD)
      hk).trans hWorst)

/-- End-to-end `ε`-optimality of the Universal Fast Gradient Method for convex functions with
`(ν, Lν)`-Hölder continuous gradients (`0 ≤ ν`) satisfying `HasGlobalCurvatureDom f univ`. -/
theorem ufgm_sub_le_of_holderGrad_suff {f : E → ℝ} {g : E → StrongDual ℝ E} {ν Lν L₀ : ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hf' : ∀ x : E, HasFDerivAt f (g x) x) (hν₀ : 0 ≤ ν) (hL : 0 ≤ Lν)
    (hhold : ∀ x y : E, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q)
    (hD : bregmanDivergence d xStar x₀ ≤ D) (k : ℕ)
    (hSuff : (Lν / (1 + ν)) * ((2 : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt D) ^ (1 + ν) *
      (1 / ((k : ℝ) + 1)) ^ ((1 + 3 * ν) / 2) ≤ ε) :
    f (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) -
      (f xStar + Ψ xStar) ≤ ε :=
  ufgm_sub_le_of_bound hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hL₀ hε hL₀_le hx₀ hxStar
    hD ((ufgm_rate_le_holderGrad hf' hν₀ hL hhold
      ((bregmanDivergence_nonneg_of_strongConvex hd_sc hx₀ hxStar (hd_diff x₀ hx₀)).trans hD)
      k).trans hSuff)

/-- End-to-end `ε`-optimality of the Universal Fast Gradient Method for convex functions with
`(ν, Lν)`-Hölder continuous gradients when `0 < ν`, deriving `HasGlobalCurvatureDom f univ`. -/
theorem ufgm_sub_le_of_pos_holderGrad_suff {f : E → ℝ} {g : E → StrongDual ℝ E} {ν Lν L₀ : ℝ}
    (hconv : ConvexOn ℝ univ f) (hf' : ∀ x : E, HasFDerivAt f (g x) x) (hν : 0 < ν) (hL : 0 ≤ Lν)
    (hhold : ∀ x y : E, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q)
    (hD : bregmanDivergence d xStar x₀ ≤ D) (k : ℕ)
    (hSuff : (Lν / (1 + ν)) * ((2 : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt D) ^ (1 + ν) *
      (1 / ((k : ℝ) + 1)) ^ ((1 + 3 * ν) / 2) ≤ ε) :
    f (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) -
      (f xStar + Ψ xStar) ≤ ε :=
  ufgm_sub_le_of_holderGrad_suff hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc
    (hasGlobalCurvatureDom_of_holderGrad convex_univ univ_nonempty
      (fun x _ ↦ (hf' x).hasFDerivWithinAt) hν.le hL (fun x _ y _ ↦ hhold x y) (Or.inl hν))
    hconv hf' hν.le hL hhold hL₀ hε hL₀_le hx₀ hxStar hD k hSuff

section AddHolderSum
variable {f₀ f₁ : E → ℝ} {g₀ g₁ : E → StrongDual ℝ E} {L₀ L₁ LInit : ℝ}
variable (hdom : HasGlobalCurvatureDom (f₀ + f₁) univ) (hconv : ConvexOn ℝ univ (f₀ + f₁))
variable (hf₀ : ∀ x : E, HasFDerivAt f₀ (g₀ x) x) (hf₁ : ∀ x : E, HasFDerivAt f₁ (g₁ x) x)
variable (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hhold₀ : ∀ x y : E, ‖g₀ x - g₀ y‖ ≤ L₀)
variable (hhold₁ : ∀ x y : E, ‖g₁ x - g₁ y‖ ≤ L₁ * ‖x - y‖)
include hdom hconv hf₀ hf₁ hL₀ hL₁ hhold₀ hhold₁

/-- Direct Universal Primal Gradient Method complexity bound for additive sums `f₀ + f₁`. -/
theorem pgm_direct_complexity_of_add_holderGrad (hε : 0 < ε) (hLInit : 0 < LInit)
    (hLInit_le : LInit ≤ curvatureScaleBound (f₀ + f₁) ε) (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q)
    (hD : bregmanDivergence d xStar x₀ ≤ D) {k : ℕ} (hk : 1 ≤ k)
    (hSuff : 4 * L₀ * Real.sqrt (D / (k : ℝ)) + 4 * L₁ * D / (k : ℝ) ≤ ε) :
    pgmAvgObj Q (f₀ + f₁) d Ψ ε x₀ LInit (k - 1) - ((f₀ + f₁) xStar + Ψ xStar) ≤ ε :=
  pgm_direct_complexity hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hLInit hLInit_le hx₀
    hxStar hD hk (add_holderGrad_direct_cond hf₀ hf₁ hL₀ hL₁
      ((bregmanDivergence_nonneg_of_strongConvex hd_sc hx₀ hxStar (hd_diff x₀ hx₀)).trans hD)
      hhold₀ hhold₁ hk hSuff)

/-- Direct Universal Dual Gradient Method complexity bound for additive sums `f₀ + f₁`. -/
theorem dgm_direct_complexity_of_add_holderGrad (hε : 0 < ε) (hLInit : 0 < LInit)
    (hLInit_le : LInit ≤ curvatureScaleBound (f₀ + f₁) ε) (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q)
    (hD : bregmanDivergence d xStar x₀ ≤ D) {k : ℕ} (hk : 1 ≤ k)
    (hSuff : 4 * L₀ * Real.sqrt (D / (k : ℝ)) + 4 * L₁ * D / (k : ℝ) ≤ ε) :
    dgmAvgObj Q (f₀ + f₁) d Ψ ε x₀ LInit (k - 1) - ((f₀ + f₁) xStar + Ψ xStar) ≤ ε :=
  dgm_direct_complexity hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hε hLInit hLInit_le hx₀
    hxStar hD hk (add_holderGrad_direct_cond hf₀ hf₁ hL₀ hL₁
      ((bregmanDivergence_nonneg_of_strongConvex hd_sc hx₀ hxStar (hd_diff x₀ hx₀)).trans hD)
      hhold₀ hhold₁ hk hSuff)

/-- Direct Universal Fast Gradient Method complexity bound for additive sums `f₀ + f₁`. -/
theorem ufgm_sub_le_of_add_holderGrad (hLInit : 0 < LInit) (hε : 0 < ε)
    (hLInit_le : LInit ≤ 2 * curvatureScaleBound (f₀ + f₁) ε) (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q)
    (hD : bregmanDivergence d xStar x₀ ≤ D) (k : ℕ)
    (hSuff : (2 : ℝ) ^ (5 / 2 : ℝ) * L₀ * Real.sqrt D / Real.sqrt ((k : ℝ) + 1) +
      16 * L₁ * D / ((k : ℝ) + 1) ^ 2 ≤ ε) :
    (f₀ + f₁) (ufgmY Q (f₀ + f₁) d Ψ ε x₀ LInit (k + 1)) +
      Ψ (ufgmY Q (f₀ + f₁) d Ψ ε x₀ LInit (k + 1)) - ((f₀ + f₁) xStar + Ψ xStar) ≤ ε := by
  have hD_nn : 0 ≤ D :=
    (bregmanDivergence_nonneg_of_strongConvex hd_sc hx₀ hxStar (hd_diff x₀ hx₀)).trans hD
  set u : ℝ := (k : ℝ) + 1; have hu_pos : 0 < u := by positivity
  set t : ℝ := 2 * (2 / u) ^ (3 / 2 : ℝ) * Real.sqrt D
  have hsum := globalCurvatureBound_add_le_linear_add_quad hf₀ hf₁ hL₀ hL₁ hhold₀ hhold₁
    (r := t) (mul_nonneg (by positivity) (Real.sqrt_nonneg D))
  have ht_lin : u * (L₀ * t) = (2 : ℝ) ^ (5 / 2 : ℝ) * L₀ * Real.sqrt D / Real.sqrt u := by
    have h2u : (2 : ℝ) * (u * (2 / u) ^ (3 / 2 : ℝ)) = (2 : ℝ) ^ (5 / 2 : ℝ) / Real.sqrt u := by
      rw [u_mul_two_div_rpow_three_halves hu_pos, ← mul_div_assoc, two_mul_rpow_three_halves]
    dsimp only [t]; linear_combination L₀ * Real.sqrt D * h2u
  have ht_quad : u * ((1 / 2 : ℝ) * L₁ * t ^ 2) = 16 * L₁ * D / u ^ 2 := by
    rw [rpow_three_halves_sq_div hu_pos hD_nn]; field_simp [hu_pos.ne']; ring
  exact ufgm_sub_le_of_bound hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hLInit hε hLInit_le
    hx₀ hxStar hD (by linarith [mul_le_mul_of_nonneg_left hsum hu_pos.le])
end AddHolderSum
end CompositeEndToEnd
end UniversalConsequences

section CompositeWitness2D
/-- Joint 2D constrained composite witness on `E = EuclideanSpace ℝ (Fin 2)` with bounded closed
convex constraint `Q = Metric.closedBall 0 2`, smooth quadratic `f z = d z = (1 / 2) * ‖z‖ ^ 2`,
nonsmooth regularizer `Ψ z = ‖z‖`, `x₀ = EuclideanSpace.single 0 1`, `xStar = 0`, `ε = 1`, and
`L₀ = 1 / 2`, simultaneously instantiating `pgm_convergence`, `dgm_convergence`, `th_RateUFGM`,
and `ggm_terminates` (at `N = 2`). -/
theorem exists_constrained_2d_composite_witness (k : ℕ) :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    pgmAvgObj Q f f Ψ 1 x₀ (1 / 2) k - (f 0 + Ψ 0) ≤ 1 / 2 + 1 / ((k : ℝ) + 1) ∧
    dgmAvgObj Q f f Ψ 1 x₀ (1 / 2) k - (f 0 + Ψ 0) ≤ 1 / 2 + 1 / ((k : ℝ) + 1) ∧
    (2 ≤ k → f (ufgmY Q f f Ψ 1 x₀ (1 / 2) (k + 1)) + Ψ (ufgmY Q f f Ψ 1 x₀ (1 / 2) (k + 1)) -
        (f 0 + Ψ 0) ≤ 1) ∧
    ∃ kBar ≤ (2 : ℕ), ggmStoppedAt Q f (fun z ↦ innerSL ℝ z) 2 x₀ (1 / 2) kBar ∧
      ‖ggmCandDual Q f (fun z ↦ innerSL ℝ z) 2 x₀ (1 / 2) kBar‖ ≤ 2 ∧
      ggmCandPoint Q f (fun z ↦ innerSL ℝ z) 2 x₀ (1 / 2) kBar ∈ Q := by
  intro Q f Ψ x₀
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀_mem : x₀ ∈ Q := by rw [mem_closedBall_zero_iff, hx₀_norm]; norm_num
  have hxStar_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q := mem_closedBall_self (by norm_num)
  have hQ_conv : Convex ℝ Q := convex_closedBall 0 2
  have hd_sc : StrongConvexOn Q 1 f := strongConvexOn_half_norm_sq hQ_conv
  have hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ f z := fun z _ ↦
    (hasFDerivAt_half_norm_sq z).differentiableAt
  have hΨ_conv : ConvexOn ℝ Q Ψ := convexOn_univ_norm.subset (subset_univ Q) hQ_conv
  have hΨ_lsc : LowerSemicontinuousOn Ψ Q := continuous_norm.continuousOn.lowerSemicontinuousOn
  have hdom : HasGlobalCurvatureDom f univ := hasGlobalCurvatureDom_half_norm_sq
  have hconv : ConvexOn ℝ univ f :=
    strongConvexOn_zero.mp ((strongConvexOn_half_norm_sq convex_univ).mono zero_le_one)
  have hpos1 : 0 < globalCurvatureBound f univ 1 := by
    dsimp only [f]; rw [globalCurvatureBound_half_norm_sq zero_le_one]; norm_num
  have hγ : curvatureScaleBound f 1 = 1 := by
    rw [curvatureScaleBound_def, complexityGauge_eq hdom hconv ⟨1, hpos1⟩ zero_le_one
      (by dsimp only [f]; rw [globalCurvatureBound_half_norm_sq zero_le_one]; norm_num)]; norm_num
  have hbreg : bregmanDivergence f 0 x₀ = 1 / 2 := by
    dsimp only [f]; rw [bregmanDivergence_half_norm_sq, zero_sub, norm_neg, hx₀_norm]; norm_num
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hpgm := pgm_convergence isClosed_closedBall hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv
    zero_lt_one hhalf (by rw [hγ]; norm_num) hx₀_mem hxStar_mem k
  have hdgm := dgm_convergence isClosed_closedBall hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv
    zero_lt_one hhalf (by rw [hγ]; norm_num) hx₀_mem hxStar_mem k
  have hsimp : (2 : ℝ) / ((k : ℝ) + 1) * 1 * (1 / 2) = 1 / ((k : ℝ) + 1) := by ring
  rw [hγ, hbreg, hsimp] at hpgm hdgm
  have hufgm : 2 ≤ k → f (ufgmY Q f f Ψ 1 x₀ (1 / 2) (k + 1)) +
      Ψ (ufgmY Q f f Ψ 1 x₀ (1 / 2) (k + 1)) - (f 0 + Ψ 0) ≤ 1 := fun hk ↦ by
    refine (((th_RateUFGM isClosed_closedBall hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hhalf
      zero_lt_one (by rw [hγ]; norm_num) hx₀_mem hxStar_mem k).2) ?_).2
    rw [hbreg]; dsimp only [f]; rw [globalCurvatureBound_half_norm_sq (by positivity)]
    set u : ℝ := (k : ℝ) + 1
    have hu_ge : 3 ≤ u := by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
    have hu_pos : 0 < u := by linarith
    rw [show u * ((1 / 2 : ℝ) * (2 * (2 / u) ^ (3 / 2 : ℝ) * Real.sqrt (1 / 2)) ^ 2) = 8 / u ^ 2
      by rw [rpow_three_halves_sq_div hu_pos (by norm_num)]; field_simp [hu_pos.ne']; ring,
      div_le_one (sq_pos_of_pos hu_pos)]; nlinarith
  have hfx₀ : f x₀ - 0 = 1 / 2 := by dsimp only [f]; rw [hx₀_norm]; norm_num
  have hmem1 := mem_curvatureDomain_univ_of_pos hpos1 zero_le_one
  have hscale_int : integralCurvatureScaleBound f univ (f x₀ - 0) = 1 := by
    rw [hfx₀, integralCurvatureScaleBound_def, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
      integralComplexityGauge_eq hdom ⟨1, hmem1, hpos1⟩ hmem1
        (by dsimp only [f]; rw [globalCurvatureIntegral_half_norm_sq zero_le_one]; norm_num)]
    norm_num
  obtain ⟨kBar, hkBar, hst, _, hdual, hmem⟩ := ggm_terminates hdom
    (fun z _ ↦ (hasFDerivAt_half_norm_sq z).hasFDerivWithinAt) isClosed_closedBall hQ_conv
    (subset_univ Q) hx₀_mem (fStar := 0) (fun z _ ↦ by dsimp only [f]; positivity) hhalf
    zero_lt_two le_rfl (by rw [hscale_int]; norm_num)
    (mem_curvatureDomain_univ_of_pos hpos1 (by positivity)) (by
      rw [hfx₀]; dsimp only [f]; rw [globalCurvatureIntegral_half_norm_sq (by positivity), mul_pow,
        ← Real.rpow_natCast ((2 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two,
        show (5 / 2 : ℝ) * (2 : ℕ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      push_cast; norm_num)
  exact ⟨hpgm, hdgm, hufgm, kBar, hkBar, hst, hdual, hmem⟩
end CompositeWitness2D
end Papers.arxiv_2509_20902
end
end
