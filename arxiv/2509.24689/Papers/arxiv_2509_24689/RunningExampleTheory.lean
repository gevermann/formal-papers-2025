module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "$\mathcal{KL}$ and Lyapunov
   Approaches for Discrete-time Peak Computation Problems", arXiv:2509.24689,
   https://arxiv.org/abs/2509.24689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24689.Defs
public import Papers.arxiv_2509_24689.KLApproach
public import Papers.arxiv_2509_24689.LyapunovApproach
public import Papers.arxiv_2509_24689.SequenceMaximizationAlgo

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Running Example Theory: Dynamics, Stability, $\mathcal{KL}$, and Lyapunov (`arXiv:2509.24689`)

Formalization of the planar nonlinear running example theory from Assalé Adjé (`arXiv:2509.24689`):
1. **Planar dynamics & stability (Section 2.3)**: `\label{runndyn}`, `runningH_norm_sq`,
`closedBall_sqrt_mem_stableSets`,
   `runningOmega_holdsMainAssum`.
2. **Coordinate positivity (Appendix Lemma)**:
   `runningH_pos_both_coords`, `runningOmega_positivity`.
3. **$\mathcal{KL}$ certificate (Section 4.2.1)**:
   `\label{klthrunn}`, `running_kl_pair_useful`.
4. **Local Lyapunov & ratio (Section 5.1 Examples 1–2, Sections 5.3.1–5.3.2)**:
   `\label{ex:lyapratio}`, `\label{comparekllyap}`.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_24689

/-! ## 1. Planar Norms, Continuity, and Auxiliary Functions (Section 2.3) -/

section PlanarBasics

private lemma norm_sq_le_of_mem_closedBall_sqrt {r : ℝ} (hr0 : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)) :
    ‖x‖ ^ 2 ≤ r := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  calc ‖x‖ ^ 2 ≤ (Real.sqrt r) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg r)).mpr hx
    _ = r := Real.sq_sqrt hr0

/-- Norm-square formula for `vec2 a b : EuclideanSpace ℝ (Fin 2)`. -/
theorem vec2_norm_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, vec2_zero_apply, vec2_one_apply]

private lemma norm_vec2_nonneg_zero {a : ℝ} (ha : 0 ≤ a) : ‖vec2 a 0‖ = a := by
  rw [← Real.sqrt_sq (norm_nonneg _), vec2_norm_sq, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq ha]

private lemma vec2_sqrt_mem_closedBall (r : ℝ) :
    vec2 (Real.sqrt r) 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r) := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_vec2_nonneg_zero (Real.sqrt_nonneg r)]

private lemma vec2_sqrt_ne_zero {r : ℝ} (hr0 : 0 < r) : vec2 (Real.sqrt r) 0 ≠ 0 := by
  intro h0
  have hnorm : ‖vec2 (Real.sqrt r) 0‖ = Real.sqrt r :=
    norm_vec2_nonneg_zero (Real.sqrt_nonneg r)
  rw [h0, norm_zero] at hnorm
  exact (Real.sqrt_pos.mpr hr0).ne' hnorm.symm

private lemma nonempty_exists_ne_zero {X : Set (EuclideanSpace ℝ (Fin 2))} (hX_ne : X.Nonempty)
    (hX_ne0 : X ≠ {0}) : ∃ x ∈ X, x ≠ 0 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hx₀0 : x₀ = 0 := hnone x₀ hx₀
  rw [hx₀0] at hx₀
  exact hX_ne0 (Set.Subset.antisymm (fun x hx ↦ hnone x hx) (Set.singleton_subset_iff.mpr hx₀))

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Absolute value of `coordProj1 x` is bounded by `‖x‖`. -/
theorem abs_coordProj1_le_norm (x : EuclideanSpace ℝ (Fin 2)) : |coordProj1 x| ≤ ‖x‖ := by
  rw [coordProj1_apply]
  have hsq : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_fin2, sq_abs]; linarith [sq_nonneg (x 1)]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

/-- Absolute value of `coordProj2 x` is bounded by `‖x‖`. -/
theorem abs_coordProj2_le_norm (x : EuclideanSpace ℝ (Fin 2)) : |coordProj2 x| ≤ ‖x‖ := by
  rw [coordProj2_apply]
  have hsq : |x 1| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_fin2, sq_abs]; linarith [sq_nonneg (x 0)]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

/-- First coordinate bound `coordProj1 x ≤ ‖x‖`. -/
theorem coordProj1_le_norm (x : EuclideanSpace ℝ (Fin 2)) : coordProj1 x ≤ ‖x‖ :=
  (le_abs_self _).trans (abs_coordProj1_le_norm x)

/-- Second coordinate bound `coordProj2 x ≤ ‖x‖`. -/
theorem coordProj2_le_norm (x : EuclideanSpace ℝ (Fin 2)) : coordProj2 x ≤ ‖x‖ :=
  (le_abs_self _).trans (abs_coordProj2_le_norm x)

/-- Continuity of `coordProj1` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_coordProj1 : Continuous coordProj1 := by
  rw [show coordProj1 = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 from funext coordProj1_apply]
  exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0

/-- Continuity of `coordProj2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_coordProj2 : Continuous coordProj2 := by
  rw [show coordProj2 = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 from funext coordProj2_apply]
  exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1

/-- Continuity of `vec2` as a function `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_vec2 : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) = fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2] from
    funext fun p ↦ by ext i; rw [vec2_def]]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> [simpa using continuous_fst; simpa using continuous_snd]

/-- Continuity of the planar nonlinear dynamics `runningH`. -/
theorem continuous_runningH : Continuous runningH := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  rw [show runningH = fun x : EuclideanSpace ℝ (Fin 2) ↦
      vec2 (((‖x‖ ^ 2 - 1) * x 0 - x 1) / 8) ((x 0 + (‖x‖ ^ 2 - 1) * x 1) / 8) from
    funext runningH_def]
  refine continuous_vec2.comp (Continuous.prodMk ?_ ?_)
  · exact ((((continuous_norm.pow 2).sub continuous_const).mul h0).sub h1).div_const 8
  · exact (h0.add (((continuous_norm.pow 2).sub continuous_const).mul h1)).div_const 8

/-- The origin is a fixed point of `runningH`: `runningH 0 = 0`. -/
@[simp]
theorem runningH_zero : runningH 0 = 0 := by
  ext i
  fin_cases i <;> simp [runningH_zero_apply, runningH_one_apply]

/-- Fundamental norm-square transition law `\label{runndyn}`:
`‖runningH x‖ ^ 2 = runningAuxF (‖x‖ ^ 2)`. -/
theorem runningH_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖runningH x‖ ^ 2 = runningAuxF (‖x‖ ^ 2) := by
  rw [norm_sq_fin2, runningH_zero_apply, runningH_one_apply, runningAuxF_apply, norm_sq_fin2]
  ring

/-- Nonnegativity of `runningAuxF` on `ℝ₊`. -/
theorem runningAuxF_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ runningAuxF s := by
  rw [runningAuxF_apply]; positivity

/-- Strict positivity of `runningAuxF` on `(0, ∞)`. -/
theorem runningAuxF_pos {s : ℝ} (hs : 0 < s) : 0 < runningAuxF s := by
  rw [runningAuxF_apply]; positivity

/-- Value at zero `runningAuxF 0 = 0`. -/
theorem runningAuxF_zero : runningAuxF 0 = 0 := by
  rw [runningAuxF_apply]; ring

/-- Strict monotonicity of `runningAuxF` on all of `ℝ`. -/
theorem runningAuxF_strictMono : StrictMono runningAuxF := by
  intro a b hab
  rw [runningAuxF_apply, runningAuxF_apply, ← sub_pos]
  have hid : b * (1 + (b - 1) ^ 2) / 64 - a * (1 + (a - 1) ^ 2) / 64 =
      (b - a) * ((2 * a + b - 2) ^ 2 + 3 * (b - 2 / 3) ^ 2 + 8 / 3) / 256 := by ring
  rw [hid]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpos : 0 < (2 * a + b - 2) ^ 2 + 3 * (b - 2 / 3) ^ 2 + 8 / 3 := by positivity
  positivity

/-- Closed-form expression `runningAuxG s = (1 + (s - 1) ^ 2) / 64` for `s ≥ 0`. -/
theorem runningAuxG_eq {s : ℝ} (hs : 0 ≤ s) : runningAuxG s = (1 + (s - 1) ^ 2) / 64 := by
  rw [runningAuxG_def]
  split_ifs with hpos
  · rw [runningAuxF_apply]; field_simp [hpos.ne']
  · rw [le_antisymm (not_lt.mp hpos) hs]; norm_num

/-- Value at zero `runningAuxG 0 = 1 / 32`. -/
@[simp]
theorem runningAuxG_zero : runningAuxG 0 = 1 / 32 := by
  rw [runningAuxG_eq le_rfl]; norm_num

/-- Value at two `runningAuxG 2 = 1 / 32`. -/
theorem runningAuxG_two : runningAuxG 2 = 1 / 32 := by
  rw [runningAuxG_eq (by norm_num)]; norm_num

/-- Strict positivity of `runningAuxG s` for all `s : ℝ`. -/
theorem runningAuxG_pos (s : ℝ) : 0 < runningAuxG s := by
  by_cases hs : 0 ≤ s
  · rw [runningAuxG_eq hs]; positivity
  · rw [runningAuxG_def]
    split_ifs with hpos
    · linarith
    · norm_num

/-- Factorization `runningAuxF s = s * runningAuxG s` for `s ≥ 0`. -/
theorem runningAuxF_eq_mul_runningAuxG {s : ℝ} (hs : 0 ≤ s) :
    runningAuxF s = s * runningAuxG s := by
  rw [runningAuxF_apply, runningAuxG_eq hs]; ring

/-- `runningAuxG` is strictly decreasing on `[0, 1]`. -/
theorem runningAuxG_strictAntiOn : StrictAntiOn runningAuxG (Set.Icc 0 1) := by
  intro a ha b hb hab
  rw [runningAuxG_eq ha.1, runningAuxG_eq hb.1, ← sub_pos]
  rw [show (1 + (a - 1) ^ 2) / 64 - (1 + (b - 1) ^ 2) / 64 = (b - a) * (2 - a - b) / 64 by ring]
  have : 0 < b - a := sub_pos.mpr hab
  have : 0 < 2 - a - b := by linarith [ha.2, hb.2]
  positivity

/-- `runningAuxG` is strictly increasing on `[1, ∞)`. -/
theorem runningAuxG_strictMonoOn : StrictMonoOn runningAuxG (Set.Ici 1) := by
  intro a ha b hb hab
  change (1 : ℝ) ≤ a at ha; change (1 : ℝ) ≤ b at hb
  rw [runningAuxG_eq (zero_le_one.trans ha), runningAuxG_eq (zero_le_one.trans hb), ← sub_pos]
  rw [show (1 + (b - 1) ^ 2) / 64 - (1 + (a - 1) ^ 2) / 64 = (b - a) * (a + b - 2) / 64 by ring]
  have : 0 < b - a := sub_pos.mpr hab
  have : 0 < a + b - 2 := by linarith
  positivity

/-- For `s ∈ [0, 2]`, `runningAuxG s ≤ 1 / 32`. -/
theorem runningAuxG_le_one_thirtytwo {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    runningAuxG s ≤ 1 / 32 := by
  rw [runningAuxG_eq hs0, ← sub_nonpos,
    show (1 + (s - 1) ^ 2) / 64 - 1 / 32 = s * (s - 2) / 64 by ring]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith))
    (by norm_num)

/-- Numerical enclosure `8.93 < runningRhoBar < 8.94` for `runningRhoBar = √63 + 1`. -/
theorem runningRhoBar_bounds : 8.93 < runningRhoBar ∧ runningRhoBar < 8.94 := by
  rw [runningRhoBar_def]
  have hlo : (7.93 : ℝ) < Real.sqrt 63 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7.93)).symm ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 63 < (7.94 : ℝ) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7.94)).symm ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Numerical enclosure `5.748 < runningRhoUnder < 5.749` for
`runningRhoUnder = √(64 e⁻¹ - 1) + 1`. -/
theorem runningRhoUnder_bounds : 5.748 < runningRhoUnder ∧ runningRhoUnder < 5.749 := by
  rw [runningRhoUnder_def]
  have hrad_lo : (4.748 : ℝ) ^ 2 < 64 * Real.exp (-1) - 1 := by linarith [Real.exp_neg_one_gt_d9]
  have hrad_hi : 64 * Real.exp (-1) - 1 < (4.749 : ℝ) ^ 2 := by linarith [Real.exp_neg_one_lt_d9]
  have hlo : (4.748 : ℝ) < Real.sqrt (64 * Real.exp (-1) - 1) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.748)]
    exact Real.sqrt_lt_sqrt (by norm_num) hrad_lo
  have hhi : Real.sqrt (64 * Real.exp (-1) - 1) < (4.749 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.749)]
    exact Real.sqrt_lt_sqrt (by linarith) hrad_hi
  exact ⟨by linarith, by linarith⟩

/-- Strict ordering `runningRhoUnder < runningRhoBar`. -/
theorem runningRhoUnder_lt_runningRhoBar : runningRhoUnder < runningRhoBar := by
  linarith [runningRhoUnder_bounds, runningRhoBar_bounds]

private lemma runningAuxG_lt_thresh_iff {s c d : ℝ} (hs : 0 < s) (hd : 1 < d)
    (hcd : d = 64 * c - 1) : runningAuxG s < c ↔ s < Real.sqrt d + 1 := by
  rw [runningAuxG_eq hs.le]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hd
  have h1 : (1 + (s - 1) ^ 2) / 64 < c ↔ (s - 1) ^ 2 < (Real.sqrt d) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), hcd]; constructor <;> intro h <;> linarith
  rw [h1, sq_lt_sq, abs_of_pos (zero_lt_one.trans hsqrt_gt), abs_lt]
  exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

private lemma runningAuxG_le_thresh_iff {s c d : ℝ} (hs : 0 ≤ s) (hd : 1 < d)
    (hcd : d = 64 * c - 1) : runningAuxG s ≤ c ↔ s ≤ Real.sqrt d + 1 := by
  rw [runningAuxG_eq hs]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hd
  have h1 : (1 + (s - 1) ^ 2) / 64 ≤ c ↔ (s - 1) ^ 2 ≤ (Real.sqrt d) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), hcd]; constructor <;> intro h <;> linarith
  rw [h1, sq_le_sq, abs_of_pos (zero_lt_one.trans hsqrt_gt), abs_le]
  exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Threshold characterization `\label{radi}`:
for `s > 0`, `runningAuxG s < 1 ↔ s < runningRhoBar`. -/
theorem runningAuxG_lt_one_iff {s : ℝ} (hs : 0 < s) :
    runningAuxG s < 1 ↔ s < runningRhoBar := by
  rw [runningRhoBar_def]
  exact runningAuxG_lt_thresh_iff hs (by norm_num) (by norm_num)

/-- Non-strict threshold characterization: for `s ≥ 0`, `runningAuxG s ≤ 1 ↔ s ≤ runningRhoBar`. -/
theorem runningAuxG_le_one_iff {s : ℝ} (hs : 0 ≤ s) :
    runningAuxG s ≤ 1 ↔ s ≤ runningRhoBar := by
  rw [runningRhoBar_def]
  exact runningAuxG_le_thresh_iff hs (by norm_num) (by norm_num)

/-- Sub-exponential threshold characterization `\label{klthrunn}`:
for `s > 0`, `runningAuxG s < Real.exp (-1) ↔ s < runningRhoUnder`. -/
theorem runningAuxG_lt_inv_e_iff {s : ℝ} (hs : 0 < s) :
    runningAuxG s < Real.exp (-1) ↔ s < runningRhoUnder := by
  rw [runningRhoUnder_def]
  exact runningAuxG_lt_thresh_iff hs (by linarith [Real.exp_neg_one_gt_d9]) rfl

/-- Non-strict sub-exponential threshold characterization:
for `s ≥ 0`, `runningAuxG s ≤ Real.exp (-1) ↔ s ≤ runningRhoUnder`. -/
theorem runningAuxG_le_inv_e_iff {s : ℝ} (hs : 0 ≤ s) :
    runningAuxG s ≤ Real.exp (-1) ↔ s ≤ runningRhoUnder := by
  rw [runningRhoUnder_def]
  exact runningAuxG_le_thresh_iff hs (by linarith [Real.exp_neg_one_gt_d9]) rfl

/-- Exact value `runningAuxG runningRhoUnder = Real.exp (-1)`. -/
theorem runningAuxG_runningRhoUnder : runningAuxG runningRhoUnder = Real.exp (-1) := by
  have hpos : 0 < runningRhoUnder := by linarith [runningRhoUnder_bounds]
  exact le_antisymm ((runningAuxG_le_inv_e_iff hpos.le).mpr le_rfl)
    (not_lt.mp fun h ↦ lt_irrefl _ ((runningAuxG_lt_inv_e_iff hpos).mp h))

/-- Exact value `runningAuxG runningRhoBar = 1`. -/
theorem runningAuxG_runningRhoBar : runningAuxG runningRhoBar = 1 := by
  have hpos : 0 < runningRhoBar := by linarith [runningRhoBar_bounds]
  exact le_antisymm ((runningAuxG_le_one_iff hpos.le).mpr le_rfl)
    (not_lt.mp fun h ↦ lt_irrefl _ ((runningAuxG_lt_one_iff hpos).mp h))

/-- Fixed-point property `runningAuxF runningRhoBar = runningRhoBar`. -/
theorem runningAuxF_runningRhoBar : runningAuxF runningRhoBar = runningRhoBar := by
  have hpos : 0 ≤ runningRhoBar := by linarith [runningRhoBar_bounds]
  rw [runningAuxF_eq_mul_runningAuxG hpos, runningAuxG_runningRhoBar, mul_one]

/-- Value `runningAuxF runningRhoUnder = runningRhoUnder * Real.exp (-1)` and bounds `(1, ρ̲)`. -/
theorem runningAuxF_runningRhoUnder_mem :
    runningAuxF runningRhoUnder = runningRhoUnder * Real.exp (-1) ∧
      1 < runningAuxF runningRhoUnder ∧ runningAuxF runningRhoUnder < runningRhoUnder := by
  have hbounds := runningRhoUnder_bounds
  have heq : runningAuxF runningRhoUnder = runningRhoUnder * Real.exp (-1) := by
    rw [runningAuxF_eq_mul_runningAuxG (by linarith), runningAuxG_runningRhoUnder]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    have h1 : (5.748 : ℝ) * 0.36787944116 < runningRhoUnder * Real.exp (-1) :=
      mul_lt_mul' hbounds.1.le Real.exp_neg_one_gt_d9 (by norm_num) (by linarith)
    linarith
  · rw [heq]
    have hlt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith [hbounds.1]

/-- For nonzero `x`, `runningH x ≠ 0`. -/
theorem runningH_ne_zero_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    runningH x ≠ 0 := by
  intro h0
  have hnorm : ‖runningH x‖ ^ 2 = 0 := by simp [h0]
  rw [runningH_norm_sq] at hnorm
  linarith [runningAuxF_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))]

/-- Iterates of `runningH` remain nonzero when `x ≠ 0`. -/
theorem runningH_iterate_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (k : ℕ) :
    runningH^[k] x ≠ 0 := by
  induction k with
  | zero => simpa using hx
  | succ k ih => simpa only [Function.iterate_succ_apply'] using runningH_ne_zero_of_ne_zero ih

/-- Norm-square contraction equivalence `\label{radi}`:
for `x ≠ 0`, `‖runningH x‖ ^ 2 < ‖x‖ ^ 2 ↔ ‖x‖ ^ 2 < runningRhoBar`. -/
theorem runningH_norm_sq_lt_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖runningH x‖ ^ 2 < ‖x‖ ^ 2 ↔ ‖x‖ ^ 2 < runningRhoBar := by
  have hxsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [runningH_norm_sq, runningAuxF_eq_mul_runningAuxG hxsq.le, ← runningAuxG_lt_one_iff hxsq]
  constructor <;> intro h <;> nlinarith

/-- Norm contraction equivalence `\label{radi}`:
for `x ≠ 0`, `‖runningH x‖ < ‖x‖ ↔ ‖x‖ ^ 2 < runningRhoBar`. -/
theorem runningH_norm_lt_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖runningH x‖ < ‖x‖ ↔ ‖x‖ ^ 2 < runningRhoBar := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), runningH_norm_sq_lt_iff hx]

/-- Monotonicity step bound: `‖x‖ ^ 2 ≤ runningRhoBar → ‖runningH x‖ ^ 2 ≤ ‖x‖ ^ 2`. -/
theorem runningH_norm_sq_le_of_le {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ^ 2 ≤ runningRhoBar) :
    ‖runningH x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [runningH_norm_sq, runningAuxF_eq_mul_runningAuxG (sq_nonneg _)]
  have hg : runningAuxG (‖x‖ ^ 2) ≤ 1 := (runningAuxG_le_one_iff (sq_nonneg _)).mpr hx
  nlinarith [sq_nonneg ‖x‖]

/-- Norm step bound: `‖x‖ ^ 2 ≤ runningRhoBar → ‖runningH x‖ ≤ ‖x‖`. -/
theorem runningH_norm_le_of_le {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ^ 2 ≤ runningRhoBar) :
    ‖runningH x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (runningH_norm_sq_le_of_le hx)

/-- Antitonicity of `k ↦ ‖runningH^[k] x‖ ^ 2` whenever `‖x‖ ^ 2 ≤ runningRhoBar`. -/
theorem runningH_iterate_norm_sq_antitone {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ^ 2 ≤ runningRhoBar) :
    Antitone (fun k : ℕ ↦ ‖runningH^[k] x‖ ^ 2) := by
  have hinv : ∀ k : ℕ, ‖runningH^[k] x‖ ^ 2 ≤ runningRhoBar ∧
      ‖runningH^[k + 1] x‖ ^ 2 ≤ ‖runningH^[k] x‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact ⟨hx, runningH_norm_sq_le_of_le hx⟩
    | succ k ih =>
      have hle : ‖runningH^[k + 1] x‖ ^ 2 ≤ runningRhoBar := ih.2.trans ih.1
      refine ⟨hle, ?_⟩
      rw [Function.iterate_succ_apply']
      exact runningH_norm_sq_le_of_le hle
  exact antitone_nat_of_succ_le fun k ↦ (hinv k).2

/-- Antitonicity of `k ↦ ‖runningH^[k] x‖` whenever `‖x‖ ^ 2 ≤ runningRhoBar`. -/
theorem runningH_iterate_norm_antitone {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ^ 2 ≤ runningRhoBar) :
    Antitone (fun k : ℕ ↦ ‖runningH^[k] x‖) := fun _ _ hab ↦
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (runningH_iterate_norm_sq_antitone hx hab)

/-- Forward-invariant closed balls in `stableSets runningH`:
for `0 < r < runningRhoBar`, `Metric.closedBall 0 (Real.sqrt r) ∈ stableSets runningH`. -/
theorem closedBall_sqrt_mem_stableSets {r : ℝ} (hr0 : 0 < r) (hr : r < runningRhoBar) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r) ∈ stableSets runningH := by
  refine mem_stableSets_iff.mpr ⟨isClosed_closedBall, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_self]; exact Real.sqrt_nonneg r
  · intro heq
    have hw := vec2_sqrt_mem_closedBall r
    rw [heq, Set.mem_singleton_iff] at hw
    exact vec2_sqrt_ne_zero hr0 hw
  · intro x hx
    have hx_sq := norm_sq_le_of_mem_closedBall_sqrt hr0.le hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (runningH_norm_le_of_le (hx_sq.trans hr.le)).trans hx

/-- Geometric convergence to `0`: if `‖x‖ ^ 2 ≤ r` with `r < runningRhoBar`, then
`‖runningH^[k] x‖ → 0` as `k → +∞`. -/
theorem runningH_tendsto_zero_of_norm_sq_le {r : ℝ} (hr : r < runningRhoBar)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ^ 2 ≤ r) :
    Filter.Tendsto (fun k : ℕ ↦ ‖runningH^[k] x‖) Filter.atTop (𝓝 0) := by
  let q : ℝ := max (1 / 32) (runningAuxG (max r 0))
  have hq_nn : 0 ≤ q := le_trans (by norm_num) (le_max_left _ _)
  have hq_lt : q < 1 := by
    refine max_lt (by norm_num) ?_
    rcases le_or_gt r 0 with hr_le | hr_pos
    · rw [max_eq_right hr_le, runningAuxG_zero]; norm_num
    · rw [max_eq_left hr_pos.le]; exact (runningAuxG_lt_one_iff hr_pos).mpr hr
  have hg_le : ∀ s : ℝ, 0 ≤ s → s ≤ r → runningAuxG s ≤ q := by
    intro s hs0 hsr
    rcases le_or_gt s 2 with hs2 | hs2
    · exact (runningAuxG_le_one_thirtytwo hs0 hs2).trans (le_max_left _ _)
    · have hs1 : 1 ≤ s := by linarith
      have hr_gt1 : 1 ≤ max r 0 := le_trans hs1 (hsr.trans (le_max_left _ _))
      exact (runningAuxG_strictMonoOn.monotoneOn hs1 hr_gt1 (hsr.trans (le_max_left _ _))).trans
        (le_max_right _ _)
  have hpow_bound : ∀ k : ℕ, ‖runningH^[k] x‖ ^ 2 ≤ q ^ k * ‖x‖ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : ‖runningH^[k] x‖ ^ 2 ≤ r :=
        (runningH_iterate_norm_sq_antitone (hx.trans hr.le) (Nat.zero_le k)).trans hx
      have hstep : ‖runningH (runningH^[k] x)‖ ^ 2 ≤ q * ‖runningH^[k] x‖ ^ 2 := by
        rw [runningH_norm_sq, runningAuxF_eq_mul_runningAuxG (sq_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_le _ (sq_nonneg _) hk_le) (sq_nonneg _)
      rw [Function.iterate_succ_apply', pow_succ' q k, mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih hq_nn)
  have hsq_tend : Filter.Tendsto (fun k : ℕ ↦ ‖runningH^[k] x‖ ^ 2) Filter.atTop (𝓝 0) := by
    have ht : Filter.Tendsto (fun k : ℕ ↦ q ^ k * ‖x‖ ^ 2) Filter.atTop (𝓝 0) := by
      simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const
        (‖x‖ ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun k ↦ sq_nonneg _) hpow_bound
  have hsqrt : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (‖runningH^[k] x‖ ^ 2))
      Filter.atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Standing finiteness `HoldsMainAssum` for both
coordinate projections when `X` is nonempty and contained in `closedBall 0 √r` (`r ≤ ρ̄`). -/
theorem runningOmega_holdsMainAssum {X : Set (EuclideanSpace ℝ (Fin 2))} (hX_ne : X.Nonempty)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ runningRhoBar)
    (hX_sub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)) :
    HoldsMainAssum X runningH coordProj1 ∧ HoldsMainAssum X runningH coordProj2 := by
  have hnorm_bound : ∀ k : ℕ, ∀ x ∈ X, ‖runningH^[k] x‖ ≤ Real.sqrt r := by
    intro k x hx
    have hx_ball := hX_sub hx
    have hx_sq := norm_sq_le_of_mem_closedBall_sqrt hr0 hx_ball
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
    exact (runningH_iterate_norm_antitone (hx_sq.trans hr) (Nat.zero_le k)).trans hx_ball
  refine ⟨holdsMainAssum_iff.mpr ⟨hX_ne, fun k ↦ ⟨Real.sqrt r, ?_⟩⟩,
      holdsMainAssum_iff.mpr ⟨hX_ne, fun k ↦ ⟨Real.sqrt r, ?_⟩⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (coordProj1_le_norm _).trans (hnorm_bound k x hx)
  · rintro _ ⟨x, hx, rfl⟩; exact (coordProj2_le_norm _).trans (hnorm_bound k x hx)

/-- Radius-supremum form of `HoldsMainAssum` matching `\label{initassum}`. -/
theorem runningOmega_holdsMainAssum_of_sup_lt {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX_ne : X.Nonempty) (hbdd : BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) '' X))
    (hsup : stateSupOn (fun x ↦ ‖x‖) X < Real.sqrt runningRhoBar) :
    HoldsMainAssum X runningH coordProj1 ∧ HoldsMainAssum X runningH coordProj2 := by
  let M : ℝ := stateSupOn (fun x ↦ ‖x‖) X
  have hM_nn : 0 ≤ M := by
    rw [show M = stateSupOn (fun x ↦ ‖x‖) X from rfl, stateSupOn_apply]
    exact Real.sSup_nonneg (fun _ ⟨x, _, hy⟩ ↦ hy ▸ norm_nonneg x)
  have hM2_lt : M ^ 2 < runningRhoBar := by
    have hbar_nn : 0 ≤ runningRhoBar := by linarith [runningRhoBar_bounds]
    calc M ^ 2 < (Real.sqrt runningRhoBar) ^ 2 :=
          (sq_lt_sq₀ hM_nn (Real.sqrt_nonneg _)).mpr hsup
      _ = runningRhoBar := Real.sq_sqrt hbar_nn
  have hsub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (M ^ 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.sqrt_sq hM_nn,
      show M = stateSupOn (fun x ↦ ‖x‖) X from rfl, stateSupOn_apply]
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  exact runningOmega_holdsMainAssum hX_ne (sq_nonneg M) hM2_lt.le hsub

end PlanarBasics

/-! ## 2. Appendix Lemma: Coordinate Positivity -/

section AppendixLemma

private lemma runningH_pos_both_coords_unitBall {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    (∃ k₁ : ℕ, 0 < coordProj1 (runningH^[k₁] z)) ∧
      (∃ k₂ : ℕ, 0 < coordProj2 (runningH^[k₂] z)) := by
  have ha_neg : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ < 1 → ‖w‖ ^ 2 - 1 < 0 := fun w hw ↦ by
    have := (sq_lt_sq₀ (norm_nonneg w) zero_le_one).mpr hw; linarith
  have step_neg_quad1 : ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → ‖w‖ < 1 →
      w 0 ≤ 0 → w 1 ≤ 0 → 0 < (runningH w) 0 := by
    intro w hw0 hw1 hw_0 hw_1; rw [runningH_zero_apply]
    rcases eq_or_lt_of_le hw_0 with h0 | h0
    · have hw1_ne : w 1 ≠ 0 := fun h1 ↦ hw0 (by ext i; fin_cases i <;> simp [h0, h1])
      rw [h0, mul_zero, zero_sub]; linarith [lt_of_le_of_ne hw_1 hw1_ne]
    · linarith [mul_pos_of_neg_of_neg (ha_neg w hw1) h0]
  have step_pos_quad2 : ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → ‖w‖ < 1 →
      0 ≤ w 0 → w 1 ≤ 0 → 0 < (runningH w) 1 := by
    intro w hw0 hw1 hw_0 hw_1; rw [runningH_one_apply]
    rcases eq_or_lt_of_le hw_0 with h0 | h0
    · have hw1_ne : w 1 ≠ 0 := fun h1 ↦ hw0 (by ext i; fin_cases i <;> simp [h0.symm, h1])
      linarith [mul_pos_of_neg_of_neg (ha_neg w hw1) (lt_of_le_of_ne hw_1 hw1_ne)]
    · linarith [mul_nonneg_of_nonpos_of_nonpos (ha_neg w hw1).le hw_1]
  have h1_lt : ‖z‖ ^ 2 < runningRhoBar := by
    have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    linarith [runningRhoBar_bounds]
  have hHz_norm : ‖runningH z‖ < 1 := ((runningH_norm_lt_iff hz0).mpr h1_lt).trans hz1
  have hHz_ne : runningH z ≠ 0 := runningH_ne_zero_of_ne_zero hz0
  constructor
  · rcases lt_or_ge 0 (z 0) with hz_0 | hz_0
    · exact ⟨0, by simpa [coordProj1_apply] using hz_0⟩
    · rcases le_or_gt (z 1) 0 with hz_1 | hz_1
      · exact ⟨1, by simpa [coordProj1_apply] using step_neg_quad1 z hz0 hz1 hz_0 hz_1⟩
      · rcases lt_or_ge 0 ((runningH z) 0) with hHz_0 | hHz_0
        · exact ⟨1, by simpa [coordProj1_apply] using hHz_0⟩
        · have hHz_1 : (runningH z) 1 < 0 := by
            rw [runningH_one_apply]
            linarith [mul_neg_of_neg_of_pos (ha_neg z hz1) hz_1]
          exact ⟨2, by simpa [Function.iterate_succ_apply', coordProj1_apply] using
            step_neg_quad1 (runningH z) hHz_ne hHz_norm hHz_0 hHz_1.le⟩
  · rcases lt_or_ge 0 (z 1) with hz_1 | hz_1
    · exact ⟨0, by simpa [coordProj2_apply] using hz_1⟩
    · rcases le_or_gt 0 (z 0) with hz_0 | hz_0
      · exact ⟨1, by simpa [coordProj2_apply] using step_pos_quad2 z hz0 hz1 hz_0 hz_1⟩
      · rcases lt_or_ge 0 ((runningH z) 1) with hHz_1 | hHz_1
        · exact ⟨1, by simpa [coordProj2_apply] using hHz_1⟩
        · have h2 : 0 < (runningH (runningH z)) 1 :=
            step_pos_quad2 (runningH z) hHz_ne hHz_norm
              (step_neg_quad1 z hz0 hz1 hz_0.le hz_1).le hHz_1
          exact ⟨2, by simpa [Function.iterate_succ_apply', coordProj2_apply] using h2⟩

/-- **Appendix Lemma** (`lyapunovworkarxiv.tex`, lines 1256–1268): if `x ≠ 0` and
`‖runningH^[k] x‖ → 0`, then both coordinates become strictly positive at some finite steps. -/
theorem runningH_pos_both_coords {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0)
    (htend : Filter.Tendsto (fun k : ℕ ↦ ‖runningH^[k] x‖) Filter.atTop (𝓝 0)) :
    (∃ k₁ : ℕ, 0 < coordProj1 (runningH^[k₁] x)) ∧
      (∃ k₂ : ℕ, 0 < coordProj2 (runningH^[k₂] x)) := by
  have hev : ∀ᶠ k : ℕ in Filter.atTop, ‖runningH^[k] x‖ < 1 := by
    filter_upwards [htend (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ :=
    runningH_pos_both_coords_unitBall (runningH_iterate_ne_zero hx0 N) (hN N le_rfl)
  refine ⟨⟨k₁ + N, ?_⟩, ⟨k₂ + N, ?_⟩⟩
  · simpa only [Function.iterate_add_apply] using hk₁
  · simpa only [Function.iterate_add_apply] using hk₂

/-- Positivity assumption `HoldsPositivityAssum` for both coordinate
objectives when `X` is nonempty, not reduced to `{0}`, and contained in `closedBall 0 √r`
with `r < runningRhoBar`. -/
theorem runningOmega_positivity {X : Set (EuclideanSpace ℝ (Fin 2))} (hX_ne : X.Nonempty)
    (hX_ne0 : X ≠ {0}) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < runningRhoBar)
    (hX_sub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)) :
    HoldsPositivityAssum X runningH coordProj1 ∧
      HoldsPositivityAssum X runningH coordProj2 := by
  obtain ⟨x, hx, hx0⟩ := nonempty_exists_ne_zero hX_ne hX_ne0
  have htend :=
    runningH_tendsto_zero_of_norm_sq_le hr (norm_sq_le_of_mem_closedBall_sqrt hr0 (hX_sub hx))
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := runningH_pos_both_coords hx0 htend
  exact ⟨holdsPositivityAssum_iff.mpr ⟨k₁, x, hx, hk₁⟩,
    holdsPositivityAssum_iff.mpr ⟨k₂, x, hx, hk₂⟩⟩

end AppendixLemma

/-! ## 3. $\mathcal{KL}$ Construction for the Running Example (Section 4.2.1) -/

section RunningKL

private lemma runningHKLFun_apply_nonneg (X : Set (EuclideanSpace ℝ (Fin 2))) {s : ℝ}
    (hs : 0 ≤ s) : runningHKLFun X s = stateSupOn (fun x ↦ ‖x‖) X * Real.sqrt s := by
  rw [runningHKLFun_def]; split_ifs; rfl

private lemma mul_sqrt_isClassKInf_and_mem_omegaUnitSet {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hEq : ∀ s : ℝ, 0 ≤ s → f s = c * Real.sqrt s) :
    ODE.IsClassKInf f ∧ f ∈ omegaUnitSet := by
  have hcont : ContinuousOn f (Set.Ici 0) :=
    (continuousOn_const.mul Real.continuous_sqrt.continuousOn).congr fun s hs ↦ hEq s hs
  have hzero : f 0 = 0 := by simp [hEq 0 le_rfl]
  have hmono : StrictMonoOn f (Set.Ici 0) := fun a ha b hb hab ↦ by
    rw [hEq a ha, hEq b hb]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ha hab) hc
  have htend : Filter.Tendsto f Filter.atTop Filter.atTop := by
    have hsqrt_tend : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.mpr fun B ↦
        Filter.eventually_atTop.mpr ⟨(max B 0) ^ 2, fun s hs ↦ ?_⟩
      exact (le_max_left B 0).trans
        ((Real.le_sqrt (le_max_right B 0) ((sq_nonneg (max B 0)).trans hs)).mpr hs)
    refine (Filter.Tendsto.const_mul_atTop hc hsqrt_tend).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
    exact (hEq s hs).symm
  have hinf : ODE.IsClassKInf f := ⟨⟨hcont, hzero, hmono⟩, htend⟩
  exact ⟨hinf, isClassKInf_mem_omegaUnitSet hinf⟩

private lemma residualRanks_nonempty_of_positivity
    {X : Set (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {h : ℝ → ℝ} (hh0 : h 0 = 0) (hmain : HoldsMainAssum X runningH φ)
    (hpos : HoldsPositivityAssum X runningH φ) :
    (residualRanks (dpcpStepVal X runningH φ) h).Nonempty := by
  obtain ⟨k, x, hx, hkx⟩ := holdsPositivityAssum_iff.mp hpos
  have hω_pos : 0 < dpcpStepVal X runningH φ k := by
    rw [dpcpStepVal_apply]
    exact hkx.trans_le (le_csSup ((holdsMainAssum_iff.mp hmain).2 k) ⟨x, hx, rfl⟩)
  exact ⟨k, mem_residualRanks_iff.mpr (by rwa [hh0])⟩

private lemma running_usefulPair_of_norm_bound {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX_ne : X.Nonempty) {h : ℝ → ℝ} {β : ℝ} (hh : h ∈ omegaUnitSet) (hh0 : h 0 = 0)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hmain : HoldsMainAssum X runningH coordProj1 ∧ HoldsMainAssum X runningH coordProj2)
    (hpos : HoldsPositivityAssum X runningH coordProj1 ∧
      HoldsPositivityAssum X runningH coordProj2)
    (hbdd : ∀ k : ℕ, ∀ x ∈ X, ‖runningH^[k] x‖ ≤ h (β ^ k)) :
    (h, β) ∈ gammaPairs (runningOmega1 X) ∧ (h, β) ∈ gammaPairs (runningOmega2 X) ∧
      IsUsefulPair (runningOmega1 X) h β ∧ IsUsefulPair (runningOmega2 X) h β := by
  have hb1 : ∀ k : ℕ, runningOmega1 X k ≤ h (β ^ k) := fun k ↦ by
    rw [runningOmega1_def, dpcpStepVal_apply]
    refine csSup_le (hX_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (coordProj1_le_norm _).trans (hbdd k x hx)
  have hb2 : ∀ k : ℕ, runningOmega2 X k ≤ h (β ^ k) := fun k ↦ by
    rw [runningOmega2_def, dpcpStepVal_apply]
    refine csSup_le (hX_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (coordProj2_le_norm _).trans (hbdd k x hx)
  have hp1 : (h, β) ∈ gammaPairs (runningOmega1 X) := mem_gammaPairs_iff.mpr ⟨hh, hβ, hb1⟩
  have hp2 : (h, β) ∈ gammaPairs (runningOmega2 X) := mem_gammaPairs_iff.mpr ⟨hh, hβ, hb2⟩
  have hr1 : (residualRanks (runningOmega1 X) h).Nonempty := by
    rw [runningOmega1_def]; exact residualRanks_nonempty_of_positivity hh0 hmain.1 hpos.1
  have hr2 : (residualRanks (runningOmega2 X) h).Nonempty := by
    rw [runningOmega2_def]; exact residualRanks_nonempty_of_positivity hh0 hmain.2 hpos.2
  exact ⟨hp1, hp2, isUsefulPair_iff.mpr ⟨hp1, hr1⟩, isUsefulPair_iff.mpr ⟨hp2, hr2⟩⟩

/-- Sub-exponential norm-square contraction equivalence `\label{klthrunn}`:
for `x ≠ 0`, `‖runningH x‖ ^ 2 < Real.exp (-1) * ‖x‖ ^ 2 ↔ ‖x‖ ^ 2 < runningRhoUnder`. -/
theorem runningH_norm_sq_lt_inv_e_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖runningH x‖ ^ 2 < Real.exp (-1) * ‖x‖ ^ 2 ↔ ‖x‖ ^ 2 < runningRhoUnder := by
  have hxsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [runningH_norm_sq, runningAuxF_eq_mul_runningAuxG hxsq.le, ← runningAuxG_lt_inv_e_iff hxsq]
  constructor <;> intro h <;> nlinarith

/-- Non-strict sub-exponential step bound for `‖x‖ ^ 2 ≤ runningRhoUnder`. -/
theorem runningH_norm_sq_le_inv_e_of_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ^ 2 ≤ runningRhoUnder) :
    ‖runningH x‖ ^ 2 ≤ Real.exp (-1) * ‖x‖ ^ 2 := by
  rw [runningH_norm_sq, runningAuxF_eq_mul_runningAuxG (sq_nonneg _)]
  have hg : runningAuxG (‖x‖ ^ 2) ≤ Real.exp (-1) :=
    (runningAuxG_le_inv_e_iff (sq_nonneg _)).mpr hx
  nlinarith [sq_nonneg ‖x‖]

/-- Iterated $\mathcal{KL}$ decay bound `\label{klthrunn}`:
if `‖x‖ ^ 2 ≤ runningRhoUnder`, then `‖runningH^[k] x‖ ≤ Real.exp (-(k : ℝ) / 2) * ‖x‖`. -/
theorem runningH_iterate_norm_le_exp {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ^ 2 ≤ runningRhoUnder) (k : ℕ) :
    ‖runningH^[k] x‖ ≤ Real.exp (-(k : ℝ) / 2) * ‖x‖ := by
  have hsq : ‖runningH^[k] x‖ ^ 2 ≤ Real.exp (-(k : ℝ)) * ‖x‖ ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : ‖runningH^[k] x‖ ^ 2 ≤ runningRhoUnder :=
        (runningH_iterate_norm_sq_antitone (hx.trans runningRhoUnder_lt_runningRhoBar.le)
          (Nat.zero_le k)).trans hx
      have hstep := runningH_norm_sq_le_inv_e_of_le hk_le
      rw [Function.iterate_succ_apply']
      calc ‖runningH (runningH^[k] x)‖ ^ 2
          ≤ Real.exp (-1) * (Real.exp (-(k : ℝ)) * ‖x‖ ^ 2) :=
            hstep.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
        _ = (Real.exp (-1) * Real.exp (-(k : ℝ))) * ‖x‖ ^ 2 := by ring
        _ = Real.exp (-((k + 1 : ℕ) : ℝ)) * ‖x‖ ^ 2 := by
            rw [← Real.exp_add]; congr 2; push_cast; ring
  have hsqrt : ‖runningH^[k] x‖ ≤ Real.sqrt (Real.exp (-(k : ℝ)) * ‖x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq
  have hexp_sq : Real.exp (-(k : ℝ) / 2) ^ 2 = Real.exp (-(k : ℝ)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq (norm_nonneg x),
    ← hexp_sq, Real.sqrt_sq (Real.exp_pos _).le] at hsqrt
  exact hsqrt

/-- The explicit comparison function `runningHKLFun X` belongs to `ODE.IsClassKInf` and
`omegaUnitSet` whenever `0 < stateSupOn (fun x ↦ ‖x‖) X`. -/
theorem runningHKLFun_isClassKInf_and_mem_omegaUnitSet
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hM : 0 < stateSupOn (fun x ↦ ‖x‖) X) :
    ODE.IsClassKInf (runningHKLFun X) ∧ runningHKLFun X ∈ omegaUnitSet :=
  mul_sqrt_isClassKInf_and_mem_omegaUnitSet hM fun _ hs ↦ runningHKLFun_apply_nonneg X hs

/-- Value of `runningHKLFun X` at `0` and `1`. -/
theorem runningHKLFun_zero_and_one (X : Set (EuclideanSpace ℝ (Fin 2))) :
    runningHKLFun X 0 = 0 ∧ runningHKLFun X 1 = stateSupOn (fun x ↦ ‖x‖) X := by
  rw [runningHKLFun_apply_nonneg X le_rfl, Real.sqrt_zero, mul_zero,
    runningHKLFun_apply_nonneg X zero_le_one, Real.sqrt_one, mul_one]
  exact ⟨rfl, rfl⟩

/-- Explicit inverse formula for `runningHKLFun X` on `[0, stateSupOn (fun x ↦ ‖x‖) X]`. -/
theorem omegaInv_runningHKLFun {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hM : 0 < stateSupOn (fun x ↦ ‖x‖) X) {y : ℝ}
    (hy0 : 0 ≤ y) (hyM : y ≤ stateSupOn (fun x ↦ ‖x‖) X) :
    omegaInv (runningHKLFun X) y = (y / stateSupOn (fun x ↦ ‖x‖) X) ^ 2 := by
  let M : ℝ := stateSupOn (fun x ↦ ‖x‖) X
  have hh := (runningHKLFun_isClassKInf_and_mem_omegaUnitSet hM).2
  have hs_mem : (y / M) ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, sq_le_one_iff₀ (div_nonneg hy0 hM.le) |>.mpr ((div_le_one hM).mpr hyM)⟩
  have happ : runningHKLFun X ((y / M) ^ 2) = y := by
    rw [runningHKLFun_apply_nonneg X (sq_nonneg _), Real.sqrt_sq (div_nonneg hy0 hM.le)]
    field_simp [hM.ne']
  calc omegaInv (runningHKLFun X) y =
        omegaInv (runningHKLFun X) (runningHKLFun X ((y / M) ^ 2)) :=
        congrArg (omegaInv (runningHKLFun X)) happ.symm
    _ = (y / M) ^ 2 := omegaInv_apply_eq_self hh hs_mem

private lemma stateSupOn_norm_pos {X : Set (EuclideanSpace ℝ (Fin 2))} (hX_ne : X.Nonempty)
    (hX_ne0 : X ≠ {0}) (hbdd : BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) '' X)) :
    0 < stateSupOn (fun x ↦ ‖x‖) X := by
  obtain ⟨x, hx, hx0⟩ := nonempty_exists_ne_zero hX_ne hX_ne0
  rw [stateSupOn_apply]
  exact (norm_pos_iff.mpr hx0).trans_le (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- **Running Example $\mathcal{KL}$ Construction**:
for `0 < r ≤ runningRhoUnder`, `X` nonempty, `X ≠ {0}`, and `X ⊆ closedBall 0 (Real.sqrt r)`,
`(runningHKLFun X, Real.exp (-1))` is a useful pair for both coordinate sequences with closed-form
`stoppingBoundFuReal`. -/
theorem running_kl_pair_useful {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX_ne : X.Nonempty) (hX_ne0 : X ≠ {0}) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ runningRhoUnder)
    (hX_sub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)) :
    let h := runningHKLFun X
    let β := Real.exp (-1)
    let M := stateSupOn (fun x ↦ ‖x‖) X
    HoldsMainAssum X runningH coordProj1 ∧ HoldsMainAssum X runningH coordProj2 ∧
      HoldsPositivityAssum X runningH coordProj1 ∧
      HoldsPositivityAssum X runningH coordProj2 ∧
      IsUsefulPair (runningOmega1 X) h β ∧ IsUsefulPair (runningOmega2 X) h β ∧
      (∀ k : ℕ, 0 < runningOmega1 X k → k ∈ residualRanks (runningOmega1 X) h ∧
        stoppingBoundFuReal (runningOmega1 X) k h β =
          2 * Real.log M - 2 * Real.log (runningOmega1 X k)) ∧
      (∀ k : ℕ, 0 < runningOmega2 X k → k ∈ residualRanks (runningOmega2 X) h ∧
        stoppingBoundFuReal (runningOmega2 X) k h β =
          2 * Real.log M - 2 * Real.log (runningOmega2 X k)) := by
  intro h β M
  have hr_bar : r < runningRhoBar := hr.trans_lt runningRhoUnder_lt_runningRhoBar
  have hmain := runningOmega_holdsMainAssum hX_ne hr0.le hr_bar.le hX_sub
  have hpos := runningOmega_positivity hX_ne hX_ne0 hr0.le hr_bar hX_sub
  have hnorm_bdd : BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) '' X) :=
    ⟨Real.sqrt r, fun _ ⟨x, hx, hy⟩ ↦
      hy ▸ by simpa [Metric.mem_closedBall, dist_zero_right] using hX_sub hx⟩
  have hM_pos : 0 < M := stateSupOn_norm_pos hX_ne hX_ne0 hnorm_bdd
  have hh_unit : h ∈ omegaUnitSet :=
    (runningHKLFun_isClassKInf_and_mem_omegaUnitSet hM_pos).2
  have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hnorm_step_bound : ∀ k : ℕ, ∀ x ∈ X, ‖runningH^[k] x‖ ≤ h (β ^ k) := by
    intro k x hx
    have hdec := runningH_iterate_norm_le_exp
      ((norm_sq_le_of_mem_closedBall_sqrt hr0.le (hX_sub hx)).trans hr) k
    have hx_le_M : ‖x‖ ≤ M := by
      rw [show M = stateSupOn (fun x ↦ ‖x‖) X from rfl, stateSupOn_apply]
      exact le_csSup hnorm_bdd ⟨x, hx, rfl⟩
    have hpow_eq : β ^ k = Real.exp (-(k : ℝ)) := by
      rw [show β = Real.exp (-1) from rfl, ← Real.exp_nat_mul]; ring_nf
    have hsqrt_pow : Real.sqrt (β ^ k) = Real.exp (-(k : ℝ) / 2) := by
      rw [hpow_eq]
      have hexp_sq : Real.exp (-(k : ℝ) / 2) ^ 2 = Real.exp (-(k : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [← hexp_sq, Real.sqrt_sq (Real.exp_pos _).le]
    rw [show h = runningHKLFun X from rfl,
      runningHKLFun_apply_nonneg X (pow_nonneg hβ_mem.1.le k), hsqrt_pow, mul_comm M]
    exact hdec.trans (mul_le_mul_of_nonneg_left hx_le_M (Real.exp_pos _).le)
  have hh0 : h 0 = 0 := (runningHKLFun_zero_and_one X).1
  have hh1 : h 1 = M := (runningHKLFun_zero_and_one X).2
  obtain ⟨hp1, hp2, hu1, hu2⟩ :=
    running_usefulPair_of_norm_bound hX_ne hh_unit hh0 hβ_mem hmain hpos hnorm_step_bound
  have hformula : ∀ (u : ℕ → ℝ), (h, β) ∈ gammaPairs u → ∀ k : ℕ, 0 < u k →
      k ∈ residualRanks u h ∧
        stoppingBoundFuReal u k h β = 2 * Real.log M - 2 * Real.log (u k) := by
    intro u hp k huk
    have hu_le_M : u k ≤ M := by
      have hpow : β ^ k ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨pow_nonneg hβ_mem.1.le k, pow_le_one₀ hβ_mem.1.le hβ_mem.2.le⟩
      have h1 := ((mem_omegaUnitSet_iff.mp hh_unit).2.monotoneOn hpow (by simp) hpow.2)
      rw [hh1] at h1
      exact ((mem_gammaPairs_iff.mp hp).2.2 k).trans h1
    refine ⟨mem_residualRanks_iff.mpr (by rwa [hh0]), ?_⟩
    rw [stoppingBoundFuReal_apply, omegaInv_runningHKLFun hM_pos huk.le hu_le_M,
      Real.log_pow, Real.log_div huk.ne' hM_pos.ne', show Real.log β = -1 from Real.log_exp (-1)]
    ring
  exact ⟨hmain.1, hmain.2, hpos.1, hpos.2, hu1, hu2,
    hformula (runningOmega1 X) hp1, hformula (runningOmega2 X) hp2⟩

end RunningKL

/-! ## 4. Local Lyapunov Candidate and Ratio Operator (Examples 1–2, Section 5.1) -/

section RunningLyapunov

/-- Example 1:
for `0 < r < runningRhoBar` and `x ∈ closedBall 0 (Real.sqrt r)`,
`‖x‖ ^ 2 ≤ runningV x ≤ Real.exp 1 * ‖x‖ ^ 2`. -/
theorem runningV_bounds {r : ℝ} (hr0 : 0 < r) (hr : r < runningRhoBar)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)) :
    ‖x‖ ^ 2 ≤ runningV x ∧ runningV x ≤ Real.exp 1 * ‖x‖ ^ 2 := by
  rw [runningV_apply]
  have hH_le :=
    runningH_norm_sq_le_of_le ((norm_sq_le_of_mem_closedBall_sqrt hr0.le hx).trans hr.le)
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine ⟨le_max_left _ _, max_le ?_ (mul_le_mul_of_nonneg_left hH_le (Real.exp_pos 1).le)⟩
  nlinarith [sq_nonneg ‖x‖]

/-- Positive definiteness of `runningV` on `Metric.closedBall 0 (Real.sqrt r)`. -/
theorem runningV_posDef (r : ℝ) :
    Dynamics.IsPosDefOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
      runningV := by
  refine Dynamics.isPosDefOn_iff.mpr ⟨?_, fun x _ ↦ ?_, fun x _ ↦ ⟨fun h0 ↦ ?_, fun hx0 ↦ ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_self]; exact Real.sqrt_nonneg r
  · rw [runningV_apply]; exact le_trans (sq_nonneg _) (le_max_left _ _)
  · rw [runningV_apply] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (h0 ▸ le_max_left _ _) (sq_nonneg _)))
  · simp [hx0, runningV_apply]

/-- Inside the sub-exponential region `‖x‖ ^ 2 ≤ runningRhoUnder`, `runningV x = ‖x‖ ^ 2`. -/
theorem runningV_eq_of_le_rhoUnder {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ^ 2 ≤ runningRhoUnder) : runningV x = ‖x‖ ^ 2 := by
  rw [runningV_apply]
  have hH := runningH_norm_sq_le_inv_e_of_le hx
  have hle : Real.exp 1 * ‖runningH x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    calc Real.exp 1 * ‖runningH x‖ ^ 2
        ≤ Real.exp 1 * (Real.exp (-1) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hH (Real.exp_pos 1).le
      _ = (Real.exp 1 * Real.exp (-1)) * ‖x‖ ^ 2 := by ring
      _ = ‖x‖ ^ 2 := by rw [← Real.exp_add]; simp
  exact max_eq_left hle

/-- Outside the sub-exponential region `runningRhoUnder < ‖x‖ ^ 2`,
`runningV x = Real.exp 1 * ‖runningH x‖ ^ 2`. -/
theorem runningV_eq_of_rhoUnder_lt {x : EuclideanSpace ℝ (Fin 2)}
    (hx : runningRhoUnder < ‖x‖ ^ 2) : runningV x = Real.exp 1 * ‖runningH x‖ ^ 2 := by
  have hpos : 0 < ‖x‖ ^ 2 := lt_trans (by linarith [runningRhoUnder_bounds]) hx
  have hx1 : (1 : ℝ) ≤ runningRhoUnder := by linarith [runningRhoUnder_bounds]
  have hg_gt : Real.exp (-1) < runningAuxG (‖x‖ ^ 2) := by
    rw [← runningAuxG_runningRhoUnder]
    exact runningAuxG_strictMonoOn hx1 (hx1.trans hx.le) hx
  have hH_gt : Real.exp (-1) * ‖x‖ ^ 2 < ‖runningH x‖ ^ 2 := by
    rw [runningH_norm_sq, runningAuxF_eq_mul_runningAuxG hpos.le]; nlinarith
  have hlt : ‖x‖ ^ 2 < Real.exp 1 * ‖runningH x‖ ^ 2 := by
    calc ‖x‖ ^ 2 = Real.exp 1 * (Real.exp (-1) * ‖x‖ ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ < Real.exp 1 * ‖runningH x‖ ^ 2 := mul_lt_mul_of_pos_left hH_gt (Real.exp_pos 1)
  rw [runningV_apply, max_eq_right hlt.le]

private lemma runningAuxG_le_inv_e_of_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ runningRhoUnder) :
    runningAuxG s ≤ Real.exp (-1) :=
  (runningAuxG_le_inv_e_iff hs0).mpr hs

private lemma runningV_ratio_le_of_le_rhoUnder {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0)
    (hx : ‖x‖ ^ 2 ≤ runningRhoUnder) :
    ENNReal.ofReal (runningV (runningH x)) / ENNReal.ofReal (runningV x) =
      ENNReal.ofReal (runningAuxG (‖x‖ ^ 2)) := by
  have hHx_le : ‖runningH x‖ ^ 2 ≤ runningRhoUnder :=
    (runningH_norm_sq_le_of_le (hx.trans runningRhoUnder_lt_runningRhoBar.le)).trans hx
  rw [runningV_eq_of_le_rhoUnder hx, runningV_eq_of_le_rhoUnder hHx_le, runningH_norm_sq]
  have hxsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  rw [runningAuxF_eq_mul_runningAuxG hxsq.le, mul_comm,
    ENNReal.ofReal_mul (runningAuxG_pos _).le,
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_ne_zero_iff.mpr hxsq) ENNReal.ofReal_ne_top]

/-- Nonemptiness characterization of `runningSrSet r`. -/
theorem runningSrSet_nonempty_iff (r : ℝ) :
    (runningSrSet r).Nonempty ↔ runningRhoUnder < r ∧ runningRhoUnder < runningAuxF r := by
  constructor
  · rintro ⟨s, hs⟩
    rw [mem_runningSrSet_iff] at hs
    exact ⟨hs.1.trans_le hs.2.1, hs.2.2.trans_le (runningAuxF_strictMono.monotone hs.2.1)⟩
  · rintro ⟨hr_u, hf_r⟩
    exact ⟨r, mem_runningSrSet_iff.mpr ⟨hr_u, le_rfl, hf_r⟩⟩

/-- Supremum bound on `runningSrSet r`: for `r < runningRhoBar` and `s ∈ runningSrSet r`,
`runningAuxG (runningAuxF s) ≤ runningAuxG (runningAuxF r) < 1`. -/
theorem runningSrSet_sup_bound {r s : ℝ} (hr_bar : r < runningRhoBar) (hs : s ∈ runningSrSet r) :
    runningAuxG (runningAuxF s) ≤ runningAuxG (runningAuxF r) ∧
      runningAuxG (runningAuxF r) < 1 := by
  rw [mem_runningSrSet_iff] at hs
  have hr0 : 0 < r := lt_trans (by linarith [runningRhoUnder_bounds]) (hs.1.trans_le hs.2.1)
  have h1 : (1 : ℝ) ≤ runningAuxF s := le_trans (by linarith [runningRhoUnder_bounds]) hs.2.2.le
  have h2 : (1 : ℝ) ≤ runningAuxF r := le_trans h1 (runningAuxF_strictMono.monotone hs.2.1)
  have hfr_bar : runningAuxF r < runningRhoBar := by
    simpa only [runningAuxF_runningRhoBar] using runningAuxF_strictMono hr_bar
  exact ⟨runningAuxG_strictMonoOn.monotoneOn h1 h2 (runningAuxF_strictMono.monotone hs.2.1),
    (runningAuxG_lt_one_iff (runningAuxF_pos hr0)).mpr hfr_bar⟩

/-- Branch 1 of Example 2:
for `0 < r ≤ 2`, `posDefRatioOp runningH (closedBall 0 (Real.sqrt r)) runningV = 1 / 32`. -/
theorem runningV_posDefRatioOp_eq_branch1 {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    posDefRatioOp runningH (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
      runningV = 1 / 32 := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)
  have h2_under : (2 : ℝ) ≤ runningRhoUnder := by linarith [runningRhoUnder_bounds]
  have hone32 : ENNReal.ofReal (1 / 32 : ℝ) = (1 / 32 : ℝ≥0∞) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  apply le_antisymm
  · rw [posDefRatioOp_def, ← hone32]
    refine iSup_le fun x ↦ ?_
    have hx_sq := norm_sq_le_of_mem_closedBall_sqrt hr0.le x.2.1
    rw [runningV_ratio_le_of_le_rhoUnder x.2.2 (hx_sq.trans (hr2.trans h2_under))]
    exact ENNReal.ofReal_le_ofReal (runningAuxG_le_one_thirtytwo (sq_nonneg _) (hx_sq.trans hr2))
  · rw [← hone32]
    have hseq : ∀ n : ℕ, ENNReal.ofReal (runningAuxG (r / ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
        posDefRatioOp runningH B runningV := fun n ↦ by
      let xn : EuclideanSpace ℝ (Fin 2) := vec2 (Real.sqrt r / ((n + 1 : ℕ) : ℝ)) 0
      have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hxn_ne : xn ≠ 0 := fun h0 ↦ by
        have h00 : xn 0 = 0 := by rw [h0]; rfl
        exact (div_pos (Real.sqrt_pos.mpr hr0) hnpos).ne' (by simpa [xn] using h00)
      have hxn_sq : ‖xn‖ ^ 2 = r / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp [xn]; rw [vec2_norm_sq, zero_pow two_ne_zero, add_zero, div_pow, Real.sq_sqrt hr0.le]
      have hxn_mem : xn ∈ B := by
        dsimp [B, xn]
        rw [Metric.mem_closedBall, dist_zero_right,
          norm_vec2_nonneg_zero (div_nonneg (Real.sqrt_nonneg r) hnpos.le)]
        exact div_le_self (Real.sqrt_nonneg r) (by exact_mod_cast Nat.succ_pos n)
      have hxn_le2 : ‖xn‖ ^ 2 ≤ 2 := by
        rw [hxn_sq]
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        exact (div_le_self hr0.le (by nlinarith)).trans hr2
      have hratio_eq : ENNReal.ofReal (runningV (runningH xn)) / ENNReal.ofReal (runningV xn) =
          ENNReal.ofReal (runningAuxG (r / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
        rw [runningV_ratio_le_of_le_rhoUnder hxn_ne (hxn_le2.trans h2_under), hxn_sq]
      rw [← hratio_eq, posDefRatioOp_def]
      exact le_iSup (fun y : {y : EuclideanSpace ℝ (Fin 2) // y ∈ B ∧ y ≠ 0} ↦
        ENNReal.ofReal (runningV (runningH y.1)) / ENNReal.ofReal (runningV y.1))
        ⟨xn, hxn_mem, hxn_ne⟩
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal (runningAuxG (r / ((n + 1 : ℕ) : ℝ) ^ 2)))
        Filter.atTop (𝓝 (ENNReal.ofReal (1 / 32))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ r / ((n + 1 : ℕ) : ℝ) ^ 2) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
      have hcont0 : Filter.Tendsto (fun s : ℝ ↦ (1 + (s - 1) ^ 2) / 64) (𝓝 0) (𝓝 (1 / 32)) := by
        have hc := (by fun_prop : Continuous fun s : ℝ ↦ (1 + (s - 1) ^ 2) / 64).tendsto 0
        rwa [show (1 + ((0 : ℝ) - 1) ^ 2) / 64 = 1 / 32 by norm_num] at hc
      exact (hcont0.comp hdiv).congr fun n ↦ (runningAuxG_eq (by positivity)).symm
    exact le_of_tendsto htend (Filter.Eventually.of_forall hseq)

/-- Branch 2 of Example 2:
for `2 < r ≤ runningRhoUnder`,
`posDefRatioOp runningH (closedBall 0 (Real.sqrt r)) runningV = ENNReal.ofReal (runningAuxG r)`. -/
theorem runningV_posDefRatioOp_eq_branch2 {r : ℝ} (hr2 : 2 < r) (hr : r ≤ runningRhoUnder) :
    posDefRatioOp runningH (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
      runningV = ENNReal.ofReal (runningAuxG r) := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)
  have hr0 : 0 < r := lt_trans (by norm_num) hr2
  apply le_antisymm
  · rw [posDefRatioOp_def]; refine iSup_le fun x ↦ ?_
    have hx_sq := norm_sq_le_of_mem_closedBall_sqrt hr0.le x.2.1
    rw [runningV_ratio_le_of_le_rhoUnder x.2.2 (hx_sq.trans hr)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt (‖x.1‖ ^ 2) 2 with hx2 | hx2
    · have h132 := runningAuxG_le_one_thirtytwo (sq_nonneg _) hx2
      rw [← runningAuxG_two] at h132
      exact h132.trans (runningAuxG_strictMonoOn (show (1 : ℝ) ≤ 2 by norm_num)
        (show (1 : ℝ) ≤ r by linarith) hr2).le
    · exact runningAuxG_strictMonoOn.monotoneOn
        (show (1 : ℝ) ≤ ‖x.1‖ ^ 2 by linarith) (show (1 : ℝ) ≤ r by linarith) hx_sq
  · let x₀ : EuclideanSpace ℝ (Fin 2) := vec2 (Real.sqrt r) 0
    have hx₀_sq : ‖x₀‖ ^ 2 = r := by
      dsimp [x₀]; rw [vec2_norm_sq, zero_pow two_ne_zero, add_zero, Real.sq_sqrt hr0.le]
    have hx₀_ne : x₀ ≠ 0 := vec2_sqrt_ne_zero hr0
    have hratio_eq : ENNReal.ofReal (runningV (runningH x₀)) / ENNReal.ofReal (runningV x₀) =
        ENNReal.ofReal (runningAuxG r) := by
      rw [runningV_ratio_le_of_le_rhoUnder hx₀_ne (hx₀_sq.le.trans hr), hx₀_sq]
    rw [← hratio_eq, posDefRatioOp_def]
    exact le_iSup (fun y : {y : EuclideanSpace ℝ (Fin 2) // y ∈ B ∧ y ≠ 0} ↦
      ENNReal.ofReal (runningV (runningH y.1)) / ENNReal.ofReal (runningV y.1))
      ⟨x₀, vec2_sqrt_mem_closedBall r, hx₀_ne⟩

private lemma runningV_ratio_of_rhoUnder_lt {x : EuclideanSpace ℝ (Fin 2)}
    (hx : runningRhoUnder < ‖x‖ ^ 2) :
    (runningAuxF (‖x‖ ^ 2) ≤ runningRhoUnder →
      ENNReal.ofReal (runningV (runningH x)) / ENNReal.ofReal (runningV x) =
        ENNReal.ofReal (Real.exp (-1))) ∧
    (runningRhoUnder < runningAuxF (‖x‖ ^ 2) →
      ENNReal.ofReal (runningV (runningH x)) / ENNReal.ofReal (runningV x) =
        ENNReal.ofReal (runningAuxG (runningAuxF (‖x‖ ^ 2)))) := by
  have hx_pos : 0 < ‖x‖ ^ 2 := lt_trans (by linarith [runningRhoUnder_bounds]) hx
  have hHx_pos : 0 < ‖runningH x‖ ^ 2 := by rw [runningH_norm_sq]; exact runningAuxF_pos hx_pos
  constructor
  · intro hle
    rw [runningV_eq_of_rhoUnder_lt hx,
      runningV_eq_of_le_rhoUnder (by rwa [runningH_norm_sq]),
      ENNReal.ofReal_mul (Real.exp_pos 1).le]
    have hne0 : ENNReal.ofReal (‖runningH x‖ ^ 2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hHx_pos
    calc ENNReal.ofReal (‖runningH x‖ ^ 2) /
          (ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (‖runningH x‖ ^ 2))
        = (1 * ENNReal.ofReal (‖runningH x‖ ^ 2)) /
            (ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (‖runningH x‖ ^ 2)) := by rw [one_mul]
      _ = 1 / ENNReal.ofReal (Real.exp 1) :=
            ENNReal.mul_div_mul_right 1 (ENNReal.ofReal (Real.exp 1)) hne0 ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.exp (-1)) := by
            rw [Real.exp_neg, ← one_div, ENNReal.ofReal_div_of_pos (Real.exp_pos 1),
              ENNReal.ofReal_one]
  · intro hgt
    rw [runningV_eq_of_rhoUnder_lt hx, runningV_eq_of_rhoUnder_lt (by rwa [runningH_norm_sq]),
      runningH_norm_sq (runningH x), runningAuxF_eq_mul_runningAuxG (sq_nonneg _),
      runningH_norm_sq x,
      show Real.exp 1 * (runningAuxF (‖x‖ ^ 2) * runningAuxG (runningAuxF (‖x‖ ^ 2))) =
        runningAuxG (runningAuxF (‖x‖ ^ 2)) * (Real.exp 1 * runningAuxF (‖x‖ ^ 2)) by ring,
      ENNReal.ofReal_mul (runningAuxG_pos _).le, ENNReal.mul_div_cancel_right]
    · exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (Real.exp_pos 1) (runningAuxF_pos hx_pos))
    · exact ENNReal.ofReal_ne_top

private lemma runningV_posDefRatioOp_le_upper_gt_rhoUnder {r : ℝ} (hr_u : runningRhoUnder < r) :
    ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r) → x ≠ 0 →
      ENNReal.ofReal (runningV (runningH x)) / ENNReal.ofReal (runningV x) ≤
        if runningAuxF r ≤ runningRhoUnder then ENNReal.ofReal (Real.exp (-1))
        else ENNReal.ofReal (runningAuxG (runningAuxF r)) := by
  have hr0 : 0 < r := lt_trans (by linarith [runningRhoUnder_bounds]) hr_u
  intro x hx hx0
  have hx_sq := norm_sq_le_of_mem_closedBall_sqrt hr0.le hx
  have he_le_target : ENNReal.ofReal (Real.exp (-1)) ≤
      if runningAuxF r ≤ runningRhoUnder then ENNReal.ofReal (Real.exp (-1))
      else ENNReal.ofReal (runningAuxG (runningAuxF r)) := by
    split_ifs with hf
    · exact le_rfl
    · have hf_gt : runningRhoUnder < runningAuxF r := not_le.mp hf
      have h1 : (1 : ℝ) ≤ runningRhoUnder := by linarith [runningRhoUnder_bounds]
      rw [← runningAuxG_runningRhoUnder]
      exact ENNReal.ofReal_le_ofReal ((runningAuxG_strictMonoOn h1 (h1.trans hf_gt.le) hf_gt).le)
  rcases le_or_gt (‖x‖ ^ 2) runningRhoUnder with hx_le | hx_gt
  · rw [runningV_ratio_le_of_le_rhoUnder hx0 hx_le]
    exact (ENNReal.ofReal_le_ofReal (runningAuxG_le_inv_e_of_le (sq_nonneg _) hx_le)).trans
      he_le_target
  · rcases le_or_gt (runningAuxF (‖x‖ ^ 2)) runningRhoUnder with hfx_le | hfx_gt
    · rw [(runningV_ratio_of_rhoUnder_lt hx_gt).1 hfx_le]; exact he_le_target
    · have hfr_gt : runningRhoUnder < runningAuxF r :=
        hfx_gt.trans_le (runningAuxF_strictMono.monotone hx_sq)
      rw [(runningV_ratio_of_rhoUnder_lt hx_gt).2 hfx_gt]
      split_ifs with hle
      · exact absurd hle hfr_gt.not_ge
      · have h1 : (1 : ℝ) ≤ runningAuxF (‖x‖ ^ 2) :=
          le_trans (by linarith [runningRhoUnder_bounds]) hfx_gt.le
        have h2 : (1 : ℝ) ≤ runningAuxF r := le_trans h1 (runningAuxF_strictMono.monotone hx_sq)
        exact ENNReal.ofReal_le_ofReal
          (runningAuxG_strictMonoOn.monotoneOn h1 h2 (runningAuxF_strictMono.monotone hx_sq))

/-- Branches 3 & 4 of Example 2:
for `runningRhoUnder < r < runningRhoBar`. -/
theorem runningV_posDefRatioOp_eq_gt_rhoUnder {r : ℝ}
    (hr_u : runningRhoUnder < r) (_hr_bar : r < runningRhoBar) :
    posDefRatioOp runningH (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
      runningV =
      if runningAuxF r ≤ runningRhoUnder then ENNReal.ofReal (Real.exp (-1))
      else ENNReal.ofReal (runningAuxG (runningAuxF r)) := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)
  have hr0 : 0 < r := lt_trans (by linarith [runningRhoUnder_bounds]) hr_u
  apply le_antisymm
  · rw [posDefRatioOp_def]
    exact iSup_le fun x ↦ runningV_posDefRatioOp_le_upper_gt_rhoUnder hr_u x.1 x.2.1 x.2.2
  · let x₀ : EuclideanSpace ℝ (Fin 2) := vec2 (Real.sqrt r) 0
    have hx₀_sq : ‖x₀‖ ^ 2 = r := by
      dsimp [x₀]; rw [vec2_norm_sq, zero_pow two_ne_zero, add_zero, Real.sq_sqrt hr0.le]
    have hx₀_gt : runningRhoUnder < ‖x₀‖ ^ 2 := hx₀_sq.symm ▸ hr_u
    have hsup : ENNReal.ofReal (runningV (runningH x₀)) / ENNReal.ofReal (runningV x₀) ≤
        posDefRatioOp runningH B runningV := by
      rw [posDefRatioOp_def]
      exact le_iSup (fun y : {y : EuclideanSpace ℝ (Fin 2) // y ∈ B ∧ y ≠ 0} ↦
        ENNReal.ofReal (runningV (runningH y.1)) / ENNReal.ofReal (runningV y.1))
        ⟨x₀, vec2_sqrt_mem_closedBall r, vec2_sqrt_ne_zero hr0⟩
    split_ifs with hfr
    · rwa [(runningV_ratio_of_rhoUnder_lt hx₀_gt).1 (by rwa [hx₀_sq])] at hsup
    · have heq := (runningV_ratio_of_rhoUnder_lt hx₀_gt).2 (by rw [hx₀_sq]; exact not_le.mp hfr)
      rw [hx₀_sq] at heq; rwa [heq] at hsup

/-- Unified 4-branch closed form for `0 < r < runningRhoBar`. -/
theorem runningV_posDefRatioOp_eq {r : ℝ} (hr0 : 0 < r) (hr_bar : r < runningRhoBar) :
    posDefRatioOp runningH (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
      runningV =
      if r ≤ 2 then (1 / 32 : ℝ≥0∞)
      else if r ≤ runningRhoUnder then ENNReal.ofReal ((1 + (r - 1) ^ 2) / 64)
      else if runningAuxF r ≤ runningRhoUnder then ENNReal.ofReal (Real.exp (-1))
      else ENNReal.ofReal (runningAuxG (runningAuxF r)) := by
  split_ifs with h2 hu hf
  · exact runningV_posDefRatioOp_eq_branch1 hr0 h2
  · rw [runningV_posDefRatioOp_eq_branch2 (not_le.mp h2) hu, runningAuxG_eq hr0.le]
  · rw [runningV_posDefRatioOp_eq_gt_rhoUnder (not_le.mp hu) hr_bar]; split_ifs; rfl
  · rw [runningV_posDefRatioOp_eq_gt_rhoUnder (not_le.mp hu) hr_bar]; split_ifs; rfl

/-- Strict positivity and strict contraction `< 1` of `posDefRatioOp` for `0 < r < runningRhoBar`.
-/
theorem runningV_posDefRatioOp_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr_bar : r < runningRhoBar) :
    posDefRatioOp runningH (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
      runningV ∈ Set.Ioo (0 : ℝ≥0∞) 1 := by
  rw [runningV_posDefRatioOp_eq hr0 hr_bar]
  split_ifs with h2 hu hf
  · constructor <;> norm_num
  · have hlt1 : (1 + (r - 1) ^ 2) / 64 < 1 := by
      rw [← runningAuxG_eq hr0.le]; exact (runningAuxG_lt_one_iff hr0).mpr hr_bar
    exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_one.mpr hlt1⟩
  · exact ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _),
      ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  · have hfr_bar : runningAuxF r < runningRhoBar := by
      simpa only [runningAuxF_runningRhoBar] using runningAuxF_strictMono hr_bar
    exact ⟨ENNReal.ofReal_pos.mpr (runningAuxG_pos _),
      ENNReal.ofReal_lt_one.mpr ((runningAuxG_lt_one_iff (runningAuxF_pos hr0)).mpr hfr_bar)⟩

/-- Examples 1 & 2 combined:
`runningV` is a local Lyapunov function for `runningH` on `closedBall 0 (Real.sqrt r)` for every
`r ∈ (0, runningRhoBar)`. -/
theorem runningV_isLocalLyapunov {r : ℝ} (hr0 : 0 < r) (hr_bar : r < runningRhoBar) :
    IsLocalLyapunov runningH (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
      runningV := by
  have hstab := closedBall_sqrt_mem_stableSets hr0 hr_bar
  have hdec := (posDefRatioOp_lt_one_iff runningH_zero hstab (runningV_posDef r)).mpr
    (runningV_posDefRatioOp_mem_Ioo hr0 hr_bar).2
  have hα₁ : ODE.IsClassKOn (fun s : ℝ ↦ s ^ 2) ⊤ :=
    ODE.isClassKOn_top_iff_isClassK.mpr (ODE.isClassK_pow two_ne_zero)
  have hα₂ : ODE.IsClassKOn (fun s : ℝ ↦ Real.exp 1 * s ^ 2) ⊤ :=
    ODE.isClassKOn_top_iff_isClassK.mpr ((ODE.isClassK_pow two_ne_zero).const_mul (Real.exp_pos 1))
  refine isLocalLyapunov_iff.mpr ⟨hstab, ⟨⊤, ⊤, _, _, hα₁, hα₂, fun x hx ↦ ?_⟩, hdec⟩
  exact ⟨EReal.coe_lt_top _, EReal.coe_lt_top _, runningV_bounds hr0 hr_bar hx⟩

end RunningLyapunov

/-! ## 5. Lyapunov Peak Bounds and KL Comparison (Sections 5.3.1–5.3.2) -/

section RunningLyapComparison

private lemma runningHLyapFun_apply_nonneg (X : Set (EuclideanSpace ℝ (Fin 2))) {s : ℝ}
    (hs : 0 ≤ s) : runningHLyapFun X s = Real.sqrt (s * stateSupOn runningV X) := by
  rw [runningHLyapFun_def]; split_ifs; rfl

/-- Repaired formula for `\overline{V_X}_r` (`\label{eq:hlyaprun}`, Section 5.3.1):
if `0 < r < runningRhoBar`, `X ⊆ closedBall 0 (Real.sqrt r)`, and `∃ x₀ ∈ X, ‖x₀‖ ^ 2 = r`,
then `stateSupOn runningV X = max r (Real.exp 1 * runningAuxF r)`. -/
theorem running_stateSupOn_runningV {X : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    (hr0 : 0 < r) (_hr_bar : r < runningRhoBar)
    (hX_sub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
    (hx₀ : ∃ x₀ ∈ X, ‖x₀‖ ^ 2 = r) :
    stateSupOn runningV X = max r (Real.exp 1 * runningAuxF r) := by
  obtain ⟨x₀, hx₀_mem, hx₀_sq⟩ := hx₀
  have hupper : ∀ x ∈ X, runningV x ≤ max r (Real.exp 1 * runningAuxF r) := fun x hx ↦ by
    have hx_sq := norm_sq_le_of_mem_closedBall_sqrt hr0.le (hX_sub hx)
    rw [runningV_apply, runningH_norm_sq]
    exact max_le (hx_sq.trans (le_max_left _ _))
      ((mul_le_mul_of_nonneg_left (runningAuxF_strictMono.monotone hx_sq)
        (Real.exp_pos 1).le).trans (le_max_right _ _))
  rw [stateSupOn_apply]
  refine le_antisymm (csSup_le (Set.Nonempty.image runningV ⟨x₀, hx₀_mem⟩) fun _ ⟨x, hx, hy⟩ ↦
      hy ▸ hupper x hx) ?_
  have hbdd : BddAbove (runningV '' X) :=
    ⟨max r (Real.exp 1 * runningAuxF r), fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hupper x hx⟩
  have hV₀ : runningV x₀ = max r (Real.exp 1 * runningAuxF r) := by
    rw [runningV_apply, runningH_norm_sq, hx₀_sq]
  rw [← hV₀]
  exact le_csSup hbdd ⟨x₀, hx₀_mem, rfl⟩

/-- Specialization of `stateSupOn runningV X` when `r ≤ runningRhoUnder`. -/
theorem running_stateSupOn_runningV_le_rhoUnder {X : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ runningRhoUnder)
    (hX_sub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
    (hx₀ : ∃ x₀ ∈ X, ‖x₀‖ ^ 2 = r) :
    stateSupOn runningV X = r := by
  rw [running_stateSupOn_runningV hr0 (hr.trans_lt runningRhoUnder_lt_runningRhoBar) hX_sub hx₀]
  have hf_le : Real.exp 1 * runningAuxF r ≤ r := by
    rw [runningAuxF_eq_mul_runningAuxG hr0.le]
    calc Real.exp 1 * (r * runningAuxG r)
        ≤ Real.exp 1 * (r * Real.exp (-1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (runningAuxG_le_inv_e_of_le hr0.le hr) hr0.le) (Real.exp_pos 1).le
      _ = (Real.exp 1 * Real.exp (-1)) * r := by ring
      _ = r := by rw [← Real.exp_add]; simp
  exact max_eq_left hf_le

/-- Specialization of `stateSupOn runningV X` when `runningRhoUnder < r < runningRhoBar`. -/
theorem running_stateSupOn_runningV_gt_rhoUnder {X : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    (hr_u : runningRhoUnder < r) (hr_bar : r < runningRhoBar)
    (hX_sub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
    (hx₀ : ∃ x₀ ∈ X, ‖x₀‖ ^ 2 = r) :
    stateSupOn runningV X = Real.exp 1 * runningAuxF r := by
  have hr0 : 0 < r := lt_trans (by linarith [runningRhoUnder_bounds]) hr_u
  rw [running_stateSupOn_runningV hr0 hr_bar hX_sub hx₀]
  have h1 : (1 : ℝ) ≤ runningRhoUnder := by linarith [runningRhoUnder_bounds]
  have hg_gt : Real.exp (-1) < runningAuxG r := by
    rw [← runningAuxG_runningRhoUnder]
    exact runningAuxG_strictMonoOn h1 (h1.trans hr_u.le) hr_u
  have hlt : r < Real.exp 1 * runningAuxF r := by
    rw [runningAuxF_eq_mul_runningAuxG hr0.le]
    calc r = Real.exp 1 * (r * Real.exp (-1)) := by
          have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
          nlinarith
      _ < Real.exp 1 * (r * runningAuxG r) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hg_gt hr0) (Real.exp_pos 1)
  exact max_eq_right hlt.le

/-- `runningHLyapFun X` belongs to `ODE.IsClassKInf` and `omegaUnitSet` whenever
`0 < stateSupOn runningV X`. -/
theorem runningHLyapFun_isClassKInf_and_mem_omegaUnitSet
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hM : 0 < stateSupOn runningV X) :
    ODE.IsClassKInf (runningHLyapFun X) ∧ runningHLyapFun X ∈ omegaUnitSet :=
  mul_sqrt_isClassKInf_and_mem_omegaUnitSet (Real.sqrt_pos.mpr hM) fun s hs ↦ by
    rw [runningHLyapFun_apply_nonneg X hs, Real.sqrt_mul hs, mul_comm]

/-- Value of `runningHLyapFun X` at `0` and `1`. -/
theorem runningHLyapFun_zero_and_one (X : Set (EuclideanSpace ℝ (Fin 2))) :
    runningHLyapFun X 0 = 0 ∧ runningHLyapFun X 1 = Real.sqrt (stateSupOn runningV X) := by
  rw [runningHLyapFun_apply_nonneg X le_rfl, zero_mul, Real.sqrt_zero,
    runningHLyapFun_apply_nonneg X zero_le_one, one_mul]
  exact ⟨rfl, rfl⟩

/-- Explicit inverse formula for `runningHLyapFun X` on
`[0, Real.sqrt (stateSupOn runningV X)]`. -/
theorem omegaInv_runningHLyapFun {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hM : 0 < stateSupOn runningV X) {y : ℝ}
    (hy0 : 0 ≤ y) (hyM : y ≤ Real.sqrt (stateSupOn runningV X)) :
    omegaInv (runningHLyapFun X) y = y ^ 2 / stateSupOn runningV X := by
  let M : ℝ := stateSupOn runningV X
  have hh := (runningHLyapFun_isClassKInf_and_mem_omegaUnitSet hM).2
  have hs_mem : y ^ 2 / M ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sq_nonneg y) hM.le, (div_le_one hM).mpr ?_⟩
    calc y ^ 2 ≤ (Real.sqrt M) ^ 2 := (sq_le_sq₀ hy0 (Real.sqrt_nonneg M)).mpr hyM
      _ = M := Real.sq_sqrt hM.le
  have happ : runningHLyapFun X (y ^ 2 / M) = y := by
    rw [runningHLyapFun_apply_nonneg X (div_nonneg (sq_nonneg y) hM.le),
      div_mul_cancel₀ _ hM.ne', Real.sqrt_sq hy0]
  calc omegaInv (runningHLyapFun X) y =
        omegaInv (runningHLyapFun X) (runningHLyapFun X (y ^ 2 / M)) :=
        congrArg (omegaInv (runningHLyapFun X)) happ.symm
    _ = y ^ 2 / M := omegaInv_apply_eq_self hh hs_mem

/-- **Running Example Lyapunov Construction** (Section 5.3.1):
for `0 < r < runningRhoBar`, `X` nonempty, `X ≠ {0}`, and `X ⊆ closedBall 0 (Real.sqrt r)`. -/
theorem running_lyap_pair_useful {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX_ne : X.Nonempty) (hX_ne0 : X ≠ {0}) {r : ℝ} (hr0 : 0 < r) (hr_bar : r < runningRhoBar)
    (hX_sub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)) :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)
    let h := runningHLyapFun X
    let β := (posDefRatioOp runningH D runningV).toReal
    let MV := stateSupOn runningV X
    IsLocalLyapunov runningH D runningV ∧
      β ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsUsefulPair (runningOmega1 X) h β ∧ IsUsefulPair (runningOmega2 X) h β ∧
      (∀ k : ℕ, 0 < runningOmega1 X k → k ∈ residualRanks (runningOmega1 X) h ∧
        stoppingBoundFuReal (runningOmega1 X) k h β =
          (2 * Real.log (runningOmega1 X k) - Real.log MV) / Real.log β) ∧
      (∀ k : ℕ, 0 < runningOmega2 X k → k ∈ residualRanks (runningOmega2 X) h ∧
        stoppingBoundFuReal (runningOmega2 X) k h β =
          (2 * Real.log (runningOmega2 X k) - Real.log MV) / Real.log β) := by
  intro D h β MV
  have hV := runningV_isLocalLyapunov hr0 hr_bar
  have hX_bdd : Bornology.IsBounded X :=
    (Metric.isBounded_closedBall : Bornology.IsBounded D).subset hX_sub
  have hMV_pos : 0 < MV := hV.stateSupOn_pos hX_sub hX_ne hX_bdd hX_ne0
  have hV_bdd : BddAbove (runningV '' X) := hV.bddAbove_image hX_sub hX_ne hX_bdd
  have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := hV.posDefRatioOp_toReal_mem_Ioo
    ⟨vec2 (Real.sqrt r) 0, vec2_sqrt_mem_closedBall r,
      runningH_ne_zero_of_ne_zero (vec2_sqrt_ne_zero hr0)⟩
  have hh_unit : h ∈ omegaUnitSet :=
    (runningHLyapFun_isClassKInf_and_mem_omegaUnitSet hMV_pos).2
  have hmain := runningOmega_holdsMainAssum hX_ne hr0.le hr_bar.le hX_sub
  have hpos := runningOmega_positivity hX_ne hX_ne0 hr0.le hr_bar hX_sub
  have hnorm_step_bound : ∀ k : ℕ, ∀ x ∈ X, ‖runningH^[k] x‖ ≤ h (β ^ k) := by
    intro k x hx
    have h1 := (runningV_bounds hr0 hr_bar (hV.iterate_mem (hX_sub hx) k)).1
    have h2 := hV.iterate_apply_le_posDefRatioOp k (hX_sub hx)
    have hVx_le : runningV x ≤ MV := by
      rw [show MV = stateSupOn runningV X from rfl, stateSupOn_apply]
      exact le_csSup hV_bdd ⟨x, hx, rfl⟩
    rw [show h = runningHLyapFun X from rfl,
      runningHLyapFun_apply_nonneg X (pow_nonneg hβ_mem.1.le k), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt
      (h1.trans (h2.trans (mul_le_mul_of_nonneg_left hVx_le (pow_nonneg hβ_mem.1.le k))))
  have hh0 : h 0 = 0 := (runningHLyapFun_zero_and_one X).1
  have hh1 : h 1 = Real.sqrt MV := (runningHLyapFun_zero_and_one X).2
  obtain ⟨hp1, hp2, hu1, hu2⟩ :=
    running_usefulPair_of_norm_bound hX_ne hh_unit hh0 hβ_mem hmain hpos hnorm_step_bound
  have hformula : ∀ (u : ℕ → ℝ), (h, β) ∈ gammaPairs u → ∀ k : ℕ, 0 < u k →
      k ∈ residualRanks u h ∧
        stoppingBoundFuReal u k h β = (2 * Real.log (u k) - Real.log MV) / Real.log β := by
    intro u hp k huk
    have hu_le_M : u k ≤ Real.sqrt MV := by
      have hpow : β ^ k ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨pow_nonneg hβ_mem.1.le k, pow_le_one₀ hβ_mem.1.le hβ_mem.2.le⟩
      have h1 := ((mem_omegaUnitSet_iff.mp hh_unit).2.monotoneOn hpow (by simp) hpow.2)
      rw [hh1] at h1; exact ((mem_gammaPairs_iff.mp hp).2.2 k).trans h1
    refine ⟨mem_residualRanks_iff.mpr (by rwa [hh0]), ?_⟩
    rw [stoppingBoundFuReal_apply, omegaInv_runningHLyapFun hMV_pos huk.le hu_le_M,
      Real.log_div (pow_pos huk 2).ne' hMV_pos.ne', Real.log_pow]
    push_cast; rfl
  exact ⟨hV, hβ_mem, hu1, hu2, hformula (runningOmega1 X) hp1, hformula (runningOmega2 X) hp2⟩

/-- Comparison between Lyapunov and $\mathcal{KL}$ bounds (`\label{comparekllyap}`,
Section 5.3.2): for `0 < r < runningRhoUnder`, `X` nonempty, `X ≠ {0}`, and
`X ⊆ closedBall 0 (Real.sqrt r)`. -/
theorem running_lyap_vs_kl_comparison {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX_ne : X.Nonempty) (hX_ne0 : X ≠ {0}) {r : ℝ} (hr0 : 0 < r) (hr : r < runningRhoUnder)
    (hX_sub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)) :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r)
    let β_lyap := (posDefRatioOp runningH D runningV).toReal
    (∀ s : ℝ, 0 ≤ s → runningHLyapFun X s = runningHKLFun X s) ∧
      β_lyap < Real.exp (-1) ∧
      (∀ k : ℕ, 0 < runningOmega1 X k →
        stoppingBoundFu (runningOmega1 X) k (runningHLyapFun X) β_lyap ≤
          stoppingBoundFu (runningOmega1 X) k (runningHKLFun X) (Real.exp (-1)) ∧
        (0 < k →
          stoppingBoundFuReal (runningOmega1 X) k (runningHLyapFun X) β_lyap <
            stoppingBoundFuReal (runningOmega1 X) k (runningHKLFun X) (Real.exp (-1)))) ∧
      (∀ k : ℕ, 0 < runningOmega2 X k →
        stoppingBoundFu (runningOmega2 X) k (runningHLyapFun X) β_lyap ≤
          stoppingBoundFu (runningOmega2 X) k (runningHKLFun X) (Real.exp (-1)) ∧
        (0 < k →
          stoppingBoundFuReal (runningOmega2 X) k (runningHLyapFun X) β_lyap <
            stoppingBoundFuReal (runningOmega2 X) k (runningHKLFun X) (Real.exp (-1)))) := by
  intro D β_lyap
  have hr_bar : r < runningRhoBar := hr.trans runningRhoUnder_lt_runningRhoBar
  have hV_eq : ∀ x ∈ X, runningV x = ‖x‖ ^ 2 := fun x hx ↦
    runningV_eq_of_le_rhoUnder ((norm_sq_le_of_mem_closedBall_sqrt hr0.le (hX_sub hx)).trans hr.le)
  have hnorm_bdd : BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) '' X) :=
    ⟨Real.sqrt r, fun _ ⟨x, hx, hy⟩ ↦
      hy ▸ by simpa [Metric.mem_closedBall, dist_zero_right] using hX_sub hx⟩
  have hM_pos : 0 < stateSupOn (fun x ↦ ‖x‖) X := stateSupOn_norm_pos hX_ne hX_ne0 hnorm_bdd
  have hV_sup_eq : stateSupOn runningV X = (stateSupOn (fun x ↦ ‖x‖) X) ^ 2 := by
    have himg : runningV '' X = (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) '' X := by
      ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ (hV_eq x hx).symm⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ hV_eq x hx⟩⟩
    rw [stateSupOn_apply, stateSupOn_apply, himg]
    have hbdd_sq : BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) '' X) :=
      ⟨r, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ norm_sq_le_of_mem_closedBall_sqrt hr0.le (hX_sub hx)⟩
    have hs_nn : 0 ≤ sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) '' X) :=
      Real.sSup_nonneg (fun _ ⟨x, _, hy⟩ ↦ hy ▸ sq_nonneg ‖x‖)
    have hM_nn : 0 ≤ sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) '' X) :=
      Real.sSup_nonneg (fun _ ⟨y, _, hy⟩ ↦ hy ▸ norm_nonneg y)
    refine le_antisymm (csSup_le (hX_ne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸
        (sq_le_sq₀ (norm_nonneg x) hM_nn).mpr (le_csSup hnorm_bdd ⟨x, hx, rfl⟩)) ?_
    have hle_sqrt : sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) '' X) ≤
        Real.sqrt (sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) '' X)) :=
      csSup_le (hX_ne.image _) fun _ ⟨x, hx, hy⟩ ↦
        hy ▸ Real.le_sqrt_of_sq_le (le_csSup hbdd_sq ⟨x, hx, rfl⟩)
    calc sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) '' X) ^ 2
        ≤ (Real.sqrt (sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) '' X))) ^ 2 :=
          (sq_le_sq₀ hM_nn (Real.sqrt_nonneg _)).mpr hle_sqrt
      _ = sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) '' X) := Real.sq_sqrt hs_nn
  have hfun_eq : ∀ s : ℝ, 0 ≤ s → runningHLyapFun X s = runningHKLFun X s := fun s hs ↦ by
    rw [runningHLyapFun_apply_nonneg X hs, runningHKLFun_apply_nonneg X hs, hV_sup_eq,
      Real.sqrt_mul hs, Real.sqrt_sq hM_pos.le, mul_comm]
  have hβ_lt : β_lyap < Real.exp (-1) := by
    dsimp [β_lyap, D]
    rw [runningV_posDefRatioOp_eq hr0 hr_bar]
    split_ifs with h2 hu
    · have h132 : ((1 / 32 : ℝ≥0∞)).toReal = (1 / 32 : ℝ) := by
        rw [show (1 / 32 : ℝ≥0∞) = ENNReal.ofReal (1 / 32 : ℝ) by
          norm_num [ENNReal.ofReal_div_of_pos], ENNReal.toReal_ofReal (by norm_num)]
      rw [h132]; linarith [Real.exp_neg_one_gt_d9]
    · rw [ENNReal.toReal_ofReal (by positivity), ← runningAuxG_eq hr0.le,
        ← runningAuxG_runningRhoUnder]
      exact runningAuxG_strictMonoOn (show (1 : ℝ) ≤ r by linarith [not_le.mp h2])
        (show (1 : ℝ) ≤ runningRhoUnder by linarith [runningRhoUnder_bounds]) hr
    · exact absurd hr.le hu
    · exact absurd hr.le hu
  have hkl := running_kl_pair_useful hX_ne hX_ne0 hr0 hr.le hX_sub
  have hlyap := running_lyap_pair_useful hX_ne hX_ne0 hr0 hr_bar hX_sub
  have hcomp_seq : ∀ (u : ℕ → ℝ),
      IsUsefulPair u (runningHKLFun X) (Real.exp (-1)) →
      IsUsefulPair u (runningHLyapFun X) β_lyap →
      ∀ k : ℕ, 0 < u k →
        stoppingBoundFu u k (runningHLyapFun X) β_lyap ≤
          stoppingBoundFu u k (runningHKLFun X) (Real.exp (-1)) ∧
        (0 < k →
          stoppingBoundFuReal u k (runningHLyapFun X) β_lyap <
            stoppingBoundFuReal u k (runningHKLFun X) (Real.exp (-1))) := by
    intro u hp_kl hp_lyap k huk
    have hp_kl' := (isUsefulPair_iff.mp hp_kl).1
    have hp_lyap' := (isUsefulPair_iff.mp hp_lyap).1
    have hh_kl := (runningHKLFun_isClassKInf_and_mem_omegaUnitSet hM_pos).2
    have hV_pos : 0 < stateSupOn runningV X := by rw [hV_sup_eq]; exact pow_pos hM_pos 2
    have hh_lyap := (runningHLyapFun_isClassKInf_and_mem_omegaUnitSet hV_pos).2
    have hres_kl : k ∈ residualRanks u (runningHKLFun X) := by
      rw [mem_residualRanks_iff, (runningHKLFun_zero_and_one X).1]; exact huk
    have hres_lyap : k ∈ residualRanks u (runningHLyapFun X) := by
      rw [mem_residualRanks_iff, (runningHLyapFun_zero_and_one X).1]; exact huk
    have hp_lyap_exp : (runningHLyapFun X, Real.exp (-1)) ∈ gammaPairs u := by
      refine mem_gammaPairs_iff.mpr ⟨hh_lyap, (mem_gammaPairs_iff.mp hp_kl').2.1, fun n ↦ ?_⟩
      rw [hfun_eq _ (pow_nonneg (Real.exp_pos _).le n)]
      exact (mem_gammaPairs_iff.mp hp_kl').2.2 n
    have hinv_eq : omegaInv (runningHLyapFun X) (u k) = omegaInv (runningHKLFun X) (u k) := by
      have h1 : u k ≤ runningHKLFun X 1 := by
        have hpow : (Real.exp (-1)) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨pow_nonneg (Real.exp_pos _).le k,
            pow_le_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)).le⟩
        exact ((mem_gammaPairs_iff.mp hp_kl').2.2 k).trans
          ((mem_omegaUnitSet_iff.mp hh_kl).2.monotoneOn hpow (by simp) hpow.2)
      have h2 : u k ≤ runningHLyapFun X 1 := by rwa [hfun_eq 1 zero_le_one]
      rw [omegaInv_runningHKLFun hM_pos huk.le
        (by simpa only [(runningHKLFun_zero_and_one X).2] using h1),
        omegaInv_runningHLyapFun hV_pos huk.le
        (by simpa only [(runningHLyapFun_zero_and_one X).2] using h2), hV_sup_eq, div_pow]
    have hfu_kl_eq : stoppingBoundFu u k (runningHKLFun X) (Real.exp (-1)) =
        stoppingBoundFu u k (runningHLyapFun X) (Real.exp (-1)) := by
      rw [(stoppingBoundFu_eq_coe_of_mem hp_kl' hres_kl).1,
        (stoppingBoundFu_eq_coe_of_mem hp_lyap_exp hres_lyap).1, EReal.coe_eq_coe_iff,
        stoppingBoundFuReal_apply, stoppingBoundFuReal_apply, hinv_eq]
    refine ⟨?_, fun hkpos ↦ ?_⟩
    · rw [hfu_kl_eq]
      exact stoppingBoundFu_mono_scale hres_lyap (mem_gammaScales_iff.mpr hp_lyap')
        (mem_gammaScales_iff.mpr hp_lyap_exp) hβ_lt.le
    · have hlt_one := (lt_map_one_of_mem_gammaFuns (mem_gammaFuns_iff.mpr
        ⟨Real.exp (-1), (mem_gammaPairs_iff.mp hp_kl').2.1, hp_kl'⟩)).1 k hkpos
      have hinv_pos := omegaInv_pos_of_lt hh_kl
        (by simpa only [(runningHKLFun_zero_and_one X).1] using huk) hlt_one.le
      have hinv_lt := omegaInv_lt_one_of_lt hh_kl
        (by simpa only [(runningHKLFun_zero_and_one X).1] using huk.le) hlt_one
      have hlog_lt := Real.log_lt_log hlyap.2.1.1 hβ_lt
      have hlog_neg : Real.log (Real.exp (-1)) < 0 := by rw [Real.log_exp]; norm_num
      have hlog_b_neg := lt_trans hlog_lt hlog_neg
      rw [stoppingBoundFuReal_apply, stoppingBoundFuReal_apply, hinv_eq, lt_div_iff_of_neg hlog_neg]
      have hpos_val : 0 < Real.log (omegaInv (runningHKLFun X) (u k)) / Real.log β_lyap :=
        div_pos_of_neg_of_neg (Real.log_neg hinv_pos hinv_lt) hlog_b_neg
      calc Real.log (omegaInv (runningHKLFun X) (u k))
          = (Real.log (omegaInv (runningHKLFun X) (u k)) / Real.log β_lyap) * Real.log β_lyap :=
            (div_mul_cancel₀ _ hlog_b_neg.ne).symm
        _ < (Real.log (omegaInv (runningHKLFun X) (u k)) / Real.log β_lyap) *
              Real.log (Real.exp (-1)) := mul_lt_mul_of_pos_left hlog_lt hpos_val
  exact ⟨hfun_eq, hβ_lt,
    hcomp_seq (runningOmega1 X) hkl.2.2.2.2.1 hlyap.2.2.1,
    hcomp_seq (runningOmega2 X) hkl.2.2.2.2.2.1 hlyap.2.2.2.1⟩

end RunningLyapComparison

end Papers.arxiv_2509_24689
