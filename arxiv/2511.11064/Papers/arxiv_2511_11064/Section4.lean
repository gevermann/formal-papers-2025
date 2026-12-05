module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Majumder, Nabadwip Sarkar, Molla
   Basir Ahamed, "Differential Operators, Multiple Schwarz Functions, and the Bohr Radius of
   Stable Harmonic Maps", arXiv:2511.11064, https://arxiv.org/abs/2511.11064. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11064.Section2

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.Basic

/-!
# Bohr Radii for Second-Order Differential Operators (`arXiv:2511.11064`, Section 4)

Formalizes Section 4 (`\label{Sec-4}`) of Majumder, Sarkar, and Ahamed (`arXiv:2511.11064`),
including Theorems 4.1–4.4, Remarks 4.1–4.4, and repairs for Section 4 source discrepancies:

* **Theorem 4.1 (`\label{Th-4.1}`, `\eqref{rmp5}` repaired) and Remark 4.1**: `bohrEq4_1`,
  `existsUnique_root_4_1`, `bohrRadius4_1`, `theorem_4_1`, `theorem_4_1_sharpness`, and
  `remark_4_1`. Replaces the convex growth denominator `1 - r^m` in
  `\eqref{rmp5}` with the sharp SHU growth denominator `(1 - r^m)^2`, proving the sharp Bohr
  inequality for both `harmonicCombD` and `harmonicCombScriptD` with extremal Koebe witness.
* **Theorem 4.2 (`\label{Th-4.2}`, `\label{Eq-4.3}`, `\label{rmp6}`) and Remark 4.2**:
  `bohrEq4_2`, `existsUnique_root_4_2`, `bohrRadius4_2`, `theorem_4_2`,
  `theorem_4_2_sharpness`, and `remark_4_2`, proving the SHC linear-combination Bohr inequality
  for both `harmonicCombD` and `harmonicCombScriptD` (repairing the display typo in
  `\eqref{Eq-4.3}`) with extremal half-plane witness `Complex.convexHalfPlaneFun`.
* **Theorem 4.3 (`\label{Th-4.3}`, `\label{Eq-4.6}`, `\label{rmp7}`) and Remark 4.3**:
  `bohrEq4_3`, `bohrEq4_3_two_eq`, `existsUnique_root_4_3`, `bohrRadius4_3`,
  `theorem_4_3_of_tail`, `theorem_4_3_of_tail_sharpness`, `theorem_4_3`,
  `theorem_4_3_sharpness`, and `remark_4_3`. Proves both the arbitrary tail (`1 ≤ N`, restoring
  `\omega_p \in \mathcal{B}_p`) and `N = 2` specializations for `harmonicD2` and
  `harmonicScriptD2` on SHU maps.
* **Theorem 4.4 (`\label{Th-4.4}`, `\label{Eq-4.9}`, `\label{rmp8}`) and Remark 4.4**:
  `bohrEq4_4`, `bohrEq4_4_two_eq`, `existsUnique_root_4_4`, `bohrRadius4_4`,
  `theorem_4_4_of_tail`, `theorem_4_4_of_tail_sharpness`, `theorem_4_4`,
  `theorem_4_4_sharpness`, and `remark_4_4`. Proves both the arbitrary tail (`1 ≤ N`) and
  `N = 2` specializations for `harmonicD2` and `harmonicScriptD2` on SHC maps.
-/

public section

namespace Papers.arxiv_2511_11064

open Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Private monotonicity and boundary-limit helpers -/

section PrivateHelpers

private lemma strictMonoOn_pow_Ico {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun r : ℝ ↦ r ^ m) (Ico 0 1) :=
  fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha.1 (by omega)

private lemma mapsTo_pow_Ico {m : ℕ} (hm : 1 ≤ m) :
    Set.MapsTo (fun r : ℝ ↦ r ^ m) (Ico 0 1) (Ico 0 1) :=
  fun _ hr ↦ ⟨pow_nonneg hr.1 m, pow_lt_one₀ hr.1 hr.2 (by omega)⟩

private lemma tendsto_pow_nhdsLT_one {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun r : ℝ ↦ r ^ m) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [one_pow] using
      ((continuous_pow m).continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using
      pow_lt_one₀ hr.1.le hr.2 (by omega)

private lemma tendsto_inv_one_sub_pow_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ ↦ ((1 - t) ^ k)⁻¹) (𝓝[<] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_self] using
        ((continuous_sub_left (1 : ℝ)).continuousAt (x := (1 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht
  exact ((tendsto_pow_atTop (by omega : k ≠ 0)).comp
    (tendsto_inv_nhdsGT_zero.comp hsub)).congr fun t ↦ by simp [inv_pow]

private lemma continuous_var : Continuous (fun t : ℝ ↦ t) := continuous_id

private lemma tendsto_div_one_sub_pow_atTop_of_continuous {P : ℝ → ℝ} (L : ℝ) {k : ℕ}
    (hP : Continuous P) (hPL : P 1 = L) (hL : 0 < L) (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ ↦ P t / (1 - t) ^ k) (𝓝[<] (1 : ℝ)) atTop := by
  have h1 : Tendsto P (𝓝[<] (1 : ℝ)) (𝓝 L) :=
    hPL ▸ (hP.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [div_eq_mul_inv] using h1.pos_mul_atTop hL (tendsto_inv_one_sub_pow_atTop hk)

private lemma strictMonoOn_convexComb_sub {f₁ f₂ : ℝ → ℝ} {lam : ℝ} (c : ℝ)
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hf₁ : StrictMonoOn f₁ (Ico 0 1))
    (hf₂ : StrictMonoOn f₂ (Ico 0 1)) :
    StrictMonoOn (fun r ↦ (1 - lam) * f₁ r + lam * f₂ r - c) (Ico 0 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hlam.1 with rfl | hpos
  · linarith [hf₁ ha hb hab]
  · linarith [mul_le_mul_of_nonneg_left (hf₁ ha hb hab).le (sub_nonneg.mpr hlam.2),
      mul_lt_mul_of_pos_left (hf₂ ha hb hab) hpos]

private lemma tendsto_convexComb_sub_atTop {f₁ f₂ : ℝ → ℝ} {lam : ℝ} (c : ℝ)
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hf₁_nonneg : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 ≤ f₁ r)
    (hf₁ : Tendsto f₁ (𝓝[<] (1 : ℝ)) atTop) (hf₂ : Tendsto f₂ (𝓝[<] (1 : ℝ)) atTop) :
    Tendsto (fun r ↦ (1 - lam) * f₁ r + lam * f₂ r - c) (𝓝[<] (1 : ℝ)) atTop := by
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
  · exact (hf₁.atTop_add (tendsto_const_nhds (x := -c))).congr fun r ↦ by ring
  · refine tendsto_atTop_mono' _ ?_
      ((hf₂.const_mul_atTop hlam_pos).atTop_add (tendsto_const_nhds (x := -c)))
    filter_upwards [hf₁_nonneg] with r hr
    linarith [mul_nonneg (sub_nonneg.mpr hlam.2) hr]

private lemma tendsto_add_nonneg_sub_atTop {f₁ f₂ : ℝ → ℝ} {c : ℝ}
    (hf₁ : Tendsto f₁ (𝓝[<] (1 : ℝ)) atTop)
    (hf₂_nonneg : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 ≤ f₂ r) :
    Tendsto (fun r ↦ f₁ r + f₂ r - c) (𝓝[<] (1 : ℝ)) atTop := by
  refine tendsto_atTop_mono' _ ?_ (hf₁.atTop_add (tendsto_const_nhds (x := -c)))
  filter_upwards [hf₂_nonneg] with r hr using by linarith

private lemma one_sub_pow_ne_zero_Ico {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    1 - r ^ m ≠ 0 :=
  sub_ne_zero.mpr (pow_lt_one₀ hr.1 hr.2 (by omega)).ne'

private lemma continuousOn_div_one_sub_pow {f : ℝ → ℝ} {m k : ℕ} (hm : 1 ≤ m)
    (hf : ContinuousOn f (Ico 0 1)) :
    ContinuousOn (fun r ↦ f r / (1 - r ^ m) ^ k) (Ico 0 1) :=
  hf.div ((continuousOn_const.sub (continuousOn_pow m)).pow k)
    fun _ hr ↦ pow_ne_zero k (one_sub_pow_ne_zero_Ico hm hr)

private lemma ofReal_pow_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {m : ℕ} (hm : 1 ≤ m) :
    ((r ^ m : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 m)]
  exact pow_lt_one₀ hr0 hr1 (by omega)

private lemma schwarz_ball_of_lt {ω : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hω : Complex.IsSchwarzMapOfOrder k ω) {z : ℂ} (hz1 : ‖z‖ < 1) :
    ‖ω z‖ ≤ ‖z‖ ^ k ∧ ‖z‖ ^ k < 1 ∧ ω z ∈ ball (0 : ℂ) 1 := by
  have hle : ‖ω z‖ ≤ ‖z‖ ^ k := hω.norm_le_norm_pow (mem_ball_zero_iff.mpr hz1)
  have hlt : ‖z‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
  exact ⟨hle, hlt, mem_ball_zero_iff.mpr (hle.trans_lt hlt)⟩

private lemma comb_norm_le {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {a b : ℂ} {A B C : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hC : (1 - lam) * A + lam * B ≤ C) :
    ‖((1 - lam : ℝ) : ℂ) * a + (lam : ℂ) * b‖ ≤ C := calc
  ‖((1 - lam : ℝ) : ℂ) * a + (lam : ℂ) * b‖
      ≤ ‖((1 - lam : ℝ) : ℂ) * a‖ + ‖(lam : ℂ) * b‖ := norm_add_le _ _
  _ = (1 - lam) * ‖a‖ + lam * ‖b‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hlam.2), Real.norm_of_nonneg hlam.1]
  _ ≤ (1 - lam) * A + lam * B := add_le_add
        (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hlam.2))
        (mul_le_mul_of_nonneg_left hb hlam.1)
  _ ≤ C := hC

end PrivateHelpers

/-! ### Theorem 4.1 (Repaired `\eqref{rmp5}`) and Remark 4.1 -/

section Theorem4_1

/-- Bohr-type equation function for a convex combination of a stable harmonic univalent map and
its first-order differential operator, using the sharp SHU growth denominator `(1 - r^m)^2`. -/
noncomputable def bohrEq4_1 (lam : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  (1 - lam) * r ^ m / (1 - r ^ m) ^ 2 + lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 - 1 / 4

/-- Definitional formula for `bohrEq4_1`. -/
theorem bohrEq4_1_def (lam : ℝ) (m : ℕ) : bohrEq4_1 lam m = fun r : ℝ ↦
    (1 - lam) * r ^ m / (1 - r ^ m) ^ 2 + lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 - 1 / 4 :=
  by rfl

/-- Pointwise evaluation formula for `bohrEq4_1`. -/
@[simp, grind =]
theorem bohrEq4_1_apply (lam : ℝ) (m : ℕ) (r : ℝ) : bohrEq4_1 lam m r =
    (1 - lam) * r ^ m / (1 - r ^ m) ^ 2 + lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 - 1 / 4 :=
  by rfl

private lemma bohrEq4_1_continuousOn (lam : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (bohrEq4_1 lam m) (Ico 0 1) := by
  rw [bohrEq4_1_def]
  exact ((continuousOn_div_one_sub_pow hm (continuousOn_const.mul (continuousOn_pow m))).add
    (continuousOn_div_one_sub_pow hm ((continuousOn_const.mul (continuousOn_pow m)).mul
      (continuousOn_const.add (continuousOn_pow m))))).sub continuousOn_const

private lemma bohrEq4_1_strictMonoOn {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) : StrictMonoOn (bohrEq4_1 lam m) (Ico 0 1) := by
  refine (strictMonoOn_convexComb_sub (1 / 4) hlam
    (div_one_sub_sq_strictMono.comp (strictMonoOn_pow_Ico hm) (mapsTo_pow_Ico hm))
    (mul_one_add_div_one_sub_cube_strictMono.comp (strictMonoOn_pow_Ico hm)
      (mapsTo_pow_Ico hm))).congr fun r _ ↦ ?_
  rw [bohrEq4_1_apply]; simp only [Function.comp_def]; ring

private lemma bohrEq4_1_zero (lam : ℝ) {m : ℕ} (hm : 1 ≤ m) : bohrEq4_1 lam m 0 < 0 := by
  rw [bohrEq4_1_apply, zero_pow (by omega)]; norm_num

private lemma bohrEq4_1_tendsto_atTop {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) : Tendsto (bohrEq4_1 lam m) (𝓝[<] (1 : ℝ)) atTop := by
  refine (tendsto_convexComb_sub_atTop (1 / 4) hlam ?_
    ((tendsto_div_one_sub_pow_atTop_of_continuous 1
      continuous_var rfl zero_lt_one (by decide : 1 ≤ 2)).comp
      (tendsto_pow_nhdsLT_one hm))
    ((tendsto_div_one_sub_pow_atTop_of_continuous 2
      (by fun_prop : Continuous fun t : ℝ ↦ t * (1 + t)) (by norm_num) (by norm_num)
      (by decide : 1 ≤ 3)).comp (tendsto_pow_nhdsLT_one hm))).congr
    fun r ↦ by rw [bohrEq4_1_apply]; simp only [Function.comp_def]; ring
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact div_nonneg (pow_nonneg hr.1.le m) (sq_nonneg _)

/-- Existence and uniqueness of a root in `(0, 1)` for `bohrEq4_1 lam m` whenever `lam ∈ [0, 1]`
and `1 ≤ m`. -/
theorem existsUnique_root_4_1 {lam : ℝ} {m : ℕ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧ bohrEq4_1 lam m r = 0 :=
  existsUnique_root_Ioo_of_continuousOn_strictMono (bohrEq4_1_continuousOn lam hm)
    (bohrEq4_1_strictMonoOn hlam hm) (bohrEq4_1_zero lam hm) (bohrEq4_1_tendsto_atTop hlam hm)

/-- Canonical sharp Bohr radius `bohrRadius4_1` in `(0, 1)` for the SHU linear combination
problem. -/
noncomputable def bohrRadius4_1 (lam : ℝ) (m : ℕ) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hm : 1 ≤ m) : ℝ :=
  uniqueRootIoo (bohrEq4_1_continuousOn lam hm) (bohrEq4_1_strictMonoOn hlam hm)
    (bohrEq4_1_zero lam hm) (bohrEq4_1_tendsto_atTop hlam hm)

/-- `bohrRadius4_1` lies in `Set.Ioo 0 1`. -/
theorem bohrRadius4_1_mem_Ioo {lam : ℝ} {m : ℕ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m) :
    bohrRadius4_1 lam m hlam hm ∈ Ioo 0 1 := uniqueRootIoo_mem_Ioo _ _ _ _

/-- `bohrRadius4_1` is a root of `bohrEq4_1`. -/
theorem bohrRadius4_1_eval_eq_zero {lam : ℝ} {m : ℕ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m) :
    bohrEq4_1 lam m (bohrRadius4_1 lam m hlam hm) = 0 := uniqueRootIoo_eval_eq_zero _ _ _ _

/-- Uniqueness characterization of `bohrRadius4_1` among roots in `Set.Ioo 0 1`. -/
theorem bohrRadius4_1_eq_of_eq_zero {lam : ℝ} {m : ℕ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m)
    {r : ℝ} (hr : r ∈ Ioo 0 1) (hGr : bohrEq4_1 lam m r = 0) :
    bohrRadius4_1 lam m hlam hm = r := uniqueRootIoo_eq_of_eq_zero _ _ _ _ hr hGr

/-- Sharp Bohr-type inequality for `harmonicCombD` and `harmonicCombScriptD` of a stable
harmonic univalent mapping evaluated on a Schwarz map of order `m`. -/
theorem theorem_4_1 {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    {ωm : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m) (hωm : Complex.IsSchwarzMapOfOrder m ωm)
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius4_1 lam m hlam hm) :
    ‖harmonicCombD lam f (ωm z)‖ ≤ boundaryDist f ∧
      ‖harmonicCombScriptD lam f (ωm z)‖ ≤ boundaryDist f := by
  have hr1 : ‖z‖ < 1 := hz.trans_lt (bohrRadius4_1_mem_Ioo hlam hm).2
  obtain ⟨hωm_le, hrm1, hωm_ball⟩ := schwarz_ball_of_lt hm hωm hr1
  have hf_le : ‖f (ωm z)‖ ≤ ‖z‖ ^ m / (1 - ‖z‖ ^ m) ^ 2 :=
    ((lemma_2_3_i hf).1 (ωm z) hωm_ball).2.trans
      (div_one_sub_sq_mono (norm_nonneg _) hωm_le hrm1)
  have hG : bohrEq4_1 lam m ‖z‖ ≤ 0 :=
    uniqueRootIoo_le_zero_of_le (bohrEq4_1_continuousOn lam hm) (bohrEq4_1_strictMonoOn hlam hm)
      (bohrEq4_1_zero lam hm) (bohrEq4_1_tendsto_atTop hlam hm) (norm_nonneg z) hz
  rw [bohrEq4_1_apply] at hG
  have hq := quarter_le_boundaryDist_of_shu hf
  have hC : (1 - lam) * (‖z‖ ^ m / (1 - ‖z‖ ^ m) ^ 2) +
      lam * (‖z‖ ^ m * (1 + ‖z‖ ^ m) / (1 - ‖z‖ ^ m) ^ 3) ≤ boundaryDist f := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc]; linarith
  refine ⟨?_, ?_⟩
  · rw [harmonicCombD_apply]
    exact comb_norm_le hlam hf_le ((norm_harmonicD_le_of_shu hf hωm_ball).trans
      (mul_one_add_div_one_sub_cube_mono (norm_nonneg _) hωm_le hrm1)) hC
  · rw [harmonicCombScriptD_apply]
    exact comb_norm_le hlam hf_le ((norm_harmonicScriptD_le_of_shu hf hωm_ball).trans
      (mul_one_add_div_one_sub_cube_mono (norm_nonneg _) hωm_le hrm1)) hC

/-- Sharpness of `bohrRadius4_1` attained at `Complex.koebeFun` and `z ↦ z ^ m`. -/
theorem theorem_4_1_sharpness {lam : ℝ} {m : ℕ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m)
    {r : ℝ} (hr : bohrRadius4_1 lam m hlam hm < r) (hr1 : r < 1) :
    Complex.IsStableHarmonicUnivalent Complex.koebeFun ∧
      Complex.IsSchwarzMapOfOrder m (fun z : ℂ ↦ z ^ m) ∧ ‖(r : ℂ)‖ = r ∧
      boundaryDist Complex.koebeFun <
        ‖harmonicCombD lam Complex.koebeFun ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ ∧
      boundaryDist Complex.koebeFun <
        ‖harmonicCombScriptD lam Complex.koebeFun ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ := by
  have hr0 : 0 < r := (bohrRadius4_1_mem_Ioo hlam hm).1.trans hr
  have hball : ((r ^ m : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := ofReal_pow_mem_ball hr0.le hr1 hm
  have hpos : 0 < bohrEq4_1 lam m r :=
    uniqueRootIoo_pos_of_gt (bohrEq4_1_continuousOn lam hm) (bohrEq4_1_strictMonoOn hlam hm)
      (bohrEq4_1_zero lam hm) (bohrEq4_1_tendsto_atTop hlam hm) hr hr1
  let val : ℝ :=
    (1 - lam) * r ^ m / (1 - r ^ m) ^ 2 + lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3
  have hval_nonneg : 0 ≤ val := by
    have := pow_nonneg hr0.le m
    have hsub : 0 ≤ 1 - r ^ m := sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)
    have := hlam.1; have := sub_nonneg.mpr hlam.2; dsimp [val]; positivity
  have hval_gt : (1 / 4 : ℝ) < val := by dsimp [val]; rw [bohrEq4_1_apply] at hpos; linarith
  have hcombD : harmonicCombD lam Complex.koebeFun ((fun z : ℂ ↦ z ^ m) (r : ℂ)) = (val : ℂ) := by
    dsimp only; rw [← Complex.ofReal_pow, harmonicCombD_koebeFun lam hball]
    dsimp [val]; push_cast; ring
  have hcombSD :
      harmonicCombScriptD lam Complex.koebeFun ((fun z : ℂ ↦ z ^ m) (r : ℂ)) = (val : ℂ) := by
    dsimp only; rw [← Complex.ofReal_pow, harmonicCombScriptD_koebeFun lam hball]
    dsimp [val]; push_cast; ring
  refine ⟨Complex.isStableHarmonicUnivalent_koebeFun, Complex.isSchwarzMapOfOrder_pow hm,
    by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le], ?_, ?_⟩
  · rwa [boundaryDist_koebeFun, hcombD, Complex.norm_real, Real.norm_of_nonneg hval_nonneg]
  · rwa [boundaryDist_koebeFun, hcombSD, Complex.norm_real, Real.norm_of_nonneg hval_nonneg]

/-- Specialization to `m = 1` and `ωm = id`. -/
theorem remark_4_1 {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius4_1 lam 1 hlam le_rfl) :
    ‖harmonicCombD lam f z‖ ≤ boundaryDist f ∧
      ‖harmonicCombScriptD lam f z‖ ≤ boundaryDist f :=
  theorem_4_1 hf le_rfl Complex.isSchwarzMapOfOrder_id hlam hz

end Theorem4_1

/-! ### Theorem 4.2 (`\label{Th-4.2}`, `\eqref{Eq-4.3}`, `\label{rmp6}`) and Remark 4.2 -/

section Theorem4_2

/-- Bohr-type equation function for a convex combination of a stable harmonic convex map and
its first-order differential operator. -/
noncomputable def bohrEq4_2 (lam : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  (1 - lam) * r ^ m / (1 - r ^ m) + lam * r ^ m / (1 - r ^ m) ^ 2 - 1 / 2

/-- Definitional formula for `bohrEq4_2`. -/
theorem bohrEq4_2_def (lam : ℝ) (m : ℕ) : bohrEq4_2 lam m = fun r : ℝ ↦
    (1 - lam) * r ^ m / (1 - r ^ m) + lam * r ^ m / (1 - r ^ m) ^ 2 - 1 / 2 := by rfl

/-- Pointwise evaluation formula for `bohrEq4_2`. -/
@[simp, grind =]
theorem bohrEq4_2_apply (lam : ℝ) (m : ℕ) (r : ℝ) : bohrEq4_2 lam m r =
    (1 - lam) * r ^ m / (1 - r ^ m) + lam * r ^ m / (1 - r ^ m) ^ 2 - 1 / 2 := by rfl

private lemma bohrEq4_2_continuousOn (lam : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (bohrEq4_2 lam m) (Ico 0 1) := by
  rw [bohrEq4_2_def]
  have h1 : ContinuousOn (fun r : ℝ ↦ (1 - lam) * r ^ m / (1 - r ^ m)) (Ico 0 1) := by
    simpa only [pow_one, Pi.mul_apply] using
      continuousOn_div_one_sub_pow (k := 1) hm (continuousOn_const.mul (continuousOn_pow m))
  exact (h1.add (continuousOn_div_one_sub_pow hm
    (continuousOn_const.mul (continuousOn_pow m)))).sub continuousOn_const

private lemma bohrEq4_2_strictMonoOn {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) : StrictMonoOn (bohrEq4_2 lam m) (Ico 0 1) := by
  refine (strictMonoOn_convexComb_sub (1 / 2) hlam
    (div_one_sub_strictMono.comp (strictMonoOn_pow_Ico hm) (mapsTo_pow_Ico hm))
    (div_one_sub_sq_strictMono.comp (strictMonoOn_pow_Ico hm) (mapsTo_pow_Ico hm))).congr
    fun r _ ↦ ?_
  rw [bohrEq4_2_apply]; simp only [Function.comp_def]; ring

private lemma bohrEq4_2_zero (lam : ℝ) {m : ℕ} (hm : 1 ≤ m) : bohrEq4_2 lam m 0 < 0 := by
  rw [bohrEq4_2_apply, zero_pow (by omega)]; norm_num

private lemma bohrEq4_2_tendsto_atTop {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) : Tendsto (bohrEq4_2 lam m) (𝓝[<] (1 : ℝ)) atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ t / (1 - t)) (𝓝[<] (1 : ℝ)) atTop := by
    simpa only [pow_one] using tendsto_div_one_sub_pow_atTop_of_continuous 1
      continuous_var rfl zero_lt_one (by decide : 1 ≤ 1)
  refine (tendsto_convexComb_sub_atTop (1 / 2) hlam ?_ (h1.comp (tendsto_pow_nhdsLT_one hm))
    ((tendsto_div_one_sub_pow_atTop_of_continuous 1
      continuous_var rfl zero_lt_one (by decide : 1 ≤ 2)).comp
      (tendsto_pow_nhdsLT_one hm))).congr fun r ↦ by
    rw [bohrEq4_2_apply]; simp only [Function.comp_def]; ring
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact div_nonneg (pow_nonneg hr.1.le m) (sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le))

/-- Existence and uniqueness of a root in `(0, 1)` for `bohrEq4_2 lam m` whenever `lam ∈ [0, 1]`
and `1 ≤ m`. -/
theorem existsUnique_root_4_2 {lam : ℝ} {m : ℕ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧ bohrEq4_2 lam m r = 0 :=
  existsUnique_root_Ioo_of_continuousOn_strictMono (bohrEq4_2_continuousOn lam hm)
    (bohrEq4_2_strictMonoOn hlam hm) (bohrEq4_2_zero lam hm) (bohrEq4_2_tendsto_atTop hlam hm)

/-- Canonical sharp Bohr radius `bohrRadius4_2` in `(0, 1)` for the SHC linear combination
problem. -/
noncomputable def bohrRadius4_2 (lam : ℝ) (m : ℕ) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hm : 1 ≤ m) : ℝ :=
  uniqueRootIoo (bohrEq4_2_continuousOn lam hm) (bohrEq4_2_strictMonoOn hlam hm)
    (bohrEq4_2_zero lam hm) (bohrEq4_2_tendsto_atTop hlam hm)

/-- `bohrRadius4_2` lies in `Set.Ioo 0 1`. -/
theorem bohrRadius4_2_mem_Ioo {lam : ℝ} {m : ℕ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m) :
    bohrRadius4_2 lam m hlam hm ∈ Ioo 0 1 := uniqueRootIoo_mem_Ioo _ _ _ _

/-- `bohrRadius4_2` is a root of `bohrEq4_2`. -/
theorem bohrRadius4_2_eval_eq_zero {lam : ℝ} {m : ℕ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m) :
    bohrEq4_2 lam m (bohrRadius4_2 lam m hlam hm) = 0 := uniqueRootIoo_eval_eq_zero _ _ _ _

/-- Uniqueness characterization of `bohrRadius4_2` among roots in `Set.Ioo 0 1`. -/
theorem bohrRadius4_2_eq_of_eq_zero {lam : ℝ} {m : ℕ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m)
    {r : ℝ} (hr : r ∈ Ioo 0 1) (hGr : bohrEq4_2 lam m r = 0) :
    bohrRadius4_2 lam m hlam hm = r := uniqueRootIoo_eq_of_eq_zero _ _ _ _ hr hGr

/-- Sharp Bohr-type inequality for `harmonicCombD` and `harmonicCombScriptD` of a stable
harmonic convex mapping evaluated on a Schwarz map of order `m`. -/
theorem theorem_4_2 {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    {ωm : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m) (hωm : Complex.IsSchwarzMapOfOrder m ωm)
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius4_2 lam m hlam hm) :
    ‖harmonicCombD lam f (ωm z)‖ ≤ boundaryDist f ∧
      ‖harmonicCombScriptD lam f (ωm z)‖ ≤ boundaryDist f := by
  have hr1 : ‖z‖ < 1 := hz.trans_lt (bohrRadius4_2_mem_Ioo hlam hm).2
  obtain ⟨hωm_le, hrm1, hωm_ball⟩ := schwarz_ball_of_lt hm hωm hr1
  have hf_le : ‖f (ωm z)‖ ≤ ‖z‖ ^ m / (1 - ‖z‖ ^ m) :=
    ((lemma_2_3_ii hf).1 (ωm z) hωm_ball).2.trans (div_one_sub_mono (norm_nonneg _) hωm_le hrm1)
  have hG : bohrEq4_2 lam m ‖z‖ ≤ 0 :=
    uniqueRootIoo_le_zero_of_le (bohrEq4_2_continuousOn lam hm) (bohrEq4_2_strictMonoOn hlam hm)
      (bohrEq4_2_zero lam hm) (bohrEq4_2_tendsto_atTop hlam hm) (norm_nonneg z) hz
  rw [bohrEq4_2_apply] at hG
  have hhalf := half_le_boundaryDist_of_shc hf
  have hC : (1 - lam) * (‖z‖ ^ m / (1 - ‖z‖ ^ m)) +
      lam * (‖z‖ ^ m / (1 - ‖z‖ ^ m) ^ 2) ≤ boundaryDist f := by
    rw [← mul_div_assoc, ← mul_div_assoc]; linarith
  refine ⟨?_, ?_⟩
  · rw [harmonicCombD_apply]
    exact comb_norm_le hlam hf_le ((norm_harmonicD_le_of_shc hf hωm_ball).trans
      (div_one_sub_sq_mono (norm_nonneg _) hωm_le hrm1)) hC
  · rw [harmonicCombScriptD_apply]
    exact comb_norm_le hlam hf_le ((norm_harmonicScriptD_le_of_shc hf hωm_ball).trans
      (div_one_sub_sq_mono (norm_nonneg _) hωm_le hrm1)) hC

/-- Sharpness of `bohrRadius4_2` attained at `Complex.convexHalfPlaneFun` and `z ↦ z ^ m`. -/
theorem theorem_4_2_sharpness {lam : ℝ} {m : ℕ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m)
    {r : ℝ} (hr : bohrRadius4_2 lam m hlam hm < r) (hr1 : r < 1) :
    Complex.IsStableHarmonicConvex Complex.convexHalfPlaneFun ∧
      Complex.IsSchwarzMapOfOrder m (fun z : ℂ ↦ z ^ m) ∧ ‖(r : ℂ)‖ = r ∧
      boundaryDist Complex.convexHalfPlaneFun <
        ‖harmonicCombD lam Complex.convexHalfPlaneFun ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ ∧
      boundaryDist Complex.convexHalfPlaneFun <
        ‖harmonicCombScriptD lam Complex.convexHalfPlaneFun
          ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ := by
  have hr0 : 0 < r := (bohrRadius4_2_mem_Ioo hlam hm).1.trans hr
  have hball : ((r ^ m : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := ofReal_pow_mem_ball hr0.le hr1 hm
  have hpos : 0 < bohrEq4_2 lam m r :=
    uniqueRootIoo_pos_of_gt (bohrEq4_2_continuousOn lam hm) (bohrEq4_2_strictMonoOn hlam hm)
      (bohrEq4_2_zero lam hm) (bohrEq4_2_tendsto_atTop hlam hm) hr hr1
  let val : ℝ := (1 - lam) * r ^ m / (1 - r ^ m) + lam * r ^ m / (1 - r ^ m) ^ 2
  have hval_nonneg : 0 ≤ val := by
    have := pow_nonneg hr0.le m
    have hsub : 0 ≤ 1 - r ^ m := sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)
    have := hlam.1; have := sub_nonneg.mpr hlam.2; dsimp [val]; positivity
  have hval_gt : (1 / 2 : ℝ) < val := by dsimp [val]; rw [bohrEq4_2_apply] at hpos; linarith
  have hcombD :
      harmonicCombD lam Complex.convexHalfPlaneFun ((fun z : ℂ ↦ z ^ m) (r : ℂ)) = (val : ℂ) := by
    dsimp only; rw [← Complex.ofReal_pow, harmonicCombD_convexHalfPlaneFun lam hball]
    dsimp [val]; push_cast; rfl
  have hcombSD :
      harmonicCombScriptD lam Complex.convexHalfPlaneFun ((fun z : ℂ ↦ z ^ m) (r : ℂ)) =
        (val : ℂ) := by
    dsimp only; rw [← Complex.ofReal_pow, harmonicCombScriptD_convexHalfPlaneFun lam hball]
    dsimp [val]; push_cast; rfl
  refine ⟨Complex.isStableHarmonicConvex_convexHalfPlaneFun, Complex.isSchwarzMapOfOrder_pow hm,
    by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le], ?_, ?_⟩
  · rwa [boundaryDist_convexHalfPlaneFun, hcombD, Complex.norm_real,
      Real.norm_of_nonneg hval_nonneg]
  · rwa [boundaryDist_convexHalfPlaneFun, hcombSD, Complex.norm_real,
      Real.norm_of_nonneg hval_nonneg]

/-- Specialization to `m = 1` and `ωm = id`. -/
theorem remark_4_2 {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius4_2 lam 1 hlam le_rfl) :
    ‖harmonicCombD lam f z‖ ≤ boundaryDist f ∧
      ‖harmonicCombScriptD lam f z‖ ≤ boundaryDist f :=
  theorem_4_2 hf le_rfl Complex.isSchwarzMapOfOrder_id hlam hz

end Theorem4_2

/-! ### Theorem 4.3 (`\label{Th-4.3}`, `\eqref{Eq-4.6}`, `\eqref{rmp7}`) and Remark 4.3 -/

section Theorem4_3

/-- Bohr-type equation function for the second-order differential operator and tail Bohr majorant
of a stable harmonic univalent map. -/
noncomputable def bohrEq4_3 (N m p : ℕ) (r : ℝ) : ℝ :=
  r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4 +
    r ^ (p * N) * (N + r ^ p - N * r ^ p) / (1 - r ^ p) ^ 2 - 1 / 4

/-- Definitional formula for `bohrEq4_3`. -/
theorem bohrEq4_3_def (N m p : ℕ) : bohrEq4_3 N m p = fun r : ℝ ↦
    r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4 +
      r ^ (p * N) * (N + r ^ p - N * r ^ p) / (1 - r ^ p) ^ 2 - 1 / 4 := by rfl

/-- Pointwise evaluation formula for `bohrEq4_3`. -/
@[simp, grind =]
theorem bohrEq4_3_apply (N m p : ℕ) (r : ℝ) : bohrEq4_3 N m p r =
    r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4 +
      r ^ (p * N) * (N + r ^ p - N * r ^ p) / (1 - r ^ p) ^ 2 - 1 / 4 := by rfl

/-- Algebraic simplification of `bohrEq4_3` at tail index `N = 2`. -/
theorem bohrEq4_3_two_eq (m p : ℕ) (r : ℝ) : bohrEq4_3 2 m p r =
    r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4 +
      (2 * r ^ (2 * p) - r ^ (3 * p)) / (1 - r ^ p) ^ 2 - 1 / 4 := by
  rw [bohrEq4_3_apply]; push_cast; congr 2
  rw [show p * 2 = 2 * p by omega, show r ^ (2 * p) * (2 + r ^ p - 2 * r ^ p) =
    2 * r ^ (2 * p) - r ^ (2 * p) * r ^ p by ring, ← pow_add,
    show 2 * p + p = 3 * p by omega]

private lemma bohrEq4_3_eq_comp (N m p : ℕ) (r : ℝ) : bohrEq4_3 N m p r =
    (r ^ m * (1 + 4 * r ^ m + (r ^ m) ^ 2) / (1 - r ^ m) ^ 4) +
      ((r ^ p) ^ N * (N + r ^ p - N * r ^ p) / (1 - r ^ p) ^ 2) - 1 / 4 := by
  rw [bohrEq4_3_apply, ← pow_mul, ← pow_mul, mul_comm m 2]

private lemma bohrEq4_3_continuousOn (N : ℕ) {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ContinuousOn (bohrEq4_3 N m p) (Ico 0 1) := by
  rw [bohrEq4_3_def]
  exact ((continuousOn_div_one_sub_pow hm ((continuousOn_pow m).mul ((continuousOn_const.add
      (continuousOn_const.mul (continuousOn_pow m))).add (continuousOn_pow (2 * m))))).add
    (continuousOn_div_one_sub_pow hp ((continuousOn_pow (p * N)).mul ((continuousOn_const.add
      (continuousOn_pow p)).sub (continuousOn_const.mul (continuousOn_pow p)))))).sub
    continuousOn_const

private lemma bohrEq4_3_strictMonoOn {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    StrictMonoOn (bohrEq4_3 N m p) (Ico 0 1) := fun a ha b hb hab ↦ by
  rw [bohrEq4_3_eq_comp, bohrEq4_3_eq_comp]
  have h1 := mul_poly_div_one_sub_four_strictMono.comp (strictMonoOn_pow_Ico hm)
    (mapsTo_pow_Ico hm) ha hb hab
  have h2 := (tail_shu_strictMono hN).comp (strictMonoOn_pow_Ico hp)
    (mapsTo_pow_Ico hp) ha hb hab
  dsimp only [Function.comp_def] at h1 h2; linarith

private lemma bohrEq4_3_zero {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrEq4_3 N m p 0 < 0 := by
  have hpm : 0 < p * N := Nat.mul_pos hp hN
  rw [bohrEq4_3_apply, zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)]; norm_num

private lemma bohrEq4_3_tendsto_atTop {N m p : ℕ} (hm : 1 ≤ m) :
    Tendsto (bohrEq4_3 N m p) (𝓝[<] (1 : ℝ)) atTop := by
  refine (tendsto_add_nonneg_sub_atTop
    ((tendsto_div_one_sub_pow_atTop_of_continuous 6
      (by fun_prop : Continuous fun t : ℝ ↦ t * (1 + 4 * t + t ^ 2))
      (by norm_num) (by norm_num) (by decide : 1 ≤ 4)).comp
      (tendsto_pow_nhdsLT_one hm)) ?_).congr fun r ↦ (bohrEq4_3_eq_comp N m p r).symm
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hrp0 : 0 ≤ r ^ p := pow_nonneg hr.1.le p
  have hmul : (N : ℝ) * r ^ p ≤ (N : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left (pow_le_one₀ hr.1.le hr.2.le) (Nat.cast_nonneg N)
  exact div_nonneg (mul_nonneg (pow_nonneg hrp0 N) (by linarith)) (sq_nonneg _)

/-- Existence and uniqueness of a root in `(0, 1)` for `bohrEq4_3 N m p` whenever `1 ≤ N`,
`1 ≤ m`, and `1 ≤ p`. -/
theorem existsUnique_root_4_3 {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧ bohrEq4_3 N m p r = 0 :=
  existsUnique_root_Ioo_of_continuousOn_strictMono (bohrEq4_3_continuousOn N hm hp)
    (bohrEq4_3_strictMonoOn hN hm hp) (bohrEq4_3_zero hN hm hp) (bohrEq4_3_tendsto_atTop hm)

/-- Canonical sharp Bohr radius `bohrRadius4_3` in `(0, 1)` for the second-order SHU problem with
tail index `1 ≤ N`. -/
noncomputable def bohrRadius4_3 (N m p : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) : ℝ :=
  uniqueRootIoo (bohrEq4_3_continuousOn N hm hp) (bohrEq4_3_strictMonoOn hN hm hp)
    (bohrEq4_3_zero hN hm hp) (bohrEq4_3_tendsto_atTop hm)

/-- `bohrRadius4_3` lies in `Set.Ioo 0 1`. -/
theorem bohrRadius4_3_mem_Ioo {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrRadius4_3 N m p hN hm hp ∈ Ioo 0 1 := uniqueRootIoo_mem_Ioo _ _ _ _

/-- `bohrRadius4_3` is a root of `bohrEq4_3`. -/
theorem bohrRadius4_3_eval_eq_zero {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrEq4_3 N m p (bohrRadius4_3 N m p hN hm hp) = 0 := uniqueRootIoo_eval_eq_zero _ _ _ _

/-- Uniqueness characterization of `bohrRadius4_3` among roots in `Set.Ioo 0 1`. -/
theorem bohrRadius4_3_eq_of_eq_zero {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p)
    {r : ℝ} (hr : r ∈ Ioo 0 1) (hGr : bohrEq4_3 N m p r = 0) :
    bohrRadius4_3 N m p hN hm hp = r := uniqueRootIoo_eq_of_eq_zero _ _ _ _ hr hGr

/-- Sharp Bohr-type inequality for `harmonicD2` and `harmonicScriptD2` combined with the tail
Bohr majorant `tailMajorantPair h g N` (`1 ≤ N`) for a stable harmonic univalent map. -/
theorem theorem_4_3_of_tail {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {ωm ωp : ℂ → ℂ} {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hωm : Complex.IsSchwarzMapOfOrder m ωm) (hωp : Complex.IsSchwarzMapOfOrder p ωp)
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius4_3 N m p hN hm hp) :
    ‖harmonicD2 f (ωm z)‖ + tailMajorantPair h g N ‖ωp z‖ ≤ boundaryDist f ∧
      ‖harmonicScriptD2 f (ωm z)‖ + tailMajorantPair h g N ‖ωp z‖ ≤ boundaryDist f := by
  have hr1 : ‖z‖ < 1 := hz.trans_lt (bohrRadius4_3_mem_Ioo hN hm hp).2
  obtain ⟨hωm_le, hrm1, hωm_ball⟩ := schwarz_ball_of_lt hm hωm hr1
  obtain ⟨hωp_le, hrp1, _⟩ := schwarz_ball_of_lt hp hωp hr1
  have htail_le := (tailMajorantPair_mono hh hg N (norm_nonneg _) hωp_le hrp1).trans
    (tailMajorantPair_le_of_shu hf hh hg hg0 hfg N (pow_nonneg (norm_nonneg z) p) hrp1)
  have hG : bohrEq4_3 N m p ‖z‖ ≤ 0 :=
    uniqueRootIoo_le_zero_of_le (bohrEq4_3_continuousOn N hm hp) (bohrEq4_3_strictMonoOn hN hm hp)
      (bohrEq4_3_zero hN hm hp) (bohrEq4_3_tendsto_atTop hm) (norm_nonneg z) hz
  rw [bohrEq4_3_eq_comp] at hG
  have hq : (1 / 4 : ℝ) ≤ boundaryDist f := quarter_le_boundaryDist_of_shu hf
  refine ⟨?_, ?_⟩
  · linarith [(norm_harmonicD2_le_of_shu hf hωm_ball).trans
      (mul_poly_div_one_sub_four_mono (norm_nonneg _) hωm_le hrm1)]
  · linarith [(norm_harmonicScriptD2_le_of_shu hf hωm_ball).trans
      (mul_poly_div_one_sub_four_mono (norm_nonneg _) hωm_le hrm1)]

/-- Sharpness of `bohrRadius4_3` attained at `Complex.koebeFun` with `ωm = (· ^ m)` and
`ωp = (· ^ p)`. -/
theorem theorem_4_3_of_tail_sharpness {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p)
    {r : ℝ} (hr : bohrRadius4_3 N m p hN hm hp < r) (hr1 : r < 1) :
    Complex.IsStableHarmonicUnivalent Complex.koebeFun ∧
      AnalyticOnNhd ℂ Complex.koebeFun (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) ∧
      (fun _ : ℂ ↦ (0 : ℂ)) 0 = 0 ∧
      Set.EqOn Complex.koebeFun
        (fun w ↦ Complex.koebeFun w + conj ((fun _ : ℂ ↦ (0 : ℂ)) w)) (ball (0 : ℂ) 1) ∧
      Complex.IsSchwarzMapOfOrder m (fun z : ℂ ↦ z ^ m) ∧
      Complex.IsSchwarzMapOfOrder p (fun z : ℂ ↦ z ^ p) ∧ ‖(r : ℂ)‖ = r ∧
      boundaryDist Complex.koebeFun <
        ‖harmonicD2 Complex.koebeFun ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ +
          tailMajorantPair Complex.koebeFun (fun _ : ℂ ↦ 0) N ‖(fun z : ℂ ↦ z ^ p) (r : ℂ)‖ ∧
      boundaryDist Complex.koebeFun <
        ‖harmonicScriptD2 Complex.koebeFun ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ +
          tailMajorantPair Complex.koebeFun (fun _ : ℂ ↦ 0) N
            ‖(fun z : ℂ ↦ z ^ p) (r : ℂ)‖ := by
  have hr0 : 0 < r := (bohrRadius4_3_mem_Ioo hN hm hp).1.trans hr
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hball_m : ((r ^ m : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := ofReal_pow_mem_ball hr0.le hr1 hm
  have hpos : 0 < bohrEq4_3 N m p r :=
    uniqueRootIoo_pos_of_gt (bohrEq4_3_continuousOn N hm hp) (bohrEq4_3_strictMonoOn hN hm hp)
      (bohrEq4_3_zero hN hm hp) (bohrEq4_3_tendsto_atTop hm) hr hr1
  rw [bohrEq4_3_eq_comp] at hpos
  let v1 : ℝ := r ^ m * (1 + 4 * r ^ m + (r ^ m) ^ 2) / (1 - r ^ m) ^ 4
  have hv1_nonneg : 0 ≤ v1 := by have := pow_nonneg hr0.le m; dsimp [v1]; positivity
  have hD2_val : harmonicD2 Complex.koebeFun ((fun z : ℂ ↦ z ^ m) (r : ℂ)) = (v1 : ℂ) := by
    dsimp only; rw [← Complex.ofReal_pow, harmonicD2_koebeFun hball_m]; dsimp [v1]; push_cast; rfl
  have hSD2_val :
      harmonicScriptD2 Complex.koebeFun ((fun z : ℂ ↦ z ^ m) (r : ℂ)) = (v1 : ℂ) := by
    dsimp only; rw [← Complex.ofReal_pow, harmonicScriptD2_koebeFun hball_m]
    dsimp [v1]; push_cast; rfl
  have htail_val : tailMajorantPair Complex.koebeFun (fun _ : ℂ ↦ 0) N
        ‖(fun z : ℂ ↦ z ^ p) (r : ℂ)‖ =
      (r ^ p) ^ N * (N + r ^ p - N * r ^ p) / (1 - r ^ p) ^ 2 := by
    dsimp only; rw [norm_pow, hnorm_r, tailMajorantPair_koebeFun N (pow_nonneg hr0.le p)
      (pow_lt_one₀ hr0.le hr1 (by omega))]
  have hgt : (1 / 4 : ℝ) < v1 + (r ^ p) ^ N * (N + r ^ p - N * r ^ p) / (1 - r ^ p) ^ 2 := by
    dsimp [v1]; linarith
  refine ⟨Complex.isStableHarmonicUnivalent_koebeFun,
    Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball, analyticOnNhd_const,
    rfl, fun _ _ ↦ by simp, Complex.isSchwarzMapOfOrder_pow hm,
    Complex.isSchwarzMapOfOrder_pow hp, hnorm_r, ?_, ?_⟩
  · rwa [boundaryDist_koebeFun, hD2_val, htail_val, Complex.norm_real,
      Real.norm_of_nonneg hv1_nonneg]
  · rwa [boundaryDist_koebeFun, hSD2_val, htail_val, Complex.norm_real,
      Real.norm_of_nonneg hv1_nonneg]

/-- Exact `N = 2` specialization of the second-order SHU Bohr inequality. -/
theorem theorem_4_3 {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {ωm ωp : ℂ → ℂ} {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hωm : Complex.IsSchwarzMapOfOrder m ωm) (hωp : Complex.IsSchwarzMapOfOrder p ωp)
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius4_3 2 m p (by decide) hm hp) :
    ‖harmonicD2 f (ωm z)‖ + tailMajorantPair h g 2 ‖ωp z‖ ≤ boundaryDist f ∧
      ‖harmonicScriptD2 f (ωm z)‖ + tailMajorantPair h g 2 ‖ωp z‖ ≤ boundaryDist f :=
  theorem_4_3_of_tail hf hh hg hg0 hfg (by decide) hm hp hωm hωp hz

/-- Sharpness of the `N = 2` second-order SHU Bohr inequality at `Complex.koebeFun`. -/
theorem theorem_4_3_sharpness {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    {r : ℝ} (hr : bohrRadius4_3 2 m p (by decide) hm hp < r) (hr1 : r < 1) :
    Complex.IsStableHarmonicUnivalent Complex.koebeFun ∧
      AnalyticOnNhd ℂ Complex.koebeFun (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) ∧
      (fun _ : ℂ ↦ (0 : ℂ)) 0 = 0 ∧
      Set.EqOn Complex.koebeFun
        (fun w ↦ Complex.koebeFun w + conj ((fun _ : ℂ ↦ (0 : ℂ)) w)) (ball (0 : ℂ) 1) ∧
      Complex.IsSchwarzMapOfOrder m (fun z : ℂ ↦ z ^ m) ∧
      Complex.IsSchwarzMapOfOrder p (fun z : ℂ ↦ z ^ p) ∧ ‖(r : ℂ)‖ = r ∧
      boundaryDist Complex.koebeFun <
        ‖harmonicD2 Complex.koebeFun ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ +
          tailMajorantPair Complex.koebeFun (fun _ : ℂ ↦ 0) 2 ‖(fun z : ℂ ↦ z ^ p) (r : ℂ)‖ ∧
      boundaryDist Complex.koebeFun <
        ‖harmonicScriptD2 Complex.koebeFun ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ +
          tailMajorantPair Complex.koebeFun (fun _ : ℂ ↦ 0) 2
            ‖(fun z : ℂ ↦ z ^ p) (r : ℂ)‖ :=
  theorem_4_3_of_tail_sharpness (by decide) hm hp hr hr1

/-- Specialization to `m = 1`, `p = 1`, `ωm = id`, and `ωp = id`. -/
theorem remark_4_3 {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius4_3 2 1 1 (by decide) le_rfl le_rfl) :
    ‖harmonicD2 f z‖ + tailMajorantPair h g 2 ‖z‖ ≤ boundaryDist f ∧
      ‖harmonicScriptD2 f z‖ + tailMajorantPair h g 2 ‖z‖ ≤ boundaryDist f :=
  theorem_4_3 hf hh hg hg0 hfg le_rfl le_rfl Complex.isSchwarzMapOfOrder_id
    Complex.isSchwarzMapOfOrder_id hz

end Theorem4_3

/-! ### Theorem 4.4 (`\label{Th-4.4}`, `\eqref{Eq-4.9}`, `\eqref{rmp8}`) and Remark 4.4 -/

section Theorem4_4

/-- Bohr-type equation function for the second-order differential operator and tail Bohr majorant
of a stable harmonic convex map. -/
noncomputable def bohrEq4_4 (N m p : ℕ) (r : ℝ) : ℝ :=
  r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 + r ^ (p * N) / (1 - r ^ p) - 1 / 2

/-- Definitional formula for `bohrEq4_4`. -/
theorem bohrEq4_4_def (N m p : ℕ) : bohrEq4_4 N m p = fun r : ℝ ↦
    r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 + r ^ (p * N) / (1 - r ^ p) - 1 / 2 := by rfl

/-- Pointwise evaluation formula for `bohrEq4_4`. -/
@[simp, grind =]
theorem bohrEq4_4_apply (N m p : ℕ) (r : ℝ) : bohrEq4_4 N m p r =
    r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 + r ^ (p * N) / (1 - r ^ p) - 1 / 2 := by rfl

/-- Algebraic simplification of `bohrEq4_4` at tail index `N = 2`. -/
theorem bohrEq4_4_two_eq (m p : ℕ) (r : ℝ) : bohrEq4_4 2 m p r =
    r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 + r ^ (2 * p) / (1 - r ^ p) - 1 / 2 := by
  rw [bohrEq4_4_apply, mul_comm p 2]

private lemma bohrEq4_4_eq_comp (N m p : ℕ) (r : ℝ) : bohrEq4_4 N m p r =
    (r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3) + ((r ^ p) ^ N / (1 - r ^ p)) - 1 / 2 := by
  rw [bohrEq4_4_apply, ← pow_mul]

private lemma bohrEq4_4_continuousOn (N : ℕ) {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ContinuousOn (bohrEq4_4 N m p) (Ico 0 1) := by
  rw [bohrEq4_4_def]
  exact ((continuousOn_div_one_sub_pow hm ((continuousOn_pow m).mul
      (continuousOn_const.add (continuousOn_pow m)))).add
    (by simpa only [pow_one] using
      continuousOn_div_one_sub_pow (k := 1) hp (continuousOn_pow (p * N)))).sub
    continuousOn_const

private lemma bohrEq4_4_strictMonoOn {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    StrictMonoOn (bohrEq4_4 N m p) (Ico 0 1) := fun a ha b hb hab ↦ by
  rw [bohrEq4_4_eq_comp, bohrEq4_4_eq_comp]
  have h1 := mul_one_add_div_one_sub_cube_strictMono.comp (strictMonoOn_pow_Ico hm)
    (mapsTo_pow_Ico hm) ha hb hab
  have h2 := (pow_div_one_sub_strictMono hN).comp (strictMonoOn_pow_Ico hp)
    (mapsTo_pow_Ico hp) ha hb hab
  dsimp only [Function.comp_def] at h1 h2; linarith

private lemma bohrEq4_4_zero {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrEq4_4 N m p 0 < 0 := by
  have hpm : 0 < p * N := Nat.mul_pos hp hN
  rw [bohrEq4_4_apply, zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)]; norm_num

private lemma bohrEq4_4_tendsto_atTop {N m p : ℕ} (hm : 1 ≤ m) :
    Tendsto (bohrEq4_4 N m p) (𝓝[<] (1 : ℝ)) atTop := by
  refine (tendsto_add_nonneg_sub_atTop
    ((tendsto_div_one_sub_pow_atTop_of_continuous 2
      (by fun_prop : Continuous fun t : ℝ ↦ t * (1 + t))
      (by norm_num) (by norm_num) (by decide : 1 ≤ 3)).comp
      (tendsto_pow_nhdsLT_one hm)) ?_).congr fun r ↦ (bohrEq4_4_eq_comp N m p r).symm
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact div_nonneg (pow_nonneg (pow_nonneg hr.1.le p) N)
    (sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le))

/-- Existence and uniqueness of a root in `(0, 1)` for `bohrEq4_4 N m p` whenever `1 ≤ N`,
`1 ≤ m`, and `1 ≤ p`. -/
theorem existsUnique_root_4_4 {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧ bohrEq4_4 N m p r = 0 :=
  existsUnique_root_Ioo_of_continuousOn_strictMono (bohrEq4_4_continuousOn N hm hp)
    (bohrEq4_4_strictMonoOn hN hm hp) (bohrEq4_4_zero hN hm hp) (bohrEq4_4_tendsto_atTop hm)

/-- Canonical sharp Bohr radius `bohrRadius4_4` in `(0, 1)` for the second-order SHC problem with
tail index `1 ≤ N`. -/
noncomputable def bohrRadius4_4 (N m p : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) : ℝ :=
  uniqueRootIoo (bohrEq4_4_continuousOn N hm hp) (bohrEq4_4_strictMonoOn hN hm hp)
    (bohrEq4_4_zero hN hm hp) (bohrEq4_4_tendsto_atTop hm)

/-- `bohrRadius4_4` lies in `Set.Ioo 0 1`. -/
theorem bohrRadius4_4_mem_Ioo {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrRadius4_4 N m p hN hm hp ∈ Ioo 0 1 := uniqueRootIoo_mem_Ioo _ _ _ _

/-- `bohrRadius4_4` is a root of `bohrEq4_4`. -/
theorem bohrRadius4_4_eval_eq_zero {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrEq4_4 N m p (bohrRadius4_4 N m p hN hm hp) = 0 := uniqueRootIoo_eval_eq_zero _ _ _ _

/-- Uniqueness characterization of `bohrRadius4_4` among roots in `Set.Ioo 0 1`. -/
theorem bohrRadius4_4_eq_of_eq_zero {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p)
    {r : ℝ} (hr : r ∈ Ioo 0 1) (hGr : bohrEq4_4 N m p r = 0) :
    bohrRadius4_4 N m p hN hm hp = r := uniqueRootIoo_eq_of_eq_zero _ _ _ _ hr hGr

/-- Sharp Bohr-type inequality for `harmonicD2` and `harmonicScriptD2` combined with the tail
Bohr majorant `tailMajorantPair h g N` (`1 ≤ N`) for a stable harmonic convex map. -/
theorem theorem_4_4_of_tail {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {ωm ωp : ℂ → ℂ} {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hωm : Complex.IsSchwarzMapOfOrder m ωm) (hωp : Complex.IsSchwarzMapOfOrder p ωp)
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius4_4 N m p hN hm hp) :
    ‖harmonicD2 f (ωm z)‖ + tailMajorantPair h g N ‖ωp z‖ ≤ boundaryDist f ∧
      ‖harmonicScriptD2 f (ωm z)‖ + tailMajorantPair h g N ‖ωp z‖ ≤ boundaryDist f := by
  have hr1 : ‖z‖ < 1 := hz.trans_lt (bohrRadius4_4_mem_Ioo hN hm hp).2
  obtain ⟨hωm_le, hrm1, hωm_ball⟩ := schwarz_ball_of_lt hm hωm hr1
  obtain ⟨hωp_le, hrp1, _⟩ := schwarz_ball_of_lt hp hωp hr1
  have htail_le := (tailMajorantPair_mono hh hg N (norm_nonneg _) hωp_le hrp1).trans
    (tailMajorantPair_le_of_shc hf hh hg hg0 hfg N (pow_nonneg (norm_nonneg z) p) hrp1)
  have hG : bohrEq4_4 N m p ‖z‖ ≤ 0 :=
    uniqueRootIoo_le_zero_of_le (bohrEq4_4_continuousOn N hm hp) (bohrEq4_4_strictMonoOn hN hm hp)
      (bohrEq4_4_zero hN hm hp) (bohrEq4_4_tendsto_atTop hm) (norm_nonneg z) hz
  rw [bohrEq4_4_eq_comp] at hG
  have hhalf : (1 / 2 : ℝ) ≤ boundaryDist f := half_le_boundaryDist_of_shc hf
  refine ⟨?_, ?_⟩
  · linarith [(norm_harmonicD2_le_of_shc hf hωm_ball).trans
      (mul_one_add_div_one_sub_cube_mono (norm_nonneg _) hωm_le hrm1)]
  · linarith [(norm_harmonicScriptD2_le_of_shc hf hωm_ball).trans
      (mul_one_add_div_one_sub_cube_mono (norm_nonneg _) hωm_le hrm1)]

/-- Sharpness of `bohrRadius4_4` attained at `Complex.convexHalfPlaneFun` with `ωm = (· ^ m)`
and `ωp = (· ^ p)`. -/
theorem theorem_4_4_of_tail_sharpness {N m p : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p)
    {r : ℝ} (hr : bohrRadius4_4 N m p hN hm hp < r) (hr1 : r < 1) :
    Complex.IsStableHarmonicConvex Complex.convexHalfPlaneFun ∧
      AnalyticOnNhd ℂ Complex.convexHalfPlaneFun (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) ∧
      (fun _ : ℂ ↦ (0 : ℂ)) 0 = 0 ∧
      Set.EqOn Complex.convexHalfPlaneFun
        (fun w ↦ Complex.convexHalfPlaneFun w + conj ((fun _ : ℂ ↦ (0 : ℂ)) w))
        (ball (0 : ℂ) 1) ∧
      Complex.IsSchwarzMapOfOrder m (fun z : ℂ ↦ z ^ m) ∧
      Complex.IsSchwarzMapOfOrder p (fun z : ℂ ↦ z ^ p) ∧ ‖(r : ℂ)‖ = r ∧
      boundaryDist Complex.convexHalfPlaneFun <
        ‖harmonicD2 Complex.convexHalfPlaneFun ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ +
          tailMajorantPair Complex.convexHalfPlaneFun (fun _ : ℂ ↦ 0) N
            ‖(fun z : ℂ ↦ z ^ p) (r : ℂ)‖ ∧
      boundaryDist Complex.convexHalfPlaneFun <
        ‖harmonicScriptD2 Complex.convexHalfPlaneFun ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ +
          tailMajorantPair Complex.convexHalfPlaneFun (fun _ : ℂ ↦ 0) N
            ‖(fun z : ℂ ↦ z ^ p) (r : ℂ)‖ := by
  have hr0 : 0 < r := (bohrRadius4_4_mem_Ioo hN hm hp).1.trans hr
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hball_m : ((r ^ m : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := ofReal_pow_mem_ball hr0.le hr1 hm
  have hpos : 0 < bohrEq4_4 N m p r :=
    uniqueRootIoo_pos_of_gt (bohrEq4_4_continuousOn N hm hp) (bohrEq4_4_strictMonoOn hN hm hp)
      (bohrEq4_4_zero hN hm hp) (bohrEq4_4_tendsto_atTop hm) hr hr1
  rw [bohrEq4_4_eq_comp] at hpos
  let v1 : ℝ := r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3
  have hv1_nonneg : 0 ≤ v1 := by
    have := pow_nonneg hr0.le m
    have hsub : 0 ≤ 1 - r ^ m := sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)
    dsimp [v1]; positivity
  have hD2_val :
      harmonicD2 Complex.convexHalfPlaneFun ((fun z : ℂ ↦ z ^ m) (r : ℂ)) = (v1 : ℂ) := by
    dsimp only; rw [← Complex.ofReal_pow, harmonicD2_convexHalfPlaneFun hball_m]
    dsimp [v1]; push_cast; rfl
  have hSD2_val :
      harmonicScriptD2 Complex.convexHalfPlaneFun ((fun z : ℂ ↦ z ^ m) (r : ℂ)) = (v1 : ℂ) := by
    dsimp only; rw [← Complex.ofReal_pow, harmonicScriptD2_convexHalfPlaneFun hball_m]
    dsimp [v1]; push_cast; rfl
  have htail_val : tailMajorantPair Complex.convexHalfPlaneFun (fun _ : ℂ ↦ 0) N
        ‖(fun z : ℂ ↦ z ^ p) (r : ℂ)‖ = (r ^ p) ^ N / (1 - r ^ p) := by
    dsimp only; rw [norm_pow, hnorm_r, tailMajorantPair_convexHalfPlaneFun hN
      (pow_nonneg hr0.le p) (pow_lt_one₀ hr0.le hr1 (by omega))]
  have hgt : (1 / 2 : ℝ) < v1 + (r ^ p) ^ N / (1 - r ^ p) := by dsimp [v1]; linarith
  refine ⟨Complex.isStableHarmonicConvex_convexHalfPlaneFun,
    Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht.differentiableOn.analyticOnNhd
      isOpen_ball,
    analyticOnNhd_const, rfl, fun _ _ ↦ by simp, Complex.isSchwarzMapOfOrder_pow hm,
    Complex.isSchwarzMapOfOrder_pow hp, hnorm_r, ?_, ?_⟩
  · rwa [boundaryDist_convexHalfPlaneFun, hD2_val, htail_val, Complex.norm_real,
      Real.norm_of_nonneg hv1_nonneg]
  · rwa [boundaryDist_convexHalfPlaneFun, hSD2_val, htail_val, Complex.norm_real,
      Real.norm_of_nonneg hv1_nonneg]

/-- Exact `N = 2` specialization of the second-order SHC Bohr inequality. -/
theorem theorem_4_4 {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {ωm ωp : ℂ → ℂ} {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hωm : Complex.IsSchwarzMapOfOrder m ωm) (hωp : Complex.IsSchwarzMapOfOrder p ωp)
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius4_4 2 m p (by decide) hm hp) :
    ‖harmonicD2 f (ωm z)‖ + tailMajorantPair h g 2 ‖ωp z‖ ≤ boundaryDist f ∧
      ‖harmonicScriptD2 f (ωm z)‖ + tailMajorantPair h g 2 ‖ωp z‖ ≤ boundaryDist f :=
  theorem_4_4_of_tail hf hh hg hg0 hfg (by decide) hm hp hωm hωp hz

/-- Sharpness of the `N = 2` second-order SHC Bohr inequality at
`Complex.convexHalfPlaneFun`. -/
theorem theorem_4_4_sharpness {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    {r : ℝ} (hr : bohrRadius4_4 2 m p (by decide) hm hp < r) (hr1 : r < 1) :
    Complex.IsStableHarmonicConvex Complex.convexHalfPlaneFun ∧
      AnalyticOnNhd ℂ Complex.convexHalfPlaneFun (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) ∧
      (fun _ : ℂ ↦ (0 : ℂ)) 0 = 0 ∧
      Set.EqOn Complex.convexHalfPlaneFun
        (fun w ↦ Complex.convexHalfPlaneFun w + conj ((fun _ : ℂ ↦ (0 : ℂ)) w))
        (ball (0 : ℂ) 1) ∧
      Complex.IsSchwarzMapOfOrder m (fun z : ℂ ↦ z ^ m) ∧
      Complex.IsSchwarzMapOfOrder p (fun z : ℂ ↦ z ^ p) ∧ ‖(r : ℂ)‖ = r ∧
      boundaryDist Complex.convexHalfPlaneFun <
        ‖harmonicD2 Complex.convexHalfPlaneFun ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ +
          tailMajorantPair Complex.convexHalfPlaneFun (fun _ : ℂ ↦ 0) 2
            ‖(fun z : ℂ ↦ z ^ p) (r : ℂ)‖ ∧
      boundaryDist Complex.convexHalfPlaneFun <
        ‖harmonicScriptD2 Complex.convexHalfPlaneFun ((fun z : ℂ ↦ z ^ m) (r : ℂ))‖ +
          tailMajorantPair Complex.convexHalfPlaneFun (fun _ : ℂ ↦ 0) 2
            ‖(fun z : ℂ ↦ z ^ p) (r : ℂ)‖ :=
  theorem_4_4_of_tail_sharpness (by decide) hm hp hr hr1

/-- Specialization to `m = 1`, `p = 1`, `ωm = id`, and `ωp = id`. -/
theorem remark_4_4 {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius4_4 2 1 1 (by decide) le_rfl le_rfl) :
    ‖harmonicD2 f z‖ + tailMajorantPair h g 2 ‖z‖ ≤ boundaryDist f ∧
      ‖harmonicScriptD2 f z‖ + tailMajorantPair h g 2 ‖z‖ ≤ boundaryDist f :=
  theorem_4_4 hf hh hg hg0 hfg le_rfl le_rfl Complex.isSchwarzMapOfOrder_id
    Complex.isSchwarzMapOfOrder_id hz

end Theorem4_4

end Papers.arxiv_2511_11064
