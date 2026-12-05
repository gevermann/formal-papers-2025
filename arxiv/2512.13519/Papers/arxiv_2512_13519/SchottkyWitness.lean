module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13519.AsymptoticFineness
public import Papers.arxiv_2512_13519.HorocycleFlow
public import Papers.arxiv_2512_13519.LimitSet
public import Papers.arxiv_2512_13519.MainDichotomy
public import Papers.arxiv_2512_13519.SchottkyGroup
public import Papers.arxiv_2512_13519.SchottkyPingPong
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.GroupTheory.FreeGroup.Reduce
import Papers.arxiv_2512_13519.OrbitClassification
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Intended-Domain Non-Vacuity Witness for Theorem 1.1

This module establishes that `schottkyGroup ≤ PSL(2, ℝ)` satisfies **every** hypothesis of
Theorem 1.1 (`\label{pa}`) jointly without vacuity:

* `∞ ∈ irregularLimitSet schottkyGroup`, `¬ IsGeometricallyFinite schottkyGroup`,
  `IsNonElementary schottkyGroup`, and
  `IsIrregularHorocycleOrbit schottkyGroup (unitTangentProj _ 1)`.
* `rayAsymptoticFineness schottkyGroup 1 = ⊤`, proved from the uniform 3-case lower bound
  `Real.exp (t / 3) / 8 ≤ Real.cosh (dist (geodesicLine 1 t) (γ • geodesicLine 1 t))` for all
  `t ≥ 0` and nontrivial `γ ∈ schottkyGroup`.
* `schottkyGroup_dichotomy_witness` (joint non-vacuity witness for Theorem 1.1) and
  `tendsto_bottomLeft_zero_witness` (witness for `tendsto_bottomLeft_zero_of_bounded_mul`).
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_one_apply)
open scoped ENNReal MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519

/-! ### Irregular Limit Point at Infinity and Geometric Infiniteness -/

private theorem nat_add_one_le_schottkyParam (n : ℕ) : (n : ℝ) + 1 ≤ schottkyParam n := by
  rw [schottkyParam_def]
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have hpow : (4 : ℝ) ^ (k + 1 + 1) = 4 * (4 : ℝ) ^ (k + 1) := by ring
    have h4 : (4 : ℝ) ≤ 4 * (4 : ℝ) ^ (k + 1) := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
        exact one_le_pow₀ (by norm_num)
      linarith
    linarith

private theorem tendsto_schottkyParam_atTop : Tendsto schottkyParam atTop atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have h1 := nat_add_one_le_schottkyParam n
  have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  linarith

private theorem tendsto_hMat_smul_I_infty :
    Tendsto (fun n ↦ upperHalfPlaneToSphere ((hMat n : PSL(2, ℝ)) • UpperHalfPlane.I))
      atTop (𝓝 (∞ : OnePoint ℂ)) := by
  apply tendsto_upperHalfPlaneToSphere_of_norm_atTop
  rw [tendsto_atTop]
  intro B
  filter_upwards [tendsto_schottkyParam_atTop.eventually (eventually_gt_atTop (B / 2))] with n hn
  have heq : ((hMat n : PSL(2, ℝ)) • UpperHalfPlane.I) =
      schottkyEvalWord [(n, true)] • UpperHalfPlane.I := by
    rw [schottkyEvalWord_singleton, schottkyLetterGen_def, schottkyLetterSL_true]
  obtain ⟨h, hh, hdisk, -⟩ :=
    schottkyEvalWord_mem_pingDisk_and_im_lt (L := [(n, true)]) (List.cons_ne_nil _ _)
      (by simp [FreeGroup.IsReduced]) schottkyRadius_lt_norm_I
  simp only [List.head?_cons, Option.mem_some_iff] at hh
  subst hh
  rw [← heq] at hdisk
  have hgt := abs_re_gt_two_mul_radius_of_mem_pingDisk hdisk
  rw [schottkyLetterRadius_def] at hgt
  have hle : |((hMat n : PSL(2, ℝ)) • UpperHalfPlane.I).re| ≤
      ‖(((hMat n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ :=
    Complex.abs_re_le_norm _
  linarith

private theorem tendsto_inv_hMat_smul_I_infty :
    Tendsto (fun n ↦ upperHalfPlaneToSphere (((hMat n)⁻¹ : PSL(2, ℝ)) • UpperHalfPlane.I))
      atTop (𝓝 (∞ : OnePoint ℂ)) := by
  apply tendsto_upperHalfPlaneToSphere_of_norm_atTop
  rw [tendsto_atTop]
  intro B
  filter_upwards [tendsto_schottkyParam_atTop.eventually (eventually_gt_atTop (B / 2))] with n hn
  have heq : (((hMat n)⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I =
      schottkyEvalWord [(n, false)] • UpperHalfPlane.I := by
    rw [schottkyEvalWord_singleton, schottkyLetterGen_def, schottkyLetterSL_false]
  obtain ⟨h, hh, hdisk, -⟩ :=
    schottkyEvalWord_mem_pingDisk_and_im_lt (L := [(n, false)]) (List.cons_ne_nil _ _)
      (by simp [FreeGroup.IsReduced]) schottkyRadius_lt_norm_I
  simp only [List.head?_cons, Option.mem_some_iff] at hh
  subst hh
  rw [← heq] at hdisk
  have hgt := abs_re_gt_two_mul_radius_of_mem_pingDisk hdisk
  rw [schottkyLetterRadius_def] at hgt
  have hle : |((((hMat n)⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I).re| ≤
      ‖(((((hMat n)⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ :=
    Complex.abs_re_le_norm _
  simpa using le_trans (by linarith : B ≤ _) hle

/-- `∞` belongs to `limitSet schottkyGroup`. -/
theorem infty_mem_limitSet_schottkyGroup :
    (∞ : OnePoint ℝ) ∈ limitSet schottkyGroup := by
  rw [mem_limitSet_iff, boundaryPointToSphere_infty]
  exact mem_closure_of_tendsto tendsto_hMat_smul_I_infty
    (Eventually.of_forall fun n ↦ ⟨⟨(hMat n : PSL(2, ℝ)), hMat_mem_schottkyGroup n⟩, rfl⟩)

/-- `∞` does not belong to `horocyclicLimitSet schottkyGroup`. -/
theorem infty_notMem_horocyclicLimitSet_schottkyGroup :
    (∞ : OnePoint ℝ) ∉ horocyclicLimitSet schottkyGroup :=
  (infty_notMem_horocyclicLimitSet_iff schottkyGroup infty_mem_limitSet_schottkyGroup).mpr
    ⟨1, zero_lt_one, smul_I_im_le_one_schottkyGroup⟩

private theorem tendsto_inv_hMat_smul_I_im :
    Tendsto (fun n ↦ (((((hMat n)⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I)).im)
      atTop (𝓝 (1 / 9 : ℝ)) := by
  have him_eq (n : ℕ) :
      (((((hMat n)⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I)).im =
        1 / (((hMat n)⁻¹ 1 0) ^ 2 + ((hMat n)⁻¹ 1 1) ^ 2) := by
    have hbus := busemannCocycle_infty_smul_I (hMat n)⁻¹
    rw [busemannCocycle_infty, UpperHalfPlane.I_im] at hbus
    have hpos : 0 < ((hMat n)⁻¹ 1 0) ^ 2 + ((hMat n)⁻¹ 1 1) ^ 2 := by
      have hp := schottkyParam_pos n
      rw [hMat_inv_one_zero, hMat_inv_one_one]
      positivity
    have hexp := congrArg Real.exp hbus
    rw [Real.exp_log (one_div_pos.mpr
        (((((hMat n)⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I).im_pos)),
      Real.exp_log hpos] at hexp
    have hinv : ((((((hMat n)⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I).im))⁻¹ =
        ((hMat n)⁻¹ 1 0) ^ 2 + ((hMat n)⁻¹ 1 1) ^ 2 := by simpa [one_div] using hexp
    exact (inv_eq_iff_eq_inv.mp hinv).trans (one_div _).symm
  simp_rw [him_eq]
  have hp_top := tendsto_schottkyParam_atTop
  have hc_lim : Tendsto (fun n ↦ ((hMat n)⁻¹ 1 0 : ℝ)) atTop (𝓝 0) := by
    have heq : (fun n ↦ ((hMat n)⁻¹ 1 0 : ℝ)) = fun n ↦ -(1 / schottkyParam n) := by
      ext n; exact hMat_inv_one_zero n
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hp_top).neg
  have hd_lim : Tendsto (fun n ↦ ((hMat n)⁻¹ 1 1 : ℝ)) atTop (𝓝 3) := by
    have heq : (fun n ↦ ((hMat n)⁻¹ 1 1 : ℝ)) =
        fun n ↦ 3 + 2 * schottkyParam n / (schottkyParam n ^ 2 + 1) := by
      ext n; exact hMat_inv_one_one n
    rw [heq]
    have hfrac : Tendsto (fun n ↦ 2 * schottkyParam n / (schottkyParam n ^ 2 + 1)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n ↦ (2 / schottkyParam n) / (1 + (schottkyParam n ^ 2)⁻¹))
          atTop (𝓝 ((0 : ℝ) / (1 + 0))) := by
        refine (tendsto_const_nhds.div_atTop hp_top).div ?_ (by norm_num)
        exact tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hp_top))
      simp only [zero_div] at hdiv
      refine hdiv.congr fun n ↦ ?_
      have hp := (schottkyParam_pos n).ne'
      have hs : schottkyParam n ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hp, hs]
    simpa using tendsto_const_nhds.add hfrac
  have hden : Tendsto (fun n ↦ ((hMat n)⁻¹ 1 0) ^ 2 + ((hMat n)⁻¹ 1 1) ^ 2) atTop (𝓝 (9 : ℝ)) := by
    rw [← show (0 : ℝ) ^ 2 + (3 : ℝ) ^ 2 = 9 by norm_num]
    exact (hc_lim.pow 2).add (hd_lim.pow 2)
  simpa [one_div] using hden.inv₀ (by norm_num)

/-- `∞` does not belong to `discreteLimitSet schottkyGroup`. -/
theorem infty_notMem_discreteLimitSet_schottkyGroup :
    (∞ : OnePoint ℝ) ∉ discreteLimitSet schottkyGroup := by
  let δ : ℕ → schottkyGroup := fun n ↦ ⟨((hMat n)⁻¹ : SL(2, ℝ)), inv_hMat_mem_schottkyGroup n⟩
  have hδ_inj : Function.Injective fun n ↦ (δ n : PSL(2, ℝ)) • UpperHalfPlane.I := by
    intro m n hmn
    have hact : (((δ n)⁻¹ * δ m : schottkyGroup) : PSL(2, ℝ)) • UpperHalfPlane.I =
        UpperHalfPlane.I := by
      simp [Subgroup.coe_mul, mul_smul, hmn]
    have h1 :=
      congrArg Subtype.val (free_action_schottkyGroup ((δ n)⁻¹ * δ m) UpperHalfPlane.I hact)
    have heq : (δ m : PSL(2, ℝ)) = (δ n : PSL(2, ℝ)) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, inv_mul_eq_one] at h1
      exact h1.symm
    have hfree : schottkyHom (FreeGroup.of m)⁻¹ = schottkyHom (FreeGroup.of n)⁻¹ := by
      simpa [δ] using heq
    have hinj := inv_injective (schottkyHom_injective hfree)
    exact FreeGroup.of_injective hinj
  exact infty_notMem_discreteLimitSet_of_tendsto (by norm_num : (0 : ℝ) < 1 / 9)
    (Set.infinite_range_of_injective hδ_inj) (by simpa [δ] using tendsto_inv_hMat_smul_I_im)

/-- `∞` does not belong to `parabolicLimitSet schottkyGroup`. -/
theorem infty_notMem_parabolicLimitSet_schottkyGroup :
    (∞ : OnePoint ℝ) ∉ parabolicLimitSet schottkyGroup := by
  rintro ⟨-, γ, hpar, -⟩
  exact no_parabolic_schottkyGroup γ hpar

/-- `∞` belongs to `irregularLimitSet schottkyGroup`. -/
theorem infty_mem_irregularLimitSet_schottkyGroup :
    (∞ : OnePoint ℝ) ∈ irregularLimitSet schottkyGroup :=
  mem_irregularLimitSet_iff.mpr
    ⟨infty_mem_limitSet_schottkyGroup, infty_notMem_horocyclicLimitSet_schottkyGroup,
      infty_notMem_discreteLimitSet_schottkyGroup, infty_notMem_parabolicLimitSet_schottkyGroup⟩

/-- `schottkyGroup` is not geometrically finite. -/
theorem not_isGeometricallyFinite_schottkyGroup : ¬IsGeometricallyFinite schottkyGroup :=
  not_isGeometricallyFinite_of_nonempty_irregularLimitSet
    ⟨∞, infty_mem_irregularLimitSet_schottkyGroup⟩

/-- `schottkyGroup` is non-elementary. -/
theorem isNonElementary_schottkyGroup : IsNonElementary schottkyGroup :=
  not_isGeometricallyFinite_isNonElementary schottkyGroup not_isGeometricallyFinite_schottkyGroup

/-- The basepoint tangent vector `unitTangentProj schottkyGroup 1` has an irregular horocycle
orbit. -/
theorem isIrregularHorocycleOrbit_schottkyGroup :
    IsIrregularHorocycleOrbit schottkyGroup (unitTangentProj schottkyGroup 1) := by
  have := discreteTopology_schottkyGroup
  exact (isIrregularHorocycleOrbit_iff schottkyGroup isNonElementary_schottkyGroup 1).mpr
    (by simpa using infty_mem_irregularLimitSet_schottkyGroup)

/-! ### Infinite Asymptotic Fineness Along the Vertical Ray `[i, ∞)` -/

private theorem cosh_dist_geodesicLine_one_ge_div_im (t : ℝ) (w : ℍ) :
    Real.exp t / (2 * w.im) ≤ Real.cosh (dist (geodesicLine 1 t) w) := by
  rw [UpperHalfPlane.cosh_dist', geodesicLine_one_apply]
  have hre : ((geodesicLine 1 t : ℍ)).re = 0 := by rw [geodesicLine_one_apply]; simp
  have him : ((geodesicLine 1 t : ℍ)).im = Real.exp t := by rw [geodesicLine_one_apply]; simp
  have hden : 0 < 2 * Real.exp t * w.im := by positivity
  rw [geodesicLine_one_apply] at hre him
  change Real.exp t / (2 * w.im) ≤ ((0 - w.re) ^ 2 + Real.exp t ^ 2 + w.im ^ 2) /
    (2 * Real.exp t * w.im)
  rw [le_div_iff₀ hden]
  have h1 : Real.exp t / (2 * w.im) * (2 * Real.exp t * w.im) = Real.exp t ^ 2 := by
    field_simp [w.im_pos.ne']
  rw [h1]
  nlinarith [sq_nonneg (0 - w.re), sq_nonneg w.im]

private theorem cosh_dist_geodesicLine_one_ge_re_sq (t : ℝ) (w : ℍ) :
    w.re ^ 2 / (2 * Real.exp t * w.im) ≤ Real.cosh (dist (geodesicLine 1 t) w) := by
  rw [UpperHalfPlane.cosh_dist']
  have hre : ((geodesicLine 1 t : ℍ)).re = 0 := by rw [geodesicLine_one_apply]; simp
  have him : ((geodesicLine 1 t : ℍ)).im = Real.exp t := by rw [geodesicLine_one_apply]; simp
  rw [hre, him]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.exp t), sq_nonneg w.im])
    (by positivity)

private def maxSchottkyIdx (L : List (ℕ × Bool)) : ℕ :=
  L.foldr (fun l m ↦ max l.1 m) 0

private theorem le_maxSchottkyIdx_of_mem {L : List (ℕ × Bool)} {l : ℕ × Bool} (hl : l ∈ L) :
    l.1 ≤ maxSchottkyIdx L := by
  induction L with
  | nil => simp at hl
  | cons a L ih =>
    simp only [maxSchottkyIdx, List.foldr_cons]
    rcases List.mem_cons.mp hl with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem exists_mem_maxSchottkyIdx {L : List (ℕ × Bool)} (hne : L ≠ []) :
    ∃ l ∈ L, l.1 = maxSchottkyIdx L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a L ih =>
    cases L with
    | nil => exact ⟨a, by simp, by simp [maxSchottkyIdx]⟩
    | cons b L' =>
      obtain ⟨l, hl_mem, hl_eq⟩ := ih (List.cons_ne_nil _ _)
      rcases le_total a.1 (maxSchottkyIdx (b :: L')) with hle | hle
      · simp only [maxSchottkyIdx, List.foldr_cons] at hle hl_eq ⊢
        refine ⟨l, List.mem_cons_of_mem _ hl_mem, ?_⟩
        rw [max_eq_right hle, hl_eq]
      · simp only [maxSchottkyIdx, List.foldr_cons] at hle ⊢
        refine ⟨a, List.mem_cons_self, ?_⟩
        rw [max_eq_left hle]

private theorem exists_first_split {α : Type*} (a : α) :
    ∀ L : List α, a ∈ L → ∃ P Q : List α, L = P ++ a :: Q ∧ a ∉ P
  | [], h => absurd h (List.not_mem_nil)
  | x :: xs, h => by
    classical
    by_cases hax : x = a
    · subst hax
      exact ⟨[], xs, rfl, List.not_mem_nil⟩
    · have hxs : a ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hax)
      obtain ⟨P, Q, hPQ, haP⟩ := exists_first_split a xs hxs
      refine ⟨x :: P, Q, ?_, ?_⟩
      · simp [hPQ]
      · simp [haP, Ne.symm hax]

private theorem isReduced_append_right {α : Type*} :
    ∀ {A B : List (α × Bool)}, FreeGroup.IsReduced (A ++ B) → FreeGroup.IsReduced B
  | [], _, h => h
  | _ :: _, _, h => isReduced_append_right (isReduced_tail h)

private theorem dist_center_sub_radius_ge_half_sq {M : ℕ} {l' : ℕ × Bool}
    (hle : l'.1 ≤ M) (hne : l' ≠ (M, false)) :
    schottkyParam M ^ 2 / 2 ≤
      |schottkyLetterCenter (M, false) - schottkyLetterCenter l'| - schottkyLetterRadius l' := by
  have hpM := four_le_schottkyParam M
  rcases l' with ⟨m, b⟩
  cases b
  · have hlt : m < M := lt_of_le_of_ne hle (fun h ↦ hne (by subst h; rfl))
    have h4 := four_mul_schottkyParam_le_of_lt hlt
    have hpm := four_le_schottkyParam m
    rw [schottkyLetterCenter_false, schottkyLetterCenter_false, schottkyLetterRadius_def]
    have heq : -(schottkyParam M ^ 2 + 1) - -(schottkyParam m ^ 2 + 1) =
        -(schottkyParam M ^ 2 - schottkyParam m ^ 2) := by ring
    rw [heq, abs_neg, abs_of_nonneg (by nlinarith)]
    nlinarith
  · rw [schottkyLetterCenter_false, schottkyLetterCenter_true, schottkyLetterRadius_def]
    have hpm_pos := schottkyParam_pos m
    have hfrac : 0 < 2 * schottkyParam m ^ 2 / (schottkyParam m ^ 2 + 1) := by positivity
    have hpm := four_le_schottkyParam m
    have hneg : -(schottkyParam M ^ 2 + 1) -
        (3 * schottkyParam m + 2 * schottkyParam m ^ 2 / (schottkyParam m ^ 2 + 1)) < 0 := by
      nlinarith
    rw [abs_of_neg hneg]
    nlinarith

private theorem dist_center_sub_pM_ge_half_sq {M : ℕ} {l'' : ℕ × Bool} (hlt : l''.1 < M) :
    schottkyParam M ^ 2 / 2 ≤
      |schottkyLetterCenter (M, false) - schottkyLetterCenter l''| - schottkyParam M := by
  rcases l'' with ⟨m, b⟩
  dsimp only at hlt
  have h4 := four_mul_schottkyParam_le_of_lt hlt
  have hpm := four_le_schottkyParam m
  have hpM16 : 16 ≤ schottkyParam M := by linarith
  cases b
  · rw [schottkyLetterCenter_false, schottkyLetterCenter_false]
    have heq : -(schottkyParam M ^ 2 + 1) - -(schottkyParam m ^ 2 + 1) =
        -(schottkyParam M ^ 2 - schottkyParam m ^ 2) := by ring
    rw [heq, abs_neg, abs_of_nonneg (by nlinarith)]
    nlinarith
  · rw [schottkyLetterCenter_false, schottkyLetterCenter_true]
    have hfrac : 0 < 2 * schottkyParam m ^ 2 / (schottkyParam m ^ 2 + 1) := by positivity
    have hneg : -(schottkyParam M ^ 2 + 1) -
        (3 * schottkyParam m + 2 * schottkyParam m ^ 2 / (schottkyParam m ^ 2 + 1)) < 0 := by
      nlinarith
    rw [abs_of_neg hneg]
    nlinarith

private theorem cosh_dist_geodesicLine_one_ge_of_ne_one {t : ℝ} (ht : 0 ≤ t)
    {L : List (ℕ × Bool)} (hne : L ≠ []) (hred : FreeGroup.IsReduced L) :
    Real.exp (t / 3) / 8 ≤
      Real.cosh (dist (geodesicLine 1 t) (schottkyEvalWord L • geodesicLine 1 t)) := by
  let z_t := geodesicLine 1 t
  let w_t := schottkyEvalWord L • z_t
  let M := maxSchottkyIdx L
  have hz : ∀ l : ℕ × Bool, schottkyLetterRadius l <
      ‖(z_t : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖ :=
    fun l ↦ schottkyRadius_lt_norm_geodesicLine_one l t
  have hpM_ge4 : 4 ≤ schottkyParam M := four_le_schottkyParam M
  have hpM_pos : 0 < schottkyParam M := schottkyParam_pos M
  have hexp3_le : Real.exp (t / 3) ≤ Real.exp (2 * t / 3) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp3_le_exp : Real.exp (t / 3) ≤ Real.exp t :=
    Real.exp_le_exp.mpr (by linarith)
  by_cases hcase1 : schottkyParam M ^ 3 ≤ Real.exp (2 * t)
  · have hsplit : L.dropLast ++ [L.getLast hne] = L := List.dropLast_append_getLast hne
    let l_last := L.getLast hne
    have hl_mem : l_last ∈ L := List.getLast_mem hne
    have hl_le : l_last.1 ≤ M := le_maxSchottkyIdx_of_mem hl_mem
    have hrad_le : schottkyLetterRadius l_last ≤ schottkyParam M := by
      rw [schottkyLetterRadius_def, schottkyParam_def, schottkyParam_def]
      exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hl_le)
    have him_le : w_t.im ≤ (schottkyEvalWord [l_last] • z_t).im := by
      have hred' : FreeGroup.IsReduced (L.dropLast ++ [l_last]) := by rwa [hsplit]
      have h1 := im_schottkyEvalWord_append_le L.dropLast [l_last] (List.cons_ne_nil _ _) hred' hz
      have h2 : schottkyEvalWord L = schottkyEvalWord (L.dropLast ++ [l_last]) :=
        congrArg schottkyEvalWord hsplit.symm
      dsimp [w_t]
      rw [h2]
      exact h1
    have him_last : (schottkyEvalWord [l_last] • z_t).im ≤ schottkyParam M ^ 2 / Real.exp t := by
      have hev : schottkyEvalWord [l_last] = schottkyLetterGen l_last :=
        schottkyEvalWord_singleton l_last
      rw [hev, im_schottkyLetterGen_smul]
      have him_norm : Real.exp t ≤
          ‖(z_t : ℂ) - (schottkyLetterCenter (schottkyInvLetter l_last) : ℂ)‖ := by
        have h1 : |((z_t : ℂ) - (schottkyLetterCenter (schottkyInvLetter l_last) : ℂ)).im| ≤
            ‖(z_t : ℂ) - (schottkyLetterCenter (schottkyInvLetter l_last) : ℂ)‖ :=
          Complex.abs_im_le_norm _
        simpa [z_t, geodesicLine_one_apply, abs_of_pos (Real.exp_pos t)] using h1
      have hsq : Real.exp t ^ 2 ≤
          ‖(z_t : ℂ) - (schottkyLetterCenter (schottkyInvLetter l_last) : ℂ)‖ ^ 2 := by
        nlinarith [Real.exp_pos t]
      have h1 : schottkyLetterRadius l_last ^ 2 * z_t.im /
            ‖(z_t : ℂ) - (schottkyLetterCenter (schottkyInvLetter l_last) : ℂ)‖ ^ 2 ≤
          schottkyLetterRadius l_last ^ 2 * Real.exp t / Real.exp t ^ 2 := by
        have him_z : z_t.im = Real.exp t := by simp [z_t, geodesicLine_one_apply]
        rw [him_z]
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (Real.exp_pos t)) hsq
      have h2 : schottkyLetterRadius l_last ^ 2 * Real.exp t / Real.exp t ^ 2 =
          schottkyLetterRadius l_last ^ 2 / Real.exp t := by
        field_simp [(Real.exp_pos t).ne']
      have h3 : schottkyLetterRadius l_last ^ 2 / Real.exp t ≤ schottkyParam M ^ 2 / Real.exp t :=
        div_le_div_of_nonneg_right
          (by nlinarith [schottkyLetterRadius_pos l_last]) (Real.exp_pos t).le
      linarith
    have hpow3 : (schottkyParam M ^ 2 / Real.exp t) ^ 3 ≤ Real.exp (t / 3) ^ 3 := by
      have hlhs : (schottkyParam M ^ 2 / Real.exp t) ^ 3 =
          (schottkyParam M ^ 3) ^ 2 / Real.exp t ^ 3 := by ring
      have hrhs : Real.exp (t / 3) ^ 3 = Real.exp t := by
        rw [← Real.exp_nat_mul]
        congr 1; push_cast; ring
      have hexp2t : Real.exp (2 * t) ^ 2 = Real.exp t ^ 4 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      have hnum : (schottkyParam M ^ 3) ^ 2 ≤ Real.exp t ^ 4 := by
        calc (schottkyParam M ^ 3) ^ 2
            ≤ Real.exp (2 * t) ^ 2 := pow_le_pow_left₀ (by positivity) hcase1 2
          _ = Real.exp t ^ 4 := hexp2t
      rw [hlhs, hrhs, div_le_iff₀ (pow_pos (Real.exp_pos t) 3)]
      calc (schottkyParam M ^ 3) ^ 2 ≤ Real.exp t ^ 4 := hnum
        _ = Real.exp t * Real.exp t ^ 3 := by ring
    have hw_le_exp : w_t.im ≤ Real.exp (t / 3) := by
      have h0 : schottkyParam M ^ 2 / Real.exp t ≤ Real.exp (t / 3) :=
        (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num)).mp hpow3
      exact le_trans him_le (le_trans him_last h0)
    have hcosh := cosh_dist_geodesicLine_one_ge_div_im t w_t
    have hdiv : Real.exp t / (2 * Real.exp (t / 3)) ≤ Real.exp t / (2 * w_t.im) :=
      div_le_div_of_nonneg_left (Real.exp_pos t).le (by positivity)
        (mul_le_mul_of_nonneg_left hw_le_exp zero_le_two)
    have heq_div : Real.exp t / (2 * Real.exp (t / 3)) = Real.exp (2 * t / 3) / 2 := by
      have : Real.exp t = Real.exp (2 * t / 3) * Real.exp (t / 3) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      field_simp [(Real.exp_pos _).ne']
    linarith [Real.exp_pos (t / 3)]
  · push Not at hcase1
    by_cases hM_true : (M, true) ∈ L
    · obtain ⟨A, B, hAB⟩ := List.mem_iff_append.mp hM_true
      have hred_AB : FreeGroup.IsReduced (A ++ (M, true) :: B) := by rwa [← hAB]
      have him_le : w_t.im ≤ (schottkyEvalWord ((M, true) :: B) • z_t).im := by
        dsimp [w_t]
        rw [hAB]
        exact im_schottkyEvalWord_append_le A ((M, true) :: B) (List.cons_ne_nil _ _) hred_AB hz
      have hred_B : FreeGroup.IsReduced ((M, true) :: B) := isReduced_append_right hred_AB
      have hv_le_one : (schottkyEvalWord ((M, true) :: B) • z_t).im ≤ 1 := by
        cases B with
        | nil =>
          have hev : schottkyEvalWord [(M, true)] = schottkyLetterGen (M, true) :=
            schottkyEvalWord_singleton (M, true)
          rw [hev, im_schottkyLetterGen_smul]
          have hnormSq : 2 * schottkyParam M ^ 2 * Real.exp t ≤
              ‖(z_t : ℂ) - (schottkyLetterCenter (schottkyInvLetter (M, true)) : ℂ)‖ ^ 2 := by
            have hcoe : ((z_t : ℍ) : ℂ) = (Real.exp t : ℂ) * Complex.I := by
              apply Complex.ext <;> simp [z_t, geodesicLine_one_apply, -Complex.ofReal_exp]
            rw [← Complex.normSq_eq_norm_sq, hcoe]
            have heq_ns :
                Complex.normSq ((Real.exp t : ℂ) * Complex.I -
                    (schottkyLetterCenter (schottkyInvLetter (M, true)) : ℂ)) =
                  schottkyLetterCenter (schottkyInvLetter (M, true)) ^ 2 + Real.exp t ^ 2 := by
              simp only [Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
                Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
                zero_sub, Complex.sub_im, Complex.mul_im, add_zero, sub_zero]
              ring
            rw [heq_ns]
            have hc_abs : schottkyParam M ^ 2 ≤
                |schottkyLetterCenter (schottkyInvLetter (M, true))| := by
              rw [schottkyInvLetter_mk, Bool.not_true, schottkyLetterCenter_false, abs_neg]
              rw [abs_of_pos (by positivity)]
              linarith
            have h2mul : 2 * |schottkyLetterCenter (schottkyInvLetter (M, true))| * Real.exp t ≤
                schottkyLetterCenter (schottkyInvLetter (M, true)) ^ 2 + Real.exp t ^ 2 := by
              nlinarith [sq_nonneg (|schottkyLetterCenter (schottkyInvLetter (M, true))| -
                Real.exp t), sq_abs (schottkyLetterCenter (schottkyInvLetter (M, true)))]
            nlinarith [Real.exp_pos t]
          have h1 : schottkyLetterRadius (M, true) ^ 2 * z_t.im /
                ‖(z_t : ℂ) - (schottkyLetterCenter (schottkyInvLetter (M, true)) : ℂ)‖ ^ 2 ≤
              schottkyParam M ^ 2 * Real.exp t / (2 * schottkyParam M ^ 2 * Real.exp t) := by
            have him_z : z_t.im = Real.exp t := by simp [z_t, geodesicLine_one_apply]
            rw [him_z, schottkyLetterRadius_def]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hnormSq
          have h2 : schottkyParam M ^ 2 * Real.exp t / (2 * schottkyParam M ^ 2 * Real.exp t) =
              1 / 2 := by
            field_simp [hpM_pos.ne', (Real.exp_pos t).ne']
          linarith
        | cons l' B' =>
          have hred_l' : FreeGroup.IsReduced (l' :: B') := isReduced_tail hred_B
          obtain ⟨h, hh, hdisk, -⟩ :=
            schottkyEvalWord_mem_pingDisk_and_im_lt (List.cons_ne_nil l' B') hred_l' hz
          simp only [List.head?_cons, Option.mem_some_iff] at hh
          subst hh
          let u := schottkyEvalWord (l' :: B') • z_t
          have hu_disk : u ∈ schottkyPingDisk l' := hdisk
          have hl'_mem : l' ∈ L := by
            rw [hAB]
            simp
          have hl'_le : l'.1 ≤ M := le_maxSchottkyIdx_of_mem hl'_mem
          have hl'_ne : l' ≠ (M, false) := by
            have := FreeGroup.ne_inv_of_isReduced_cons_cons hred_B
            simpa using this
          have hu_im : u.im < schottkyParam M := by
            have h1 : |((u : ℂ) - (schottkyLetterCenter l' : ℂ)).im| ≤
                ‖(u : ℂ) - (schottkyLetterCenter l' : ℂ)‖ := Complex.abs_im_le_norm _
            simp only [Complex.sub_im, UpperHalfPlane.coe_im, Complex.ofReal_im, sub_zero,
              abs_of_pos u.im_pos] at h1
            have h2 : u.im < schottkyLetterRadius l' := lt_of_le_of_lt h1 hu_disk
            have h3 : schottkyLetterRadius l' ≤ schottkyParam M := by
              rw [schottkyLetterRadius_def, schottkyParam_def, schottkyParam_def]
              exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hl'_le)
            linarith
          have hdiff := dist_center_sub_radius_ge_half_sq hl'_le hl'_ne
          have hnorm_u : schottkyParam M ^ 2 / 2 <
              ‖(u : ℂ) - (schottkyLetterCenter (M, false) : ℂ)‖ := by
            have htri := norm_add_le ((schottkyLetterCenter (M, false) : ℂ) - (u : ℂ))
              ((u : ℂ) - (schottkyLetterCenter l' : ℂ))
            rw [sub_add_sub_cancel, norm_sub_rev (schottkyLetterCenter (M, false) : ℂ) (u : ℂ),
              show ‖((schottkyLetterCenter (M, false) : ℂ) - (schottkyLetterCenter l' : ℂ))‖ =
                |schottkyLetterCenter (M, false) - schottkyLetterCenter l'| by
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]] at htri
            have hud : ‖(u : ℂ) - (schottkyLetterCenter l' : ℂ)‖ < schottkyLetterRadius l' :=
              hu_disk
            linarith
          have hev_cons : schottkyEvalWord ((M, true) :: l' :: B') • z_t =
              schottkyLetterGen (M, true) • u := by
            simp [schottkyEvalWord_cons, mul_smul, u]
          rw [hev_cons, im_schottkyLetterGen_smul]
          have hinv_t : schottkyInvLetter (M, true) = (M, false) := rfl
          rw [hinv_t]
          have hsq : (schottkyParam M ^ 2 / 2) ^ 2 ≤
              ‖(u : ℂ) - (schottkyLetterCenter (M, false) : ℂ)‖ ^ 2 := by
            nlinarith
          have h1 : schottkyLetterRadius (M, true) ^ 2 * u.im /
                ‖(u : ℂ) - (schottkyLetterCenter (M, false) : ℂ)‖ ^ 2 ≤
              schottkyParam M ^ 2 * schottkyParam M / (schottkyParam M ^ 2 / 2) ^ 2 := by
            have hn : schottkyLetterRadius (M, true) ^ 2 * u.im ≤
                schottkyParam M ^ 2 * schottkyParam M := by
              rw [schottkyLetterRadius_def]
              exact mul_le_mul_of_nonneg_left hu_im.le (by positivity)
            exact le_trans (div_le_div_of_nonneg_right hn (by positivity))
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
          have h2 : schottkyParam M ^ 2 * schottkyParam M / (schottkyParam M ^ 2 / 2) ^ 2 =
              4 / schottkyParam M := by
            field_simp [hpM_pos.ne']
            ring
          have h3 : 4 / schottkyParam M ≤ 1 := by
            rw [div_le_one hpM_pos]
            exact hpM_ge4
          linarith
      have hw1 : w_t.im ≤ 1 := le_trans him_le hv_le_one
      have hcosh := cosh_dist_geodesicLine_one_ge_div_im t w_t
      have hdiv : Real.exp t / 2 ≤ Real.exp t / (2 * w_t.im) :=
        div_le_div_of_nonneg_left (Real.exp_pos t).le (by positivity) (by linarith)
      linarith [Real.exp_pos (t / 3)]
    · obtain ⟨lM, hlM_mem, hlM_eq⟩ := exists_mem_maxSchottkyIdx hne
      have hM_false : (M, false) ∈ L := by
        rcases lM with ⟨m, b⟩
        simp only at hlM_eq
        subst hlM_eq
        cases b
        · exact hlM_mem
        · exact absurd hlM_mem hM_true
      obtain ⟨P, Q, hPQ, hP_not⟩ := exists_first_split (M, false) L hM_false
      have hP_lt : ∀ l ∈ P, l.1 < M := by
        intro l hl
        have hle : l.1 ≤ M := le_maxSchottkyIdx_of_mem (by rw [hPQ]; simp [hl])
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        rcases l with ⟨m, b⟩
        simp only at heq
        subst heq
        cases b
        · exact hP_not hl
        · exact hM_true (by rw [hPQ]; simp [hl])
      cases P with
      | nil =>
        have hw_eq : w_t = schottkyEvalWord ((M, false) :: Q) • z_t := by
          dsimp [w_t]
          rw [hPQ, List.nil_append]
        have hred_nil : FreeGroup.IsReduced ((M, false) :: Q) := by
          simpa [hPQ] using hred
        obtain ⟨h, hh, hdisk, him_lt⟩ :=
          schottkyEvalWord_mem_pingDisk_and_im_lt (List.cons_ne_nil _ _) hred_nil hz
        simp only [List.head?_cons, Option.mem_some_iff] at hh
        subst hh
        rw [← hw_eq] at hdisk him_lt
        have hre_sub : |w_t.re - schottkyLetterCenter (M, false)| < schottkyParam M := by
          have h1 : |(w_t : ℂ).re - schottkyLetterCenter (M, false)| ≤
              ‖(w_t : ℂ) - (schottkyLetterCenter (M, false) : ℂ)‖ := by
            simpa using Complex.abs_re_le_norm
              ((w_t : ℂ) - (schottkyLetterCenter (M, false) : ℂ))
          exact lt_of_le_of_lt h1 hdisk
        have htri : |schottkyLetterCenter (M, false)| ≤
            |schottkyLetterCenter (M, false) - w_t.re| + |w_t.re| := by
          simpa [sub_add_cancel] using abs_add_le (schottkyLetterCenter (M, false) - w_t.re) w_t.re
        rw [abs_sub_comm] at htri
        have hre_ge : schottkyParam M ^ 2 / 2 ≤ |w_t.re| := by
          have hc_abs : |schottkyLetterCenter (M, false)| = schottkyParam M ^ 2 + 1 := by
            rw [schottkyLetterCenter_false, abs_neg]
            exact abs_of_pos (by positivity)
          change |w_t.re - schottkyLetterCenter (M, false)| < schottkyParam M at hre_sub
          nlinarith
        have hre_sq : (schottkyParam M ^ 2 / 2) ^ 2 ≤ w_t.re ^ 2 := by
          rw [← sq_abs w_t.re]
          nlinarith
        have hw_im_lt : w_t.im < Real.exp t := by
          have him_z : z_t.im = Real.exp t := by simp [z_t, geodesicLine_one_apply]
          simpa [him_z] using him_lt
        have hcosh := cosh_dist_geodesicLine_one_ge_re_sq t w_t
        have hdiv : (schottkyParam M ^ 2 / 2) ^ 2 / (2 * Real.exp t ^ 2) ≤
            w_t.re ^ 2 / (2 * Real.exp t * w_t.im) := by
          refine le_trans (div_le_div_of_nonneg_right hre_sq (by positivity)) ?_
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          have : 2 * Real.exp t * w_t.im ≤ 2 * Real.exp t * Real.exp t :=
            mul_le_mul_of_nonneg_left hw_im_lt.le (by positivity)
          linarith [show 2 * Real.exp t ^ 2 = 2 * Real.exp t * Real.exp t by ring]
        have heq_p4 : (schottkyParam M ^ 2 / 2) ^ 2 / (2 * Real.exp t ^ 2) =
            schottkyParam M ^ 4 / (8 * Real.exp (2 * t)) := by
          have hexp : Real.exp (2 * t) = Real.exp t ^ 2 := by
            rw [two_mul, Real.exp_add, sq]
          rw [hexp]
          ring
        have hpow6 : (Real.exp (t / 3) * Real.exp (2 * t)) ^ 6 ≤ (schottkyParam M ^ 4) ^ 6 := by
          have hlhs : (Real.exp (t / 3) * Real.exp (2 * t)) ^ 6 = Real.exp (2 * t) ^ 7 := by
            have he6 : Real.exp (t / 3) ^ 6 = Real.exp (2 * t) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            calc (Real.exp (t / 3) * Real.exp (2 * t)) ^ 6
                = Real.exp (t / 3) ^ 6 * Real.exp (2 * t) ^ 6 := by ring
              _ = Real.exp (2 * t) * Real.exp (2 * t) ^ 6 := by rw [he6]
              _ = Real.exp (2 * t) ^ 7 := by ring
          rw [hlhs]
          have h1 : Real.exp (2 * t) ^ 7 ≤ (schottkyParam M ^ 3) ^ 7 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hcase1.le 7
          have h2 : schottkyParam M ^ 21 ≤ schottkyParam M ^ 24 :=
            pow_le_pow_right₀ (by linarith) (by norm_num)
          calc Real.exp (2 * t) ^ 7 ≤ (schottkyParam M ^ 3) ^ 7 := h1
            _ = schottkyParam M ^ 21 := by ring
            _ ≤ schottkyParam M ^ 24 := h2
            _ = (schottkyParam M ^ 4) ^ 6 := by ring
        have hmul_le : Real.exp (t / 3) * Real.exp (2 * t) ≤ schottkyParam M ^ 4 :=
          (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hpow6
        have hbound : Real.exp (t / 3) / 8 ≤ schottkyParam M ^ 4 / (8 * Real.exp (2 * t)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        linarith
      | cons p P' =>
        have hP_ne : p :: P' ≠ [] := List.cons_ne_nil _ _
        have hP_split : (p :: P').dropLast ++ [(p :: P').getLast hP_ne] = p :: P' :=
          List.dropLast_append_getLast hP_ne
        let P₀ := (p :: P').dropLast
        let l' := (p :: P').getLast hP_ne
        have hl'_mem : l' ∈ p :: P' := List.getLast_mem hP_ne
        have hl'_lt : l'.1 < M := hP_lt l' hl'_mem
        have h4p : 4 * schottkyParam l'.1 ≤ schottkyParam M :=
          four_mul_schottkyParam_le_of_lt hl'_lt
        have hpM16 : 16 ≤ schottkyParam M := by
          linarith [four_le_schottkyParam l'.1]
        have hL_eq : L = P₀ ++ l' :: (M, false) :: Q := by
          rw [hPQ, ← hP_split, List.append_assoc, List.singleton_append]
        have hred_l'MQ : FreeGroup.IsReduced (l' :: (M, false) :: Q) := by
          have hred' : FreeGroup.IsReduced (P₀ ++ l' :: (M, false) :: Q) := by rwa [← hL_eq]
          exact isReduced_append_right hred'
        have hred_MQ : FreeGroup.IsReduced ((M, false) :: Q) :=
          isReduced_tail hred_l'MQ
        let v := schottkyEvalWord ((M, false) :: Q) • z_t
        obtain ⟨h, hh, hv_disk, -⟩ :=
          schottkyEvalWord_mem_pingDisk_and_im_lt (List.cons_ne_nil _ _) hred_MQ hz
        simp only [List.head?_cons, Option.mem_some_iff] at hh
        subst hh
        have him_le : w_t.im ≤ (schottkyLetterGen l' • v).im := by
          have hred' : FreeGroup.IsReduced (P₀ ++ l' :: (M, false) :: Q) := by
            rwa [← hL_eq]
          have h1 := im_schottkyEvalWord_append_le P₀ (l' :: (M, false) :: Q)
            (List.cons_ne_nil _ _) hred' hz
          dsimp [w_t]
          rw [hL_eq]
          rwa [schottkyEvalWord_cons, mul_smul] at h1
        have hinv_lt : (schottkyInvLetter l').1 < M := by
          rw [schottkyInvLetter_def]
          exact hl'_lt
        have hdiff := dist_center_sub_pM_ge_half_sq hinv_lt
        have hrad_l' : schottkyLetterRadius l' ≤ schottkyParam M / 4 := by
          rw [schottkyLetterRadius_def]
          linarith
        have hv_im_lt : v.im < schottkyParam M := by
          have h1 : |((v : ℂ) - (schottkyLetterCenter (M, false) : ℂ)).im| ≤
              ‖(v : ℂ) - (schottkyLetterCenter (M, false) : ℂ)‖ := Complex.abs_im_le_norm _
          simp only [Complex.sub_im, UpperHalfPlane.coe_im, Complex.ofReal_im, sub_zero,
            abs_of_pos v.im_pos] at h1
          have h2 : v.im < schottkyLetterRadius (M, false) := lt_of_le_of_lt h1 hv_disk
          rwa [schottkyLetterRadius_def] at h2
        have hnorm_v : schottkyParam M ^ 2 / 2 ≤
            ‖(v : ℂ) - (schottkyLetterCenter (schottkyInvLetter l') : ℂ)‖ := by
          have htri := norm_add_le ((schottkyLetterCenter (M, false) : ℂ) - (v : ℂ))
            ((v : ℂ) - (schottkyLetterCenter (schottkyInvLetter l') : ℂ))
          rw [sub_add_sub_cancel, norm_sub_rev (schottkyLetterCenter (M, false) : ℂ) (v : ℂ),
            show ‖((schottkyLetterCenter (M, false) : ℂ) -
                (schottkyLetterCenter (schottkyInvLetter l') : ℂ))‖ =
              |schottkyLetterCenter (M, false) - schottkyLetterCenter (schottkyInvLetter l')| by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]] at htri
          have hvd : ‖(v : ℂ) - (schottkyLetterCenter (M, false) : ℂ)‖ <
              schottkyLetterRadius (M, false) := hv_disk
          rw [schottkyLetterRadius_def] at hvd
          linarith
        have hw_im_le : w_t.im ≤ 1 / (4 * schottkyParam M) := by
          have hstep : (schottkyLetterGen l' • v).im ≤ 1 / (4 * schottkyParam M) := by
            rw [im_schottkyLetterGen_smul]
            have hsq : (schottkyParam M ^ 2 / 2) ^ 2 ≤
                ‖(v : ℂ) - (schottkyLetterCenter (schottkyInvLetter l') : ℂ)‖ ^ 2 := by
              nlinarith
            have hnum : schottkyLetterRadius l' ^ 2 * v.im ≤
                (schottkyParam M / 4) ^ 2 * schottkyParam M := by
              have hr0 : 0 ≤ schottkyLetterRadius l' := (schottkyLetterRadius_pos l').le
              have hr2 : schottkyLetterRadius l' ^ 2 ≤ (schottkyParam M / 4) ^ 2 := by
                nlinarith
              exact mul_le_mul hr2 hv_im_lt.le v.im_pos.le (by positivity)
            have hdiv : schottkyLetterRadius l' ^ 2 * v.im /
                  ‖(v : ℂ) - (schottkyLetterCenter (schottkyInvLetter l') : ℂ)‖ ^ 2 ≤
                (schottkyParam M / 4) ^ 2 * schottkyParam M / (schottkyParam M ^ 2 / 2) ^ 2 :=
              le_trans (div_le_div_of_nonneg_right hnum (by positivity))
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
            have heq : (schottkyParam M / 4) ^ 2 * schottkyParam M /
                  (schottkyParam M ^ 2 / 2) ^ 2 = 1 / (4 * schottkyParam M) := by
              field_simp [hpM_pos.ne']
              ring
            linarith
          exact le_trans him_le hstep
        have hcosh := cosh_dist_geodesicLine_one_ge_div_im t w_t
        have hden : 2 * w_t.im ≤ 1 / (2 * schottkyParam M) := by
          have heq : 2 * (1 / (4 * schottkyParam M)) = 1 / (2 * schottkyParam M) := by
            field_simp [hpM_pos.ne']
            ring
          linarith
        have hdiv : 2 * schottkyParam M * Real.exp t ≤ Real.exp t / (2 * w_t.im) := by
          have heq : 2 * schottkyParam M * Real.exp t =
              Real.exp t / (1 / (2 * schottkyParam M)) := by
            field_simp [hpM_pos.ne']
          rw [heq]
          exact div_le_div_of_nonneg_left (Real.exp_pos t).le (by positivity) hden
        have hexp_pM : Real.exp (t / 3) ≤ schottkyParam M := by
          have hpow6 : Real.exp (t / 3) ^ 6 ≤ schottkyParam M ^ 6 := by
            have he6 : Real.exp (t / 3) ^ 6 = Real.exp (2 * t) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            have h36 : schottkyParam M ^ 3 ≤ schottkyParam M ^ 6 :=
              pow_le_pow_right₀ (by linarith) (by norm_num)
            linarith
          exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le hpM_pos.le (by norm_num)).mp hpow6
        have hexp_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht
        have hpM_le_mul : schottkyParam M ≤ 2 * schottkyParam M * Real.exp t := by
          nlinarith
        linarith [Real.exp_pos (t / 3)]

/-- The vertical ray `[i, ∞)` has infinite asymptotic fineness in `schottkyGroup`. -/
theorem rayAsymptoticFineness_schottkyGroup : rayAsymptoticFineness schottkyGroup 1 = ⊤ := by
  rw [rayAsymptoticFineness_eq_top_iff, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun _ hb ↦ (not_top_lt hb).elim⟩
  let R : ℝ := a.toReal + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    dsimp [R]
    linarith
  have ha_lt : a < ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt ha)]
    exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (lt_add_one _)
  let T : ℝ := max 0 (3 * Real.log (8 * Real.cosh R + 8))
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have ht_log : 3 * Real.log (8 * Real.cosh R + 8) ≤ t := le_trans (le_max_right _ _) ht
  have hle_inj : ENNReal.ofReal R ≤ injRadius schottkyGroup (geodesicLine 1 t) := by
    rw [le_injRadius_iff]
    intro γ hγ
    obtain ⟨x, hx⟩ := mem_schottkyGroup_iff.mp γ.2
    have hx1 : x ≠ 1 := by
      rintro rfl
      apply hγ
      ext1
      simpa using hx.symm
    have hne_w : FreeGroup.toWord x ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hx1
    have hcosh_ge :=
      cosh_dist_geodesicLine_one_ge_of_ne_one ht0 hne_w FreeGroup.isReduced_toWord
    rw [← schottkyHom_eq_evalWord, hx] at hcosh_ge
    have hexp_pos : 0 < 8 * Real.cosh R + 8 := by
      have := Real.one_le_cosh R
      linarith
    have hexp_ge : 8 * Real.cosh R + 8 ≤ Real.exp (t / 3) := by
      calc 8 * Real.cosh R + 8
          = Real.exp (Real.log (8 * Real.cosh R + 8)) := (Real.exp_log hexp_pos).symm
        _ ≤ Real.exp (t / 3) := Real.exp_le_exp.mpr (by linarith)
    have hcosh_gt : Real.cosh R <
        Real.cosh (dist (geodesicLine 1 t) ((γ : PSL(2, ℝ)) • geodesicLine 1 t)) := by
      linarith
    have hdist_gt : R < dist (geodesicLine 1 t) ((γ : PSL(2, ℝ)) • geodesicLine 1 t) := by
      by_contra hle
      push Not at hle
      have hmon : Real.cosh (dist (geodesicLine 1 t) ((γ : PSL(2, ℝ)) • geodesicLine 1 t)) ≤
          Real.cosh R :=
        Real.cosh_le_cosh.mpr
          (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hR_pos.le]; exact hle)
      linarith
    exact ENNReal.ofReal_le_ofReal hdist_gt.le
  exact lt_of_lt_of_le ha_lt hle_inj

/-- **Intended-domain joint non-vacuity witness for Theorem 1.1 (`\label{pa}`)**:
`schottkyGroup ≤ PSL(2, ℝ)` is discrete, torsion-free, purely hyperbolic (no parabolic or elliptic
elements), not geometrically finite, non-elementary, has `∞ ∈ irregularLimitSet schottkyGroup`,
has an irregular horocycle orbit at `unitTangentProj schottkyGroup 1` with infinite asymptotic
fineness `rayAsymptoticFineness schottkyGroup 1 = ⊤`, and satisfies the main dichotomy. -/
theorem schottkyGroup_dichotomy_witness :
    (∀ γ : schottkyGroup, γ ≠ 1 → orderOf γ = 0) ∧
    (∀ γ : schottkyGroup, ¬Matrix.ProjectiveSpecialLinearGroup.IsParabolic (γ : PSL(2, ℝ))) ∧
    (∀ A : SL(2, ℝ), (A : PSL(2, ℝ)) ∈ schottkyGroup → (A : PSL(2, ℝ)) ≠ 1 →
      ¬Matrix.GeneralLinearGroup.IsElliptic (Matrix.SpecialLinearGroup.mapGL ℝ A)) ∧
    ¬IsGeometricallyFinite schottkyGroup ∧
    IsNonElementary schottkyGroup ∧
    (∞ : OnePoint ℝ) ∈ irregularLimitSet schottkyGroup ∧
    IsIrregularHorocycleOrbit schottkyGroup (unitTangentProj schottkyGroup 1) ∧
    rayAsymptoticFineness schottkyGroup 1 = ⊤ ∧
    (IsRecurrentHorocycleOrbit schottkyGroup (unitTangentProj schottkyGroup 1) ∨
      ¬IsHorocycleMinimal schottkyGroup
        (closure (horocycleOrbit schottkyGroup (unitTangentProj schottkyGroup 1)))) := by
  have := discreteTopology_schottkyGroup
  exact ⟨torsionFree_schottkyGroup, no_parabolic_schottkyGroup,
    fun _ hA hne ↦ no_elliptic_schottkyGroup hA hne, not_isGeometricallyFinite_schottkyGroup,
    isNonElementary_schottkyGroup, infty_mem_irregularLimitSet_schottkyGroup,
    isIrregularHorocycleOrbit_schottkyGroup, rayAsymptoticFineness_schottkyGroup,
    mainTheorem_dichotomy_one schottkyGroup isIrregularHorocycleOrbit_schottkyGroup⟩

/-- Non-vacuity witness for `tendsto_bottomLeft_zero_of_bounded_mul`: along the vertical ray of
`schottkyGroup`, the sequence `A n := (hMat n)⁻¹` satisfies all hypotheses of Lemma 3.1, Lemma 3.2,
and uniform product-boundedness `|A n 0 0 * A n 1 0| ≤ 2`, yielding `A n 1 0 → 0`. -/
theorem tendsto_bottomLeft_zero_witness :
    ∃ (A : ℕ → SL(2, ℝ)) (c d : ℝ),
      (∀ n, ((A n : PSL(2, ℝ))) ∈ schottkyGroup) ∧
      (∀ n, ((A n : PSL(2, ℝ))) ≠ 1) ∧
      Tendsto (fun n ↦ upperHalfPlaneToSphere (((A n : PSL(2, ℝ))) • UpperHalfPlane.I))
        atTop (𝓝 (∞ : OnePoint ℂ)) ∧
      Tendsto (fun n ↦ A n 1 0) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ A n 1 1) atTop (𝓝 d) ∧
      0 < c ^ 2 + d ^ 2 ∧
      ((Tendsto (fun n ↦ |A n 0 0|) atTop atTop) ∨
        (∃ a : ℝ, Tendsto (fun n ↦ A n 0 0) atTop (𝓝 a))) ∧
      (∃ C : ℝ, ∀ n, |A n 0 0 * A n 1 0| ≤ C) ∧
      Tendsto (fun n ↦ A n 1 0) atTop (𝓝 0) := by
  let A : ℕ → SL(2, ℝ) := fun n ↦ (hMat n)⁻¹
  have hA00 (n : ℕ) : A n 0 0 = (schottkyParam n ^ 2 + 1) / schottkyParam n :=
    hMat_inv_zero_zero n
  have hA10 (n : ℕ) : A n 1 0 = -(1 / schottkyParam n) :=
    hMat_inv_one_zero n
  have hmem (n : ℕ) : ((A n : PSL(2, ℝ))) ∈ schottkyGroup := inv_hMat_mem_schottkyGroup n
  have hne (n : ℕ) : ((A n : PSL(2, ℝ))) ≠ 1 := by
    intro h1
    have hcases := Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp h1
    have hpos : 0 < schottkyParam n := schottkyParam_pos n
    have h10 : (1 : SL(2, ℝ)) 1 0 = 0 := by simp
    have hneg_entry (M : SL(2, ℝ)) : (-M : SL(2, ℝ)) 1 0 = -(M 1 0) := rfl
    rcases hcases with h | h <;> have hc := congrArg (fun M : SL(2, ℝ) ↦ M 1 0) h
    · rw [hA10, h10] at hc
      linarith [one_div_pos.mpr hpos]
    · rw [h10, hneg_entry, hA10] at hc
      linarith [one_div_pos.mpr hpos]
  have hc : Tendsto (fun n ↦ A n 1 0) atTop (𝓝 (0 : ℝ)) := by
    have heq : (fun n ↦ A n 1 0) = fun n ↦ -(1 / schottkyParam n) := by
      ext n; exact hA10 n
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_schottkyParam_atTop).neg
  have hd : Tendsto (fun n ↦ A n 1 1) atTop (𝓝 (3 : ℝ)) := by
    have heq : (fun n ↦ A n 1 1) =
        fun n ↦ 3 + 2 * schottkyParam n / (schottkyParam n ^ 2 + 1) := by
      ext n; exact hMat_inv_one_one n
    rw [heq]
    have hfrac : Tendsto (fun n ↦ 2 * schottkyParam n / (schottkyParam n ^ 2 + 1))
        atTop (𝓝 (0 : ℝ)) := by
      have hdiv : Tendsto (fun n ↦ (2 / schottkyParam n) / (1 + (schottkyParam n ^ 2)⁻¹))
          atTop (𝓝 ((0 : ℝ) / (1 + 0))) := by
        refine (tendsto_const_nhds.div_atTop tendsto_schottkyParam_atTop).div ?_ (by norm_num)
        exact tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_schottkyParam_atTop))
      simp only [zero_div] at hdiv
      refine hdiv.congr fun n ↦ ?_
      have hp := (schottkyParam_pos n).ne'
      have hs : schottkyParam n ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hp, hs]
    simpa using tendsto_const_nhds.add hfrac
  have ha : Tendsto (fun n ↦ |A n 0 0|) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    filter_upwards [tendsto_schottkyParam_atTop.eventually (eventually_gt_atTop B)] with n hn
    have hp := schottkyParam_pos n
    have hpos : 0 ≤ A n 0 0 := by
      rw [hA00]
      positivity
    rw [abs_of_nonneg hpos, hA00, le_div_iff₀ hp]
    nlinarith
  have hbdd : ∃ C : ℝ, ∀ n, |A n 0 0 * A n 1 0| ≤ C := by
    refine ⟨2, fun n ↦ ?_⟩
    have hp := schottkyParam_pos n
    have hp4 := four_le_schottkyParam n
    rw [hA00, hA10]
    have heq : (schottkyParam n ^ 2 + 1) / schottkyParam n * -(1 / schottkyParam n) =
        -((schottkyParam n ^ 2 + 1) / schottkyParam n ^ 2) := by
      field_simp [hp.ne']
    rw [heq, abs_neg, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨A, 0, 3, hmem, hne, tendsto_inv_hMat_smul_I_infty, hc, hd, by norm_num,
    Or.inl ha, hbdd, tendsto_bottomLeft_zero_of_bounded_mul schottkyGroup
      rayAsymptoticFineness_schottkyGroup A hmem hne tendsto_inv_hMat_smul_I_infty hc hd
      (by norm_num) (Or.inl ha) hbdd⟩

end Papers.arxiv_2512_13519
