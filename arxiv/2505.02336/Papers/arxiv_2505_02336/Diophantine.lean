module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02336.TwoHoleSurvivor

import Papers.arxiv_2505_02336.ExtremeDimensions

/-!
# Diophantine Shrinking Targets and Quantitative Non-Recurrence for Moving-Hole Shifts

Hausdorff-dimension preservation under iterates of the expanding map `MovingHole.timesModOne`,
shrinking-target limsup sets $W(\{B_n\})$ and badly approximable liminf sets $K(\{B_n\})$,
non-dense orbit sets $K(y)$, and quantitative recurrence $R(\phi)$ and non-recurrence $E(\phi)$ sets
for base-$b$ open dynamical systems (`arXiv:2505.02336`).

## Main declarations

* Expanding map dimension preservation:
  `MovingHole.timesModOne_iterate_mem_Ico`, `MovingHole.dimH_image_timesModOne_iterate`,
  `MovingHole.dimH_preimage_timesModOne_iterate_Ico`.
* Shrinking targets, badly approximable sets, & non-dense orbits:
  `MovingHole.shrinkingTargetSet`, `MovingHole.badlyApproxSet`,
  `MovingHole.badlyApproxSet_eq_diff`, `MovingHole.shrinkingTargetSet_eq_diff`,
  `MovingHole.shrinkingTargetSet_eq_inter_limsup`, `MovingHole.badlyApproxSet_eq_inter_liminf`,
  `MovingHole.exists_mem_and_notMem_shrinkingTargetSet`,
  `MovingHole.dimH_badlyApproxSet_eq_iSup`, `MovingHole.isBoundedUnder_diam_of_subset_Ico`,
  `MovingHole.dimH_badlyApproxSet_eq_one_of_tendsto_diam`,
  `MovingHole.liminf_diam_eq_zero_of_dimH_badlyApproxSet_eq_one`,
  `MovingHole.dimH_badlyApproxSet_eq_one_iff_of_tendsto_diam`,
  `MovingHole.dimH_badlyApproxSet_ball_eq_one_of_tendsto_radius`,
  `MovingHole.frequently_radius_lt_of_dimH_badlyApproxSet_ball_eq_one`,
  `MovingHole.liminf_radius_eq_zero_of_dimH_badlyApproxSet_ball_eq_one`,
  `MovingHole.dimH_badlyApproxSet_ball_eq_one_iff_of_tendsto_radius`,
  `MovingHole.exists_dimH_badlyApproxSet_eq_one`, `MovingHole.exists_dimH_badlyApproxSet_lt_one`,
  `MovingHole.nonDenseOrbitSet`, `MovingHole.nonDenseOrbitSet_subset_badlyApproxSet`,
  `MovingHole.dimH_nonDenseOrbitSet_eq_one`, `MovingHole.nonDenseOrbitSet_nonempty`,
  `MovingHole.self_notMem_nonDenseOrbitSet`.
* Quantitative recurrence & non-recurrence sets:
  `MovingHole.quantRecurrenceSet`, `MovingHole.nonRecurrenceSet`,
  `MovingHole.nonRecurrenceSet_eq_diff`, `MovingHole.quantRecurrenceSet_eq_diff`,
  `MovingHole.zero_mem_quantRecurrenceSet`, `MovingHole.dimH_nonRecurrenceSet_eq_iSup`,
  `MovingHole.dimH_nonRecurrenceSet_eq_one_of_tendsto_zero`,
  `MovingHole.isBoundedUnder_of_dimH_nonRecurrenceSet_eq_one`,
  `MovingHole.liminf_eq_zero_of_dimH_nonRecurrenceSet_eq_one`,
  `MovingHole.dimH_nonRecurrenceSet_eq_one_iff_of_tendsto`,
  `MovingHole.exists_dimH_nonRecurrenceSet_eq_one`,
  `MovingHole.exists_dimH_nonRecurrenceSet_lt_one`.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  - Equations `\label{def:Gamma}` & `\label{eq:dec3-3}`: `MovingHole.shrinkingTargetSet`,
    `MovingHole.badlyApproxSet`, `MovingHole.badlyApproxSet_eq_diff`,
    `MovingHole.dimH_image_timesModOne_iterate`, `MovingHole.dimH_preimage_timesModOne_iterate_Ico`,
    `MovingHole.dimH_badlyApproxSet_eq_iSup`.
  - Theorem `\label{thm:otwillappro}`: `MovingHole.isBoundedUnder_diam_of_subset_Ico`,
    `MovingHole.dimH_badlyApproxSet_eq_one_of_tendsto_diam`,
    `MovingHole.liminf_diam_eq_zero_of_dimH_badlyApproxSet_eq_one`,
    `MovingHole.dimH_badlyApproxSet_ball_eq_one_of_tendsto_radius`,
    `MovingHole.liminf_radius_eq_zero_of_dimH_badlyApproxSet_ball_eq_one`.
  - Remark `\label{rem:K(Bn)}`: `MovingHole.dimH_badlyApproxSet_eq_one_iff_of_tendsto_diam`,
    `MovingHole.dimH_badlyApproxSet_ball_eq_one_iff_of_tendsto_radius`,
    `MovingHole.nonDenseOrbitSet`, `MovingHole.nonDenseOrbitSet_subset_badlyApproxSet`,
    `MovingHole.dimH_nonDenseOrbitSet_eq_one`.
  - Equation `\label{eq:dimension-E}`, Theorem `\label{thm:notrecurrence}`, & remark:
    `MovingHole.quantRecurrenceSet`, `MovingHole.nonRecurrenceSet`,
    `MovingHole.nonRecurrenceSet_eq_diff`, `MovingHole.dimH_nonRecurrenceSet_eq_iSup`,
    `MovingHole.dimH_nonRecurrenceSet_eq_one_of_tendsto_zero`,
    `MovingHole.isBoundedUnder_of_dimH_nonRecurrenceSet_eq_one`,
    `MovingHole.liminf_eq_zero_of_dimH_nonRecurrenceSet_eq_one`,
    `MovingHole.dimH_nonRecurrenceSet_eq_one_iff_of_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace MovingHole

/-! ### 1. Expanding circle-map dimension preservation -/

section ExpandingMapDimension

private lemma dimH_image_affine_pos {a : ℝ} (ha : 0 < a) (c : ℝ) (A : Set ℝ) :
    dimH ((fun x : ℝ ↦ a * x + c) '' A) = dimH A := by
  have hlip_aux : ∀ {r : ℝ} (hr : 0 < r) (t : ℝ) (S : Set ℝ),
      dimH ((fun x : ℝ ↦ r * x + t) '' S) ≤ dimH S := fun {r} hr t S ↦ by
    have hlip : LipschitzWith (Real.toNNReal r) (fun x : ℝ ↦ r * x + t) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.coe_toNNReal r hr.le, Real.dist_eq, Real.dist_eq,
          show (r * x + t) - (r * y + t) = r * (x - y) by ring, abs_mul, abs_of_pos hr]
    exact hlip.dimH_image_le S
  refine le_antisymm (hlip_aux ha c A) ?_
  have hinv_eq : (fun y : ℝ ↦ a⁻¹ * y + (-a⁻¹ * c)) '' ((fun x : ℝ ↦ a * x + c) '' A) = A := by
    ext x; simp only [mem_image]
    refine ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ ?_, fun hx ↦ ⟨a * x + c, ⟨x, hx, rfl⟩, ?_⟩⟩
    · have hzx : z = x := by rw [← hx, ← hy]; field_simp [ha.ne']; ring
      exact hzx ▸ hz
    · field_simp [ha.ne']; ring
  have hle := hlip_aux (inv_pos.mpr ha) (-a⁻¹ * c) ((fun x : ℝ ↦ a * x + c) '' A)
  rwa [hinv_eq] at hle

private lemma dimH_image_timesModOne_one {b : ℕ} (hb : 1 ≤ b) {S : Set ℝ}
    (hS : S ⊆ Set.Ico (0 : ℝ) 1) :
    dimH (timesModOne b '' S) = dimH S := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  let piece : Fin b → Set ℝ := fun j ↦ S ∩ Set.Ico ((j.1 : ℝ) / b) (((j.1 : ℝ) + 1) / b)
  have hS_union : S = ⋃ j : Fin b, piece j := by
    ext x; simp only [mem_iUnion, piece, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    have hxIco := hS hx
    have hbx_nn : 0 ≤ (b : ℝ) * x := mul_nonneg hb_pos.le hxIco.1
    have hbx_lt : (b : ℝ) * x < b := by nlinarith [hxIco.2]
    let k : ℕ := ⌊(b : ℝ) * x⌋₊
    refine ⟨⟨k, (Nat.floor_lt hbx_nn).mpr hbx_lt⟩, hx,
      (div_le_iff₀ hb_pos).mpr (by have := Nat.floor_le hbx_nn; dsimp [k]; linarith),
      (lt_div_iff₀ hb_pos).mpr (by have := Nat.lt_floor_add_one ((b : ℝ) * x); dsimp [k]; linarith)⟩
  have hpiece_img : ∀ j : Fin b,
      timesModOne b '' piece j = (fun x : ℝ ↦ (b : ℝ) * x + (-(j.1 : ℝ))) '' piece j := fun j ↦ by
    refine Set.image_congr fun x ⟨_, hlo, hhi⟩ ↦ ?_
    have hj_lo : (j.1 : ℝ) ≤ (b : ℝ) * x := by have := (div_le_iff₀ hb_pos).mp hlo; linarith
    have hj_hi : (b : ℝ) * x < (j.1 : ℝ) + 1 := by have := (lt_div_iff₀ hb_pos).mp hhi; linarith
    have hmul : (b : ℝ) * x = ((j.1 : ℤ) : ℝ) + ((b : ℝ) * x + (-(j.1 : ℝ))) := by push_cast; ring
    rw [timesModOne_apply]
    conv_lhs => rw [hmul, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  calc dimH (timesModOne b '' S)
      = dimH (timesModOne b '' ⋃ j : Fin b, piece j) := by rw [← hS_union]
    _ = dimH (⋃ j : Fin b, timesModOne b '' piece j) := by rw [Set.image_iUnion]
    _ = ⨆ j : Fin b, dimH (timesModOne b '' piece j) := dimH_iUnion _
    _ = ⨆ j : Fin b, dimH (piece j) :=
        iSup_congr fun j ↦ by rw [hpiece_img j, dimH_image_affine_pos hb_pos]
    _ = dimH (⋃ j : Fin b, piece j) := (dimH_iUnion _).symm
    _ = dimH S := by rw [← hS_union]

private lemma timesModOne_iterate_zero (b n : ℕ) : (timesModOne b)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, timesModOne_apply, mul_zero, Int.fract_zero]

private lemma timesModOne_one_div_sub_one {b : ℕ} (hb : 3 ≤ b) :
    1 / ((b : ℝ) - 1) ∈ Set.Ico (0 : ℝ) 1 ∧
      timesModOne b (1 / ((b : ℝ) - 1)) = 1 / ((b : ℝ) - 1) := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hIco : 1 / ((b : ℝ) - 1) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one hb1_pos]; linarith⟩
  refine ⟨hIco, ?_⟩; rw [timesModOne_apply]
  have hmul : (b : ℝ) * (1 / ((b : ℝ) - 1)) = ((1 : ℤ) : ℝ) + 1 / ((b : ℝ) - 1) := by
    push_cast; field_simp [hb1_pos.ne']; ring
  conv_lhs => rw [hmul, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨hIco.1, hIco.2⟩

/-- Every iterate `(timesModOne b)^[n] x` of a point `x ∈ Set.Ico (0 : ℝ) 1` remains in
`Set.Ico (0 : ℝ) 1`. -/
theorem timesModOne_iterate_mem_Ico (b : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    (timesModOne b)^[n] x ∈ Set.Ico (0 : ℝ) 1 := by
  cases n with
  | zero => exact hx
  | succ n => rw [Function.iterate_succ_apply']; exact timesModOne_mem_Ico b _

/-- For `1 ≤ b` and any `S ⊆ Set.Ico (0 : ℝ) 1`, iterating `timesModOne b` preserves Hausdorff
dimension: `dimH ((timesModOne b)^[n] '' S) = dimH S`. -/
theorem dimH_image_timesModOne_iterate {b : ℕ} (hb : 1 ≤ b) (n : ℕ) {S : Set ℝ}
    (hS : S ⊆ Set.Ico (0 : ℝ) 1) : dimH ((timesModOne b)^[n] '' S) = dimH S := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub_n : (timesModOne b)^[n] '' S ⊆ Set.Ico (0 : ℝ) 1 := by
      rintro _ ⟨x, hx, rfl⟩; exact timesModOne_iterate_mem_Ico b (hS hx) n
    rw [Function.iterate_succ', Set.image_comp, dimH_image_timesModOne_one hb hsub_n, ih]

private lemma timesModOne_iterate_div_pow {b : ℕ} (hb : 1 ≤ b) (n : ℕ) {y : ℝ}
    (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    y / (b : ℝ) ^ n ∈ Set.Ico (0 : ℝ) 1 ∧ (timesModOne b)^[n] (y / (b : ℝ) ^ n) = y := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  induction n with
  | zero => simp [hy]
  | succ n ih =>
    refine ⟨⟨div_nonneg hy.1 (by positivity),
      (div_lt_one (by positivity)).mpr (hy.2.trans_le (one_le_pow₀ hb1))⟩, ?_⟩
    rw [Function.iterate_succ_apply, timesModOne_apply,
      show (b : ℝ) * (y / (b : ℝ) ^ (n + 1)) = y / (b : ℝ) ^ n by rw [pow_succ']; field_simp [hb0],
      Int.fract_eq_self.mpr ⟨ih.1.1, ih.1.2⟩, ih.2]

/-- For `1 ≤ b` and any `T ⊆ Set.Ico (0 : ℝ) 1`, taking the restricted preimage under
`(timesModOne b)^[n]` inside `[0, 1)` preserves Hausdorff dimension. -/
theorem dimH_preimage_timesModOne_iterate_Ico {b : ℕ} (hb : 1 ≤ b) (n : ℕ) {T : Set ℝ}
    (hT : T ⊆ Set.Ico (0 : ℝ) 1) :
    dimH {x ∈ Set.Ico (0 : ℝ) 1 | (timesModOne b)^[n] x ∈ T} = dimH T := by
  let S : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | (timesModOne b)^[n] x ∈ T}
  have hS_sub : S ⊆ Set.Ico (0 : ℝ) 1 := fun _ hx ↦ hx.1
  have himg : (timesModOne b)^[n] '' S = T := by
    ext y; refine ⟨by rintro ⟨x, ⟨_, hxT⟩, rfl⟩; exact hxT, fun hyT ↦ ?_⟩
    obtain ⟨hxIco, hxeq⟩ := timesModOne_iterate_div_pow hb n (hT hyT)
    exact ⟨y / (b : ℝ) ^ n, ⟨hxIco, hxeq.symm ▸ hyT⟩, hxeq⟩
  change dimH S = dimH T
  rw [← himg]; exact (dimH_image_timesModOne_iterate hb n hS_sub).symm

end ExpandingMapDimension

/-! ### 2. Shrinking targets, badly approximable sets, and non-dense orbits -/

section ShrinkingTargets

/-- Shrinking-target limsup set `W({B_n})` of points in `[0, 1)` whose `timesModOne b` orbit hits
`B n` infinitely often. -/
noncomputable def shrinkingTargetSet (b : ℕ) (B : ℕ → Set ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, (timesModOne b)^[n] x ∈ B n}
theorem shrinkingTargetSet_def (b : ℕ) (B : ℕ → Set ℝ) :
    shrinkingTargetSet b B =
      {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, (timesModOne b)^[n] x ∈ B n} := rfl
@[simp, grind =]
theorem mem_shrinkingTargetSet_iff (b : ℕ) (B : ℕ → Set ℝ) (x : ℝ) :
    x ∈ shrinkingTargetSet b B ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ᶠ n in atTop, (timesModOne b)^[n] x ∈ B n := Iff.rfl

/-- Badly approximable liminf set `K({B_n})` of points in `[0, 1)` whose `timesModOne b` orbit
eventually avoids `B n`. -/
noncomputable def badlyApproxSet (b : ℕ) (B : ℕ → Set ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∀ᶠ n in atTop, (timesModOne b)^[n] x ∉ B n}
theorem badlyApproxSet_def (b : ℕ) (B : ℕ → Set ℝ) :
    badlyApproxSet b B =
      {x ∈ Set.Ico (0 : ℝ) 1 | ∀ᶠ n in atTop, (timesModOne b)^[n] x ∉ B n} := rfl
@[simp, grind =]
theorem mem_badlyApproxSet_iff (b : ℕ) (B : ℕ → Set ℝ) (x : ℝ) :
    x ∈ badlyApproxSet b B ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ᶠ n in atTop, (timesModOne b)^[n] x ∉ B n := Iff.rfl

/-- `badlyApproxSet b B` is the complement of `shrinkingTargetSet b B` inside `[0, 1)`. -/
theorem badlyApproxSet_eq_diff (b : ℕ) (B : ℕ → Set ℝ) :
    badlyApproxSet b B = Set.Ico (0 : ℝ) 1 \ shrinkingTargetSet b B := by
  ext x; simp only [mem_badlyApproxSet_iff, Set.mem_sdiff, mem_shrinkingTargetSet_iff, not_and,
    Filter.not_frequently]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩⟩

/-- `shrinkingTargetSet b B` is the complement of `badlyApproxSet b B` inside `[0, 1)`. -/
theorem shrinkingTargetSet_eq_diff (b : ℕ) (B : ℕ → Set ℝ) :
    shrinkingTargetSet b B = Set.Ico (0 : ℝ) 1 \ badlyApproxSet b B := by
  ext x; simp only [mem_shrinkingTargetSet_iff, Set.mem_sdiff, mem_badlyApproxSet_iff, not_and,
    Filter.not_eventually, not_not]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩⟩

/-- Set-theoretic limsup characterization of `shrinkingTargetSet b B` as
`[0, 1) ∩ Filter.limsup (fun n ↦ (timesModOne b)^[n] ⁻¹' B n) atTop`. -/
theorem shrinkingTargetSet_eq_inter_limsup (b : ℕ) (B : ℕ → Set ℝ) :
    shrinkingTargetSet b B =
      Set.Ico (0 : ℝ) 1 ∩ Filter.limsup (fun n : ℕ ↦ (timesModOne b)^[n] ⁻¹' B n) atTop := by
  ext x; simp only [mem_shrinkingTargetSet_iff, mem_inter_iff, mem_limsup_iff_frequently_mem,
    mem_preimage]

/-- Set-theoretic liminf characterization of `badlyApproxSet b B` as
`[0, 1) ∩ Filter.liminf (fun n ↦ (timesModOne b)^[n] ⁻¹' ([0, 1) \ B n)) atTop`. -/
theorem badlyApproxSet_eq_inter_liminf (b : ℕ) (B : ℕ → Set ℝ) :
    badlyApproxSet b B = Set.Ico (0 : ℝ) 1 ∩
      Filter.liminf (fun n : ℕ ↦ (timesModOne b)^[n] ⁻¹' (Set.Ico (0 : ℝ) 1 \ B n)) atTop := by
  ext x; simp only [mem_badlyApproxSet_iff, mem_inter_iff, mem_liminf_iff_eventually_mem,
    mem_preimage, Set.mem_sdiff]
  exact ⟨fun ⟨hx, hev⟩ ↦ ⟨hx, hev.mono fun n hn ↦ ⟨timesModOne_iterate_mem_Ico b hx n, hn⟩⟩,
    fun ⟨hx, hev⟩ ↦ ⟨hx, hev.mono fun _ hn ↦ hn.2⟩⟩

/-- Non-vacuity and non-tautology witness: for `3 ≤ b`, there exist shrinking open balls `B n` in
`[0, 1)` and points `x₁, x₂ ∈ Set.Ico (0 : ℝ) 1` such that `x₁ ∈ shrinkingTargetSet b B`
(`x₁ ∉ badlyApproxSet b B`) and `x₂ ∈ badlyApproxSet b B` (`x₂ ∉ shrinkingTargetSet b B`). -/
theorem exists_mem_and_notMem_shrinkingTargetSet {b : ℕ} (hb : 3 ≤ b) :
    ∃ (B : ℕ → Set ℝ) (x₁ x₂ : ℝ),
      (∀ n : ℕ, B n ⊆ Set.Ico (0 : ℝ) 1 ∧ (B n).Nonempty) ∧
      x₁ ∈ shrinkingTargetSet b B ∧ x₁ ∉ badlyApproxSet b B ∧
      x₂ ∈ badlyApproxSet b B ∧ x₂ ∉ shrinkingTargetSet b B := by
  let B : ℕ → Set ℝ := fun n ↦ Set.Ico (0 : ℝ) 1 ∩ Metric.ball 0 (1 / ((n : ℝ) + 1))
  obtain ⟨hx₂Ico, hx₂_fix⟩ := timesModOne_one_div_sub_one hb
  let x₂ : ℝ := 1 / ((b : ℝ) - 1)
  have hiter_x₂ : ∀ n : ℕ, (timesModOne b)^[n] x₂ = x₂ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hx₂_fix]
  have hx₁_mem : (0 : ℝ) ∈ shrinkingTargetSet b B :=
    ⟨⟨le_rfl, zero_lt_one⟩, Eventually.frequently (Eventually.of_forall fun n ↦ by
      rw [timesModOne_iterate_zero]; exact ⟨⟨le_rfl, zero_lt_one⟩, mem_ball_self (by positivity)⟩)⟩
  have hx₂_mem : x₂ ∈ badlyApproxSet b B := by
    have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
    have hx₂_pos : 0 < x₂ := div_pos zero_lt_one (by linarith)
    refine ⟨hx₂Ico, ?_⟩
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hx₂_pos)] with
      n hn hmem
    rw [hiter_x₂ n] at hmem
    have hd : x₂ < 1 / ((n : ℝ) + 1) := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hx₂_pos] using mem_ball.mp hmem.2
    linarith
  refine ⟨B, 0, x₂, fun n ↦ ⟨inter_subset_left, 0, ⟨le_rfl, zero_lt_one⟩,
      mem_ball_self (by positivity)⟩, hx₁_mem, ?_, hx₂_mem, ?_⟩
  · rw [badlyApproxSet_eq_diff]; exact fun h ↦ h.2 hx₁_mem
  · rw [shrinkingTargetSet_eq_diff]; exact fun h ↦ h.2 hx₂_mem

private lemma dimH_eventually_avoid_from_eq {b : ℕ} (hb : 1 ≤ b) (B : ℕ → Set ℝ) (n : ℕ) :
    dimH {x ∈ Set.Ico (0 : ℝ) 1 | ∀ j : ℕ, n ≤ j → (timesModOne b)^[j] x ∉ B j} =
      dimH {y ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ, (timesModOne b)^[k] y ∉ B (k + n)} := by
  let Ktilde : Set ℝ := {y ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ, (timesModOne b)^[k] y ∉ B (k + n)}
  have hset : {x ∈ Set.Ico (0 : ℝ) 1 | ∀ j : ℕ, n ≤ j → (timesModOne b)^[j] x ∉ B j} =
      {x ∈ Set.Ico (0 : ℝ) 1 | (timesModOne b)^[n] x ∈ Ktilde} := by
    ext x
    refine ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, timesModOne_iterate_mem_Ico b hx n, fun k ↦ ?_⟩,
      fun ⟨hx, _, htn⟩ ↦ ⟨hx, fun j hj ↦ ?_⟩⟩
    · rw [← Function.iterate_add_apply]; exact hn (k + n) (Nat.le_add_left n k)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
      simpa only [Function.iterate_add_apply] using htn k
  rw [hset]
  exact dimH_preimage_timesModOne_iterate_Ico hb n (T := Ktilde) (fun _ hy ↦ hy.1)

/-- Countable-union and shift-invariance formula for `dimH (badlyApproxSet b B)` when `1 ≤ b`. -/
theorem dimH_badlyApproxSet_eq_iSup {b : ℕ} (hb : 1 ≤ b) (B : ℕ → Set ℝ) :
    dimH (badlyApproxSet b B) =
      ⨆ n : ℕ, dimH {y ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ, (timesModOne b)^[k] y ∉ B (k + n)} := by
  have hunion : badlyApproxSet b B = ⋃ n : ℕ,
      {x ∈ Set.Ico (0 : ℝ) 1 | ∀ j : ℕ, n ≤ j → (timesModOne b)^[j] x ∉ B j} := by
    ext x; simp only [mem_badlyApproxSet_iff, eventually_atTop, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨hx, n, hn⟩ ↦ ⟨n, hx, hn⟩, fun ⟨n, hx, hn⟩ ↦ ⟨hx, n, hn⟩⟩
  rw [hunion, dimH_iUnion]
  exact iSup_congr (dimH_eventually_avoid_from_eq hb B)

private lemma isBounded_Ico_zero_one : Bornology.IsBounded (Set.Ico (0 : ℝ) 1) :=
  isBounded_iff_forall_norm_le.mpr ⟨1, fun x ⟨hx0, hx1⟩ ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩⟩

/-- Every sequence `B : ℕ → Set ℝ` of subsets of `[0, 1)` consists of bounded sets with
`Metric.diam (B n) ∈ [0, 1]` and satisfies all four `IsBoundedUnder` and `IsCoboundedUnder`
conditions along `atTop`. -/
theorem isBoundedUnder_diam_of_subset_Ico {B : ℕ → Set ℝ}
    (hB_sub : ∀ n : ℕ, B n ⊆ Set.Ico (0 : ℝ) 1) :
    (∀ n : ℕ, Bornology.IsBounded (B n)) ∧
      (∀ n : ℕ, 0 ≤ Metric.diam (B n) ∧ Metric.diam (B n) ≤ 1) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Metric.diam (B n)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ Metric.diam (B n)) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Metric.diam (B n)) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ Metric.diam (B n)) := by
  have hbdd : ∀ n : ℕ, Bornology.IsBounded (B n) :=
    fun n ↦ isBounded_Ico_zero_one.subset (hB_sub n)
  have h01 : ∀ n : ℕ, 0 ≤ Metric.diam (B n) ∧ Metric.diam (B n) ≤ 1 := fun n ↦
    ⟨Metric.diam_nonneg, Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ by
      obtain ⟨hx0, hx1⟩ := hB_sub n hx; obtain ⟨hy0, hy1⟩ := hB_sub n hy
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩⟩
  have hhi : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Metric.diam (B n)) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ (h01 n).2)⟩
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ Metric.diam (B n)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ (h01 n).1)⟩
  exact ⟨hbdd, h01, hhi, hlo, hlo.isCoboundedUnder_le, hhi.isCoboundedUnder_ge⟩

/-- For `3 ≤ b` and any sequence `B : ℕ → Set ℝ` of subsets of `[0, 1)` whose diameters tend to
`0`, the badly approximable set `badlyApproxSet b B` has full Hausdorff dimension `1`. -/
theorem dimH_badlyApproxSet_eq_one_of_tendsto_diam {b : ℕ} (hb : 3 ≤ b) {B : ℕ → Set ℝ}
    (hB_sub : ∀ n : ℕ, B n ⊆ Set.Ico (0 : ℝ) 1)
    (hlim : Tendsto (fun n : ℕ ↦ Metric.diam (B n)) atTop (𝓝 0)) :
    dimH (badlyApproxSet b B) = 1 := by
  have hB_bdd := (isBoundedUnder_diam_of_subset_Ico hB_sub).1
  refine eq_one_of_twoHoleLowerBound_le_dimH (show 2 ≤ b by omega) fun m hm ↦ ?_
  have hpow_pos : (0 : ℝ) < ((b : ℝ) ^ m)⁻¹ := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpow_pos))
  choose ω τ hcover using fun k : ℕ ↦
    exists_two_basicIntervals_cover_of_diam_lt (m := m) (by omega : 2 ≤ b)
      (hB_bdd (k + n₀)) (hn₀ (k + n₀) (Nat.le_add_left n₀ k))
  let Ktilde : Set ℝ := {y ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ, (timesModOne b)^[k] y ∉ B (k + n₀)}
  have hsub : twoHoleClosedDynSurvivorSet b ω τ ⊆ Ktilde := fun y ⟨hyIco, havoid⟩ ↦
    ⟨hyIco, fun k hkB ↦ havoid k (hcover k ⟨hkB, timesModOne_iterate_mem_Ico b hyIco k⟩)⟩
  rw [dimH_badlyApproxSet_eq_iSup (by omega)]
  exact (le_dimH_twoHoleClosedDynSurvivorSet hb hm ω τ).trans
    ((dimH_mono hsub).trans (le_iSup (fun n : ℕ ↦
      dimH {y ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ, (timesModOne b)^[k] y ∉ B (k + n)}) n₀))

private lemma exists_basicInterval_subset_of_lt_diam {b m : ℕ} (hb : 1 ≤ b) {S : Set ℝ}
    (hS_sub : S ⊆ Set.Ico (0 : ℝ) 1) (hS_ord : S.OrdConnected)
    (hdiam : 2 * ((b : ℝ) ^ m)⁻¹ < Metric.diam S) :
    ∃ d : Fin m → Fin b, basicInterval b d ⊆ S := by
  have hδ_pos : (0 : ℝ) < ((b : ℝ) ^ m)⁻¹ := by positivity
  have hex_pair : ∃ u ∈ S, ∃ v ∈ S, 2 * ((b : ℝ) ^ m)⁻¹ < dist u v := by
    by_contra! hall
    have hle := Metric.diam_le_of_forall_dist_le
      (show 0 ≤ (2 * ((b : ℝ) ^ m)⁻¹ + Metric.diam S) / 2 by linarith) fun u hu v hv ↦
        (hall u hu v hv).trans (by linarith)
    linarith
  obtain ⟨u, hu, v, hv, hdist⟩ := hex_pair
  let x : ℝ := min u v
  let y : ℝ := max u v
  have hxS : x ∈ S := by rcases min_choice u v with h | h <;> · dsimp only [x]; rwa [h]
  have hyS : y ∈ S := by rcases max_choice u v with h | h <;> · dsimp only [y]; rwa [h]
  have hyx_gt : 2 * ((b : ℝ) ^ m)⁻¹ < y - x := by
    rw [Real.dist_eq] at hdist
    have hxy_abs : y - x = |u - v| := by
      dsimp only [x, y]
      rcases le_total u v with huv | hvu
      · rw [min_eq_left huv, max_eq_right huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
      · rw [min_eq_right hvu, max_eq_left hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]
    linarith
  have hIcc_sub : Set.Icc x y ⊆ S := hS_ord.out hxS hyS
  let M : ℝ := (b : ℝ) ^ m
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  obtain ⟨hx0, _⟩ := hS_sub hxS
  obtain ⟨_, hy1⟩ := hS_sub hyS
  have hM_diff : 2 < M * y - M * x := by
    have hmul := mul_lt_mul_of_pos_left hyx_gt hM_pos
    have hlhs : M * (2 * ((b : ℝ) ^ m)⁻¹) = 2 := by dsimp only [M]; field_simp [hM_pos.ne']
    linarith
  let k : ℕ := ⌊M * x⌋₊ + 1
  have hMx_lt_k : M * x < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one (M * x)
  have hk_add1_lt_My : (k : ℝ) + 1 < M * y := by
    have hfl : (⌊M * x⌋₊ : ℝ) ≤ M * x := Nat.floor_le (mul_nonneg hM_pos.le hx0)
    dsimp only [k]; push_cast; linarith
  have hk_lt_pow : k < b ^ m := by
    have hMy_lt : M * y < M := mul_lt_of_lt_one_right hM_pos hy1
    have hkr : (k : ℝ) < ((b ^ m : ℕ) : ℝ) := by
      dsimp only [M] at hMy_lt hk_add1_lt_My; push_cast; linarith
    exact_mod_cast hkr
  let valMap : (Fin m → Fin b) → Fin (b ^ m) := fun d ↦ ⟨wordNatVal d, wordNatVal_lt_pow d⟩
  have hbij : Function.Bijective valMap := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun d₁ d₂ h ↦ wordNatVal_injective (by omega) (congrArg Fin.val h), by simp⟩
  obtain ⟨d, hd⟩ := hbij.2 ⟨k, hk_lt_pow⟩
  have hble : basicLeftEnd b d = (k : ℝ) / M := by
    rw [basicLeftEnd_eq_wordNatVal_div (by omega), show wordNatVal d = k from congrArg Fin.val hd]
  refine ⟨d, Set.Subset.trans ?_ hIcc_sub⟩
  rw [basicInterval_def, hble]
  rintro z ⟨hz1, hz2⟩
  have hx_le : x ≤ (k : ℝ) / M := ((lt_div_iff₀ hM_pos).mpr (by linarith)).le
  have hy_ge : (k : ℝ) / M + ((b : ℝ) ^ m)⁻¹ ≤ y := by
    change (k : ℝ) / M + M⁻¹ ≤ y
    rw [inv_eq_one_div, ← add_div]
    exact ((div_lt_iff₀ hM_pos).mpr (by linarith)).le
  exact ⟨hx_le.trans hz1, hz2.trans hy_ge⟩

private lemma dimH_survivorSet_le_div_log_poRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (ω : ℕ → Fin m → Fin b) :
    dimH (survivorSet b ω) ≤ ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) := by
  obtain ⟨_, _, hHP, hPA, hA⟩ := survivorSet_dimension_bounds hb hm ω
  exact hHP.trans (hPA.trans hA)

private lemma exists_ge_two_inv_pow_lt {b : ℕ} (hb : 2 ≤ b) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℕ, 2 ≤ m ∧ ((b : ℝ) ^ m)⁻¹ < r := by
  have hb_inv : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one hr hb_inv
  refine ⟨max k₁ 2, le_max_right k₁ 2, ?_⟩
  exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b))
    (le_max_left k₁ 2))).trans_lt (by simpa [inv_pow] using hk₁)

private lemma liminf_ofReal_eq_zero_of_frequently_lt {u : ℕ → ℝ}
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, u n < ε) :
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop = 0 := by
  rw [← nonpos_iff_eq_zero, liminf_le_iff]
  intro y hy
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · exact Eventually.frequently (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
  · have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy.ne' hy_top
    exact (hfreq y.toReal hy_pos).mono fun _ hn ↦
      ENNReal.ofReal_toReal hy_top ▸ (ENNReal.ofReal_lt_ofReal_iff hy_pos).mpr hn

/-- For `3 ≤ b` and any sequence `B : ℕ → Set ℝ` of order-connected subsets of `[0, 1)`, if
`dimH (badlyApproxSet b B) = 1`, then `Metric.diam ∘ B` satisfies `IsBoundedUnder` and
`IsCoboundedUnder` along `atTop` with `liminf (Metric.diam ∘ B) = 0`,
`liminf (Metric.ediam ∘ B) = 0`, and `Metric.diam (B n)` arbitrarily small infinitely often. -/
theorem liminf_diam_eq_zero_of_dimH_badlyApproxSet_eq_one {b : ℕ} (hb : 3 ≤ b) {B : ℕ → Set ℝ}
    (hB_sub : ∀ n : ℕ, B n ⊆ Set.Ico (0 : ℝ) 1) (hB_ord : ∀ n : ℕ, (B n).OrdConnected)
    (hdim : dimH (badlyApproxSet b B) = 1) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Metric.diam (B n)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ Metric.diam (B n)) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ Metric.diam (B n)) ∧
      Filter.liminf (fun n : ℕ ↦ Metric.diam (B n)) atTop = 0 ∧
      Filter.liminf (fun n : ℕ ↦ Metric.ediam (B n)) atTop = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, Metric.diam (B n) < ε := by
  obtain ⟨_, h01, hbdd_le, hbdd_ge, _, hcobdd_ge⟩ := isBoundedUnder_diam_of_subset_Ico hB_sub
  have hliminf_nn : 0 ≤ Filter.liminf (fun n : ℕ ↦ Metric.diam (B n)) atTop :=
    le_liminf_of_le hcobdd_ge (Eventually.of_forall fun n ↦ (h01 n).1)
  have hliminf_zero : Filter.liminf (fun n : ℕ ↦ Metric.diam (B n)) atTop = 0 := by
    by_contra hne
    let r : ℝ := Filter.liminf (fun n : ℕ ↦ Metric.diam (B n)) atTop
    have hr_pos : 0 < r := lt_of_le_of_ne hliminf_nn (Ne.symm hne)
    obtain ⟨m, hm2, hk₁'⟩ :=
      exists_ge_two_inv_pow_lt (by omega : 2 ≤ b) (show 0 < r / 4 by positivity)
    have h2pow_lt : 2 * ((b : ℝ) ^ m)⁻¹ < r / 2 := by linarith
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp
      (eventually_lt_of_lt_liminf (show r / 2 < r by linarith) hbdd_ge)
    let Ktilde : ℕ → Set ℝ := fun n ↦
      {y ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ, (timesModOne b)^[k] y ∉ B (k + n)}
    have hKtilde_bound : ∀ n : ℕ, n₁ ≤ n →
        dimH (Ktilde n) ≤ ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) := fun n hn ↦ by
      choose ω hω using fun k : ℕ ↦ exists_basicInterval_subset_of_lt_diam (by omega : 1 ≤ b)
        (hB_sub (k + n)) (hB_ord (k + n)) (h2pow_lt.trans (hn₁ (k + n) (by omega)))
      have hsub_dyn : Ktilde n ⊆ dynSurvivorSet b ω := fun y ⟨hyIco, havoid⟩ ↦
        ⟨hyIco, fun k hint ↦ havoid k (hω k (interior_subset hint))⟩
      calc dimH (Ktilde n) ≤ dimH (dynSurvivorSet b ω) := dimH_mono hsub_dyn
        _ = dimH (survivorSet b ω) := dimH_dynSurvivorSet_eq (by omega) (by omega) ω
        _ ≤ ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) :=
            dimH_survivorSet_le_div_log_poRoot hb hm2 ω
    have hdim_le : dimH (badlyApproxSet b B) ≤
        ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) := by
      rw [dimH_badlyApproxSet_eq_iSup (by omega)]; refine iSup_le fun n ↦ ?_
      let N : ℕ := max n n₁
      have hKn_sub : {x ∈ Set.Ico (0 : ℝ) 1 | ∀ j : ℕ, n ≤ j → (timesModOne b)^[j] x ∉ B j} ⊆
          {x ∈ Set.Ico (0 : ℝ) 1 | ∀ j : ℕ, N ≤ j → (timesModOne b)^[j] x ∉ B j} :=
        fun x ⟨hx, h⟩ ↦ ⟨hx, fun j hj ↦ h j ((le_max_left n n₁).trans hj)⟩
      rw [← dimH_eventually_avoid_from_eq (by omega) B n]
      exact (dimH_mono hKn_sub).trans ((dimH_eventually_avoid_from_eq (by omega) B N).trans_le
        (hKtilde_bound N (le_max_right n n₁)))
    rw [hdim] at hdim_le
    exact (hdim_le.trans_lt (ENNReal.ofReal_lt_one.mpr (div_log_poRoot_lt_one hb hm2))).false
  have hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, Metric.diam (B n) < ε := fun ε hε ↦
    frequently_lt_of_liminf_lt hcobdd_ge (by rw [hliminf_zero]; exact hε)
  have hed_eq : (fun n : ℕ ↦ Metric.ediam (B n)) = fun n : ℕ ↦ ENNReal.ofReal (Metric.diam (B n)) :=
    funext fun n ↦ (ENNReal.ofReal_toReal <| ne_top_of_le_ne_top ENNReal.one_ne_top <|
      ediam_le fun u hu v hv ↦ by
        obtain ⟨hu0, hu1⟩ := hB_sub n hu; obtain ⟨hv0, hv1⟩ := hB_sub n hv
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_one.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)).symm
  exact ⟨hbdd_le, hbdd_ge, hcobdd_ge, hliminf_zero,
    hed_eq ▸ liminf_ofReal_eq_zero_of_frequently_lt hfreq, hfreq⟩

/-- When `3 ≤ b`, `B n ⊆ Set.Ico (0 : ℝ) 1` is order-connected for every `n`, and
`Metric.diam (B n)` converges to `L`, `dimH (badlyApproxSet b B) = 1` holds if and only if
`L = 0`. -/
theorem dimH_badlyApproxSet_eq_one_iff_of_tendsto_diam {b : ℕ} (hb : 3 ≤ b) {B : ℕ → Set ℝ}
    (hB_sub : ∀ n : ℕ, B n ⊆ Set.Ico (0 : ℝ) 1) (hB_ord : ∀ n : ℕ, (B n).OrdConnected) {L : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ Metric.diam (B n)) atTop (𝓝 L)) :
    dimH (badlyApproxSet b B) = 1 ↔ L = 0 := by
  refine ⟨fun hdim ↦ hlim.liminf_eq.symm.trans
      (liminf_diam_eq_zero_of_dimH_badlyApproxSet_eq_one hb hB_sub hB_ord hdim).2.2.2.1, ?_⟩
  rintro rfl
  exact dimH_badlyApproxSet_eq_one_of_tendsto_diam hb hB_sub hlim

private lemma ordConnected_Ico_inter_ball (y r : ℝ) :
    (Set.Ico (0 : ℝ) 1 ∩ Metric.ball y r).OrdConnected := by
  rw [Real.ball_eq_Ioo]
  exact Set.ordConnected_Ico.inter Set.ordConnected_Ioo

/-- Subspace open-ball specialization: for `3 ≤ b`, centers `y : ℕ → ℝ`, and radii `r : ℕ → ℝ`
tending to `0`, `badlyApproxSet b (fun n ↦ Set.Ico 0 1 ∩ Metric.ball (y n) (r n))` has Hausdorff
dimension `1`. -/
theorem dimH_badlyApproxSet_ball_eq_one_of_tendsto_radius {b : ℕ} (hb : 3 ≤ b)
    (y r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    dimH (badlyApproxSet b (fun n ↦ Set.Ico (0 : ℝ) 1 ∩ Metric.ball (y n) (r n))) = 1 := by
  refine dimH_badlyApproxSet_eq_one_of_tendsto_diam hb (fun _ ↦ inter_subset_left) ?_
  have hup : Tendsto (fun n : ℕ ↦ 2 * max (r n) 0) atTop (𝓝 0) := by
    have hmax : Tendsto (fun n ↦ max (r n) 0) atTop (𝓝 0) := by
      simpa only [max_self] using hr.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using hmax.const_mul 2
  refine squeeze_zero (fun _ ↦ Metric.diam_nonneg) (fun n ↦ ?_) hup
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ ?_
  linarith [dist_triangle_right u v (y n), mem_ball.mp hu.2, mem_ball.mp hv.2,
    le_max_left (r n) 0]

/-- Subspace open-ball converse: for `3 ≤ b`, centers `y n ∈ Set.Ico (0 : ℝ) 1`, and positive radii
`0 < r n`, if `dimH (badlyApproxSet b (fun n ↦ Set.Ico 0 1 ∩ Metric.ball (y n) (r n))) = 1`, then
`r n` is arbitrarily small infinitely often. -/
theorem frequently_radius_lt_of_dimH_badlyApproxSet_ball_eq_one {b : ℕ} (hb : 3 ≤ b)
    {y r : ℕ → ℝ} (hy : ∀ n : ℕ, y n ∈ Set.Ico (0 : ℝ) 1) (hr : ∀ n : ℕ, 0 < r n)
    (hdim : dimH (badlyApproxSet b (fun n ↦ Set.Ico (0 : ℝ) 1 ∩ Metric.ball (y n) (r n))) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, r n < ε := by
  let B : ℕ → Set ℝ := fun n ↦ Set.Ico (0 : ℝ) 1 ∩ Metric.ball (y n) (r n)
  have hfreq := (liminf_diam_eq_zero_of_dimH_badlyApproxSet_eq_one hb
    (fun _ ↦ inter_subset_left) (fun n ↦ ordConnected_Ico_inter_ball (y n) (r n)) hdim).2.2.2.2.2
    (min (ε / 2) (1 / 4 : ℝ)) (lt_min (half_pos hε) (by norm_num))
  refine hfreq.mono fun n hn ↦ ?_
  by_contra! hge
  let t : ℝ := min (r n / 2) (1 / 3 : ℝ)
  have hδ : 0 < t := lt_min (half_pos (hr n)) (by norm_num)
  have ht_hi : t ≤ 1 / 3 := min_le_right _ _
  have ht_le_diam : t ≤ Metric.diam (B n) := by
    have hyB : y n ∈ B n := ⟨hy n, mem_ball_self (hr n)⟩
    obtain ⟨hy0, hy1⟩ := hy n
    by_cases hhalf : y n < 1 / 2
    · have hzB : y n + t ∈ B n := ⟨⟨by linarith, by linarith⟩, by
        rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
        exact (min_le_left _ _).trans_lt (half_lt_self (hr n))⟩
      have hd := Metric.dist_le_diam_of_mem (isBounded_Ico_zero_one.subset inter_subset_left)
        hzB hyB
      rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ] at hd
    · have hzB : y n - t ∈ B n := ⟨⟨by linarith, by linarith⟩, by
        rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
        exact (min_le_left _ _).trans_lt (half_lt_self (hr n))⟩
      have hd := Metric.dist_le_diam_of_mem (isBounded_Ico_zero_one.subset inter_subset_left)
        hzB hyB
      rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ] at hd
  have ht_lt : min (r n / 2) (1 / 3 : ℝ) < min (ε / 2) (1 / 4 : ℝ) := ht_le_diam.trans_lt hn
  rcases min_choice (r n / 2) (1 / 3 : ℝ) with ht1 | ht2
  · rw [ht1] at ht_lt; linarith [min_le_left (ε / 2) (1 / 4 : ℝ)]
  · rw [ht2] at ht_lt; linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]

/-- Subspace open-ball liminf specialization: for `3 ≤ b`, centers `y n ∈ Set.Ico (0 : ℝ) 1`, and
positive radii `0 < r n`, if
`dimH (badlyApproxSet b (fun n ↦ Set.Ico 0 1 ∩ Metric.ball (y n) (r n))) = 1`, then `r` satisfies
`IsBoundedUnder (· ≥ ·)` and `IsCoboundedUnder (· ≥ ·)` along `atTop` with
`Filter.liminf r atTop = 0` and `Filter.liminf (Metric.diam ∘ B) atTop = 0`. -/
theorem liminf_radius_eq_zero_of_dimH_badlyApproxSet_ball_eq_one {b : ℕ} (hb : 3 ≤ b)
    {y r : ℕ → ℝ} (hy : ∀ n : ℕ, y n ∈ Set.Ico (0 : ℝ) 1) (hr : ∀ n : ℕ, 0 < r n)
    (hdim : dimH (badlyApproxSet b (fun n ↦ Set.Ico (0 : ℝ) 1 ∩ Metric.ball (y n) (r n))) = 1) :
    IsBoundedUnder (· ≥ ·) atTop r ∧
      IsCoboundedUnder (· ≥ ·) atTop r ∧
      Filter.liminf r atTop = 0 ∧
      Filter.liminf (fun n : ℕ ↦ Metric.diam (Set.Ico (0 : ℝ) 1 ∩ Metric.ball (y n) (r n)))
        atTop = 0 := by
  have hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, r n < ε := fun ε hε ↦
    frequently_radius_lt_of_dimH_badlyApproxSet_ball_eq_one hb hy hr hdim hε
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop r :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ (hr n).le)⟩
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop r := by
    refine ⟨1, fun a ha ↦ ?_⟩
    rw [eventually_map] at ha
    obtain ⟨n, hn1, hna⟩ := ((hfreq 1 zero_lt_one).and_eventually ha).exists
    linarith
  have hliminf_nn : 0 ≤ Filter.liminf r atTop :=
    le_liminf_of_le hcobdd_ge (Eventually.of_forall fun n ↦ (hr n).le)
  have hliminf_le : Filter.liminf r atTop ≤ 0 := by
    by_contra! hpos
    obtain ⟨n, hn1, hn2⟩ := ((hfreq (Filter.liminf r atTop / 2) (half_pos hpos)).and_eventually
      (eventually_lt_of_lt_liminf (half_lt_self hpos) hbdd_ge)).exists
    linarith
  have hdiam_zero := (liminf_diam_eq_zero_of_dimH_badlyApproxSet_eq_one hb
    (fun _ ↦ inter_subset_left) (fun n ↦ ordConnected_Ico_inter_ball (y n) (r n)) hdim).2.2.2.1
  exact ⟨hbdd_ge, hcobdd_ge, le_antisymm hliminf_le hliminf_nn, hdiam_zero⟩

/-- Subspace open-ball limit characterization: when `3 ≤ b`, `y n ∈ Set.Ico (0 : ℝ) 1`, `0 < r n`,
and `r` converges to `L`, `dimH (badlyApproxSet b (fun n ↦ Set.Ico 0 1 ∩ Metric.ball (y n) (r n)))
= 1` holds if and only if `L = 0`. -/
theorem dimH_badlyApproxSet_ball_eq_one_iff_of_tendsto_radius {b : ℕ} (hb : 3 ≤ b)
    {y r : ℕ → ℝ} (hy : ∀ n : ℕ, y n ∈ Set.Ico (0 : ℝ) 1) (hr : ∀ n : ℕ, 0 < r n) {L : ℝ}
    (hlim : Tendsto r atTop (𝓝 L)) :
    dimH (badlyApproxSet b (fun n ↦ Set.Ico (0 : ℝ) 1 ∩ Metric.ball (y n) (r n))) = 1 ↔ L = 0 := by
  refine ⟨fun hdim ↦ hlim.liminf_eq.symm.trans
      (liminf_radius_eq_zero_of_dimH_badlyApproxSet_ball_eq_one hb hy hr hdim).2.2.1, ?_⟩
  rintro rfl
  exact dimH_badlyApproxSet_ball_eq_one_of_tendsto_radius hb y r hlim

/-- Non-vacuity witness: for `3 ≤ b`, there exists a sequence of nonempty order-connected subsets
of `[0, 1)` with `dimH (badlyApproxSet b B) = 1`. -/
theorem exists_dimH_badlyApproxSet_eq_one {b : ℕ} (hb : 3 ≤ b) :
    ∃ B : ℕ → Set ℝ,
      (∀ n : ℕ, B n ⊆ Set.Ico (0 : ℝ) 1 ∧ (B n).OrdConnected ∧ (B n).Nonempty) ∧
        dimH (badlyApproxSet b B) = 1 := by
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let B : ℕ → Set ℝ := fun n ↦ Set.Ico (0 : ℝ) 1 ∩ Metric.ball 0 (r n)
  exact ⟨B, fun n ↦ ⟨inter_subset_left, ordConnected_Ico_inter_ball 0 (r n),
    ⟨0, ⟨le_rfl, zero_lt_one⟩, mem_ball_self (by dsimp [r]; positivity)⟩⟩,
    dimH_badlyApproxSet_ball_eq_one_of_tendsto_radius hb _ r
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- Non-tautology witness: for `3 ≤ b`, there exists a sequence of nonempty order-connected subsets
of `[0, 1)` with `dimH (badlyApproxSet b B) < 1`. -/
theorem exists_dimH_badlyApproxSet_lt_one {b : ℕ} (hb : 3 ≤ b) :
    ∃ B : ℕ → Set ℝ,
      (∀ n : ℕ, B n ⊆ Set.Ico (0 : ℝ) 1 ∧ (B n).OrdConnected ∧ (B n).Nonempty) ∧
        dimH (badlyApproxSet b B) < 1 := by
  let B : ℕ → Set ℝ := fun _ ↦ Set.Ico (0 : ℝ) 1 ∩ Metric.ball (1 / 2 : ℝ) (1 / 3 : ℝ)
  refine ⟨B, fun _ ↦ ⟨inter_subset_left, ordConnected_Ico_inter_ball _ _,
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mem_ball_self (by norm_num)⟩⟩, ?_⟩
  refine lt_of_le_of_ne ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) fun hdim1 ↦ ?_
  have hfreq := frequently_radius_lt_of_dimH_badlyApproxSet_ball_eq_one hb
    (y := fun _ ↦ (1 / 2 : ℝ)) (r := fun _ ↦ (1 / 3 : ℝ))
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ by norm_num) hdim1 (ε := 1 / 3) (by norm_num)
  obtain ⟨_, hn⟩ := hfreq.exists
  exact lt_irrefl _ hn

/-- Set `K(y)` of points in `[0, 1)` whose `timesModOne b` orbit closure misses `y`. -/
noncomputable def nonDenseOrbitSet (b : ℕ) (y : ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | y ∉ closure (Set.range fun n : ℕ ↦ (timesModOne b)^[n] x)}
theorem nonDenseOrbitSet_def (b : ℕ) (y : ℝ) :
    nonDenseOrbitSet b y =
      {x ∈ Set.Ico (0 : ℝ) 1 | y ∉ closure (Set.range fun n : ℕ ↦ (timesModOne b)^[n] x)} := rfl
@[simp, grind =]
theorem mem_nonDenseOrbitSet_iff (b : ℕ) (y x : ℝ) :
    x ∈ nonDenseOrbitSet b y ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ y ∉ closure (Set.range fun n : ℕ ↦ (timesModOne b)^[n] x) := Iff.rfl

/-- Every point of `nonDenseOrbitSet b y` belongs to the badly approximable set for shrinking balls
centered at `y` of radius `1 / (n + 1)`. -/
theorem nonDenseOrbitSet_subset_badlyApproxSet (b : ℕ) (y : ℝ) :
    nonDenseOrbitSet b y ⊆
      badlyApproxSet b (fun n : ℕ ↦ Set.Ico (0 : ℝ) 1 ∩ Metric.ball y (1 / ((n : ℝ) + 1))) := by
  rintro x ⟨hxIco, hnot_cl⟩
  rw [Metric.mem_closure_iff] at hnot_cl; push Not at hnot_cl
  obtain ⟨δ, hδ_pos, hdist⟩ := hnot_cl
  refine ⟨hxIco, ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ_pos)] with
    n hn hmem
  have hd_lt : dist y ((timesModOne b)^[n] x) < δ := by
    rw [dist_comm]; exact (mem_ball.mp hmem.2).trans hn
  exact (hd_lt.trans_le (hdist ((timesModOne b)^[n] x) ⟨n, rfl⟩)).false

/-- For `3 ≤ b` and every `y : ℝ`, `nonDenseOrbitSet b y` has full Hausdorff dimension `1`. -/
theorem dimH_nonDenseOrbitSet_eq_one {b : ℕ} (hb : 3 ≤ b) (y : ℝ) :
    dimH (nonDenseOrbitSet b y) = 1 := by
  refine eq_one_of_twoHoleLowerBound_le_dimH (show 2 ≤ b by omega) fun m hm ↦ ?_
  let δ : ℝ := ((b : ℝ) ^ m)⁻¹ / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hdiam_lt : Metric.diam (Metric.ball y δ) < ((b : ℝ) ^ m)⁻¹ := by
    have hle : Metric.diam (Metric.ball y δ) ≤ 2 * δ :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ by
        linarith [dist_triangle_right u v y, mem_ball.mp hu, mem_ball.mp hv]
    exact hle.trans_lt (by dsimp only [δ]; linarith [show (0 : ℝ) < ((b : ℝ) ^ m)⁻¹ by positivity])
  obtain ⟨c₁, c₂, hcov⟩ := exists_two_basicIntervals_cover_of_diam_lt (m := m) (by omega : 2 ≤ b)
    isBounded_ball hdiam_lt
  let ω : ℕ → Fin m → Fin b := fun _ ↦ c₁
  let τ : ℕ → Fin m → Fin b := fun _ ↦ c₂
  have hsub : twoHoleClosedDynSurvivorSet b ω τ ⊆ nonDenseOrbitSet b y := by
    rintro x ⟨hxIco, havoid⟩
    refine ⟨hxIco, fun hcl ↦ ?_⟩
    obtain ⟨z, ⟨n, rfl⟩, hzy⟩ := (Metric.mem_closure_iff.mp hcl) δ hδ_pos
    rw [dist_comm] at hzy
    exact havoid n (hcov ⟨mem_ball.mpr hzy, timesModOne_iterate_mem_Ico b hxIco n⟩)
  exact (le_dimH_twoHoleClosedDynSurvivorSet hb hm ω τ).trans (dimH_mono hsub)

/-- Non-vacuity witness: for `3 ≤ b` and every `y : ℝ`, `nonDenseOrbitSet b y` is nonempty. -/
theorem nonDenseOrbitSet_nonempty {b : ℕ} (hb : 3 ≤ b) (y : ℝ) :
    (nonDenseOrbitSet b y).Nonempty :=
  nonempty_iff_ne_empty.mpr fun hemp ↦
    zero_ne_one (by simpa only [hemp, dimH_empty] using dimH_nonDenseOrbitSet_eq_one hb y)

/-- Non-tautology witness: for every `b : ℕ` and `y : ℝ`, `y ∉ nonDenseOrbitSet b y` (so whenever
`y ∈ Set.Ico (0 : ℝ) 1`, `nonDenseOrbitSet b y` is a proper subset of `[0, 1)`). -/
theorem self_notMem_nonDenseOrbitSet (b : ℕ) (y : ℝ) : y ∉ nonDenseOrbitSet b y :=
  fun ⟨_, hnot_cl⟩ ↦ hnot_cl (subset_closure ⟨0, rfl⟩)

end ShrinkingTargets

/-! ### 3. Quantitative recurrence and non-recurrence sets -/

section QuantitativeRecurrence

/-- Quantitative recurrence set `R(φ)` of points `x ∈ [0, 1)` returning within `φ n` of `x` under
`timesModOne b` infinitely often. -/
noncomputable def quantRecurrenceSet (b : ℕ) (φ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, |(timesModOne b)^[n] x - x| < φ n}
theorem quantRecurrenceSet_def (b : ℕ) (φ : ℕ → ℝ) :
    quantRecurrenceSet b φ =
      {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, |(timesModOne b)^[n] x - x| < φ n} := rfl
@[simp, grind =]
theorem mem_quantRecurrenceSet_iff (b : ℕ) (φ : ℕ → ℝ) (x : ℝ) :
    x ∈ quantRecurrenceSet b φ ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ᶠ n in atTop, |(timesModOne b)^[n] x - x| < φ n := Iff.rfl

/-- Quantitative non-recurrence set `E(φ)` of points `x ∈ [0, 1)` satisfying
`φ n ≤ |(timesModOne b)^[n] x - x|` for all sufficiently large `n`. -/
noncomputable def nonRecurrenceSet (b : ℕ) (φ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∀ᶠ n in atTop, φ n ≤ |(timesModOne b)^[n] x - x|}
theorem nonRecurrenceSet_def (b : ℕ) (φ : ℕ → ℝ) :
    nonRecurrenceSet b φ =
      {x ∈ Set.Ico (0 : ℝ) 1 | ∀ᶠ n in atTop, φ n ≤ |(timesModOne b)^[n] x - x|} := rfl
@[simp, grind =]
theorem mem_nonRecurrenceSet_iff (b : ℕ) (φ : ℕ → ℝ) (x : ℝ) :
    x ∈ nonRecurrenceSet b φ ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ᶠ n in atTop, φ n ≤ |(timesModOne b)^[n] x - x| := Iff.rfl

/-- `nonRecurrenceSet b φ` is the complement of `quantRecurrenceSet b φ` inside `[0, 1)`. -/
theorem nonRecurrenceSet_eq_diff (b : ℕ) (φ : ℕ → ℝ) :
    nonRecurrenceSet b φ = Set.Ico (0 : ℝ) 1 \ quantRecurrenceSet b φ := by
  ext x; simp only [mem_nonRecurrenceSet_iff, Set.mem_sdiff, mem_quantRecurrenceSet_iff, not_and,
    Filter.not_frequently, not_lt]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩⟩

/-- `quantRecurrenceSet b φ` is the complement of `nonRecurrenceSet b φ` inside `[0, 1)`. -/
theorem quantRecurrenceSet_eq_diff (b : ℕ) (φ : ℕ → ℝ) :
    quantRecurrenceSet b φ = Set.Ico (0 : ℝ) 1 \ nonRecurrenceSet b φ := by
  ext x; simp only [mem_quantRecurrenceSet_iff, Set.mem_sdiff, mem_nonRecurrenceSet_iff, not_and,
    Filter.not_eventually, not_le]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩⟩

/-- Whenever `0 < φ n` for all `n ≥ 1`, the fixed point `0 ∈ Set.Ico (0 : ℝ) 1` belongs to
`quantRecurrenceSet b φ` and not to `nonRecurrenceSet b φ`. -/
theorem zero_mem_quantRecurrenceSet (b : ℕ) {φ : ℕ → ℝ} (hφ : ∀ n : ℕ, 1 ≤ n → 0 < φ n) :
    (0 : ℝ) ∈ quantRecurrenceSet b φ ∧ (0 : ℝ) ∉ nonRecurrenceSet b φ := by
  have hmem : (0 : ℝ) ∈ quantRecurrenceSet b φ :=
    ⟨⟨le_rfl, zero_lt_one⟩, ((eventually_ge_atTop 1).mono fun n hn ↦ by
      rw [timesModOne_iterate_zero, sub_self, abs_zero]; exact hφ n hn).frequently⟩
  exact ⟨hmem, by rw [nonRecurrenceSet_eq_diff]; exact fun h ↦ h.2 hmem⟩

/-- Countable-union decomposition of `dimH (nonRecurrenceSet b φ)` over finite onset times. -/
theorem dimH_nonRecurrenceSet_eq_iSup (b : ℕ) (φ : ℕ → ℝ) :
    dimH (nonRecurrenceSet b φ) =
      ⨆ n : ℕ, dimH {x ∈ Set.Ico (0 : ℝ) 1 |
        ∀ k : ℕ, n + 1 ≤ k → φ k ≤ |(timesModOne b)^[k] x - x|} := by
  have hunion : nonRecurrenceSet b φ = ⋃ n : ℕ,
      {x ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ, n + 1 ≤ k → φ k ≤ |(timesModOne b)^[k] x - x|} := by
    ext x; simp only [mem_nonRecurrenceSet_iff, eventually_atTop, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨hx, N, hN⟩ ↦ ⟨N, hx, fun k hk ↦ hN k (by omega)⟩,
      fun ⟨n, hx, hn⟩ ↦ ⟨hx, n + 1, hn⟩⟩
  rw [hunion, dimH_iUnion]

/-- For `3 ≤ b` and any sequence `φ : ℕ → ℝ` tending to `0`, the quantitative non-recurrence set
`nonRecurrenceSet b φ` has full Hausdorff dimension `1`. -/
theorem dimH_nonRecurrenceSet_eq_one_of_tendsto_zero {b : ℕ} (hb : 3 ≤ b) {φ : ℕ → ℝ}
    (hlim : Tendsto φ atTop (𝓝 0)) :
    dimH (nonRecurrenceSet b φ) = 1 := by
  refine eq_one_of_twoHoleLowerBound_le_dimH (show 2 ≤ b by omega) fun m hm ↦ ?_
  have hpow_pos : (0 : ℝ) < ((b : ℝ) ^ m)⁻¹ := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpow_pos))
  let n : ℕ := max m n₀
  let zeroWord : Fin m → Fin b := fun _ ↦ ⟨0, by omega⟩
  let oneEndWord : Fin m → Fin b := fun j ↦ if j.1 = m - 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hble_zero : basicLeftEnd b zeroWord = 0 := by simp [zeroWord, basicLeftEnd_apply]
  have hble_one : basicLeftEnd b oneEndWord = ((b : ℝ) ^ m)⁻¹ := by
    rw [basicLeftEnd_apply]
    let lastIdx : Fin m := ⟨m - 1, by omega⟩
    have hterm : (fun i : Fin m ↦ ((oneEndWord i).1 : ℝ) / (b : ℝ) ^ (i.1 + 1)) =
        fun i : Fin m ↦ if i = lastIdx then ((b : ℝ) ^ m)⁻¹ else 0 := by
      ext i; dsimp only [oneEndWord]
      by_cases hi : i.1 = m - 1
      · have hieq : i = lastIdx := Fin.ext hi
        simp [hieq, lastIdx, show m - 1 + 1 = m by omega, one_div]
      · have hine : i ≠ lastIdx := fun h ↦ hi (congrArg Fin.val h)
        simp [hi, hine]
    simp [hterm]
  let ω : ℕ → Fin m → Fin b := fun _ ↦ zeroWord
  let τ : ℕ → Fin m → Fin b := fun _ ↦ oneEndWord
  let scale : ℝ → ℝ := fun y ↦ ((b : ℝ) ^ n)⁻¹ * y + 0
  have hsub : scale '' twoHoleClosedDynSurvivorSet b ω τ ⊆ nonRecurrenceSet b φ := by
    rintro _ ⟨y, ⟨hyIco, havoid⟩, rfl⟩
    rw [show scale y = y / (b : ℝ) ^ n by dsimp only [scale]; ring]
    obtain ⟨hxIco, hx_iter⟩ := timesModOne_iterate_div_pow (by omega : 1 ≤ b) n hyIco
    have hx_lt_pow : y / (b : ℝ) ^ n < ((b : ℝ) ^ m)⁻¹ := by
      have hpow_le : (b : ℝ) ^ m ≤ (b : ℝ) ^ n :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (le_max_left m n₀)
      calc y / (b : ℝ) ^ n < 1 / (b : ℝ) ^ n := div_lt_div_of_pos_right hyIco.2 (by positivity)
        _ = ((b : ℝ) ^ n)⁻¹ := one_div _
        _ ≤ ((b : ℝ) ^ m)⁻¹ := inv_anti₀ (by positivity) hpow_le
    refine ⟨hxIco, eventually_atTop.mpr ⟨n, fun k hk ↦ ?_⟩⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_add_apply, hx_iter]
    let z : ℝ := (timesModOne b)^[j] y
    have hz_nn : 0 ≤ z := (timesModOne_iterate_mem_Ico b hyIco j).1
    have hz_not : z ∉ basicInterval b zeroWord ∪ basicInterval b oneEndWord := havoid j
    have hz_gt1 : ((b : ℝ) ^ m)⁻¹ < z := by
      by_contra! hle1
      exact hz_not
        (Or.inl (by rw [mem_basicInterval_iff, hble_zero, zero_add]; exact ⟨hz_nn, hle1⟩))
    have hz_gt2 : 2 * ((b : ℝ) ^ m)⁻¹ < z := by
      by_contra! hle2
      exact hz_not (Or.inr (by
        rw [mem_basicInterval_iff, hble_one, ← two_mul]; exact ⟨hz_gt1.le, hle2⟩))
    have hφ_lt : φ (j + n) < ((b : ℝ) ^ m)⁻¹ := hn₀ (j + n) ((le_max_right m n₀).trans hk)
    exact (by linarith : φ (j + n) ≤ z - y / (b : ℝ) ^ n).trans (le_abs_self _)
  have hdim_scale : dimH (scale '' twoHoleClosedDynSurvivorSet b ω τ) =
      dimH (twoHoleClosedDynSurvivorSet b ω τ) := dimH_image_affine_pos (by positivity) 0 _
  exact (le_dimH_twoHoleClosedDynSurvivorSet hb hm ω τ).trans
    (hdim_scale.symm.trans_le (dimH_mono hsub))

private lemma dimH_nonRecurrenceSet_lt_one_of_eventually_ge {b : ℕ} (hb : 3 ≤ b) {φ : ℕ → ℝ}
    {r : ℝ} (hr : 0 < r) (hev : ∀ᶠ n in atTop, r ≤ φ n) :
    dimH (nonRecurrenceSet b φ) < 1 := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  obtain ⟨m, hm2, hpow_lt⟩ := exists_ge_two_inv_pow_lt (by omega : 2 ≤ b) hr
  let En : ℕ → Set ℝ := fun n ↦
    {x ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ, max n n₀ ≤ k → φ k ≤ |(timesModOne b)^[k] x - x|}
  have hunion : nonRecurrenceSet b φ = ⋃ n : ℕ, En n := by
    ext x; simp only [mem_nonRecurrenceSet_iff, eventually_atTop, mem_iUnion, En, mem_ofPred_eq]
    exact ⟨fun ⟨hx, n, hn⟩ ↦ ⟨n, hx, fun k hk ↦ hn k ((le_max_left n n₀).trans hk)⟩,
      fun ⟨n, hx, hn⟩ ↦ ⟨hx, max n n₀, hn⟩⟩
  have hEn_le : ∀ n : ℕ,
      dimH (En n) ≤ ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) := fun n ↦ by
    let N : ℕ := max n n₀
    have hcov : En n = ⋃ d : Fin m → Fin b, (En n ∩ basicInterval b d) := by
      ext x; simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      obtain ⟨d, hxd⟩ := mem_iUnion.mp (subset_Ico_basicInterval_union (by omega : 2 ≤ b) m hx.1)
      exact ⟨d, hx, hxd⟩
    rw [hcov, dimH_iUnion]; refine iSup_le fun d ↦ ?_
    have hsub_pre : En n ∩ basicInterval b d ⊆
        {x ∈ Set.Ico (0 : ℝ) 1 | (timesModOne b)^[N] x ∈ dynSurvivorSet b (fun _ ↦ d)} := by
      rintro x ⟨⟨hxIco, hx_rec⟩, hxd⟩
      refine ⟨hxIco, timesModOne_iterate_mem_Ico b hxIco N, fun j hint ↦ ?_⟩
      have hzd : (timesModOne b)^[j + N] x ∈ basicInterval b d :=
        interior_subset (by simpa only [Function.iterate_add_apply] using hint)
      rw [mem_basicInterval_iff] at hxd hzd
      have hdist_le : |(timesModOne b)^[j + N] x - x| ≤ ((b : ℝ) ^ m)⁻¹ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hdist_ge : r ≤ |(timesModOne b)^[j + N] x - x| :=
        (hn₀ (j + N) ((le_max_right n n₀).trans (Nat.le_add_left N j))).trans
          (hx_rec (j + N) (Nat.le_add_left N j))
      linarith
    calc dimH (En n ∩ basicInterval b d)
        ≤ dimH {x ∈ Set.Ico (0 : ℝ) 1 | (timesModOne b)^[N] x ∈ dynSurvivorSet b (fun _ ↦ d)} :=
          dimH_mono hsub_pre
      _ = dimH (dynSurvivorSet b (fun _ ↦ d)) :=
          dimH_preimage_timesModOne_iterate_Ico (by omega) N
            (T := dynSurvivorSet b (fun _ ↦ d)) (fun _ hy ↦ hy.1)
      _ = dimH (survivorSet b (fun _ ↦ d)) :=
          dimH_dynSurvivorSet_eq (by omega) (by omega) (fun _ ↦ d)
      _ ≤ ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) :=
          dimH_survivorSet_le_div_log_poRoot hb hm2 (fun _ ↦ d)
  rw [hunion, dimH_iUnion]
  exact (iSup_le hEn_le).trans_lt (ENNReal.ofReal_lt_one.mpr (div_log_poRoot_lt_one hb hm2))

/-- If `∀ n, 1 ≤ n → 0 < φ n` and `dimH (nonRecurrenceSet b φ) = 1`, then `nonRecurrenceSet b φ`
is nonempty, `φ n ≤ 1` eventually, and all four `IsBoundedUnder` and `IsCoboundedUnder` conditions
hold along `atTop`. -/
theorem isBoundedUnder_of_dimH_nonRecurrenceSet_eq_one {b : ℕ} {φ : ℕ → ℝ}
    (hφ : ∀ n : ℕ, 1 ≤ n → 0 < φ n) (hdim : dimH (nonRecurrenceSet b φ) = 1) :
    (nonRecurrenceSet b φ).Nonempty ∧ (∀ᶠ n in atTop, φ n ≤ 1) ∧
      IsBoundedUnder (· ≤ ·) atTop φ ∧ IsBoundedUnder (· ≥ ·) atTop φ ∧
      IsCoboundedUnder (· ≤ ·) atTop φ ∧ IsCoboundedUnder (· ≥ ·) atTop φ := by
  have hne : (nonRecurrenceSet b φ).Nonempty :=
    nonempty_iff_ne_empty.mpr fun hemp ↦ zero_ne_one (by rwa [hemp, dimH_empty] at hdim)
  obtain ⟨x₀, hx₀Ico, hx₀_ev⟩ := hne
  have hev_le1 : ∀ᶠ n in atTop, φ n ≤ 1 := by
    filter_upwards [hx₀_ev] with n hn
    obtain ⟨h0, h1⟩ := timesModOne_iterate_mem_Ico b hx₀Ico n
    exact hn.trans (abs_le.mpr ⟨by linarith [hx₀Ico.2], by linarith [hx₀Ico.1]⟩)
  have hhi : IsBoundedUnder (· ≤ ·) atTop φ := ⟨1, eventually_map.mpr hev_le1⟩
  have hlo : IsBoundedUnder (· ≥ ·) atTop φ :=
    ⟨0, eventually_map.mpr ((eventually_ge_atTop 1).mono fun n hn ↦ (hφ n hn).le)⟩
  exact ⟨⟨x₀, hx₀Ico, hx₀_ev⟩, hev_le1, hhi, hlo, hlo.isCoboundedUnder_le, hhi.isCoboundedUnder_ge⟩

/-- For `3 ≤ b` and `φ : ℕ → ℝ` with `∀ n, 1 ≤ n → 0 < φ n`, if `dimH (nonRecurrenceSet b φ) = 1`,
then `φ` satisfies `IsBoundedUnder` and `IsCoboundedUnder` along `atTop` with
`Filter.liminf φ atTop = 0`, `Filter.liminf (ENNReal.ofReal ∘ φ) atTop = 0`, and `φ n < ε`
infinitely often for every `ε > 0`. -/
theorem liminf_eq_zero_of_dimH_nonRecurrenceSet_eq_one {b : ℕ} (hb : 3 ≤ b) {φ : ℕ → ℝ}
    (hφ : ∀ n : ℕ, 1 ≤ n → 0 < φ n) (hdim : dimH (nonRecurrenceSet b φ) = 1) :
    IsBoundedUnder (· ≤ ·) atTop φ ∧ IsBoundedUnder (· ≥ ·) atTop φ ∧
      IsCoboundedUnder (· ≥ ·) atTop φ ∧ Filter.liminf φ atTop = 0 ∧
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (φ n)) atTop = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, φ n < ε := by
  obtain ⟨_, _, hbdd_le, hbdd_ge, _, hcobdd_ge⟩ :=
    isBoundedUnder_of_dimH_nonRecurrenceSet_eq_one hφ hdim
  have hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, φ n < ε := fun ε hε ↦ by
    by_contra hnot_freq; rw [Filter.not_frequently] at hnot_freq
    exact (hdim ▸ dimH_nonRecurrenceSet_lt_one_of_eventually_ge hb hε
      (hnot_freq.mono fun _ h ↦ not_lt.mp h)).false
  have hliminf_nn : 0 ≤ Filter.liminf φ atTop :=
    le_liminf_of_le hcobdd_ge ((eventually_ge_atTop 1).mono fun n hn ↦ (hφ n hn).le)
  have hliminf_le : Filter.liminf φ atTop ≤ 0 := by
    by_contra! hpos
    have hev := eventually_lt_of_lt_liminf (half_lt_self hpos) hbdd_ge
    exact (hdim ▸ dimH_nonRecurrenceSet_lt_one_of_eventually_ge hb (half_pos hpos)
      (hev.mono fun _ h ↦ h.le)).false
  exact ⟨hbdd_le, hbdd_ge, hcobdd_ge, le_antisymm hliminf_le hliminf_nn,
    liminf_ofReal_eq_zero_of_frequently_lt hfreq, hfreq⟩

/-- When `3 ≤ b`, `∀ n, 1 ≤ n → 0 < φ n`, and `φ` converges to `L`,
`dimH (nonRecurrenceSet b φ) = 1` holds if and only if `L = 0`. -/
theorem dimH_nonRecurrenceSet_eq_one_iff_of_tendsto {b : ℕ} (hb : 3 ≤ b) {φ : ℕ → ℝ}
    (hφ : ∀ n : ℕ, 1 ≤ n → 0 < φ n) {L : ℝ} (hlim : Tendsto φ atTop (𝓝 L)) :
    dimH (nonRecurrenceSet b φ) = 1 ↔ L = 0 := by
  refine ⟨fun hdim ↦ hlim.liminf_eq.symm.trans
      (liminf_eq_zero_of_dimH_nonRecurrenceSet_eq_one hb hφ hdim).2.2.2.1, ?_⟩
  rintro rfl
  exact dimH_nonRecurrenceSet_eq_one_of_tendsto_zero hb hlim

/-- Non-vacuity witness: for `3 ≤ b`, there exists a positive sequence `φ : ℕ → ℝ` with
`dimH (nonRecurrenceSet b φ) = 1`. -/
theorem exists_dimH_nonRecurrenceSet_eq_one {b : ℕ} (hb : 3 ≤ b) :
    ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧ dimH (nonRecurrenceSet b φ) = 1 :=
  ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun _ _ ↦ by positivity,
    dimH_nonRecurrenceSet_eq_one_of_tendsto_zero hb tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- Non-tautology witness: for `3 ≤ b`, there exists a positive sequence `φ : ℕ → ℝ` such that
`nonRecurrenceSet b φ` is nonempty and `dimH (nonRecurrenceSet b φ) < 1`. -/
theorem exists_dimH_nonRecurrenceSet_lt_one {b : ℕ} (hb : 3 ≤ b) :
    ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
      (nonRecurrenceSet b φ).Nonempty ∧ dimH (nonRecurrenceSet b φ) < 1 := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  obtain ⟨hy₀Ico, hstep_y₀⟩ := timesModOne_one_div_sub_one hb
  let φ : ℕ → ℝ := fun _ ↦ 1 / (b : ℝ)
  let x₀ : ℝ := 1 / ((b : ℝ) * ((b : ℝ) - 1))
  let y₀ : ℝ := 1 / ((b : ℝ) - 1)
  have hx₀Ico : x₀ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by dsimp [x₀]; positivity, by dsimp [x₀]; rw [div_lt_one (by positivity)]; nlinarith⟩
  have hstep_x₀ : timesModOne b x₀ = y₀ := by
    rw [timesModOne_apply]
    have hmul : (b : ℝ) * x₀ = y₀ := by dsimp [x₀, y₀]; field_simp [hb1_pos.ne']
    rw [hmul, Int.fract_eq_self.mpr ⟨hy₀Ico.1, hy₀Ico.2⟩]
  have hiter_x₀ : ∀ n : ℕ, 1 ≤ n → (timesModOne b)^[n] x₀ = y₀ := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => simpa using hstep_x₀
    | succ k ih => rw [Nat.add_right_comm, Function.iterate_succ_apply', ih (by omega), hstep_y₀]
  have hx₀_mem : x₀ ∈ nonRecurrenceSet b φ := by
    refine ⟨hx₀Ico, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
    rw [hiter_x₀ n hn]
    have hdiff : y₀ - x₀ = 1 / (b : ℝ) := by dsimp [x₀, y₀]; field_simp [hb1_pos.ne']
    exact (by dsimp [φ]; linarith : φ n ≤ y₀ - x₀).trans (le_abs_self _)
  exact ⟨φ, fun _ _ ↦ by positivity, ⟨x₀, hx₀_mem⟩,
    dimH_nonRecurrenceSet_lt_one_of_eventually_ge hb (r := 1 / (b : ℝ)) (by positivity)
      (Eventually.of_forall fun _ ↦ le_rfl)⟩

end QuantitativeRecurrence

end MovingHole
