/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sujoy Majumder,
   Nabadwip Sarkar, Ming-Sheng Liu, "Multidimensional analogues of the improved Bohr's
   inequality", arXiv:2512.06419, https://arxiv.org/abs/2512.06419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06419.Defs
public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
public import PaperLib.Analysis.Complex.BohrInequality.Goluzin

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 1D Background Bohr Inequalities and Auxiliary Bounds for `arXiv:2512.06419`

Formalizes the 1D background results of `arXiv:2512.06419` (`P4-Aha_Maj_Sar-25-11-2025.tex`) and
the sharp 1D algebraic bounds used by the multidimensional polydisc proofs: Eq. `(b1)`
(`bohr_inequality_1D`, `bohrMajorant_bohrExtremal_gt_one_iff`, `bohr_radius_one_third_sharp`),
Theorem A (`\label{b2}`, `theoremA`, `theoremA_sharp_radius`, `theoremA_sharp_coeff`),
Theorem B (`theoremB_part_a`, `theoremB_part_a_sharp`, `theoremB_part_b`, `theoremB_part_b_sharp`),
Lemma A (`lemmaA_part_a`, `lemmaA_part_b`, `lemmaA_literal_refutation`),
Theorem C (`\label{b3}`, `theoremC`, `theoremC_eq_bohrExtremal`, `theoremC_sharp`,
`theoremC_case1_ineq`, `theoremC_case1_eq_a₁`, `theoremC_case2_ineq`),
Theorem D (`theoremD`, `theoremD_eq_bohrExtremal`, `theoremD_sharp`, `theoremD_case1_ineq`,
`theoremD_case1_eq_a₂`, `theoremD_case2_ineq`), and
Theorem E (`theoremE`, `theoremE_sharp_radius`, `theoremE_sharp_coeff`, `theoremE_case1_ineq`,
`theoremE_case2_ineq`).
-/

public section

open Filter Metric Set Topology
open Complex (IsBoundedByOneOnDisc IsUnitDiscSelfMap bohrMajorant discSubdiskArea bohrExtremal
  taylorCoeffAtZero)

namespace Papers.arxiv_2512_06419

/-! ### Section 1: Classical Bohr Eq. `(b1)`, Theorem A, and Lemma A -/

/-- Classical 1D Bohr inequality Eq. `(b1)` (`P4-Aha_Maj_Sar-25-11-2025.tex:116-118`). -/
theorem bohr_inequality_1D {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r)
    (hr3 : r ≤ 1 / 3) : bohrMajorant f r ≤ 1 := hf.bohrMajorant_le_one hr0 hr3

/-- Exact characterization `M_{bohrExtremal a}(r) > 1 ↔ 1 / (1 + 2a) < r` (`L119`). -/
theorem bohrMajorant_bohrExtremal_gt_one_iff {a r : ℝ} (ha : a ∈ Ico 0 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : 1 < bohrMajorant (bohrExtremal a) r ↔ 1 / (1 + 2 * a) < r := by
  rw [Complex.bohrMajorant_bohrExtremal ha hr0 hr1]
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  have hden : 0 < 1 - a * r := sub_pos.mpr ((mul_le_of_le_one_right ha.1 hr1.le).trans_lt ha.2)
  have hden2 : 0 < 1 + 2 * a := by linarith [ha.1]
  have hdiff : a + (1 - a ^ 2) * r / (1 - a * r) - 1 =
      (1 - a) * ((1 + 2 * a) * r - 1) / (1 - a * r) := by field_simp; ring
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left h1a, sub_pos,
    div_lt_iff₀ hden2, mul_comm]

/-- Sharpness of the 1D Bohr radius `1 / 3` (`P4-Aha_Maj_Sar-25-11-2025.tex:119`). -/
theorem bohr_radius_one_third_sharp {r : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 < bohrMajorant f r :=
  Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant hr3 hr1

/-- **Theorem A** (`\label{b2}`, `P4-Aha_Maj_Sar-25-11-2025.tex:127-130`): Kayumov–Ponnusamy
area-functional refinement for `0 ≤ r ≤ 1 / 3`. -/
theorem theoremA {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r)
    (hr3 : r ≤ 1 / 3) : bohrMajorant f r + (16 / 9 : ℝ) * (discSubdiskArea f r / Real.pi) ≤ 1 := by
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    hf.bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one hr0 hr3

/-- Sharpness of radius `1 / 3` in Theorem A (`P4-Aha_Maj_Sar-25-11-2025.tex:131`). -/
theorem theoremA_sharp_radius {r : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < bohrMajorant f r + (16 / 9 : ℝ) * (discSubdiskArea f r / Real.pi) := by
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_area hr3 hr1

/-- Sharpness of constant `16 / 9` in Theorem A (`P4-Aha_Maj_Sar-25-11-2025.tex:131`). -/
theorem theoremA_sharp_coeff {c : ℝ} (hc : 16 / 9 < c) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < bohrMajorant f (1 / 3) + c * (discSubdiskArea f (1 / 3) / Real.pi) := by
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_of_gt hc

/-- **Lemma A(a)** (`P4-Aha_Maj_Sar-25-11-2025.tex:223`): Goluzin–Kayumov–Ponnusamy weighted
quadratic coefficient bound for `0 < r ≤ 1 / √2` (repaired `b₀ = g 0` indexing). -/
theorem lemmaA_part_a {g : ℂ → ℂ} (hg : IsBoundedByOneOnDisc g) (hg0 : ‖g 0‖ < 1)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 1 / Real.sqrt 2) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖taylorCoeffAtZero g (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) ≤
      r ^ 2 * (1 - ‖g 0‖ ^ 2) ^ 2 / (1 - ‖g 0‖ ^ 2 * r ^ 2) ^ 2 := by
  have hself : IsUnitDiscSelfMap g :=
    hg.isUnitDiscSelfMap_or_eqOn_const.resolve_right fun h ↦ hg0.ne h.1
  have hr1 : r < 1 := hr2.trans_lt
    ((div_lt_one (by positivity)).mpr (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)))
  have hs := Complex.summable_mul_norm_taylorCoeffAtZero_sq_mul_pow hself.1
    (by rwa [abs_of_pos hr0])
  have hgol := hself.tsum_mul_norm_taylorCoeffAtZero_sq_le hr0.le hr2
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_add] at hgol
  exact (le_of_eq (tsum_congr fun k ↦ by push_cast; rfl)).trans hgol

/-- **Lemma A(b)** (`P4-Aha_Maj_Sar-25-11-2025.tex:224`): Kayumov–Ponnusamy weighted quadratic
coefficient bound for `0 < R ≤ 1` (repaired `b₀ = g 0` indexing). -/
theorem lemmaA_part_b {g : ℂ → ℂ} (hg : IsBoundedByOneOnDisc g) (hg0 : ‖g 0‖ < 1)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ∑' k : ℕ, ‖taylorCoeffAtZero g (k + 1)‖ ^ 2 * R ^ (k + 1) ≤
      R * (1 - ‖g 0‖ ^ 2) ^ 2 / (1 - ‖g 0‖ ^ 2 * R) :=
  hg.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le hg0 hR0.le hR1

/-- Standard-axioms disproof of literal Lemma A (`P4-Aha_Maj_Sar-25-11-2025.tex:221-225`), where
omitting `b₀` from `g(z) = ∑_{k=1}^∞ b_k z^k` leaves `|b₀| < 1` independent of `g`. The witness
`b₀ = 4 / 5`, `g = id`, `r = 1 / √2`, `R = 1` violates both (a) and (b). -/
theorem lemmaA_literal_refutation :
    ∃ (b₀ : ℂ) (g : ℂ → ℂ) (r R : ℝ),
      ‖b₀‖ < 1 ∧ IsUnitDiscSelfMap g ∧ g 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        HasSum (fun k : ℕ ↦ taylorCoeffAtZero g (k + 1) * z ^ (k + 1)) (g z)) ∧
      (0 < r ∧ r ≤ 1 / Real.sqrt 2) ∧ (0 < R ∧ R ≤ 1) ∧
      r ^ 2 * (1 - ‖b₀‖ ^ 2) ^ 2 / (1 - ‖b₀‖ ^ 2 * r ^ 2) ^ 2 <
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖taylorCoeffAtZero g (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) ∧
      R * (1 - ‖b₀‖ ^ 2) ^ 2 / (1 - ‖b₀‖ ^ 2 * R) <
        ∑' k : ℕ, ‖taylorCoeffAtZero g (k + 1)‖ ^ 2 * R ^ (k + 1) := by
  refine ⟨(4 / 5 : ℂ), id, 1 / Real.sqrt 2, 1, by norm_num, Complex.isUnitDiscSelfMap_id, rfl,
    fun z _ ↦ (hasSum_ite_eq 0 (id z)).congr_fun fun k ↦ by
      rcases k with _ | k <;> simp [Complex.taylorCoeffAtZero_id],
    ⟨by positivity, le_rfl⟩, ⟨zero_lt_one, le_rfl⟩, ?_, ?_⟩
  · rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]; simp; norm_num
  · rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]; simp; norm_num

/-! ### Section 2: Extremal Rational Bounds and Algebraic Case Inequalities -/

private lemma exists_bohrExtremal_of_continuousAt_one {P : (ℂ → ℂ) → Prop} {g : ℝ → ℝ}
    (hg : ContinuousAt g 1) (hpos : 0 < g 1)
    (hP : ∀ a : ℝ, 0 < a → a < 1 → |a| < 1 → 0 < g a → P (bohrExtremal a)) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ P f := by
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  obtain ⟨a, ⟨ha0, ha1⟩, ha2⟩ := hne.nonempty_of_mem <| Filter.inter_mem
    (Ioo_mem_nhdsLT zero_lt_one) ((hg.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hpos))
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0.le]; exact ha1
  exact ⟨bohrExtremal a, Complex.isUnitDiscSelfMap_bohrExtremal ha_abs, hP a ha0 ha1 ha_abs ha2⟩

private lemma R_ge_at_root {R ψ : ℝ → ℝ} {a : ℝ} (c : ℝ) (k : ℕ) (hc : 0 ≤ c)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hmono : StrictMonoOn ψ (Ici 0)) (hroot : ψ a = 0)
    (hd : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivAt R (-c * (t - 3) * (t + 3) * ψ t / (81 * (t - 1) ^ 2 * (t + 1) ^ k)) t) :
    ∀ t ∈ Ico (0 : ℝ) 1, R a ≤ R t := fun t ht ↦ by
  have hcs : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ -c * (s - 3) * (s + 3) := fun s hs ↦ by
    rw [show -c * (s - 3) * (s + 3) = c * (9 - s ^ 2) by ring]
    exact mul_nonneg hc (by nlinarith [hs.1, hs.2])
  rcases le_or_gt t a with hta | hat
  · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a)
      (fun s hs ↦ (hd s ⟨hs.1, hs.2.trans_lt ha.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s ⟨(interior_subset hs).1, (interior_subset hs).2.trans_lt ha.2⟩
        ).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hd s ⟨hs.1.le, hs.2.trans ha.2⟩).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (hcs s ⟨hs.1.le, hs.2.trans ha.2⟩) (hroot ▸ hmono.monotoneOn hs.1.le ha.1.le hs.2.le))
          (mul_nonneg (by positivity) (pow_nonneg (by linarith [hs.1]) k)))
      ⟨ht.1, hta⟩ ⟨ha.1.le, le_rfl⟩ hta
  · refine monotoneOn_of_deriv_nonneg (convex_Ico a 1)
      (fun s hs ↦ (hd s ⟨ha.1.le.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s ⟨ha.1.le.trans (interior_subset hs).1, (interior_subset hs).2⟩
        ).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ico] at hs; rw [(hd s ⟨ha.1.le.trans hs.1.le, hs.2⟩).deriv]
        exact div_nonneg (mul_nonneg (hcs s ⟨ha.1.le.trans hs.1.le, hs.2⟩)
          (hroot ▸ hmono.monotoneOn ha.1.le (ha.1.le.trans hs.1.le) hs.1.le))
          (mul_nonneg (by positivity) (pow_nonneg (by linarith [ha.1, hs.1]) k)))
      ⟨le_rfl, ha.2⟩ ⟨hat.le, ht.2⟩ hat.le

private lemma monotoneOn_Icc_zero_one_third {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) (1 / 3), HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Ioo (0 : ℝ) (1 / 3), 0 ≤ f' t) : MonotoneOn f (Icc 0 (1 / 3)) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht' := interior_subset ht; rw [interior_Icc] at ht
      rw [(hderiv t ht').deriv]; exact hnn t ht

private noncomputable def R₁ (t : ℝ) : ℝ :=
  -2 * (t - 3) ^ 2 * (t + 3) ^ 2 * (t ^ 2 + 12 * t + 19) / (81 * (t - 1) * (t + 1) ^ 4)

private lemma R₁_ident {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (lam : ℝ) :
    t + (1 - t ^ 2) / (3 - t) + 16 * (1 - t ^ 2) ^ 2 / (9 - t ^ 2) ^ 2 +
        81 * lam * (1 - t ^ 2) ^ 4 / (9 - t ^ 2) ^ 4 - 1 =
      81 * (1 - t ^ 2) ^ 4 / (9 - t ^ 2) ^ 4 * (lam - R₁ t) := by
  rcases (⟨by linarith, by linarith, by linarith, by nlinarith⟩ :
      t - 1 ≠ 0 ∧ t + 1 ≠ 0 ∧ 3 - t ≠ 0 ∧ 9 - t ^ 2 ≠ 0) with ⟨_, _, _, _⟩
  dsimp only [R₁]; field_simp; ring

private lemma lam₁_eq_R₁_a₁ : lam₁ = R₁ a₁ := by
  have ha := a₁_mem_Ioo
  rcases (⟨by linarith [ha.2], by linarith [ha.1], by linarith [ha.1],
      by linarith [a₁_mem_Ioo_half_three_fifths.2]⟩ :
      a₁ - 1 ≠ 0 ∧ a₁ + 1 ≠ 0 ∧ 1 + a₁ ≠ 0 ∧ 3 - 5 * a₁ ≠ 0) with ⟨h1, h2, h2', h3⟩
  rw [lam₁_def, R₁, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h2')) h3)
    (mul_ne_zero (mul_ne_zero (by norm_num) h1) (pow_ne_zero 4 h2))]
  have hpsi := ψ₁_a₁; rw [ψ₁_def] at hpsi
  linear_combination 162 * (a₁ ^ 2 - 9) * (a₁ + 1) ^ 3 * hpsi

private lemma hasDerivAt_R₁ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt R₁ (-2 * (t - 3) * (t + 3) * ψ₁ t / (81 * (t - 1) ^ 2 * (t + 1) ^ 5)) t := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
  refine ((((((hid.sub_const 3).pow 2).const_mul (-2)).mul ((hid.add_const 3).pow 2)).mul
      (((hid.pow 2).add (hid.const_mul 12)).add_const 19)).div
    (((hid.sub_const 1).const_mul 81).mul ((hid.add_const 1).pow 4))
    (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (pow_ne_zero 4 (by linarith)))
    ).congr_deriv ?_
  rcases (⟨by linarith, by linarith⟩ : t - 1 ≠ 0 ∧ t + 1 ≠ 0) with ⟨_, _⟩
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; rw [ψ₁_def]; field_simp; ring

private lemma lam₁_le_R₁ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : lam₁ ≤ R₁ t :=
  lam₁_eq_R₁_a₁ ▸ R_ge_at_root 2 5 (by norm_num) a₁_mem_Ioo strictMonoOn_Ici_ψ₁ ψ₁_a₁
    (fun _ hs ↦ hasDerivAt_R₁ hs.1 hs.2) t ⟨ht0, ht1⟩

private lemma lam₁_lt_nineteen : lam₁ < 19 := by
  linarith [lam₁_le_R₁ (t := 1 / 2) (by norm_num) (by norm_num),
    show R₁ (1 / 2) < 19 by rw [R₁]; norm_num]

/-- Sharp 1D algebraic inequality for Theorem C Case 1 (`a ∈ [0, 1]`). -/
theorem theoremC_case1_ineq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a + (1 - a ^ 2) / (3 - a) + 16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
      81 * lam₁ * (1 - a ^ 2) ^ 4 / (9 - a ^ 2) ^ 4 ≤ 1 := by
  rcases eq_or_lt_of_le ha1 with rfl | ha1_lt; · norm_num
  linarith [R₁_ident ha0 ha1_lt lam₁, mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ 81 * (1 - a ^ 2) ^ 4 / (9 - a ^ 2) ^ 4)
    (sub_nonpos.mpr (lam₁_le_R₁ ha0 ha1_lt))]

/-- Exact equality at `a₁` in Theorem C Case 1 (`P4-Aha_Maj_Sar-25-11-2025.tex:153, 447`). -/
theorem theoremC_case1_eq_a₁ :
    a₁ + (1 - a₁ ^ 2) / (3 - a₁) + 16 * (1 - a₁ ^ 2) ^ 2 / (9 - a₁ ^ 2) ^ 2 +
      81 * lam₁ * (1 - a₁ ^ 2) ^ 4 / (9 - a₁ ^ 2) ^ 4 = 1 := by
  have hid := R₁_ident a₁_mem_Ioo.1.le a₁_mem_Ioo.2 lam₁
  rw [← lam₁_eq_R₁_a₁, sub_self, mul_zero] at hid; linarith

private noncomputable def R₂ (t : ℝ) : ℝ :=
  -(t - 3) ^ 2 * (t + 3) ^ 2 * (t + 29) / (81 * (t - 1) * (t + 1) ^ 3)

private lemma R₂_ident {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (lam : ℝ) :
    ((1 + 3 * t) / (3 + t)) ^ 2 + (1 - t ^ 2) / (3 - t) +
        16 * (1 - t ^ 2) ^ 2 / (9 - t ^ 2) ^ 2 + 81 * lam * (1 - t ^ 2) ^ 4 / (9 - t ^ 2) ^ 4 - 1 =
      81 * (1 - t ^ 2) ^ 4 / (9 - t ^ 2) ^ 4 * (lam - R₂ t) := by
  rcases (⟨by linarith, by linarith, by linarith, by linarith, by nlinarith⟩ :
      t - 1 ≠ 0 ∧ t + 1 ≠ 0 ∧ 3 - t ≠ 0 ∧ 3 + t ≠ 0 ∧ 9 - t ^ 2 ≠ 0) with ⟨_, _, _, _, _⟩
  dsimp only [R₂]; field_simp; ring

private lemma lam₂_eq_R₂_a₂ : lam₂ = R₂ a₂ := by
  have ha := a₂_mem_Ioo
  rcases (⟨by linarith [ha.2], by linarith [ha.1],
      by linarith [a₂_mem_Ioo_half_eleven_twentieths.1]⟩ :
      a₂ - 1 ≠ 0 ∧ a₂ + 1 ≠ 0 ∧ 2 * a₂ - 1 ≠ 0) with ⟨h1, h2, h3⟩
  rw [lam₂_def, R₂, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h2)) h3)
    (mul_ne_zero (mul_ne_zero (by norm_num) h1) (pow_ne_zero 3 h2))]
  have hpsi := ψ₂_a₂; rw [ψ₂_def] at hpsi
  linear_combination -81 * (a₂ ^ 2 - 9) * (a₂ + 1) ^ 2 * hpsi

private lemma hasDerivAt_R₂ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt R₂ (-(t - 3) * (t + 3) * ψ₂ t / (81 * (t - 1) ^ 2 * (t + 1) ^ 4)) t := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
  refine (((((hid.sub_const 3).pow 2).neg).mul ((hid.add_const 3).pow 2)).mul
      (hid.add_const 29)).div
    (((hid.sub_const 1).const_mul 81).mul ((hid.add_const 1).pow 3))
    (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (pow_ne_zero 3 (by linarith)))
    |>.congr_deriv ?_
  rcases (⟨by linarith, by linarith⟩ : t - 1 ≠ 0 ∧ t + 1 ≠ 0) with ⟨_, _⟩
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]; rw [ψ₂_def]; field_simp; ring

private lemma lam₂_le_R₂ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : lam₂ ≤ R₂ t :=
  lam₂_eq_R₂_a₂ ▸ R_ge_at_root 1 4 zero_le_one a₂_mem_Ioo strictMonoOn_Ici_ψ₂ ψ₂_a₂
    (fun _ hs ↦ (hasDerivAt_R₂ hs.1 hs.2).congr_deriv (by ring)) t ⟨ht0, ht1⟩

private lemma lam₂_lt_bound : lam₂ < 1653 / 100 := by
  linarith [lam₂_le_R₂ (t := 1 / 2) (by norm_num) (by norm_num),
    show R₂ (1 / 2) < 1653 / 100 by rw [R₂]; norm_num]

private noncomputable def tailPsi (lam t : ℝ) : ℝ :=
  Real.sqrt (1 - t ^ 2) / Real.sqrt 8 + 16 * ((1 - t ^ 2) / (9 - t ^ 2)) ^ 2 +
    81 * lam * ((1 - t ^ 2) / (9 - t ^ 2)) ^ 4

private lemma tailPsi_eq (lam t : ℝ) :
    tailPsi lam t = Real.sqrt (1 - t ^ 2) / Real.sqrt 8 + 16 * (1 - t ^ 2) ^ 2 / (9 - t ^ 2) ^ 2 +
      81 * lam * (1 - t ^ 2) ^ 4 / (9 - t ^ 2) ^ 4 := by
  dsimp only [tailPsi]; rw [div_pow, div_pow]; ring

private lemma tailPsi_one_third (lam : ℝ) :
    tailPsi lam (1 / 3) = 1 / 3 + 4 / 25 + 81 * lam / 10000 := by
  have hsqrt : Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) / Real.sqrt 8 = 1 / 3 := by
    rw [show (1 : ℝ) - (1 / 3) ^ 2 = 8 * (1 / 3) ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), mul_div_cancel_left₀ (1 / 3 : ℝ) (by positivity)]
  rw [tailPsi_eq, hsqrt]; ring

private lemma hasDerivAt_tailPsi (lam : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (tailPsi lam)
      (-t / (Real.sqrt 8 * Real.sqrt (1 - t ^ 2)) - 512 * t * (1 - t ^ 2) / (9 - t ^ 2) ^ 3 -
        5184 * lam * t * (1 - t ^ 2) ^ 3 / (9 - t ^ 2) ^ 5) t := by
  have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have h9t : 9 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
  have hsub1 := (hasDerivAt_const t (1 : ℝ)).sub (hid.pow 2)
  have hq := hsub1.div ((hasDerivAt_const t (9 : ℝ)).sub (hid.pow 2)) h9t
  refine (((hsub1.sqrt h1t).div_const (Real.sqrt 8)).add ((hq.pow 2).const_mul 16)).add
    ((hq.pow 4).const_mul (81 * lam)) |>.congr_deriv ?_
  have hs8 : Real.sqrt 8 ≠ 0 := by positivity
  have hst : Real.sqrt (1 - t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by nlinarith [ht.1, ht.2])
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.div_apply, div_pow]; field_simp; ring

private lemma deriv_tailPsi_ge {lam t : ℝ} (hlam0 : 0 ≤ lam) (ht0 : 0 ≤ t) (ht3 : t ≤ 1 / 3) :
    -(3 / 8 + 18 / 25 + 9 * lam / 100) * t ≤
      -t / (Real.sqrt 8 * Real.sqrt (1 - t ^ 2)) - 512 * t * (1 - t ^ 2) / (9 - t ^ 2) ^ 3 -
        5184 * lam * t * (1 - t ^ 2) ^ 3 / (9 - t ^ 2) ^ 5 := by
  have h9p : 0 < 9 - t ^ 2 := by nlinarith
  have h9g : (80 / 9 : ℝ) ^ 2 ≤ (9 - t ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) (by nlinarith) 2
  have hq : (1 - t ^ 2) / (9 - t ^ 2) ≤ 1 / 9 := by
    rw [div_le_div_iff₀ h9p (by norm_num)]; nlinarith
  have hs : 8 / 3 ≤ Real.sqrt 8 * Real.sqrt (1 - t ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact (Real.le_sqrt_of_sq_le (by norm_num : (8 / 3 : ℝ) ^ 2 ≤ 8 * (8 / 9))).trans
      (Real.sqrt_le_sqrt (by nlinarith))
  have hb1 : t / (Real.sqrt 8 * Real.sqrt (1 - t ^ 2)) ≤ (3 / 8) * t :=
    (div_le_div_of_nonneg_left ht0 (by positivity) hs).trans_eq (by ring)
  have hb2 : 512 * t * (1 - t ^ 2) / (9 - t ^ 2) ^ 3 ≤ (18 / 25) * t := by
    rw [show 512 * t * (1 - t ^ 2) / (9 - t ^ 2) ^ 3 =
      512 * t * ((1 - t ^ 2) / (9 - t ^ 2)) / (9 - t ^ 2) ^ 2 by field_simp]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq (by positivity))
      (by positivity) h9g).trans_eq (by ring)
  have hb3 : 5184 * lam * t * (1 - t ^ 2) ^ 3 / (9 - t ^ 2) ^ 5 ≤ (9 * lam / 100) * t := by
    rw [show 5184 * lam * t * (1 - t ^ 2) ^ 3 / (9 - t ^ 2) ^ 5 =
      5184 * lam * t * ((1 - t ^ 2) / (9 - t ^ 2)) ^ 3 / (9 - t ^ 2) ^ 2 by field_simp]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (by nlinarith) h9p.le) hq 3) (by positivity))
      (by positivity) h9g).trans_eq (by ring)
  rw [neg_div, show -(3 / 8 + 18 / 25 + 9 * lam / 100) * t =
    -((3 / 8) * t) - (18 / 25) * t - (9 * lam / 100) * t by ring]
  linarith

/-- Sharp 1D algebraic inequality for Theorem C Case 2 (`a ∈ [0, 1 / 3]`). -/
theorem theoremC_case2_ineq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 3) :
    a + Real.sqrt (1 - a ^ 2) / Real.sqrt 8 + 16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
      81 * lam₁ * (1 - a ^ 2) ^ 4 / (9 - a ^ 2) ^ 4 ≤ 1 := by
  let f : ℝ → ℝ := fun t ↦ t + tailPsi lam₁ t
  have hmono : MonotoneOn f (Icc 0 (1 / 3)) := monotoneOn_Icc_zero_one_third
    (fun t ht ↦ (hasDerivAt_id t).add
      (hasDerivAt_tailPsi lam₁ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    fun t ht ↦ by
      have hge := deriv_tailPsi_ge lam₁_pos.le ht.1.le ht.2.le
      have hlam : lam₁ ≤ 19 := lam₁_lt_nineteen.le; nlinarith [ht.1, ht.2]
  have hfa : f a ≤ 1 := (hmono ⟨ha0, ha1⟩ ⟨by norm_num, le_rfl⟩ ha1).trans
    (by dsimp [f]; rw [tailPsi_one_third]; linarith [lam₁_lt_nineteen])
  dsimp [f] at hfa; rw [tailPsi_eq] at hfa; linarith

/-- Sharp 1D algebraic inequality for Theorem D Case 1 (`a ∈ [0, 1]`). -/
theorem theoremD_case1_ineq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ((1 + 3 * a) / (3 + a)) ^ 2 + (1 - a ^ 2) / (3 - a) +
      16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
      81 * lam₂ * (1 - a ^ 2) ^ 4 / (9 - a ^ 2) ^ 4 ≤ 1 := by
  rcases eq_or_lt_of_le ha1 with rfl | ha1_lt; · norm_num
  linarith [R₂_ident ha0 ha1_lt lam₂, mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ 81 * (1 - a ^ 2) ^ 4 / (9 - a ^ 2) ^ 4)
    (sub_nonpos.mpr (lam₂_le_R₂ ha0 ha1_lt))]

/-- Exact equality at `a₂` in Theorem D Case 1 (`P4-Aha_Maj_Sar-25-11-2025.tex:168, 536`). -/
theorem theoremD_case1_eq_a₂ :
    ((1 + 3 * a₂) / (3 + a₂)) ^ 2 + (1 - a₂ ^ 2) / (3 - a₂) +
      16 * (1 - a₂ ^ 2) ^ 2 / (9 - a₂ ^ 2) ^ 2 +
      81 * lam₂ * (1 - a₂ ^ 2) ^ 4 / (9 - a₂ ^ 2) ^ 4 = 1 := by
  have hid := R₂_ident a₂_mem_Ioo.1.le a₂_mem_Ioo.2 lam₂
  rw [← lam₂_eq_R₂_a₂, sub_self, mul_zero] at hid; linarith

/-- Sharp 1D algebraic inequality for Theorem D Case 2 (`a ∈ [0, 1 / 3]`). -/
theorem theoremD_case2_ineq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 3) :
    ((1 + 3 * a) / (3 + a)) ^ 2 + Real.sqrt (1 - a ^ 2) / Real.sqrt 8 +
      16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
      81 * lam₂ * (1 - a ^ 2) ^ 4 / (9 - a ^ 2) ^ 4 ≤ 1 := by
  let f : ℝ → ℝ := fun t ↦ ((1 + 3 * t) / (3 + t)) ^ 2 + tailPsi lam₂ t
  let f' : ℝ → ℝ := fun t ↦ 16 * (1 + 3 * t) / (3 + t) ^ 3 +
    (-t / (Real.sqrt 8 * Real.sqrt (1 - t ^ 2)) - 512 * t * (1 - t ^ 2) / (9 - t ^ 2) ^ 3 -
      5184 * lam₂ * t * (1 - t ^ 2) ^ 3 / (9 - t ^ 2) ^ 5)
  have hmono : MonotoneOn f (Icc 0 (1 / 3)) := monotoneOn_Icc_zero_one_third (f' := f')
    (fun t ht ↦ by
      have h3t : 3 + t ≠ 0 := by linarith [ht.1]
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
      have hq := (((hid.const_mul 3).const_add 1).div (hid.const_add 3) h3t).pow 2
      refine (hq.congr_deriv (by simp only [Pi.div_apply]; rw [pow_one]; field_simp; ring)).add
        (hasDerivAt_tailPsi lam₂ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    fun t ht ↦ by
      have h3t : 0 < 3 + t := by linarith [ht.1]
      have hd1 : 16 / 27 + (814 / 1000) * t ≤ 16 * (1 + 3 * t) / (3 + t) ^ 3 := by
        rw [← sub_nonneg, show 16 * (1 + 3 * t) / (3 + t) ^ 3 - (16 / 27 + 814 / 1000 * t) =
            t * (270594 - 737406 * t - 213802 * t ^ 2 - 21978 * t ^ 3) /
              (27000 * (3 + t) ^ 3) by field_simp; ring]
        have hq : 737406 + 213802 * t + 21978 * t ^ 2 ≤ 811116 := by nlinarith [ht.1, ht.2]
        exact div_nonneg (mul_nonneg ht.1.le (by linarith [mul_le_mul_of_nonneg_left hq ht.1.le,
          ht.2])) (by positivity)
      have hge := deriv_tailPsi_ge lam₂_pos.le ht.1.le ht.2.le
      have hlam : lam₂ ≤ 1653 / 100 := lam₂_lt_bound.le
      dsimp only [f']; nlinarith [ht.1, ht.2]
  have hfa : f a ≤ 1 := (hmono ⟨ha0, ha1⟩ ⟨by norm_num, le_rfl⟩ ha1).trans (by
    dsimp [f]; rw [tailPsi_one_third, show ((1 + 3 * (1 / 3 : ℝ)) / (3 + 1 / 3)) ^ 2 = 9 / 25 by
      norm_num]; linarith [lam₂_lt_bound])
  dsimp [f] at hfa; rw [tailPsi_eq] at hfa; linarith

private lemma theoremE_case1_ident {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (p : ℝ) :
    (r₀ + a) / (1 + r₀ * a) + r₀ * (1 - a ^ 2) / (1 - r₀ * a) +
        p * (r₀ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₀ ^ 2) ^ 2) - 1 =
      ((1 - a) ^ 2 / (1 - a ^ 2 * r₀ ^ 2) ^ 2) *
        ((1 - a) * (7 * (-9 + 4 * Real.sqrt 5) + 4 * (-47 + 21 * Real.sqrt 5) * a +
          (-161 + 72 * Real.sqrt 5) * a ^ 2) +
          (p - p₀) * r₀ ^ 2 * (1 + a) ^ 2) := by
  have hr2 : r₀ ^ 2 < 1 := pow_lt_one₀ r₀_pos.le r₀_lt_one two_ne_zero
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
  rcases (⟨by have := r₀_pos; positivity, sub_ne_zero.mpr (by nlinarith [r₀_pos, r₀_lt_one]),
      by nlinarith [sq_nonneg r₀]⟩ :
      1 + r₀ * a ≠ 0 ∧ 1 - r₀ * a ≠ 0 ∧ 1 - a ^ 2 * r₀ ^ 2 ≠ 0) with ⟨h1, h2, h3⟩
  have h3sq : (1 - a ^ 2 * r₀ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h3
  have h12 : (r₀ + a) / (1 + r₀ * a) + r₀ * (1 - a ^ 2) / (1 - r₀ * a) =
      ((r₀ + a) * (1 - r₀ * a) + (1 + r₀ * a) * (r₀ * (1 - a ^ 2))) / (1 - a ^ 2 * r₀ ^ 2) := by
    rw [div_add_div _ _ h1 h2, show (1 + r₀ * a) * (1 - r₀ * a) = 1 - a ^ 2 * r₀ ^ 2 by ring]
  rw [h12, mul_div_assoc', div_mul_eq_mul_div]; apply mul_right_cancel₀ h3sq
  rw [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ h3sq, div_mul_cancel₀ _ h3sq,
    sq (1 - a ^ 2 * r₀ ^ 2), ← mul_assoc (_ / _), div_mul_cancel₀ _ h3]
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs2]
  have hs4 : Real.sqrt 5 ^ 4 = 25 := by
    rw [show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, hs2]; norm_num
  rw [r₀_def, p₀_def]; ring_nf; simp only [hs2, hs3, hs4]; ring

/-- Sharp 1D algebraic inequality for Theorem E Case 1 (`a ∈ [0, 1]`). -/
theorem theoremE_case1_ineq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (r₀ + a) / (1 + r₀ * a) + r₀ * (1 - a ^ 2) / (1 - r₀ * a) +
      p₀ * (r₀ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₀ ^ 2) ^ 2) ≤ 1 := by
  have hid := theoremE_case1_ident ha0 ha1 p₀
  rw [sub_self, zero_mul, zero_mul, add_zero] at hid
  have h5 : Real.sqrt 5 < 161 / 72 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpoly : 7 * (-9 + 4 * Real.sqrt 5) + 4 * (-47 + 21 * Real.sqrt 5) * a +
      (-161 + 72 * Real.sqrt 5) * a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
  linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity :
    0 ≤ (1 - a) ^ 2 / (1 - a ^ 2 * r₀ ^ 2) ^ 2) (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr ha1) hpoly)]

/-- Sharp 1D algebraic inequality for Theorem E Case 2 (`a ∈ [0, r₀]`). -/
theorem theoremE_case2_ineq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ r₀) :
    (r₀ + a) / (1 + r₀ * a) + r₀ * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - r₀ ^ 2) +
      p₀ * (r₀ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₀ ^ 2) ^ 2) ≤ 1 := by
  have h5 : Real.sqrt 5 < 9 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr0 : r₀ < 1 / 4 := by linarith [r₀_def]
  have hp0 : p₀ < 5 / 2 := by linarith [p₀_def]
  have ht1 : (r₀ + a) / (1 + r₀ * a) < 1 / 2 :=
    (div_le_self (add_nonneg r₀_pos.le ha0) (by nlinarith [r₀_pos])).trans_lt (by linarith)
  have hs : 15 / 16 < Real.sqrt (1 - r₀ ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [r₀_pos])
  have ht2 : r₀ * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - r₀ ^ 2) < 4 / 15 := by
    rw [div_lt_iff₀ ((by norm_num : (0 : ℝ) < 15 / 16).trans hs)]
    have hnum : r₀ * Real.sqrt (1 - a ^ 2) ≤ r₀ * 1 :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by nlinarith)) r₀_pos.le
    nlinarith
  have hr2 : r₀ ^ 2 ≤ 1 / 16 := by nlinarith [r₀_pos]
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [r₀_pos]
  have hden : 15 / 16 ≤ 1 - a ^ 2 * r₀ ^ 2 := by nlinarith [sq_nonneg a]
  have hf : r₀ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₀ ^ 2) ^ 2 ≤ 16 / 225 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
    have h1a : (1 - a ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith [sq_nonneg a])
    have hds : (15 / 16 : ℝ) ^ 2 ≤ (1 - a ^ 2 * r₀ ^ 2) ^ 2 := by nlinarith
    nlinarith
  nlinarith [p₀_pos, show 0 ≤ r₀ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₀ ^ 2) ^ 2 by positivity]

/-! ### Section 3: Theorems B, C, D, and E -/

private lemma mobius_radius_mono {a r₁ r₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (_hr₂ : r₂ < 1) :
    (r₁ + a) / (1 + r₁ * a) ≤ (r₂ + a) / (1 + r₂ * a) := by
  have hr₂_nn : 0 ≤ r₂ := hr₁.trans hr₁₂
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr₁₂) (by nlinarith : 0 ≤ 1 - a ^ 2)]

private lemma tailMajorant_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r₁ ^ (k + 1)) ≤
      ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r₂ ^ (k + 1) :=
  ((summable_nat_add_iff 1).mpr (Complex.summable_norm_taylorCoeffAtZero_mul_pow hf
    (by rw [abs_of_nonneg hr₁]; exact hr₁₂.trans_lt hr₂))).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hr₁₂ _) (norm_nonneg _))
    ((summable_nat_add_iff 1).mpr (Complex.summable_norm_taylorCoeffAtZero_mul_pow hf
      (by rw [abs_of_nonneg (hr₁.trans hr₁₂)]; exact hr₂)))

private lemma bohrExtremal_neg_apply {a r : ℝ} (ha0 : 0 ≤ a) (hr0 : 0 ≤ r) :
    ‖bohrExtremal a (-(r : ℂ))‖ = (r + a) / (1 + r * a) := by
  rw [Complex.bohrExtremal_apply,
    show (a : ℂ) - -(r : ℂ) = ((r + a : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) - (a : ℂ) * -(r : ℂ) = ((1 + r * a : ℝ) : ℂ) by push_cast; ring,
    norm_div, Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity)]

private lemma area_one_third_bd {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr : r ≤ 1 / 3) :
    (16 / 9 : ℝ) * (discSubdiskArea f r / Real.pi) ≤
        16 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 ∧
      ∀ lam : ℝ, 0 ≤ lam → lam * (discSubdiskArea f r / Real.pi) ^ 2 ≤
        81 * lam * (1 - ‖f 0‖ ^ 2) ^ 4 / (9 - ‖f 0‖ ^ 2) ^ 4 := by
  have harea := div_le_div_of_nonneg_right (Complex.discSubdiskArea_mono hf.1 hr (by norm_num))
    Real.pi_pos.le
  have hsqrt2 : Real.sqrt 2 ≤ 3 := ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)).le
  have hgol := hf.discSubdiskArea_div_pi_le_inv_sqrt_two (by norm_num : (0 : ℝ) ≤ 1 / 3)
    ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have h2 : 0 < 9 - ‖f 0‖ ^ 2 := by nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)]
  have h1 : 0 < 1 - ‖f 0‖ ^ 2 * (1 / 3 : ℝ) ^ 2 := by linarith
  have hbd : discSubdiskArea f r / Real.pi ≤ 9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 :=
    harea.trans (hgol.trans_eq (by rw [div_eq_div_iff (by positivity) (by positivity)]; ring))
  have hbd2 : (discSubdiskArea f r / Real.pi) ^ 2 ≤
      81 * (1 - ‖f 0‖ ^ 2) ^ 4 / (9 - ‖f 0‖ ^ 2) ^ 4 :=
    (pow_le_pow_left₀ (div_nonneg (Complex.discSubdiskArea_nonneg f r) Real.pi_pos.le)
      hbd 2).trans_eq (by rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]; norm_num)
  exact ⟨(mul_le_mul_of_nonneg_left hbd (by norm_num)).trans_eq (by ring),
    fun lam hlam ↦ (mul_le_mul_of_nonneg_left hbd2 hlam).trans_eq (by ring)⟩

private lemma tail_one_third_cases {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) :
    (1 / 3 ≤ ‖f 0‖ → ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * (1 / 3 : ℝ) ^ (k + 1) ≤
      (1 - ‖f 0‖ ^ 2) / (3 - ‖f 0‖)) ∧
    (‖f 0‖ < 1 / 3 → ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * (1 / 3 : ℝ) ^ (k + 1) ≤
      Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt 8) := by
  have htail := hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_ite (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1)
  refine ⟨fun h3a ↦ ?_, fun h3a ↦ ?_⟩
  · simp only [h3a, ↓reduceIte] at htail
    have : 3 - ‖f 0‖ ≠ 0 := by linarith [hf.norm_apply_zero_le_one]
    exact htail.trans_eq (by field_simp)
  · simp only [not_le.mpr h3a, ↓reduceIte] at htail
    have hsqrt8 : Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) = Real.sqrt 8 / 3 := by
      rw [show (1 : ℝ) - (1 / 3) ^ 2 = 8 / 9 by norm_num, Real.sqrt_div (by norm_num),
        show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact htail.trans_eq (by rw [hsqrt8]; ring)

private lemma area_bohrExtremal_one_third_pos {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    0 < discSubdiskArea (bohrExtremal a) (1 / 3) / Real.pi := by
  rw [Complex.discSubdiskArea_bohrExtremal_div_pi
    (by rw [abs_of_nonneg ha.1.le]; exact ha.2) (by norm_num) (by norm_num)]
  have ⟨h1, h2⟩ : 0 < 1 - a ^ 2 ∧ 0 < 1 - a ^ 2 * (1 / 3 : ℝ) ^ 2 :=
    ⟨by nlinarith [ha.1, ha.2], by nlinarith [ha.1, ha.2]⟩
  positivity

/-- Sharpness of `r₀ = √5 - 2` in Theorem B(a) (`P4-Aha_Maj_Sar-25-11-2025.tex:136`). -/
theorem theoremB_part_a_sharp {r : ℝ} (hr0 : r₀ < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, IsUnitDiscSelfMap f ∧ ‖z‖ = r ∧
      1 < ‖f z‖ + ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1) := by
  have hr_pos : 0 < r := r₀_pos.trans hr0
  let g : ℝ → ℝ := fun a ↦ r ^ 2 * a ^ 2 + 2 * r * a + 2 * r - 1
  have hr0_eq : r₀ ^ 2 + 4 * r₀ - 1 = 0 := by rw [r₀_sq, r₀_def]; ring
  refine (exists_bohrExtremal_of_continuousAt_one (g := g) (by dsimp [g]; fun_prop)
    (by dsimp [g]; nlinarith [r₀_pos]) fun a ha0 ha1 _ hga ↦ ?_).imp fun f ⟨hf, h⟩ ↦
    ⟨-(r : ℂ), hf, by simp [hr_pos.le], h⟩
  rw [show ‖(-(r : ℂ))‖ = r by simp [hr_pos.le], bohrExtremal_neg_apply ha0.le hr_pos.le,
    Complex.tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha0.le, ha1⟩ hr_pos.le hr1]
  have hden1 : 0 < 1 + r * a := by positivity
  have hden2 : 0 < 1 - r * a := sub_pos.mpr (by nlinarith)
  have hident : (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 - r * a) - 1 =
      (1 - a) * g a / ((1 + r * a) * (1 - r * a)) := by dsimp only [g]; field_simp; ring
  linarith [div_pos (mul_pos (sub_pos.mpr ha1) hga) (mul_pos hden1 hden2)]

/-- **Theorem C** (`\label{b3}`, `P4-Aha_Maj_Sar-25-11-2025.tex:141-152`): sharp area-squared Bohr
refinement on `0 ≤ r ≤ 1 / 3`. -/
theorem theoremC {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r)
    (hr3 : r ≤ 1 / 3) :
    bohrMajorant f r + (16 / 9 : ℝ) * (discSubdiskArea f r / Real.pi) +
      lam₁ * (discSubdiskArea f r / Real.pi) ^ 2 ≤ 1 := by
  have hmaj := Complex.bohrMajorant_mono hf.1 hr0 hr3 (by norm_num)
  rw [Complex.bohrMajorant_eq_norm_zero_add_tsum hf.1 (by norm_num : |(1 / 3 : ℝ)| < 1)] at hmaj
  obtain ⟨ha1, ha2⟩ := area_one_third_bd hf hr3; have ha2' := ha2 lam₁ lam₁_pos.le
  rcases le_or_gt (1 / 3) ‖f 0‖ with h3a | h3a
  · linarith [(tail_one_third_cases hf).1 h3a,
      theoremC_case1_ineq (norm_nonneg (f 0)) hf.norm_apply_zero_le_one]
  · linarith [(tail_one_third_cases hf).2 h3a, theoremC_case2_ineq (norm_nonneg (f 0)) h3a.le]

/-- Equality attainment at `bohrExtremal a₁` and `r = 1 / 3` in Theorem C (`L153`). -/
theorem theoremC_eq_bohrExtremal :
    bohrMajorant (bohrExtremal a₁) (1 / 3) +
      (16 / 9 : ℝ) * (discSubdiskArea (bohrExtremal a₁) (1 / 3) / Real.pi) +
      lam₁ * (discSubdiskArea (bohrExtremal a₁) (1 / 3) / Real.pi) ^ 2 = 1 := by
  have ha := a₁_mem_Ioo; have ha_abs : |a₁| < 1 := by rw [abs_of_nonneg ha.1.le]; exact ha.2
  rw [Complex.bohrMajorant_bohrExtremal ⟨ha.1.le, ha.2⟩ (by norm_num) (by norm_num),
    Complex.discSubdiskArea_bohrExtremal_div_pi ha_abs (by norm_num) (by norm_num)]
  rcases (⟨by linarith [ha.2], by nlinarith [ha.1, ha.2], by nlinarith [ha.1, ha.2]⟩ :
      3 - a₁ ≠ 0 ∧ 0 < 9 - a₁ ^ 2 ∧ 0 < 1 - a₁ ^ 2 * (1 / 3 : ℝ) ^ 2) with ⟨h1, h2, h3⟩
  rw [show (1 - a₁ ^ 2) * (1 / 3 : ℝ) / (1 - a₁ * (1 / 3)) = (1 - a₁ ^ 2) / (3 - a₁) by field_simp,
    show (1 / 3 : ℝ) ^ 2 * (1 - a₁ ^ 2) ^ 2 / (1 - a₁ ^ 2 * (1 / 3) ^ 2) ^ 2 =
      9 * (1 - a₁ ^ 2) ^ 2 / (9 - a₁ ^ 2) ^ 2 by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring]
  calc _ = a₁ + (1 - a₁ ^ 2) / (3 - a₁) + 16 * (1 - a₁ ^ 2) ^ 2 / (9 - a₁ ^ 2) ^ 2 +
          81 * lam₁ * (1 - a₁ ^ 2) ^ 4 / (9 - a₁ ^ 2) ^ 4 := by field_simp; ring
    _ = 1 := theoremC_case1_eq_a₁

/-- Sharpness of `lam₁` in Theorem C (`P4-Aha_Maj_Sar-25-11-2025.tex:153, 464-467`). -/
theorem theoremC_sharp {lam : ℝ} (hlam : lam₁ < lam) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < bohrMajorant f (1 / 3) + (16 / 9 : ℝ) * (discSubdiskArea f (1 / 3) / Real.pi) +
        lam * (discSubdiskArea f (1 / 3) / Real.pi) ^ 2 := by
  have ha := a₁_mem_Ioo
  refine ⟨bohrExtremal a₁,
    Complex.isUnitDiscSelfMap_bohrExtremal (by rw [abs_of_nonneg ha.1.le]; exact ha.2), ?_⟩
  nlinarith [theoremC_eq_bohrExtremal, sq_pos_of_pos (area_bohrExtremal_one_third_pos ha)]

/-- **Theorem D** (`P4-Aha_Maj_Sar-25-11-2025.tex:156-168`): sharp quadratic function-value +
area-squared refinement on `‖z‖ ≤ 1 / 3`. -/
theorem theoremD {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    ‖f z‖ ^ 2 + (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1)) +
      (16 / 9 : ℝ) * (discSubdiskArea f ‖z‖ / Real.pi) +
      lam₂ * (discSubdiskArea f ‖z‖ / Real.pi) ^ 2 ≤ 1 := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hfz : ‖f z‖ ≤ (1 + 3 * ‖f 0‖) / (3 + ‖f 0‖) :=
    (hf.norm_apply_le (mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num)))).trans
      ((mobius_radius_mono (norm_nonneg (f 0)) hf.norm_apply_zero_le_one hr0 hz (by norm_num)
        ).trans_eq (by rw [div_eq_div_iff (by positivity) (by positivity)]; ring))
  have hfz_sq := pow_le_pow_left₀ (norm_nonneg _) hfz 2
  have htail_mono := tailMajorant_mono hf.1 hr0 hz (by norm_num)
  obtain ⟨ha1, ha2⟩ := area_one_third_bd hf hz; have ha2' := ha2 lam₂ lam₂_pos.le
  rcases le_or_gt (1 / 3) ‖f 0‖ with h3a | h3a
  · linarith [(tail_one_third_cases hf).1 h3a,
      theoremD_case1_ineq (norm_nonneg (f 0)) hf.norm_apply_zero_le_one]
  · linarith [(tail_one_third_cases hf).2 h3a, theoremD_case2_ineq (norm_nonneg (f 0)) h3a.le]

/-- Equality attainment at `bohrExtremal a₂` and `z = -1 / 3` in Theorem D (`L168`). -/
theorem theoremD_eq_bohrExtremal :
    ‖bohrExtremal a₂ (-(1 / 3 : ℂ))‖ ^ 2 +
      (∑' k : ℕ, ‖taylorCoeffAtZero (bohrExtremal a₂) (k + 1)‖ * (1 / 3 : ℝ) ^ (k + 1)) +
      (16 / 9 : ℝ) * (discSubdiskArea (bohrExtremal a₂) (1 / 3) / Real.pi) +
      lam₂ * (discSubdiskArea (bohrExtremal a₂) (1 / 3) / Real.pi) ^ 2 = 1 := by
  have ha := a₂_mem_Ioo; have ha_abs : |a₂| < 1 := by rw [abs_of_nonneg ha.1.le]; exact ha.2
  rw [show -(1 / 3 : ℂ) = -((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
    bohrExtremal_neg_apply ha.1.le (by norm_num),
    Complex.tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha.1.le, ha.2⟩
      (by norm_num) (by norm_num),
    Complex.discSubdiskArea_bohrExtremal_div_pi ha_abs (by norm_num) (by norm_num)]
  rcases (⟨by linarith [ha.2], by linarith [ha.1], by nlinarith [ha.1, ha.2],
      by nlinarith [ha.1, ha.2]⟩ : 3 - a₂ ≠ 0 ∧ 3 + a₂ ≠ 0 ∧ 0 < 9 - a₂ ^ 2 ∧
      0 < 1 - a₂ ^ 2 * (1 / 3 : ℝ) ^ 2) with ⟨h1, h2, h3, h4⟩
  rw [show (1 / 3 + a₂) / (1 + (1 / 3) * a₂) = (1 + 3 * a₂) / (3 + a₂) by field_simp,
    show (1 / 3 : ℝ) * (1 - a₂ ^ 2) / (1 - (1 / 3) * a₂) = (1 - a₂ ^ 2) / (3 - a₂) by field_simp,
    show (1 / 3 : ℝ) ^ 2 * (1 - a₂ ^ 2) ^ 2 / (1 - a₂ ^ 2 * (1 / 3) ^ 2) ^ 2 =
      9 * (1 - a₂ ^ 2) ^ 2 / (9 - a₂ ^ 2) ^ 2 by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring]
  calc _ = ((1 + 3 * a₂) / (3 + a₂)) ^ 2 + (1 - a₂ ^ 2) / (3 - a₂) +
          16 * (1 - a₂ ^ 2) ^ 2 / (9 - a₂ ^ 2) ^ 2 +
          81 * lam₂ * (1 - a₂ ^ 2) ^ 4 / (9 - a₂ ^ 2) ^ 4 := by field_simp; ring
    _ = 1 := theoremD_case1_eq_a₂

/-- Sharpness of `lam₂` in Theorem D (`P4-Aha_Maj_Sar-25-11-2025.tex:168, 548-550`). -/
theorem theoremD_sharp {lam : ℝ} (hlam : lam₂ < lam) :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, IsUnitDiscSelfMap f ∧ ‖z‖ = 1 / 3 ∧
      1 < ‖f z‖ ^ 2 + (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1)) +
        (16 / 9 : ℝ) * (discSubdiskArea f ‖z‖ / Real.pi) +
        lam * (discSubdiskArea f ‖z‖ / Real.pi) ^ 2 := by
  have ha := a₂_mem_Ioo
  refine ⟨bohrExtremal a₂, -(1 / 3 : ℂ),
    Complex.isUnitDiscSelfMap_bohrExtremal (by rw [abs_of_nonneg ha.1.le]; exact ha.2),
    by norm_num, by rw [show ‖-(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]; nlinarith
      [theoremD_eq_bohrExtremal, sq_pos_of_pos (area_bohrExtremal_one_third_pos ha)]⟩

/-- **Theorem B(b)** (`P4-Aha_Maj_Sar-25-11-2025.tex:137`): Liu–Shang–Xu squared function-value
Bohr inequality on `‖z‖ ≤ 1 / 3`. -/
theorem theoremB_part_b {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    ‖f z‖ ^ 2 + ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1 := by
  nlinarith [theoremD hf hz, lam₂_pos.le, sq_nonneg (discSubdiskArea f ‖z‖ / Real.pi),
    div_nonneg (Complex.discSubdiskArea_nonneg f ‖z‖) Real.pi_pos.le]

/-- Sharpness of radius `1 / 3` in Theorem B(b) (`P4-Aha_Maj_Sar-25-11-2025.tex:137`). -/
theorem theoremB_part_b_sharp {r : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, IsUnitDiscSelfMap f ∧ ‖z‖ = r ∧
      1 < ‖f z‖ ^ 2 + ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1) := by
  have hr0 : 0 < r := by linarith
  let g : ℝ → ℝ := fun a ↦ r / (1 - r * a) - (1 - r ^ 2) / (1 + r * a) ^ 2
  have hg1 : 0 < g 1 := by
    have ⟨_, _⟩ : 1 - r ≠ 0 ∧ 1 + r ≠ 0 := ⟨by linarith, by linarith⟩
    dsimp only [g]; rw [show r / (1 - r * 1) - (1 - r ^ 2) / (1 + r * 1) ^ 2 =
      (3 * r - 1) / ((1 - r) * (1 + r)) by field_simp; ring]
    exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  refine (exists_bohrExtremal_of_continuousAt_one (g := g)
    (by dsimp [g]; fun_prop (disch := nlinarith)) hg1
    fun a ha0 ha1 _ hga ↦ ?_).imp fun f ⟨hf, h⟩ ↦ ⟨-(r : ℂ), hf, by simp [hr0.le], h⟩
  rw [show ‖(-(r : ℂ))‖ = r by simp [hr0.le], bohrExtremal_neg_apply ha0.le hr0.le,
    Complex.tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha0.le, ha1⟩ hr0.le hr1]
  have ⟨h1, h2⟩ : 1 + r * a ≠ 0 ∧ 1 - r * a ≠ 0 := ⟨by positivity, by nlinarith⟩
  have hident : ((r + a) / (1 + r * a)) ^ 2 + r * (1 - a ^ 2) / (1 - r * a) - 1 =
      (1 - a ^ 2) * g a := by dsimp only [g]; field_simp; ring
  linarith [mul_pos (by nlinarith : 0 < 1 - a ^ 2) hga]

/-- **Theorem E** (`P4-Aha_Maj_Sar-25-11-2025.tex:171-176`): sharp area-weighted function-value
Bohr refinement on `‖z‖ ≤ r₀ = √5 - 2` with `p₀ = 2(√5 - 1)`. -/
theorem theoremE {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {z : ℂ} (hz : ‖z‖ ≤ r₀) :
    ‖f z‖ + (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1)) +
      p₀ * (discSubdiskArea f ‖z‖ / Real.pi) ≤ 1 := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hfz := (hf.norm_apply_le (mem_ball_zero_iff.mpr (hz.trans_lt r₀_lt_one))).trans
    (mobius_radius_mono (norm_nonneg (f 0)) hf.norm_apply_zero_le_one hr0 hz r₀_lt_one)
  have htail_mono := tailMajorant_mono hf.1 hr0 hz r₀_lt_one
  have hr₀_le : r₀ ≤ 1 / Real.sqrt 2 := (le_div_iff₀ (by positivity)).mpr <| by
    nlinarith [r₀_def, (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (5 : ℝ) < (5 / 2) ^ 2),
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
  have harea' := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
    (Complex.discSubdiskArea_mono hf.1 hz r₀_lt_one) Real.pi_pos.le).trans
    (hf.discSubdiskArea_div_pi_le_inv_sqrt_two r₀_pos.le hr₀_le)) p₀_pos.le
  have htail := hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_ite r₀_pos.le r₀_lt_one
  split_ifs at htail with hra
  · linarith [theoremE_case1_ineq (norm_nonneg (f 0)) hf.norm_apply_zero_le_one]
  · linarith [theoremE_case2_ineq (norm_nonneg (f 0)) (not_le.mp hra).le]

/-- **Theorem B(a)** (`P4-Aha_Maj_Sar-25-11-2025.tex:136`): Liu–Shang–Xu function-value Bohr
inequality on `‖z‖ ≤ r₀ = √5 - 2`. -/
theorem theoremB_part_a {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {z : ℂ} (hz : ‖z‖ ≤ r₀) :
    ‖f z‖ + ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1 := by
  nlinarith [theoremE hf hz, p₀_pos.le,
    div_nonneg (Complex.discSubdiskArea_nonneg f ‖z‖) Real.pi_pos.le]

/-- Sharpness of radius `r₀ = √5 - 2` in Theorem E (`P4-Aha_Maj_Sar-25-11-2025.tex:176`). -/
theorem theoremE_sharp_radius {r : ℝ} (hr0 : r₀ < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, IsUnitDiscSelfMap f ∧ ‖z‖ = r ∧
      1 < ‖f z‖ + (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1)) +
        p₀ * (discSubdiskArea f ‖z‖ / Real.pi) := by
  obtain ⟨f, z, hf, hzr, hlt⟩ := theoremB_part_a_sharp hr0 hr1
  exact ⟨f, z, hf, hzr, by
    linarith [mul_nonneg p₀_pos.le
      (div_nonneg (Complex.discSubdiskArea_nonneg f ‖z‖) Real.pi_pos.le)]⟩

/-- Sharpness of coefficient `p₀ = 2(√5 - 1)` in Theorem E (`L176, L590-598`). -/
theorem theoremE_sharp_coeff {p : ℝ} (hp : p₀ < p) :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, IsUnitDiscSelfMap f ∧ ‖z‖ = r₀ ∧
      1 < ‖f z‖ + (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1)) +
        p * (discSubdiskArea f ‖z‖ / Real.pi) := by
  let g : ℝ → ℝ := fun a ↦
    (1 - a) * (7 * (-9 + 4 * Real.sqrt 5) + 4 * (-47 + 21 * Real.sqrt 5) * a +
      (-161 + 72 * Real.sqrt 5) * a ^ 2) + (p - p₀) * r₀ ^ 2 * (1 + a) ^ 2
  have hg1 : 0 < g 1 := by dsimp only [g]; have : 0 < r₀ ^ 2 := sq_pos_of_pos r₀_pos; nlinarith
  refine (exists_bohrExtremal_of_continuousAt_one (g := g) (by dsimp [g]; fun_prop) hg1
    fun a ha0 ha1 ha_abs hga ↦ ?_).imp fun f ⟨hf, h⟩ ↦ ⟨-(r₀ : ℂ), hf, by simp [r₀_pos.le], h⟩
  rw [show ‖(-(r₀ : ℂ))‖ = r₀ by simp [r₀_pos.le], bohrExtremal_neg_apply ha0.le r₀_pos.le,
    Complex.tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha0.le, ha1⟩
      r₀_pos.le r₀_lt_one,
    Complex.discSubdiskArea_bohrExtremal_div_pi ha_abs r₀_pos.le r₀_lt_one]
  have ⟨ha2, hr2⟩ : a ^ 2 < 1 ∧ r₀ ^ 2 < 1 := ⟨by nlinarith, by nlinarith [r₀_pos, r₀_lt_one]⟩
  have hden : 0 < 1 - a ^ 2 * r₀ ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg r₀]
  linarith [theoremE_case1_ident ha0.le ha1.le p,
    mul_pos (by positivity : 0 < (1 - a) ^ 2 / (1 - a ^ 2 * r₀ ^ 2) ^ 2) hga]

end Papers.arxiv_2512_06419
