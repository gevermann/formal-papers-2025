module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R.S. Khasyanov, "Area functional and
   majorant series estimates in the class of bounded functions in the disk", arXiv:2503.16313,
   https://arxiv.org/abs/2503.16313, DOI: https://doi.org/10.1016/j.jmaa.2024.129049. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16313.HadamardMajorization

/-!
# Section 4A Errata Disproofs (`arXiv:2503.16313`)

Formalizes the five Section 4A source-errata disproof theorems for
`main.tex` (`arXiv:2503.16313v1`):

1. `not_bohrBombieriInitUnnorm_theorem_d`: Definition 4 (`main.tex:576-585`) omits normalization
   by `‖T₁ f‖_∞`, falsifying literal unnormalized Theorem D (`\label{thB}`, `main.tex:620-623`)
   at `m = 0, l = 0, r = 1 / 2, a = 1` via `f(z) = (4 / 3) * discMoebius (-3 / 4) z`.
2. `not_bohrBombieriInitUnnorm_main_theorem`: Definition 4's missing normalization likewise
   falsifies literal unnormalized Theorem 3 (`\label{mainth}`, `main.tex:632-651`) at
   `m = 0, l = 0, s = 2, r = 1 / 2, a = 1`.
3. `not_weightedCoeffSq_lemma_one_missing_base`: Lemma 1 (`\label{cond}`, `main.tex:656-664`) omits
   the base factor `c (m + 1)` on the lower bound of `\eqref{cond}`; refuted at `m = 0, s = 3`,
   `x = 19 / 20`, `a = 9 / 16` with `c = [1, 1000, 10, c₃, c₃, ...]` and rational extremal
   `f(z) = (16 z^2 + 20 z + 9) / (9 z^2 + 20 z + 16)`.
4. `not_weightedCoeffSq_lemma_one_of_s_eq_two`: Lemma 1 (`main.tex:663`) claims that condition
   `\eqref{cond}` is unnecessary when `s = 2` and `c (m + 1) = 1`; refuted at `m = 0, s = 2`,
   `x = 1 / √2`, `c = [1, 1, 1 / 2, 1, 1, ...]`, `a = 1 / 2`, `f = discMoebius (-1 / 2)`.
5. `not_bohrBombieriInit_main_theorem_of_s_eq_two`: Theorem 3 (`main.tex:649`) likewise claims that
   condition `\eqref{cond0}` is unnecessary when `s = 2` and `c (m + 1) = 1`; refuted for the same
   `c = [1, 1, 1 / 2, 1, 1, ...]` at `m = 0, l = 0, s = 2, r = 1 / 4, a = 1 / 2`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2503_16313

/-! ### 1. Shared Analytic Helpers for Piecewise Rational Weights -/

section Helpers

private lemma differentiableOn_invOneSub_loc :
    DifferentiableOn ℂ (fun w : ℂ ↦ (1 - w)⁻¹) (Metric.ball (0 : ℂ) 1) :=
  ((differentiableOn_const 1).sub differentiableOn_id).inv fun _ hw heq ↦ by
    rw [mem_ball_zero_iff] at hw
    linarith [congrArg norm (sub_eq_zero.mp heq), norm_one (α := ℂ)]

private lemma taylorCoeffZero_invOneSub_loc (n : ℕ) :
    taylorCoeffZero (fun w : ℂ ↦ (1 - w)⁻¹) n = 1 :=
  taylorCoeffZero_eq_of_hasSum_on_ball (a := fun _ ↦ (1 : ℂ)) (fun _ hw ↦ by
    simpa only [one_mul] using hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hw)) n

private lemma hasSum_piecewise_series {c : ℕ → ℝ} (c₀ c₁ c₂ c₃ : ℝ)
    (hc_eq : ∀ n, c n = if n = 0 then c₀ else if n = 1 then c₁ else if n = 2 then c₂ else c₃)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n)
      ((c₀ : ℂ) + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 * (1 - z)⁻¹) := by
  have hgeom := (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)).mul_left
    ((c₃ : ℂ) * z ^ 3)
  rw [← hasSum_nat_add_iff' 3]
  have hpart : ∑ n ∈ Finset.range 3, (c n : ℂ) * z ^ n =
      (c₀ : ℂ) + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hc_eq, Nat.zero_ne_add_one, ite_true, ite_false, pow_zero, pow_one, mul_one,
      show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
  rw [hpart, show (c₀ : ℂ) + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 * (1 - z)⁻¹ -
      ((c₀ : ℂ) + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2) = (c₃ : ℂ) * z ^ 3 * (1 - z)⁻¹ by ring]
  refine hgeom.congr_fun fun k ↦ ?_
  rw [hc_eq (k + 3), ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), pow_add z k 3]
  ring

private lemma differentiableOn_piecewise_series (c₀ c₁ c₂ c₃ : ℝ) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ (c₀ : ℂ) + (c₁ : ℂ) * w + (c₂ : ℂ) * w ^ 2 +
        (c₃ : ℂ) * w ^ 3 * (1 - w)⁻¹) (Metric.ball (0 : ℂ) 1) := by
  refine (((differentiableOn_const _).add ((differentiableOn_const _).mul
    differentiableOn_id)).add ((differentiableOn_const _).mul
      (differentiableOn_id.pow 2))).add ?_
  exact ((differentiableOn_const _).mul (differentiableOn_id.pow 3)).mul
    differentiableOn_invOneSub_loc

private lemma piecewise_series_re {c₀ c₁ c₂ c₃ u : ℝ} :
    ((c₀ : ℂ) + (c₁ : ℂ) * (u : ℂ) + (c₂ : ℂ) * (u : ℂ) ^ 2 +
        (c₃ : ℂ) * (u : ℂ) ^ 3 * (1 - (u : ℂ))⁻¹).re =
      c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 * (1 - u)⁻¹ := by
  have heq : (c₀ : ℂ) + (c₁ : ℂ) * (u : ℂ) + (c₂ : ℂ) * (u : ℂ) ^ 2 +
      (c₃ : ℂ) * (u : ℂ) ^ 3 * (1 - (u : ℂ))⁻¹ =
      ((c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 * (1 - u)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [heq, ofReal_re]

private lemma piecewise_ratioInf_bounds {c : ℕ → ℝ} {c₀ c₁ c₂ c₃ : ℝ}
    (hc_eq : ∀ n, c n = if n = 0 then c₀ else if n = 1 then c₁ else if n = 2 then c₂ else c₃)
    (hc_pos : ∀ n, 0 < c n) (ht2 : c₂ / c₃ ≤ 1) :
    weightRatioInf c 2 = c₂ / c₃ := by
  have hle : weightRatioInf c 2 ≤ c₂ / c₃ := by
    have hw := weightRatioInf_le (c := c) (k := 2) (n := 2) le_rfl fun m _ ↦
      div_nonneg (hc_pos m).le (hc_pos (m + 1)).le
    rw [hc_eq 2, hc_eq 3] at hw; norm_num at hw; exact hw
  have hge : c₂ / c₃ ≤ weightRatioInf c 2 := le_weightRatioInf fun n hn ↦ by
    rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
    · rw [hc_eq 2, hc_eq 3]; norm_num
    · rw [hc_eq n, hc_eq (n + 1), ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), div_self (by
          have hp := hc_pos 3; rw [hc_eq 3] at hp; norm_num at hp; exact hp.ne')]
      exact ht2
  exact le_antisymm hle hge

private lemma norm_taylorCoeffZero_unit_le_one {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1) (n : ℕ) :
    ‖taylorCoeffZero g n‖ ≤ 1 := by
  rcases n with _ | k
  · rw [taylorCoeffZero_zero]; exact hle 0 (mem_ball_self one_pos)
  · have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
      fun z hz ↦ mem_closedBall_zero_iff.mpr (hle z hz)
    exact (norm_taylorCoeffZero_le_one_sub_norm_sq (n := k + 1) hg hmaps (Nat.succ_pos k)).trans
      (sub_le_self 1 (sq_nonneg _))

end Helpers

/-! ### 2. Definition 4 Missing Normalization: Unnormalized Theorem D and Theorem 3 -/

section UnnormalizedDisproofs

private lemma unnormWitness_data :
    ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc 0 1 f ∧
      BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)) ∧ discSupNorm f = 4 / 3 ∧
      ‖taylorCoeffZero f 0‖ = 1 ∧
      (∀ n : ℕ, 1 ≤ n → ‖taylorCoeffZero f n‖ = (7 / 12 : ℝ) * (3 / 4 : ℝ) ^ (n - 1)) := by
  obtain ⟨g, hg, hbdd_g, hsup_g, hg0, hgn⟩ :=
    exists_isAnalyticOrderOnDisc_extremal_moebius 0 ⟨by norm_num, (by norm_num : (3 / 4 : ℝ) < 1)⟩
  let f : ℂ → ℂ := fun z ↦ (4 / 3 : ℂ) * g z
  have h43 : ‖(4 / 3 : ℂ)‖ = 4 / 3 := by
    rw [show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg (by norm_num)]
  refine ⟨f, hg.const_mul _, ?_, ?_, ?_, fun n hn ↦ ?_⟩
  · refine bddAbove_norm_image_ball_of_forall_norm_le (M := 4 / 3) fun z hz ↦ ?_
    dsimp only [f]; rw [norm_mul, h43]
    exact mul_le_of_le_one_right (by norm_num) ((norm_le_discSupNorm hbdd_g hz).trans hsup_g.le)
  · dsimp only [f]; rw [discSupNorm_const_mul, h43, hsup_g, mul_one]
  · dsimp only [f]; rw [taylorCoeffZero_const_mul, norm_mul, h43, hg0]
    norm_num [norm_real]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    dsimp only [f]; rw [taylorCoeffZero_const_mul, norm_mul, h43]
    have hgk := hgn k; rw [Nat.add_zero] at hgk; rw [hgk]; norm_num; ring

private lemma unnorm_le_bohrBombieriInitUnnorm {h : ℂ → ℂ} {c : ℕ → ℝ} {B : ℝ}
    (hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hc_nn : ∀ n, 0 ≤ c n) (hc_bdd : ∀ n, c n ≤ B)
    (hc_eq : ∀ n, taylorCoeffZero h n = (c n : ℂ)) {f : ℂ → ℂ} (hf : IsAnalyticOrderOnDisc 0 1 f)
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) (hsup : discSupNorm f = 4 / 3)
    (hf0 : ‖taylorCoeffZero f 0‖ = 1) :
    ‖hadamardShiftOp h 0 0 (majorantFun f) ((1 / 2 : ℝ) : ℂ)‖ / (4 / 3 : ℝ) ≤
      bohrBombieriInitUnnorm id (hadamardShiftOp h 0 0) 0 1 (1 / 2) 1 := by
  have hB_nn : 0 ≤ B := (hc_nn 0).trans (hc_bdd 0)
  have hpos : 0 < discSupNorm (id f) := by change 0 < discSupNorm f; linarith
  rw [bohrBombieriInitUnnorm_def]
  refine le_csSup ⟨2 * B, ?_⟩ ⟨f, hf, hbdd, hpos, hf0, by simp [id_eq, hsup]⟩
  rintro _ ⟨g, hg, hbdd_g, hg_pos, _, rfl⟩
  dsimp only [id_eq] at hbdd_g hg_pos ⊢
  rw [norm_hadamardShiftOp_majorantFun_ofReal_eq (m := 0) (l := 0) le_rfl one_pos one_pos
    hh_diff (fun n _ ↦ hc_nn n) (fun n _ ↦ hc_eq n) hg (by norm_num) (by norm_num)]
  have hle_g : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(discSupNorm g : ℂ)⁻¹ * g z‖ ≤ 1 := fun z hz ↦ by
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hg_pos.le, inv_mul_le_iff₀ hg_pos,
      mul_one]
    exact norm_le_discSupNorm hbdd_g hz
  have hcoeff_le : ∀ n : ℕ, ‖taylorCoeffZero g n‖ / discSupNorm g ≤ 1 := fun n ↦ by
    rw [div_le_one hg_pos]
    have hc1 := norm_taylorCoeffZero_unit_le_one (hg.differentiableOn.const_mul _) hle_g n
    simpa [taylorCoeffZero_const_mul, norm_mul, norm_inv, norm_real,
      Real.norm_of_nonneg hg_pos.le, inv_mul_le_iff₀ hg_pos] using hc1
  have hgeom :=
    (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left B
  have hgeom_eq : B * (1 - (1 / 2 : ℝ))⁻¹ = 2 * B := by
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num, mul_comm]
  rw [hgeom_eq] at hgeom
  have hdiv_sum : (∑' n : ℕ, c (n + 0) * ‖taylorCoeffZero g (n + 0)‖ *
        (1 / 2 : ℝ) ^ (((n : ℤ) + ((0 : ℕ) : ℤ) + 0).toNat)) / discSupNorm g =
      ∑' n : ℕ, c n * (‖taylorCoeffZero g n‖ / discSupNorm g) * (1 / 2 : ℝ) ^ n := by
    rw [div_eq_inv_mul, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [Nat.add_zero, show ((n : ℤ) + ((0 : ℕ) : ℤ) + 0).toNat = n by omega]
    ring
  rw [hdiv_sum]
  have hle_term : ∀ n : ℕ,
      c n * (‖taylorCoeffZero g n‖ / discSupNorm g) * (1 / 2 : ℝ) ^ n ≤ B * (1 / 2 : ℝ) ^ n :=
    fun n ↦ (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hc_nn n) (hcoeff_le n))
      (by positivity)).trans (mul_le_mul_of_nonneg_right (hc_bdd n) (by positivity))
  have hs : Summable (fun n : ℕ ↦
      c n * (‖taylorCoeffZero g n‖ / discSupNorm g) * (1 / 2 : ℝ) ^ n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (mul_nonneg (hc_nn n)
      (div_nonneg (norm_nonneg _) hg_pos.le)) (by positivity)) hle_term hgeom.summable
  exact (hs.tsum_le_tsum hle_term hgeom.summable).trans_eq hgeom.tsum_eq

/-- **Definition 4 erratum disproof (Theorem D):** without normalizing `|a_m| = a * ‖T₁ f‖_∞`,
literal Theorem D (`\label{thB}`, `main.tex:620-623`) fails at `m = 0, l = 0, r = 1 / 2, a = 1`
for `h(w) = (1 - w)⁻¹` (`c n = 1`) via `f(z) = (4 / 3) * discMoebius (-3 / 4) z`. -/
theorem not_bohrBombieriInitUnnorm_theorem_d :
    ¬ ∀ (m : ℕ) (l : ℤ) (s : ℝ) (h : ℂ → ℂ) (c : ℕ → ℝ) (r a : ℝ),
      0 ≤ (m : ℤ) + l → 0 < s → IsAnalyticOrderOnDisc m s h →
      (∀ n, m ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ)) →
      0 ≤ r → r < a → r < s → r / a ≤ weightRatioInf c (m + 1) →
      bohrBombieriInitUnnorm id (hadamardShiftOp h m l) m 1 r a =
        r ^ ((m : ℤ) + l).toNat * c m * a +
          (1 / a - a) * a ^ (-(m : ℤ)) * r ^ l *
            ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m) := by
  intro hall
  let h : ℂ → ℂ := fun w ↦ (1 - w)⁻¹
  let c : ℕ → ℝ := fun _ ↦ 1
  have hinf : weightRatioInf c 1 = 1 := by
    rw [weightRatioInf_def, show ((fun _ : ℕ ↦ (1 : ℝ) / (1 : ℝ)) '' Set.Ici 1) = {(1 : ℝ)} by
      ext y; simp, csInf_singleton]
  have heq := hall 0 0 1 h c (1 / 2) 1 le_rfl one_pos
    (isAnalyticOrderOnDisc_zero.mpr differentiableOn_invOneSub_loc)
    (fun n _ ↦ ⟨one_pos, taylorCoeffZero_invOneSub_loc n⟩) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hinf]; norm_num)
  obtain ⟨f, hf, hbdd, hsup, hf0, hfn⟩ := unnormWitness_data
  have hle := unnorm_le_bohrBombieriInitUnnorm differentiableOn_invOneSub_loc (fun _ ↦ zero_le_one)
    (fun _ ↦ le_rfl) taylorCoeffZero_invOneSub_loc hf hbdd hsup hf0
  rw [heq] at hle
  have hnorm : ‖hadamardShiftOp h 0 0 (majorantFun f) ((1 / 2 : ℝ) : ℂ)‖ = 22 / 15 := by
    rw [norm_hadamardShiftOp_majorantFun_ofReal_eq (m := 0) (l := 0) le_rfl one_pos one_pos
      differentiableOn_invOneSub_loc (fun _ _ ↦ zero_le_one)
      (fun n _ ↦ taylorCoeffZero_invOneSub_loc n) hf (by norm_num) (by norm_num)]
    have hgeom : HasSum (fun k : ℕ ↦ ((7 / 12 : ℝ) * (1 / 2)) * (3 / 8 : ℝ) ^ k) (7 / 15) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 8 : ℝ) < 1)).mul_left
        ((7 / 12 : ℝ) * (1 / 2))
      rwa [show ((7 / 12 : ℝ) * (1 / 2)) * (1 - (3 / 8 : ℝ))⁻¹ = 7 / 15 by norm_num] at hg
    have hsub : HasSum (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * (1 / 2 : ℝ) ^ n) (22 / 15) := by
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero, mul_one, hf0,
        show (22 / 15 : ℝ) - 1 = 7 / 15 by norm_num]
      refine hgeom.congr_fun fun k ↦ ?_
      rw [hfn (k + 1) (by omega), Nat.add_sub_cancel, pow_succ, show (3 / 8 : ℝ) = (3 / 4) * (1 / 2)
        by norm_num, mul_pow]; ring
    exact (hsub.congr_fun fun n ↦ by simp).tsum_eq
  rw [hnorm] at hle
  simp only [Nat.cast_zero, add_zero, Int.toNat_zero, pow_zero, one_mul, mul_one,
    div_self one_ne_zero, sub_self, zero_mul] at hle
  norm_num [c] at hle

/-- **Definition 4 erratum disproof (Theorem 3):** without normalizing `|a_m| = a * ‖T₁ f‖_∞`,
literal Theorem 3 (`\label{mainth}`, `main.tex:632-651`) also fails at
`m = 0, l = 0, s = 2, r = 1 / 2, a = 1` with `c = [1, 1, 2, 4, 4, ...]`. -/
theorem not_bohrBombieriInitUnnorm_main_theorem :
    ¬ ∀ (m s : ℕ) (l : ℤ) (t : ℝ) (h : ℂ → ℂ) (c : ℕ → ℝ) (r a : ℝ),
      2 ≤ s → 0 ≤ (m : ℤ) + l → 0 < t → IsAnalyticOrderOnDisc m t h →
      0 ≤ c m → taylorCoeffZero h m = (c m : ℂ) →
      (∀ n, m + 1 ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ)) →
      0 ≤ r → r < a → r < t →
      (∀ n, 1 ≤ n → n < s → c (m + 1) * (r / a) ≤ c (n + m) * (r / a) ^ n ∧
        c (n + m) * (r / a) ^ n ≤ c (m + s) * (r / a) ^ s) →
      r / a ∈ Set.Icc (weightRatioInf c (s + m - 1)) (weightRatioInf c (s + m)) →
      bohrBombieriInitUnnorm id (hadamardShiftOp h m l) m 1 r a -
          r ^ ((m : ℤ) + l).toNat * c m * a ≤
        Real.sqrt ((c (m + s) / c (m + 1)) * (r / a) ^ (s - 1)) *
          ((1 / a - a) * a ^ (-(m : ℤ)) * r ^ l *
            ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m)) := by
  intro hall
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else if n = 2 then 2 else 4
  let h : ℂ → ℂ := fun w ↦ (1 : ℂ) + (1 : ℂ) * w + (2 : ℂ) * w ^ 2 + (4 : ℂ) * w ^ 3 * (1 - w)⁻¹
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_piecewise_series 1 1 2 4
  have hc_eq : ∀ n : ℕ, taylorCoeffZero h n = (c n : ℂ) := fun n ↦
    taylorCoeffZero_eq_of_hasSum_on_ball (fun w hw ↦ by
      simpa only [h, ofReal_one, ofReal_ofNat] using
        hasSum_piecewise_series 1 1 2 4 (fun _ ↦ rfl) hw) n
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by dsimp only [c]; split_ifs <;> norm_num
  have hc_bdd : ∀ n, c n ≤ 4 := fun n ↦ by dsimp only [c]; split_ifs <;> norm_num
  have hinf1 : weightRatioInf c 1 ≤ 1 / 2 := by
    have hle := weightRatioInf_le (c := c) (k := 1) (n := 1) le_rfl fun m _ ↦
      div_nonneg (hc_pos m).le (hc_pos (m + 1)).le
    dsimp only [c] at hle; norm_num at hle; exact hle
  have hinf2 : weightRatioInf c 2 = 1 / 2 :=
    (piecewise_ratioInf_bounds (c := c) (fun _ ↦ rfl) hc_pos
      (by norm_num : (2 : ℝ) / 4 ≤ 1)).trans (by norm_num)
  have hcond : ∀ n, 1 ≤ n → n < 2 →
      c 1 * ((1 / 2 : ℝ) / 1) ≤ c (n + 0) * ((1 / 2 : ℝ) / 1) ^ n ∧
        c (n + 0) * ((1 / 2 : ℝ) / 1) ^ n ≤ c (0 + 2) * ((1 / 2 : ℝ) / 1) ^ 2 := fun n hn1 hn2 ↦ by
    obtain rfl : n = 1 := by omega
    dsimp only [c]; norm_num
  have hmain := hall 0 2 0 1 h c (1 / 2) 1 le_rfl le_rfl one_pos
    (isAnalyticOrderOnDisc_zero.mpr hh_diff) (hc_pos 0).le (hc_eq 0)
    (fun n _ ↦ ⟨hc_pos n, hc_eq n⟩) (by norm_num) (by norm_num) (by norm_num) hcond
    ⟨by simpa using hinf1, by rw [hinf2]; norm_num⟩
  obtain ⟨f, hf, hbdd, hsup, hf0, hfn⟩ := unnormWitness_data
  have hle := unnorm_le_bohrBombieriInitUnnorm hh_diff (fun n ↦ (hc_pos n).le) hc_bdd hc_eq
    hf hbdd hsup hf0
  have hnorm : ‖hadamardShiftOp h 0 0 (majorantFun f) ((1 / 2 : ℝ) : ℂ)‖ = 851 / 480 := by
    rw [norm_hadamardShiftOp_majorantFun_ofReal_eq (m := 0) (l := 0) le_rfl one_pos one_pos
      hh_diff (fun n _ ↦ (hc_pos n).le) (fun n _ ↦ hc_eq n) hf (by norm_num) (by norm_num)]
    have hgeom : HasSum (fun k : ℕ ↦ ((4 : ℝ) * (7 / 12) * (3 / 4) ^ 2 * (1 / 2) ^ 3) *
        (3 / 8 : ℝ) ^ k) (21 / 80) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 8 : ℝ) < 1)).mul_left
        ((4 : ℝ) * (7 / 12) * (3 / 4) ^ 2 * (1 / 2) ^ 3)
      rwa [show ((4 : ℝ) * (7 / 12) * (3 / 4) ^ 2 * (1 / 2) ^ 3) * (1 - (3 / 8 : ℝ))⁻¹ =
        21 / 80 by norm_num] at hg
    have hsub : HasSum (fun n : ℕ ↦ c n * ‖taylorCoeffZero f n‖ * (1 / 2 : ℝ) ^ n) (851 / 480) := by
      rw [← hasSum_nat_add_iff' 3, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hf0, hfn 1 (by omega), hfn 2 (by omega)]
      have h012 : c 0 * 1 * (1 / 2 : ℝ) ^ 0 +
          c 1 * ((7 / 12 : ℝ) * (3 / 4 : ℝ) ^ (1 - 1)) * (1 / 2 : ℝ) ^ 1 +
          c 2 * ((7 / 12 : ℝ) * (3 / 4 : ℝ) ^ (2 - 1)) * (1 / 2 : ℝ) ^ 2 = 851 / 480 - 21 / 80 := by
        dsimp only [c]; norm_num
      rw [h012, sub_sub_cancel]
      refine hgeom.congr_fun fun k ↦ ?_
      rw [show c (k + 3) = 4 by
        dsimp only [c]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega)],
        hfn (k + 3) (by omega), show k + 3 - 1 = k + 2 by omega,
        pow_add (3 / 4 : ℝ) k 2, pow_add (1 / 2 : ℝ) k 3,
        show (3 / 8 : ℝ) = (3 / 4) * (1 / 2) by norm_num, mul_pow]
      ring
    exact (hsub.congr_fun fun n ↦ by simp only [Int.ofNat_zero, add_zero,
      Int.toNat_natCast]).tsum_eq
  simp only [Nat.cast_zero, add_zero, Int.toNat_zero, pow_zero, one_mul, mul_one,
    neg_zero, zpow_zero, div_self one_ne_zero, sub_self, zero_mul, mul_zero] at hmain
  have hc0 : c 0 = 1 := rfl
  rw [hnorm] at hle
  rw [hc0] at hmain
  linarith

end UnnormalizedDisproofs

/-! ### 3. Lemma 1 Missing Base `c (m + 1)` and `s = 2, c_{m+1} = 1` Exemptions -/

section Lemma1AndTheorem3Disproofs

private lemma taylorCoeffZero_quadratic_poly (p₀ p₁ p₂ : ℂ) (k : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ p₂ * z ^ 2 + p₁ * z + p₀) k =
      if k = 0 then p₀ else if k = 1 then p₁ else if k = 2 then p₂ else 0 := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun m ↦ if m = 0 then p₀ else if m = 1 then p₁ else if m = 2 then p₂ else 0)
    (fun z _ ↦ ?_) k
  rw [← hasSum_nat_add_iff' 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ite_true, ite_false, pow_zero, pow_one, mul_one,
    show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
  have h0 : (fun m : ℕ ↦ (if m + 3 = 0 then p₀ else if m + 3 = 1 then p₁
      else if m + 3 = 2 then p₂ else 0) * z ^ (m + 3)) = fun _ ↦ 0 := funext fun m ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_mul]
  rw [h0, show p₂ * z ^ 2 + p₁ * z + p₀ - (p₀ + p₁ * z + p₂ * z ^ 2) = 0 by ring]
  exact hasSum_zero

/-- **Lemma 1 `\eqref{cond}` erratum disproof:** omitting `c (m + 1)` on the lower bound of
`\eqref{cond}` (`main.tex:656-664`) falsifies Lemma 1 at `m = 0, s = 3, x = 19 / 20, a = 9 / 16`
for `c = [1, 1000, 10, c₃, c₃, ...]` (`c₃ = 1000 / x ^ 4`) via
`f(z) = (16 z ^ 2 + 20 z + 9) / (9 z ^ 2 + 20 z + 16)`. -/
theorem not_weightedCoeffSq_lemma_one_missing_base :
    ¬ ∀ (m s : ℕ) (t : ℝ) (h : ℂ → ℂ) (c : ℕ → ℝ) (x a : ℝ),
      2 ≤ s → 0 < t → IsAnalyticOrderOnDisc m t h → taylorCoeffZero h m = (c m : ℂ) →
      (∀ n, m + 1 ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ)) →
      0 ≤ x → x < 1 → 0 < a → (a * x) ^ 2 < t →
      x ^ 2 ∈ Set.Icc (weightRatioInf c (s + m - 1)) (weightRatioInf c (s + m)) →
      (∀ n, 1 ≤ n → n < s → x ^ 2 ≤ c (n + m) * x ^ (2 * n) ∧
        c (n + m) * x ^ (2 * n) ≤ c (m + s) * x ^ (2 * s)) →
      ∀ f : ℂ → ℂ, IsAnalyticOrderOnDisc m 1 f →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) → ‖taylorCoeffZero f m‖ = a →
        (∑' k : ℕ, c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 *
            x ^ (2 * (k + m + 1))) ≤
          (c (m + s) / c (m + 1)) * x ^ (2 * (s - 1)) * (1 / a - a) ^ 2 * a ^ (-(2 * (m : ℤ))) *
            ((h (((a * x) ^ 2 : ℝ) : ℂ)).re - c m * (a * x) ^ (2 * m)) := by
  intro hall
  let x : ℝ := 19 / 20
  let a : ℝ := 9 / 16
  let c₃ : ℝ := 1000 / x ^ 4
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 1000 else if n = 2 then 10 else c₃
  let h : ℂ → ℂ := fun w ↦ (1 : ℂ) + (1000 : ℂ) * w + (10 : ℂ) * w ^ 2 +
    (c₃ : ℂ) * w ^ 3 * (1 - w)⁻¹
  have hc₃_pos : 0 < c₃ := by dsimp only [c₃, x]; norm_num
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by dsimp only [c]; split_ifs <;> linarith
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_piecewise_series 1 1000 10 c₃
  have hc_eq : ∀ n : ℕ, taylorCoeffZero h n = (c n : ℂ) := fun n ↦
    taylorCoeffZero_eq_of_hasSum_on_ball (fun w hw ↦ by
      simpa only [h, ofReal_one, ofReal_ofNat] using
        hasSum_piecewise_series 1 1000 10 c₃ (fun _ ↦ rfl) hw) n
  have hinf2 : weightRatioInf c 2 ≤ x ^ 2 := by
    have hle := weightRatioInf_le (c := c) (k := 2) (n := 2) le_rfl fun m _ ↦
      div_nonneg (hc_pos m).le (hc_pos (m + 1)).le
    dsimp only [c, c₃, x] at hle ⊢; norm_num at hle ⊢; linarith
  have hinf3 : x ^ 2 ≤ weightRatioInf c 3 := le_weightRatioInf fun n hn ↦ by
    dsimp only [c, x]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), div_self hc₃_pos.ne']
    norm_num
  have hcond : ∀ n, 1 ≤ n → n < 3 → x ^ 2 ≤ c (n + 0) * x ^ (2 * n) ∧
      c (n + 0) * x ^ (2 * n) ≤ c (0 + 3) * x ^ (2 * 3) := fun n hn1 hn3 ↦ by
    dsimp only [c, c₃, x]; rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> norm_num
  let w : ℂ → ℂ := fun z ↦ z * discMoebius (-4 / 5 : ℂ) z
  let f : ℂ → ℂ := fun z ↦ discMoebius (-9 / 16 : ℂ) (w z)
  have h45 : ‖(-4 / 5 : ℂ)‖ < 1 := by
    rw [show (-4 / 5 : ℂ) = ((-4 / 5 : ℝ) : ℂ) by push_cast; rfl, norm_real]; norm_num
  have h916 : ‖(-9 / 16 : ℂ)‖ < 1 := by
    rw [show (-9 / 16 : ℂ) = ((-9 / 16 : ℝ) : ℂ) by push_cast; rfl, norm_real]; norm_num
  have hw_maps : Set.MapsTo w (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hm1 : ‖discMoebius (-4 / 5 : ℂ) z‖ < 1 :=
      mem_ball_zero_iff.mp (mapsTo_discMoebius_ball h45 hz)
    rw [mem_ball_zero_iff]; dsimp only [w]; rw [norm_mul]
    nlinarith [norm_nonneg z, norm_nonneg (discMoebius (-4 / 5 : ℂ) z)]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_discMoebius h916).comp
      (differentiableOn_id.mul (differentiableOn_discMoebius h45)) hw_maps
  have hf_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦
    (mem_ball_zero_iff.mp (mapsTo_discMoebius_ball h916 (hw_maps hz))).le
  have hf0 : ‖taylorCoeffZero f 0‖ = a := by
    rw [taylorCoeffZero_zero]; dsimp only [f, w, a]
    simp only [zero_mul, discMoebius_zero_right]
    rw [show -((-9 : ℂ) / 16) = ((9 / 16 : ℝ) : ℂ) by push_cast; ring, norm_real]; norm_num
  have hbound := hall 0 3 1 h c x a (by omega) one_pos (isAnalyticOrderOnDisc_zero.mpr hh_diff)
    (hc_eq 0) (fun n _ ↦ ⟨hc_pos n, hc_eq n⟩) (by norm_num [x]) (by norm_num [x])
    (by norm_num [a]) (by norm_num [a, x]) ⟨by simpa using hinf2, by simpa using hinf3⟩
    hcond f (isAnalyticOrderOnDisc_zero.mpr hf_diff) hf_le hf0
  have hf_rat : Set.EqOn (fun z : ℂ ↦ (9 * z ^ 2 + 20 * z + 16) * f z)
      (fun z : ℂ ↦ 16 * z ^ 2 + 20 * z + 9) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hden1 : 1 + (4 / 5 : ℂ) * z ≠ 0 := fun heq ↦ by
      have h1 : ‖(4 / 5 : ℂ) * z‖ = 1 := by
        rw [show (4 / 5 : ℂ) * z = -1 + (1 + 4 / 5 * z) by ring, heq, add_zero, norm_neg, norm_one]
      rw [norm_mul, show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by push_cast; rfl, norm_real] at h1
      norm_num at h1; linarith
    have hm1 : ‖discMoebius (-4 / 5 : ℂ) z‖ < 1 :=
      mem_ball_zero_iff.mp (mapsTo_discMoebius_ball h45 hz)
    have hw1 : ‖z * discMoebius (-4 / 5 : ℂ) z‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg (discMoebius (-4 / 5 : ℂ) z)]
    have h45c : (-4 / 5 : ℂ) = -((4 / 5 : ℝ) : ℂ) := by push_cast; ring
    have h916c : (-9 / 16 : ℂ) = -((9 / 16 : ℝ) : ℂ) := by push_cast; ring
    have hden2 : 1 + (9 / 16 : ℂ) * (z * ((z + 4 / 5) / (1 + 4 / 5 * z))) ≠ 0 := fun heq ↦ by
      have h1 : ‖(9 / 16 : ℂ) * (z * discMoebius (-4 / 5 : ℂ) z)‖ = 1 := by
        have heq' : 1 + (9 / 16 : ℂ) * (z * discMoebius (-4 / 5 : ℂ) z) = 0 := by
          rw [h45c, discMoebius_neg_ofReal]
          simpa only [ofReal_div, ofReal_ofNat] using heq
        rw [show (9 / 16 : ℂ) * (z * discMoebius (-4 / 5 : ℂ) z) =
          -1 + (1 + (9 / 16 : ℂ) * (z * discMoebius (-4 / 5 : ℂ) z)) by ring, heq', add_zero,
          norm_neg, norm_one]
      rw [norm_mul, show (9 / 16 : ℂ) = ((9 / 16 : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_of_nonneg (by norm_num)] at h1
      linarith
    have h54 : (5 : ℂ) + 4 * z ≠ 0 := fun e ↦ hden1 (by linear_combination e / 5)
    have hw_clear : (5 + 4 * z) * w z = 5 * z ^ 2 + 4 * z := by
      dsimp only [w]
      rw [h45c, discMoebius_neg_ofReal]
      simp only [ofReal_div, ofReal_ofNat]
      field_simp [hden1]
    have hden2' : (1 : ℂ) + (9 : ℂ) / 16 * w z ≠ 0 := by
      dsimp only [w]
      rw [h45c, discMoebius_neg_ofReal]
      simpa only [ofReal_div, ofReal_ofNat] using hden2
    have hD_clear :
        16 * (5 + 4 * z) * (1 + (9 : ℂ) / 16 * w z) = 5 * (9 * z ^ 2 + 20 * z + 16) := by
      calc 16 * (5 + 4 * z) * (1 + (9 : ℂ) / 16 * w z)
          = 16 * (5 + 4 * z) + 9 * ((5 + 4 * z) * w z) := by ring
        _ = 16 * (5 + 4 * z) + 9 * (5 * z ^ 2 + 4 * z) := by rw [hw_clear]
        _ = 5 * (9 * z ^ 2 + 20 * z + 16) := by ring
    have hN_clear : 16 * (5 + 4 * z) * (w z + (9 : ℂ) / 16) = 5 * (16 * z ^ 2 + 20 * z + 9) := by
      calc 16 * (5 + 4 * z) * (w z + (9 : ℂ) / 16)
          = 16 * ((5 + 4 * z) * w z) + 9 * (5 + 4 * z) := by ring
        _ = 16 * (5 * z ^ 2 + 4 * z) + 9 * (5 + 4 * z) := by rw [hw_clear]
        _ = 5 * (16 * z ^ 2 + 20 * z + 9) := by ring
    dsimp only [f]
    rw [h916c, discMoebius_neg_ofReal]
    simp only [ofReal_div, ofReal_ofNat]
    rw [mul_div_assoc', div_eq_iff hden2']
    apply mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0)
    calc (5 : ℂ) * ((9 * z ^ 2 + 20 * z + 16) * (w z + 9 / 16))
        = 5 * (9 * z ^ 2 + 20 * z + 16) * (w z + 9 / 16) := by ring
      _ = 16 * (5 + 4 * z) * (1 + (9 : ℂ) / 16 * w z) * (w z + 9 / 16) := by rw [hD_clear]
      _ = 16 * (5 + 4 * z) * (w z + 9 / 16) * (1 + (9 : ℂ) / 16 * w z) := by ring
      _ = 5 * (16 * z ^ 2 + 20 * z + 9) * (1 + (9 : ℂ) / 16 * w z) := by rw [hN_clear]
      _ = (5 : ℂ) * ((16 * z ^ 2 + 20 * z + 9) * (1 + 9 / 16 * w z)) := by ring
  have hmul_eq : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1),
        taylorCoeffZero (fun z : ℂ ↦ 9 * z ^ 2 + 20 * z + 16) k * taylorCoeffZero f (n - k) =
      taylorCoeffZero (fun z : ℂ ↦ 16 * z ^ 2 + 20 * z + 9) n := fun n ↦ by
    have hprod_eq : (fun z : ℂ ↦ (9 * z ^ 2 + 20 * z + 16) * f z) =
        ((fun z : ℂ ↦ 9 * z ^ 2 + 20 * z + 16) * f) := rfl
    rw [← taylorCoeffZero_mul (by fun_prop : DifferentiableOn ℂ
      (fun z : ℂ ↦ 9 * z ^ 2 + 20 * z + 16) (Metric.ball 0 1)) hf_diff n,
      taylorCoeffZero_def, taylorCoeffZero_def, ← hprod_eq,
      (hf_rat.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq]
  have ha0_eq : taylorCoeffZero f 0 = 9 / 16 := by
    have h0 := hmul_eq 0
    rw [Finset.sum_range_one, Nat.sub_zero, taylorCoeffZero_quadratic_poly,
      taylorCoeffZero_quadratic_poly] at h0
    simp only [ite_true] at h0; linear_combination h0 / 16
  have ha1_eq : taylorCoeffZero f 1 = 35 / 64 := by
    have h1 := hmul_eq 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, taylorCoeffZero_quadratic_poly,
      taylorCoeffZero_quadratic_poly, taylorCoeffZero_quadratic_poly] at h1
    simp only [Nat.sub_zero, Nat.sub_self, ite_true, ite_false, show (1 : ℕ) ≠ 0 by omega,
      ha0_eq] at h1
    linear_combination h1 / 16
  have hrec : ∀ n : ℕ, 2 ≤ n →
      9 * taylorCoeffZero f (n - 2) + 20 * taylorCoeffZero f (n - 1) + 16 * taylorCoeffZero f n =
        if n = 2 then 16 else 0 := fun n hn ↦ by
    have hm := hmul_eq n
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ n + 1), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, taylorCoeffZero_quadratic_poly,
      taylorCoeffZero_quadratic_poly, taylorCoeffZero_quadratic_poly,
      taylorCoeffZero_quadratic_poly] at hm
    simp only [Nat.sub_zero, ite_true, ite_false, show (1 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      show n ≠ 0 by omega, show n ≠ 1 by omega] at hm
    have hz : ∑ k ∈ Finset.Ico 3 (n + 1),
        taylorCoeffZero (fun z : ℂ ↦ 9 * z ^ 2 + 20 * z + 16) k * taylorCoeffZero f (n - k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
        rw [taylorCoeffZero_quadratic_poly, ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), zero_mul]
    rw [hz, add_zero] at hm; linear_combination hm
  have ha2_eq : taylorCoeffZero f 2 = 0 := by
    have h2 := hrec 2 le_rfl
    rw [show (2 - 2 : ℕ) = 0 by omega, show (2 - 1 : ℕ) = 1 by omega, ite_eq_left rfl] at h2
    rw [ha0_eq, ha1_eq] at h2; linear_combination h2 / 16
  have ha3_eq : taylorCoeffZero f 3 = -315 / 1024 := by
    have h3 := hrec 3 (by omega)
    rw [show (3 - 2 : ℕ) = 1 by omega, show (3 - 1 : ℕ) = 2 by omega,
      ite_eq_right_iff.mpr (by omega)] at h3
    rw [ha1_eq, ha2_eq] at h3; linear_combination h3 / 16
  have ha4_eq : taylorCoeffZero f 4 = 1575 / 4096 := by
    have h4 := hrec 4 (by omega)
    rw [show (4 - 2 : ℕ) = 2 by omega, show (4 - 1 : ℕ) = 3 by omega,
      ite_eq_right_iff.mpr (by omega)] at h4
    rw [ha2_eq, ha3_eq] at h4; linear_combination h4 / 16
  have ha5_eq : taylorCoeffZero f 5 = -315 / 1024 := by
    have h5 := hrec 5 (by omega)
    rw [show (5 - 2 : ℕ) = 3 by omega, show (5 - 1 : ℕ) = 4 by omega,
      ite_eq_right_iff.mpr (by omega)] at h5
    rw [ha3_eq, ha4_eq] at h5; linear_combination h5 / 16
  have hsum_f : Summable (fun k : ℕ ↦ c (k + 0 + 1) * ‖taylorCoeffZero f (k + 0 + 1)‖ ^ 2 *
      x ^ (2 * (k + 0 + 1))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).mpr
        (summable_norm_taylorCoeffZero_sq_of_norm_le hf_diff hf_le)).mul_left c₃)
    have hle_c : c (k + 0 + 1) ≤ c₃ := by dsimp only [c, c₃, x]; split_ifs <;> norm_num
    have hpow : x ^ (2 * (k + 0 + 1)) ≤ 1 := pow_le_one₀ (by norm_num [x]) (by norm_num [x])
    calc c (k + 0 + 1) * ‖taylorCoeffZero f (k + 0 + 1)‖ ^ 2 * x ^ (2 * (k + 0 + 1))
        ≤ c₃ * ‖taylorCoeffZero f (k + 1)‖ ^ 2 * 1 := by
          gcongr
      _ = c₃ * ‖taylorCoeffZero f (k + 1)‖ ^ 2 := mul_one _
  have hpart : ∑ k ∈ Finset.range 5,
      c (k + 0 + 1) * ‖taylorCoeffZero f (k + 0 + 1)‖ ^ 2 * x ^ (2 * (k + 0 + 1)) ≤
      ∑' k : ℕ, c (k + 0 + 1) * ‖taylorCoeffZero f (k + 0 + 1)‖ ^ 2 * x ^ (2 * (k + 0 + 1)) :=
    hsum_f.sum_le_tsum _ fun k _ ↦ by
      exact mul_nonneg (mul_nonneg (hc_pos _).le (sq_nonneg _)) (pow_nonneg (by norm_num [x]) _)
  have hpart_val : ∑ k ∈ Finset.range 5,
      c (k + 0 + 1) * ‖taylorCoeffZero f (k + 0 + 1)‖ ^ 2 * x ^ (2 * (k + 0 + 1)) =
      731896756157 / 1342177280 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.add_zero, ha1_eq, ha2_eq, ha3_eq, ha4_eq, ha5_eq, norm_zero, sq]
    norm_num [c, c₃, x, show (35 / 64 : ℂ) = ((35 / 64 : ℝ) : ℂ) by push_cast; rfl,
      show (-315 / 1024 : ℂ) = ((-315 / 1024 : ℝ) : ℂ) by push_cast; rfl,
      show (1575 / 4096 : ℂ) = ((1575 / 4096 : ℝ) : ℂ) by push_cast; rfl, norm_real]
  have hrhs_val : (c (0 + 3) / c (0 + 1)) * x ^ (2 * (3 - 1)) * (1 / a - a) ^ 2 *
      a ^ (-(2 * ((0 : ℕ) : ℤ))) * ((h (((a * x) ^ 2 : ℝ) : ℂ)).re - c 0 * (a * x) ^ (2 * 0)) =
      75732216618103955 / 157107756204032 := by
    have hre_h : (h (((a * x) ^ 2 : ℝ) : ℂ)).re =
        1 + 1000 * ((a * x) ^ 2) + 10 * ((a * x) ^ 2) ^ 2 +
          c₃ * ((a * x) ^ 2) ^ 3 * (1 - (a * x) ^ 2)⁻¹ := by
      simpa only [h, ofReal_one, ofReal_ofNat] using
        piecewise_series_re (c₀ := 1) (c₁ := 1000) (c₂ := 10) (c₃ := c₃) (u := (a * x) ^ 2)
    rw [hre_h]; dsimp only [c, c₃, a, x]; norm_num
  rw [hrhs_val] at hbound; linarith

private lemma piecewise_half_series_setup :
    let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else if n = 2 then 1 / 2 else 1
    let h : ℂ → ℂ := fun w ↦ (1 : ℂ) + (1 : ℂ) * w + ((1 / 2 : ℝ) : ℂ) * w ^ 2 +
      (1 : ℂ) * w ^ 3 * (1 - w)⁻¹
    DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) ∧
      (∀ n : ℕ, taylorCoeffZero h n = (c n : ℂ)) ∧
      (∀ n : ℕ, 0 < c n) ∧
      weightRatioInf c 1 ≤ 1 / 2 ∧
      weightRatioInf c 2 = 1 / 2 := by
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else if n = 2 then 1 / 2 else 1
  let h : ℂ → ℂ := fun w ↦ (1 : ℂ) + (1 : ℂ) * w + ((1 / 2 : ℝ) : ℂ) * w ^ 2 +
    (1 : ℂ) * w ^ 3 * (1 - w)⁻¹
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by dsimp only [c]; split_ifs <;> norm_num
  refine ⟨differentiableOn_piecewise_series 1 1 (1 / 2) 1, fun n ↦ ?_, hc_pos, ?_, ?_⟩
  · exact taylorCoeffZero_eq_of_hasSum_on_ball (fun w hw ↦ by
      simpa only [h, ofReal_one] using hasSum_piecewise_series 1 1 (1 / 2) 1 (fun _ ↦ rfl) hw) n
  · have hle := weightRatioInf_le (c := c) (k := 1) (n := 2) (by omega) fun m _ ↦
      div_nonneg (hc_pos m).le (hc_pos (m + 1)).le
    dsimp only [c] at hle; norm_num at hle; exact hle
  · exact (piecewise_ratioInf_bounds (c := c) (fun _ ↦ rfl) hc_pos
      (by norm_num : (1 / 2 : ℝ) / 1 ≤ 1)).trans (by norm_num)

/-- **Lemma 1 `s = 2, c_{m+1} = 1` exemption disproof (`main.tex:663`):** dropping `\eqref{cond}`
when `s = 2` and `c (m + 1) = 1` falsifies Lemma 1 at `m = 0, s = 2, x = 1 / √2, a = 1 / 2` with
`c = [1, 1, 1 / 2, 1, 1, ...]` and `f = discMoebius (-1 / 2)`. -/
theorem not_weightedCoeffSq_lemma_one_of_s_eq_two :
    ¬ ∀ (m : ℕ) (t : ℝ) (h : ℂ → ℂ) (c : ℕ → ℝ) (x a : ℝ),
      0 < t → IsAnalyticOrderOnDisc m t h → taylorCoeffZero h m = (c m : ℂ) →
      (∀ n, m + 1 ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ)) →
      c (m + 1) = 1 →
      0 ≤ x → x < 1 → 0 < a → (a * x) ^ 2 < t →
      x ^ 2 ∈ Set.Icc (weightRatioInf c (2 + m - 1)) (weightRatioInf c (2 + m)) →
      ∀ f : ℂ → ℂ, IsAnalyticOrderOnDisc m 1 f →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) → ‖taylorCoeffZero f m‖ = a →
        (∑' k : ℕ, c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 *
            x ^ (2 * (k + m + 1))) ≤
          (c (m + 2) / c (m + 1)) * x ^ (2 * (2 - 1)) * (1 / a - a) ^ 2 * a ^ (-(2 * (m : ℤ))) *
            ((h (((a * x) ^ 2 : ℝ) : ℂ)).re - c m * (a * x) ^ (2 * m)) := by
  intro hall
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else if n = 2 then 1 / 2 else 1
  let h : ℂ → ℂ := fun w ↦ (1 : ℂ) + (1 : ℂ) * w + ((1 / 2 : ℝ) : ℂ) * w ^ 2 +
    (1 : ℂ) * w ^ 3 * (1 - w)⁻¹
  obtain ⟨hh_diff, hc_eq, hc_pos, hinf1, hinf2⟩ := piecewise_half_series_setup
  let x : ℝ := 1 / Real.sqrt 2
  let a : ℝ := 1 / 2
  have hx_sq : x ^ 2 = 1 / 2 := by dsimp only [x]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_lt : x < 1 := by rw [← sq_lt_sq₀ hx_pos.le zero_le_one, hx_sq]; norm_num
  let f : ℂ → ℂ := discMoebius (-1 / 2 : ℂ)
  have hna : ‖(-1 / 2 : ℂ)‖ < 1 := by
    rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_real]; norm_num
  have hf_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦
    (mem_ball_zero_iff.mp (mapsTo_discMoebius_ball hna hz)).le
  have hf0 : ‖taylorCoeffZero f 0‖ = a := by
    rw [taylorCoeffZero_discMoebius_zero, norm_neg,
      show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_real]; norm_num [a]
  have hinf1' : weightRatioInf c 1 ≤ 1 / 2 := hinf1
  have hinf2' : weightRatioInf c 2 = 1 / 2 := hinf2
  have hbound := hall 0 1 h c x a one_pos (isAnalyticOrderOnDisc_zero.mpr hh_diff) (hc_eq 0)
    (fun n _ ↦ ⟨hc_pos n, hc_eq n⟩) (by simp [c]) hx_pos.le hx_lt (by norm_num [a])
    (by rw [mul_pow, hx_sq]; norm_num [a])
    ⟨by simpa [hx_sq] using hinf1', by rw [show 2 + 0 = 2 by omega, hinf2', hx_sq]⟩ f
    (isAnalyticOrderOnDisc_zero.mpr (differentiableOn_discMoebius hna)) hf_le hf0
  have hax2_mem : ((((a * x) ^ 2 : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow, hx_sq]
    norm_num [a]
  have htail := hasSum_piecewise_series (c := c) 1 1 (1 / 2) 1 (fun _ ↦ rfl) hax2_mem
  have hre_sum : HasSum (fun n : ℕ ↦ c n * ((a * x) ^ 2) ^ n) (h (((a * x) ^ 2 : ℝ) : ℂ)).re :=
    (Complex.reCLM.hasSum htail).congr_fun fun n ↦ by
      simp only [Complex.reCLM_apply, ← ofReal_pow, ← ofReal_mul, ofReal_re]
  have htail_sub : HasSum (fun k : ℕ ↦ c (k + 1) * ((a * x) ^ 2) ^ (k + 1))
      ((h (((a * x) ^ 2 : ℝ) : ℂ)).re - c 0 * (a * x) ^ 0) := by
    simpa only [Finset.sum_range_one, pow_zero, mul_one] using
      (hasSum_nat_add_iff' (f := fun n : ℕ ↦ c n * ((a * x) ^ 2) ^ n) 1).mpr hre_sum
  have hL : HasSum (fun k : ℕ ↦ c (k + 0 + 1) * ‖taylorCoeffZero f (k + 0 + 1)‖ ^ 2 *
      x ^ (2 * (k + 0 + 1)))
      ((1 / a - a) ^ 2 * ((h (((a * x) ^ 2 : ℝ) : ℂ)).re - c 0 * (a * x) ^ 0)) := by
    refine (htail_sub.mul_left ((1 / a - a) ^ 2)).congr_fun fun k ↦ ?_
    have hf_norm : ‖taylorCoeffZero f (k + 1)‖ = (1 - a ^ 2) * a ^ k := by
      have hmo : f = fun z ↦ (z + (a : ℂ)) / (1 + (a : ℂ) * z) := funext fun z ↦ by
        dsimp only [f, a]
        rw [show (-1 / 2 : ℂ) = -((1 / 2 : ℝ) : ℂ) by push_cast; ring, discMoebius_neg_ofReal]
      rw [hmo]
      simpa using norm_taylorCoeffZero_add_div_one_add_mul_of_one_le (a := a)
        ⟨by norm_num [a], by norm_num [a]⟩ (by omega : 1 ≤ k + 1)
    simp only [Nat.add_zero, hf_norm]
    have h1 : (1 - a ^ 2) ^ 2 = (1 / a - a) ^ 2 * a ^ 2 := by norm_num [a]
    have hpow : (a ^ k) ^ 2 * a ^ 2 * x ^ (2 * (k + 1)) = ((a * x) ^ 2) ^ (k + 1) := by
      rw [← pow_mul a k 2, ← pow_mul (a * x) 2 (k + 1), mul_pow, mul_comm k 2,
        show 2 * (k + 1) = 2 * k + 2 by omega, pow_add a, pow_add x]
    rw [mul_pow, h1]
    linear_combination c (k + 1) * (1 / a - a) ^ 2 * hpow
  have hL_pos : 0 < (1 / a - a) ^ 2 * ((h (((a * x) ^ 2 : ℝ) : ℂ)).re - c 0 * (a * x) ^ 0) := by
    have hre_h : (h (((a * x) ^ 2 : ℝ) : ℂ)).re =
        1 + 1 * ((a * x) ^ 2) + (1 / 2) * ((a * x) ^ 2) ^ 2 +
          1 * ((a * x) ^ 2) ^ 3 * (1 - (a * x) ^ 2)⁻¹ := by
      simpa only [h, ofReal_one] using
        piecewise_series_re (c₀ := 1) (c₁ := 1) (c₂ := 1 / 2) (c₃ := 1) (u := (a * x) ^ 2)
    rw [hre_h, mul_pow, hx_sq]; dsimp only [c, a]; norm_num
  rw [hL.tsum_eq] at hbound
  simp only [Nat.cast_zero, mul_zero, neg_zero, zpow_zero, mul_one, pow_zero,
    Nat.zero_add, show 2 * (2 - 1) = 2 by omega, hx_sq] at hbound
  have hc_fac : c 2 / c 1 * (1 / 2 : ℝ) = 1 / 4 := by dsimp only [c]; norm_num
  rw [hc_fac] at hbound
  linarith

/-- **Theorem 3 `s = 2, c_{m+1} = 1` exemption disproof (`main.tex:649`):** dropping
`\eqref{cond0}` when `s = 2` and `c (m + 1) = 1` falsifies Theorem 3's upper bound at
`m = 0, l = 0, s = 2, r = 1 / 4, a = 1 / 2` with `c = [1, 1, 1 / 2, 1, 1, ...]`. -/
theorem not_bohrBombieriInit_main_theorem_of_s_eq_two :
    ¬ ∀ (m : ℕ) (l : ℤ) (t : ℝ) (h : ℂ → ℂ) (c : ℕ → ℝ) (r a : ℝ),
      0 ≤ (m : ℤ) + l → 0 < t → IsAnalyticOrderOnDisc m t h →
      0 ≤ c m → taylorCoeffZero h m = (c m : ℂ) →
      (∀ n, m + 1 ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ)) →
      c (m + 1) = 1 →
      0 ≤ r → r < a → a ≤ 1 → r < t →
      r / a ∈ Set.Icc (weightRatioInf c (2 + m - 1)) (weightRatioInf c (2 + m)) →
      bohrBombieriInit id (hadamardShiftOp h m l) m 1 r a -
          r ^ ((m : ℤ) + l).toNat * c m * a ≤
        Real.sqrt ((c (m + 2) / c (m + 1)) * (r / a) ^ (2 - 1)) *
          ((1 / a - a) * a ^ (-(m : ℤ)) * r ^ l *
            ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m)) := by
  intro hall
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else if n = 2 then 1 / 2 else 1
  let h : ℂ → ℂ := fun w ↦ (1 : ℂ) + (1 : ℂ) * w + ((1 / 2 : ℝ) : ℂ) * w ^ 2 +
    (1 : ℂ) * w ^ 3 * (1 - w)⁻¹
  obtain ⟨hh_diff, hc_eq, hc_pos, hinf1, hinf2⟩ := piecewise_half_series_setup
  have hinf1' : weightRatioInf c 1 ≤ 1 / 2 := hinf1
  have hinf2' : weightRatioInf c 2 = 1 / 2 := hinf2
  have hbound := hall 0 0 1 h c (1 / 4) (1 / 2) le_rfl one_pos
    (isAnalyticOrderOnDisc_zero.mpr hh_diff) (hc_pos 0).le (hc_eq 0)
    (fun n _ ↦ ⟨hc_pos n, hc_eq n⟩) (by simp [c]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨by rw [show (1 / 4 : ℝ) / (1 / 2) = 1 / 2 by norm_num,
        show 2 + 0 - 1 = 1 by omega]; exact hinf1',
      by rw [show (1 / 4 : ℝ) / (1 / 2) = 1 / 2 by norm_num, show 2 + 0 = 2 by omega, hinf2']⟩
  obtain ⟨f, hf, hbdd, hsup, hf0, hfn⟩ :=
    exists_isAnalyticOrderOnDisc_extremal_moebius 0 ⟨by norm_num, (by norm_num : (1 / 2 : ℝ) < 1)⟩
  have hf0_norm : ‖taylorCoeffZero f 0‖ = 1 / 2 := by rw [hf0]; norm_num [norm_real]
  have hnorm_sum : HasSum (fun n : ℕ ↦ c n * ‖taylorCoeffZero f n‖ * (1 / 4 : ℝ) ^ n)
      (1 / 2 + (1 / (1 / 2 : ℝ) - 1 / 2) * ((h ((1 / 8 : ℝ) : ℂ)).re - c 0)) := by
    have htail := hasSum_piecewise_series (c := c) 1 1 (1 / 2) 1 (fun _ ↦ rfl)
      (by rw [mem_ball_zero_iff, norm_real]; norm_num : ((1 / 8 : ℝ) : ℂ) ∈ Metric.ball 0 1)
    have hre_sum : HasSum (fun n : ℕ ↦ c n * (1 / 8 : ℝ) ^ n) (h ((1 / 8 : ℝ) : ℂ)).re :=
      (Complex.reCLM.hasSum htail).congr_fun fun n ↦ by
        simp only [Complex.reCLM_apply, ← ofReal_pow, ← ofReal_mul, ofReal_re]
    have htail_sub : HasSum (fun k : ℕ ↦ c (k + 1) * (1 / 8 : ℝ) ^ (k + 1))
        ((h ((1 / 8 : ℝ) : ℂ)).re - c 0) := by
      simpa only [Finset.sum_range_one, pow_zero, mul_one] using
        (hasSum_nat_add_iff' (f := fun n : ℕ ↦ c n * (1 / 8 : ℝ) ^ n) 1).mpr hre_sum
    have hmul_tail := htail_sub.mul_left (1 / (1 / 2 : ℝ) - 1 / 2)
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero, mul_one, hf0_norm]
    have hlead_eq : c 0 * (1 / 2 : ℝ) = 1 / 2 := by dsimp only [c]; norm_num
    rw [hlead_eq, add_sub_cancel_left]
    refine hmul_tail.congr_fun fun k ↦ ?_
    have hfn_k := hfn k; rw [Nat.add_zero] at hfn_k
    rw [hfn_k, show (1 / 8 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ (k + 1) by
      rw [← mul_pow]; norm_num, pow_succ (1 / 2 : ℝ) k]
    ring
  have hnorm_val : ‖hadamardShiftOp h 0 0 (majorantFun f) ((1 / 4 : ℝ) : ℂ)‖ =
      1 / 2 + (1 / (1 / 2 : ℝ) - 1 / 2) * ((h ((1 / 8 : ℝ) : ℂ)).re - c 0) := by
    rw [norm_hadamardShiftOp_majorantFun_ofReal_eq (c := c) (m := 0) (l := 0) le_rfl one_pos one_pos
      hh_diff (fun n _ ↦ (hc_pos n).le) (fun n _ ↦ hc_eq n) hf (by norm_num) (by norm_num),
      ← hnorm_sum.tsum_eq]
    exact tsum_congr fun n ↦ by simp only [add_zero, Nat.cast_zero, Int.toNat_natCast]
  have hub_bdd : BddAbove { q : ℝ | ∃ g : ℂ → ℂ, IsAnalyticOrderOnDisc 0 1 g ∧
      BddAbove (norm '' (id g '' Metric.ball (0 : ℂ) 1)) ∧ discSupNorm (id g) = 1 ∧
      ‖taylorCoeffZero g 0‖ = 1 / 2 ∧
      q = ‖hadamardShiftOp h 0 0 (majorantFun g) ((1 / 4 : ℝ) : ℂ)‖ } := by
    refine ⟨(1 - (1 / 4 : ℝ))⁻¹, ?_⟩
    rintro _ ⟨g, hg, hbdd_g, hsup_g, _, rfl⟩
    dsimp only [id_eq] at hbdd_g hsup_g
    rw [norm_hadamardShiftOp_majorantFun_ofReal_eq (m := 0) (l := 0) le_rfl one_pos one_pos
      hh_diff (fun n _ ↦ (hc_pos n).le) (fun n _ ↦ hc_eq n) hg (by norm_num) (by norm_num)]
    have hcoeff_g := norm_taylorCoeffZero_unit_le_one hg.differentiableOn fun z hz ↦
      (norm_le_discSupNorm hbdd_g hz).trans hsup_g.le
    have hgeom := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    have hle_term : ∀ n : ℕ, c (n + 0) * ‖taylorCoeffZero g (n + 0)‖ *
        (1 / 4 : ℝ) ^ ((n + 0 : ℤ) + 0).toNat ≤ (1 / 4 : ℝ) ^ n := fun n ↦ by
      simp only [add_zero, Int.toNat_natCast]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (by dsimp only [c]; split_ifs <;> norm_num)
        (hcoeff_g n) (norm_nonneg _) zero_le_one) (by positivity)).trans_eq (by ring)
    have hs : Summable (fun n : ℕ ↦ c (n + 0) * ‖taylorCoeffZero g (n + 0)‖ *
        (1 / 4 : ℝ) ^ ((n + 0 : ℤ) + 0).toNat) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (mul_nonneg (hc_pos _).le (norm_nonneg _))
        (by simp only [add_zero, Int.toNat_natCast]; positivity))
        hle_term hgeom.summable
    exact (hs.tsum_le_tsum hle_term hgeom.summable).trans_eq hgeom.tsum_eq
  have hle_bohr : ‖hadamardShiftOp h 0 0 (majorantFun f) ((1 / 4 : ℝ) : ℂ)‖ ≤
      bohrBombieriInit id (hadamardShiftOp h 0 0) 0 1 (1 / 4) (1 / 2) := by
    rw [bohrBombieriInit_eq_sSup_unit (fun _ _ _ _ ↦ rfl)
      (fun c' _ g z ↦ hadamardShiftOp_const_mul h 0 0 (c' : ℂ) g z)]
    exact le_csSup hub_bdd ⟨f, hf, hbdd, hsup, hf0_norm, rfl⟩
  have htail_pos : 0 < (1 / (1 / 2 : ℝ) - 1 / 2) * ((h ((1 / 8 : ℝ) : ℂ)).re - c 0) := by
    have hre_h : (h ((1 / 8 : ℝ) : ℂ)).re =
        1 + 1 * (1 / 8 : ℝ) + (1 / 2) * (1 / 8 : ℝ) ^ 2 +
          1 * (1 / 8 : ℝ) ^ 3 * (1 - (1 / 8 : ℝ))⁻¹ := by
      simpa only [h, ofReal_one] using
        piecewise_series_re (c₀ := 1) (c₁ := 1) (c₂ := 1 / 2) (c₃ := 1) (u := 1 / 8)
    rw [hre_h]; dsimp only [c]; norm_num
  have hsqrt_lt : Real.sqrt ((c (0 + 2) / c (0 + 1)) * ((1 / 4 : ℝ) / (1 / 2)) ^ (2 - 1)) =
      1 / 2 := by
    rw [show (c (0 + 2) / c (0 + 1)) * ((1 / 4 : ℝ) / (1 / 2)) ^ (2 - 1) = (1 / 2 : ℝ) ^ 2 by
      dsimp only [c]; norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt_lt] at hbound
  simp only [Nat.cast_zero, zero_add, Int.toNat_zero, pow_zero, one_mul, neg_zero, zpow_zero,
    mul_one, show ((1 / 2 * (1 / 4) : ℝ) : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num] at hbound hnorm_val
  have hc0_lead : c 0 * (1 / 2 : ℝ) = 1 / 2 := by dsimp only [c]; norm_num
  rw [hc0_lead] at hbound; rw [hnorm_val] at hle_bohr; linarith

end Lemma1AndTheorem3Disproofs

end Papers.arxiv_2503_16313
