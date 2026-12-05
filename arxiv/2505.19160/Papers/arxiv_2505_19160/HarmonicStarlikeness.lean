module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Biswas, "On certain subclasses of
   analytic and harmonic mappings", arXiv:2505.19160, https://arxiv.org/abs/2505.19160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Papers.arxiv_2505_19160.HarmonicProperties

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Tactic
import Mathlib.Topology.Connected.Basic

/-!
# Harmonic Starlikeness Criterion and Starlikeness Radius for `arXiv:2505.19160`

Formalization of the Avci–Złotkiewicz coefficient condition for harmonic starlikeness and the
hypergeometric radius of harmonic starlikeness for $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$
from Section 2 of Raju Biswas, *"On certain subclasses of analytic and harmonic mappings"*
(`arXiv:2505.19160`), under standard Lean axioms.

## Main declarations

* `IsHarmonicStarlike`, `isHarmonicStarlike_def`, `isHarmonicStarlike_iff`,
  `isHarmonicStarlike_id`, `not_isHarmonicStarlike_const`: harmonic starlike class
  $\mathcal{S}_{\mathcal{H}}^*$.
* `isHarmonicStarlike_of_hasSum_coeff_le_one`, `isHarmonicStarlike_of_tsum_coeff_le_one`:
  Avci–Złotkiewicz sufficient coefficient condition.
* `starlikenessEq`, `hasSum_starlikenessEq_add_one`, `strictMonoOn_starlikenessEq`,
  `exists_unique_starlikenessRadius`, `starlikenessEq_le_zero_of_le`: hypergeometric radius
  equation and its unique positive root $r_1$.
* `harmonicDilate`, `IsHarmonicStarlike.subdisk_of_harmonicDilate`,
  `IsClassDH0.isHarmonicStarlike_harmonicDilate`,
  `IsClassDH0.starlike_on_ball_of_le_starlikenessRadius`,
  `IsClassDH0.exists_unique_starlikenessRadius_starlike`: radius of harmonic starlikeness for
  $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$ on every subdisk `Metric.ball 0 r` ($0 < r \le r_1$).

## Source correspondence

Corresponds to Section 2 of `Biswas.tex` (`arXiv:2505.19160`,
submitted 2025-05-25):
* Lines 95–98: `IsHarmonicStarlike`.
* Lines 243–244: `isHarmonicStarlike_of_hasSum_coeff_le_one`,
  `isHarmonicStarlike_of_tsum_coeff_le_one`.
* Lines 245–264 (Theorem 2.6): `starlikenessEq`, `exists_unique_starlikenessRadius`,
  `IsClassDH0.isHarmonicStarlike_harmonicDilate`,
  `IsClassDH0.starlike_on_ball_of_le_starlikenessRadius`,
  `IsClassDH0.exists_unique_starlikenessRadius_starlike`.

## Formalization Notes

None (line 243 writes `(\ref{e1})` where `(\ref{re1})` is intended, and line 257 writes
`\Gamma(b - c)` in place of `\Gamma(c - b)` in recalling Bailey's integral; the proof here derives
the power-series expansion directly via Pochhammer telescoping).
-/

public section

namespace Papers.arxiv_2505_19160

open Complex Filter InnerProductSpace Metric Polynomial Real Set Topology
open scoped ComplexConjugate

/-! ### Harmonic starlike class $\mathcal{S}_{\mathcal{H}}^*$ -/

section HarmonicStarlike

/-- A planar mapping `f : ℂ → ℂ` is harmonic starlike on the open unit disk if it belongs to
the normalized harmonic class, is injective and sense-preserving on `Metric.ball (0 : ℂ) 1`, and
maps `Metric.ball (0 : ℂ) 1` onto a set that is star-convex over `ℝ` with respect to `0`. -/
@[expose] def IsHarmonicStarlike (f : ℂ → ℂ) : Prop :=
  IsNormalizedHarmonic f ∧ Set.InjOn f (Metric.ball 0 1) ∧
    IsSensePreservingOn f (Metric.ball 0 1) ∧ StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 1)

/-- Function-level characterization of `IsHarmonicStarlike`. -/
theorem isHarmonicStarlike_def {f : ℂ → ℂ} :
    IsHarmonicStarlike f ↔ IsNormalizedHarmonic f ∧ Set.InjOn f (Metric.ball 0 1) ∧
      IsSensePreservingOn f (Metric.ball 0 1) ∧ StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 1) :=
  Iff.rfl

/-- Definitional characterization of `IsHarmonicStarlike`. -/
@[simp, grind =]
theorem isHarmonicStarlike_iff {f : ℂ → ℂ} :
    IsHarmonicStarlike f ↔ IsNormalizedHarmonic f ∧ Set.InjOn f (Metric.ball 0 1) ∧
      IsSensePreservingOn f (Metric.ball 0 1) ∧ StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 1) :=
  Iff.rfl

/-- Every harmonic starlike mapping belongs to the normalized harmonic class. -/
theorem IsHarmonicStarlike.isNormalizedHarmonic {f : ℂ → ℂ} (hf : IsHarmonicStarlike f) :
    IsNormalizedHarmonic f := hf.1

/-- Every harmonic starlike mapping is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicStarlike.injOn {f : ℂ → ℂ} (hf : IsHarmonicStarlike f) :
    Set.InjOn f (Metric.ball 0 1) := hf.2.1

/-- Every harmonic starlike mapping is sense-preserving on `Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicStarlike.isSensePreservingOn {f : ℂ → ℂ} (hf : IsHarmonicStarlike f) :
    IsSensePreservingOn f (Metric.ball 0 1) := hf.2.2.1

/-- Every harmonic starlike mapping sends `Metric.ball (0 : ℂ) 1` onto a real star-convex set
with respect to `0`. -/
theorem IsHarmonicStarlike.starConvex_image_ball {f : ℂ → ℂ} (hf : IsHarmonicStarlike f) :
    StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 1) := hf.2.2.2

/-- Membership in `IsHarmonicStarlike` depends only on the values on `Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsHarmonicStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsHarmonicStarlike f₂ := by
  obtain ⟨hf_norm, hf_inj, hf_sp, hf_star⟩ := hf
  obtain ⟨hf_harm, hf0, hpf0⟩ := isNormalizedHarmonic_iff.mp hf_norm
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev : ∀ z ∈ Metric.ball (0 : ℂ) 1, f₁ =ᶠ[𝓝 z] f₂ := fun z hz ↦
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  refine ⟨isNormalizedHarmonic_iff.mpr
      ⟨fun z hz ↦ (harmonicAt_congr_nhds (hev z hz)).mp (hf_harm z hz),
        (heq h0).symm.trans hf0, (hev 0 h0).planarWirtingerDeriv.symm.trans hpf0⟩,
    hf_inj.congr heq, fun z hz ↦ ?_, heq.image_eq ▸ hf_star⟩
  rw [← (hev z hz).planarWirtingerDeriv, ← (hev z hz).planarWirtingerDerivBar]; exact hf_sp z hz

/-- Positive witness: the identity mapping is harmonic starlike on the open unit disk. -/
theorem isHarmonicStarlike_id : IsHarmonicStarlike id := by
  refine ⟨isNormalizedHarmonic_iff_exists.mpr
      ⟨id, 0, isNormalizedAnalytic_id, differentiableOn_const 0, rfl, fun _ _ ↦ by simp⟩,
    Function.injective_id.injOn, isSensePreservingOn_id _, ?_⟩
  rw [Set.image_id]; exact (convex_ball (0 : ℂ) 1).starConvex (mem_ball_self one_pos)

/-- Negative witness: no constant mapping is harmonic starlike. -/
theorem not_isHarmonicStarlike_const (c : ℂ) : ¬ IsHarmonicStarlike (fun _ ↦ c) := by
  intro hf
  have hpf := (isNormalizedHarmonic_iff.mp hf.isNormalizedHarmonic).2.2
  rw [planarWirtingerDeriv_const] at hpf; exact zero_ne_one hpf

/-- Existence witness for `IsHarmonicStarlike`. -/
theorem exists_isHarmonicStarlike : ∃ f : ℂ → ℂ, IsHarmonicStarlike f := ⟨id, isHarmonicStarlike_id⟩

/-- Non-tautology witness for `IsHarmonicStarlike`. -/
theorem exists_not_isHarmonicStarlike : ∃ f : ℂ → ℂ, ¬ IsHarmonicStarlike f :=
  ⟨fun _ ↦ 0, not_isHarmonicStarlike_const 0⟩

end HarmonicStarlike

/-! ### Avci–Złotkiewicz sufficient condition for harmonic starlikeness -/

section AvciZlotkiewicz

private noncomputable def wirtingerCLE (a b : ℂ) (hJ : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun v := a * v + b * conj v
  map_add' _ _ := by simp only [map_add]; ring
  map_smul' _ _ := by simp only [Complex.real_smul, RingHom.id_apply, map_mul, conj_ofReal]; ring
  invFun w := (conj a * w - b * conj w) / ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ)
  left_inv v := by
    have ha : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, normSq_eq_norm_sq]
    have hb : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, normSq_eq_norm_sq]
    simp only [map_add, map_mul, conj_conj]
    calc (conj a * (a * v + b * conj v) - b * (conj a * conj v + conj b * v)) /
          ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ)
        = (conj a * a - b * conj b) * v / ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) := by ring
      _ = v := by rw [ha, hb, ← ofReal_sub, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hJ)]
  right_inv w := by
    have ha : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, normSq_eq_norm_sq]
    have hb : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, normSq_eq_norm_sq]
    simp only [map_div₀, map_sub, map_mul, conj_conj, conj_ofReal]
    calc a * ((conj a * w - b * conj w) / ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ)) +
          b * ((a * conj w - conj b * w) / ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ))
        = (a * conj a - b * conj b) * w / ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) := by ring
      _ = w := by rw [ha, hb, ← ofReal_sub, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hJ)]
  continuous_toFun :=
    (continuous_const.mul continuous_id).add (continuous_const.mul Complex.conjCLE.continuous)
  continuous_invFun :=
    ((continuous_const.mul continuous_id).sub
      (continuous_const.mul Complex.conjCLE.continuous)).div_const _

private lemma wirtingerCLE_symm_apply (a b : ℂ) (hJ : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≠ 0) (w : ℂ) :
    (wirtingerCLE a b hJ).symm w =
      (conj a * w - b * conj w) / ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) := rfl

private lemma hasDerivAt_normSq_comp_real {u : ℝ → ℂ} {u'₀ : ℂ} {t : ℝ} (hu : HasDerivAt u u'₀ t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (conj (u t) * u'₀).re) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      simp [normSq_apply, Complex.reCLM_apply, Complex.imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, mul_re, conj_re,
    conj_im, neg_mul, sub_neg_eq_add]; ring

private lemma hasStrictFDerivAt_wirtinger {f : ℂ → ℂ} (hf_harm : HarmonicOnNhd f (Metric.ball 0 1))
    (hf_sp : IsSensePreservingOn f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let a := deriv (harmonicAnalyticPart f) z; let b := conj (deriv (harmonicCoAnalyticPart f) z)
    0 < complexJacobian f z ∧ complexJacobian f z = ‖a‖ ^ 2 - ‖b‖ ^ 2 ∧
      ∃ hJ_ne : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≠ 0,
        HasStrictFDerivAt f (wirtingerCLE a b hJ_ne : ℂ →L[ℝ] ℂ) z := by
  intro a b
  have hJ_pos : 0 < complexJacobian f z := (complexJacobian_pos_iff_norm_lt f z).mpr (hf_sp z hz)
  have hJ_eq : complexJacobian f z = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
    dsimp only [a, b]; rw [norm_conj]; exact complexJacobian_eq_harmonicParts hf_harm hz
  have hJ_ne : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≠ 0 := hJ_eq ▸ hJ_pos.ne'
  have hfderiv : fderiv ℝ f z = (wirtingerCLE a b hJ_ne : ℂ →L[ℝ] ℂ) := by
    ext v; rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
      planarWirtingerDeriv_eq_deriv_harmonicAnalyticPart hf_harm hz,
      planarWirtingerDerivBar_eq_conj_deriv_harmonicCoAnalyticPart hf_harm hz]; rfl
  exact ⟨hJ_pos, hJ_eq, hJ_ne, hfderiv ▸ (hf_harm z hz).1.hasStrictFDerivAt_fderiv two_ne_zero⟩

private lemma hasSum_deriv_shift_one {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * taylorCoeffZero φ (n + 2) * z ^ (n + 1))
      (deriv φ z - deriv φ 0) := by
  have h0 := (hasSum_nat_add_iff'
    (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * taylorCoeffZero φ (k + 1) * z ^ k) 1).mpr
    (hasSum_deriv_taylorCoeffZero hφ hz)
  simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_mul, pow_zero, mul_one,
    taylorCoeffZero_one] at h0
  exact h0.congr_fun fun n ↦ by simp [add_assoc]

private lemma hasSum_z_deriv_shift_one {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * taylorCoeffZero φ (n + 2) * z ^ (n + 2))
      (z * (deriv φ z - deriv φ 0)) :=
  ((hasSum_deriv_shift_one hφ hz).mul_left z).congr_fun fun n ↦ by rw [pow_succ]; ring

private lemma hasSum_shift_two {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ0 : φ 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero φ (n + 2) * z ^ (n + 2)) (φ z - deriv φ 0 * z) := by
  have h0 := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ taylorCoeffZero φ k * z ^ k) 2).mpr
    (hasSum_taylorCoeffZero_mul_pow hφ hz)
  simpa [Finset.sum_range_succ, taylorCoeffZero_zero, taylorCoeffZero_one, hφ0] using h0

private lemma norm_tsum_add_norm_tsum_le {u₁ u₂ : ℕ → ℂ} {s₁ s₂ : ℂ} {maj : ℕ → ℝ} {M : ℝ}
    (hs₁ : HasSum u₁ s₁) (hs₂ : HasSum u₂ s₂) (hmaj : HasSum maj M)
    (hbd : ∀ n : ℕ, ‖u₁ n‖ + ‖u₂ n‖ ≤ maj n) : ‖s₁‖ + ‖s₂‖ ≤ M := by
  have h1 : Summable (fun n ↦ ‖u₁ n‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hbd n)) hmaj.summable
  have h2 : Summable (fun n ↦ ‖u₂ n‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hbd n)) hmaj.summable
  calc ‖s₁‖ + ‖s₂‖ ≤ (∑' n, ‖u₁ n‖) + (∑' n, ‖u₂ n‖) := add_le_add
        (hs₁.tsum_eq ▸ norm_tsum_le_tsum_norm h1) (hs₂.tsum_eq ▸ norm_tsum_le_tsum_norm h2)
    _ = ∑' n, (‖u₁ n‖ + ‖u₂ n‖) := (h1.tsum_add h2).symm
    _ ≤ M := hmaj.tsum_eq ▸ (h1.add h2).tsum_le_tsum hbd hmaj.summable

private lemma coeff_le_one_deriv_bound {f : ℂ → ℂ} {S : ℝ}
    (hf : IsNormalizedHarmonicZero f) (hS : S ≤ 1)
    (hsum : HasSum (fun n : ℕ ↦ (n + 2 : ℝ) *
      (‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖ +
        ‖taylorCoeffZero (harmonicCoAnalyticPart f) (n + 2)‖)) S)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (harmonicAnalyticPart f) z - 1‖ + ‖deriv (harmonicCoAnalyticPart f) z‖ ≤ ‖z‖ := by
  let h := harmonicAnalyticPart f; let g := harmonicCoAnalyticPart f
  have hfH := (isNormalizedHarmonicZero_iff.mp hf).1
  have hh := hfH.isNormalizedAnalytic_analyticPart; have hg := hfH.differentiableOn_coAnalyticPart
  have hsum_h := hh.deriv_zero ▸ hasSum_deriv_shift_one hh.differentiableOn hz
  have hsum_g := hasSum_deriv_shift_one hg hz
  rw [hf.deriv_coAnalyticPart_zero, sub_zero] at hsum_g
  refine (norm_tsum_add_norm_tsum_le hsum_h hsum_g (hsum.mul_left ‖z‖) fun n ↦ ?_).trans
    (mul_le_of_le_one_right (norm_nonneg z) hS)
  have hpow : ‖z‖ ^ (n + 1) ≤ ‖z‖ := pow_succ' ‖z‖ n ▸ mul_le_of_le_one_right (norm_nonneg z)
    (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
  rw [show ‖((n + 2 : ℕ) : ℂ) * taylorCoeffZero h (n + 2) * z ^ (n + 1)‖ +
      ‖((n + 2 : ℕ) : ℂ) * taylorCoeffZero g (n + 2) * z ^ (n + 1)‖ =
      (n + 2 : ℝ) * (‖taylorCoeffZero h (n + 2)‖ + ‖taylorCoeffZero g (n + 2)‖) *
        ‖z‖ ^ (n + 1) by simp only [norm_mul, Complex.norm_natCast, norm_pow]; push_cast; ring]
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)

private lemma coeff_le_one_injOn {f : ℂ → ℂ} {S : ℝ}
    (hf : IsNormalizedHarmonicZero f) (hS : S ≤ 1)
    (hsum : HasSum (fun n : ℕ ↦ (n + 2 : ℝ) *
      (‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖ +
        ‖taylorCoeffZero (harmonicCoAnalyticPart f) (n + 2)‖)) S) :
    Set.InjOn f (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_contra hne
  have hharm := (isNormalizedHarmonic_iff.mp (isNormalizedHarmonicZero_iff.mp hf).1).1
  obtain ⟨hh_an, hg_an, _, heq⟩ := harmonicParts_spec hharm
  let r : ℝ := max ‖z₁‖ ‖z₂‖; let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂
  have hr_lt : r < 1 := max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
  have hγ_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ r := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, h1t, le_max_left ‖z₁‖ ‖z₂‖, le_max_right ‖z₁‖ ‖z₂‖]
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦
    mem_ball_zero_iff.mpr ((hγ_norm t ht).trans_lt hr_lt)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (z₂ - z₁) t := fun t ↦
    ((by simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).ofReal_comp.mul_const z₁ :
        HasDerivAt _ (-z₁) t).add
      (by simpa using (hasDerivAt_id t).ofReal_comp.mul_const z₂)).congr_deriv (by ring)
  let δ : ℝ → ℂ := fun t ↦ f (γ t) - γ t
  let δ' : ℝ → ℂ := fun t ↦ (deriv (harmonicAnalyticPart f) (γ t) - 1) * (z₂ - z₁) +
    conj (deriv (harmonicCoAnalyticPart f) (γ t) * (z₂ - z₁))
  have hδ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt δ (δ' t) t := fun t ht ↦ by
    have hev : δ =ᶠ[𝓝 t] fun s ↦ (harmonicAnalyticPart f (γ s) - γ s) +
        Complex.conjCLE (harmonicCoAnalyticPart f (γ s)) := by
      filter_upwards [(isOpen_ball.preimage (by continuity : Continuous γ)).mem_nhds
        (hγ_ball t ht)] with s hs
      dsimp only [δ]; rw [heq (γ s) hs, Complex.conjCLE_apply]; ring
    have hcomp (φ : ℂ → ℂ) (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1)) :
        HasDerivAt (fun s : ℝ ↦ φ (γ s)) (deriv φ (γ t) * (z₂ - z₁)) t :=
      ((hφ (γ t) (hγ_ball t ht)).differentiableAt.hasDerivAt.scomp t (hγ_deriv t)).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    have hconj := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
      (hcomp _ hg_an)).congr_deriv (Complex.conjCLE_apply _)
    exact ((((hcomp _ hh_an).sub (hγ_deriv t)).add hconj).congr_deriv
      (by dsimp only [δ']; ring)).congr_of_eventuallyEq hev
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun t ht ↦ (hδ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hδ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ ((norm_add_le _ _).trans_eq (by rw [norm_conj, norm_mul, norm_mul]; ring)).trans
      (mul_le_mul_of_nonneg_right ((coeff_le_one_deriv_bound hf hS hsum
        (hγ_ball t (Set.Ico_subset_Icc_self ht))).trans (hγ_norm t (Set.Ico_subset_Icc_self ht)))
        (norm_nonneg _)))
    1 ⟨zero_le_one, le_rfl⟩
  rw [show δ 1 - δ 0 = -(z₂ - z₁) by
    simp only [δ, γ, sub_self, sub_zero, ofReal_zero, zero_mul, ofReal_one, one_mul, zero_add,
      add_zero, hfeq]; ring, norm_neg, sub_zero, mul_one] at hmv
  have hr_ge : 1 ≤ r := le_of_mul_le_mul_right (by simpa using hmv)
    (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  linarith

private lemma coeff_le_one_polarization_pos {f : ℂ → ℂ} {S : ℝ}
    (hf : IsNormalizedHarmonicZero f) (hS : S ≤ 1)
    (hsum : HasSum (fun n : ℕ ↦ (n + 2 : ℝ) *
      (‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖ +
        ‖taylorCoeffZero (harmonicCoAnalyticPart f) (n + 2)‖)) S)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    0 < (conj z * (conj (deriv (harmonicAnalyticPart f) z) * f z -
      conj (deriv (harmonicCoAnalyticPart f) z) * conj (f z))).re := by
  let h := harmonicAnalyticPart f; let g := harmonicCoAnalyticPart f
  have hfH := (isNormalizedHarmonicZero_iff.mp hf).1
  have hh := hfH.isNormalizedAnalytic_analyticPart; have hg := hfH.differentiableOn_coAnalyticPart
  have hfz : f z = h z + conj (g z) :=
    (harmonicParts_spec (isNormalizedHarmonic_iff.mp hfH).1).2.2.2 z hz
  let A : ℂ := z * deriv h z - conj (z * deriv g z); let B : ℂ := f z
  rw [show (conj z * (conj (deriv h z) * f z - conj (deriv g z) * conj (f z))).re =
      (conj A * B).re by
    simp only [A, B, map_sub, map_mul, conj_conj, mul_sub, sub_mul, sub_re, mul_re, mul_im,
      conj_re, conj_im]; ring]
  have hpol : ‖A + B‖ ^ 2 - ‖A - B‖ ^ 2 = 4 * (conj A * B).re := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, conj_re, conj_im]; ring
  have hsum_h : HasSum (fun n : ℕ ↦ taylorCoeffZero h (n + 2) * z ^ (n + 2)) (h z - z) := by
    simpa [hh.deriv_zero] using hasSum_shift_two hh.differentiableOn hh.map_zero hz
  have hsum_g : HasSum (fun n : ℕ ↦ taylorCoeffZero g (n + 2) * z ^ (n + 2)) (g z) := by
    simpa [hf.deriv_coAnalyticPart_zero] using hasSum_shift_two hg hfH.coAnalyticPart_zero hz
  have hsum_zh' : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * taylorCoeffZero h (n + 2) * z ^ (n + 2))
      (z * deriv h z - z) := by
    simpa [hh.deriv_zero, mul_sub, mul_one] using hasSum_z_deriv_shift_one hh.differentiableOn hz
  have hsum_zg' : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * taylorCoeffZero g (n + 2) * z ^ (n + 2))
      (z * deriv g z) := by
    simpa [hf.deriv_coAnalyticPart_zero, sub_zero] using hasSum_z_deriv_shift_one hg hz
  let u₁ : ℕ → ℂ := fun n ↦ ((n + 3 : ℝ) : ℂ) * taylorCoeffZero h (n + 2) * z ^ (n + 2) -
    ((n + 1 : ℝ) : ℂ) * conj (taylorCoeffZero g (n + 2) * z ^ (n + 2))
  let u₂ : ℕ → ℂ := fun n ↦ ((n + 1 : ℝ) : ℂ) * taylorCoeffZero h (n + 2) * z ^ (n + 2) -
    ((n + 3 : ℝ) : ℂ) * conj (taylorCoeffZero g (n + 2) * z ^ (n + 2))
  have hsum_u₁ : HasSum u₁ (A + B - 2 * z) :=
    ((show (z * deriv h z - z + (h z - z)) - conj (z * deriv g z - g z) = A + B - 2 * z by
      dsimp only [A, B]; rw [hfz, map_sub]; ring) ▸ (hsum_zh'.add hsum_h).sub
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum (hsum_zg'.sub hsum_g))).congr_fun fun n ↦ by
        simp only [u₁, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_sub, map_mul,
          map_natCast]; push_cast; ring
  have hsum_u₂ : HasSum u₂ (A - B) :=
    ((show (z * deriv h z - z - (h z - z)) - conj (z * deriv g z + g z) = A - B by
      dsimp only [A, B]; rw [hfz, map_add]; ring) ▸ (hsum_zh'.sub hsum_h).sub
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum (hsum_zg'.add hsum_g))).congr_fun fun n ↦ by
        simp only [u₂, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_add, map_mul,
          map_natCast]; push_cast; ring
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnorm_le := norm_tsum_add_norm_tsum_le hsum_u₁ hsum_u₂ (hsum.mul_left (2 * ‖z‖ ^ 2))
    fun n ↦ by
      have hbd (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
          ‖(c₁ : ℂ) * taylorCoeffZero h (n + 2) * z ^ (n + 2) -
            (c₂ : ℂ) * conj (taylorCoeffZero g (n + 2) * z ^ (n + 2))‖ ≤
            (c₁ * ‖taylorCoeffZero h (n + 2)‖ + c₂ * ‖taylorCoeffZero g (n + 2)‖) *
              ‖z‖ ^ (n + 2) := (norm_sub_le _ _).trans_eq (by
        simp only [norm_mul, Complex.norm_real, norm_pow, norm_conj,
          Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]; ring)
      have h1 := hbd (n + 3) (n + 1) (by positivity) (by positivity)
      have h2 := hbd (n + 1) (n + 3) (by positivity) (by positivity)
      have hpow2 : ‖z‖ ^ (n + 2) ≤ ‖z‖ ^ 2 := by
        rw [add_comm n 2, pow_add]
        exact mul_le_of_le_one_right (sq_nonneg ‖z‖) (pow_le_one₀ (norm_nonneg z) hz_lt.le)
      calc ‖u₁ n‖ + ‖u₂ n‖
          ≤ 2 * ((n + 2 : ℝ) * (‖taylorCoeffZero h (n + 2)‖ +
              ‖taylorCoeffZero g (n + 2)‖)) * ‖z‖ ^ (n + 2) := by dsimp only [u₁, u₂]; linarith
        _ ≤ 2 * ‖z‖ ^ 2 * ((n + 2 : ℝ) * (‖taylorCoeffZero h (n + 2)‖ +
              ‖taylorCoeffZero g (n + 2)‖)) :=
            (mul_le_mul_of_nonneg_left hpow2 (by positivity)).trans_eq (by ring)
  have h2S : 2 * ‖z‖ ^ 2 * S ≤ 2 * ‖z‖ ^ 2 := mul_le_of_le_one_right (by positivity) hS
  have htri : 2 * ‖z‖ ≤ ‖A + B‖ + ‖A + B - 2 * z‖ := by
    simpa [norm_mul, Complex.norm_ofNat, sub_sub_cancel] using norm_sub_le (A + B) (A + B - 2 * z)
  have hprod : 0 < 2 * ‖z‖ * (1 - ‖z‖) :=
    mul_pos (mul_pos two_pos (norm_pos_iff.mpr hz0)) (sub_pos.mpr hz_lt)
  have hlt : ‖A - B‖ < ‖A + B‖ := by linarith
  have hsq_lt : ‖A - B‖ ^ 2 < ‖A + B‖ ^ 2 := by nlinarith [norm_nonneg (A - B)]
  linarith

private lemma coeff_le_one_invFunOn_mem_closedBall {f : ℂ → ℂ} {S : ℝ}
    (hf : IsNormalizedHarmonicZero f) (hf_inj : Set.InjOn f (Metric.ball 0 1))
    (hf_sp : IsSensePreservingOn f (Metric.ball 0 1)) (hS : S ≤ 1)
    (hsum : HasSum (fun n : ℕ ↦ (n + 2 : ℝ) *
      (‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖ +
        ‖taylorCoeffZero (harmonicCoAnalyticPart f) (n + 2)‖)) S)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hw₀ : f z₀ ≠ 0) {t : ℝ} (ht_pos : 0 < t)
    (hseg : ∀ s ∈ Set.Icc t 1, (s : ℂ) * f z₀ ∈ f '' Metric.ball 0 1)
    {s : ℝ} (hs : s ∈ Set.Icc t 1) :
    Function.invFunOn f (Metric.ball 0 1) ((s : ℂ) * f z₀) ∈ Metric.closedBall (0 : ℂ) ‖z₀‖ := by
  let w₀ : ℂ := f z₀; let hInv : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  let u : ℝ → ℂ := fun τ ↦ hInv ((τ : ℂ) * w₀); let ψ : ℝ → ℝ := fun τ ↦ normSq (u τ)
  let h := harmonicAnalyticPart f; let g := harmonicCoAnalyticPart f
  obtain ⟨hf_harm, hf0, _⟩ := isNormalizedHarmonic_iff.mp (isNormalizedHarmonicZero_iff.mp hf).1
  have hψ_d : ∀ τ ∈ Set.Icc t 1, HasDerivAt ψ (2 * (conj (u τ) *
      ((conj (deriv h (u τ)) * w₀ - conj (deriv g (u τ)) * conj w₀) /
        (complexJacobian f (u τ) : ℂ))).re) τ := fun τ hτ ↦ by
    have hu_mem : u τ ∈ Metric.ball (0 : ℂ) 1 := Function.invFunOn_mem (hseg τ hτ)
    obtain ⟨_, hJ_eq, hJ_ne, hstrict⟩ := hasStrictFDerivAt_wirtinger hf_harm hf_sp hu_mem
    have hinv : HasFDerivAt hInv
        ((wirtingerCLE (deriv h (u τ)) (conj (deriv g (u τ))) hJ_ne).symm : ℂ →L[ℝ] ℂ)
        ((τ : ℂ) * w₀) := Function.invFunOn_eq (hseg τ hτ) ▸ (hstrict.to_local_left_inverse
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu_mem)
        fun _ hx ↦ hf_inj.leftInvOn_invFunOn hx)).hasFDerivAt
    have hu_d := hinv.comp_hasDerivAt τ (by simpa using (hasDerivAt_id τ).ofReal_comp.mul_const w₀)
    rw [ContinuousLinearEquiv.coe_coe, wirtingerCLE_symm_apply, ← hJ_eq] at hu_d
    exact hasDerivAt_normSq_comp_real hu_d
  have hψ'_pos : ∀ τ ∈ Set.Icc t 1, 0 < 2 * (conj (u τ) *
      ((conj (deriv h (u τ)) * w₀ - conj (deriv g (u τ)) * conj w₀) /
        (complexJacobian f (u τ) : ℂ))).re := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := ht_pos.trans_le hτ.1
    have hτ_ne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ_pos.ne'
    have hu_mem : u τ ∈ Metric.ball (0 : ℂ) 1 := Function.invFunOn_mem (hseg τ hτ)
    have hfu : f (u τ) = (τ : ℂ) * w₀ := Function.invFunOn_eq (hseg τ hτ)
    have hu_ne : u τ ≠ 0 := fun h0 ↦
      (by rw [hfu]; exact mul_ne_zero hτ_ne hw₀ : f (u τ) ≠ 0) (by rw [h0, hf0])
    have hJ_pos : 0 < complexJacobian f (u τ) :=
      (complexJacobian_pos_iff_norm_lt f (u τ)).mpr (hf_sp (u τ) hu_mem)
    have hpol := coeff_le_one_polarization_pos hf hS hsum hu_mem hu_ne
    have hfac : conj (u τ) * ((conj (deriv h (u τ)) * w₀ - conj (deriv g (u τ)) * conj w₀) /
          (complexJacobian f (u τ) : ℂ)) =
        (((τ * complexJacobian f (u τ))⁻¹ : ℝ) : ℂ) * (conj (u τ) *
          (conj (deriv h (u τ)) * f (u τ) - conj (deriv g (u τ)) * conj (f (u τ)))) := by
      rw [show w₀ = f (u τ) / (τ : ℂ) by rw [hfu, mul_div_cancel_left₀ _ hτ_ne], map_div₀,
        conj_ofReal, ofReal_inv, ofReal_mul]; field_simp [hτ_ne, ofReal_ne_zero.mpr hJ_pos.ne']
    rw [hfac, re_ofReal_mul]
    exact mul_pos two_pos (mul_pos (inv_pos.mpr (mul_pos hτ_pos hJ_pos)) hpol)
  have hψ_le : ψ s ≤ ψ 1 := by
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt; · exact le_rfl
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ hs_lt
      (fun τ hτ ↦ (hψ_d τ ⟨hs.1.trans hτ.1, hτ.2⟩).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ hψ_d τ ⟨hs.1.trans hτ.1.le, hτ.2.le⟩)
    have hc_pos := hψ'_pos c ⟨hs.1.trans hc.1.le, hc.2.le⟩
    rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hs_lt)] at hc_pos; linarith
  have hu1 : u 1 = z₀ := by simpa [u, hInv, w₀] using hf_inj.leftInvOn_invFunOn hz₀
  have hsq : ‖u s‖ ^ 2 ≤ ‖z₀‖ ^ 2 := by simpa only [ψ, hu1, normSq_eq_norm_sq] using hψ_le
  rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg (u s), norm_nonneg z₀]

/-- **Avci–Złotkiewicz harmonic starlikeness criterion**: if a normalized harmonic mapping
`f` with vanishing co-analytic derivative at `0` satisfies
`∑' n, (n + 2) * (‖a_{n+2}‖ + ‖b_{n+2}‖) ≤ 1`, then `f` is harmonic starlike on the open unit
disk. -/
theorem isHarmonicStarlike_of_hasSum_coeff_le_one {S : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) (hS : S ≤ 1)
    (hsum : HasSum (fun n : ℕ ↦ (n + 2 : ℝ) *
      (‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖ +
        ‖taylorCoeffZero (harmonicCoAnalyticPart f) (n + 2)‖)) S) :
    IsHarmonicStarlike f := by
  have hfH := (isNormalizedHarmonicZero_iff.mp hf).1
  obtain ⟨hf_harm, hf0, _⟩ := isNormalizedHarmonic_iff.mp hfH
  have hf_sp : IsSensePreservingOn f (Metric.ball 0 1) := fun z hz ↦ by
    rw [planarWirtingerDeriv_eq_deriv_harmonicAnalyticPart hf_harm hz,
      planarWirtingerDerivBar_eq_conj_deriv_harmonicCoAnalyticPart hf_harm hz, norm_conj]
    have hbd := coeff_le_one_deriv_bound hf hS hsum hz
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have htri : 1 ≤ ‖deriv (harmonicAnalyticPart f) z‖ +
        ‖deriv (harmonicAnalyticPart f) z - 1‖ := by
      simpa [sub_sub_cancel] using
        norm_sub_le (deriv (harmonicAnalyticPart f) z) (deriv (harmonicAnalyticPart f) z - 1)
    linarith
  have hf_inj : Set.InjOn f (Metric.ball 0 1) := coeff_le_one_injOn hf hS hsum
  let W : Set ℂ := f '' Metric.ball 0 1
  have hW_open : IsOpen W := isOpen_iff_mem_nhds.mpr fun w ⟨z, hz, hw⟩ ↦ by
    subst hw; obtain ⟨_, _, hJ_ne, hstrict⟩ := hasStrictFDerivAt_wirtinger hf_harm hf_sp hz
    let e := wirtingerCLE (deriv (harmonicAnalyticPart f) z)
      (conj (deriv (harmonicCoAnalyticPart f) z)) hJ_ne
    filter_upwards [hstrict.localInverse_tendsto (isOpen_ball.mem_nhds hz),
      hstrict.eventually_right_inverse] with y hy_mem hy_inv
    exact ⟨hstrict.localInverse f e z y, hy_mem, hy_inv⟩
  have h0W : (0 : ℂ) ∈ W := ⟨0, mem_ball_self one_pos, hf0⟩
  refine ⟨hfH, hf_inj, hf_sp, ?_⟩
  rintro _ ⟨z₀, hz₀, rfl⟩ a b ha hb hab
  simp only [smul_zero, zero_add, Complex.real_smul]
  have hb_le : b ≤ 1 := by linarith
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · rw [ofReal_zero, zero_mul]; exact h0W
  by_cases hw₀ : f z₀ = 0; · rw [hw₀, mul_zero]; exact h0W
  set w₀ : ℂ := f z₀; have hr_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let T : Set (Ioc (0 : ℝ) 1) := {t | ∀ s ∈ Set.Icc (t : ℝ) 1, (s : ℂ) * w₀ ∈ W}
  have h1_mem : (⟨1, zero_lt_one, le_rfl⟩ : Ioc (0 : ℝ) 1) ∈ T := fun s hs ↦ by
    obtain rfl : s = 1 := le_antisymm hs.2 hs.1
    rw [ofReal_one, one_mul]; exact mem_image_of_mem f hz₀
  have hT_open : IsOpen T := isOpen_iff_mem_nhds.mpr fun t ht ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (hW_open.preimage (continuous_ofReal.mul continuous_const)) t (ht t ⟨le_rfl, t.2.2⟩)
    filter_upwards [(continuous_subtype_val.tendsto t).eventually
      (Metric.ball_mem_nhds (t : ℝ) hδ)] with t' ht' s hs
    by_cases hts : (t : ℝ) ≤ s; · exact ht s ⟨hts, hs.2⟩
    · push Not at hts; refine hball ?_
      have ht'_dist : |((t' : ℝ) - (t : ℝ))| < δ := by simpa [Real.dist_eq] using ht'
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hts)]
      linarith [le_abs_self ((t' : ℝ) - (t : ℝ)), neg_le_abs ((t' : ℝ) - (t : ℝ)), hs.1]
  have hT_closed : IsClosed T := isSeqClosed_iff_isClosed.mp fun seq t₀ hseq hlim s hs ↦ by
    let sn : ℕ → ℝ := fun n ↦ max s (seq n : ℝ)
    have hsn_mem (n) : sn n ∈ Set.Icc (seq n : ℝ) 1 := ⟨le_max_right _ _, max_le hs.2 (seq n).2.2⟩
    obtain ⟨zstar, hzstar_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) ‖z₀‖).tendsto_subseq fun n ↦
        coeff_le_one_invFunOn_mem_closedBall hf hf_inj hf_sp hS hsum hz₀ hw₀
          (seq n).2.1 (hseq n) (hsn_mem n)
    have hzstar_B : zstar ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr_lt hzstar_mem
    have hsn_lim : Tendsto sn atTop (𝓝 s) := by
      simpa [max_eq_left hs.1] using
        (tendsto_const_nhds (x := s)).max ((continuous_subtype_val.tendsto t₀).comp hlim)
    have heq : (s : ℂ) * w₀ = f zstar := tendsto_nhds_unique
      (((continuous_ofReal.mul continuous_const).tendsto s).comp
        (hsn_lim.comp hφ_mono.tendsto_atTop))
      ((((hf_harm zstar hzstar_B).1.continuousAt.tendsto).comp hφ_lim).congr fun k ↦
        Function.invFunOn_eq (hseq (φ k) (sn (φ k)) (hsn_mem (φ k))))
    exact heq ▸ mem_image_of_mem f hzstar_B
  have hconn := Subtype.connectedSpace (isConnected_Ioc (a := (0 : ℝ)) (b := 1) zero_lt_one)
  have hT_univ : T = Set.univ :=
    IsClopen.eq_univ ⟨hT_closed, hT_open⟩ ⟨⟨1, zero_lt_one, le_rfl⟩, h1_mem⟩
  exact (show (⟨b, hb_pos, hb_le⟩ : Ioc (0 : ℝ) 1) ∈ T from hT_univ ▸ mem_univ _) b ⟨le_rfl, hb_le⟩

/-- `tsum` form of the Avci–Złotkiewicz harmonic starlikeness criterion. -/
theorem isHarmonicStarlike_of_tsum_coeff_le_one {f : ℂ → ℂ} (hf : IsNormalizedHarmonicZero f)
    (hsumm : Summable (fun n : ℕ ↦
      if 2 ≤ n then (n : ℝ) *
        (‖taylorCoeffZero (harmonicAnalyticPart f) n‖ +
          ‖taylorCoeffZero (harmonicCoAnalyticPart f) n‖) else 0))
    (hle : (∑' n : ℕ,
      if 2 ≤ n then (n : ℝ) *
        (‖taylorCoeffZero (harmonicAnalyticPart f) n‖ +
          ‖taylorCoeffZero (harmonicCoAnalyticPart f) n‖) else 0) ≤ 1) :
    IsHarmonicStarlike f := by
  let u : ℕ → ℝ := fun n ↦ if 2 ≤ n then (n : ℝ) *
    (‖taylorCoeffZero (harmonicAnalyticPart f) n‖ + ‖taylorCoeffZero (harmonicCoAnalyticPart f) n‖)
    else 0
  have hsum := (hasSum_nat_add_iff' (f := u) 2).mpr hsumm.hasSum
  rw [show ∑ i ∈ Finset.range 2, u i = 0 by simp [Finset.sum_range_succ, u], sub_zero] at hsum
  exact isHarmonicStarlike_of_hasSum_coeff_le_one hf hle (hsum.congr_fun fun n ↦ by simp [u])

end AvciZlotkiewicz

/-! ### Hypergeometric radius equation and root existence/uniqueness -/

section HypergeometricRadius

/-- The hypergeometric equation function
`H(r) = 2 * M * r * ₂F₁(1, 1 / α; 1 + 1 / α; r) - 1` whose unique root in `(0, 1)` gives the
radius of harmonic starlikeness for `IsClassDH0 α M`. -/
@[expose] noncomputable def starlikenessEq (α M r : ℝ) : ℝ :=
  2 * M * r * ordinaryHypergeometric 1 (1 / α) (1 + 1 / α) r - 1

/-- Function-level unfolding of `starlikenessEq`. -/
theorem starlikenessEq_def (α M : ℝ) :
    starlikenessEq α M =
      fun r ↦ 2 * M * r * ordinaryHypergeometric 1 (1 / α) (1 + 1 / α) r - 1 := rfl

/-- Pointwise evaluation of `starlikenessEq`. -/
@[simp, grind =]
theorem starlikenessEq_apply (α M r : ℝ) :
    starlikenessEq α M r =
      2 * M * r * ordinaryHypergeometric 1 (1 / α) (1 + 1 / α) r - 1 := rfl

/-- Value of `starlikenessEq` at the origin `r = 0`. -/
theorem starlikenessEq_zero (α M : ℝ) : starlikenessEq α M 0 = -1 := by simp [starlikenessEq_apply]

private lemma starlikenessWeight_eq {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (n + 2 : ℝ) / ((n + 2 : ℝ) + ((n + 2 : ℝ) ^ 2 - 2 * (n + 2 : ℝ)) * α) =
      1 / (1 + (n : ℝ) * α) := by
  rw [show (n + 2 : ℝ) + ((n + 2 : ℝ) ^ 2 - 2 * (n + 2 : ℝ)) * α =
      (n + 2 : ℝ) * (1 + (n : ℝ) * α) by ring]
  field_simp [show (0 : ℝ) < 1 + (n : ℝ) * α by positivity, show (n + 2 : ℝ) ≠ 0 by positivity]

private lemma ascPochhammer_div_succ {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / α) / (ascPochhammer ℝ n).eval (1 + 1 / α) =
      1 / (1 + (n : ℝ) * α) := by
  have hpoch_pos : 0 < (ascPochhammer ℝ n).eval (1 + 1 / α) := by
    induction n with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
  have h1 : (ascPochhammer ℝ (n + 1)).eval (1 / α) =
      (1 / α) * (ascPochhammer ℝ n).eval (1 + 1 / α) := by
    have hcomp : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hcomp,
      ascPochhammer_eval_comp]; simp [add_comm]
  have heq := h1.symm.trans (ascPochhammer_succ_eval n (1 / α))
  rw [div_eq_iff hpoch_pos.ne']
  calc (ascPochhammer ℝ n).eval (1 / α)
      = (1 / α) * (ascPochhammer ℝ n).eval (1 + 1 / α) / (1 / α + n) := by
        rw [heq, mul_div_cancel_right₀ _ (by positivity)]
    _ = (1 / (1 + (n : ℝ) * α)) * (ascPochhammer ℝ n).eval (1 + 1 / α) := by
        field_simp [hα.ne', show (0 : ℝ) < 1 + (n : ℝ) * α by positivity]

/-- Exact power-series expansion of `starlikenessEq α M r + 1` on `|r| < 1`. -/
theorem hasSum_starlikenessEq_add_one {α : ℝ} (hα : 0 < α) (M : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℝ) /
        ((n + 2 : ℝ) + ((n + 2 : ℝ) ^ 2 - 2 * (n + 2 : ℝ)) * α)) * (2 * M) * r ^ (n + 1))
      (2 * M * r * ordinaryHypergeometric 1 (1 / α) (1 + 1 / α) r) := by
  refine ((hasSum_ordinaryHypergeometric (1 : ℝ) (1 / α) (1 + 1 / α)
    (by simpa [Real.norm_eq_abs] using hr)).mul_left (2 * M * r)).congr_fun fun n ↦ ?_
  have hcoeff : ordinaryHypergeometricCoefficient (1 : ℝ) (1 / α) (1 + 1 / α) n =
      1 / (1 + (n : ℝ) * α) := by
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    rw [mul_assoc, ← div_eq_mul_inv ((ascPochhammer ℝ n).eval (1 / α)), ascPochhammer_div_succ hα n]
    field_simp [show (0 : ℝ) < (n.factorial : ℝ) from Nat.cast_pos.mpr n.factorial_pos]
  rw [hcoeff, starlikenessWeight_eq hα n, pow_succ']; ring

/-- Differentiability of `starlikenessEq α M` on `|r| < 1` for `0 < α`. -/
theorem hasDerivAt_starlikenessEq {α : ℝ} (hα : 0 < α) (M : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (starlikenessEq α M)
      (2 * M * ordinaryHypergeometric 1 (1 / α) (1 + 1 / α) r +
        2 * M * r * (1 / (α + 1) *
          ordinaryHypergeometric 2 (1 / α + 1) (1 + 1 / α + 1) r)) r := by
  have hc : ∀ n : ℕ, (1 + 1 / α) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  have hF := hasDerivAt_ordinaryHypergeometric (1 : ℝ) (1 / α) hc
    (by simpa [Real.norm_eq_abs] using hr)
  refine ((((hasDerivAt_id r).const_mul (2 * M)).mul hF).sub_const (1 : ℝ)).congr_deriv ?_
  rw [show (1 : ℝ) * (1 / α) / (1 + 1 / α) = 1 / (α + 1) by field_simp [hα.ne'],
    one_add_one_eq_two]
  simp only [id_eq, mul_one]

/-- Continuity of `starlikenessEq α M` on any closed subinterval `Set.Icc 0 b` with `b < 1`. -/
theorem continuousOn_starlikenessEq {α : ℝ} (hα : 0 < α) (M : ℝ) {b : ℝ} (hb : b < 1) :
    ContinuousOn (starlikenessEq α M) (Set.Icc 0 b) := fun r hr ↦
  (hasDerivAt_starlikenessEq hα M
    (abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)).continuousAt.continuousWithinAt

/-- Strict monotonicity of `starlikenessEq α M` on `Set.Ico (0 : ℝ) 1` for `0 < M` and `0 < α`. -/
theorem strictMonoOn_starlikenessEq {α M : ℝ} (hM : 0 < M) (hα : 0 < α) :
    StrictMonoOn (starlikenessEq α M) (Set.Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hs (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :=
    (hasSum_starlikenessEq_add_one hα M (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩)).congr_fun
      fun n ↦ by rw [starlikenessWeight_eq hα n]
  have htsum_lt := Summable.tsum_lt_tsum_of_nonneg (i := 0)
    (fun n ↦ mul_nonneg (by positivity) (pow_nonneg hr₁.1 (n + 1)))
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.1 hlt.le (n + 1)) (by positivity))
    (by
      have hpos : 0 < 1 / (1 + ((0 : ℕ) : ℝ) * α) * (2 * M) := by positivity
      simpa using mul_lt_mul_of_pos_left hlt hpos)
    (hs r₂ hr₂).summable
  rw [(hs r₁ hr₁).tsum_eq, (hs r₂ hr₂).tsum_eq] at htsum_lt
  simp only [starlikenessEq_apply]; linarith

/-- For `M > 0` and `α ∈ (0, 1]`, there exists `r ∈ (0, 1)` where `starlikenessEq α M r > 0`. -/
theorem exists_pos_starlikenessEq {α M : ℝ} (hM : 0 < M) (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, 0 < starlikenessEq α M r := by
  have hα_pos : 0 < α := hα.1
  obtain ⟨N, hN⟩ :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (1 / M)).exists
  have hpow_lim : Tendsto (fun r : ℝ ↦ r ^ N) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa only [one_pow] using
      ((continuous_pow N : Continuous fun r : ℝ ↦ r ^ N).continuousAt (x := 1)).tendsto.mono_left
        nhdsWithin_le_nhds
  have hIoo : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨r, hr_mem, hr_pow⟩ :=
    (hIoo.and (hpow_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).exists
  have hr0 : 0 ≤ r := hr_mem.1.le
  refine ⟨r, hr_mem, ?_⟩
  have hsum := (hasSum_starlikenessEq_add_one hα_pos M
    (abs_lt.mpr ⟨by linarith [hr_mem.1], hr_mem.2⟩)).congr_fun
      fun n ↦ by rw [starlikenessWeight_eq hα_pos n]
  have hpartial := hsum.tsum_eq ▸ hsum.summable.sum_le_tsum (Finset.range N) fun k _ ↦ by positivity
  have hterm_ge : ∀ k ∈ Finset.range N,
      M * (1 / ((k : ℝ) + 1)) ≤ (1 / (1 + (k : ℝ) * α)) * (2 * M) * r ^ (k + 1) := fun k hk ↦ by
    have hpow_ge : (1 / 2 : ℝ) ≤ r ^ (k + 1) :=
      hr_pow.le.trans (pow_le_pow_of_le_one hr0 hr_mem.2.le (Finset.mem_range.mp hk))
    have hweight_ge : 1 / ((k : ℝ) + 1) ≤ 1 / (1 + (k : ℝ) * α) := by
      rw [one_div, one_div]
      exact inv_anti₀ (by positivity) (by nlinarith [hα.2, Nat.cast_nonneg (α := ℝ) k])
    calc M * (1 / ((k : ℝ) + 1)) = (1 / ((k : ℝ) + 1)) * (2 * M) * (1 / 2) := by ring
      _ ≤ (1 / (1 + (k : ℝ) * α)) * (2 * M) * r ^ (k + 1) := by gcongr
  have hsum_ge : 1 < ∑ k ∈ Finset.range N, (1 / (1 + (k : ℝ) * α)) * (2 * M) * r ^ (k + 1) :=
    (show 1 < M * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) by
      simpa [hM.ne'] using mul_lt_mul_of_pos_left hN hM).trans_le
      (by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_ge)
  rw [starlikenessEq_apply]; linarith

/-- Existence and uniqueness of the positive root `r₁ ∈ (0, 1)` of `starlikenessEq α M r = 0`
for `M > 0` and `α ∈ (0, 1]`. -/
theorem exists_unique_starlikenessRadius {α M : ℝ} (hM : 0 < M)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∃! r₁ : ℝ, r₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ starlikenessEq α M r₁ = 0 := by
  obtain ⟨b, hb_mem, hb_pos⟩ := exists_pos_starlikenessEq hM hα
  have h0_mem : (0 : ℝ) ∈ Set.Icc (starlikenessEq α M 0) (starlikenessEq α M b) := by
    rw [starlikenessEq_zero]; exact ⟨by norm_num, hb_pos.le⟩
  obtain ⟨r₁, hr₁_cc, hr₁_root⟩ :=
    intermediate_value_Icc hb_mem.1.le (continuousOn_starlikenessEq hα.1 M hb_mem.2) h0_mem
  have hr₁_mem : r₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hr₁_cc.1 (by rintro rfl; simp at hr₁_root),
      (lt_of_le_of_ne hr₁_cc.2 (by rintro rfl; linarith)).trans hb_mem.2⟩
  refine ⟨r₁, ⟨hr₁_mem, hr₁_root⟩, fun r₂ ⟨hr₂_mem, hr₂_root⟩ ↦
    (strictMonoOn_starlikenessEq hM hα.1).injOn (Set.Ioo_subset_Ico_self hr₂_mem)
      (Set.Ioo_subset_Ico_self hr₁_mem) (hr₂_root.trans hr₁_root.symm)⟩

/-- Monotonicity bound: if `r₁ ∈ (0, 1)` is the root of `starlikenessEq α M r₁ = 0`, then
`starlikenessEq α M r ≤ 0` for all `r ∈ Set.Icc 0 r₁`. -/
theorem starlikenessEq_le_zero_of_le {α M r₁ r : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1) (hroot : starlikenessEq α M r₁ = 0)
    (hr0 : 0 ≤ r) (hr : r ≤ r₁) : starlikenessEq α M r ≤ 0 := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · exact hroot.le
  · linarith [strictMonoOn_starlikenessEq hM hα ⟨hr0, hr_lt.trans hr₁.2⟩ ⟨hr₁.1.le, hr₁.2⟩ hr_lt]

end HypergeometricRadius

/-! ### Harmonic dilation and radius of harmonic starlikeness -/

section StarlikenessRadius

/-- The dilation `f_r(z) = f(r * z) / r` of a planar mapping `f : ℂ → ℂ` by `r : ℝ`. -/
@[expose] noncomputable def harmonicDilate (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f ((r : ℂ) * z) / (r : ℂ)

/-- Function-level unfolding of `harmonicDilate`. -/
theorem harmonicDilate_def (r : ℝ) (f : ℂ → ℂ) :
    harmonicDilate r f = fun z ↦ f ((r : ℂ) * z) / (r : ℂ) := rfl

/-- Pointwise evaluation of `harmonicDilate`. -/
@[simp, grind =]
theorem harmonicDilate_apply (r : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    harmonicDilate r f z = f ((r : ℂ) * z) / (r : ℂ) := rfl

private lemma scale_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  nlinarith [mem_ball_zero_iff.mp hz]

private lemma taylorCoeffZero_eq_dilate {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {ψ φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (heq : Set.EqOn ψ (fun z ↦ φ ((r : ℂ) * z) / (r : ℂ)) (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero ψ (n + 2) = taylorCoeffZero φ (n + 2) * (r : ℂ) ^ (n + 1) := by
  have hd : taylorCoeffZero (fun z ↦ φ ((r : ℂ) * z) / (r : ℂ)) (n + 2) =
      taylorCoeffZero φ (n + 2) * (r : ℂ) ^ (n + 2) / (r : ℂ) :=
    taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z ↦ φ ((r : ℂ) * z) / (r : ℂ))
      (a := fun m ↦ taylorCoeffZero φ m * (r : ℂ) ^ m / (r : ℂ)) (fun z hz ↦
        ((hasSum_taylorCoeffZero_mul_pow hφ (scale_mem_ball hr0 hr1 hz)).div_const
          (r : ℂ)).congr_fun fun m ↦ by rw [mul_pow]; ring) (n + 2)
  have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos))
  rw [taylorCoeffZero_def, hev.iteratedDeriv_eq, ← taylorCoeffZero_def, hd, pow_succ, mul_div_assoc,
    mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hr0.ne')]

private lemma eqOn_harmonicParts_harmonicDilate {r : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsNormalizedHarmonicZero (harmonicDilate r f) ∧
      Set.EqOn (harmonicAnalyticPart (harmonicDilate r f))
        (fun z ↦ harmonicAnalyticPart f ((r : ℂ) * z) / (r : ℂ)) (Metric.ball 0 1) ∧
      Set.EqOn (harmonicCoAnalyticPart (harmonicDilate r f))
        (fun z ↦ harmonicCoAnalyticPart f ((r : ℂ) * z) / (r : ℂ)) (Metric.ball 0 1) := by
  have hfH := (isNormalizedHarmonicZero_iff.mp hf).1
  have hh := hfH.isNormalizedAnalytic_analyticPart; have hg := hfH.differentiableOn_coAnalyticPart
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  let hr_part : ℂ → ℂ := fun z ↦ harmonicAnalyticPart f ((r : ℂ) * z) / (r : ℂ)
  let gr_part : ℂ → ℂ := fun z ↦ harmonicCoAnalyticPart f ((r : ℂ) * z) / (r : ℂ)
  have hhr_diff : DifferentiableOn ℂ hr_part (Metric.ball 0 1) :=
    (hh.differentiableOn.comp (differentiableOn_id.const_mul (r : ℂ))
      fun _ hz ↦ scale_mem_ball hr0 hr1 hz).div_const _
  have hgr_diff : DifferentiableOn ℂ gr_part (Metric.ball 0 1) :=
    (hg.comp (differentiableOn_id.const_mul (r : ℂ))
      fun _ hz ↦ scale_mem_ball hr0 hr1 hz).div_const _
  have hd_scale (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) :
      deriv (fun z ↦ φ ((r : ℂ) * z) / (r : ℂ)) 0 = deriv φ 0 := by
    have h0 : HasDerivAt φ (deriv φ 0) ((r : ℂ) * 0) := by
      rw [mul_zero]
      exact (hφ.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    simpa [hr_ne] using ((h0.comp 0 hlin).div_const (r : ℂ)).deriv
  have hdeq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      harmonicDilate r f z = hr_part z + conj (gr_part z) := fun z hz ↦ by
    have hspec := (harmonicParts_spec (isNormalizedHarmonic_iff.mp hfH).1).2.2.2
      ((r : ℂ) * z) (scale_mem_ball hr0 hr1 hz)
    simp only [harmonicDilate_apply, hr_part, gr_part, hspec, add_div, map_div₀, conj_ofReal]
  have hgr0 : gr_part 0 = 0 := by simp [gr_part, hfH.coAnalyticPart_zero]
  refine ⟨isNormalizedHarmonicZero_iff_exists.mpr ⟨hr_part, gr_part, isNormalizedAnalytic_iff.mpr
      ⟨hhr_diff, by simp [hr_part, hh.map_zero],
        (hd_scale _ hh.differentiableOn).trans hh.deriv_zero⟩,
      hgr_diff, hgr0, (hd_scale _ hg).trans hf.deriv_coAnalyticPart_zero, hdeq⟩,
    eqOn_harmonicParts hhr_diff hgr_diff hgr0 hdeq⟩

/-- **Dilation transfer**: if `0 < r` and `harmonicDilate r f` is harmonic starlike on the open
unit disk, then `f` is injective, sense-preserving, and maps `Metric.ball (0 : ℂ) r` onto a real
star-convex set with respect to `0`. -/
theorem IsHarmonicStarlike.subdisk_of_harmonicDilate {r : ℝ} {f : ℂ → ℂ} (hr0 : 0 < r)
    (hstar : IsHarmonicStarlike (harmonicDilate r f)) :
    Set.InjOn f (Metric.ball 0 r) ∧ IsSensePreservingOn f (Metric.ball 0 r) ∧
      StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 r) := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  have hdiv_mem {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r) : w / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (div_lt_one hr0).mpr (mem_ball_zero_iff.mp hw)
  have hmul_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [mem_ball_zero_iff.mp hz]
  refine ⟨?_, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ hfeq
    have hq := hstar.injOn (hdiv_mem hw₁) (hdiv_mem hw₂)
      (by simp only [harmonicDilate_apply, mul_div_cancel₀ _ hr_ne, hfeq])
    simpa [mul_div_cancel₀ _ hr_ne] using congrArg ((r : ℂ) * ·) hq
  · intro w hw
    have hz : w / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hdiv_mem hw
    have hharm_z := (isNormalizedHarmonic_iff.mp hstar.isNormalizedHarmonic).1 (w / (r : ℂ)) hz
    let L : ℂ →L[ℝ] ℂ := fderiv ℝ (harmonicDilate r f) (w / (r : ℂ))
    let Sinv : ℂ →L[ℝ] ℂ := r⁻¹ • ContinuousLinearMap.id ℝ ℂ
    have hSinv (ζ : ℂ) : Sinv ζ = ζ / (r : ℂ) := by
      simp [Sinv, Complex.real_smul, div_eq_inv_mul]
    have hf_eq : (fun ζ : ℂ ↦ r • harmonicDilate r f (Sinv ζ)) = f := by
      ext ζ; simp [hSinv ζ, Complex.real_smul, mul_div_cancel₀ _ hr_ne]
    have hL_eq : r • (L.comp Sinv) = L := by ext v; simp [Sinv, smul_smul, mul_inv_cancel₀ hr0.ne']
    have hfderiv_eq : fderiv ℝ f w = L := by
      have hL_at : HasFDerivAt (harmonicDilate r f) L (Sinv w) := by
        simpa [hSinv w] using (hharm_z.1.differentiableAt two_ne_zero).hasFDerivAt
      rw [← hf_eq]; exact (hL_eq ▸ (hL_at.comp w Sinv.hasFDerivAt).const_smul r).fderiv
    rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hfderiv_eq,
      ← planarWirtingerDeriv_eq_fderiv, ← planarWirtingerDerivBar_eq_fderiv]
    exact hstar.isSensePreservingOn (w / (r : ℂ)) hz
  · rintro _ ⟨w, hw, rfl⟩ a b ha hb hab
    have hsc := hstar.starConvex_image_ball (mem_image_of_mem _ (hdiv_mem hw)) ha hb hab
    simp only [smul_zero, zero_add, Complex.real_smul] at hsc ⊢
    obtain ⟨z', hz', hfz'⟩ := hsc
    refine ⟨(r : ℂ) * z', hmul_mem hz', ?_⟩
    rw [show f ((r : ℂ) * z') = (r : ℂ) * harmonicDilate r f z' by
        rw [harmonicDilate_apply, mul_div_cancel₀ _ hr_ne],
      hfz', harmonicDilate_apply, mul_div_cancel₀ _ hr_ne, mul_left_comm, mul_comm (r : ℂ),
      div_mul_cancel₀ _ hr_ne]

/-- **Radius of harmonic starlikeness (dilation form)**: for `M > 0`, `α ∈ (0, 1]`,
`f ∈ IsClassDH0 α M`, and any `0 < r ≤ r₁` where `r₁ ∈ (0, 1)` satisfies
`starlikenessEq α M r₁ = 0`, the dilated map `harmonicDilate r f` is harmonic starlike on the open
unit disk. -/
theorem IsClassDH0.isHarmonicStarlike_harmonicDilate {α M r₁ r : ℝ} {f : ℂ → ℂ}
    (hf : IsClassDH0 α M f) (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : starlikenessEq α M r₁ = 0) (hr0 : 0 < r) (hr : r ≤ r₁) :
    IsHarmonicStarlike (harmonicDilate r f) := by
  have hM : 0 < M := hf.1; have hα : α ∈ Set.Ioc (0 : ℝ) 1 := hf.2.1
  have hα_pos : 0 < α := hα.1; have hf0 : IsNormalizedHarmonicZero f := hf.2.2.1
  have hfH := (isNormalizedHarmonicZero_iff.mp hf0).1; have hr1 : r < 1 := hr.trans_lt hr₁.2
  obtain ⟨hfr0, heq_h, heq_g⟩ := eqOn_harmonicParts_harmonicDilate hf0 hr0 hr1.le
  let term : ℕ → ℝ := fun n ↦
    (n + 2 : ℝ) * (‖taylorCoeffZero (harmonicAnalyticPart (harmonicDilate r f)) (n + 2)‖ +
      ‖taylorCoeffZero (harmonicCoAnalyticPart (harmonicDilate r f)) (n + 2)‖)
  let maj : ℕ → ℝ := fun n ↦ (1 / (1 + (n : ℝ) * α)) * (2 * M) * r ^ (n + 1)
  have hmaj_sum := (hasSum_starlikenessEq_add_one hα_pos M
    (abs_lt.mpr ⟨by linarith, hr1⟩)).congr_fun fun n ↦ by rw [starlikenessWeight_eq hα_pos n]
  have hterm_le : ∀ n : ℕ, term n ≤ maj n := fun n ↦ by
    have hc_h := taylorCoeffZero_eq_dilate hr0 hr1.le
      hfH.isNormalizedAnalytic_analyticPart.differentiableOn heq_h n
    have hc_g := taylorCoeffZero_eq_dilate hr0 hr1.le hfH.differentiableOn_coAnalyticPart heq_g n
    have hcoeff := hf.norm_taylorCoeffZero_add_le (n := n + 2) (by omega)
    have hrpow : ‖(r : ℂ) ^ (n + 1)‖ = r ^ (n + 1) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rw [show ((n + 2 : ℕ) : ℝ) = (n + 2 : ℝ) by push_cast; ring,
      show (n + 2 : ℝ) + ((n + 2 : ℝ) ^ 2 - 2 * (n + 2 : ℝ)) * α =
        (n + 2 : ℝ) * (1 + (n : ℝ) * α) by ring] at hcoeff
    have hbd : (n + 2 : ℝ) * (‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖ +
        ‖taylorCoeffZero (harmonicCoAnalyticPart f) (n + 2)‖) ≤
        (1 / (1 + (n : ℝ) * α)) * (2 * M) := by
      calc _ ≤ (n + 2 : ℝ) * ((2 * M) / ((n + 2 : ℝ) * (1 + (n : ℝ) * α))) := by
            gcongr; exact hcoeff.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
        _ = _ := by field_simp [show (n + 2 : ℝ) ≠ 0 by positivity]
    dsimp only [term, maj]; rw [hc_h, hc_g, norm_mul, norm_mul, hrpow, ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbd (by positivity)
  have hterm_summ : Summable term :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hmaj_sum.summable
  have hS_le : (∑' n : ℕ, term n) ≤ 1 := by
    have h1 := hmaj_sum.tsum_eq ▸ hterm_summ.tsum_le_tsum hterm_le hmaj_sum.summable
    have h2 := starlikenessEq_le_zero_of_le hM hα_pos hr₁ hroot hr0.le hr
    rw [starlikenessEq_apply] at h2; linarith
  exact isHarmonicStarlike_of_hasSum_coeff_le_one hfr0 hS_le hterm_summ.hasSum

/-- **Radius of harmonic starlikeness (subdisk form)**: for `M > 0`, `α ∈ (0, 1]`,
`f ∈ IsClassDH0 α M`, and any `0 < r ≤ r₁` where `r₁ ∈ (0, 1)` satisfies
`starlikenessEq α M r₁ = 0`, `f` is injective, sense-preserving, and maps `Metric.ball (0 : ℂ) r`
onto a real star-convex set with respect to `0`. -/
theorem IsClassDH0.starlike_on_ball_of_le_starlikenessRadius {α M r₁ r : ℝ} {f : ℂ → ℂ}
    (hf : IsClassDH0 α M f) (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : starlikenessEq α M r₁ = 0) (hr0 : 0 < r) (hr : r ≤ r₁) :
    Set.InjOn f (Metric.ball 0 r) ∧ IsSensePreservingOn f (Metric.ball 0 r) ∧
      StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 r) :=
  (hf.isHarmonicStarlike_harmonicDilate hr₁ hroot hr0 hr).subdisk_of_harmonicDilate hr0

/-- **Radius of harmonic starlikeness**: every `f ∈ IsClassDH0 α M` admits a unique root
`r₁ ∈ (0, 1)` of `starlikenessEq α M r₁ = 0` such that for every `0 < r ≤ r₁`, `harmonicDilate r f`
is harmonic starlike and `f` is injective, sense-preserving, and maps `Metric.ball (0 : ℂ) r` onto
a real star-convex set with respect to `0`. -/
theorem IsClassDH0.exists_unique_starlikenessRadius_starlike {α M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassDH0 α M f) :
    ∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, starlikenessEq α M r₁ = 0 ∧
      (∀ r' ∈ Set.Ioo (0 : ℝ) 1, starlikenessEq α M r' = 0 → r' = r₁) ∧
      ∀ r : ℝ, 0 < r → r ≤ r₁ →
        IsHarmonicStarlike (harmonicDilate r f) ∧
          Set.InjOn f (Metric.ball 0 r) ∧ IsSensePreservingOn f (Metric.ball 0 r) ∧
          StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 r) := by
  obtain ⟨r₁, ⟨hr₁, hroot⟩, huniq⟩ := exists_unique_starlikenessRadius hf.1 hf.2.1
  exact ⟨r₁, hr₁, hroot, fun r' hr' hroot' ↦ huniq r' ⟨hr', hroot'⟩, fun r hr0 hr ↦
    ⟨hf.isHarmonicStarlike_harmonicDilate hr₁ hroot hr0 hr,
      hf.starlike_on_ball_of_le_starlikenessRadius hr₁ hroot hr0 hr⟩⟩

end StarlikenessRadius

end Papers.arxiv_2505_19160
