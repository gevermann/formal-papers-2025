module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Guo, "First-Order Axiom Systems
   $\mathscr{E}_{d}$ and $\mathscr{E}_{da}$ Extending Tarski's $\mathscr{E}_{2}$ with Distance
   and Angle Function Symbols for Quantitative Euclidean Geometry", arXiv:2511.08494 (v1),
   https://arxiv.org/abs/2511.08494v1, DOI: https://doi.org/10.3390/math13213462. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08494.Models

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Countermodels and Refutations for `E_d` and `E_d^n`

This module proves satisfiability of `edTheory` and `ednTheory n` (`n ≥ 2`) and constructs
explicit counterexamples and countermodels over `(ℝ², ‖·‖₂)` and `(ℝⁿ, ‖·‖₄)` refuting:
- non-degeneracy and transitivity of Definition 5 angle congruence in `(ℝ², ‖·‖₂)`;
- Theorem 3 (`ASA`) and Theorem 5 (`AA similarity`) in `(ℝ², ‖·‖₂)` and under `edTheory`;
- Theorem 7 (`Pythagoras`) in `(ℝⁿ, ‖·‖₄)` and under `edTheory` and `ednTheory n` (`n ≥ 2`);
- Theorem 9 (`Five segments`) and the Section 6.1 translation `tarskiToEdSentence t5Sentence`
  in `(ℝ², ‖·‖₄)` and under `edTheory`;
- Section 7 completeness of `edTheory` and Section 9 completeness of `ednTheory n` (`n ≥ 2`).

## Main declarations

- `Papers.arxiv_2511_08494.edTheory_isSatisfiable`, `ednTheory_isSatisfiable`: consistency of
  `E_d` and `E_d^n`.
- `Papers.arxiv_2511_08494.edRealEuc_degenerate_angleCong`, `edRealEuc_not_angleCong_trans`:
  degeneracy and non-transitivity of Definition 5 angle congruence in `(ℝ², ‖·‖₂)`.
- `Papers.arxiv_2511_08494.edRealEuc_not_models_thm3Asa`, `not_edTheory_entails_thm3Asa`,
  `edRealEuc_not_models_thm5SimAa`, `not_edTheory_entails_thm5SimAa`: refutations of `ASA` and
  `AA` in `(ℝ², ‖·‖₂)`.
- `Papers.arxiv_2511_08494.edRealL4_not_models_thm7Pythagoras`,
  `not_edTheory_entails_thm7Pythagoras`, `edRealL4N_not_models_thm7Pythagoras`,
  `not_ednTheory_entails_thm7Pythagoras`: refutations of Pythagoras in `(ℝⁿ, ‖·‖₄)`.
- `Papers.arxiv_2511_08494.edRealL4_not_models_thm9FiveSegments`,
  `not_edTheory_entails_thm9FiveSegments`, `edRealL4_not_models_tarskiToEd_t5`,
  `not_edTheory_entails_tarskiToEd_t5`: refutations of five segments and Section 6.1 translation.
- `Papers.arxiv_2511_08494.not_edTheory_isComplete`, `not_ednTheory_isComplete`: incompleteness
  of `E_d` and `E_d^n`.
-/

public section

namespace Papers.arxiv_2511_08494

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage ENNReal

section SatisfiabilityAndEntailmentHelpers

/-- `edTheory` is satisfiable, witnessed by the standard Euclidean plane `(ℝ², ‖·‖₂)`. -/
theorem edTheory_isSatisfiable : edTheory.IsSatisfiable :=
  ⟨edRealEucStructure, inferInstance, edRealEucStructure_models_edTheory⟩

/-- `ednTheory n` is satisfiable for every `n ≥ 2`, witnessed by `(ℝⁿ, ‖·‖₂)`. -/
theorem ednTheory_isSatisfiable {n : ℕ} (hn : 2 ≤ n) : (ednTheory n).IsSatisfiable :=
  ⟨edRealEucNStructure n, inferInstance, edRealEucNStructure_models_ednTheory hn⟩

private lemma not_modelsBoundedFormula_of_countermodel {T : edLang.MSTheory}
    {φ : edLang.MSSentence} {M : GeomSort → Type} [edLang.MSStructure M]
    (hM : M ⊨ T) (hnφ : ¬ (M ⊨ φ)) : ¬ (T ⊨ᵇ φ) := by
  intro hent
  exact hnφ (hent M hM (fun _ ↦ Empty.elim) BVar.elimNil)

private lemma not_isComplete_of_independent {T : edLang.MSTheory} {φ : edLang.MSSentence}
    {M₁ M₂ : GeomSort → Type} [edLang.MSStructure M₁] [edLang.MSStructure M₂]
    (hM₁ : M₁ ⊨ T) (hφ₁ : M₁ ⊨ φ) (hM₂ : M₂ ⊨ T) (hnφ₂ : ¬ (M₂ ⊨ φ)) :
    ¬ T.IsComplete := by
  intro hcomp
  rcases hcomp.2 φ with hent | hneg
  · exact hnφ₂ (hent M₂ hM₂ (fun _ ↦ Empty.elim) BVar.elimNil)
  · exact hneg M₁ hM₁ (fun _ ↦ Empty.elim) BVar.elimNil hφ₁

end SatisfiabilityAndEntailmentHelpers

section EuclideanPathologies

private noncomputable def eucPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma eucPt_dist (x₁ y₁ x₂ y₂ : ℝ) :
    dist (eucPt x₁ y₁) (eucPt x₂ y₂) = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [eucPt, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private lemma eucPt_zero : eucPt 0 0 = 0 := by
  ext i; fin_cases i <;> simp [eucPt]

private lemma eucPt_dist_zero_one : dist (eucPt 0 0) (eucPt 1 0) = 1 := by
  rw [eucPt_dist]; norm_num

private lemma eucPt_dist_zero_two : dist (eucPt 0 0) (eucPt 0 1) = 1 := by
  rw [eucPt_dist]; norm_num

private lemma eucPt_dist_zero_neg_one : dist (eucPt 0 0) (eucPt (-1) 0) = 1 := by
  rw [eucPt_dist]; norm_num

private lemma eucPt_dist_one_two : dist (eucPt 1 0) (eucPt 0 1) = √2 := by
  rw [eucPt_dist]; norm_num

/-- In `(ℝ², ‖·‖₂)`, any degenerate angle `∠0 0 q` with `dist 0 q = dist v' q'` is congruent to
`∠p' v' q'` under Definition 5 (`geomAngleCong`). -/
theorem edRealEuc_degenerate_angleCong
    (p' v' q' q : EuclideanSpace ℝ (Fin 2)) (hq : dist 0 q = dist v' q') :
    geomAngleCong (M := edRealEucStructure) 0 0 q p' v' q' := by
  refine ⟨v', q', ?_, Or.inl ?_, Or.inl ?_⟩
  · simp only [geomTriCong_iff, realEd_geomDist, dist_self, hq, dist_comm q' v', dist_comm q 0,
      and_self]
  · simp only [realEd_geomBetween, dist_self, zero_add]
  · simp only [realEd_geomBetween, dist_self, add_zero]

/-- Definition 5 angle congruence (`geomAngleCong`) is not transitive in `(ℝ², ‖·‖₂)`:
`∠(1,0)(0,0)(0,1) ≡ ∠(0,0)(0,0)(1,0)` and `∠(0,0)(0,0)(1,0) ≡ ∠(1,0)(0,0)(-1,0)`, yet
`¬ (∠(1,0)(0,0)(0,1) ≡ ∠(1,0)(0,0)(-1,0))`. -/
theorem edRealEuc_not_angleCong_trans :
    ¬ ∀ p₁ v₁ q₁ p₂ v₂ q₂ p₃ v₃ q₃ : EuclideanSpace ℝ (Fin 2),
      geomAngleCong (M := edRealEucStructure) p₁ v₁ q₁ p₂ v₂ q₂ →
      geomAngleCong (M := edRealEucStructure) p₂ v₂ q₂ p₃ v₃ q₃ →
      geomAngleCong (M := edRealEucStructure) p₁ v₁ q₁ p₃ v₃ q₃ := by
  intro htrans
  let o := eucPt 0 0
  let p₁ := eucPt 1 0
  let q₁ := eucPt 0 1
  let p₃ := eucPt (-1) 0
  have h12 : geomAngleCong (M := edRealEucStructure) p₁ o q₁ o o p₁ := by
    refine ⟨q₁, p₁, ?_, Or.inr ?_, Or.inl ?_⟩
    · simp only [geomTriCong_iff, realEd_geomDist, dist_comm q₁ o, dist_comm p₁ o,
        dist_comm p₁ q₁, o, p₁, q₁, eucPt_dist_zero_two, eucPt_dist_zero_one, and_self]
    · simp only [realEd_geomBetween, dist_self, zero_add]
    · simp only [realEd_geomBetween, dist_self, add_zero]
  have h23 : geomAngleCong (M := edRealEucStructure) o o p₁ p₁ o p₃ := by
    have h := edRealEuc_degenerate_angleCong p₁ o p₃ p₁
      (by rw [← eucPt_zero, eucPt_dist_zero_one, eucPt_dist_zero_neg_one])
    simpa only [← eucPt_zero] using h
  have h13 := htrans p₁ o q₁ o o p₁ p₁ o p₃ h12 h23
  rcases h13 with ⟨p'', q'', ⟨hp'', hq'', hqp''⟩, hp_ray, hq_ray⟩
  simp only [realEd_geomDist, realEd_geomBetween] at hp'' hq'' hqp'' hp_ray hq_ray
  have hp''_eq : p'' = p₁ := by
    rcases hp_ray with h1 | h2
    · have hd0 : dist p'' p₁ = 0 := by
        linarith [eucPt_dist_zero_one, dist_comm p'' o, dist_comm o p₁,
          dist_nonneg (x := p'') (y := p₁)]
      exact dist_eq_zero.mp hd0
    · have hd0 : dist p₁ p'' = 0 := by
        linarith [eucPt_dist_zero_one, dist_comm p'' o, dist_comm o p₁,
          dist_nonneg (x := p₁) (y := p'')]
      exact (dist_eq_zero.mp hd0).symm
  have hq''_eq : q'' = p₃ := by
    rcases hq_ray with h1 | h2
    · have hd0 : dist q'' p₃ = 0 := by
        linarith [eucPt_dist_zero_two, eucPt_dist_zero_neg_one, dist_comm o q₁, dist_comm o p₃,
          dist_nonneg (x := q'') (y := p₃)]
      exact dist_eq_zero.mp hd0
    · have hd0 : dist p₃ q'' = 0 := by
        linarith [eucPt_dist_zero_two, eucPt_dist_zero_neg_one, dist_comm o q₁, dist_comm o p₃,
          dist_nonneg (x := p₃) (y := q'')]
      exact (dist_eq_zero.mp hd0).symm
  subst hp''_eq hq''_eq
  have hdist_p₃_p₁ : dist p₃ p₁ = 2 := by
    change dist (eucPt (-1) 0) (eucPt 1 0) = 2
    rw [eucPt_dist]
    have h4 : (-1 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hdist_q₁_p₁ : dist q₁ p₁ = √2 := by
    rw [dist_comm]; exact eucPt_dist_one_two
  rw [hdist_p₃_p₁, hdist_q₁_p₁] at hqp''
  have hsq : (2 : ℝ) ^ 2 = (√2) ^ 2 := congrArg (· ^ 2) hqp''
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Theorem 3 (`ASA`) fails in `(ℝ², ‖·‖₂)` on collinear triangles `(0,0),(1,0),(2,0)` and
`(0,0),(1,0),(3,0)`. -/
theorem edRealEuc_not_models_thm3Asa :
    ¬ (edRealEucStructure ⊨ thm3AsaSentence) := by
  rw [realize_thm3AsaSentence]
  intro h
  let a := eucPt 0 0
  let b := eucPt 1 0
  let c := eucPt 2 0
  let c' := eucPt 3 0
  have hang_a : geomAngleCong (M := edRealEucStructure) b a c b a c' := by
    refine ⟨b, c, ⟨rfl, rfl, rfl⟩, Or.inl ?_, Or.inl ?_⟩
    · simp only [realEd_geomBetween, dist_self, add_zero]
    · simp only [realEd_geomBetween, a, c, c', eucPt_dist]
      have h9 : (0 - 3 : ℝ) ^ 2 + (0 - 0) ^ 2 = 3 ^ 2 := by norm_num
      have h4 : (0 - 2 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 := by norm_num
      rw [h9, h4, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
      norm_num
  have hang_b : geomAngleCong (M := edRealEucStructure) a b c a b c' := by
    refine ⟨a, c, ⟨rfl, rfl, rfl⟩, Or.inl ?_, Or.inl ?_⟩
    · simp only [realEd_geomBetween, dist_self, add_zero]
    · simp only [realEd_geomBetween, b, c, c', eucPt_dist]
      have h4 : (1 - 3 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 := by norm_num
      rw [h4, Real.sqrt_sq (by norm_num)]
      norm_num
  have hcong := h a b c a b c' ⟨hang_a, hang_b, rfl⟩
  have hca : dist c a = dist c' a := hcong.1
  simp only [a, c, c', eucPt_dist] at hca
  have h4 : (2 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 := by norm_num
  have h9 : (3 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 3 ^ 2 := by norm_num
  rw [h4, h9, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)] at hca
  norm_num at hca

/-- Theorem 3 (`ASA`) is not entailed by `edTheory`. -/
theorem not_edTheory_entails_thm3Asa : ¬ (edTheory ⊨ᵇ thm3AsaSentence) :=
  not_modelsBoundedFormula_of_countermodel edRealEucStructure_models_edTheory
    edRealEuc_not_models_thm3Asa

/-- Theorem 5 (`AA` similarity) fails in `(ℝ², ‖·‖₂)` for `a=(0,0), b=(3,0), c=(2,0),
b'=(1,0), c'=(1,0)`. -/
theorem edRealEuc_not_models_thm5SimAa :
    ¬ (edRealEucStructure ⊨ thm5SimAaSentence) := by
  rw [realize_thm5SimAaSentence]
  intro h
  let a := eucPt 0 0
  let b := eucPt 3 0
  let c := eucPt 2 0
  let b' := eucPt 1 0
  have hab : a ≠ b := by
    intro heq
    have hd := congrArg (dist a) heq
    simp only [a, b, eucPt_dist] at hd
    have h9 : (0 - 3 : ℝ) ^ 2 + (0 - 0) ^ 2 = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)] at hd
    norm_num at hd
  have hab' : a ≠ b' := by
    intro heq
    have hd := congrArg (dist a) heq
    simp only [a, b', eucPt_dist] at hd; norm_num at hd
  have hbet_b : geomBetween (M := edRealEucStructure) a b' b := by
    simp only [realEd_geomBetween, a, b', b, eucPt_dist]
    have h9 : (0 - 3 : ℝ) ^ 2 + (0 - 0) ^ 2 = 3 ^ 2 := by norm_num
    have h4 : (1 - 3 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 := by norm_num
    rw [h9, h4, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have hbet_c : geomBetween (M := edRealEucStructure) a b' c := by
    simp only [realEd_geomBetween, a, b', c, eucPt_dist]
    have h4 : (0 - 2 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    norm_num
  have hang : geomAngleCong (M := edRealEucStructure) a b' b' a b c := by
    refine ⟨c, b, ?_, Or.inl ?_, Or.inl ?_⟩
    · simp only [geomTriCong_iff, realEd_geomDist, a, b, c, b', eucPt_dist]; norm_num
    · simp only [realEd_geomBetween, a, b, c, eucPt_dist]
      have h9 : (3 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 3 ^ 2 := by norm_num
      have h4 : (2 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 := by norm_num
      rw [h9, h4, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
      norm_num
    · simp only [realEd_geomBetween, dist_self, zero_add]
  have hmul := h a b c b' b' ⟨hab, hab', hbet_b, hbet_c, hang⟩
  simp only [realEd_geomMul, realEd_geomDist, a, b, c, b', eucPt_dist] at hmul
  have h4 : (0 - 2 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 := by norm_num
  have h9 : (0 - 3 : ℝ) ^ 2 + (0 - 0) ^ 2 = 3 ^ 2 := by norm_num
  rw [h4, h9, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)] at hmul
  norm_num at hmul

/-- Theorem 5 (`AA` similarity) is not entailed by `edTheory`. -/
theorem not_edTheory_entails_thm5SimAa : ¬ (edTheory ⊨ᵇ thm5SimAaSentence) :=
  not_modelsBoundedFormula_of_countermodel edRealEucStructure_models_edTheory
    edRealEuc_not_models_thm5SimAa

end EuclideanPathologies

section L4PythagorasRefutations

private lemma fact_one_le_four : Fact (1 ≤ ENNReal.ofReal 4) :=
  ⟨by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mpr (by norm_num)⟩

private lemma toReal_four : (ENNReal.ofReal 4).toReal = 4 :=
  ENNReal.toReal_ofReal (by norm_num)

private lemma toReal_four_pos : (0 : ℝ) < (ENNReal.ofReal 4).toReal := by
  rw [toReal_four]; norm_num

private lemma l4N_dist_single_zero {n : ℕ} (i : Fin n) (r : ℝ) :
    dist (0 : PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ))
      (PiLp.single (ENNReal.ofReal 4) i r) = |r| := by
  have := fact_one_le_four
  rw [dist_zero_left, PiLp.norm_single]
  simp

private lemma sum_fin_two_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ)
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    ∑ k : Fin n, f k = f i + f j := by
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun k _ hk ↦ ?_), Finset.sum_pair hij]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact hf k hk.1 hk.2

private lemma l4N_dist_single_sub_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    dist (PiLp.single (ENNReal.ofReal 4) i (1 : ℝ) : PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ))
      (PiLp.single (ENNReal.ofReal 4) j (1 : ℝ)) = (2 : ℝ) ^ ((1 : ℝ) / 4) := by
  have := fact_one_le_four
  rw [dist_eq_norm, PiLp.norm_eq_sum toReal_four_pos, toReal_four]
  have hsum :
      (∑ k : Fin n, ‖((PiLp.single (ENNReal.ofReal 4) i (1 : ℝ) :
        PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ)) -
        PiLp.single (ENNReal.ofReal 4) j (1 : ℝ)).ofLp k‖ ^ (4 : ℝ)) = 2 := by
    rw [sum_fin_two_single hij _ (fun k hki hkj ↦ by
      simp [PiLp.sub_apply, hki, hkj])]
    simp [PiLp.sub_apply, hij, hij.symm]
    norm_num
  rw [hsum]

/-- Theorem 7 (`Pythagoras`) fails in `(ℝⁿ, ‖·‖₄)` for every `n ≥ 2`. -/
theorem edRealL4N_not_models_thm7Pythagoras {n : ℕ} (hn : 2 ≤ n) :
    ¬ (edRealL4NStructure n ⊨ thm7PythagorasSentence) := by
  have := fact_one_le_four
  rw [realize_thm7PythagorasSentence]
  intro h
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun heq ↦ absurd (Fin.mk.inj heq) (by omega)
  let a : PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ) := 0
  let b : PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ) :=
    PiLp.single (ENNReal.ofReal 4) i₀ 1
  let c : PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ) :=
    PiLp.single (ENNReal.ofReal 4) i₁ 1
  let b' : PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ) :=
    PiLp.single (ENNReal.ofReal 4) i₀ (-1)
  have hdab : dist a b = 1 := by
    rw [l4N_dist_single_zero]; norm_num
  have hdab' : dist a b' = 1 := by
    rw [l4N_dist_single_zero]; norm_num
  have hdac : dist a c = 1 := by
    rw [l4N_dist_single_zero]; norm_num
  have hdbc : dist b c = (2 : ℝ) ^ ((1 : ℝ) / 4) := l4N_dist_single_sub_single hi01
  have hdbb' : dist b b' = 2 := by
    have hsub : b - b' = PiLp.single (ENNReal.ofReal 4) i₀ (2 : ℝ) := by
      ext k; simp only [b, b', PiLp.sub_apply, PiLp.single_apply]; split_ifs <;> norm_num
    rw [dist_eq_norm, hsub, PiLp.norm_single]
    simp
  have hcb' : dist c b' = dist c b := by
    have hneg : b' = -b := by
      ext k; simp only [b, b', PiLp.neg_apply, PiLp.single_apply]; split_ifs <;> norm_num
    have h1 : dist c b' = (2 : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [hneg, dist_eq_norm, PiLp.norm_eq_sum toReal_four_pos, toReal_four]
      have hsum :
          (∑ k : Fin n, ‖(c - -b).ofLp k‖ ^ (4 : ℝ)) = 2 := by
        rw [sum_fin_two_single hi01 _ (fun k hki hkj ↦ by
          simp [b, c, hki, hkj])]
        simp [b, c, hi01, hi01.symm]
        norm_num
      rw [hsum]
    rw [h1, dist_comm, hdbc]
  have hba_ne : b ≠ a := fun heq ↦ by rw [heq, dist_self] at hdab; norm_num at hdab
  have hbc_ne : b ≠ c := fun heq ↦ by
    rw [heq, dist_self] at hdbc
    exact absurd hdbc.symm (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hac_ne : a ≠ c := fun heq ↦ by rw [heq, dist_self] at hdac; norm_num at hdac
  have hright : geomRightAngle (M := edRealL4NStructure n) b a c := by
    refine ⟨hba_ne, hbc_ne, hac_ne, b', ?_, ?_, hcb'.symm⟩
    · simp only [realEd_geomBetween, dist_comm b a, hdab, hdab', hdbb']
      norm_num
    · simp only [realEd_geomDist, hdab, hdab']
  have hpyth := h a b c hright
  simp only [realEd_geomAdd, realEd_geomMul, realEd_geomDist, hdab, hdac, hdbc] at hpyth
  norm_num at hpyth
  have hpow : (2 : ℝ) ^ 4 = (((2 : ℝ) ^ ((1 : ℝ) / 4)) * ((2 : ℝ) ^ ((1 : ℝ) / 4))) ^ 4 :=
    congrArg (· ^ 4) hpyth
  have hrhs : (((2 : ℝ) ^ ((1 : ℝ) / 4)) * ((2 : ℝ) ^ ((1 : ℝ) / 4))) ^ 4 = 4 := by
    calc (((2 : ℝ) ^ ((1 : ℝ) / 4)) * ((2 : ℝ) ^ ((1 : ℝ) / 4))) ^ 4
        = (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4) * (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4) := by ring
      _ = 2 * 2 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) 4,
            ← Real.rpow_mul (by norm_num)]
          norm_num
      _ = 4 := by norm_num
  rw [hrhs] at hpow
  norm_num at hpow

/-- Theorem 7 (`Pythagoras`) fails in `(ℝ², ‖·‖₄)`. -/
theorem edRealL4_not_models_thm7Pythagoras :
    ¬ (edRealL4Structure ⊨ thm7PythagorasSentence) :=
  edRealL4N_not_models_thm7Pythagoras (le_refl 2)

/-- Theorem 7 (`Pythagoras`) is not entailed by `edTheory`. -/
theorem not_edTheory_entails_thm7Pythagoras : ¬ (edTheory ⊨ᵇ thm7PythagorasSentence) :=
  not_modelsBoundedFormula_of_countermodel edRealL4Structure_models_edTheory
    edRealL4_not_models_thm7Pythagoras

/-- Theorem 7 (`Pythagoras`) is not entailed by `ednTheory n` for any `n ≥ 2`. -/
theorem not_ednTheory_entails_thm7Pythagoras {n : ℕ} (hn : 2 ≤ n) :
    ¬ (ednTheory n ⊨ᵇ thm7PythagorasSentence) :=
  not_modelsBoundedFormula_of_countermodel (edRealL4NStructure_models_ednTheory hn)
    (edRealL4N_not_models_thm7Pythagoras hn)

end L4PythagorasRefutations

section L4FiveSegmentsRefutations

private noncomputable def l4Pt (x y : ℝ) : PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal 4) ![x, y]

private lemma l4Pt_dist_pow_four (x₁ y₁ x₂ y₂ : ℝ) :
    (dist (l4Pt x₁ y₁) (l4Pt x₂ y₂)) ^ 4 = (x₁ - x₂) ^ 4 + (y₁ - y₂) ^ 4 := by
  have := fact_one_le_four
  rw [dist_eq_norm, PiLp.norm_eq_sum toReal_four_pos, toReal_four,
    Fin.sum_univ_two, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [l4Pt, PiLp.sub_apply, Real.norm_eq_abs]
  have h1 : |x₁ - x₂| ^ 4 = (x₁ - x₂) ^ 4 := by
    calc |x₁ - x₂| ^ 4 = (|x₁ - x₂| ^ 2) ^ 2 := by ring
      _ = ((x₁ - x₂) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (x₁ - x₂) ^ 4 := by ring
  have h2 : |y₁ - y₂| ^ 4 = (y₁ - y₂) ^ 4 := by
    calc |y₁ - y₂| ^ 4 = (|y₁ - y₂| ^ 2) ^ 2 := by ring
      _ = ((y₁ - y₂) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (y₁ - y₂) ^ 4 := by ring
  rw [h1, h2]

private lemma eq_of_pow_four_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 4 = y ^ 4) :
    x = y := by
  have hsq : x ^ 2 = y ^ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x ^ 2 + y ^ 2)]
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

private lemma exists_l4_fiveSegments_point :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) (19 / 10),
      let y₀ : ℝ := (16 - x₀ ^ 4) ^ ((1 : ℝ) / 4)
      (x₀ + 2) ^ 4 + (y₀ + 1) ^ 4 = 257 := by
  let g : ℝ → ℝ := fun x ↦ (x + 2) ^ 4 + ((16 - x ^ 4) ^ ((1 : ℝ) / 4) + 1) ^ 4
  have hg_cont : Continuous g := by
    refine ((continuous_id.add continuous_const).pow 4).add ?_
    refine (((continuous_const.sub (continuous_id.pow 4)).rpow_const
      (fun _ ↦ Or.inr (by norm_num))).add continuous_const).pow 4
  have hg0 : g 0 ≤ 257 := by
    dsimp only [g]
    have h16 : (16 - (0 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 2 := by
      calc (16 - (0 : ℝ) ^ 4) ^ ((1 : ℝ) / 4)
          = ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by norm_num
        _ = (2 : ℝ) ^ ((4 : ℝ) * (1 / 4)) := by rw [← Real.rpow_mul (by norm_num)]
        _ = 2 := by norm_num
    rw [h16]; norm_num
  have hg19 : 257 ≤ g (19 / 10) := by
    dsimp only [g]
    have hy_ge : (131 / 100 : ℝ) ≤ (16 - (19 / 10 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := by
      calc (131 / 100 : ℝ)
          = ((131 / 100 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (16 - (19 / 10 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    have hpow4 :
        (231 / 100 : ℝ) ^ 4 ≤ ((16 - (19 / 10 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) + 1) ^ 4 := by
      have ha : (0 : ℝ) ≤ 231 / 100 := by norm_num
      have hb : (231 / 100 : ℝ) ≤ (16 - (19 / 10 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) + 1 := by linarith
      exact pow_le_pow_left₀ ha hb 4
    linarith [show (257 : ℝ) ≤ (19 / 10 + 2) ^ 4 + (231 / 100) ^ 4 by norm_num]
  obtain ⟨x₀, hx₀, hg_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 19 / 10) hg_cont.continuousOn ⟨hg0, hg19⟩
  exact ⟨x₀, hx₀, hg_eq⟩

/-- Theorem 9 (`Five segments`) fails in `(ℝ², ‖·‖₄)`. -/
theorem edRealL4_not_models_thm9FiveSegments :
    ¬ (edRealL4Structure ⊨ thm9FiveSegmentsSentence) := by
  have := fact_one_le_four
  rw [realize_thm9FiveSegmentsSentence]
  intro h
  obtain ⟨x₀, ⟨hx₀_lo, hx₀_hi⟩, hg_eq⟩ := exists_l4_fiveSegments_point
  let y₀ : ℝ := (16 - x₀ ^ 4) ^ ((1 : ℝ) / 4)
  have h16_pos : 0 < 16 - x₀ ^ 4 := by
    have hx2 : x₀ ^ 2 ≤ (19 / 10) ^ 2 := by nlinarith
    have hx4 : x₀ ^ 4 ≤ (19 / 10) ^ 4 := by nlinarith [sq_nonneg x₀]
    linarith [show (19 / 10 : ℝ) ^ 4 < 16 by norm_num]
  have hy₀_pos : 0 < y₀ := Real.rpow_pos_of_pos h16_pos _
  have hy₀_pow4 : y₀ ^ 4 = 16 - x₀ ^ 4 := by
    dsimp only [y₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h16_pos.le]
    norm_num
  let a := l4Pt (-2) (-1)
  let b := l4Pt 0 0
  let c := l4Pt 2 0
  let d := l4Pt 2 1
  let c' := l4Pt x₀ y₀
  have hab : a ≠ b := by
    intro heq
    have hpow := congrArg (fun p ↦ (dist a p) ^ 4) heq
    rw [dist_self, l4Pt_dist_pow_four] at hpow
    norm_num at hpow
  have hbet : geomBetween (M := edRealL4Structure) a b d := by
    simp only [realEd_geomBetween]
    have hd1 : dist a b = (17 : ℝ) ^ ((1 : ℝ) / 4) := by
      apply eq_of_pow_four_eq dist_nonneg (by positivity)
      rw [l4Pt_dist_pow_four, ← Real.rpow_natCast ((17 : ℝ) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hd2 : dist b d = (17 : ℝ) ^ ((1 : ℝ) / 4) := by
      apply eq_of_pow_four_eq dist_nonneg (by positivity)
      rw [l4Pt_dist_pow_four, ← Real.rpow_natCast ((17 : ℝ) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hd3 : dist a d = 2 * (17 : ℝ) ^ ((1 : ℝ) / 4) := by
      apply eq_of_pow_four_eq dist_nonneg (by positivity)
      rw [l4Pt_dist_pow_four, mul_pow, ← Real.rpow_natCast ((17 : ℝ) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hd1, hd2, hd3]; ring
  have hac : dist a c = dist a c' := by
    apply eq_of_pow_four_eq dist_nonneg dist_nonneg
    rw [l4Pt_dist_pow_four, l4Pt_dist_pow_four]
    have h1 : (-2 - x₀) ^ 4 + (-1 - y₀) ^ 4 = (x₀ + 2) ^ 4 + (y₀ + 1) ^ 4 := by ring
    rw [h1, hg_eq]; norm_num
  have hbc : dist b c = dist b c' := by
    apply eq_of_pow_four_eq dist_nonneg dist_nonneg
    rw [l4Pt_dist_pow_four, l4Pt_dist_pow_four]
    have h1 : (0 - x₀) ^ 4 + (0 - y₀) ^ 4 = x₀ ^ 4 + y₀ ^ 4 := by ring
    rw [h1, hy₀_pow4]; norm_num
  have hcd := h a b c d a b c' d ⟨hab, hbet, hbet, hac, rfl, hbc, rfl⟩
  simp only [realEd_geomDist] at hcd
  have hcd_pow4 : (dist c' d) ^ 4 = 1 := by
    rw [← hcd, l4Pt_dist_pow_four]; norm_num
  rw [l4Pt_dist_pow_four] at hcd_pow4
  have hadd : (x₀ + 2) ^ 4 + (y₀ + 1) ^ 4 = 257 := hg_eq
  have hquad : 4 * x₀ ^ 2 + y₀ ^ 2 = 16 := by
    have hsum :
        ((x₀ + 2) ^ 4 + (y₀ + 1) ^ 4) + ((x₀ - 2) ^ 4 + (y₀ - 1) ^ 4) =
          2 * (x₀ ^ 4 + y₀ ^ 4) + 12 * (4 * x₀ ^ 2 + y₀ ^ 2) + 34 := by ring
    linarith [hy₀_pow4]
  have hfact : (x₀ ^ 2 - 4) * (17 * x₀ ^ 2 - 60) = 0 := by
    have hpoly :
        (x₀ ^ 2 - 4) * (17 * x₀ ^ 2 - 60) =
          (x₀ ^ 4 + y₀ ^ 4 - 16) + ((16 - 4 * x₀ ^ 2) ^ 2 - y₀ ^ 4) := by ring
    have hy2 : 16 - 4 * x₀ ^ 2 = y₀ ^ 2 := by linarith
    rw [hpoly, hy2]; linarith [hy₀_pow4]
  have hx₀_ne2 : x₀ ^ 2 - 4 ≠ 0 := by
    have hx2 : x₀ ^ 2 ≤ (19 / 10) ^ 2 := by nlinarith
    linarith [show (19 / 10 : ℝ) ^ 2 < 4 by norm_num]
  have hx₀_sq : x₀ ^ 2 = 60 / 17 := by
    rcases mul_eq_zero.mp hfact with h1 | h2
    · exact False.elim (hx₀_ne2 h1)
    · linarith
  have hy₀_sq : y₀ ^ 2 = 32 / 17 := by linarith
  have hx₀_gt : 187 / 100 < x₀ := by
    nlinarith [show (187 / 100 : ℝ) ^ 2 < 60 / 17 by norm_num]
  have hy₀_gt : 137 / 100 < y₀ := by
    nlinarith [show (137 / 100 : ℝ) ^ 2 < 32 / 17 by norm_num]
  have hexpand :
      (x₀ + 2) ^ 4 + (y₀ + 1) ^ 4 =
        (x₀ ^ 2) ^ 2 + 8 * x₀ ^ 2 * x₀ + 24 * x₀ ^ 2 + 32 * x₀ + 16 +
          (y₀ ^ 2) ^ 2 + 4 * y₀ ^ 2 * y₀ + 6 * y₀ ^ 2 + 4 * y₀ + 1 := by ring
  rw [hx₀_sq, hy₀_sq] at hexpand
  linarith

/-- Theorem 9 (`Five segments`) is not entailed by `edTheory`. -/
theorem not_edTheory_entails_thm9FiveSegments : ¬ (edTheory ⊨ᵇ thm9FiveSegmentsSentence) :=
  not_modelsBoundedFormula_of_countermodel edRealL4Structure_models_edTheory
    edRealL4_not_models_thm9FiveSegments

/-- Section 6.1 translation of Tarski's five-segments axiom `T5` fails in `(ℝ², ‖·‖₄)`. -/
theorem edRealL4_not_models_tarskiToEd_t5 :
    ¬ (edRealL4Structure ⊨ tarskiToEdSentence t5Sentence) := by
  intro h
  rw [realize_tarskiToEdSentence t5Sentence] at h
  let := tarskiStructureOfEd edRealL4Structure
  rw [realize_t5Sentence] at h
  apply edRealL4_not_models_thm9FiveSegments
  rw [realize_thm9FiveSegmentsSentence]
  intro a b c d a' b' c' d' ⟨hab, hbet, hbet', hac, hab', hbc, hbd⟩
  exact h a b c d a' b' c' d' ⟨hab, hbet, hbet', hac, hab', hbc, hbd⟩

/-- Section 6.1 translation `tarskiToEdSentence t5Sentence` is not entailed by `edTheory`. -/
theorem not_edTheory_entails_tarskiToEd_t5 :
    ¬ (edTheory ⊨ᵇ tarskiToEdSentence t5Sentence) :=
  not_modelsBoundedFormula_of_countermodel edRealL4Structure_models_edTheory
    edRealL4_not_models_tarskiToEd_t5

end L4FiveSegmentsRefutations

section Incompleteness

/-- `edTheory` is not complete (Section 7): `thm7PythagorasSentence` holds in `(ℝ², ‖·‖₂)`
and fails in `(ℝ², ‖·‖₄)`. -/
theorem not_edTheory_isComplete : ¬ edTheory.IsComplete :=
  not_isComplete_of_independent edRealEucStructure_models_edTheory
    edRealEucStructure_models_thm7Pythagoras
    edRealL4Structure_models_edTheory
    edRealL4_not_models_thm7Pythagoras

/-- `ednTheory n` is not complete for any `n ≥ 2` (Section 9): `thm7PythagorasSentence` holds
in `(ℝⁿ, ‖·‖₂)` and fails in `(ℝⁿ, ‖·‖₄)`. -/
theorem not_ednTheory_isComplete {n : ℕ} (hn : 2 ≤ n) : ¬ (ednTheory n).IsComplete :=
  not_isComplete_of_independent (edRealEucNStructure_models_ednTheory hn)
    (edRealEucNStructure_models_thm7Pythagoras hn)
    (edRealL4NStructure_models_ednTheory hn)
    (edRealL4N_not_models_thm7Pythagoras hn)

end Incompleteness

end Papers.arxiv_2511_08494
