module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Páez Chávez, Aytül Gökçe, Thomas
   Götz, Burcu Gürbüz, "An SIRS-model considering waning efficiency and periodic
   re-vaccination", arXiv:2501.17305 (v1), https://arxiv.org/abs/2501.17305. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17305.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endemic Equilibrium Quadratic and Fold Bifurcation Analysis

This module formalizes the Section 2 algebraic analysis of the endemic-equilibrium quadratic
`endemicQuad` (`f(z)`) and the Section 4.1 fold-bifurcation discriminant formula for constant
vaccine efficacy `ω < 1`, together with counterexamples and sharp repairs for three source
errata. All results hold under standard Lean axioms.

## Main declarations

* `endemicQuad_one_eq`, `endemicQuad_one_pos`, `endemicQuad_zero_lt_iff`,
  `endemicQuad_zero_pos_iff`, `endemicQuad_zero_pos_iff_one_div`,
  `existsUnique_root_Ioc_of_zero_neg`: boundary evaluations `f(1) > 0`, `f(0)` sign equivalences,
  and unique endemic root in `(0, 1)` when `f(0) * f(1) < 0`.
* `erratum_unique_root_at_zero_counterexample`, `erratum_unique_root_fold_counterexample`,
  `existsUnique_root_Ioc_zero_one_iff`: counterexamples and the sharp three-case characterization
  of a unique root in `(0, 1]`.
* `endemicQuadVertex_mem_Ioo_iff`, `endemicQuad_vertex_eq`, `endemicQuad_vertex_neg_iff`,
  `exists_two_roots_Ioc_zero_one_iff`, `scaledVaccRate_mul_one_add_lt_of_two_roots`,
  `exists_two_roots_region_of_lt_omega`: vertex bounds, the line-vs-parabola inequality, exact
  criterion for two distinct roots in `(0, 1]`, and existence of the upper threshold `u_upper`.
* `erratum_omega_gt_lam_one_sub_delta_insufficient`: counterexample showing `ω > λ (1 - δ)` is
  insufficient for two endemic equilibria.
* `endemicQuad_discriminant_eq`, `endemicQuad_discriminant_eq_zero_iff`,
  `foldBetaPlus_half_eq_paperFoldBetaPlus`, `erratum_paperFoldBetaPlus_counterexample`,
  `foldBetaPlus_fig2c_bounds`: exact discriminant identity, general fold bifurcation roots
  `foldBetaPlus` and `foldBetaMinus`, specialization at `ω = 1/2`, counterexample for `ω ≠ 1/2`,
  and verified bounds for the numerical fold point near `0.13303`.

## Source correspondence

Formalizes Section 2 (`sirbg.tex:153-208`) and Section 4.1 (`sirbg.tex:457-460`) of
`sirbg.tex` (`arXiv:2501.17305v1`), building on `endemicQuad`,
`endemicQuadVertex`, `twoEquilibriaLine`, `twoEquilibriaParabola`, `foldBetaPlus`,
`foldBetaMinus`, and `paperFoldBetaPlus` from `Papers/arxiv_2501_17305/Defs.lean`.

## Formalization Notes

* `sirbg.tex:157`: missing closing parenthesis in the intermediate bracketed display for `f(1)`
  (syntactic typo; the simplified formula on `sirbg.tex:158` is exact and proved in
  `endemicQuad_one_eq`).
* `sirbg.tex:160`: the claim that `f(0) < 0` is the only way to obtain a unique endemic
  equilibrium in `(0, 1]` omits the boundary case `f(0) = 0` with `0 < z_m` and the double-root
  fold case `0 < f(0)`, `0 < z_m < 1`, `f(z_m) = 0`. Refuted in
  `erratum_unique_root_at_zero_counterexample` and `erratum_unique_root_fold_counterexample`, and
  repaired in `existsUnique_root_Ioc_zero_one_iff`.
* `sirbg.tex:185`: the two-equilibria condition is printed as `ω > λ(1 - δ)` instead of
  `ω > λ(1 + δ)` (compare `sirbg.tex:173`). Refuted in
  `erratum_omega_gt_lam_one_sub_delta_insufficient` and repaired in
  `scaledVaccRate_mul_one_add_lt_of_two_roots` and `exists_two_roots_region_of_lt_omega`.
* `sirbg.tex:458`: the displayed fold-bifurcation formula `γ - ν(1 + δ) ± 2√(γν(1 + δ))` omits
  the factor `ω / (1 - ω)` inside the square root and holds only at `ω = 1 / 2`. Refuted in
  `erratum_paperFoldBetaPlus_counterexample` and repaired in `endemicQuad_discriminant_eq`,
  `endemicQuad_discriminant_eq_zero_iff`, and `foldBetaPlus_half_eq_paperFoldBetaPlus`.
-/

public section

namespace Papers.arxiv_2501_17305

/-! ## 1. Boundary Evaluations and Completing the Square -/

section BoundaryEvaluation

private theorem endemicQuad_sq_sub_vertex (R lam δ ω z : ℝ) :
    endemicQuad R lam δ ω z =
      (z - endemicQuadVertex R lam δ) ^ 2 +
        endemicQuad R lam δ ω (endemicQuadVertex R lam δ) := by
  rw [endemicQuad_def, endemicQuad_def, endemicQuadVertex_def]
  ring

private theorem endemicQuad_zero_eq_vertex (R lam δ ω : ℝ) :
    endemicQuad R lam δ ω 0 =
      (endemicQuadVertex R lam δ) ^ 2 +
        endemicQuad R lam δ ω (endemicQuadVertex R lam δ) := by
  simpa using endemicQuad_sq_sub_vertex R lam δ ω 0

private theorem endemicQuad_one_eq_vertex (R lam δ ω : ℝ) :
    endemicQuad R lam δ ω 1 =
      (1 - endemicQuadVertex R lam δ) ^ 2 +
        endemicQuad R lam δ ω (endemicQuadVertex R lam δ) :=
  endemicQuad_sq_sub_vertex R lam δ ω 1

private theorem endemicQuad_eq_zero_iff_sq (R lam δ ω z : ℝ) :
    endemicQuad R lam δ ω z = 0 ↔
      (z - endemicQuadVertex R lam δ) ^ 2 =
        -endemicQuad R lam δ ω (endemicQuadVertex R lam δ) := by
  rw [endemicQuad_sq_sub_vertex]
  constructor <;> intro h <;> linarith

private theorem lt_of_sq_lt_sq_nonneg {a b : ℝ} (hsq : a ^ 2 < b ^ 2) (hb : 0 ≤ b) : a < b :=
  (abs_lt_of_sq_lt_sq' hsq hb).2

/-- Exact factored evaluation of the endemic quadratic at `z = 1`. -/
theorem endemicQuad_one_eq {R lam δ ω : ℝ}
    (hR : R ≠ 0) (hδ : 1 + δ ≠ 0) (hω : 1 - ω ≠ 0) :
    endemicQuad R lam δ ω 1 =
      (1 / (1 + δ)) * (δ * (1 + lam) + 1 / R + lam / (R * (1 - ω))) := by
  rw [endemicQuad_def]
  field_simp
  ring

/-- The endemic quadratic is strictly positive at `z = 1` for valid parameters. -/
theorem endemicQuad_one_pos {R lam δ ω : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hω : ω < 1) :
    0 < endemicQuad R lam δ ω 1 := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  rw [endemicQuad_one_eq hR.ne' (by linarith) h1ω.ne']
  positivity

/-- Evaluation of the endemic quadratic at `z = 0`. -/
theorem endemicQuad_zero_eq (R lam δ ω : ℝ) :
    endemicQuad R lam δ ω 0 = (1 / (R * (1 - ω)) - 1) * (lam / (1 + δ)) := by
  rw [endemicQuad_def]
  ring

/-- `f(0) < 0` holds if and only if `1 / (1 - ω) < R`. -/
theorem endemicQuad_zero_lt_iff {R lam δ ω : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hω : ω < 1) :
    endemicQuad R lam δ ω 0 < 0 ↔ 1 / (1 - ω) < R := by
  have h1δ : 0 < 1 + δ := by linarith
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have hcoeff : 0 < lam / (1 + δ) := div_pos hlam h1δ
  rw [endemicQuad_zero_eq, mul_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hlt, _⟩)
    · linarith
    · have hlt1 : 1 / (R * (1 - ω)) < 1 := sub_lt_zero.mp hlt
      have hmul : 1 < R * (1 - ω) := (div_lt_one (mul_pos hR h1ω)).mp hlt1
      exact (div_lt_iff₀ h1ω).mpr hmul
  · intro hgt
    right
    refine ⟨sub_lt_zero.mpr ?_, hcoeff⟩
    rw [div_lt_one (mul_pos hR h1ω)]
    exact (div_lt_iff₀ h1ω).mp hgt

/-- `0 < f(0)` holds if and only if `R < 1 / (1 - ω)`. -/
theorem endemicQuad_zero_pos_iff {R lam δ ω : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hω : ω < 1) :
    0 < endemicQuad R lam δ ω 0 ↔ R < 1 / (1 - ω) := by
  have h1δ : 0 < 1 + δ := by linarith
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have hcoeff : 0 < lam / (1 + δ) := div_pos hlam h1δ
  rw [endemicQuad_zero_eq, mul_pos_iff]
  constructor
  · rintro (⟨hpos, _⟩ | ⟨_, hneg⟩)
    · have hgt1 : 1 < 1 / (R * (1 - ω)) := sub_pos.mp hpos
      have hmul : R * (1 - ω) < 1 := (one_lt_div (mul_pos hR h1ω)).mp hgt1
      exact (lt_div_iff₀ h1ω).mpr hmul
    · linarith
  · intro hlt
    left
    refine ⟨sub_pos.mpr ?_, hcoeff⟩
    rw [one_lt_div (mul_pos hR h1ω)]
    exact (lt_div_iff₀ h1ω).mp hlt

/-- `0 < f(0)` holds if and only if `1 - ω < 1 / R`. -/
theorem endemicQuad_zero_pos_iff_one_div {R lam δ ω : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hω : ω < 1) :
    0 < endemicQuad R lam δ ω 0 ↔ 1 - ω < 1 / R := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  rw [endemicQuad_zero_pos_iff hR hlam hδ hω, lt_div_iff₀ h1ω, lt_div_iff₀ hR, mul_comm]

private theorem existsUnique_root_Ioo_of_zero_neg_one_pos {R lam δ ω : ℝ}
    (hf0 : endemicQuad R lam δ ω 0 < 0) (hf1 : 0 < endemicQuad R lam δ ω 1) :
    ∃! z, z ∈ Set.Ioo (0 : ℝ) 1 ∧ endemicQuad R lam δ ω z = 0 := by
  rw [endemicQuad_zero_eq_vertex] at hf0
  rw [endemicQuad_one_eq_vertex] at hf1
  set zm := endemicQuadVertex R lam δ
  set fm := endemicQuad R lam δ ω zm
  have hfm_neg : fm < 0 := by
    have : 0 ≤ zm ^ 2 := sq_nonneg zm
    linarith
  have hpos : 0 < -fm := neg_pos.mpr hfm_neg
  set r := Real.sqrt (-fm)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = -fm := Real.sq_sqrt hpos.le
  rcases abs_lt_of_sq_lt_sq' (by linarith : zm ^ 2 < r ^ 2) hr_pos.le with
    ⟨hneg_r_lt_zm, hzm_lt_r⟩
  have h1zm_pos : 0 < 1 - zm := by
    by_contra hle
    have h1le : 1 ≤ zm := by linarith
    have : (1 - zm) ^ 2 < zm ^ 2 := by nlinarith
    linarith
  have hr_lt_1zm : r < 1 - zm := lt_of_sq_lt_sq_nonneg (by linarith) h1zm_pos.le
  refine ⟨zm + r, ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
  · rw [endemicQuad_eq_zero_iff_sq]
    change (zm + r - zm) ^ 2 = -fm
    have : (zm + r - zm) ^ 2 = r ^ 2 := by ring
    linarith
  · intro y ⟨⟨hy0, _⟩, hyf⟩
    rw [endemicQuad_eq_zero_iff_sq] at hyf
    change (y - zm) ^ 2 = -fm at hyf
    have hsq : (y - zm) ^ 2 = r ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> linarith

private theorem roots_Ioo_of_vertex_neg {R lam δ ω : ℝ}
    (hf0 : 0 < endemicQuad R lam δ ω 0) (hf1 : 0 < endemicQuad R lam δ ω 1)
    (hzm : endemicQuadVertex R lam δ ∈ Set.Ioo (0 : ℝ) 1)
    (hfm : endemicQuad R lam δ ω (endemicQuadVertex R lam δ) < 0) :
    ∃ z₁ z₂ : ℝ, 0 < z₁ ∧ z₁ < z₂ ∧ z₂ < 1 ∧
      endemicQuad R lam δ ω z₁ = 0 ∧ endemicQuad R lam δ ω z₂ = 0 := by
  rw [endemicQuad_zero_eq_vertex] at hf0
  rw [endemicQuad_one_eq_vertex] at hf1
  set zm := endemicQuadVertex R lam δ
  set fm := endemicQuad R lam δ ω zm
  have hpos : 0 < -fm := neg_pos.mpr hfm
  set r := Real.sqrt (-fm)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = -fm := Real.sq_sqrt hpos.le
  have hr_lt_zm : r < zm := lt_of_sq_lt_sq_nonneg (by linarith) hzm.1.le
  have hr_lt_1zm : r < 1 - zm := lt_of_sq_lt_sq_nonneg (by linarith) (sub_pos.mpr hzm.2).le
  refine ⟨zm - r, zm + r, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [endemicQuad_eq_zero_iff_sq]
    change (zm - r - zm) ^ 2 = -fm
    have : (zm - r - zm) ^ 2 = r ^ 2 := by ring
    linarith
  · rw [endemicQuad_eq_zero_iff_sq]
    change (zm + r - zm) ^ 2 = -fm
    have : (zm + r - zm) ^ 2 = r ^ 2 := by ring
    linarith

/-- If `f(0) * f(1) < 0`, then `f` has a unique root in `(0, 1)`. -/
theorem existsUnique_root_Ioc_of_zero_neg {R lam δ ω : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hω : ω < 1)
    (hsign : endemicQuad R lam δ ω 0 * endemicQuad R lam δ ω 1 < 0) :
    ∃! z, z ∈ Set.Ioo (0 : ℝ) 1 ∧ endemicQuad R lam δ ω z = 0 := by
  have hf1 : 0 < endemicQuad R lam δ ω 1 := endemicQuad_one_pos hR hlam hδ hω
  have hf0 : endemicQuad R lam δ ω 0 < 0 := by
    rcases mul_neg_iff.mp hsign with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · exact h
  exact existsUnique_root_Ioo_of_zero_neg_one_pos hf0 hf1

end BoundaryEvaluation

/-! ## 2. Sharp Characterization of a Unique Root in `(0, 1]` and Erratum 1 -/

section UniqueRootAndErratum1

private theorem existsUnique_Ioc_of_Ioo {R lam δ ω : ℝ}
    (hf1 : 0 < endemicQuad R lam δ ω 1)
    (h : ∃! z, z ∈ Set.Ioo (0 : ℝ) 1 ∧ endemicQuad R lam δ ω z = 0) :
    ∃! z, z ∈ Set.Ioc (0 : ℝ) 1 ∧ endemicQuad R lam δ ω z = 0 := by
  rcases h with ⟨z, ⟨hz, hfz⟩, huniq⟩
  refine ⟨z, ⟨⟨hz.1, hz.2.le⟩, hfz⟩, ?_⟩
  intro y ⟨hy, hfy⟩
  have hy1 : y ≠ 1 := by
    intro rfl
    linarith
  exact huniq y ⟨⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩, hfy⟩

/-- Exact three-case characterization of when `endemicQuad` has a unique root in `(0, 1]`. -/
theorem existsUnique_root_Ioc_zero_one_iff {R lam δ ω : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hω : ω < 1) :
    (∃! z, z ∈ Set.Ioc (0 : ℝ) 1 ∧ endemicQuad R lam δ ω z = 0) ↔
      endemicQuad R lam δ ω 0 < 0 ∨
      (endemicQuad R lam δ ω 0 = 0 ∧ 0 < endemicQuadVertex R lam δ) ∨
      (0 < endemicQuad R lam δ ω 0 ∧ endemicQuadVertex R lam δ ∈ Set.Ioo (0 : ℝ) 1 ∧
        endemicQuad R lam δ ω (endemicQuadVertex R lam δ) = 0) := by
  have hf1 : 0 < endemicQuad R lam δ ω 1 := endemicQuad_one_pos hR hlam hδ hω
  set zm := endemicQuadVertex R lam δ
  set fm := endemicQuad R lam δ ω zm
  have hf0_eq : endemicQuad R lam δ ω 0 = zm ^ 2 + fm := endemicQuad_zero_eq_vertex R lam δ ω
  have hf1_eq : endemicQuad R lam δ ω 1 = (1 - zm) ^ 2 + fm :=
    endemicQuad_one_eq_vertex R lam δ ω
  constructor
  · intro huniq
    rcases lt_trichotomy (endemicQuad R lam δ ω 0) 0 with hf0_neg | hf0_eq0 | hf0_pos
    · exact Or.inl hf0_neg
    · right; left
      refine ⟨hf0_eq0, ?_⟩
      have hfm : fm = -zm ^ 2 := by linarith
      have hzm_lt : 2 * zm < 1 := by
        have : (1 - zm) ^ 2 - zm ^ 2 = 1 - 2 * zm := by ring
        linarith
      by_contra hzm_le
      have hzm_nonpos : zm ≤ 0 := le_of_not_gt hzm_le
      rcases huniq with ⟨z, ⟨⟨hz0, _⟩, hfz⟩, _⟩
      rw [endemicQuad_eq_zero_iff_sq] at hfz
      change (z - zm) ^ 2 = -fm at hfz
      have hsq : (z - zm) ^ 2 = zm ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> linarith
    · right; right
      refine ⟨hf0_pos, ?_⟩
      rcases lt_trichotomy fm 0 with hfm_neg | hfm_zero | hfm_pos
      · exfalso
        have hpos : 0 < -fm := neg_pos.mpr hfm_neg
        set r := Real.sqrt (-fm)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
        have hr_sq : r ^ 2 = -fm := Real.sq_sqrt hpos.le
        rcases le_or_gt zm 0 with hzm_le0 | hzm_pos
        · have hsq_neg : r ^ 2 < (-zm) ^ 2 := by
            have : (-zm) ^ 2 = zm ^ 2 := by ring
            linarith
          have hzm_neg : r < -zm := lt_of_sq_lt_sq_nonneg hsq_neg (by linarith)
          rcases huniq with ⟨z, ⟨⟨hz0, _⟩, hfz⟩, _⟩
          rw [endemicQuad_eq_zero_iff_sq] at hfz
          change (z - zm) ^ 2 = -fm at hfz
          have hsq : (z - zm) ^ 2 = r ^ 2 := by linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> linarith
        · rcases le_or_gt 1 zm with h1le | hzm_lt1
          · have hsq_1 : r ^ 2 < (zm - 1) ^ 2 := by
              have : (zm - 1) ^ 2 = (1 - zm) ^ 2 := by ring
              linarith
            have h1zm_neg : r < zm - 1 := lt_of_sq_lt_sq_nonneg hsq_1 (by linarith)
            rcases huniq with ⟨z, ⟨⟨_, hz1⟩, hfz⟩, _⟩
            rw [endemicQuad_eq_zero_iff_sq] at hfz
            change (z - zm) ^ 2 = -fm at hfz
            have hsq : (z - zm) ^ 2 = r ^ 2 := by linarith
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> linarith
          · obtain ⟨z₁, z₂, hz1, hz12, hz2, hr1, hr2⟩ :=
              roots_Ioo_of_vertex_neg hf0_pos hf1 ⟨hzm_pos, hzm_lt1⟩ hfm_neg
            rcases huniq with ⟨z, _, hz_uniq⟩
            have h1 := hz_uniq z₁ ⟨⟨hz1, (hz12.trans hz2).le⟩, hr1⟩
            have h2 := hz_uniq z₂ ⟨⟨hz1.trans hz12, hz2.le⟩, hr2⟩
            linarith
      · refine ⟨?_, hfm_zero⟩
        rcases huniq with ⟨z, ⟨⟨hz0, hz1⟩, hfz⟩, _⟩
        rw [endemicQuad_eq_zero_iff_sq] at hfz
        change (z - zm) ^ 2 = -fm at hfz
        rw [hfm_zero, neg_zero, sq_eq_zero_iff] at hfz
        have hzeq : z = zm := by linarith
        subst hzeq
        have hzm1 : zm ≠ 1 := by
          intro h1
          have : (1 - zm) ^ 2 = 0 := by rw [h1]; norm_num
          linarith
        exact ⟨hz0, lt_of_le_of_ne hz1 hzm1⟩
      · exfalso
        rcases huniq with ⟨z, ⟨_, hfz⟩, _⟩
        rw [endemicQuad_sq_sub_vertex] at hfz
        change (z - zm) ^ 2 + fm = 0 at hfz
        have : 0 ≤ (z - zm) ^ 2 := sq_nonneg (z - zm)
        linarith
  · rintro (hf0_neg | ⟨hf0_zero, hzm_pos⟩ | ⟨_, hzm_mem, hfm_zero⟩)
    · exact existsUnique_Ioc_of_Ioo hf1 (existsUnique_root_Ioo_of_zero_neg_one_pos hf0_neg hf1)
    · have hfm : fm = -zm ^ 2 := by linarith
      have h2zm_lt1 : 2 * zm < 1 := by
        have : (1 - zm) ^ 2 - zm ^ 2 = 1 - 2 * zm := by ring
        linarith
      refine ⟨2 * zm, ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
      · rw [endemicQuad_eq_zero_iff_sq]
        change (2 * zm - zm) ^ 2 = -fm
        rw [hfm]
        ring
      · intro y ⟨⟨hy0, _⟩, hfy⟩
        rw [endemicQuad_eq_zero_iff_sq] at hfy
        change (y - zm) ^ 2 = -fm at hfy
        have hsq : (y - zm) ^ 2 = zm ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> linarith
    · refine ⟨zm, ⟨⟨hzm_mem.1, hzm_mem.2.le⟩, hfm_zero⟩, ?_⟩
      intro y ⟨_, hfy⟩
      rw [endemicQuad_eq_zero_iff_sq] at hfy
      change (y - zm) ^ 2 = -fm at hfy
      rw [hfm_zero, neg_zero, sq_eq_zero_iff] at hfy
      linarith

/-- Counterexample showing that `f(0) = 0` with `0 < z_m` yields a unique root in `(0, 1]`. -/
theorem erratum_unique_root_at_zero_counterexample :
    ∃ R lam δ ω : ℝ, 0 < R ∧ 0 < lam ∧ 0 < δ ∧ 0 ≤ ω ∧ ω < 1 ∧
      endemicQuad R lam δ ω 0 = 0 ∧
      ∃! z, z ∈ Set.Ioc (0 : ℝ) 1 ∧ endemicQuad R lam δ ω z = 0 := by
  refine ⟨2, 1 / 8, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩
  · rw [endemicQuad_def]
    norm_num
  · rw [existsUnique_root_Ioc_zero_one_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    right; left
    refine ⟨?_, ?_⟩
    · rw [endemicQuad_def]
      norm_num
    · rw [endemicQuadVertex_def]
      norm_num

/-- Counterexample showing that a fold double root at `0 < z_m < 1` with `f(0) > 0`
yields a unique root in `(0, 1]`. -/
theorem erratum_unique_root_fold_counterexample :
    ∃ R lam δ ω : ℝ, 0 < R ∧ 0 < lam ∧ 0 < δ ∧ 0 ≤ ω ∧ ω < 1 ∧
      0 < endemicQuad R lam δ ω 0 ∧
      endemicQuadVertex R lam δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃! z, z ∈ Set.Ioc (0 : ℝ) 1 ∧ endemicQuad R lam δ ω z = 0 := by
  refine ⟨23 / 12, 1 / 46, 1, 3 / 4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [endemicQuad_def]
    norm_num
  · rw [endemicQuadVertex_def]
    norm_num
  · rw [existsUnique_root_Ioc_zero_one_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    right; right
    refine ⟨?_, ?_, ?_⟩
    · rw [endemicQuad_def]
      norm_num
    · rw [endemicQuadVertex_def]
      norm_num
    · rw [endemicQuad_def, endemicQuadVertex_def]
      norm_num

end UniqueRootAndErratum1

/-! ## 3. Two Endemic Equilibria and Erratum 2 -/

section TwoEquilibriaAndErratum2

/-- Characterization of `0 < z_m < 1` in terms of `1 / R`. -/
theorem endemicQuadVertex_mem_Ioo_iff {R lam δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) :
    endemicQuadVertex R lam δ ∈ Set.Ioo (0 : ℝ) 1 ↔
      1 - (2 + lam) * (1 + δ) < 1 / R ∧ 1 / R < 1 - lam * (1 + δ) := by
  have h1δ : 0 < 1 + δ := by linarith
  have h2δ : 0 < 2 * (1 + δ) := by linarith
  have hzm : endemicQuadVertex R lam δ =
      (1 - 1 / R - lam * (1 + δ)) / (2 * (1 + δ)) := by
    rw [endemicQuadVertex_def]
    field_simp [hR.ne', h1δ.ne']
    ring
  rw [Set.mem_Ioo, hzm, div_pos_iff_of_pos_right h2δ, div_lt_one h2δ]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩

/-- Explicit value of the endemic quadratic at its vertex `z_m`. -/
theorem endemicQuad_vertex_eq (R lam δ ω : ℝ) :
    endemicQuad R lam δ ω (endemicQuadVertex R lam δ) =
      (1 / (R * (1 - ω)) - 1) * (lam / (1 + δ)) -
        (1 / 4) * ((1 - R) / (R * (1 + δ)) + lam) ^ 2 := by
  rw [endemicQuad_def, endemicQuadVertex_def]
  ring

private theorem four_mul_sq_vertex_eq {R lam δ ω : ℝ}
    (hR : R ≠ 0) (h1δ : 1 + δ ≠ 0) (h1ω : 1 - ω ≠ 0) :
    4 * (1 + δ) ^ 2 * endemicQuad R lam δ ω (endemicQuadVertex R lam δ) =
      twoEquilibriaLine lam δ ω (1 / R) - twoEquilibriaParabola lam δ (1 / R) := by
  rw [endemicQuad_vertex_eq, twoEquilibriaLine_def, twoEquilibriaParabola_def]
  field_simp
  ring

/-- Equivalence between `f(z_m) < 0` and the line-versus-parabola inequality
in `u = 1 / R` (requiring `R ≠ 0` to avoid totalized division by zero). -/
theorem endemicQuad_vertex_neg_iff {R lam δ ω : ℝ}
    (hR : R ≠ 0) (hδ : 0 ≤ δ) (hω : ω < 1) :
    endemicQuad R lam δ ω (endemicQuadVertex R lam δ) < 0 ↔
      twoEquilibriaLine lam δ ω (1 / R) < twoEquilibriaParabola lam δ (1 / R) := by
  have h1δ : 0 < 1 + δ := by linarith
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have hpos : 0 < 4 * (1 + δ) ^ 2 := by positivity
  have hid := four_mul_sq_vertex_eq hR h1δ.ne' h1ω.ne' (lam := lam) (ω := ω)
  constructor
  · intro hneg
    have : 4 * (1 + δ) ^ 2 * endemicQuad R lam δ ω (endemicQuadVertex R lam δ) < 0 :=
      mul_neg_of_pos_of_neg hpos hneg
    linarith
  · intro hlt
    have hmul : 4 * (1 + δ) ^ 2 * endemicQuad R lam δ ω (endemicQuadVertex R lam δ) < 0 := by
      linarith
    nlinarith

/-- Necessary and sufficient condition for two distinct roots `0 < z₁ < z₂ ≤ 1`. -/
theorem exists_two_roots_Ioc_zero_one_iff {R lam δ ω : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hω : ω < 1) :
    (∃ z₁ z₂, 0 < z₁ ∧ z₁ < z₂ ∧ z₂ ≤ 1 ∧
        endemicQuad R lam δ ω z₁ = 0 ∧ endemicQuad R lam δ ω z₂ = 0) ↔
      0 < endemicQuad R lam δ ω 0 ∧
      endemicQuadVertex R lam δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      endemicQuad R lam δ ω (endemicQuadVertex R lam δ) < 0 := by
  constructor
  · rintro ⟨z₁, z₂, hz1_pos, hz12, hz2_le1, hfz1, hfz2⟩
    set zm := endemicQuadVertex R lam δ
    set fm := endemicQuad R lam δ ω zm
    rw [endemicQuad_eq_zero_iff_sq] at hfz1 hfz2
    change (z₁ - zm) ^ 2 = -fm at hfz1
    change (z₂ - zm) ^ 2 = -fm at hfz2
    have hsq : (z₁ - zm) ^ 2 = (z₂ - zm) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exfalso; linarith
    · have hzm_eq : zm = (z₁ + z₂) / 2 := by linarith
      have hzm_mem : zm ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hfm_neg : fm < 0 := by
        have hdiff : z₂ - zm = (z₂ - z₁) / 2 := by linarith
        have hsq_pos : 0 < (z₂ - zm) ^ 2 := by
          rw [hdiff]
          positivity
        linarith
      have hf0_pos : 0 < endemicQuad R lam δ ω 0 := by
        rw [endemicQuad_zero_eq_vertex]
        change 0 < zm ^ 2 + fm
        have hid : zm ^ 2 - (z₂ - zm) ^ 2 = z₁ * z₂ := by
          rw [hzm_eq]
          ring
        have hprod : 0 < z₁ * z₂ := mul_pos hz1_pos (lt_trans hz1_pos hz12)
        linarith
      exact ⟨hf0_pos, hzm_mem, hfm_neg⟩
  · rintro ⟨hf0_pos, hzm_mem, hfm_neg⟩
    obtain ⟨z₁, z₂, h1, h12, h2, r1, r2⟩ :=
      roots_Ioo_of_vertex_neg hf0_pos (endemicQuad_one_pos hR hlam hδ hω) hzm_mem hfm_neg
    exact ⟨z₁, z₂, h1, h12, h2.le, r1, r2⟩

/-- Two distinct endemic roots in `(0, 1]` require `λ * (1 + δ) < ω`. -/
theorem scaledVaccRate_mul_one_add_lt_of_two_roots {R lam δ ω : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hω : ω < 1)
    (htwo : ∃ z₁ z₂, 0 < z₁ ∧ z₁ < z₂ ∧ z₂ ≤ 1 ∧
      endemicQuad R lam δ ω z₁ = 0 ∧ endemicQuad R lam δ ω z₂ = 0) :
    lam * (1 + δ) < ω := by
  obtain ⟨hf0, hzm, _⟩ := (exists_two_roots_Ioc_zero_one_iff hR hlam hδ hω).mp htwo
  have h1 := (endemicQuad_zero_pos_iff_one_div hR hlam hδ hω).mp hf0
  have h2 := (endemicQuadVertex_mem_Ioo_iff hR hδ).mp hzm
  linarith

/-- Exact `1 / R` interval where two distinct endemic equilibria exist when `λ * (1 + δ) < ω`. -/
theorem exists_two_roots_region_of_lt_omega {lam δ ω : ℝ}
    (hlam : 0 < lam) (hδ : 0 ≤ δ) (hω : ω < 1) (hlt : lam * (1 + δ) < ω) :
    ∃ u_upper ∈ Set.Ioo (max (1 - ω) (1 - (2 + lam) * (1 + δ))) (1 - lam * (1 + δ)),
      twoEquilibriaLine lam δ ω u_upper = twoEquilibriaParabola lam δ u_upper ∧
      ∀ R : ℝ, 0 < R →
        (1 / R ∈ Set.Ioo (max (1 - ω) (1 - (2 + lam) * (1 + δ))) u_upper ↔
          ∃ z₁ z₂, 0 < z₁ ∧ z₁ < z₂ ∧ z₂ ≤ 1 ∧
            endemicQuad R lam δ ω z₁ = 0 ∧ endemicQuad R lam δ ω z₂ = 0) := by
  set A := 1 - ω
  set B := 1 - lam * (1 + δ)
  set C := 1 - (2 + lam) * (1 + δ)
  set m := 4 * (lam * (1 + δ)) / (1 - ω)
  have h1δ : 0 < 1 + δ := by linarith
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have hm_pos : 0 < m := by positivity
  have hAB : A < B := by dsimp only [A, B]; linarith
  have hCA : C < A := by
    have h2lam : 2 < (2 + lam) * (1 + δ) := by nlinarith
    have hω_pos : 0 < ω := lt_trans (mul_pos hlam h1δ) hlt
    dsimp only [A, C]
    linarith
  have hmax : max A C = A := max_eq_left hCA.le
  set D := m ^ 2 + 4 * m * (B - A)
  have hD_pos : 0 < D := by positivity
  set s := Real.sqrt D
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
  have hs_sq : s ^ 2 = D := Real.sq_sqrt hD_pos.le
  set u_upper := B + (m - s) / 2
  set u₂ := B + (m + s) / 2
  have hm_lt_s : m < s := by
    rw [← Real.sqrt_sq hm_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg m) (by linarith [mul_pos hm_pos (sub_pos.mpr hAB)])
  have hs_lt_rhs : s < m + 2 * (B - A) := by
    refine Real.sqrt_lt' (by linarith) |>.mpr ?_
    have hdiff_sq : 0 < 4 * (B - A) ^ 2 := by positivity
    nlinarith
  have hu_mem : u_upper ∈ Set.Ioo (max A C) B := by
    rw [hmax]
    dsimp only [u_upper]
    exact ⟨by linarith, by linarith⟩
  have hfactor : ∀ u : ℝ,
      twoEquilibriaParabola lam δ u - twoEquilibriaLine lam δ ω u =
        (u - u_upper) * (u - u₂) := by
    intro u
    rw [twoEquilibriaParabola_def, twoEquilibriaLine_def]
    change (u - B) ^ 2 - m * (u - A) = (u - u_upper) * (u - u₂)
    have hsub :
        (u - B) ^ 2 - m * (u - A) = (u - u_upper) * (u - u₂) + (s ^ 2 - D) / 4 := by
      dsimp only [u_upper, u₂, D]
      ring
    rw [hsub, hs_sq]
    ring
  refine ⟨u_upper, hu_mem, ?_, ?_⟩
  · have h0 := hfactor u_upper
    simp only [sub_self, zero_mul] at h0
    linarith
  · intro R hR
    rw [hmax, exists_two_roots_Ioc_zero_one_iff hR hlam hδ hω,
      endemicQuad_zero_pos_iff_one_div hR hlam hδ hω,
      endemicQuadVertex_mem_Ioo_iff hR hδ,
      endemicQuad_vertex_neg_iff hR.ne' hδ hω]
    have hdiff := hfactor (1 / R)
    have hBu2 : B < u₂ := by
      dsimp only [u₂]
      linarith
    constructor
    · rintro ⟨hA_lt, hlt_upper⟩
      have hlt_B : 1 / R < B := lt_trans hlt_upper hu_mem.2
      have hC_lt : C < 1 / R := lt_trans hCA hA_lt
      have hneg1 : 1 / R - u_upper < 0 := sub_neg.mpr hlt_upper
      have hneg2 : 1 / R - u₂ < 0 := sub_neg.mpr (lt_trans hlt_B hBu2)
      have hpos : 0 < (1 / R - u_upper) * (1 / R - u₂) := mul_pos_of_neg_of_neg hneg1 hneg2
      exact ⟨hA_lt, ⟨hC_lt, hlt_B⟩, by linarith⟩
    · rintro ⟨hA_lt, ⟨_, hlt_B⟩, hline⟩
      have hpos : 0 < (1 / R - u_upper) * (1 / R - u₂) := by linarith
      have hneg2 : 1 / R - u₂ < 0 := sub_neg.mpr (lt_trans hlt_B hBu2)
      have hneg1 : 1 / R - u_upper < 0 := by
        rcases mul_pos_iff.mp hpos with ⟨_, h⟩ | ⟨h, _⟩
        · linarith
        · exact h
      exact ⟨hA_lt, sub_neg.mp hneg1⟩

/-- Counterexample showing that `ω > λ (1 - δ)` does not guarantee two endemic roots. -/
theorem erratum_omega_gt_lam_one_sub_delta_insufficient :
    ∃ lam δ ω : ℝ, 0 < lam ∧ 0 < δ ∧ 0 ≤ ω ∧ ω < 1 ∧ lam * (1 - δ) < ω ∧
      ∀ R : ℝ, 0 < R →
        ¬ ∃ z₁ z₂, 0 < z₁ ∧ z₁ < z₂ ∧ z₂ ≤ 1 ∧
          endemicQuad R lam δ ω z₁ = 0 ∧ endemicQuad R lam δ ω z₂ = 0 := by
  refine ⟨1, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro R hR htwo
  have hlt := scaledVaccRate_mul_one_add_lt_of_two_roots hR (by norm_num) (by norm_num)
    (by norm_num) htwo
  linarith

end TwoEquilibriaAndErratum2

/-! ## 4. Fold Bifurcation Formula, Erratum 3, and Figure 2(c) Bounds -/

section FoldBifurcationAndErratum3

/-- Exact rational identity expressing the discriminant of `endemicQuad` in terms of
`β, γ, ν, δ, ω`. -/
theorem endemicQuad_discriminant_eq {β γ ν δ ω : ℝ}
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : 1 + δ ≠ 0) (hω : 1 - ω ≠ 0) :
    ((1 - β / γ) / ((β / γ) * (1 + δ)) + ν / β) ^ 2 -
        4 * (1 / ((β / γ) * (1 - ω)) - 1) * ((ν / β) / (1 + δ)) =
      ((β - (γ - ν * (1 + δ))) ^ 2 - 4 * γ * ν * (1 + δ) * (ω / (1 - ω))) /
        (β ^ 2 * (1 + δ) ^ 2) := by
  field_simp
  ring

/-- Relation between the discriminant expression and `-4 * f(z_m)` under `R = β / γ` and
`λ = ν / β`. -/
theorem endemicQuad_vertex_reproRatio_eq (β γ ν δ ω : ℝ) :
    -4 * endemicQuad (reproRatio β γ) (scaledVaccRate ν β) δ ω
        (endemicQuadVertex (reproRatio β γ) (scaledVaccRate ν β) δ) =
      ((1 - β / γ) / ((β / γ) * (1 + δ)) + ν / β) ^ 2 -
        4 * (1 / ((β / γ) * (1 - ω)) - 1) * ((ν / β) / (1 + δ)) := by
  rw [endemicQuad_vertex_eq, reproRatio_def, scaledVaccRate_def]
  ring

/-- The discriminant vanishes at `(β, γ, ν, δ, ω)` if and only if `β` equals `foldBetaPlus` or
`foldBetaMinus`. -/
theorem endemicQuad_discriminant_eq_zero_iff {β γ ν δ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hδ : 0 ≤ δ) (hω0 : 0 ≤ ω) (hω1 : ω < 1) :
    ((1 - β / γ) / ((β / γ) * (1 + δ)) + ν / β) ^ 2 -
        4 * (1 / ((β / γ) * (1 - ω)) - 1) * ((ν / β) / (1 + δ)) = 0 ↔
      β = foldBetaPlus γ ν δ ω ∨ β = foldBetaMinus γ ν δ ω := by
  have h1δ : 0 < 1 + δ := by linarith
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω1
  have hdenom : β ^ 2 * (1 + δ) ^ 2 ≠ 0 := by positivity
  rw [endemicQuad_discriminant_eq hβ.ne' hγ.ne' h1δ.ne' h1ω.ne', div_eq_zero_iff]
  have hrad_nonneg : 0 ≤ γ * ν * (1 + δ) * (ω / (1 - ω)) := by positivity
  set s := Real.sqrt (γ * ν * (1 + δ) * (ω / (1 - ω)))
  have hs_sq : s ^ 2 = γ * ν * (1 + δ) * (ω / (1 - ω)) := Real.sq_sqrt hrad_nonneg
  have hnum_eq :
      (β - (γ - ν * (1 + δ))) ^ 2 - 4 * γ * ν * (1 + δ) * (ω / (1 - ω)) = 0 ↔
        (β - (γ - ν * (1 + δ))) ^ 2 = (2 * s) ^ 2 := by
    have h4 : 4 * γ * ν * (1 + δ) * (ω / (1 - ω)) = (2 * s) ^ 2 := by
      calc
        4 * γ * ν * (1 + δ) * (ω / (1 - ω)) = 4 * s ^ 2 := by rw [hs_sq]; ring
        _ = (2 * s) ^ 2 := by ring
    rw [h4, sub_eq_zero]
  rw [or_iff_left hdenom, hnum_eq, sq_eq_sq_iff_eq_or_eq_neg, foldBetaPlus_def, foldBetaMinus_def]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

/-- At `ω = 1 / 2`, the general fold formula agrees with `paperFoldBetaPlus`. -/
theorem foldBetaPlus_half_eq_paperFoldBetaPlus (γ ν δ : ℝ) :
    foldBetaPlus γ ν δ (1 / 2) = paperFoldBetaPlus γ ν δ := by
  rw [foldBetaPlus_def, paperFoldBetaPlus_def]
  have hhalf : ((1 / 2 : ℝ) / (1 - 1 / 2)) = 1 := by norm_num
  rw [hhalf, mul_one]

/-- Counterexample showing that for `ω ≠ 1 / 2`, `paperFoldBetaPlus` fails to annihilate
the discriminant, whereas `foldBetaPlus` does. -/
theorem erratum_paperFoldBetaPlus_counterexample :
    ∃ γ ν δ ω : ℝ, 0 < γ ∧ 0 < ν ∧ 0 < δ ∧ 0 ≤ ω ∧ ω < 1 ∧
      0 < paperFoldBetaPlus γ ν δ ∧
      ((1 - paperFoldBetaPlus γ ν δ / γ) /
        ((paperFoldBetaPlus γ ν δ / γ) * (1 + δ)) +
          ν / paperFoldBetaPlus γ ν δ) ^ 2 -
        4 * (1 / ((paperFoldBetaPlus γ ν δ / γ) * (1 - ω)) - 1) *
          ((ν / paperFoldBetaPlus γ ν δ) / (1 + δ)) ≠ 0 ∧
      0 < foldBetaPlus γ ν δ ω ∧
      ((1 - foldBetaPlus γ ν δ ω / γ) /
        ((foldBetaPlus γ ν δ ω / γ) * (1 + δ)) +
          ν / foldBetaPlus γ ν δ ω) ^ 2 -
        4 * (1 / ((foldBetaPlus γ ν δ ω / γ) * (1 - ω)) - 1) *
          ((ν / foldBetaPlus γ ν δ ω) / (1 + δ)) = 0 := by
  refine ⟨1, 1 / 2, 1, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hpaper : paperFoldBetaPlus 1 (1 / 2) 1 = 2 := by
    rw [paperFoldBetaPlus_def]
    norm_num
  have hfold_pos : 0 < foldBetaPlus 1 (1 / 2) 1 (3 / 4) := by
    rw [foldBetaPlus_def]
    positivity
  refine ⟨by linarith, ?_, hfold_pos, ?_⟩
  · rw [hpaper]
    norm_num
  · rw [endemicQuad_discriminant_eq_zero_iff hfold_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact Or.inl rfl

/-- Verified numerical bounds `0.133 < foldBetaPlus 0.1 0.0003 10 (1 / 2) < 0.13304`. -/
theorem foldBetaPlus_fig2c_bounds :
    0.133 < foldBetaPlus 0.1 0.0003 10 (1 / 2) ∧
      foldBetaPlus 0.1 0.0003 10 (1 / 2) < 0.13304 := by
  rw [foldBetaPlus_half_eq_paperFoldBetaPlus, paperFoldBetaPlus_def]
  have hprod : (0.1 : ℝ) * 0.0003 * (1 + 10) = 0.00033 := by norm_num
  rw [hprod]
  have hlo : (0.01815 : ℝ) < Real.sqrt 0.00033 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 0.00033 < (0.01817 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

end FoldBifurcationAndErratum3

end Papers.arxiv_2501_17305
