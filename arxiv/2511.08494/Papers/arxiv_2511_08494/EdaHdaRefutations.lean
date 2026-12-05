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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Papers.arxiv_2511_08494.Axioms

/-!
# Refutations of `E_{da}`, Lemma 1, Conservative Extension, Model Eq. (3), `H_{da}`, and `E_{da}^n`

This module formalizes standard-Lean-axiom refutations of the flawed angle-measure claims in
Sections 4, 5, 8, and 9 of arXiv:2511.08494v1:

1. Inconsistency of `edaTheory` (`§4`, L1773–1831) via `Def. 5 + A2 + A4` (using the degenerate
   congruence `∠vvv ≡ ∠pvq` witnessed by `p'' = v, q'' = v`).
2. Independent incompatibility of `Axiom A3` + `Def. 6` with `Lemma 1` (`lem:Lemma1`, L1845–1857)
   in any model of `d2Sentence` and `rcf2Sentence`.
3. Failure of the Section 4 conservative-extension claim (`L1733–1768`, `L1907–1911`) of
   `edaTheory` over `edTheory`.
4. Unsatisfiability of `edaTheory` over the Euclidean plane (`edRealEucWithAngle a`) for every
   angle function `a`, and totalization-free refutations for every total extension `a` agreeing
   with the paper's coordinate angle formula `Eq. (3)` (`paperEq3Angle`,
   `eq:Def-of-Angle-in-Model`, L2031, L2054) on non-degenerate triples `p ≠ v ∧ q ≠ v`, showing
   that every such extension violates `Axiom A2` and `Axiom A3` (while `paperEq3Angle` itself
   satisfies `Axiom A1` and `Axiom A4`).
5. Inconsistency of the hyperbolic system `hdaTheory` (`§8`, L2308–2342) and failure of
   `Axiom D5-h` (`AAA → SSS`) on `edRealEucWithAngle a` for every total extension `a` agreeing
   with `paperEq3Angle` on non-degenerate triples.
6. Inconsistency of the higher-dimensional systems `edanTheory n` for all `n ≥ 2` (`§9`,
   L2343–2372).

## Main declarations

- `Papers.arxiv_2511_08494.edaTheory_inconsistent_def5_a2_a4`, `not_edaTheory_isSatisfiable`:
  inconsistency of `edaTheory`.
- `Papers.arxiv_2511_08494.a3Sentence_forces_self_vertex_nonzero`,
  `a3Sentence_not_compatible_with_lem1`: refutation of Lemma 1 under `A3`.
- `Papers.arxiv_2511_08494.edaTheory_not_conservative_over_ed`: non-conservativity over `E_d`.
- `Papers.arxiv_2511_08494.not_edRealEucWithAngle_models_edaTheory`, `paperEq3Angle`,
  `edRealEucWithAngle_eq3_ext_not_models_a2`, `edRealEucWithAngle_eq3_ext_not_models_a3`,
  `edRealEucWithAngle_paperEq3_models_a1`, `edRealEucWithAngle_paperEq3_models_a4`: Section 5
  model refutations.
- `Papers.arxiv_2511_08494.hdaTheory_inconsistent`, `not_hdaTheory_isSatisfiable`,
  `edRealEucWithAngle_eq3_ext_not_models_d5h`: Section 8 refutations.
- `Papers.arxiv_2511_08494.edanTheory_inconsistent`, `not_edanTheory_isSatisfiable`: Section 9
  refutations.
-/

public section

namespace Papers.arxiv_2511_08494

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage RealInnerProductSpace

section CoreInconsistency

private lemma geomBetween_self_left_of_d2_rcf2 {M : GeomSort → Type*} [edLang.MSStructure M]
    (hrcf2 : M ⊨ rcf2Sentence) (hd2 : M ⊨ d2Sentence) (v x : M .point) :
    geomBetween v v x := by
  rw [geomBetween_iff, (realize_d2Sentence.mp hd2 v v).mpr rfl,
    (realize_rcf2Sentence.mp hrcf2) (geomDist v x)]

private lemma geomAngleCong_self_vertex_left {M : GeomSort → Type*} [edLang.MSStructure M]
    (hrcf2 : M ⊨ rcf2Sentence) (hd2 : M ⊨ d2Sentence) (p v q : M .point) :
    geomAngleCong v v v p v q :=
  ⟨v, v, ⟨rfl, rfl, rfl⟩,
    Or.inl (geomBetween_self_left_of_d2_rcf2 hrcf2 hd2 v p),
    Or.inl (geomBetween_self_left_of_d2_rcf2 hrcf2 hd2 v q)⟩

private lemma inconsistent_of_core_and_a2_a4 {M : GeomSort → Type*} [edaLang.MSStructure M]
    (hrcf : let := edToEda.reduct M; M ⊨ rcfTheory)
    (hd1 : let := edToEda.reduct M; M ⊨ d1Sentence)
    (hd2 : let := edToEda.reduct M; M ⊨ d2Sentence)
    (hd4 : let := edToEda.reduct M; M ⊨ d4Sentence)
    (hne : ∃ p v : M .point, p ≠ v)
    (ha2 : M ⊨ a2Sentence)
    (ha4 : M ⊨ a4Sentence) : False := by
  let := edToEda.reduct M
  have hrcf2 : M ⊨ rcf2Sentence := hrcf _ rcf2_mem_rcfTheory
  obtain ⟨p, v, hpv⟩ := hne
  obtain ⟨q, hbet, hdist_vq⟩ :=
    realize_d4Sentence.mp hd4 p v (geomDist v p) (realize_d1Sentence.mp hd1 v p)
  have hqv : q ≠ v := by
    intro hq
    rw [hq, (realize_d2Sentence.mp hd2 v v).mpr rfl] at hdist_vq
    exact hpv ((realize_d2Sentence.mp hd2 v p).mp hdist_vq.symm).symm
  have ha_pvq : geomAngle p v q = geomNat (M := M) 180 :=
    (realize_a4Sentence.mp ha4 p v q).mp ⟨hbet, hpv, hqv⟩
  have hcong : geomAngleCong v v v p v q :=
    geomAngleCong_self_vertex_left hrcf2 hd2 p v q
  have ha_vvv : geomAngle v v v = geomNat (M := M) 180 :=
    ((realize_a2Sentence.mp ha2 v v v p v q).mp hcong).trans ha_pvq
  have hself : geomBetween v v v ∧ v ≠ v ∧ v ≠ v :=
    (realize_a4Sentence.mp ha4 v v v).mpr ha_vvv
  exact hself.2.1 rfl

/-- Section 4 (`L1773–1831`): `edaTheory` is inconsistent via `Def. 5 + A2 + A4` (without `A3` or
`D5`). -/
theorem edaTheory_inconsistent_def5_a2_a4 {M : GeomSort → Type*} [edaLang.MSStructure M]
    (hM : M ⊨ edaTheory) : False := by
  let := edToEda.reduct M
  obtain ⟨hed, _, ha2, _, ha4⟩ := models_edaTheory_iff.mp hM
  obtain ⟨hrcf, hd1, hd2, _, hd4, _, hd6, _⟩ := models_edTheory_iff.mp hed
  obtain ⟨p₀, p₁, _, hne01, _, _⟩ := realize_d6Sentence.mp hd6
  have hp01 : p₀ ≠ p₁ := fun h ↦ hne01 ((realize_d2Sentence.mp hd2 p₀ p₁).mpr h)
  exact inconsistent_of_core_and_a2_a4 hrcf hd1 hd2 hd4 ⟨p₀, p₁, hp01⟩ ha2 ha4

/-- `edaTheory` is unsatisfiable (`¬ edaTheory.IsSatisfiable`). -/
theorem not_edaTheory_isSatisfiable : ¬ edaTheory.IsSatisfiable := by
  rintro ⟨M, _, hM⟩
  exact edaTheory_inconsistent_def5_a2_a4 hM

end CoreInconsistency

section Lemma1AndConservativity

/-- Independent Section 4 pathology (`lem:Lemma1`, L1845–1857): in any `edaLang`-structure
satisfying `D2`, `RCF2`, and `A3`, `geomAngleAddCommon v v v v` is false, so `A3` forces
`a(v, v, v) + a(v, v, v) ≠ a(v, v, v)`. -/
theorem a3Sentence_forces_self_vertex_nonzero {M : GeomSort → Type*} [edaLang.MSStructure M]
    (hd2 : let := edToEda.reduct M; M ⊨ d2Sentence)
    (hrcf2 : let := edToEda.reduct M; M ⊨ rcf2Sentence)
    (ha3 : M ⊨ a3Sentence) (v : M .point) :
    (let := edToEda.reduct M; geomAdd (geomAngle v v v) (geomAngle v v v) ≠ geomAngle v v v) := by
  let := edToEda.reduct M
  have hbet : geomBetween v v v := geomBetween_self_left_of_d2_rcf2 hrcf2 hd2 v v
  have hnot_add : ¬ geomAngleAddCommon v v v v := by
    rw [geomAngleAddCommon_iff]
    rintro (⟨hnb, _⟩ | ⟨_, hv, _, _⟩)
    · exact hnb hbet
    · exact hv rfl
  exact fun heq ↦ hnot_add ((realize_a3Sentence.mp ha3 v v v v).mpr heq)

/-- `Axiom A3` and `Lemma 1` (`a(s, v, s) = 0`) cannot both hold in any `edaLang`-structure
satisfying `D2` and `RCF2` with at least one point `v`. -/
theorem a3Sentence_not_compatible_with_lem1 {M : GeomSort → Type*} [edaLang.MSStructure M]
    (hd2 : let := edToEda.reduct M; M ⊨ d2Sentence)
    (hrcf2 : let := edToEda.reduct M; M ⊨ rcf2Sentence)
    (v : M .point) :
    ¬ (M ⊨ a3Sentence ∧ M ⊨ lem1SelfAngleZeroSentence) := by
  let := edToEda.reduct M
  rintro ⟨ha3, hlem1⟩
  have hzero : geomAngle v v v = geomZero := realize_lem1SelfAngleZeroSentence.mp hlem1 v v
  have hsum : geomAdd (geomAngle v v v) (geomAngle v v v) = geomAngle v v v := by
    rw [hzero, realize_rcf2Sentence.mp hrcf2 geomZero]
  exact a3Sentence_forces_self_vertex_nonzero hd2 hrcf2 ha3 v hsum

/-- Refutation of Section 4 conservative extension (`L1733–1768`, `L1907–1911`): `edaTheory`
entails `edToEda.onSentence ⊥` vacuously because it is unsatisfiable, whereas `edTheory` is
satisfied by `edRealEucStructure` and does not entail `⊥`. -/
theorem edaTheory_not_conservative_over_ed :
    ¬ (∀ φ : edLang.MSSentence, (edaTheory ⊨ᵇ edToEda.onSentence φ) → (edTheory ⊨ᵇ φ)) := by
  intro hcons
  have heda_bot : edaTheory ⊨ᵇ edToEda.onSentence (⊥ : edLang.MSSentence) := by
    intro M₀ _ hM₀ _ _
    exact False.elim (edaTheory_inconsistent_def5_a2_a4 hM₀)
  have hed_bot : edTheory ⊨ᵇ (⊥ : edLang.MSSentence) := hcons ⊥ heda_bot
  let := instEdMSStructureRealEd (P := EuclideanSpace ℝ (Fin 2))
  exact hed_bot edRealEucStructure edRealEucStructure_models_edTheory
    (fun _ e ↦ Empty.elim e) BVar.elimNil

end Lemma1AndConservativity

section EuclideanEq3Refutations

/-- Section 5 consistency claim (`L2017–2058`): no angle interpretation `a` on the Euclidean plane
makes `edRealEucWithAngle a` a model of `edaTheory`. -/
theorem not_edRealEucWithAngle_models_edaTheory
    (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ (edRealEucWithAngle a ⊨ edaTheory) := by
  let := instEdaMSStructureEdRealEucWithAngle a
  intro hM
  exact edaTheory_inconsistent_def5_a2_a4 hM

/-- The paper's coordinate angle measure `Eq. (3)` (`eq:Def-of-Angle-in-Model`, L2031, L2054):
`a(p, v, q) = (180 / π) * arccos (⟪p - v, q - v⟫ / (‖p - v‖ * ‖q - v‖))`. The paper specifies
`Eq. (3)` on non-degenerate triples `p ≠ v ∧ q ≠ v`. The refutation theorems below quantify over
every total extension `a` agreeing with `paperEq3Angle` on `p ≠ v ∧ q ≠ v`, independent of any
division-by-zero convention. -/
noncomputable def paperEq3Angle (p v q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (180 / Real.pi) * Real.arccos (⟪p - v, q - v⟫ / (‖p - v‖ * ‖q - v‖))

private lemma paperEq3Angle_symm (p v q : EuclideanSpace ℝ (Fin 2)) :
    paperEq3Angle p v q = paperEq3Angle q v p := by
  simp only [paperEq3Angle, real_inner_comm, mul_comm]

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma pt2_ne_of_fst_ne {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    pt2 x₁ y₁ ≠ pt2 x₂ y₂ := by
  intro heq
  apply h
  simpa [pt2] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq

private lemma pt2_ne_of_snd_ne {x₁ y₁ x₂ y₂ : ℝ} (h : y₁ ≠ y₂) :
    pt2 x₁ y₁ ≠ pt2 x₂ y₂ := by
  intro heq
  apply h
  simpa [pt2] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq

private lemma pt2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    pt2 x₁ y₁ - pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

private lemma inner_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪pt2 x₁ y₁, pt2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [pt2, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_pt2_zero (x : ℝ) : ‖pt2 x 0‖ = |x| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [pt2, Real.sqrt_sq_eq_abs]

private lemma norm_pt2_zero_fst (y : ℝ) : ‖pt2 0 y‖ = |y| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [pt2, Real.sqrt_sq_eq_abs]

private lemma dist_pt2_zero (x₁ x₂ : ℝ) : dist (pt2 x₁ 0) (pt2 x₂ 0) = |x₁ - x₂| := by
  rw [dist_eq_norm, pt2_sub, sub_zero, norm_pt2_zero]

private lemma dist_pt2_zero_fst (y₁ y₂ : ℝ) : dist (pt2 0 y₁) (pt2 0 y₂) = |y₁ - y₂| := by
  rw [dist_eq_norm, pt2_sub, sub_zero, norm_pt2_zero_fst]

private lemma dist_pt2_one_zero_zero_one_ne_two : dist (pt2 1 0) (pt2 0 1) ≠ 2 := by
  intro h
  have hsq : dist (pt2 1 0) (pt2 0 1) ^ 2 = 4 := by
    rw [h]
    norm_num
  rw [dist_eq_norm, pt2_sub, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hsq
  simp only [pt2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs] at hsq
  have hnn : (0 : ℝ) ≤ (1 - 0) ^ 2 + (0 - 1) ^ 2 := by positivity
  rw [Real.sq_sqrt hnn] at hsq
  norm_num at hsq

private lemma paperEq3Angle_pt2_one_zero_two :
    paperEq3Angle (pt2 1 0) (pt2 0 0) (pt2 2 0) = 0 := by
  simp only [paperEq3Angle, pt2_sub, sub_zero, inner_pt2, norm_pt2_zero]
  norm_num

private lemma paperEq3Angle_pt2_one_zero_neg_one :
    paperEq3Angle (pt2 1 0) (pt2 0 0) (pt2 (-1) 0) = 180 := by
  simp only [paperEq3Angle, pt2_sub, sub_zero, inner_pt2, norm_pt2_zero]
  norm_num [Real.pi_ne_zero]

private lemma paperEq3Angle_pt2_one_zero_zero_one :
    paperEq3Angle (pt2 1 0) (pt2 0 0) (pt2 0 1) = 90 := by
  simp only [paperEq3Angle, pt2_sub, sub_zero, inner_pt2, norm_pt2_zero, norm_pt2_zero_fst]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  norm_num
  field_simp [hpi]
  norm_num

private lemma paperEq3Angle_pt2_two_zero_four :
    paperEq3Angle (pt2 2 0) (pt2 0 0) (pt2 4 0) = 0 := by
  simp only [paperEq3Angle, pt2_sub, sub_zero, inner_pt2, norm_pt2_zero]
  norm_num

private lemma paperEq3Angle_pt2_zero_one_two :
    paperEq3Angle (pt2 0 0) (pt2 1 0) (pt2 2 0) = 180 := by
  simp only [paperEq3Angle, pt2_sub, sub_zero, inner_pt2, norm_pt2_zero]
  norm_num [Real.pi_ne_zero]

private lemma paperEq3Angle_pt2_zero_two_four :
    paperEq3Angle (pt2 0 0) (pt2 2 0) (pt2 4 0) = 180 := by
  simp only [paperEq3Angle, pt2_sub, sub_zero, inner_pt2, norm_pt2_zero]
  norm_num [Real.pi_ne_zero]

/-- Every total extension `a` agreeing with `paperEq3Angle` on non-degenerate triples violates
`Axiom A2`: in `ℝ²`, `∠(0,0)(0,0)(1,0)` is congruent under `Def. 5` to both
`∠(1,0)(0,0)(2,0)` (angle `0`) and `∠(1,0)(0,0)(-1,0)` (angle `180`), forcing `0 = 180`. -/
theorem edRealEucWithAngle_eq3_ext_not_models_a2
    (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ)
    (ha : ∀ p v q, p ≠ v → q ≠ v → a p v q = paperEq3Angle p v q) :
    ¬ (edRealEucWithAngle a ⊨ a2Sentence) := by
  let := instEdaMSStructureEdRealEucWithAngle a
  intro ha2
  let p₀ := pt2 0 0
  let p₁ := pt2 1 0
  let p₂ := pt2 2 0
  let pm1 := pt2 (-1) 0
  have hcong₁ : @geomAngleCong (edRealEucWithAngle a)
      (@LHom.reduct _ _ _ edToEda (edRealEucWithAngle a) _)
      p₀ p₀ p₁ p₁ p₀ p₂ := by
    rw [edToEda_reduct_edRealEucWithAngle]
    change @geomAngleCong (realEdStruct (EuclideanSpace ℝ (Fin 2)))
      (realEdMSStructure _ dist) p₀ p₀ p₁ p₁ p₀ p₂
    refine ⟨p₀, p₁, ⟨rfl, rfl, rfl⟩, Or.inl ?_, Or.inl ?_⟩
    · simp [realEd_geomBetween, dist_self]
    · simp only [realEd_geomBetween, dist_pt2_zero, p₀, p₁, p₂]
      norm_num
  have hcong₂ : @geomAngleCong (edRealEucWithAngle a)
      (@LHom.reduct _ _ _ edToEda (edRealEucWithAngle a) _)
      p₀ p₀ p₁ p₁ p₀ pm1 := by
    rw [edToEda_reduct_edRealEucWithAngle]
    change @geomAngleCong (realEdStruct (EuclideanSpace ℝ (Fin 2)))
      (realEdMSStructure _ dist) p₀ p₀ p₁ p₁ p₀ pm1
    refine ⟨p₀, pm1, ⟨rfl, ?_, ?_⟩, Or.inl ?_, Or.inl ?_⟩
    · change dist p₀ pm1 = dist p₀ p₁
      simp only [dist_pt2_zero, p₀, p₁, pm1]
      norm_num
    · change dist pm1 p₀ = dist p₁ p₀
      simp only [dist_pt2_zero, p₀, p₁, pm1]
      norm_num
    · simp [realEd_geomBetween, dist_self]
    · simp [realEd_geomBetween, dist_self]
  have heq₁ := (realize_a2Sentence.mp ha2 p₀ p₀ p₁ p₁ p₀ p₂).mp hcong₁
  have heq₂ := (realize_a2Sentence.mp ha2 p₀ p₀ p₁ p₁ p₀ pm1).mp hcong₂
  change a p₀ p₀ p₁ = a p₁ p₀ p₂ at heq₁
  change a p₀ p₀ p₁ = a p₁ p₀ pm1 at heq₂
  rw [ha p₁ p₀ p₂ (pt2_ne_of_fst_ne (by norm_num)) (pt2_ne_of_fst_ne (by norm_num)),
    paperEq3Angle_pt2_one_zero_two] at heq₁
  rw [ha p₁ p₀ pm1 (pt2_ne_of_fst_ne (by norm_num)) (pt2_ne_of_fst_ne (by norm_num)),
    paperEq3Angle_pt2_one_zero_neg_one] at heq₂
  linarith

private lemma realEd_geomAngleAddCommon_vertex_of_not_between
    {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ}
    {x v y : EuclideanSpace ℝ (Fin 2)}
    (hnb : dist x y ≠ dist x v + dist v y) :
    @geomAngleAddCommon (edRealEucWithAngle a)
      (@LHom.reduct _ _ _ edToEda (edRealEucWithAngle a) _) x v y v := by
  let := instEdaMSStructureEdRealEucWithAngle a
  rw [edToEda_reduct_edRealEucWithAngle]
  change @geomAngleAddCommon (realEdStruct (EuclideanSpace ℝ (Fin 2)))
    (realEdMSStructure _ dist) x v y v
  refine Or.inl ⟨?_, v, v, ?_, Or.inl ?_, Or.inl ?_⟩
  · simpa [realEd_geomBetween] using hnb
  · simp [realEd_geomBetween, dist_self]
  · simp [realEd_geomBetween, dist_self]
  · simp [realEd_geomBetween, dist_self]

/-- Every total extension `a` agreeing with `paperEq3Angle` on non-degenerate triples violates
`Axiom A3`: taking `v = (0,0)`, `p = (1,0)`, `q = (0,1)`, `Def. 6` holds for `(p, v, p, v)`,
`(q, v, q, v)`, `(p, v, q, v)`, and `(q, v, p, v)`, forcing the inconsistent linear system
`a(p,v,v) + a(v,v,p) = 0`, `a(q,v,v) + a(v,v,q) = 0`, `a(p,v,v) + a(v,v,q) = 90`,
`a(q,v,v) + a(v,v,p) = 90`. -/
theorem edRealEucWithAngle_eq3_ext_not_models_a3
    (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ)
    (ha : ∀ p v q, p ≠ v → q ≠ v → a p v q = paperEq3Angle p v q) :
    ¬ (edRealEucWithAngle a ⊨ a3Sentence) := by
  let := instEdaMSStructureEdRealEucWithAngle a
  intro ha3
  let v := pt2 0 0
  let p := pt2 1 0
  let q := pt2 0 1
  have hpv : p ≠ v := pt2_ne_of_fst_ne (by norm_num)
  have hqv : q ≠ v := pt2_ne_of_snd_ne (by norm_num)
  have hadd_pp : @geomAngleAddCommon (edRealEucWithAngle a)
      (@LHom.reduct _ _ _ edToEda (edRealEucWithAngle a) _) p v p v :=
    realEd_geomAngleAddCommon_vertex_of_not_between (by
      simp only [dist_pt2_zero, v, p]; norm_num)
  have hadd_qq : @geomAngleAddCommon (edRealEucWithAngle a)
      (@LHom.reduct _ _ _ edToEda (edRealEucWithAngle a) _) q v q v :=
    realEd_geomAngleAddCommon_vertex_of_not_between (by
      simp only [dist_pt2_zero_fst, v, q]; norm_num)
  have hadd_pq : @geomAngleAddCommon (edRealEucWithAngle a)
      (@LHom.reduct _ _ _ edToEda (edRealEucWithAngle a) _) p v q v :=
    realEd_geomAngleAddCommon_vertex_of_not_between (by
      have hdv : dist p v + dist v q = 2 := by
        simp only [dist_pt2_zero, dist_pt2_zero_fst, v, p, q]
        norm_num
      rw [hdv]
      exact dist_pt2_one_zero_zero_one_ne_two)
  have hadd_qp : @geomAngleAddCommon (edRealEucWithAngle a)
      (@LHom.reduct _ _ _ edToEda (edRealEucWithAngle a) _) q v p v :=
    realEd_geomAngleAddCommon_vertex_of_not_between (by
      have hdv : dist q v + dist v p = 2 := by
        simp only [dist_pt2_zero, dist_pt2_zero_fst, v, p, q]
        norm_num
      rw [hdv, dist_comm]
      exact dist_pt2_one_zero_zero_one_ne_two)
  have heq_pp := (realize_a3Sentence.mp ha3 p v p v).mp hadd_pp
  have heq_qq := (realize_a3Sentence.mp ha3 q v q v).mp hadd_qq
  have heq_pq := (realize_a3Sentence.mp ha3 p v q v).mp hadd_pq
  have heq_qp := (realize_a3Sentence.mp ha3 q v p v).mp hadd_qp
  change a p v v + a v v p = a p v p at heq_pp
  change a q v v + a v v q = a q v q at heq_qq
  change a p v v + a v v q = a p v q at heq_pq
  change a q v v + a v v p = a q v p at heq_qp
  have hpp : paperEq3Angle p v p = 0 := by
    simp only [paperEq3Angle, pt2_sub, sub_zero, inner_pt2, norm_pt2_zero, v, p]
    norm_num
  have hqq : paperEq3Angle q v q = 0 := by
    simp only [paperEq3Angle, pt2_sub, sub_zero, inner_pt2, norm_pt2_zero_fst, v, q]
    norm_num
  have hpq : paperEq3Angle p v q = 90 := paperEq3Angle_pt2_one_zero_zero_one
  have hqp : paperEq3Angle q v p = 90 := by
    rw [paperEq3Angle_symm]
    exact paperEq3Angle_pt2_one_zero_zero_one
  rw [ha p v p hpv hpv, hpp] at heq_pp
  rw [ha q v q hqv hqv, hqq] at heq_qq
  rw [ha p v q hpv hqv, hpq] at heq_pq
  rw [ha q v p hqv hpv, hqp] at heq_qp
  linarith

/-- `paperEq3Angle` satisfies `Axiom A1` (`0 ≤ a(p, v, q)`) because `Real.arccos` is
nonnegative and `180 / π > 0`. -/
theorem edRealEucWithAngle_paperEq3_models_a1 :
    edRealEucWithAngle paperEq3Angle ⊨ a1Sentence := by
  let := instEdaMSStructureEdRealEucWithAngle paperEq3Angle
  rw [realize_a1Sentence]
  dsimp only
  intro p v q
  rw [edToEda_reduct_edRealEucWithAngle]
  change @geomLe (realEdStruct (EuclideanSpace ℝ (Fin 2))) (realEdMSStructure _ dist)
    0 (paperEq3Angle p v q)
  rw [realEd_geomLe]
  unfold paperEq3Angle
  exact mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (Real.arccos_nonneg _)

/-- `paperEq3Angle` satisfies `Axiom A4` (`B(p, v, q) ∧ p ≠ v ∧ q ≠ v ↔ a(p, v, q) = 180`),
because `A4` explicitly excludes degenerate `p = v` or `q = v` triples where `paperEq3Angle`
evaluates to `90 ≠ 180`. -/
theorem edRealEucWithAngle_paperEq3_models_a4 :
    edRealEucWithAngle paperEq3Angle ⊨ a4Sentence := by
  let := instEdaMSStructureEdRealEucWithAngle paperEq3Angle
  rw [realize_a4Sentence]
  dsimp only
  intro (p : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2))
  rw [edToEda_reduct_edRealEucWithAngle]
  change (@geomBetween (realEdStruct (EuclideanSpace ℝ (Fin 2))) (realEdMSStructure _ dist)
    p v q ∧ p ≠ v ∧ q ≠ v) ↔
    paperEq3Angle p v q = @geomNat (realEdStruct (EuclideanSpace ℝ (Fin 2)))
      (realEdMSStructure _ dist) 180
  rw [realEd_geomBetween, realEd_geomNat]
  push_cast
  let u : EuclideanSpace ℝ (Fin 2) := (p : EuclideanSpace ℝ (Fin 2)) - v
  let w : EuclideanSpace ℝ (Fin 2) := (q : EuclideanSpace ℝ (Fin 2)) - v
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨hbet, hpv, hqv⟩
    have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpv)
    have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hqv)
    have huw_norm : ‖u - w‖ = ‖u‖ + ‖w‖ := by
      have hsub : u - w = (p : EuclideanSpace ℝ (Fin 2)) - q := sub_sub_sub_cancel_right p q v
      have hu_dist : ‖u‖ = dist (p : EuclideanSpace ℝ (Fin 2)) v := (dist_eq_norm p v).symm
      have hw_dist : ‖w‖ = dist (v : EuclideanSpace ℝ (Fin 2)) q := by
        rw [dist_comm]; exact (dist_eq_norm q v).symm
      have huw_dist : ‖u - w‖ = dist (p : EuclideanSpace ℝ (Fin 2)) q := by
        rw [hsub]; exact (dist_eq_norm p q).symm
      rw [huw_dist, hu_dist, hw_dist]
      exact hbet
    have hinner : ⟪u, w⟫ = -(‖u‖ * ‖w‖) := by
      have hsq : ‖u - w‖ ^ 2 = (‖u‖ + ‖w‖) ^ 2 := congrArg (· ^ 2) huw_norm
      rw [norm_sub_sq_real] at hsq
      linarith
    have hdiv : ⟪u, w⟫ / (‖u‖ * ‖w‖) = -1 := by
      rw [hinner, neg_div, div_self (mul_ne_zero hu hw)]
    change (180 / Real.pi) * Real.arccos (⟪u, w⟫ / (‖u‖ * ‖w‖)) = 180
    rw [hdiv, Real.arccos_neg_one]
    field_simp [hpi]
  · intro heq
    change (180 / Real.pi) * Real.arccos (⟪u, w⟫ / (‖u‖ * ‖w‖)) = 180 at heq
    have harc : Real.arccos (⟪u, w⟫ / (‖u‖ * ‖w‖)) = Real.pi := by
      have h180 : (180 / Real.pi) ≠ 0 := div_ne_zero (by norm_num) hpi
      apply mul_left_cancel₀ h180
      rw [heq]
      field_simp [hpi]
    have hle_neg_one : ⟪u, w⟫ / (‖u‖ * ‖w‖) ≤ -1 := Real.arccos_eq_pi.mp harc
    have hu_ne : u ≠ 0 := by
      intro hu0
      simp only [hu0, norm_zero, zero_mul, div_zero] at hle_neg_one
      linarith
    have hw_ne : w ≠ 0 := by
      intro hw0
      simp only [hw0, norm_zero, mul_zero, div_zero] at hle_neg_one
      linarith
    have hpos : 0 < ‖u‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hu_ne) (norm_pos_iff.mpr hw_ne)
    have hinner_le : ⟪u, w⟫ ≤ -(‖u‖ * ‖w‖) := by
      have h := (div_le_iff₀ hpos).mp hle_neg_one
      linarith
    have hinner_ge : -(‖u‖ * ‖w‖) ≤ ⟪u, w⟫ := (abs_le.mp (abs_real_inner_le_norm u w)).1
    have hinner : ⟪u, w⟫ = -(‖u‖ * ‖w‖) := le_antisymm hinner_le hinner_ge
    have hsq : ‖u - w‖ ^ 2 = (‖u‖ + ‖w‖) ^ 2 := by
      rw [norm_sub_sq_real, hinner]
      ring
    have huw_norm : ‖u - w‖ = ‖u‖ + ‖w‖ := by
      nlinarith [norm_nonneg (u - w), norm_nonneg u, norm_nonneg w]
    have hsub : u - w = (p : EuclideanSpace ℝ (Fin 2)) - q := sub_sub_sub_cancel_right p q v
    refine ⟨?_, sub_ne_zero.mp hu_ne, sub_ne_zero.mp hw_ne⟩
    have hu_dist : ‖u‖ = dist (p : EuclideanSpace ℝ (Fin 2)) v := (dist_eq_norm p v).symm
    have hw_dist : ‖w‖ = dist (v : EuclideanSpace ℝ (Fin 2)) q := by
      rw [dist_comm]; exact (dist_eq_norm q v).symm
    have huw_dist : ‖u - w‖ = dist (p : EuclideanSpace ℝ (Fin 2)) q := by
      rw [hsub]; exact (dist_eq_norm p q).symm
    rw [← huw_dist, ← hu_dist, ← hw_dist]
    exact huw_norm

end EuclideanEq3Refutations

section HyperbolicAndHigherDimRefutations

/-- Section 8 (`L2308–2342`): the hyperbolic theory `hdaTheory` is inconsistent (by the exact
same `Def. 5 + A2 + A4` collapse, without even using `D5-h`). -/
theorem hdaTheory_inconsistent {M : GeomSort → Type*} [edaLang.MSStructure M]
    (hM : M ⊨ hdaTheory) : False := by
  let := edToEda.reduct M
  obtain ⟨⟨hrcf, hd1, hd2, _, hd4, hd6, _⟩, _, _, ha2, _, ha4⟩ := models_hdaTheory_iff.mp hM
  obtain ⟨p₀, p₁, _, hne01, _, _⟩ := realize_d6Sentence.mp hd6
  have hp01 : p₀ ≠ p₁ := fun h ↦ hne01 ((realize_d2Sentence.mp hd2 p₀ p₁).mpr h)
  exact inconsistent_of_core_and_a2_a4 hrcf hd1 hd2 hd4 ⟨p₀, p₁, hp01⟩ ha2 ha4

/-- `hdaTheory` is unsatisfiable (`¬ hdaTheory.IsSatisfiable`). -/
theorem not_hdaTheory_isSatisfiable : ¬ hdaTheory.IsSatisfiable := by
  rintro ⟨M, _, hM⟩
  exact hdaTheory_inconsistent hM

/-- Every total extension `a` agreeing with `paperEq3Angle` on non-degenerate triples violates
`Axiom D5-h` (`AAA → SSS`): the collinear triples `(0,0),(1,0),(2,0)` and `(0,0),(2,0),(4,0)`
have only non-degenerate angle evaluations and identical `a`-triples `(0, 180, 0)`, yet
`dist (0,0) (1,0) = 1 ≠ 2 = dist (0,0) (2,0)`. -/
theorem edRealEucWithAngle_eq3_ext_not_models_d5h
    (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ)
    (ha : ∀ p v q, p ≠ v → q ≠ v → a p v q = paperEq3Angle p v q) :
    ¬ (edRealEucWithAngle a ⊨ d5hSentence) := by
  let := instEdaMSStructureEdRealEucWithAngle a
  intro hd5h
  let p₀ := pt2 0 0
  let p₁ := pt2 1 0
  let p₂ := pt2 2 0
  let p₄ := pt2 4 0
  have ha1 : a p₀ p₁ p₂ = a p₀ p₂ p₄ := by
    rw [ha p₀ p₁ p₂ (pt2_ne_of_fst_ne (by norm_num)) (pt2_ne_of_fst_ne (by norm_num)),
      ha p₀ p₂ p₄ (pt2_ne_of_fst_ne (by norm_num)) (pt2_ne_of_fst_ne (by norm_num)),
      paperEq3Angle_pt2_zero_one_two, paperEq3Angle_pt2_zero_two_four]
  have ha2 : a p₁ p₂ p₀ = a p₂ p₄ p₀ := by
    rw [ha p₁ p₂ p₀ (pt2_ne_of_fst_ne (by norm_num)) (pt2_ne_of_fst_ne (by norm_num)),
      ha p₂ p₄ p₀ (pt2_ne_of_fst_ne (by norm_num)) (pt2_ne_of_fst_ne (by norm_num))]
    simp only [paperEq3Angle, pt2_sub, sub_zero, inner_pt2, norm_pt2_zero, p₀, p₁, p₂, p₄]
    norm_num
  have ha3 : a p₂ p₀ p₁ = a p₄ p₀ p₂ := by
    rw [ha p₂ p₀ p₁ (pt2_ne_of_fst_ne (by norm_num)) (pt2_ne_of_fst_ne (by norm_num)),
      ha p₄ p₀ p₂ (pt2_ne_of_fst_ne (by norm_num)) (pt2_ne_of_fst_ne (by norm_num)),
      paperEq3Angle_symm p₂ p₀ p₁, paperEq3Angle_pt2_one_zero_two,
      paperEq3Angle_symm p₄ p₀ p₂, paperEq3Angle_pt2_two_zero_four]
  have htri := realize_d5hSentence.mp hd5h p₀ p₁ p₂ p₀ p₂ p₄ ⟨ha1, ha2, ha3⟩
  rw [edToEda_reduct_edRealEucWithAngle] at htri
  change @geomTriCong (realEdStruct (EuclideanSpace ℝ (Fin 2)))
    (realEdMSStructure _ dist) p₀ p₁ p₂ p₀ p₂ p₄ at htri
  have hd : dist p₀ p₁ = dist p₀ p₂ := htri.1
  simp only [dist_pt2_zero, p₀, p₁, p₂] at hd
  norm_num at hd

/-- Section 9 (`L2343–2372`): higher-dimensional `edanTheory n` is inconsistent for all `n ≥ 2`. -/
theorem edanTheory_inconsistent {n : ℕ} (hn : 2 ≤ n) {M : GeomSort → Type*}
    [edaLang.MSStructure M] (hM : M ⊨ edanTheory n) : False := by
  let := edToEda.reduct M
  obtain ⟨hedn, _, ha2, _, ha4⟩ := (models_edanTheory_iff n).mp hM
  obtain ⟨hrcf, hd1, hd2, _, hd4, _, hd6n, _⟩ := (models_ednTheory_iff n).mp hedn
  obtain ⟨p, hne01, _⟩ := (realize_d6nSentence (by omega : 1 ≤ n)).mp hd6n
  let p₀ := p ⟨0, by omega⟩
  let p₁ := p ⟨1, by omega⟩
  have hp01 : p₀ ≠ p₁ := fun h ↦ hne01 ((realize_d2Sentence.mp hd2 p₀ p₁).mpr h)
  exact inconsistent_of_core_and_a2_a4 hrcf hd1 hd2 hd4 ⟨p₀, p₁, hp01⟩ ha2 ha4

/-- `edanTheory n` is unsatisfiable for all `n ≥ 2`. -/
theorem not_edanTheory_isSatisfiable {n : ℕ} (hn : 2 ≤ n) : ¬ (edanTheory n).IsSatisfiable := by
  rintro ⟨M, _, hM⟩
  exact edanTheory_inconsistent hn hM

end HyperbolicAndHigherDimRefutations

end Papers.arxiv_2511_08494
