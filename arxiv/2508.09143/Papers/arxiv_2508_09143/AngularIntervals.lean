module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wagner da Rocha, Carlile Lavor, Leo
   Liberti, Leticia de Melo Costa, Leonardo D. Secchin, Therese E. Malliavin, "An Angle-Based
   Algorithmic Framework for the Interval Discretizable Distance Geometry Problem",
   arXiv:2508.09143 (v3), https://arxiv.org/abs/2508.09143. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09143.FrameGeometry

/-!
# Distance-to-Angle Mappings, Circular Arcs, and Two-Sphere Shell Intersections

Continuity, monotonicity, and bijectivity of the distance-to-angle branches `tauPlus` and
`tauMinus`, closed-form characterization of the symmetric angular union `torsionIntervalSet`,
injectivity and circular-arc properties of `torsionCirclePoint` on `(-π, π]`, finite indexed image
identities for unions and intersections, and characterization of the intersection of two spheres
with a spherical shell together with orthogonal reflection symmetry across `affineSpan ℝ {xu, xv,
xw}` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_09143.continuousOn_tauPlus`, `Papers.arxiv_2508_09143.bijOn_tauPlus`,
  `Papers.arxiv_2508_09143.continuousOn_tauMinus`, `Papers.arxiv_2508_09143.bijOn_tauMinus`,
  `Papers.arxiv_2508_09143.tauPlus_image_Icc`, `Papers.arxiv_2508_09143.tauMinus_image_Icc`,
  `Papers.arxiv_2508_09143.lemma1_tauMinus_unrepaired_counterexample`: distance-to-angle branch
  bijections, interval images, and endpoint-order sharpness witness.
* `Papers.arxiv_2508_09143.neg_mem_torsionIntervalSet_iff`,
  `Papers.arxiv_2508_09143.pi_mem_torsionIntervalSet_of_neg_pi_mem`,
  `Papers.arxiv_2508_09143.torsionIntervalSet_eq_union_Icc`,
  `Papers.arxiv_2508_09143.torsionIntervalSet_dist_eq_union_Icc`: symmetric angular interval
  characterization.
* `Papers.arxiv_2508_09143.continuous_torsionCirclePoint`,
  `Papers.arxiv_2508_09143.injOn_torsionCirclePoint_Ioc`,
  `Papers.arxiv_2508_09143.torsionCirclePoint_arc_properties`: circular parameterization
  continuity, injectivity on `(-π, π]`, and circular-arc geometry.
* `Papers.arxiv_2508_09143.image_iUnion_fin`,
  `Papers.arxiv_2508_09143.image_iInter_fin_subset`,
  `Papers.arxiv_2508_09143.InjOn.image_iInter_fin`,
  `Papers.arxiv_2508_09143.image_iInter_fin_of_injective`: finite indexed union and intersection
  image identities.
* `Papers.arxiv_2508_09143.torsionArcPlus`, `Papers.arxiv_2508_09143.torsionArcMinus`,
  `Papers.arxiv_2508_09143.sphere_inter_sphere_inter_shell_eq`,
  `Papers.arxiv_2508_09143.sphere_inter_sphere_inter_shell_Icc_eq`,
  `Papers.arxiv_2508_09143.planeReflect`,
  `Papers.arxiv_2508_09143.planeReflect_eq_self_iff`,
  `Papers.arxiv_2508_09143.torsionCirclePoint_zero_mem_affineSpan`,
  `Papers.arxiv_2508_09143.bijOn_planeReflect_torsionArcPlus`: two-sphere plus spherical-shell
  intersection and plane-reflection symmetry.

## Source correspondence

* `arXiv:2508.09143v3`, `2026_jogo.tex`:
  * Lemma 1 (Section 2): `continuousOn_tauPlus`, `bijOn_tauPlus`, `continuousOn_tauMinus`,
    `bijOn_tauMinus`, `tauPlus_image_Icc`, `tauMinus_image_Icc`,
    `lemma1_tauMinus_unrepaired_counterexample`.
  * Proposition 2 (Section 2): `torsionIntervalSet_eq_union_Icc`,
    `torsionIntervalSet_dist_eq_union_Icc`, `neg_mem_torsionIntervalSet_iff`.
  * Lemma 3 (Section 2): `continuous_torsionCirclePoint`,
    `linearIndependent_circleAxisB_circleAxisC`, `injOn_torsionCirclePoint_Ioc`,
    `torsionCirclePoint_arc_properties`.
  * Lemma 4 (Section 2): `image_iUnion_fin`, `image_iInter_fin_subset`, `InjOn.image_iInter_fin`,
    `image_iInter_fin_of_injective`.
  * Proposition 5 (Section 2): `sphere_inter_sphere_inter_shell_eq`,
    `sphere_inter_sphere_inter_shell_Icc_eq`, `planeReflect`,
    `torsionCirclePoint_zero_mem_affineSpan`, `bijOn_planeReflect_torsionArcPlus`.
-/

public section

namespace Papers.arxiv_2508_09143

open scoped RealInnerProductSpace Matrix

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### Distance-to-Angle Branch Bijections and Interval Images -/

private lemma mem_Icc_neg_one_one_of_mem_sqrt_Icc {p q d : ℝ} (hq : 0 < 2 * q) (hpq : 2 * q ≤ p)
    (hd : d ∈ Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q))) :
    (p - d ^ 2) / (2 * q) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hd0 : 0 ≤ d := le_trans (Real.sqrt_nonneg _) hd.1
  have hsqLo : p - 2 * q ≤ d ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd.1 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have hsqHi : d ^ 2 ≤ p + 2 * q := by
    have := pow_le_pow_left₀ hd0 hd.2 2
    rwa [Real.sq_sqrt (by linarith)] at this
  exact ⟨by rw [le_div_iff₀ hq]; linarith, by rw [div_le_iff₀ hq]; linarith⟩

/-- Global continuity of the positive torsion-angle branch `tauPlus p q`. -/
theorem continuous_tauPlus (p q : ℝ) : Continuous (tauPlus p q) := by
  rw [show tauPlus p q = fun d ↦ Real.arccos ((p - d ^ 2) / (2 * q)) from funext (tauPlus_def p q)]
  exact Real.continuous_arccos.comp
    ((continuous_const.sub (continuous_id.pow 2)).div_const (2 * q))

/-- Continuity of `tauPlus p q` on `[√(p - 2q), √(p + 2q)]`. -/
theorem continuousOn_tauPlus (p q : ℝ) :
    ContinuousOn (tauPlus p q) (Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q))) :=
  (continuous_tauPlus p q).continuousOn

/-- Global continuity of the negative torsion-angle branch `tauMinus p q`. -/
theorem continuous_tauMinus (p q : ℝ) : Continuous (tauMinus p q) := by
  rw [show tauMinus p q = fun d ↦ -tauPlus p q d from funext (tauMinus_eq_neg_tauPlus p q)]
  exact (continuous_tauPlus p q).neg

/-- Continuity of `tauMinus p q` on `[√(p - 2q), √(p + 2q)]`. -/
theorem continuousOn_tauMinus (p q : ℝ) :
    ContinuousOn (tauMinus p q) (Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q))) :=
  (continuous_tauMinus p q).continuousOn

/-- Strict monotonicity of `tauPlus p q` on `[√(p - 2q), √(p + 2q)]` when `0 < 2 * q ≤ p`. -/
theorem strictMonoOn_tauPlus {p q : ℝ} (hq : 0 < 2 * q) (hpq : 2 * q ≤ p) :
    StrictMonoOn (tauPlus p q) (Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q))) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  have hd₁0 : 0 ≤ d₁ := le_trans (Real.sqrt_nonneg _) hd₁.1
  have hsq : d₁ ^ 2 < d₂ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_nonneg hd₁0, abs_of_nonneg (by linarith)])
  rw [tauPlus_def, tauPlus_def]
  exact Real.arccos_lt_arccos (mem_Icc_neg_one_one_of_mem_sqrt_Icc hq hpq hd₂).1
    (div_lt_div_of_pos_right (by linarith) hq)
    (mem_Icc_neg_one_one_of_mem_sqrt_Icc hq hpq hd₁).2

/-- Strict antitonicity of `tauMinus p q` on `[√(p - 2q), √(p + 2q)]` when `0 < 2 * q ≤ p`. -/
theorem strictAntiOn_tauMinus {p q : ℝ} (hq : 0 < 2 * q) (hpq : 2 * q ≤ p) :
    StrictAntiOn (tauMinus p q) (Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q))) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  simp only [tauMinus_eq_neg_tauPlus]
  exact neg_lt_neg (strictMonoOn_tauPlus hq hpq hd₁ hd₂ hlt)

/-- Bijectivity of `tauPlus p q` from `[√(p - 2q), √(p + 2q)]` onto `[0, π]` when
`0 < 2 * q ≤ p`. -/
theorem bijOn_tauPlus {p q : ℝ} (hq : 0 < 2 * q) (hpq : 2 * q ≤ p) :
    Set.BijOn (tauPlus p q) (Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q)))
      (Set.Icc 0 Real.pi) := by
  refine ⟨fun d _ ↦ ?_, (strictMonoOn_tauPlus hq hpq).injOn, fun t ht ↦ ?_⟩
  · rw [tauPlus_def]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  · refine ⟨Real.sqrt (p - 2 * q * Real.cos t),
      ⟨Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_one t]),
       Real.sqrt_le_sqrt (by nlinarith [Real.neg_one_le_cos t])⟩, ?_⟩
    rw [tauPlus_def, Real.sq_sqrt (by nlinarith [Real.cos_le_one t]),
      show (p - (p - 2 * q * Real.cos t)) / (2 * q) = Real.cos t by
        rw [div_eq_iff hq.ne']; ring,
      Real.arccos_cos ht.1 ht.2]

/-- Bijectivity of `tauMinus p q` from `[√(p - 2q), √(p + 2q)]` onto `[-π, 0]` when
`0 < 2 * q ≤ p`. -/
theorem bijOn_tauMinus {p q : ℝ} (hq : 0 < 2 * q) (hpq : 2 * q ≤ p) :
    Set.BijOn (tauMinus p q) (Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q)))
      (Set.Icc (-Real.pi) 0) := by
  have hb := bijOn_tauPlus hq hpq
  refine ⟨fun d hd ↦ ?_, (strictAntiOn_tauMinus hq hpq).injOn, fun t ht ↦ ?_⟩
  · have h := hb.mapsTo hd
    rw [tauMinus_eq_neg_tauPlus]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · have hnt : -t ∈ Set.Icc 0 Real.pi := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rcases hb.surjOn hnt with ⟨d, hd, hEq⟩
    exact ⟨d, hd, by rw [tauMinus_eq_neg_tauPlus, hEq, neg_neg]⟩

/-- Image of `[dLo, dHi] ⊆ [√(p - 2q), √(p + 2q)]` under `tauPlus p q` equals
`[tauPlus p q dLo, tauPlus p q dHi]`. -/
theorem tauPlus_image_Icc {p q dLo dHi : ℝ} (hq : 0 < 2 * q) (hpq : 2 * q ≤ p) (hd : dLo ≤ dHi)
    (hSub : Set.Icc dLo dHi ⊆ Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q))) :
    tauPlus p q '' Set.Icc dLo dHi = Set.Icc (tauPlus p q dLo) (tauPlus p q dHi) := by
  have hdLoMem := hSub ⟨le_rfl, hd⟩
  have hdHiMem := hSub ⟨hd, le_rfl⟩
  have hmono := (strictMonoOn_tauPlus hq hpq).monotoneOn
  ext t; constructor
  · rintro ⟨d, ⟨h1, h2⟩, rfl⟩
    exact ⟨hmono hdLoMem (hSub ⟨h1, h2⟩) h1, hmono (hSub ⟨h1, h2⟩) hdHiMem h2⟩
  · rintro ⟨htLo, htHi⟩
    have ht0 : 0 ≤ t := le_trans (by rw [tauPlus_def]; exact Real.arccos_nonneg _) htLo
    have htPi : t ≤ Real.pi := le_trans htHi (by rw [tauPlus_def]; exact Real.arccos_le_pi _)
    have hcLo := mem_Icc_neg_one_one_of_mem_sqrt_Icc hq hpq hdLoMem
    have hcHi := mem_Icc_neg_one_one_of_mem_sqrt_Icc hq hpq hdHiMem
    have hcosLe : Real.cos t ≤ (p - dLo ^ 2) / (2 * q) := by
      have := Real.strictAntiOn_cos.antitoneOn
        ⟨by rw [tauPlus_def]; exact Real.arccos_nonneg _,
         by rw [tauPlus_def]; exact Real.arccos_le_pi _⟩ ⟨ht0, htPi⟩ htLo
      rwa [tauPlus_def, Real.cos_arccos hcLo.1 hcLo.2] at this
    have hcosGe : (p - dHi ^ 2) / (2 * q) ≤ Real.cos t := by
      have := Real.strictAntiOn_cos.antitoneOn ⟨ht0, htPi⟩
        ⟨by rw [tauPlus_def]; exact Real.arccos_nonneg _,
         by rw [tauPlus_def]; exact Real.arccos_le_pi _⟩ htHi
      rwa [tauPlus_def, Real.cos_arccos hcHi.1 hcHi.2] at this
    have hsqLo : dLo ^ 2 ≤ p - 2 * q * Real.cos t := by rw [le_div_iff₀ hq] at hcosLe; linarith
    have hsqHi : p - 2 * q * Real.cos t ≤ dHi ^ 2 := by rw [div_le_iff₀ hq] at hcosGe; linarith
    have hdLo0 : 0 ≤ dLo := le_trans (Real.sqrt_nonneg _) hdLoMem.1
    refine ⟨Real.sqrt (p - 2 * q * Real.cos t), ⟨?_, ?_⟩, ?_⟩
    · rw [← Real.sqrt_sq hdLo0]; exact Real.sqrt_le_sqrt hsqLo
    · rw [← Real.sqrt_sq (le_trans hdLo0 hd)]; exact Real.sqrt_le_sqrt hsqHi
    · rw [tauPlus_def, Real.sq_sqrt (le_trans (sq_nonneg dLo) hsqLo),
        show (p - (p - 2 * q * Real.cos t)) / (2 * q) = Real.cos t by
          rw [div_eq_iff hq.ne']; ring,
        Real.arccos_cos ht0 htPi]

/-- Image of `[dLo, dHi] ⊆ [√(p - 2q), √(p + 2q)]` under `tauMinus p q` (Lemma 1): since
`tauMinus` is strictly decreasing, the endpoints reverse to
`[tauMinus p q dHi, tauMinus p q dLo]`. -/
theorem tauMinus_image_Icc {p q dLo dHi : ℝ} (hq : 0 < 2 * q) (hpq : 2 * q ≤ p) (hd : dLo ≤ dHi)
    (hSub : Set.Icc dLo dHi ⊆ Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q))) :
    tauMinus p q '' Set.Icc dLo dHi = Set.Icc (tauMinus p q dHi) (tauMinus p q dLo) := by
  have himg := congrArg (Neg.neg '' ·) (tauPlus_image_Icc hq hpq hd hSub)
  rw [← Set.image_comp, Set.image_neg_Icc] at himg
  rw [show tauMinus p q = Neg.neg ∘ tauPlus p q from funext (tauMinus_eq_neg_tauPlus p q)]
  exact himg

/-- Sharpness witness for Lemma 1 at `p = 5`, `q = 2`, `dLo = √3`, `dHi = √7` showing why the
reversed endpoints `τ⁻(dHi) ≤ t ≤ τ⁻(dLo)` are required: the unreversed interval
`{t ∈ [-π, 0] | τ⁻(dLo) ≤ t ≤ τ⁻(dHi)}` is empty whereas `τ⁻([dLo, dHi])` is nonempty. -/
theorem lemma1_tauMinus_unrepaired_counterexample :
    0 < 2 * (2 : ℝ) ∧ 2 * (2 : ℝ) ≤ 5 ∧ 0 < Real.sqrt 3 ∧ Real.sqrt 3 < Real.sqrt 7 ∧
      Set.Icc (Real.sqrt 3) (Real.sqrt 7) ⊆
        Set.Icc (Real.sqrt (5 - 2 * 2)) (Real.sqrt (5 + 2 * 2)) ∧
      {t ∈ Set.Icc (-Real.pi) 0 |
          tauMinus 5 2 (Real.sqrt 3) ≤ t ∧ t ≤ tauMinus 5 2 (Real.sqrt 7)} = ∅ ∧
      (tauMinus 5 2 '' Set.Icc (Real.sqrt 3) (Real.sqrt 7)).Nonempty ∧
      tauMinus 5 2 '' Set.Icc (Real.sqrt 3) (Real.sqrt 7) ≠
        {t ∈ Set.Icc (-Real.pi) 0 |
          tauMinus 5 2 (Real.sqrt 3) ≤ t ∧ t ≤ tauMinus 5 2 (Real.sqrt 7)} := by
  have hlt37 : Real.sqrt 3 < Real.sqrt 7 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hSub : Set.Icc (Real.sqrt 3) (Real.sqrt 7) ⊆
      Set.Icc (Real.sqrt (5 - 2 * 2)) (Real.sqrt (5 + 2 * 2)) :=
    Set.Icc_subset_Icc (Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_le_sqrt (by norm_num))
  have hRev : tauMinus 5 2 (Real.sqrt 7) < tauMinus 5 2 (Real.sqrt 3) :=
    strictAntiOn_tauMinus (by norm_num) (by norm_num)
      (hSub ⟨le_rfl, hlt37.le⟩) (hSub ⟨hlt37.le, le_rfl⟩) hlt37
  have hEmpty : {t ∈ Set.Icc (-Real.pi) 0 |
      tauMinus 5 2 (Real.sqrt 3) ≤ t ∧ t ≤ tauMinus 5 2 (Real.sqrt 7)} = ∅ := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h1, h2⟩; linarith
  have hNe : (tauMinus 5 2 '' Set.Icc (Real.sqrt 3) (Real.sqrt 7)).Nonempty :=
    ⟨tauMinus 5 2 (Real.sqrt 3), Set.mem_image_of_mem _ ⟨le_rfl, hlt37.le⟩⟩
  refine ⟨by norm_num, by norm_num, Real.sqrt_pos.mpr (by norm_num), hlt37, hSub, hEmpty, hNe, ?_⟩
  rw [hEmpty]; exact hNe.ne_empty

/-! ### Symmetric Angular Interval Union -/

/-- Away from the cut `{±π}`, reflection symmetry `-t ∈ torsionIntervalSet p q dSet ↔
t ∈ torsionIntervalSet p q dSet` holds. -/
theorem neg_mem_torsionIntervalSet_iff {p q : ℝ} {dSet : Set ℝ} {t : ℝ}
    (ht1 : t ≠ -Real.pi) (ht2 : t ≠ Real.pi) :
    -t ∈ torsionIntervalSet p q dSet ↔ t ∈ torsionIntervalSet p q dSet := by
  simp only [mem_torsionIntervalSet_iff, tauMinus_eq_neg_tauPlus]
  constructor <;> rintro ⟨d, hd, hIcc, ⟨hEq, _⟩ | hEq⟩
  · exact ⟨d, hd, hIcc, Or.inr (neg_inj.mp hEq)⟩
  · exact ⟨d, hd, hIcc, Or.inl ⟨by linarith, ht1⟩⟩
  · exact ⟨d, hd, hIcc, Or.inr (by linarith)⟩
  · exact ⟨d, hd, hIcc, Or.inl ⟨by linarith, fun h ↦ ht2 (by linarith)⟩⟩

/-- Vacuously, `-π ∈ torsionIntervalSet p q dSet` implies `π ∈ torsionIntervalSet p q dSet`
since `-π ∉ torsionIntervalSet p q dSet`. -/
theorem pi_mem_torsionIntervalSet_of_neg_pi_mem {p q : ℝ} {dSet : Set ℝ}
    (h : -Real.pi ∈ torsionIntervalSet p q dSet) :
    Real.pi ∈ torsionIntervalSet p q dSet :=
  (neg_pi_notMem_torsionIntervalSet p q dSet h).elim

/-- Every angle in `torsionIntervalSet p q dSet` lies in `[-π, π]`. -/
theorem torsionIntervalSet_subset_Icc (p q : ℝ) (dSet : Set ℝ) :
    torsionIntervalSet p q dSet ⊆ Set.Icc (-Real.pi) Real.pi :=
  Set.Subset.trans (torsionIntervalSet_subset_Ioc p q dSet) Set.Ioc_subset_Icc_self

/-- Closed-form decomposition of `torsionIntervalSet p q (Set.Icc dLo dHi)` into
`([-tauPlus p q dHi, -tauPlus p q dLo] \ {-π}) ∪ [tauPlus p q dLo, tauPlus p q dHi]` when
`0 < 2 * q ≤ p` and `[dLo, dHi] ⊆ [√(p - 2q), √(p + 2q)]`
(Proposition 2, `2026_jogo.tex:313-345`). -/
theorem torsionIntervalSet_eq_union_Icc {p q dLo dHi : ℝ} (hq : 0 < 2 * q) (hpq : 2 * q ≤ p)
    (hd : dLo ≤ dHi)
    (hSub : Set.Icc dLo dHi ⊆ Set.Icc (Real.sqrt (p - 2 * q)) (Real.sqrt (p + 2 * q))) :
    torsionIntervalSet p q (Set.Icc dLo dHi) =
      (Set.Icc (-tauPlus p q dHi) (-tauPlus p q dLo) \ {-Real.pi}) ∪
        Set.Icc (tauPlus p q dLo) (tauPlus p q dHi) := by
  have hSplit : torsionIntervalSet p q (Set.Icc dLo dHi) =
      ((tauMinus p q '' Set.Icc dLo dHi) \ {-Real.pi}) ∪ (tauPlus p q '' Set.Icc dLo dHi) := by
    ext t
    simp only [mem_torsionIntervalSet_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_image]
    constructor
    · rintro ⟨d, hdMem, _, ⟨hEq, hNe⟩ | hEq⟩
      · exact Or.inl ⟨⟨d, hdMem, hEq.symm⟩, hNe⟩
      · exact Or.inr ⟨d, hdMem, hEq.symm⟩
    · rintro (⟨⟨d, hdMem, rfl⟩, hNe⟩ | ⟨d, hdMem, rfl⟩)
      · exact ⟨d, hdMem, hSub hdMem, Or.inl ⟨rfl, hNe⟩⟩
      · exact ⟨d, hdMem, hSub hdMem, Or.inr rfl⟩
  rw [hSplit, tauMinus_image_Icc hq hpq hd hSub, tauPlus_image_Icc hq hpq hd hSub,
    tauMinus_eq_neg_tauPlus, tauMinus_eq_neg_tauPlus]

/-- Exact-distance form of the symmetric angular interval decomposition in `(-π, π]` for positive
exact distances `dwv, dvu, dwu, dzv, dzw` satisfying strict triangle inequalities. -/
theorem torsionIntervalSet_dist_eq_union_Icc {dwv dvu dwu dzv dzw dLo dHi : ℝ}
    (hdwv : 0 < dwv) (hdvu : 0 < dvu) (hdwu : 0 < dwu) (hdzv : 0 < dzv) (hdzw : 0 < dzw)
    (hTriU : StrictTriangleInequalities dwv dvu dwu)
    (hTriZ : StrictTriangleInequalities dwv dzv dzw) (hd : dLo ≤ dHi)
    (hSub : Set.Icc dLo dHi ⊆
      Set.Icc (Real.sqrt (torsionParamP dwv dvu dwu dzv dzw -
          2 * torsionParamQ dwv dvu dwu dzv dzw))
        (Real.sqrt (torsionParamP dwv dvu dwu dzv dzw +
          2 * torsionParamQ dwv dvu dwu dzv dzw))) :
    torsionIntervalSet (torsionParamP dwv dvu dwu dzv dzw)
        (torsionParamQ dwv dvu dwu dzv dzw) (Set.Icc dLo dHi) =
      (Set.Icc (-tauPlus (torsionParamP dwv dvu dwu dzv dzw)
          (torsionParamQ dwv dvu dwu dzv dzw) dHi)
        (-tauPlus (torsionParamP dwv dvu dwu dzv dzw)
          (torsionParamQ dwv dvu dwu dzv dzw) dLo) \ {-Real.pi}) ∪
      Set.Icc (tauPlus (torsionParamP dwv dvu dwu dzv dzw)
          (torsionParamQ dwv dvu dwu dzv dzw) dLo)
        (tauPlus (torsionParamP dwv dvu dwu dzv dzw)
          (torsionParamQ dwv dvu dwu dzv dzw) dHi) :=
  torsionIntervalSet_eq_union_Icc
    (two_mul_torsionParamQ_pos ((radialDist_pos_iff hdwv hdvu hdwu).mpr hTriU)
      ((radialDist_pos_iff hdwv hdzv hdzw).mpr hTriZ))
    (two_mul_torsionParamQ_le_torsionParamP dwv dvu dwu dzv dzw) hd hSub

/-! ### Continuity, Injectivity, and Circular-Arc Geometry of `torsionCirclePoint` -/

section CircleGeometry

variable {xu xv xw : EuclideanSpace ℝ (Fin 3)}

/-- Continuity of `torsionCirclePoint xu xv xw dzv dzw : ℝ → EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_torsionCirclePoint (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw : ℝ) :
    Continuous (torsionCirclePoint xu xv xw dzv dzw) := by
  rw [show torsionCirclePoint xu xv xw dzv dzw = fun τ ↦
      circleCenterA xv xw dzv dzw + Real.cos τ • circleAxisB xu xv xw dzv dzw +
        Real.sin τ • circleAxisC xu xv xw dzv dzw from
    funext (torsionCirclePoint_def xu xv xw dzv dzw)]
  exact (continuous_const.add (Real.continuous_cos.smul continuous_const)).add
    (Real.continuous_sin.smul continuous_const)

/-- Periodicity at the branch cut `torsionCirclePoint ... (-π) = torsionCirclePoint ... π`. -/
theorem torsionCirclePoint_neg_pi_eq_pi (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw : ℝ) :
    torsionCirclePoint xu xv xw dzv dzw (-Real.pi) =
      torsionCirclePoint xu xv xw dzv dzw Real.pi := by
  rw [torsionCirclePoint_def, torsionCirclePoint_def]; simp

/-- Linear independence of the orthogonal circle axes `circleAxisB` and `circleAxisC` when
`{xu, xv, xw}` is not collinear and `0 < radialDist ‖xw - xv‖ dzv dzw`. -/
theorem linearIndependent_circleAxisB_circleAxisC {dzv dzw : ℝ}
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hr : 0 < radialDist ‖xw - xv‖ dzv dzw) :
    LinearIndependent ℝ ![circleAxisB xu xv xw dzv dzw, circleAxisC xu xv xw dzv dzw] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hb : ⟪s • circleAxisB xu xv xw dzv dzw + t • circleAxisC xu xv xw dzv dzw,
      frameInPlaneY xu xv xw⟫ = 0 := by rw [hst, inner_zero_left]
  have hc : ⟪s • circleAxisB xu xv xw dzv dzw + t • circleAxisC xu xv xw dzv dzw,
      frameNormalZ xu xv xw⟫ = 0 := by rw [hst, inner_zero_left]
  rw [circleAxisB_def, circleAxisC_def, smul_smul, smul_smul] at hb hc
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    norm_frameInPlaneY hnc, norm_frameNormalZ hnc, inner_frameNormalZ_frameInPlaneY,
    inner_frameInPlaneY_frameNormalZ] at hb hc
  exact ⟨by nlinarith [hr], by nlinarith [hr]⟩

/-- Injectivity of `torsionCirclePoint xu xv xw dzv dzw` on `(-π, π]` when `{xu, xv, xw}` is not
collinear and `0 < radialDist ‖xw - xv‖ dzv dzw`. -/
theorem injOn_torsionCirclePoint_Ioc {dzv dzw : ℝ}
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hr : 0 < radialDist ‖xw - xv‖ dzv dzw) :
    Set.InjOn (torsionCirclePoint xu xv xw dzv dzw) (Set.Ioc (-Real.pi) Real.pi) :=
  fun _ hτ₁ _ hτ₂ hEq ↦ by
    rw [← torsionAngle_torsionCirclePoint hnc hr hτ₁,
      ← torsionAngle_torsionCirclePoint hnc hr hτ₂, hEq]

/-- Constant radius `‖x_z(τ) - circleCenterA xv xw dzv dzw‖ = radialDist ‖xw - xv‖ dzv dzw`
around `circleCenterA` for non-collinear `{xu, xv, xw}`. -/
theorem norm_torsionCirclePoint_sub_circleCenterA
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) (dzv dzw τ : ℝ) :
    ‖torsionCirclePoint xu xv xw dzv dzw τ - circleCenterA xv xw dzv dzw‖ =
      radialDist ‖xw - xv‖ dzv dzw := by
  set r := radialDist ‖xw - xv‖ dzv dzw
  have hdiff : torsionCirclePoint xu xv xw dzv dzw τ - circleCenterA xv xw dzv dzw =
      (r * Real.cos τ) • frameInPlaneY xu xv xw + (r * Real.sin τ) • frameNormalZ xu xv xw := by
    rw [torsionCirclePoint_def, circleAxisB_def, circleAxisC_def, smul_smul, smul_smul,
      mul_comm (Real.cos τ), mul_comm (Real.sin τ)]; abel
  have hsq : ‖torsionCirclePoint xu xv xw dzv dzw τ - circleCenterA xv xw dzv dzw‖ ^ 2 = r ^ 2 := by
    rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_frameInPlaneY hnc, norm_frameNormalZ hnc, mul_one, mul_one, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, inner_frameInPlaneY_frameNormalZ]
    calc _ = r ^ 2 * (Real.cos τ ^ 2 + Real.sin τ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (torsionCirclePoint xu xv xw dzv dzw τ - circleCenterA xv xw dzv dzw),
    radialDist_nonneg ‖xw - xv‖ dzv dzw]

/-- Every displacement `torsionCirclePoint xu xv xw dzv dzw τ - circleCenterA xv xw dzv dzw` lies
in the plane spanned by `circleAxisB` and `circleAxisC`. -/
theorem torsionCirclePoint_sub_circleCenterA_mem_span
    (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw τ : ℝ) :
    torsionCirclePoint xu xv xw dzv dzw τ - circleCenterA xv xw dzv dzw ∈
      Submodule.span ℝ {circleAxisB xu xv xw dzv dzw, circleAxisC xu xv xw dzv dzw} := by
  rw [show torsionCirclePoint xu xv xw dzv dzw τ - circleCenterA xv xw dzv dzw =
      Real.cos τ • circleAxisB xu xv xw dzv dzw + Real.sin τ • circleAxisC xu xv xw dzv dzw by
    rw [torsionCirclePoint_def]; abel]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Circular-arc characterization of `torsionCirclePoint xu xv xw dzv dzw '' [tauLo, tauHi]` for
`[tauLo, tauHi] ⊆ (-π, π]`: `torsionCirclePoint` maps `[tauLo, tauHi]` bijectively onto a circular
arc centered at `circleCenterA` of radius `radialDist ‖xw - xv‖ dzv dzw` in the plane spanned by
`circleAxisB` and `circleAxisC`. -/
theorem torsionCirclePoint_arc_properties {dzv dzw tauLo tauHi : ℝ}
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hr : 0 < radialDist ‖xw - xv‖ dzv dzw)
    (hSub : Set.Icc tauLo tauHi ⊆ Set.Ioc (-Real.pi) Real.pi) :
    Set.BijOn (torsionCirclePoint xu xv xw dzv dzw) (Set.Icc tauLo tauHi)
        (torsionCirclePoint xu xv xw dzv dzw '' Set.Icc tauLo tauHi) ∧
      ∀ x ∈ torsionCirclePoint xu xv xw dzv dzw '' Set.Icc tauLo tauHi,
        ‖x - circleCenterA xv xw dzv dzw‖ = radialDist ‖xw - xv‖ dzv dzw ∧
          x - circleCenterA xv xw dzv dzw ∈
            Submodule.span ℝ {circleAxisB xu xv xw dzv dzw, circleAxisC xu xv xw dzv dzw} := by
  refine ⟨((injOn_torsionCirclePoint_Ioc hnc hr).mono hSub).bijOn_image, ?_⟩
  rintro _ ⟨τ, _, rfl⟩
  exact ⟨norm_torsionCirclePoint_sub_circleCenterA hnc dzv dzw τ,
    torsionCirclePoint_sub_circleCenterA_mem_span xu xv xw dzv dzw τ⟩

end CircleGeometry

/-! ### Finite Union and Intersection Image Identities -/

/-- Image of a finite `Fin N`-indexed union equals the union of images. -/
theorem image_iUnion_fin {α β : Type*} (f : α → β) {N : ℕ} (A : Fin N → Set α) :
    f '' (⋃ ℓ : Fin N, A ℓ) = ⋃ ℓ : Fin N, f '' A ℓ :=
  Set.image_iUnion

/-- Image of a finite `Fin N`-indexed intersection is contained in the intersection of images. -/
theorem image_iInter_fin_subset {α β : Type*} (f : α → β) {N : ℕ} (A : Fin N → Set α) :
    f '' (⋂ ℓ : Fin N, A ℓ) ⊆ ⋂ ℓ : Fin N, f '' A ℓ :=
  Set.image_iInter_subset A f

/-- Equality of image and nonempty finite `Fin N`-indexed intersection (`0 < N`) for a map `f`
injective on a domain `D` containing every `A ℓ`. -/
theorem InjOn.image_iInter_fin {α β : Type*} {f : α → β} {D : Set α} (hf : Set.InjOn f D)
    {N : ℕ} (hN : 0 < N) {A : Fin N → Set α} (hA : ∀ ℓ, A ℓ ⊆ D) :
    f '' (⋂ ℓ : Fin N, A ℓ) = ⋂ ℓ : Fin N, f '' A ℓ := by
  apply Set.Subset.antisymm (image_iInter_fin_subset f A)
  intro y hy
  rcases Set.mem_iInter.mp hy ⟨0, hN⟩ with ⟨x, hx0, rfl⟩
  refine ⟨x, Set.mem_iInter.mpr fun ℓ ↦ ?_, rfl⟩
  rcases Set.mem_iInter.mp hy ℓ with ⟨x', hx', hEq⟩
  exact hf (hA ℓ hx') (hA ⟨0, hN⟩ hx0) hEq ▸ hx'

/-- Equality of image and nonempty finite `Fin N`-indexed intersection (`0 < N`) for an injective
map `f`. -/
theorem image_iInter_fin_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {N : ℕ} (hN : 0 < N) (A : Fin N → Set α) :
    f '' (⋂ ℓ : Fin N, A ℓ) = ⋂ ℓ : Fin N, f '' A ℓ :=
  InjOn.image_iInter_fin hf.injOn hN (fun _ ↦ Set.subset_univ _)

/-! ### Intersection of Two Spheres with a Spherical Shell and Plane Reflection Symmetry -/

/-- Upper circular arc `^{(u,v,w)}𝒜_z⁺ = ^{(u,v,w)}x_z([τ⁺(dLo), τ⁺(dHi)])`. -/
noncomputable def torsionArcPlus (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw dLo dHi : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  let p := torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
  let q := torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
  torsionCirclePoint xu xv xw dzv dzw '' Set.Icc (tauPlus p q dLo) (tauPlus p q dHi)

theorem torsionArcPlus_def (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw dLo dHi : ℝ) :
    torsionArcPlus xu xv xw dzv dzw dLo dHi =
      let p := torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
      let q := torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
      torsionCirclePoint xu xv xw dzv dzw '' Set.Icc (tauPlus p q dLo) (tauPlus p q dHi) := by rfl

/-- Lower circular arc `^{(u,v,w)}𝒜_z⁻ = ^{(u,v,w)}x_z([-τ⁺(dHi), -τ⁺(dLo)])`. -/
noncomputable def torsionArcMinus (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw dLo dHi : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  let p := torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
  let q := torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
  torsionCirclePoint xu xv xw dzv dzw '' Set.Icc (-tauPlus p q dHi) (-tauPlus p q dLo)

theorem torsionArcMinus_def (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw dLo dHi : ℝ) :
    torsionArcMinus xu xv xw dzv dzw dLo dHi =
      let p := torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
      let q := torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
      torsionCirclePoint xu xv xw dzv dzw '' Set.Icc (-tauPlus p q dHi) (-tauPlus p q dLo) := by rfl

/-- Orthogonal reflection across the affine plane spanned by `{xu, xv, xw}`. -/
noncomputable def planeReflect (xu xv xw x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  x - (2 * ⟪x - xv, frameNormalZ xu xv xw⟫) • frameNormalZ xu xv xw

theorem planeReflect_def (xu xv xw x : EuclideanSpace ℝ (Fin 3)) :
    planeReflect xu xv xw x =
      x - (2 * ⟪x - xv, frameNormalZ xu xv xw⟫) • frameNormalZ xu xv xw := by rfl

section SphereShellAndReflection

variable {xu xv xw : EuclideanSpace ℝ (Fin 3)}

/-- Characterization of `Metric.sphere xw dzw ∩ Metric.sphere xv dzv ∩ sphericalShell xu dzu` as
the image of `torsionIntervalSet p q dzu` under `torsionCirclePoint xu xv xw dzv dzw` for any
distance set `dzu : Set ℝ`. -/
theorem sphere_inter_sphere_inter_shell_eq {dzv dzw : ℝ}
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdzv : 0 ≤ dzv) (hdzw : 0 ≤ dzw) (hr : 0 < radialDist ‖xw - xv‖ dzv dzw) (dzu : Set ℝ) :
    Metric.sphere xw dzw ∩ Metric.sphere xv dzv ∩ sphericalShell xu dzu =
      torsionCirclePoint xu xv xw dzv dzw ''
        torsionIntervalSet (torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw)
          (torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw) dzu := by
  set p := torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
  set q := torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
  have hq : 0 < 2 * q := two_mul_torsionParamQ_pos (radialDist_ref_pos hnc) hr
  have hpq : 2 * q ≤ p := two_mul_torsionParamQ_le_torsionParamP _ _ _ _ _
  have hax : axialProj ‖xw - xv‖ dzv dzw ^ 2 ≤ dzv ^ 2 := by
    have := Real.sqrt_pos.mp (radialDist_def ‖xw - xv‖ dzv dzw ▸ hr); linarith
  ext xz; constructor
  · rintro ⟨⟨hxw, hxv⟩, hxu⟩
    rw [Metric.mem_sphere, dist_eq_norm] at hxw hxv
    rw [mem_sphericalShell_iff] at hxu
    set τ := torsionAngle xu xv xw xz
    have hxzEq : torsionCirclePoint xu xv xw dzv dzw τ = xz := by
      simpa [hxv, hxw] using torsionCirclePoint_torsionAngle hnc xz
    have hsq : ‖xz - xu‖ ^ 2 = p - 2 * q * Real.cos τ := by
      have h := norm_torsionCirclePoint_sub_xu_sq hnc dzv dzw τ; rwa [hxzEq] at h
    have hdLo : Real.sqrt (p - 2 * q) ≤ ‖xz - xu‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (xz - xu))]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_one τ])
    have hdHi : ‖xz - xu‖ ≤ Real.sqrt (p + 2 * q) := by
      rw [← Real.sqrt_sq (norm_nonneg (xz - xu))]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.neg_one_le_cos τ])
    have hcos : (p - ‖xz - xu‖ ^ 2) / (2 * q) = Real.cos τ := by
      rw [div_eq_iff hq.ne']; linarith
    have hτMem := torsionAngle_mem_Ioc xu xv xw xz
    have hbranch : (τ = tauMinus p q ‖xz - xu‖ ∧ τ ≠ -Real.pi) ∨ τ = tauPlus p q ‖xz - xu‖ := by
      rcases le_or_gt 0 τ with hτ0 | hτNeg
      · right; rw [tauPlus_def, hcos, Real.arccos_cos hτ0 hτMem.2]
      · left; exact ⟨by rw [tauMinus_def, hcos, ← Real.cos_neg τ,
          Real.arccos_cos (by linarith) (by linarith [hτMem.1]), neg_neg], ne_of_gt hτMem.1⟩
    exact ⟨τ, (mem_torsionIntervalSet_iff p q dzu τ).mpr ⟨‖xz - xu‖, hxu, ⟨hdLo, hdHi⟩, hbranch⟩,
      hxzEq⟩
  · rintro ⟨τ, hτ, rfl⟩
    rcases (mem_torsionIntervalSet_iff p q dzu τ).mp hτ with ⟨d, hdMem, hdIcc, hbranch⟩
    have hcIcc := mem_Icc_neg_one_one_of_mem_sqrt_Icc hq hpq hdIcc
    have hcos : Real.cos τ = (p - d ^ 2) / (2 * q) := by
      rcases hbranch with ⟨rfl, _⟩ | rfl
      · rw [tauMinus_def, Real.cos_neg, Real.cos_arccos hcIcc.1 hcIcc.2]
      · rw [tauPlus_def, Real.cos_arccos hcIcc.1 hcIcc.2]
    have hsq : ‖torsionCirclePoint xu xv xw dzv dzw τ - xu‖ ^ 2 = d ^ 2 := by
      rw [norm_torsionCirclePoint_sub_xu_sq hnc dzv dzw τ]
      change p - 2 * q * Real.cos τ = d ^ 2
      rw [hcos, mul_div_cancel₀ _ hq.ne']; ring
    have hd0 : 0 ≤ d := le_trans (Real.sqrt_nonneg _) hdIcc.1
    have hnormXu : ‖torsionCirclePoint xu xv xw dzv dzw τ - xu‖ = d := by
      nlinarith [norm_nonneg (torsionCirclePoint xu xv xw dzv dzw τ - xu)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm]; exact norm_torsionCirclePoint_sub_xw hnc hdzw hax τ
    · rw [Metric.mem_sphere, dist_eq_norm]; exact norm_torsionCirclePoint_sub_xv hnc hdzv hax τ
    · rw [mem_sphericalShell_iff, hnormXu]; exact hdMem

/-- Closed-form union `torsionArcMinus ∪ torsionArcPlus` for the intersection of two spheres with
a spherical shell `[dLo, dHi] ⊆ [√(p - 2q), √(p + 2q)]`. -/
theorem sphere_inter_sphere_inter_shell_Icc_eq {dzv dzw dLo dHi : ℝ}
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdzv : 0 ≤ dzv) (hdzw : 0 ≤ dzw) (hr : 0 < radialDist ‖xw - xv‖ dzv dzw) (hd : dLo ≤ dHi)
    (hSub : Set.Icc dLo dHi ⊆
      Set.Icc (Real.sqrt (torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw -
          2 * torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw))
        (Real.sqrt (torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw +
          2 * torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw))) :
    Metric.sphere xw dzw ∩ Metric.sphere xv dzv ∩ sphericalShell xu (Set.Icc dLo dHi) =
      torsionArcMinus xu xv xw dzv dzw dLo dHi ∪ torsionArcPlus xu xv xw dzv dzw dLo dHi := by
  have hq := two_mul_torsionParamQ_pos (radialDist_ref_pos hnc) hr
  have hpq := two_mul_torsionParamQ_le_torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
  rw [sphere_inter_sphere_inter_shell_eq hnc hdzv hdzw hr,
    torsionIntervalSet_eq_union_Icc hq hpq hd hSub, Set.image_union, torsionArcMinus_def,
    torsionArcPlus_def]
  dsimp only
  set p := torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
  set q := torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw
  ext y; simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨t, ⟨ht, _⟩, rfl⟩ | h)
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr h
  · rintro (⟨t, ht, rfl⟩ | h)
    · by_cases htPi : t = -Real.pi
      · subst htPi
        have hTauLe : tauPlus p q dLo ≤ tauPlus p q dHi :=
          (strictMonoOn_tauPlus hq hpq).monotoneOn (hSub ⟨le_rfl, hd⟩) (hSub ⟨hd, le_rfl⟩) hd
        have hHiEq : tauPlus p q dHi = Real.pi :=
          le_antisymm (by rw [tauPlus_def]; exact Real.arccos_le_pi _) (by linarith [ht.1])
        refine Or.inr ⟨Real.pi, ⟨hHiEq ▸ hTauLe, hHiEq.ge⟩, ?_⟩
        exact (torsionCirclePoint_neg_pi_eq_pi xu xv xw dzv dzw).symm
      · exact Or.inl ⟨t, ⟨ht, htPi⟩, rfl⟩
    · exact Or.inr h

/-- `planeReflect xu xv xw` is an involution when `{xu, xv, xw}` is not collinear. -/
theorem planeReflect_involutive
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    Function.Involutive (planeReflect xu xv xw) := by
  intro x
  set t := ⟪x - xv, frameNormalZ xu xv xw⟫
  have hinner : ⟪planeReflect xu xv xw x - xv, frameNormalZ xu xv xw⟫ = -t := by
    rw [planeReflect_def, show x - (2 * t) • frameNormalZ xu xv xw - xv =
        (x - xv) - (2 * t) • frameNormalZ xu xv xw by abel,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      norm_frameNormalZ hnc]; ring
  rw [planeReflect_def xu xv xw (planeReflect xu xv xw x), hinner, planeReflect_def]; module

/-- `planeReflect xu xv xw` is a Euclidean isometry when `{xu, xv, xw}` is not collinear. -/
theorem isometry_planeReflect
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    Isometry (planeReflect xu xv xw) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  set d := x - y
  set s := ⟪d, frameNormalZ xu xv xw⟫
  have hdiff : planeReflect xu xv xw x - planeReflect xu xv xw y =
      d - (2 * s) • frameNormalZ xu xv xw := by
    have hs : ⟪x - xv, frameNormalZ xu xv xw⟫ - ⟪y - xv, frameNormalZ xu xv xw⟫ = s := by
      rw [← inner_sub_left, show (x - xv) - (y - xv) = d by dsimp only [d]; abel]
    rw [planeReflect_def, planeReflect_def, ← hs]; module
  have hsq : ‖planeReflect xu xv xw x - planeReflect xu xv xw y‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      norm_frameNormalZ hnc, mul_one, sq_abs]; ring
  nlinarith [norm_nonneg (planeReflect xu xv xw x - planeReflect xu xv xw y), norm_nonneg d]

/-- For non-collinear `{xu, xv, xw}`, `planeReflect xu xv xw` fixes `x` if and only if `x` lies in
`affineSpan ℝ {xu, xv, xw}`. -/
theorem planeReflect_eq_self_iff
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (x : EuclideanSpace ℝ (Fin 3)) :
    planeReflect xu xv xw x = x ↔
      x ∈ affineSpan ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hxvMem : xv ∈ ({xu, xv, xw} : Set Vec3) := by simp
  have hxuMem : xu ∈ ({xu, xv, xw} : Set Vec3) := by simp
  have hxwMem : xw ∈ ({xu, xv, xw} : Set Vec3) := by simp
  have heSpan : frameAxisE xv xw ∈ vectorSpan ℝ ({xu, xv, xw} : Set Vec3) := by
    rw [frameAxisE_def]; exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hxwMem hxvMem)
  have hySpan : frameInPlaneY xu xv xw ∈ vectorSpan ℝ ({xu, xv, xw} : Set Vec3) := by
    set lamU := axialProj ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖
    set rhoU := radialDist ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖
    have hρPos : 0 < rhoU := radialDist_ref_pos hnc
    have hdec : xu - xv = lamU • frameAxisE xv xw + rhoU • frameInPlaneY xu xv xw :=
      sub_eq_axialProj_add_radialDist hnc
    have hyEq : frameInPlaneY xu xv xw = rhoU⁻¹ • ((xu - xv) - lamU • frameAxisE xv xw) := by
      rw [hdec, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρPos.ne', one_smul]
    rw [hyEq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (vsub_mem_vectorSpan ℝ hxuMem hxvMem) (Submodule.smul_mem _ _ heSpan))
  constructor
  · intro hfix
    have hzNorm : frameNormalZ xu xv xw ≠ 0 := fun hz0 ↦ by
      have := norm_frameNormalZ hnc; rw [hz0, norm_zero] at this; norm_num at this
    have hz0 : ⟪x - xv, frameNormalZ xu xv xw⟫ = 0 := by
      rw [planeReflect_def, sub_eq_self] at hfix
      rcases smul_eq_zero.mp hfix with h2 | hz
      · linarith
      · exact (hzNorm hz).elim
    have hvec : x - xv ∈ vectorSpan ℝ ({xu, xv, xw} : Set Vec3) := by
      rw [frame_basis_expansion hnc (x - xv), hz0, zero_smul, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ heSpan) (Submodule.smul_mem _ _ hySpan)
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction
      ((direction_affineSpan ℝ ({xu, xv, xw} : Set Vec3)).symm ▸ hvec)
      (subset_affineSpan ℝ _ hxvMem)
    simpa [vadd_eq_add] using hvadd
  · intro hxMem
    have hdir : x - xv ∈ Submodule.span ℝ ((· -ᵥ xv) '' ({xu, xv, xw} : Set Vec3)) := by
      have hvsub := AffineSubspace.vsub_mem_direction hxMem (subset_affineSpan ℝ _ hxvMem)
      rwa [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hxvMem, vsub_eq_sub] at hvsub
    have hz0 : ⟪x - xv, frameNormalZ xu xv xw⟫ = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
        (fun c u _ hu ↦ by rw [inner_smul_left, RCLike.conj_to_real, hu, mul_zero]) hdir
      rintro v ⟨p, hp, rfl⟩
      dsimp only
      rcases hp with rfl | rfl | rfl
      · rw [vsub_eq_sub, frameNormalZ_eq_norm_inv_smul_eucCross hnc, inner_smul_right,
          inner_eucCross_right, mul_zero]
      · simp
      · rw [vsub_eq_sub, frameNormalZ_eq_norm_inv_smul_eucCross hnc, inner_smul_right,
          inner_eucCross_left, mul_zero]
    rw [planeReflect_def, hz0, mul_zero, zero_smul, sub_zero]

/-- Reflection across `{xu, xv, xw}` negates the torsion parameter:
`planeReflect xu xv xw (torsionCirclePoint xu xv xw dzv dzw τ) =
torsionCirclePoint xu xv xw dzv dzw (-τ)`. -/
theorem planeReflect_torsionCirclePoint
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) (dzv dzw τ : ℝ) :
    planeReflect xu xv xw (torsionCirclePoint xu xv xw dzv dzw τ) =
      torsionCirclePoint xu xv xw dzv dzw (-τ) := by
  have hz : ⟪torsionCirclePoint xu xv xw dzv dzw τ - xv, frameNormalZ xu xv xw⟫ =
      Real.sin τ * radialDist ‖xw - xv‖ dzv dzw := by
    rw [torsionCirclePoint_def, circleCenterA_def, circleAxisB_def, circleAxisC_def,
      show xv + axialProj ‖xw - xv‖ dzv dzw • frameAxisE xv xw +
          Real.cos τ • radialDist ‖xw - xv‖ dzv dzw • frameInPlaneY xu xv xw +
          Real.sin τ • radialDist ‖xw - xv‖ dzv dzw • frameNormalZ xu xv xw - xv =
        axialProj ‖xw - xv‖ dzv dzw • frameAxisE xv xw +
          Real.cos τ • radialDist ‖xw - xv‖ dzv dzw • frameInPlaneY xu xv xw +
          Real.sin τ • radialDist ‖xw - xv‖ dzv dzw • frameNormalZ xu xv xw by abel]
    simp [inner_add_left, inner_smul_left, norm_frameNormalZ hnc]
  rw [planeReflect_def, hz, torsionCirclePoint_def, torsionCirclePoint_def,
    circleAxisC_def, Real.cos_neg, Real.sin_neg]; module

/-- At angle `τ = 0`, `torsionCirclePoint xu xv xw dzv dzw 0` lies in `affineSpan ℝ {xu, xv, xw}`
for non-collinear `{xu, xv, xw}`. -/
theorem torsionCirclePoint_zero_mem_affineSpan
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) (dzv dzw : ℝ) :
    torsionCirclePoint xu xv xw dzv dzw 0 ∈
      affineSpan ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [← planeReflect_eq_self_iff hnc, planeReflect_torsionCirclePoint hnc, neg_zero]

/-- Orthogonal reflection across `{xu, xv, xw}` maps `torsionArcPlus` onto `torsionArcMinus`. -/
theorem planeReflect_image_torsionArcPlus
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (dzv dzw dLo dHi : ℝ) :
    planeReflect xu xv xw '' torsionArcPlus xu xv xw dzv dzw dLo dHi =
      torsionArcMinus xu xv xw dzv dzw dLo dHi := by
  rw [torsionArcPlus_def, torsionArcMinus_def, ← Set.image_comp,
    show planeReflect xu xv xw ∘ torsionCirclePoint xu xv xw dzv dzw =
      torsionCirclePoint xu xv xw dzv dzw ∘ Neg.neg from
      funext (planeReflect_torsionCirclePoint hnc dzv dzw),
    Set.image_comp, Set.image_neg_Icc]

/-- Orthogonal reflection across `{xu, xv, xw}` maps `torsionArcMinus` onto `torsionArcPlus`. -/
theorem planeReflect_image_torsionArcMinus
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (dzv dzw dLo dHi : ℝ) :
    planeReflect xu xv xw '' torsionArcMinus xu xv xw dzv dzw dLo dHi =
      torsionArcPlus xu xv xw dzv dzw dLo dHi := by
  rw [← planeReflect_image_torsionArcPlus hnc, ← Set.image_comp,
    (planeReflect_involutive hnc).comp_self, Set.image_id]

/-- Orthogonal reflection across `affineSpan ℝ {xu, xv, xw}` restricts to a bijection between
`torsionArcPlus` and `torsionArcMinus`. -/
theorem bijOn_planeReflect_torsionArcPlus
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (dzv dzw dLo dHi : ℝ) :
    Set.BijOn (planeReflect xu xv xw)
      (torsionArcPlus xu xv xw dzv dzw dLo dHi)
      (torsionArcMinus xu xv xw dzv dzw dLo dHi) := by
  rw [← planeReflect_image_torsionArcPlus hnc]
  exact (planeReflect_involutive hnc).injective.injOn.bijOn_image

end SphereShellAndReflection

end Papers.arxiv_2508_09143
