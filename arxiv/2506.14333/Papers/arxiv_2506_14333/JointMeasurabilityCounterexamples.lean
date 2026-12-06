module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Boundedness of
   Hausdorff-type operators with two-variable kernels on Lebesgue spaces", arXiv:2506.14333v1,
   https://arxiv.org/abs/2506.14333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14333.Boundedness

/-!
# Vitali Counterexamples for Missing Joint Measurability of `A`

Compiling counterexamples on `[0, 1]` with probability Lebesgue measure demonstrating the necessity
of joint measurability `Measurable (Function.uncurry A)` in Theorem 2.4 (Theorem 4,
`Bdd_Lq_Lp_arXiv.tex:174-239`), Corollary 2.5 (Corollary 5, `Bdd_Lq_Lp_arXiv.tex:252-258`), and
Corollary 2.6 (Corollary 6, `Bdd_Lq_Lp_arXiv.tex:262-264`) of A. R. Mirotin, *Boundedness of
Hausdorff-type operators with two-variable kernels on Lebesgue spaces* (`arXiv:2506.14333v1`):

* On three copies of `[0, 1]` with `volume.restrict (Set.Icc 0 1)`, switching between `id` and the
  measure-preserving involution `halfShift` along a non-measurable Vitali set `vitaliSubset` yields
  a weakly agreeing family whose every `u`-section is Borel measurable and measure-preserving, yet
  for `Φ = 1` and `f = 1_{[0, 1/2]}` the integrand `u ↦ Φ u x * f (vitaliSwitchFamily u x)` fails
  to be `μ`-a.e. strongly measurable (and hence fails to be integrable) for every `x ∈ (0, 1 / 2)`
  (a set of measure `1 / 2`).

## Main declarations

* `Papers.arxiv_2506_14333.vitaliSetoid`, `Papers.arxiv_2506_14333.vitaliSubset`,
  `Papers.arxiv_2506_14333.vitaliSubset_subset_Ico`,
  `Papers.arxiv_2506_14333.not_nullMeasurableSet_vitaliSubset`,
  `Papers.arxiv_2506_14333.not_aestronglyMeasurable_indicator_vitaliSubset_Icc`.
* `Papers.arxiv_2506_14333.halfShift`, `Papers.arxiv_2506_14333.vitaliSwitchFamily`,
  `Papers.arxiv_2506_14333.agreesWeaklyWith_vitaliSwitchFamily`,
  `Papers.arxiv_2506_14333.hausdorffMixedNorm_one_lt_top_Icc`,
  `Papers.arxiv_2506_14333.hausdorffOneVarNorm_one_lt_top_Icc`,
  `Papers.arxiv_2506_14333.counterexample_without_joint_measurability`.

## Source correspondence

* Section 2, Definition 2 (`Bdd_Lq_Lp_arXiv.tex:128-138`), Theorem 2.4
  (`Bdd_Lq_Lp_arXiv.tex:174-239`), and Corollaries 2.5–2.6 (`Bdd_Lq_Lp_arXiv.tex:252-264`):
  `counterexample_without_joint_measurability`.
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory
open scoped ENNReal NNReal Function

section VitaliJointMeasurabilityCounterexample

/-- Equivalence relation on `ℝ` modulo `ℚ`: `x` and `y` are equivalent iff `x - y` is rational. -/
@[nolint defsWithUnderscore]
def vitaliSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = q
  iseqv :=
    { refl := fun _ ↦ ⟨0, by simp⟩
      symm := by
        rintro x y ⟨q, hq⟩
        exact ⟨-q, by push_cast; linarith⟩
      trans := by
        rintro x y z ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
        exact ⟨q₁ + q₂, by push_cast; linarith⟩ }

/-- Definitional equivalence for `vitaliSetoid`. -/
@[simp, grind =]
theorem vitaliSetoid_iff (x y : ℝ) : vitaliSetoid x y ↔ ∃ q : ℚ, x - y = q := by
  exact Iff.rfl

/-- Canonical Vitali subset of `[0, 1)` formed by taking the fractional part of a chosen
representative from each `ℚ`-coset in `ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def vitaliSubset : Set ℝ :=
  Set.range (fun c : Quotient vitaliSetoid ↦ Int.fract (Quotient.out c))

/-- Definitional unfolding of `vitaliSubset`. -/
theorem vitaliSubset_def :
    vitaliSubset = Set.range (fun c : Quotient vitaliSetoid ↦ Int.fract (Quotient.out c)) := by
  rfl

/-- Membership characterization for `vitaliSubset`. -/
@[simp, grind =]
theorem mem_vitaliSubset_iff (x : ℝ) :
    x ∈ vitaliSubset ↔ ∃ c : Quotient vitaliSetoid, Int.fract (Quotient.out c) = x := by
  exact Iff.rfl

/-- Every element of `vitaliSubset` lies in `[0, 1)`. -/
theorem vitaliSubset_subset_Ico : vitaliSubset ⊆ Set.Ico (0 : ℝ) 1 := by
  rintro x ⟨c, rfl⟩
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- `vitaliSubset` is not Lebesgue (null) measurable on `ℝ`. -/
theorem not_nullMeasurableSet_vitaliSubset : ¬ NullMeasurableSet vitaliSubset volume := by
  intro hv
  let Q : Set ℚ := Set.Ioo (-1 : ℚ) 1
  let T : Q → Set ℝ := fun q ↦ (fun x ↦ x + (q.1 : ℝ)) '' vitaliSubset
  have hT_pre : ∀ q : Q, T q = (fun x ↦ x + (-(q.1 : ℝ))) ⁻¹' vitaliSubset := by
    intro q
    ext y
    simp only [T, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [add_assoc] using hx
    · intro hy
      exact ⟨y + -(q.1 : ℝ), hy, by ring⟩
  have hT_nm : ∀ q : Q, NullMeasurableSet (T q) volume := by
    intro q
    rw [hT_pre q]
    exact hv.preimage (measurePreserving_add_right volume (-(q.1 : ℝ))).quasiMeasurePreserving
  have hT_vol : ∀ q : Q, volume (T q) = volume vitaliSubset := by
    intro q
    rw [hT_pre q]
    exact measure_preimage_add_right volume (-(q.1 : ℝ)) vitaliSubset
  have hT_disj : Pairwise (Disjoint on T) := by
    intro q₁ q₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨x₁, ⟨c₁, rfl⟩, hy₁⟩ ⟨x₂, ⟨c₂, rfl⟩, hy₂⟩
    have heq : Int.fract (Quotient.out c₁) + (q₁.1 : ℝ) =
        Int.fract (Quotient.out c₂) + (q₂.1 : ℝ) := hy₁.trans hy₂.symm
    have hrel : vitaliSetoid (Quotient.out c₁) (Quotient.out c₂) := by
      rw [vitaliSetoid_iff]
      refine ⟨q₂.1 - q₁.1 + ⌊Quotient.out c₁⌋ - ⌊Quotient.out c₂⌋, ?_⟩
      have hf₁ := Int.fract_add_floor (Quotient.out c₁)
      have hf₂ := Int.fract_add_floor (Quotient.out c₂)
      push_cast
      linarith
    have hmk : Quotient.mk vitaliSetoid (Quotient.out c₁) =
        Quotient.mk vitaliSetoid (Quotient.out c₂) := Quotient.sound hrel
    rw [Quotient.out_eq c₁, Quotient.out_eq c₂] at hmk
    subst hmk
    have hq_real : (q₁.1 : ℝ) = (q₂.1 : ℝ) := by linarith
    exact hne (Subtype.ext (Rat.cast_injective hq_real))
  have hcov : Set.Ico (0 : ℝ) 1 ⊆ ⋃ q : Q, T q := by
    intro x hx
    let c : Quotient vitaliSetoid := Quotient.mk vitaliSetoid x
    have hrel : vitaliSetoid (Quotient.out c) x := Quotient.exact (Quotient.out_eq c)
    obtain ⟨q₀, hq₀⟩ := (vitaliSetoid_iff _ _).mp hrel
    let q : ℚ := -q₀ + ⌊Quotient.out c⌋
    have hxq : x - Int.fract (Quotient.out c) = (q : ℝ) := by
      have hf := Int.fract_add_floor (Quotient.out c)
      dsimp only [q]
      push_cast
      linarith
    have hvc : Int.fract (Quotient.out c) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hq_mem : q ∈ Q := by
      have hlo : (-1 : ℝ) < (q : ℝ) := by linarith [hx.1, hvc.2]
      have hhi : (q : ℝ) < 1 := by linarith [hx.2, hvc.1]
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    refine Set.mem_iUnion.mpr ⟨⟨q, hq_mem⟩, Int.fract (Quotient.out c), ⟨c, rfl⟩, ?_⟩
    linarith
  have hsub : (⋃ q : Q, T q) ⊆ Set.Ioo (-1 : ℝ) 2 := by
    rintro y hy
    obtain ⟨⟨q, hq⟩, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
    have hx_ico := vitaliSubset_subset_Ico hx
    have hq_lo : (-1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.1
    have hq_hi : (q : ℝ) < 1 := by exact_mod_cast hq.2
    exact ⟨by linarith [hx_ico.1], by linarith [hx_ico.2]⟩
  have hQ_inf : Infinite Q := by
    have hinj : Function.Injective (fun n : ℕ ↦
        (⟨(1 : ℚ) / (n + 2), by
          constructor
          · exact lt_trans (by norm_num : (-1 : ℚ) < 0) (by positivity)
          · have h2 : (1 : ℚ) < (n : ℚ) + 2 := by norm_cast; omega
            exact (div_lt_one (by positivity)).mpr h2⟩ : Q)) := by
      intro m n hmn
      have hv := congrArg (fun z : Q ↦ (z.1 : ℚ)) hmn
      dsimp only at hv
      have hm_pos : (0 : ℚ) < (m : ℚ) + 2 := by positivity
      have hn_pos : (0 : ℚ) < (n : ℚ) + 2 := by positivity
      have hmn_q : (m : ℚ) + 2 = (n : ℚ) + 2 := by
        field_simp [hm_pos.ne', hn_pos.ne'] at hv
        exact hv.symm
      exact_mod_cast add_right_cancel hmn_q
    exact Infinite.of_injective _ hinj
  have hsum : volume (⋃ q : Q, T q) = ∑' _ : Q, volume vitaliSubset := by
    rw [measure_iUnion₀ (fun i j hij ↦ (hT_disj hij).aedisjoint) hT_nm]
    exact tsum_congr hT_vol
  by_cases h0 : volume vitaliSubset = 0
  · have hzero : volume (⋃ q : Q, T q) = 0 := by rw [hsum, h0, tsum_zero]
    have hle : volume (Set.Ico (0 : ℝ) 1) ≤ volume (⋃ q : Q, T q) := measure_mono hcov
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, hzero] at hle
    exact one_ne_zero (le_antisymm hle zero_le)
  · have htop : volume (⋃ q : Q, T q) = ⊤ := by
      rw [hsum]
      exact ENNReal.tsum_const_eq_top_of_ne_zero h0
    have hle : volume (⋃ q : Q, T q) ≤ volume (Set.Ioo (-1 : ℝ) 2) := measure_mono hsub
    rw [htop, Real.volume_Ioo] at hle
    exact not_lt_of_ge hle ENNReal.ofReal_lt_top

/-- The indicator of `vitaliSubset` is not `AEStronglyMeasurable` with respect to
`volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem not_aestronglyMeasurable_indicator_vitaliSubset_Icc :
    ¬ AEStronglyMeasurable (Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  intro hasm
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let g : ℝ → ℂ := hasm.mk (Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ)))
  have hg_meas : Measurable g := hasm.measurable_mk
  have hg_ae : Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ)) =ᵐ[μ₀] g := hasm.ae_eq_mk
  let E : Set ℝ := g ⁻¹' {1} ∩ Set.Icc (0 : ℝ) 1
  have hE_meas : MeasurableSet E := (hg_meas (measurableSet_singleton 1)).inter measurableSet_Icc
  let N : Set ℝ := {x : ℝ | Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ)) x ≠ g x}
  let S' : Set ℝ := toMeasurable μ₀ N
  have hS'_meas : MeasurableSet S' := measurableSet_toMeasurable μ₀ N
  have hS'_zero : μ₀ S' = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hg_ae
  have hS'_vol : volume (S' ∩ Set.Icc (0 : ℝ) 1) = 0 := by
    have h := hS'_zero
    dsimp only [μ₀] at h
    rwa [Measure.restrict_apply hS'_meas] at h
  have hsymm_sub : symmDiff vitaliSubset E ⊆ S' ∩ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rcases hx with ⟨hxv, hxE⟩ | ⟨hxE, hxv⟩
    · have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self (vitaliSubset_subset_Ico hxv)
      have hxg : g x ≠ 1 := fun hg1 ↦ hxE ⟨hg1, hxIcc⟩
      refine ⟨subset_toMeasurable μ₀ N ?_, hxIcc⟩
      simp only [N, Set.mem_ofPred_eq, Set.indicator_of_mem hxv, ne_eq]
      exact Ne.symm hxg
    · refine ⟨subset_toMeasurable μ₀ N ?_, hxE.2⟩
      simp only [N, Set.mem_ofPred_eq, Set.indicator_of_notMem hxv, ne_eq]
      have hg1 : g x = 1 := hxE.1
      rw [hg1]
      exact zero_ne_one
  have hae_eq : vitaliSubset =ᵐ[volume] E := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null (Set.subset_union_left.trans hsymm_sub) hS'_vol,
      measure_mono_null (Set.subset_union_right.trans hsymm_sub) hS'_vol⟩
  exact not_nullMeasurableSet_vitaliSubset ⟨E, hE_meas, hae_eq⟩

/-- Measure-preserving involution on `[0, 1]` shifting `[0, 1/2]` right by `1/2` and `(1/2, 1]`
left by `1/2`. -/
@[nolint defsWithUnderscore]
noncomputable def halfShift (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then x + 1 / 2 else x - 1 / 2

/-- Definitional unfolding of `halfShift`. -/
theorem halfShift_def :
    halfShift = fun x ↦ if x ≤ 1 / 2 then x + 1 / 2 else x - 1 / 2 := by
  rfl

/-- Evaluation of `halfShift`. -/
@[simp, grind =]
theorem halfShift_apply (x : ℝ) :
    halfShift x = if x ≤ 1 / 2 then x + 1 / 2 else x - 1 / 2 := by
  rfl

private lemma measurable_halfShift : Measurable halfShift :=
  Measurable.ite measurableSet_Iic (measurable_id.add_const _) (measurable_id.sub_const _)

private lemma measurePreserving_halfShift_Icc :
    MeasurePreserving halfShift (volume.restrict (Set.Icc (0 : ℝ) 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨measurable_halfShift, ?_⟩
  ext E hE
  rw [Measure.map_apply measurable_halfShift hE,
    Measure.restrict_apply (hE.preimage measurable_halfShift),
    Measure.restrict_apply hE]
  have hsplit : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Ioc (1 / 2) 1 := by
    ext x
    constructor
    · rintro ⟨hx0, hx1⟩
      rcases le_or_gt x (1 / 2) with hx | hx
      · exact Or.inl ⟨hx0, hx⟩
      · exact Or.inr ⟨hx, hx1⟩
    · rintro (⟨hx0, hx⟩ | ⟨hx, hx1⟩)
      · exact ⟨hx0, hx.trans (by norm_num)⟩
      · exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.le, hx1⟩
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2) 1) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx1⟩ ⟨hx2, _⟩
    linarith
  have hleft : halfShift ⁻¹' E ∩ Set.Icc (0 : ℝ) (1 / 2) =
      (fun x ↦ x + 1 / 2) ⁻¹' (E ∩ Set.Icc (1 / 2) 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, halfShift_apply]
    constructor
    · rintro ⟨hxE, hx0, hx1⟩
      simp only [hx1, ↓reduceIte] at hxE
      exact ⟨hxE, by linarith, by linarith⟩
    · rintro ⟨hxE, hx0, hx1⟩
      have hx_le : x ≤ 1 / 2 := by linarith
      simp only [hx_le, ↓reduceIte]
      exact ⟨hxE, by linarith, trivial⟩
  have hright : halfShift ⁻¹' E ∩ Set.Ioc (1 / 2) 1 =
      (fun x ↦ x - 1 / 2) ⁻¹' (E ∩ Set.Ioc 0 (1 / 2)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, halfShift_apply]
    constructor
    · rintro ⟨hxE, hx0, hx1⟩
      have hx_not : ¬ x ≤ 1 / 2 := not_le.mpr hx0
      simp only [hx_not, ↓reduceIte] at hxE
      exact ⟨hxE, by linarith, by linarith⟩
    · rintro ⟨hxE, hx0, hx1⟩
      have hx_not : ¬ x ≤ 1 / 2 := not_le.mpr (by linarith)
      simp only [hx_not, ↓reduceIte]
      exact ⟨hxE, by linarith, by linarith⟩
  have hdisj_pre : Disjoint (halfShift ⁻¹' E ∩ Set.Icc 0 (1 / 2))
      (halfShift ⁻¹' E ∩ Set.Ioc (1 / 2) 1) :=
    hdisj.mono Set.inter_subset_right Set.inter_subset_right
  have hm1 : MeasurableSet (halfShift ⁻¹' E ∩ Set.Icc (0 : ℝ) (1 / 2)) :=
    (hE.preimage measurable_halfShift).inter measurableSet_Icc
  have hm2 : MeasurableSet (halfShift ⁻¹' E ∩ Set.Ioc (1 / 2) 1) :=
    (hE.preimage measurable_halfShift).inter measurableSet_Ioc
  conv_lhs =>
    rw [hsplit, Set.inter_union_distrib_left, measure_union hdisj_pre hm2, hleft, hright]
  have htrans1 : volume ((fun x : ℝ ↦ x + 1 / 2) ⁻¹' (E ∩ Set.Icc (1 / 2) 1)) =
       volume (E ∩ Set.Icc (1 / 2) 1) :=
    measure_preimage_add_right volume (1 / 2) _
  have htrans2 : volume ((fun x : ℝ ↦ x - 1 / 2) ⁻¹' (E ∩ Set.Ioc 0 (1 / 2))) =
      volume (E ∩ Set.Ioc 0 (1 / 2)) := by
    simpa [sub_eq_add_neg] using
      measure_preimage_add_right volume (-(1 / 2 : ℝ)) (E ∩ Set.Ioc 0 (1 / 2))
  rw [htrans1, htrans2]
  have heq1 : volume (E ∩ Set.Icc (1 / 2 : ℝ) 1) = volume (E ∩ Set.Ioc (1 / 2 : ℝ) 1) := by
    rw [← Measure.restrict_apply hE, ← Measure.restrict_apply hE,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hun : E ∩ Set.Ioc (1 / 2 : ℝ) 1 ∪ E ∩ Set.Ioc (0 : ℝ) (1 / 2) =
      E ∩ Set.Ioc (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro (⟨hxE, hx0, hx1⟩ | ⟨hxE, hx0, hx1⟩)
      · exact ⟨hxE, by linarith, hx1⟩
      · exact ⟨hxE, hx0, by linarith⟩
    · rintro ⟨hxE, hx0, hx1⟩
      rcases le_or_gt x (1 / 2) with hx | hx
      · exact Or.inr ⟨hxE, hx0, hx⟩
      · exact Or.inl ⟨hxE, hx, hx1⟩
  have hdisj_r : Disjoint (E ∩ Set.Ioc (1 / 2 : ℝ) 1) (E ∩ Set.Ioc (0 : ℝ) (1 / 2)) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx1, _⟩ ⟨_, _, hx2⟩
    linarith
  rw [heq1, ← measure_union hdisj_r (hE.inter measurableSet_Ioc), hun,
    ← Measure.restrict_apply hE, ← Measure.restrict_apply hE,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Map family switching between the identity on `[0, 1]` and `halfShift` along `vitaliSubset`. -/
@[nolint defsWithUnderscore]
noncomputable def vitaliSwitchFamily (u x : ℝ) : ℝ := by
  classical
  exact if u ∈ vitaliSubset then x else halfShift x

/-- Definitional unfolding of `vitaliSwitchFamily`. -/
theorem vitaliSwitchFamily_def :
    vitaliSwitchFamily = fun u x ↦ by
      classical
      exact if u ∈ vitaliSubset then x else halfShift x := by
  rfl

/-- Evaluation of `vitaliSwitchFamily` when `u ∈ vitaliSubset`. -/
@[simp]
theorem vitaliSwitchFamily_apply_of_mem {u : ℝ} (hu : u ∈ vitaliSubset) (x : ℝ) :
    vitaliSwitchFamily u x = x := by
  classical
  simp [vitaliSwitchFamily, hu]

/-- Evaluation of `vitaliSwitchFamily` when `u ∉ vitaliSubset`. -/
@[simp]
theorem vitaliSwitchFamily_apply_of_notMem {u : ℝ} (hu : u ∉ vitaliSubset) (x : ℝ) :
    vitaliSwitchFamily u x = halfShift x := by
  classical
  simp [vitaliSwitchFamily, hu]

/-- Every section `vitaliSwitchFamily u` is Borel measurable and preserves
`volume.restrict (Set.Icc (0 : ℝ) 1)`, so `vitaliSwitchFamily` agrees weakly with
`volume.restrict (Set.Icc (0 : ℝ) 1)` with weight `1`. -/
theorem agreesWeaklyWith_vitaliSwitchFamily :
    AgreesWeaklyWith vitaliSwitchFamily (volume.restrict (Set.Icc (0 : ℝ) 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun _ ↦ 1) := by
  rw [agreesWeaklyWith_iff]
  refine ⟨measurable_const, fun _ ↦ zero_lt_one, fun u E hE _ ↦ ?_⟩
  by_cases hu : u ∈ vitaliSubset
  · have hfun : vitaliSwitchFamily u = id := by
      ext x
      simp [hu]
    rw [hfun, Set.preimage_id, inv_one, ENNReal.ofReal_one, one_mul]
    exact ⟨hE, le_rfl⟩
  · have hfun : vitaliSwitchFamily u = halfShift := by
      ext x
      simp [hu]
    rw [hfun, inv_one, ENNReal.ofReal_one, one_mul]
    exact ⟨hE.preimage measurable_halfShift,
      (measurePreserving_halfShift_Icc.measure_preimage hE.nullMeasurableSet).le⟩

/-- `volume.restrict (Set.Icc (0 : ℝ) 1)` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private lemma volume_restrict_Icc_unit_ne_zero :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) ≠ 0 := by
  have _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  exact IsProbabilityMeasure.ne_zero _

private lemma hausdorffMixedNorm_one_eq_one_Icc {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    hausdorffMixedNorm (fun (_ _ : ℝ) ↦ (1 : ℂ)) (volume.restrict (Set.Icc (0 : ℝ) 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ ↦ 1) p q = 1 := by
  have _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne q ∞ with rfl | hq
  · rcases eq_or_ne p ∞ with rfl | hptop
    · rw [hausdorffMixedNorm_top_top]
      have hint : (fun _ : ℝ ↦
          ∫⁻ (_ : ℝ), ‖(1 : ℂ)‖ₑ ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) = fun _ ↦ 1 := by
        ext _
        simp [eNorm_one, measure_univ]
      rw [hint, eLpNormEssSup_const (1 : ℝ≥0∞) volume_restrict_Icc_unit_ne_zero]
      simp
    · rw [hausdorffMixedNorm_top_right _ _ _ _ hptop]
      have hsec : eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) p (volume.restrict (Set.Icc (0 : ℝ) 1)) = 1 := by
        rw [eLpNorm_const (1 : ℂ) hp0 volume_restrict_Icc_unit_ne_zero, eNorm_one, one_mul,
          measure_univ, ENNReal.one_rpow]
      simp [hsec, measure_univ]
  · rw [hausdorffMixedNorm_of_ne_top _ _ _ _ hq]
    have hmul_ne0 : p * hausdorffExponentR p q ≠ 0 :=
      mul_ne_zero hp0 (zero_lt_one.trans_le (one_le_hausdorffExponentR hpq)).ne'
    have hsec : eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) (p * hausdorffExponentR p q)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) = 1 := by
      rw [eLpNorm_const (1 : ℂ) hmul_ne0 volume_restrict_Icc_unit_ne_zero, eNorm_one, one_mul,
        measure_univ, ENNReal.one_rpow]
    simp [hsec, measure_univ]

/-- The mixed norm of the constant kernel `1` on `(ℝ, volume.restrict (Set.Icc 0 1))` with weight
`1` is finite for every `1 ≤ p ≤ q ≤ ∞`. -/
theorem hausdorffMixedNorm_one_lt_top_Icc {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    hausdorffMixedNorm (fun (_ _ : ℝ) ↦ (1 : ℂ)) (volume.restrict (Set.Icc (0 : ℝ) 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ ↦ 1) p q < ⊤ := by
  rw [hausdorffMixedNorm_one_eq_one_Icc hp hpq]
  exact ENNReal.one_lt_top

private lemma hausdorffOneVarNorm_one_eq_one_Icc (p : ℝ≥0∞) :
    hausdorffOneVarNorm (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun _ ↦ 1) p = 1 := by
  have _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [hausdorffOneVarNorm_top]
    simp [eNorm_one, measure_univ]
  · rw [hausdorffOneVarNorm_of_ne_top _ _ _ hptop]
    simp [eNorm_one, measure_univ]

/-- The one-variable weighted norm of the constant kernel `1` on
`(ℝ, volume.restrict (Set.Icc 0 1))` with weight `1` is finite for every `p : ℝ≥0∞`. -/
theorem hausdorffOneVarNorm_one_lt_top_Icc (p : ℝ≥0∞) :
    hausdorffOneVarNorm (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun _ ↦ 1) p < ⊤ := by
  rw [hausdorffOneVarNorm_one_eq_one_Icc p]
  exact ENNReal.one_lt_top

/-- Without joint measurability of `(u, x) ↦ A u x`, even when all three measure spaces are
`[0, 1]` with probability Lebesgue measure, every section `A u` is Borel measurable and
measure-preserving, and the kernel is constant `1`, the defining integral fails to be measurable
(and hence fails to be integrable) on a set of measure `1 / 2`. -/
theorem counterexample_without_joint_measurability {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∀ u : ℝ, Measurable (vitaliSwitchFamily u) ∧
        MeasurePreserving (vitaliSwitchFamily u) (volume.restrict (Set.Icc (0 : ℝ) 1))
          (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      AgreesWeaklyWith vitaliSwitchFamily (volume.restrict (Set.Icc (0 : ℝ) 1))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun _ ↦ 1) ∧
      hausdorffMixedNorm (fun (_ _ : ℝ) ↦ (1 : ℂ)) (volume.restrict (Set.Icc (0 : ℝ) 1))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ ↦ 1) p q = 1 ∧
      hausdorffOneVarNorm (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun _ ↦ 1) p = 1 ∧
      MemLp (Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ))) q
        (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) (1 / 2)) = 1 / 2 ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ¬ AEStronglyMeasurable (fun u ↦ (1 : ℂ) *
            Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ))
              (vitaliSwitchFamily u x))
          (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
        ¬ Integrable (fun u ↦ (1 : ℂ) *
            Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ))
              (vitaliSwitchFamily u x))
          (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      ¬ Measurable (Function.uncurry vitaliSwitchFamily) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let f : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ))
  have hprob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_volume_restrict_Icc
  have hsec : ∀ u : ℝ, Measurable (vitaliSwitchFamily u) ∧
      MeasurePreserving (vitaliSwitchFamily u) μ₀ μ₀ := by
    intro u
    by_cases hu : u ∈ vitaliSubset
    · have hfun : vitaliSwitchFamily u = id := by ext x; simp [hu]
      rw [hfun]
      exact ⟨measurable_id, MeasurePreserving.id μ₀⟩
    · have hfun : vitaliSwitchFamily u = halfShift := by ext x; simp [hu]
      rw [hfun]
      exact ⟨measurable_halfShift, measurePreserving_halfShift_Icc⟩
  have hf_mem : MemLp f q μ₀ :=
    memLp_indicator_const q measurableSet_Icc.nullMeasurableSet 1
      (Or.inr (measure_ne_top μ₀ _))
  have hmeas_Ioo : μ₀ (Set.Ioo (0 : ℝ) (1 / 2)) = 1 / 2 := by
    have hsub : Set.Ioo (0 : ℝ) (1 / 2) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc, and_iff_left_iff_imp]
      intro ⟨hx0, hx1⟩
      exact ⟨hx0.le, hx1.le.trans (by norm_num)⟩
    rw [Measure.restrict_apply measurableSet_Ioo, hsub, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hfail : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ¬ AEStronglyMeasurable (fun u ↦ (1 : ℂ) * f (vitaliSwitchFamily u x)) μ₀ ∧
      ¬ Integrable (fun u ↦ (1 : ℂ) * f (vitaliSwitchFamily u x)) μ₀ := by
    intro x hx
    have hfun : (fun u ↦ (1 : ℂ) * f (vitaliSwitchFamily u x)) =
        Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ)) := by
      ext u
      have hxIcc : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2.le⟩
      have hhalf : halfShift x ∉ Set.Icc (0 : ℝ) (1 / 2) := by
        simp only [halfShift_apply, hx.2.le, ↓reduceIte]
        intro hmem
        linarith [hx.1, hmem.2]
      by_cases hu : u ∈ vitaliSubset
      · rw [vitaliSwitchFamily_apply_of_mem hu]
        dsimp only [f]
        rw [Set.indicator_of_mem hxIcc, mul_one, Set.indicator_of_mem hu]
      · rw [vitaliSwitchFamily_apply_of_notMem hu]
        dsimp only [f]
        rw [Set.indicator_of_notMem hhalf, mul_zero, Set.indicator_of_notMem hu]
    have hna : ¬ AEStronglyMeasurable (fun u ↦ (1 : ℂ) * f (vitaliSwitchFamily u x)) μ₀ := by
      rw [hfun]
      exact not_aestronglyMeasurable_indicator_vitaliSubset_Icc
    exact ⟨hna, fun hint ↦ hna hint.aestronglyMeasurable⟩
  have hnot_joint : ¬ Measurable (Function.uncurry vitaliSwitchFamily) := by
    intro hm
    have hx_mem : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num
    have hsec_meas : Measurable (fun u : ℝ ↦ vitaliSwitchFamily u (1 / 4)) :=
      hm.comp (measurable_id.prodMk measurable_const)
    have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
    have hcomp_meas : Measurable (fun u : ℝ ↦ (1 : ℂ) * f (vitaliSwitchFamily u (1 / 4))) :=
      measurable_const.mul (hf_meas.comp hsec_meas)
    exact (hfail (1 / 4) hx_mem).1 hcomp_meas.aestronglyMeasurable
  exact ⟨hprob, hsec, agreesWeaklyWith_vitaliSwitchFamily,
    hausdorffMixedNorm_one_eq_one_Icc hp hpq, hausdorffOneVarNorm_one_eq_one_Icc p,
    hf_mem, hmeas_Ioo, hfail, hnot_joint⟩

end VitaliJointMeasurabilityCounterexample

end Papers.arxiv_2506_14333
