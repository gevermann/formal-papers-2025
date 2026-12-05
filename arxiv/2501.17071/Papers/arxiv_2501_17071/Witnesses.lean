module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatriz Dias, Robert Koenig, "On the
   sampling complexity of coherent superpositions", arXiv:2501.17071,
   https://arxiv.org/abs/2501.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17071.GaussianExtent
public import Papers.arxiv_2501_17071.RadonNikodymPOVM

/-!
# Non-Degenerate Intended-Domain Witnesses

This module provides unconditional, non-degenerate intended-domain witnesses (all proved under
standard Lean axioms) jointly inhabiting the main definitions and theorems of the paper:

1. **Cat-state witness (`N = 1, χ = 2`, infinite-dimensional `L²(ℝ)`)**:
   a normalized superposition `|Ψ_cat⟩ = c₀ |ψ_{I, (1,0)}⟩ + c₁ |ψ_{I, (-1,0)}⟩` of two distinct,
   non-orthogonal coherent states (`ψ₀ ≠ ψ₁` and `⟪ψ₀, ψ₁⟫_ℂ ≠ 0`), jointly instantiating
   Lemma 3, Theorem 1, Corollary 1 (`δ = 1/4`), Lemma 5 (`ε = 1/4`), and Corollary 6
   (`ε = 1/4, δ = 1/4`) on `heterodynePOVM 1`.
2. **Appendix A Robinson witness**:
   non-trivial `2`-dimensional qubit POVM on `EuclideanSpace ℂ (Fin 2)` instantiating the sharp
   repaired Robinson equivalence `robinson_povm_radonNikodym_iff` (`main.tex:340-353`).
3. **Appendix B squeezing & homodyne witness**:
   non-trivial single-mode squeezed covariance matrix (`z = 2`) instantiating the normalized
   Gaussian measurement density (`integral = 1`), the Eq. (369) discrepancy (`integral = 2`),
   the Moore-Penrose limit Eq. (374), and the Eq. (379) singularity witness (`det = 0`).

## Main results

* `Papers.arxiv_2501_17071.catState_joint_witness`: non-degenerate `N = 1, χ = 2` coherent-state
  superposition jointly inhabiting Lemma 3, Theorem 1, Corollary 1, Lemma 5, and Corollary 6.
* `Papers.arxiv_2501_17071.robinson_qubit_witness`: non-trivial `ℂ²` witness for
  `robinson_povm_radonNikodym_iff`.
* `Papers.arxiv_2501_17071.appendixB_squeezed_witness`: non-trivial `N = 1` witness for
  Appendix B Eqs. (369), (374), and (379).
-/

public section

namespace Papers.arxiv_2501_17071

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped InnerProductSpace ENNReal Topology

section CatStateWitness

/-- Displacement vector `(1, 0)` on `1`-mode phase space `PhaseSpace 1`. -/
noncomputable def catDispPlus : PhaseSpace 1 :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)))

/-- Displacement vector `(-1, 0)` on `1`-mode phase space `PhaseSpace 1`. -/
noncomputable def catDispMinus : PhaseSpace 1 :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (0 : ℝ)))

/-- Pair of distinct displacements `{(1, 0), (-1, 0)}` for the cat-state witness. -/
noncomputable def catDisps : Fin 2 → PhaseSpace 1 :=
  ![catDispPlus, catDispMinus]

/-- Pair of vacuum covariance matrices for the `χ = 2` coherent-state cat witness. -/
def catCovs : Fin 2 → PureGaussianCovariance 1 :=
  fun _ ↦ PureGaussianCovariance.vacuum 1

/-- Unnormalized cat vector `|ψ_{I, (1,0)}⟩ + |ψ_{I, (-1,0)}⟩ ∈ L²(ℝ)`. -/
noncomputable def catStateUnnorm : BosonicSpace 1 :=
  gaussianPureState (catCovs 0) (catDisps 0) + gaussianPureState (catCovs 1) (catDisps 1)

lemma norm_catStateUnnorm_pos : 0 < ‖catStateUnnorm‖ := by
  have h0 := (inner_vacuum_gaussianPureState_pos (catCovs 0) (catDisps 0)).1
  have h1 := (inner_vacuum_gaussianPureState_pos (catCovs 1) (catDisps 1)).1
  have hre_pos : 0 < (⟪vacuumState 1, catStateUnnorm⟫_ℂ).re := by
    rw [catStateUnnorm, inner_add_right, Complex.add_re]
    linarith
  have hne : catStateUnnorm ≠ 0 := by
    intro hzero
    rw [hzero, inner_zero_right, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  exact norm_pos_iff.mpr hne

/-- Normalized equal-amplitude coefficients for the `χ = 2` cat state. -/
noncomputable def catCoeffs : Fin 2 → ℂ :=
  fun _ ↦ (((‖catStateUnnorm‖⁻¹ : ℝ) : ℂ))

/-- Normalized cat state `|Ψ_cat⟩ = c₀ |ψ₀⟩ + c₁ |ψ₁⟩ ∈ L²(ℝ)`. -/
noncomputable def catState : BosonicSpace 1 :=
  ∑ j : Fin 2, catCoeffs j • gaussianPureState (catCovs j) (catDisps j)

lemma norm_catState : ‖catState‖ = 1 := by
  have hsum : catState = (((‖catStateUnnorm‖⁻¹ : ℝ) : ℂ) • catStateUnnorm) := by
    simp [catState, catCoeffs, catStateUnnorm, Fin.sum_univ_two, smul_add]
  rw [hsum, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ norm_catStateUnnorm_pos.ne']

lemma norm_catState_sum :
    ‖∑ j : Fin 2, catCoeffs j • gaussianPureState (catCovs j) (catDisps j)‖ = 1 := by
  exact norm_catState

lemma catState_components_distinct_and_nonorthogonal :
    gaussianPureState (catCovs 0) (catDisps 0) ≠ gaussianPureState (catCovs 1) (catDisps 1) ∧
    ⟪gaussianPureState (catCovs 0) (catDisps 0),
      gaussianPureState (catCovs 1) (catDisps 1)⟫_ℂ ≠ 0 := by
  constructor
  · intro heq
    -- Compare heterodyne densities at `m = catDispPlus`: at `d₀` exponent is `0`, at `d₁` it is
    -- `-2`!
    have hd := congrArg (fun φ ↦ (heterodynePOVM 1).outcomeDensity φ catDispPlus) heq
    rw [heterodynePOVM_outcomeDensity_gaussianPureState,
      heterodynePOVM_outcomeDensity_gaussianPureState,
      TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def] at hd
    have hmat : (1 / 2 : ℝ) • ((catCovs 0).mat + 1) = 1 := by
      rw [catCovs, PureGaussianCovariance.vacuum_mat,
        ← two_smul ℝ (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ), smul_smul]
      norm_num
    have hmat1 : (1 / 2 : ℝ) • ((catCovs 1).mat + 1) = 1 := hmat
    have hinv1 : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_left_inv (Matrix.one_mul 1)
    rw [hmat, hmat1, Matrix.det_one, hinv1] at hd
    simp only [catDisps, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, map_zero, inner_zero_right, neg_zero, zero_div, Real.exp_zero, mul_one,
      Real.one_rpow] at hd
    have hpre_ne : (2 * Real.pi) ^ (-(Fintype.card (Fin 1 ⊕ Fin 1) : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _).ne'
    have hexp_eq : Real.exp
        (-⟪catDispPlus - catDispMinus,
          (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toEuclideanLin
            (catDispPlus - catDispMinus)⟫_ℝ / 2) = 1 :=
      mul_left_cancel₀ hpre_ne (hd.symm.trans (mul_one _).symm)
    have harg0 :
        -⟪catDispPlus - catDispMinus,
          (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toEuclideanLin
            (catDispPlus - catDispMinus)⟫_ℝ / 2 = 0 :=
      Real.exp_injective (hexp_eq.trans Real.exp_zero.symm)
    have hval : ⟪catDispPlus - catDispMinus,
        (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toEuclideanLin
          (catDispPlus - catDispMinus)⟫_ℝ = 4 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [catDispPlus, catDispMinus, dotProduct, Fintype.sum_sum_type]
      norm_num
    rw [hval] at harg0
    norm_num at harg0
  · exact inner_gaussianPureState_vacuum_ne_zero (catDisps 0) (catCovs 1) (catDisps 1)

/-- **Non-degenerate intended-domain joint witness (`N = 1, χ = 2`, infinite-dimensional `L²(ℝ)`)**:
the cat state `|Ψ_cat⟩` (superposition of two distinct non-orthogonal coherent states) jointly
satisfies all hypotheses and conclusions of Lemma 3, Theorem 1, Corollary 1 (`δ = 1/4`), Lemma 5
(`ε = 1/4`), and Corollary 6 (`ε = 1/4, δ = 1/4`). -/
theorem catState_joint_witness :
    let ψ : Fin 2 → BosonicSpace 1 := fun j ↦ gaussianPureState (catCovs j) (catDisps j)
    ψ 0 ≠ ψ 1 ∧
    ⟪ψ 0, ψ 1⟫_ℂ ≠ 0 ∧
    ‖catState‖ = 1 ∧
    gaussianExtent catState ≠ ∞ ∧
    (∀ m : PhaseSpace 1,
      (heterodynePOVM 1).outcomeDensity catState m /
        mixtureDensity (heterodynePOVM 1) catCoeffs ψ m ≤
        (2 : ℝ) * coeffNormSq catCoeffs) ∧
    (let n := gaussianSuperpositionTrials 2 catCoeffs (1 / 4)
     let P := superpositionAlgorithmMeasure (heterodynePOVM 1)
       (fun j ↦ norm_gaussianPureState (catCovs j) (catDisps j)) norm_catState_sum n
     P {ω | superpositionAlgorithmOutput ω = none} ≤ ENNReal.ofReal (1 / 4)) ∧
    (let χ' := Nat.ceil (3 * (gaussianExtent catState).toReal / (1 / 4 : ℝ) ^ 2)
     ∃ (c' : Fin χ' → ℂ) (Γ' : Fin χ' → PureGaussianCovariance 1) (d' : Fin χ' → PhaseSpace 1)
       (hsp : IsEpsSparsification catState (1 / 4) c' Γ' d'),
       have : IsProbabilityMeasure ((heterodynePOVM 1).toPOVM.outcomeMeasure catState) :=
         (heterodynePOVM 1).toPOVM.outcomeMeasure_isProbabilityMeasure norm_catState
       have : IsProbabilityMeasure
           ((heterodynePOVM 1).toPOVM.outcomeMeasure
             (∑ j : Fin χ', c' j • gaussianPureState (Γ' j) (d' j))) :=
         (heterodynePOVM 1).toPOVM.outcomeMeasure_isProbabilityMeasure hsp.norm_eq_one
       measureL1Dist
         ((heterodynePOVM 1).toPOVM.outcomeMeasure
           (∑ j : Fin χ', c' j • gaussianPureState (Γ' j) (d' j)))
         ((heterodynePOVM 1).toPOVM.outcomeMeasure catState) ≤
           ENNReal.ofReal (8 * (1 / 4 : ℝ))) := by
  intro ψ
  have hfin : gaussianExtent catState ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (gaussianExtent_le_of_eq catCoeffs catCovs catDisps rfl)
  obtain ⟨hdist, hnonorth⟩ := catState_components_distinct_and_nonorthogonal
  obtain ⟨_, hfail1, _, _⟩ :=
    corollary_1_gaussian_superposition_sampling catCoeffs catCovs catDisps norm_catState_sum
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  obtain ⟨c', Γ', d', hsp⟩ :=
    exists_isEpsSparsification norm_catState hfin
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hcor6 := corollary_6_gaussian_extent_sampling norm_catState
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) hsp
  refine ⟨hdist, hnonorth, norm_catState, hfin, ?_, hfail1, c', Γ', d', hsp, hcor6.2.2.1⟩
  intro m
  simpa [catState, ψ] using
    outcomeDensity_div_mixtureDensity_le (heterodynePOVM 1)
      (fun j ↦ norm_gaussianPureState (catCovs j) (catDisps j)) norm_catState_sum m

end CatStateWitness

section AppendixWitnesses

/-- Non-trivial qubit witness (`H = ℂ²`, `Ω = Fin 2`, counting measure) instantiating the sharp
repaired Robinson Theorem 3.3.2 (`robinson_povm_radonNikodym_iff`, `main.tex:340-353`). -/
theorem robinson_qubit_witness :
    ∃ (M : POVM (EuclideanSpace ℂ (Fin 2)) (Fin 2)),
      M.effect {0} ≠ 0 ∧ M.effect {1} ≠ 0 ∧
      ∃ Q : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        (∀ ψ φ, Measurable fun x ↦ ⟪ψ, Q x φ⟫_ℂ) ∧
        (∀ᵐ x ∂(Measure.count : Measure (Fin 2)), (Q x).IsPositive ∧ Q x ≤ 1) ∧
        (∀ X : Set (Fin 2), MeasurableSet X → ∀ ψ φ,
          IntegrableOn (fun x ↦ ⟪ψ, Q x φ⟫_ℂ) X Measure.count ∧
          ⟪ψ, M.effect X φ⟫_ℂ = ∫ x in X, ⟪ψ, Q x φ⟫_ℂ ∂Measure.count) := by
  classical
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun i ↦ (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace.single i 1)).smulRight (EuclideanSpace.single i 1)
  have hP_apply : ∀ (i : Fin 2) (v : EuclideanSpace ℂ (Fin 2)),
      P i v = ⟪EuclideanSpace.single i (1 : ℂ), v⟫_ℂ • EuclideanSpace.single i (1 : ℂ) := by
    intro i v; rfl
  have hP_pos : ∀ i : Fin 2, (P i).IsPositive := by
    intro i
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪P i x, y⟫_ℂ = ⟪x, P i y⟫_ℂ
      rw [hP_apply, hP_apply, inner_smul_left, inner_smul_right,
        inner_conj_symm x (EuclideanSpace.single i (1 : ℂ))]
      ring
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      change 0 ≤ (⟪P i x, x⟫_ℂ).re
      rw [hP_apply, inner_smul_left, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
  have hP_sum : ∑ i : Fin 2, P i = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    ext k
    simp only [Fin.sum_univ_two, add_apply, hP_apply, one_apply_eq_self,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left,
      EuclideanSpace.single]
    fin_cases k <;> simp
  let M : POVM (EuclideanSpace ℂ (Fin 2)) (Fin 2) :=
    { effect := fun X ↦ ∑ i : Fin 2, if i ∈ X then P i else 0
      effect_isPositive := fun X _ ↦ ContinuousLinearMap.isPositive_sum _ fun i _ ↦ by
        split_ifs
        · exact hP_pos i
        · exact ContinuousLinearMap.isPositive_zero
      effect_empty := by simp
      effect_univ := by simpa using hP_sum
      effect_iUnion := fun f _ hdisj ψ φ ↦ by
        have hterm : ∀ i : Fin 2,
            HasSum (fun n : ℕ ↦ ⟪ψ, (if i ∈ f n then P i else 0) φ⟫_ℂ)
              ⟪ψ, (if i ∈ ⋃ n, f n then P i else 0) φ⟫_ℂ := by
          intro i
          by_cases hex : ∃ n, i ∈ f n
          · obtain ⟨n, hn⟩ := hex
            have hmem : i ∈ ⋃ m, f m := Set.mem_iUnion.mpr ⟨n, hn⟩
            simp only [hmem, ↓reduceIte]
            have hs := hasSum_single n
              (f := fun m ↦ ⟪ψ, (if i ∈ f m then P i else 0) φ⟫_ℂ) fun m hm ↦ by
              have hnot : i ∉ f m := fun h ↦ Set.disjoint_left.mp (hdisj hm) h hn
              simp [hnot]
            simpa [hn] using hs
          · have hnot : i ∉ ⋃ m, f m := by simpa [Set.mem_iUnion] using hex
            simp only [hnot, ↓reduceIte, zero_apply, inner_zero_right]
            have hall : ∀ m, ⟪ψ, (if i ∈ f m then P i else 0) φ⟫_ℂ = 0 := fun m ↦ by
              have hm : i ∉ f m := fun h ↦ hex ⟨m, h⟩
              simp [hm]
            simpa only [hall] using (hasSum_zero (α := ℂ))
        simpa only [FunLike.coe_sum, Finset.sum_apply, inner_sum] using
          hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i }
  have hM0 : M.effect {0} ≠ 0 := by
    intro h0
    have h := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] _ ↦ (T e0) 0) h0
    simp [M, hP_apply, e0, EuclideanSpace.single] at h
  have hM1 : M.effect {1} ≠ 0 := by
    intro h0
    have h := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] _ ↦ (T e1) 1) h0
    simp [M, hP_apply, e1, EuclideanSpace.single] at h
  have hdom : ∀ X : Set (Fin 2), MeasurableSet X →
      ENNReal.ofReal ‖M.effect X‖ ≤ (Measure.count : Measure (Fin 2)) X := by
    intro X hX
    by_cases hne : X.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have h1 : (1 : ℝ≥0∞) ≤ (Measure.count : Measure (Fin 2)) X := by
        calc (1 : ℝ≥0∞) = Measure.count ({x} : Set (Fin 2)) := by simp
          _ ≤ Measure.count X := measure_mono (Set.singleton_subset_iff.mpr hx)
      calc ENNReal.ofReal ‖M.effect X‖ ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal (M.norm_effect_le_one hX)
        _ = 1 := ENNReal.ofReal_one
        _ ≤ Measure.count X := h1
    · have hX0 : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hX0
      simp [M.effect_empty]
  exact ⟨M, hM0, hM1, (robinson_povm_radonNikodym_iff M).mp hdom⟩

/-- Non-trivial single-mode squeezed witness (`N = 1`, `z = 2`) instantiating Appendix B:
normalized Gaussian measurement PDF (`integral = 1`), Eq. (369) discrepancy (`integral = 2 ≠ 1`),
exact Moore-Penrose limit Eq. (374), and Eq. (379) singularity (`det = 0`). -/
theorem appendixB_squeezed_witness :
    let Γ := (PureGaussianCovariance.squeezed (fun _ : Fin 1 ↦ (2 : ℝ)) (fun _ ↦ two_pos)).mat
    let S := squeezingMatrix (fun _ : Fin 1 ↦ (1 : ℝ))
    (∫ m : PhaseSpace 1, gaussianMeasurementPDF Γ S 0 m = 1) ∧
    (∫ m : PhaseSpace 1, eq369UnnormalizedPDF Γ S 0 m = 2) ∧
    Tendsto (fun z : Fin 1 → ℝ ↦ (Γ + squeezingMatrix z * (squeezingMatrix z)ᵀ)⁻¹)
      (𝓝[Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioi (0 : ℝ)] 0)
      (𝓝 (Matrix.fromBlocks Γ.toBlocks₁₁⁻¹ 0 0 0)) ∧
    ((1 / 2 : ℝ) • (homodyneProj 1 * Γ * homodyneProj 1)).det = 0 ∧
    (∫ x : EuclideanSpace ℝ (Fin 1), homodyneMeasurementPDF Γ 0 x = 1) := by
  intro Γ S
  have hΓ_pos : Γ.PosDef :=
    (PureGaussianCovariance.squeezed (fun _ : Fin 1 ↦ (2 : ℝ)) (fun _ ↦ two_pos)).posDef
  have hSST : S * Sᵀ = 1 := by
    rw [squeezingMatrix_mul_transpose]
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.diagonal, Matrix.one_apply]
  have hpos : (Γ + S * Sᵀ).PosDef := by
    rw [hSST]; exact hΓ_pos.add Matrix.PosDef.one
  exact ⟨integral_gaussianMeasurementPDF_eq_one hpos 0,
    by simpa using eq369_integral_eq_two_pow hpos 0,
    homodyne_squeezing_limit_eq_moorePenrose hΓ_pos,
    eq379_det_eq_zero one_pos Γ,
    integral_homodyneMeasurementPDF_eq_one hΓ_pos 0⟩

end AppendixWitnesses

end Papers.arxiv_2501_17071
