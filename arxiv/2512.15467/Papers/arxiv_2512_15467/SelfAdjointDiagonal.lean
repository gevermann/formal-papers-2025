module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15467.DiagonalEngine
public import Papers.arxiv_2512_15467.SelfAdjointCompression

/-!
# Continuous Orthonormal Diagonals of Self-Adjoint Operator Functions

Self-adjoint unit-vector quadratic-form perturbation results and continuous orthonormal-basis
diagonalization for self-adjoint operator-valued functions on `[0, 1]` from Vladimir Müller and
Yuri Tomilov, *On regularity of compressions and diagonals of operator functions*
(`arXiv:2512.15467`, `continuous_parameter22.tex`), formalized on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.15467».selfAdjoint_approx_unit_diagonal_perturbation`: self-adjoint analogue
  of rank-one approximate unit-vector quadratic-form refinement inside
  `Submodule.span ℂ {v t} ⊔ M`.
- `Papers.«arxiv-2512.15467».selfAdjoint_exact_unit_diagonal_perturbation`: self-adjoint analogue
  of exact continuous unit-vector quadratic-form realization within `12 * √(ε / θ)` inside
  `Submodule.span ℂ {v t} ⊔ M`.
- `Papers.«arxiv-2512.15467».selfAdjoint_orthonormal_diagonal_of_margin`,
  `Papers.«arxiv-2512.15467».selfAdjoint_orthonormal_diagonal`: continuous orthonormal-basis
  diagonalization for continuous self-adjoint operator families `A : C([0, 1], H →L[ℂ] H)` with
  real targets `d_n(t) ∈ [a, b] ⊆ interior (convexHull ℝ (realEssentialSpectrum (A t)))`,
  preserving equicontinuity.
- `Papers.«arxiv-2512.15467».selfAdjoint_orthonormal_diagonal_altSignOp_witness`: intended-domain
  non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2` via `ContinuousLinearMap.altSignOp`.

## Source correspondence

- `continuous_parameter22.tex`:
  - Section 7 (`\label{self}`, `\label{diagonalself}`, `lines 2128–2146`):
    `selfAdjoint_approx_unit_diagonal_perturbation`,
    `selfAdjoint_exact_unit_diagonal_perturbation`,
    `selfAdjoint_orthonormal_diagonal_of_margin`, `selfAdjoint_orthonormal_diagonal`.

## Formalization notes

None.
-/

public section

open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2512_15467

section SpectralIntervalAndLocalBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma not_finiteDimensional_of_mem_interior_realEssSpec {T : H →L[ℂ] H} {r : ℝ}
    (hr : r ∈ interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum T))) :
    ¬ FiniteDimensional ℂ H := by
  intro hfin
  have hemp : ContinuousLinearMap.realEssentialSpectrum T = ∅ := by
    ext x
    rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
      ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional]
    simp
  rw [hemp, convexHull_empty, interior_empty] at hr
  exact Set.notMem_empty r hr

private lemma isSelfAdjoint_compression_clm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (V : F →L[ℂ] E) : IsSelfAdjoint (T.compression V) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_compression, ← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]

private lemma im_inner_eq_zero_of_isSelfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x : H) :
    (⟪x, T x⟫_ℂ).im = 0 := by
  have hc : conj ⟪x, T x⟫_ℂ = ⟪x, T x⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq]
  have him := congrArg Complex.im hc
  rw [Complex.conj_im] at him
  linarith

private lemma spectrum_ofReal_smul_one_subset {B : Type*} [Ring B] [Algebra ℝ B] [Algebra ℂ B]
    [IsScalarTower ℝ ℂ B] (c : ℝ) : spectrum ℝ ((c : ℂ) • (1 : B)) ⊆ Set.Icc c c := by
  intro r hr
  suffices r = c by simp [this]
  by_contra hne
  have hd : ((r - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [spectrum.mem_iff] at hr
  refine hr (isUnit_iff_exists.mpr ⟨(((r - c : ℝ) : ℂ)⁻¹) • (1 : B), ?_, ?_⟩)
  · rw [IsScalarTower.algebraMap_apply ℝ ℂ B, Algebra.algebraMap_eq_smul_one]
    change ((r : ℂ) • (1 : B) - (c : ℂ) • (1 : B)) * (((r - c : ℝ) : ℂ)⁻¹ • (1 : B)) = 1
    rw [← sub_smul, ← Complex.ofReal_sub, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hd,
      one_smul]
  · rw [IsScalarTower.algebraMap_apply ℝ ℂ B, Algebra.algebraMap_eq_smul_one]
    change (((r - c : ℝ) : ℂ)⁻¹ • (1 : B)) * ((r : ℂ) • (1 : B) - (c : ℂ) • (1 : B)) = 1
    rw [← sub_smul, ← Complex.ofReal_sub, smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hd,
      one_smul]

private lemma isSelfAdjoint_ofReal_smul_one_ℂ (c : ℝ) :
    IsSelfAdjoint ((c : ℂ) • (1 : ℂ →L[ℂ] ℂ)) := by
  rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]

private lemma essentialInf_sub_le (hinf : ¬ FiniteDimensional ℂ H) {S T : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    ContinuousLinearMap.essentialInf T - ContinuousLinearMap.essentialInf S ≤ ‖S - T‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hS_le : ContinuousLinearMap.essentialInf S ≤ ContinuousLinearMap.essentialSup S :=
    (ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf hinf hS).2
      (ContinuousLinearMap.isGreatest_realEssentialSpectrum_essentialSup hinf hS).1
  have hmemS : ((ContinuousLinearMap.essentialInf S : ℝ) : ℂ) ∈ S.essentialNumericalRange := by
    rw [hS.essentialNumericalRange_eq_Icc hinf]
    exact ⟨ContinuousLinearMap.essentialInf S, ⟨le_rfl, hS_le⟩, rfl⟩
  have hhaus : Metric.hausdorffDist S.essentialNumericalRange T.essentialNumericalRange <
      ‖S - T‖ + ε :=
    (ContinuousLinearMap.hausdorffDist_essentialNumericalRange_le S T).trans_lt
      (lt_add_of_pos_right _ hε)
  have hEDist : Metric.hausdorffEDist S.essentialNumericalRange T.essentialNumericalRange ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (ContinuousLinearMap.essentialNumericalRange_nonempty hinf S)
      (ContinuousLinearMap.essentialNumericalRange_nonempty hinf T)
      S.isBounded_essentialNumericalRange T.isBounded_essentialNumericalRange
  obtain ⟨w, hwT, hdist⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hmemS hhaus hEDist
  rw [hT.essentialNumericalRange_eq_Icc hinf] at hwT
  obtain ⟨r, ⟨hr_lo, _⟩, rfl⟩ := hwT
  have hdiff : |ContinuousLinearMap.essentialInf S - r| < ‖S - T‖ + ε := by
    simpa [Complex.dist_eq, ← Complex.ofReal_sub] using hdist
  linarith [(abs_lt.mp hdiff).1]

private lemma abs_essentialInf_sub_le (hinf : ¬ FiniteDimensional ℂ H) {S T : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    |ContinuousLinearMap.essentialInf S - ContinuousLinearMap.essentialInf T| ≤ ‖S - T‖ :=
  abs_sub_le_iff.mpr ⟨by simpa [norm_sub_rev] using essentialInf_sub_le hinf hT hS,
    essentialInf_sub_le hinf hS hT⟩

private lemma essentialSup_sub_le (hinf : ¬ FiniteDimensional ℂ H) {S T : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    ContinuousLinearMap.essentialSup S - ContinuousLinearMap.essentialSup T ≤ ‖S - T‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hS_le : ContinuousLinearMap.essentialInf S ≤ ContinuousLinearMap.essentialSup S :=
    (ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf hinf hS).2
      (ContinuousLinearMap.isGreatest_realEssentialSpectrum_essentialSup hinf hS).1
  have hmemS : ((ContinuousLinearMap.essentialSup S : ℝ) : ℂ) ∈ S.essentialNumericalRange := by
    rw [hS.essentialNumericalRange_eq_Icc hinf]
    exact ⟨ContinuousLinearMap.essentialSup S, ⟨hS_le, le_rfl⟩, rfl⟩
  have hhaus : Metric.hausdorffDist S.essentialNumericalRange T.essentialNumericalRange <
      ‖S - T‖ + ε :=
    (ContinuousLinearMap.hausdorffDist_essentialNumericalRange_le S T).trans_lt
      (lt_add_of_pos_right _ hε)
  have hEDist : Metric.hausdorffEDist S.essentialNumericalRange T.essentialNumericalRange ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (ContinuousLinearMap.essentialNumericalRange_nonempty hinf S)
      (ContinuousLinearMap.essentialNumericalRange_nonempty hinf T)
      S.isBounded_essentialNumericalRange T.isBounded_essentialNumericalRange
  obtain ⟨w, hwT, hdist⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hmemS hhaus hEDist
  rw [hT.essentialNumericalRange_eq_Icc hinf] at hwT
  obtain ⟨r, ⟨_, hr_hi⟩, rfl⟩ := hwT
  have hdiff : |ContinuousLinearMap.essentialSup S - r| < ‖S - T‖ + ε := by
    simpa [Complex.dist_eq, ← Complex.ofReal_sub] using hdist
  linarith [(abs_lt.mp hdiff).2]

private lemma abs_essentialSup_sub_le (hinf : ¬ FiniteDimensional ℂ H) {S T : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    |ContinuousLinearMap.essentialSup S - ContinuousLinearMap.essentialSup T| ≤ ‖S - T‖ :=
  abs_sub_le_iff.mpr ⟨essentialSup_sub_le hinf hS hT,
    by simpa [norm_sub_rev] using essentialSup_sub_le hinf hT hS⟩

private lemma exists_margin_Icc_subset_interior_convexHull
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (hA : ∀ t, IsSelfAdjoint (A t))
    {a b : ℝ} (hab : a ≤ b)
    (hIcc : ∀ t, Set.Icc a b ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)))) :
    ∃ θ > 0, ∀ t, Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))) := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hinf : ¬ FiniteDimensional ℂ H :=
    not_finiteDimensional_of_mem_interior_realEssSpec (hIcc t₀ ⟨le_rfl, hab⟩)
  have hcont_inf : Continuous (fun t ↦ ContinuousLinearMap.essentialInf (A t)) := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := Metric.continuousAt_iff.mp A.continuous.continuousAt ε hε
    refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_essentialInf_sub_le hinf (hA t) (hA s)).trans_lt
      (by simpa [dist_eq_norm] using hstep ht)
  have hcont_sup : Continuous (fun t ↦ ContinuousLinearMap.essentialSup (A t)) := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := Metric.continuousAt_iff.mp A.continuous.continuousAt ε hε
    refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_essentialSup_sub_le hinf (hA t) (hA s)).trans_lt
      (by simpa [dist_eq_norm] using hstep ht)
  let φ : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦
    min (a - ContinuousLinearMap.essentialInf (A t))
      (ContinuousLinearMap.essentialSup (A t) - b)
  have hφ_cont : Continuous φ :=
    (continuous_const.sub hcont_inf).min (hcont_sup.sub continuous_const)
  have hφ_pos : ∀ t, 0 < φ t := fun t ↦ by
    have ha_in : a ∈ Set.Ioo (ContinuousLinearMap.essentialInf (A t))
        (ContinuousLinearMap.essentialSup (A t)) := by
      rw [← (hA t).interior_convexHull_realEssentialSpectrum_eq_Ioo hinf]
      exact hIcc t ⟨le_rfl, hab⟩
    have hb_in : b ∈ Set.Ioo (ContinuousLinearMap.essentialInf (A t))
        (ContinuousLinearMap.essentialSup (A t)) := by
      rw [← (hA t).interior_convexHull_realEssentialSpectrum_eq_Ioo hinf]
      exact hIcc t ⟨hab, le_rfl⟩
    exact lt_min (sub_pos.mpr ha_in.1) (sub_pos.mpr hb_in.2)
  obtain ⟨t_min, -, ht_min⟩ :=
    isCompact_univ.exists_isMinOn ⟨t₀, Set.mem_univ t₀⟩ hφ_cont.continuousOn
  refine ⟨φ t_min / 2, half_pos (hφ_pos t_min), fun t r hr ↦ ?_⟩
  have hle : φ t_min ≤ φ t := ht_min (Set.mem_univ t)
  rw [(hA t).interior_convexHull_realEssentialSpectrum_eq_Ioo hinf]
  have hlo : φ t_min ≤ a - ContinuousLinearMap.essentialInf (A t) := hle.trans (min_le_left _ _)
  have hhi : φ t_min ≤ ContinuousLinearMap.essentialSup (A t) - b := hle.trans (min_le_right _ _)
  exact ⟨by linarith [hr.1, hφ_pos t_min], by linarith [hr.2, hφ_pos t_min]⟩

private lemma realize_approx_1d_selfAdjoint
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (hA : ∀ t, IsSelfAdjoint (A t))
    (d : C(Set.Icc (0 : ℝ) 1, ℝ)) {a b θ : ℝ} (hab : a ≤ b) (hθ : 0 < θ)
    (hd : ∀ t, d t ∈ Set.Icc a b)
    (hIcc : ∀ t, Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hSM : ∀ t,
      have : CompleteSpace M := hM.completeSpace_coe
      interior (convexHull ℝ
        (ContinuousLinearMap.realEssentialSpectrum ((A t).compression M.subtypeL))) =
        interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)))) :
    ∀ (N : Submodule ℂ M), IsClosed (N : Set M) → FiniteDimensional ℂ (M ⧸ N) →
      ∀ (d' : C(Set.Icc (0 : ℝ) 1, ℂ)),
        (∀ t, ‖d' t - (d t : ℂ)‖ < θ) →
        (∀ t, (∀ x : H, (⟪x, A t x⟫_ℂ).im = 0) → ((d t : ℂ)).im = 0 → (d' t).im = 0) →
        ∀ η > 0, ∃ r : C(Set.Icc (0 : ℝ) 1, M),
          (∀ t, r t ∈ N) ∧ (∀ t, ‖r t‖ = 1) ∧
          (∀ t, ‖⟪(r t : H), A t (r t : H)⟫_ℂ - d' t‖ ≤ η) := by
  have : CompleteSpace M := hM.completeSpace_coe
  intro N hN _ d' hd'_lt hd'_im η hη
  have hd'_real (t) : (d' t).im = 0 :=
    hd'_im t (im_inner_eq_zero_of_isSelfAdjoint (hA t)) (Complex.ofReal_im (d t))
  have hd'_eq (t) : ((d' t).re : ℂ) = d' t := Complex.ext rfl (by simp [hd'_real t])
  let A_M : C(Set.Icc (0 : ℝ) 1, M →L[ℂ] M) :=
    ⟨fun t ↦ (A t).compression M.subtypeL, by
      simp_rw [ContinuousLinearMap.compression_def]
      exact continuous_const.clm_comp (A.continuous.clm_comp continuous_const)⟩
  have hAM_sa (t) : IsSelfAdjoint (A_M t) := isSelfAdjoint_compression_clm (hA t) M.subtypeL
  have hAM_Icc (t) : Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A_M t))) := by
    change Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ
        (ContinuousLinearMap.realEssentialSpectrum ((A t).compression M.subtypeL)))
    rw [hSM t]
    exact hIcc t
  let D' : C(Set.Icc (0 : ℝ) 1, ℂ →L[ℂ] ℂ) :=
    ⟨fun t ↦ ((d' t).re : ℂ) • (1 : ℂ →L[ℂ] ℂ),
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp d'.continuous)).smul
        continuous_const⟩
  have hD'_sa (t) : IsSelfAdjoint (D' t) := isSelfAdjoint_ofReal_smul_one_ℂ (d' t).re
  have hD'_spec (t) : spectrum ℝ (D' t) ⊆ Set.Icc (a - θ) (b + θ) := by
    intro x hx
    have hx_eq : x = (d' t).re := by
      simpa using spectrum_ofReal_smul_one_subset (B := ℂ →L[ℂ] ℂ) (d' t).re hx
    have hnorm : |(d' t).re - d t| < θ := by
      have h := (Complex.abs_re_le_norm (d' t - (d t : ℂ))).trans_lt (hd'_lt t)
      simpa [Complex.sub_re] using h
    subst hx_eq
    exact ⟨by linarith [(abs_lt.mp hnorm).1, (hd t).1],
      by linarith [(abs_lt.mp hnorm).2, (hd t).2]⟩
  obtain ⟨V, hV_iso, -, hV_span, hV_err, -⟩ :=
    selfAdjoint_approx_finiteDim_compression_lip hAM_sa (show a - θ < b + θ by linarith)
      hAM_Icc D' hD'_sa hD'_spec N hN hη
  let r : C(Set.Icc (0 : ℝ) 1, M) :=
    ⟨fun t ↦ V t (1 : ℂ), (ContinuousLinearMap.apply ℂ M (1 : ℂ)).continuous.comp V.continuous⟩
  refine ⟨r, fun t ↦ hV_span (apply_mem_closedSpanOpRange V t (1 : ℂ)), fun t ↦ ?_, fun t ↦ ?_⟩
  · change ‖V t (1 : ℂ)‖ = 1
    rw [(hV_iso t).norm_map_of_map_zero (map_zero _), norm_one]
  · have hpair : ⟪(1 : ℂ), ((A_M t).compression (V t) - D' t) (1 : ℂ)⟫_ℂ =
        ⟪(r t : H), A t (r t : H)⟫_ℂ - d' t := by
      rw [sub_apply, inner_sub_right, (A_M t).inner_compression_apply]
      dsimp only [A_M, ContinuousMap.coe_mk]
      rw [(A t).inner_compression_apply]
      change ⟪(r t : H), A t (r t : H)⟫_ℂ -
        ⟪(1 : ℂ), ((d' t).re : ℂ) • (1 : ℂ)⟫_ℂ = ⟪(r t : H), A t (r t : H)⟫_ℂ - d' t
      rw [inner_smul_right, RCLike.inner_apply, map_one, one_mul, mul_one, hd'_eq t]
    rw [← hpair]
    have hb1 := norm_inner_le_norm (𝕜 := ℂ) (1 : ℂ) (((A_M t).compression (V t) - D' t) (1 : ℂ))
    have hb2 := ((A_M t).compression (V t) - D' t).le_opNorm (1 : ℂ)
    rw [norm_one, one_mul] at hb1
    rw [norm_one, mul_one] at hb2
    exact hb1.trans (hb2.trans (hV_err t))

private lemma realize_exact_1d_selfAdjoint
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (hA : ∀ t, IsSelfAdjoint (A t))
    (d : C(Set.Icc (0 : ℝ) 1, ℝ)) {a b θ : ℝ} (hab : a ≤ b) (hθ : 0 < θ)
    (hd : ∀ t, d t ∈ Set.Icc a b)
    (hIcc : ∀ t, Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hSM : ∀ t,
      have : CompleteSpace M := hM.completeSpace_coe
      interior (convexHull ℝ
        (ContinuousLinearMap.realEssentialSpectrum ((A t).compression M.subtypeL))) =
        interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    {δ_d : ℝ → ℝ} (hδ_d : HasModulusOfContinuity (fun t ↦ (d t : ℂ)) δ_d) :
    ∀ (N : Submodule ℂ M), IsClosed (N : Set M) → FiniteDimensional ℂ (M ⧸ N) →
      ∃ u : C(Set.Icc (0 : ℝ) 1, M),
        (∀ t, u t ∈ N) ∧ (∀ t, ‖u t‖ = 1) ∧
        (∀ t, ⟪(u t : H), A t (u t : H)⟫_ℂ = (d t : ℂ)) ∧
        HasModulusOfContinuity (fun t ↦ (u t : H)) (saT5Modulus θ A.modulusOfContinuity δ_d) := by
  have : CompleteSpace M := hM.completeSpace_coe
  intro N hN _
  let A_M : C(Set.Icc (0 : ℝ) 1, M →L[ℂ] M) :=
    ⟨fun t ↦ (A t).compression M.subtypeL, by
      simp_rw [ContinuousLinearMap.compression_def]
      exact continuous_const.clm_comp (A.continuous.clm_comp continuous_const)⟩
  have hAM_sa (t) : IsSelfAdjoint (A_M t) := isSelfAdjoint_compression_clm (hA t) M.subtypeL
  have hAM_Icc (t) : Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A_M t))) := by
    change Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ
        (ContinuousLinearMap.realEssentialSpectrum ((A t).compression M.subtypeL)))
    rw [hSM t]
    exact hIcc t
  have hAM_mod : HasModulusOfContinuity A_M A.modulusOfContinuity := by
    have hδA := hasModulusOfContinuity_modulusOfContinuity A
    refine ⟨hδA.1, fun t s ↦ ?_⟩
    rw [dist_eq_norm, show A_M t - A_M s = (A t - A s).compression M.subtypeL by
      ext m; simp [A_M, ContinuousLinearMap.compression_def]]
    exact (opNorm_compression_le_of_isometry (A t - A s) M.subtypeₗᵢ.isometry).trans
      (by rw [← dist_eq_norm]; exact hδA.dist_le t s)
  let D : C(Set.Icc (0 : ℝ) 1, ℂ →L[ℂ] ℂ) :=
    ⟨fun t ↦ (d t : ℂ) • (1 : ℂ →L[ℂ] ℂ),
      (Complex.continuous_ofReal.comp d.continuous).smul continuous_const⟩
  have hD_sa (t) : IsSelfAdjoint (D t) := isSelfAdjoint_ofReal_smul_one_ℂ (d t)
  have hD_spec (t) : spectrum ℝ (D t) ⊆ Set.Icc a b := fun x hx ↦ by
    have hx_eq : x = d t := by
      simpa using spectrum_ofReal_smul_one_subset (B := ℂ →L[ℂ] ℂ) (d t) hx
    subst hx_eq
    exact hd t
  have h1_le : ‖(1 : ℂ →L[ℂ] ℂ)‖ ≤ 1 :=
    (1 : ℂ →L[ℂ] ℂ).opNorm_le_bound zero_le_one fun z ↦ by simp
  have hD_mod : HasModulusOfContinuity D δ_d := by
    refine ⟨hδ_d.1, fun t s ↦ ?_⟩
    rw [dist_eq_norm, show D t - D s = ((d t : ℂ) - (d s : ℂ)) • (1 : ℂ →L[ℂ] ℂ) by
      exact ContinuousLinearMap.ext fun z ↦ by simp [D, sub_smul]]
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h1_le).trans
      (by rw [← dist_eq_norm]; exact hδ_d.dist_le t s)
  obtain ⟨V, hV_iso, hV_span, hV_mod, hV_comp⟩ :=
    selfAdjoint_finiteDim_continuous_compression_of_modulus hAM_sa hab hθ hAM_Icc D hD_sa hD_spec
      hAM_mod hD_mod N hN
  let u : C(Set.Icc (0 : ℝ) 1, M) :=
    ⟨fun t ↦ V t (1 : ℂ), (ContinuousLinearMap.apply ℂ M (1 : ℂ)).continuous.comp V.continuous⟩
  refine ⟨u, fun t ↦ hV_span (apply_mem_closedSpanOpRange V t (1 : ℂ)), fun t ↦ ?_, fun t ↦ ?_,
    ⟨hV_mod.1, fun t s ↦ ?_⟩⟩
  · change ‖V t (1 : ℂ)‖ = 1
    rw [(hV_iso t).norm_map_of_map_zero (map_zero _), norm_one]
  · have hpair : ⟪(1 : ℂ), (A_M t).compression (V t) (1 : ℂ)⟫_ℂ =
        ⟪(1 : ℂ), D t (1 : ℂ)⟫_ℂ := by rw [hV_comp t]
    rw [(A_M t).inner_compression_apply] at hpair
    dsimp only [A_M, ContinuousMap.coe_mk] at hpair
    rw [(A t).inner_compression_apply] at hpair
    change ⟪(u t : H), A t (u t : H)⟫_ℂ = ⟪(1 : ℂ), (d t : ℂ) • (1 : ℂ)⟫_ℂ at hpair
    rw [inner_smul_right, RCLike.inner_apply, map_one, one_mul, mul_one] at hpair
    exact hpair
  · rw [dist_eq_norm]
    change ‖(V t (1 : ℂ) : H) - (V s (1 : ℂ) : H)‖ ≤ _
    rw [← Submodule.coe_sub, Submodule.norm_coe, ← sub_apply]
    exact ((V t - V s).le_opNorm (1 : ℂ)).trans
      (by rw [norm_one, mul_one, ← dist_eq_norm]; exact hV_mod.dist_le t s)

end SpectralIntervalAndLocalBridges

/-! ### Self-Adjoint Unit-Vector Perturbations and Continuous Diagonalization -/

section SelfAdjointDiagonalTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Self-adjoint approximate unit-vector quadratic-form perturbation inside
`Submodule.span ℂ {v t} ⊔ M` when compressing `A(t)` to `M` preserves
`interior (convexHull ℝ (realEssentialSpectrum (A t)))`. -/
theorem selfAdjoint_approx_unit_diagonal_perturbation
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (hA : ∀ t, IsSelfAdjoint (A t))
    (d : C(Set.Icc (0 : ℝ) 1, ℝ)) {a b θ : ℝ} (hab : a ≤ b)
    (hd : ∀ t, d t ∈ Set.Icc a b)
    (hIcc : ∀ t, Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    {ε : ℝ} (hε : 0 < ε) (hεθ : ε < θ)
    (v : C(Set.Icc (0 : ℝ) 1, H)) (hv_unit : ∀ t, ‖v t‖ = 1)
    (hv_err : ∀ t, ‖⟪v t, A t (v t)⟫_ℂ - (d t : ℂ)‖ ≤ ε)
    {ε' : ℝ} (hε' : 0 < ε')
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hSM : ∀ t,
      have : CompleteSpace M := hM.completeSpace_coe
      interior (convexHull ℝ
        (ContinuousLinearMap.realEssentialSpectrum ((A t).compression M.subtypeL))) =
        interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)))) :
    ∃ v_tilde : C(Set.Icc (0 : ℝ) 1, H),
      (∀ t, ‖v_tilde t‖ = 1) ∧
      (∀ t, ‖⟪v_tilde t, A t (v_tilde t)⟫_ℂ - (d t : ℂ)‖ ≤ ε') ∧
      (∀ t, ‖v_tilde t - v t‖ ≤ 3 * Real.sqrt (ε / θ)) ∧
      (∀ t, v_tilde t ∈ Submodule.span ℂ {v t} ⊔ M) := by
  have : CompleteSpace M := hM.completeSpace_coe
  have : FiniteDimensional ℂ (M ⧸ (⊤ : Submodule ℂ M)) := inferInstance
  let d_ℂ : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun t ↦ (d t : ℂ), Complex.continuous_ofReal.comp d.continuous⟩
  obtain ⟨v_tilde, h1, h2, h3, h4⟩ := approx_unit_diagonal_of_realize A d_ℂ hε hεθ hε' v hv_unit
    hv_err M hM ⊤ isClosed_univ
    (realize_approx_1d_selfAdjoint A hA d hab (hε.trans hεθ) hd hIcc M hM hSM)
  refine ⟨v_tilde, h1, h2, h3, fun t ↦ ?_⟩
  simpa [Submodule.map_top, Submodule.range_subtype] using h4 t

/-- Self-adjoint exact unit-vector quadratic-form perturbation within `12 * √(ε / θ)` inside
`Submodule.span ℂ {v t} ⊔ M` when compressing `A(t)` to `M` preserves
`interior (convexHull ℝ (realEssentialSpectrum (A t)))`. -/
theorem selfAdjoint_exact_unit_diagonal_perturbation
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (hA : ∀ t, IsSelfAdjoint (A t))
    (d : C(Set.Icc (0 : ℝ) 1, ℝ)) {a b θ : ℝ} (hab : a ≤ b)
    (hd : ∀ t, d t ∈ Set.Icc a b)
    (hIcc : ∀ t, Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    {ε : ℝ} (hε : 0 < ε) (hεθ : ε < θ)
    (v : C(Set.Icc (0 : ℝ) 1, H)) (hv_unit : ∀ t, ‖v t‖ = 1)
    (hv_err : ∀ t, ‖⟪v t, A t (v t)⟫_ℂ - (d t : ℂ)‖ ≤ ε)
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hSM : ∀ t,
      have : CompleteSpace M := hM.completeSpace_coe
      interior (convexHull ℝ
        (ContinuousLinearMap.realEssentialSpectrum ((A t).compression M.subtypeL))) =
        interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)))) :
    ∃ u : C(Set.Icc (0 : ℝ) 1, H),
      (∀ t, ‖u t‖ = 1) ∧
      (∀ t, ⟪u t, A t (u t)⟫_ℂ = (d t : ℂ)) ∧
      (∀ t, ‖u t - v t‖ ≤ 12 * Real.sqrt (ε / θ)) ∧
      (∀ t, u t ∈ Submodule.span ℂ {v t} ⊔ M) := by
  have : CompleteSpace M := hM.completeSpace_coe
  have : FiniteDimensional ℂ (M ⧸ (⊤ : Submodule ℂ M)) := inferInstance
  let d_ℂ : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun t ↦ (d t : ℂ), Complex.continuous_ofReal.comp d.continuous⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := exact_unit_diagonal_of_realize A d_ℂ hε hεθ v hv_unit hv_err
    M hM ⊤ isClosed_univ
    (realize_approx_1d_selfAdjoint A hA d hab (hε.trans hεθ) hd hIcc M hM hSM)
  refine ⟨u, h1, h2, h3, fun t ↦ ?_⟩
  simpa [Submodule.map_top, Submodule.range_subtype] using h4 t

variable [TopologicalSpace.SeparableSpace H]

/-- Margin-parameterized continuous orthonormal-basis diagonalization for self-adjoint operator
families on `[0, 1]`, preserving equicontinuity from `d` to `v`. -/
theorem selfAdjoint_orthonormal_diagonal_of_margin
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (hA : ∀ t, IsSelfAdjoint (A t))
    (d : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) {a b θ : ℝ} (hθ : 0 < θ)
    (hd : ∀ n t, d n t ∈ Set.Icc a b)
    (hIcc : ∀ t, Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)))) :
    ∃ v : ℕ → C(Set.Icc (0 : ℝ) 1, H),
      (∀ t, Orthonormal ℂ (fun n ↦ v n t)) ∧
      (∀ t, (Submodule.span ℂ (Set.range fun n ↦ v n t)).topologicalClosure = ⊤) ∧
      (∃ b_onb : Set.Icc (0 : ℝ) 1 → HilbertBasis ℕ ℂ H, ∀ t n, b_onb t n = v n t) ∧
      (∀ n t, ⟪v n t, A t (v n t)⟫_ℂ = (d n t : ℂ)) ∧
      (Equicontinuous (fun n t ↦ d n t) → Equicontinuous (fun n t ↦ v n t)) := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hab : a ≤ b := (hd 0 t₀).1.trans (hd 0 t₀).2
  have hinf : ¬ FiniteDimensional ℂ H :=
    not_finiteDimensional_of_mem_interior_realEssSpec
      (hIcc t₀ ⟨by linarith, by linarith⟩)
  let d_ℂ : ℕ → C(Set.Icc (0 : ℝ) 1, ℂ) := fun n ↦
    ⟨fun t ↦ (d n t : ℂ), Complex.continuous_ofReal.comp (d n).continuous⟩
  have hd_le : ∀ n t, ‖d_ℂ n t‖ ≤ ‖A t‖ := fun n t ↦ by
    have hmem : d_ℂ n t ∈ (A t).essentialNumericalRange := by
      have hconv : d n t ∈ convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)) :=
        interior_subset (hIcc t ⟨by linarith [(hd n t).1], by linarith [(hd n t).2]⟩)
      rw [(hA t).convexHull_realEssentialSpectrum_eq_Icc hinf] at hconv
      rw [(hA t).essentialNumericalRange_eq_Icc hinf]
      exact ⟨d n t, hconv, rfl⟩
    exact (A t).norm_le_opNorm_of_mem_essentialNumericalRange hmem
  obtain ⟨M, hM, hM_ortho, hWM⟩ :=
    exists_orthogonal_subspaces_realEssentialSpectrum_convexHull A hA
  obtain ⟨v, hv_orth, hv_dense, hb, hv_quad, hv_equi⟩ :=
    continuous_orthonormal_diagonal_of_local hinf A d_ℂ hd_le hθ M hM hM_ortho
      (fun δ ↦ saT5Modulus θ A.modulusOfContinuity δ)
      (fun _ ↦ isModulusOfContinuity_saT5Modulus θ A.modulusOfContinuity _)
      (fun k {_} hδ_d N hN hN_codim ↦ by
        have : CompleteSpace (M k) := (hM k).completeSpace_coe
        exact realize_exact_1d_selfAdjoint A hA (d k) hab hθ (hd k) hIcc (M k) (hM k)
          (fun t ↦ (hWM k t).2) hδ_d N hN hN_codim)
      (fun k N hN hN_codim ↦ by
        have : CompleteSpace (M k) := (hM k).completeSpace_coe
        exact realize_approx_1d_selfAdjoint A hA (d k) hab hθ (hd k) hIcc (M k) (hM k)
          (fun t ↦ (hWM k t).2) N hN hN_codim)
  refine ⟨v, hv_orth, hv_dense, hb, hv_quad, fun hd_eq ↦ hv_equi ?_⟩
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨δ, hδ⟩ := isEquicontinuousWith_of_equicontinuous hd_eq
  refine equicontinuous_of_isEquicontinuousWith ⟨hδ.1, fun n t s ↦ ?_⟩
  have hdist : dist (d_ℂ n t) (d_ℂ n s) = dist (d n t) (d n s) := by
    simp [d_ℂ, Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub]
  rw [hdist]
  exact hδ.dist_le n t s

/-- Continuous orthonormal-basis diagonalization for self-adjoint operator families: if
`A : C([0, 1], H →L[ℂ] H)` takes self-adjoint values and `d : ℕ → C([0, 1], ℝ)` satisfies
`d n t ∈ [a, b] ⊆ interior (convexHull ℝ (realEssentialSpectrum (A t)))` for all `n : ℕ` and
`t ∈ [0, 1]`, then there exists `(v n) ⊂ C([0, 1], H)` forming an orthonormal basis of `H` at
every `t ∈ [0, 1]` with `⟪v n t, A t (v n t)⟫_ℂ = (d n t : ℂ)`, and equicontinuity of `(d n)`
implies equicontinuity of `(v n)`. -/
theorem selfAdjoint_orthonormal_diagonal
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (hA : ∀ t, IsSelfAdjoint (A t))
    (d : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) {a b : ℝ}
    (hd : ∀ n t, d n t ∈ Set.Icc a b)
    (hIcc : ∀ t, Set.Icc a b ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)))) :
    ∃ v : ℕ → C(Set.Icc (0 : ℝ) 1, H),
      (∀ t, Orthonormal ℂ (fun n ↦ v n t)) ∧
      (∀ t, (Submodule.span ℂ (Set.range fun n ↦ v n t)).topologicalClosure = ⊤) ∧
      (∃ b_onb : Set.Icc (0 : ℝ) 1 → HilbertBasis ℕ ℂ H, ∀ t n, b_onb t n = v n t) ∧
      (∀ n t, ⟪v n t, A t (v n t)⟫_ℂ = (d n t : ℂ)) ∧
      (Equicontinuous (fun n t ↦ d n t) → Equicontinuous (fun n t ↦ v n t)) := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hab : a ≤ b := (hd 0 t₀).1.trans (hd 0 t₀).2
  obtain ⟨θ, hθ, hIcc_margin⟩ := exists_margin_Icc_subset_interior_convexHull A hA hab hIcc
  exact selfAdjoint_orthonormal_diagonal_of_margin A hA d hθ hd hIcc_margin

end SelfAdjointDiagonalTheorems

/-! ### Intended-Domain Non-Vacuity Witness on `ℓ²(ℕ, ℂ)` -/

section Witness

/-- Intended-domain non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the constant self-adjoint
family `A(t) = altSignOp` and the equicontinuous sequence `d_n(t) = (t - 1 / 2) / (n + 1)` inside
`[-1 / 2, 1 / 2] ⊆ interior (convexHull ℝ (realEssentialSpectrum altSignOp)) = (-1, 1)` admit an
equicontinuous family of orthonormal bases realizing `⟪v n t, A t (v n t)⟫_ℂ = (d n t : ℂ)`. -/
theorem selfAdjoint_orthonormal_diagonal_altSignOp_witness :
    let H₂ := lp (fun _ : ℕ ↦ ℂ) 2
    let A : C(Set.Icc (0 : ℝ) 1, H₂ →L[ℂ] H₂) :=
      ContinuousMap.const _ ContinuousLinearMap.altSignOp
    let d : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦
      ⟨fun t ↦ (t.1 - 1 / 2) / (n + 1 : ℝ),
        (continuous_subtype_val.sub continuous_const).div_const _⟩
    (∀ t, IsSelfAdjoint (A t)) ∧
      (∀ n t, d n t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      (∀ t, Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆
        interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)))) ∧
      Equicontinuous (fun n t ↦ d n t) ∧
      ∃ v : ℕ → C(Set.Icc (0 : ℝ) 1, H₂),
        (∀ t, Orthonormal ℂ (fun n ↦ v n t)) ∧
        (∀ t, (Submodule.span ℂ (Set.range fun n ↦ v n t)).topologicalClosure = ⊤) ∧
        (∀ n t, ⟪v n t, A t (v n t)⟫_ℂ = (d n t : ℂ)) ∧
        Equicontinuous (fun n t ↦ v n t) ∧
        v 0 ⟨1, zero_le_one, le_rfl⟩ ≠ v 0 ⟨0, le_rfl, zero_le_one⟩ := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := lp.separableSpace (by norm_num)
  let H₂ := lp (fun _ : ℕ ↦ ℂ) 2
  let A : C(Set.Icc (0 : ℝ) 1, H₂ →L[ℂ] H₂) :=
    ContinuousMap.const _ ContinuousLinearMap.altSignOp
  let d : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦
    ⟨fun t ↦ (t.1 - 1 / 2) / (n + 1 : ℝ),
      (continuous_subtype_val.sub continuous_const).div_const _⟩
  have hA_sa (t) : IsSelfAdjoint (A t) := ContinuousLinearMap.isSelfAdjoint_altSignOp
  have hd_mem : ∀ n t, d n t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun n t ↦ by
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hnum_lo : -(1 / 2 : ℝ) ≤ t.1 - 1 / 2 := by linarith [t.2.1]
    have hnum_hi : t.1 - 1 / 2 ≤ 1 / 2 := by linarith [t.2.2]
    dsimp [d]
    constructor
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)]
      nlinarith
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
      nlinarith
  have hIcc : ∀ t, Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))) := fun t ↦ by
    dsimp [A]
    rw [ContinuousLinearMap.realEssentialSpectrum_altSignOp, convexHull_pair,
      segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1), interior_Icc]
    exact fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hd_equi : Equicontinuous (fun n t ↦ d n t) := by
    refine equicontinuous_of_isEquicontinuousWith
      ⟨isModulusOfContinuity_id, fun n t s ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    change |(t.1 - 1 / 2) / (n + 1 : ℝ) - (s.1 - 1 / 2) / (n + 1 : ℝ)| ≤ dist t s
    rw [← sub_div, show t.1 - 1 / 2 - (s.1 - 1 / 2) = t.1 - s.1 by ring, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact (div_le_self (abs_nonneg _) hn1).trans_eq (Subtype.dist_eq t s).symm
  obtain ⟨v, hv_orth, hv_dense, -, hv_quad, hv_equi_imp⟩ :=
    selfAdjoint_orthonormal_diagonal A hA_sa d hd_mem hIcc
  refine ⟨hA_sa, hd_mem, hIcc, hd_equi, v, hv_orth, hv_dense, hv_quad, hv_equi_imp hd_equi,
    fun heq ↦ ?_⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have h1 := hv_quad 0 t₁
  have h0 := hv_quad 0 t₀
  have hA_eq : A t₁ = A t₀ := rfl
  rw [heq, hA_eq, h0] at h1
  have hre := congrArg Complex.re h1
  norm_num [d, t₁, t₀] at hre

end Witness

end Papers.arxiv_2512_15467
