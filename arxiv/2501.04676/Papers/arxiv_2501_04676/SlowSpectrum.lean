module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Claudio A. Gallegos,
   Néstor Jara, "Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights",
   arXiv:2501.04676v1, https://arxiv.org/abs/2501.04676. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04676.SlowDichotomy
public import Papers.arxiv_2501_04676.SpectralTheorem

/-!
# Slow $\mu$-Dichotomy Spectra, the Dimension Map, and USPP Spectral Decomposition

Formalizes Subsections 3.1 and 3.2 of `arXiv:2501.04676v1`:

- Inclusion of spectral gaps across $\rho_{\mu\mathrm{D}}(A) \subseteq
  \rho_{\mathrm{N}\mu\mathrm{D}}(A) \subseteq \rho_{\mathrm{sN}\mu\mathrm{D}}^{\mathrm{UPP}}(A)$.
- **Example 3.9**: explicit computation of the quadratic-exponential spectra of
  $x(n + 1) = e^{-2n - 1} x(n)$, proving $\Sigma_{\mathrm{sNqD}} = \emptyset$,
  $\Sigma_{\mathrm{sNqD}}^{\mathrm{UPP}} = (-1, 1)$, $\Sigma_{\mathrm{NqD}} = [-1, 1]$, together
  with a machine-checked disproof of the literal claim $\Sigma_{\mathrm{qD}} = \mathbb{R}$ and its
  exact evaluation $\Sigma_{\mathrm{qD}} = [-1, 1]$ via uniform $\mathrm{q}$-bounded growth.
- **Example 3.10** and **Remark 3.11**: explicit evaluation of all four exponential
  spectra of the scalar cosine-oscillation system ($a > 0$), and a single $1 \times 1$ system
  `fourSpectraStep` whose four exponential dichotomy spectra satisfy the strict chain
  $\emptyset = \Sigma_{\mathrm{sNED}} \subset (-3, 3) = \Sigma_{\mathrm{sNED}}^{\mathrm{UPP}}
  \subset \Sigma_{\mathrm{NED}} \subset \mathbb{R} = \Sigma_{\mathrm{ED}}$.
- **Dimension map**: `uppDimMap : uppSNmuResolvent μ A → ℕ`, rank characterization, local
  constancy, and constancy on spectral gaps.
- **Consequences of the weighted USPP hypothesis (`Subsection 3.2`)**: system-level hypothesis
  `HasWeightedUSPP μ A` (entailed by `USPPConjecture` and unconditionally inhabited on every
  cosine-oscillation system with $a > 0$), equality of projectors from equal dimension, equality
  of spectral gaps from equal projectors, and the
  **Spectral Theorem for $\mathrm{sN}\mu\mathrm{D}$ verifying $\mathrm{UPP}$**.

## Main declarations

- **Concrete spectral computations**:
  - `Papers.arxiv_2501_04676.spectral_gap_inclusions`
  - `Papers.arxiv_2501_04676.quadDecay_sNmuSpectrum`,
    `Papers.arxiv_2501_04676.quadDecay_uppSNmuSpectrum`,
    `Papers.arxiv_2501_04676.quadDecay_nmuSpectrum`,
    `Papers.arxiv_2501_04676.quadDecay_hasMuBoundedGrowth`,
    `Papers.arxiv_2501_04676.quadDecay_muSpectrum_ne_univ`,
    `Papers.arxiv_2501_04676.quadDecay_muSpectrum`.
  - `Papers.arxiv_2501_04676.cosOsc_spectra`,
    `Papers.arxiv_2501_04676.fourSpectraStep`,
    `Papers.arxiv_2501_04676.fourSpectraStep_strict_chain`.
- **Dimension map and weighted USPP predicate**:
  - `Papers.arxiv_2501_04676.uppDimMap`, `Papers.arxiv_2501_04676.uppDimMap_eq_rank`,
    `Papers.arxiv_2501_04676.isLocallyConstant_uppDimMap`,
    `Papers.arxiv_2501_04676.uppDimMap_eq_of_connectedComponentIn_eq`.
  - `Papers.arxiv_2501_04676.HasWeightedUSPP`,
    `Papers.arxiv_2501_04676.hasWeightedUSPP_of_usppConjecture`,
    `Papers.arxiv_2501_04676.cosOsc_hasWeightedUSPP`.

## Source correspondence

Corresponds to `Newintroresumida.tex` (`arXiv:2501.04676v1`),
Subsection 3.1 and the hypothesis of Subsection 3.2 (`\label{767}`, and `\label{798}`).

## Formalization Notes

In Example 3.9 (`\label{799}`, `Newintroresumida.tex:809`), the concluding display writes
$\Sigma_{\mathrm{qD}} = \mathbb{R}$ for $x(n + 1) = e^{-2n - 1} x(n)$ with respect to
$\mathrm{q}(n) = e^{\mathrm{sgn}(n) n^2}$. In fact, this system satisfies uniform
$\mathrm{q}$-bounded growth with $K = 1$ and $a = 1$ (`quadDecay_hasMuBoundedGrowth`), admits
uniform $\mathrm{qD}$ for every $\lvert\gamma\rvert > 1$, and has
$\Sigma_{\mathrm{qD}} = [-1, 1] \ne \mathbb{R}$ (`quadDecay_muSpectrum_ne_univ`,
`quadDecay_muSpectrum`). All four exponential dichotomy spectra remain strictly distinct on
`scalarSystem fourSpectraStep` (`fourSpectraStep_strict_chain`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_04676

open scoped Matrix.Norms.L2Operator

/-! ### Spectral-gap inclusions across resolvent hierarchies (`Newintroresumida.tex:777, 851`) -/

/-- Every spectral gap of `ρ_μD(A)` lies inside the corresponding spectral gap of `ρ_NμD(A)`, which
in turn lies inside the corresponding spectral gap of `ρ_sNμD^UPP(A)`. -/
theorem spectral_gap_inclusions {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) :
    connectedComponentIn (muResolvent μ A) γ ⊆ connectedComponentIn (nmuResolvent μ A) γ ∧
      connectedComponentIn (nmuResolvent μ A) γ ⊆
        connectedComponentIn (uppSNmuResolvent μ A) γ := by
  obtain ⟨h1, h2, _⟩ := resolvent_inclusions μ A
  exact ⟨connectedComponentIn_mono γ h1, connectedComponentIn_mono γ h2⟩

/-! ### Example 3.9: quadratic-exponential spectra and uniform erratum -/

/-- Forward weighted `sNqD` bound `\label{765}`: for every `γ > -1`, the `γ`-weighted system of
`scalarSystem quadDecayStep` admits `sNqD` with parameters `(1; -(1 + γ), 1, 2, 0)`. -/
theorem quadDecay_weighted_sNqD_one {γ : ℝ} (hγ : -1 < γ) :
    AdmitsSNMuDWith quadExpGrowthRate
      (weightedSystem quadExpGrowthRate γ (scalarSystem quadDecayStep))
      (fun _ ↦ 1) (-(1 + γ)) 1 2 0 := by
  have h0 := quadDecay_sNqD_one
  rw [admitsSNMuDWith_iff] at h0 ⊢
  rcases h0 with ⟨_, _, _, _, K, hB0⟩
  rw [← weightedSystem_zero quadExpGrowthRate (scalarSystem quadDecayStep),
    hasDichotomyBounds_weightedSystem_shift quadExpGrowthRate 0 γ] at hB0
  rw [hasDichotomyBounds_iff] at hB0
  rcases hB0 with ⟨_, hK, hfwd, _⟩
  refine ⟨by linarith, one_pos, by norm_num, le_rfl, K,
    hasDichotomyBounds_one_of_fwd hK (fun k n hnk ↦ ?_) 1 0⟩
  have hf := hfwd k n hnk
  rw [mul_one] at hf
  have hexp : (-1 : ℝ) + (0 - γ) = -(1 + γ) := by ring
  rwa [hexp] at hf

/-- Backward weighted `sNqD` bound `\label{766}`: for every `γ < 1`, the `γ`-weighted system of
`scalarSystem quadDecayStep` admits `sNqD` with parameters `(0; -1, 1 - γ, 0, 2)`. -/
theorem quadDecay_weighted_sNqD_zero {γ : ℝ} (hγ : γ < 1) :
    AdmitsSNMuDWith quadExpGrowthRate
      (weightedSystem quadExpGrowthRate γ (scalarSystem quadDecayStep))
      (fun _ ↦ 0) (-1) (1 - γ) 0 2 := by
  have hA : ∀ i : ℤ, IsUnit (scalarSystem quadDecayStep i) := fun i ↦
    isUnit_scalarSystem (by rw [quadDecayStep_apply]; exact (Real.exp_pos _).ne')
  have hAγ : ∀ i : ℤ,
      IsUnit (weightedSystem quadExpGrowthRate γ (scalarSystem quadDecayStep) i) :=
    fun i ↦ isUnit_weightedSystem_iff.mpr (hA i)
  have h0 := quadDecay_sNqD_zero
  rw [admitsSNMuDWith_iff] at h0 ⊢
  rcases h0 with ⟨_, _, _, _, K, hB0⟩
  rw [← weightedSystem_zero quadExpGrowthRate (scalarSystem quadDecayStep),
    hasDichotomyBounds_weightedSystem_shift quadExpGrowthRate 0 γ] at hB0
  rw [hasDichotomyBounds_iff_evolOp hAγ] at hB0
  rcases hB0 with ⟨_, hK, _, hbwd⟩
  refine ⟨by norm_num, by linarith, le_rfl, by norm_num, K,
    hasDichotomyBounds_zero_of_bwd hAγ hK (fun k n hkn ↦ ?_) (-1) 0⟩
  have hb := hbwd k n hkn
  rw [sub_zero, mul_one] at hb
  have hexp : (1 : ℝ) + (0 - γ) = 1 - γ := by ring
  rwa [hexp] at hb

/-- In Example 3.9, `Σ_sNqD = ∅`. -/
theorem quadDecay_sNmuSpectrum :
    sNmuSpectrum quadExpGrowthRate (scalarSystem quadDecayStep) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro γ hγ
  rw [mem_sNmuSpectrum_iff] at hγ
  by_cases hgt : -1 < γ
  · exact hγ (admitsSNMuD_iff.mpr ⟨fun _ ↦ 1,
      admitsSNMuDProj_iff.mpr ⟨-(1 + γ), 1, 2, 0, quadDecay_weighted_sNqD_one hgt⟩⟩)
  · have hlt : γ < 1 := by linarith
    exact hγ (admitsSNMuD_iff.mpr ⟨fun _ ↦ 0,
      admitsSNMuDProj_iff.mpr ⟨-1, 1 - γ, 0, 2, quadDecay_weighted_sNqD_zero hlt⟩⟩)

/-- Uniform `q`-bounded growth (`ε = 0, K = 1, a = 1`) of `scalarSystem quadDecayStep` with respect
to `quadExpGrowthRate`. -/
theorem quadDecay_hasBoundedGrowthWith_zero :
    HasBoundedGrowthWith quadExpGrowthRate 0 1 1 (scalarSystem quadDecayStep) := by
  have hne : ∀ m : ℤ, quadDecayStep m ≠ 0 := fun m ↦ by
    rw [quadDecayStep_apply]; exact (Real.exp_pos _).ne'
  have hpos : ∀ m : ℤ, 0 < quadDecayFund m := fun m ↦ by
    rw [quadDecayFund_apply]; exact Real.exp_pos _
  rw [hasBoundedGrowthWith_iff]
  refine ⟨fun i ↦ isUnit_scalarSystem (hne i), le_rfl, le_rfl, zero_le_one, fun k n ↦ ?_⟩
  rw [norm_evolOp_scalarSystem_of_fundamental hne hpos quadDecayFund_step k n,
    one_mul, mul_zero, Real.rpow_zero, mul_one,
    quadExpGrowthRate_eq_exp, quadExpGrowthRate_eq_exp, ← Real.exp_sub, ← Real.exp_mul]
  simp only [quadDecayFund_apply, ← Real.exp_sub, Real.exp_le_exp]
  rcases lt_trichotomy (k - n) 0 with hdiff | hdiff | hdiff
  · have hkn : k < n := sub_neg.mp hdiff
    have hknr : (k : ℝ) < (n : ℝ) := Int.cast_lt.mpr hkn
    rw [intSign_of_neg hdiff, mul_one, mul_neg_one]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · rw [intSign_of_neg hk]
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · rw [intSign_of_neg hn]
        have hnr : (n : ℝ) < 0 := Int.cast_lt_zero.mpr hn
        nlinarith
      · rw [intSign_zero, Int.cast_zero]
        nlinarith [sq_nonneg (k : ℝ)]
      · rw [intSign_of_pos hn]
        nlinarith [sq_nonneg (k : ℝ)]
    · rw [intSign_zero, Int.cast_zero, intSign_of_pos hkn]
      linarith
    · have hn : 0 < n := lt_trans hk hkn
      rw [intSign_of_pos hk, intSign_of_pos hn]
      linarith
  · have heq : k = n := sub_eq_zero.mp hdiff
    subst heq
    simp
  · have hnk : n < k := sub_pos.mp hdiff
    have hnkr : (n : ℝ) < (k : ℝ) := Int.cast_lt.mpr hnk
    rw [intSign_of_pos hdiff, mul_one, mul_one]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [intSign_of_neg hn]
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · rw [intSign_of_neg hk]
        linarith
      · simp
      · rw [intSign_of_pos hk]
        nlinarith [sq_nonneg (k : ℝ)]
    · rw [intSign_zero, Int.cast_zero, intSign_of_pos hnk]
      nlinarith [sq_nonneg (k : ℝ)]
    · have hk : 0 < k := lt_trans hn hnk
      rw [intSign_of_pos hn, intSign_of_pos hk]
      have hnr : 0 < (n : ℝ) := Int.cast_pos.mpr hn
      nlinarith

/-- Non-vacuous uniform `q`-bounded growth of `scalarSystem quadDecayStep`. -/
theorem quadDecay_hasMuBoundedGrowth :
    HasMuBoundedGrowth quadExpGrowthRate (scalarSystem quadDecayStep) :=
  hasMuBoundedGrowth_iff.mpr ⟨1, 1, quadDecay_hasBoundedGrowthWith_zero⟩

/-- Open interval `(-1, 1)` is contained in `Σ_sNqD^UPP`: for `γ ∈ (-1, 1)`, both
`P = 1` and `P = 0` are `sNqD` projectors, violating `HasUPP`. -/
private lemma Ioo_subset_quadDecay_uppSNmuSpectrum :
    Set.Ioo (-1 : ℝ) 1 ⊆
      uppSNmuSpectrum quadExpGrowthRate (scalarSystem quadDecayStep) := by
  rintro γ ⟨hlo, hhi⟩
  rw [mem_uppSNmuSpectrum_iff]
  rintro ⟨_, hupp⟩
  have h1 : AdmitsSNMuDProj quadExpGrowthRate
      (weightedSystem quadExpGrowthRate γ (scalarSystem quadDecayStep)) (fun _ ↦ 1) :=
    admitsSNMuDProj_iff.mpr ⟨-(1 + γ), 1, 2, 0, quadDecay_weighted_sNqD_one hlo⟩
  have h0 : AdmitsSNMuDProj quadExpGrowthRate
      (weightedSystem quadExpGrowthRate γ (scalarSystem quadDecayStep)) (fun _ ↦ 0) :=
    admitsSNMuDProj_iff.mpr ⟨-1, 1 - γ, 0, 2, quadDecay_weighted_sNqD_zero hhi⟩
  have heq := congrFun (congrFun (congrFun (hasUPP_iff.mp hupp _ _ h1 h0) 0) 0) 0
  norm_num at heq

/-- Machine-checked disproof of the literal display `Σ_qD = ℝ` in `Newintroresumida.tex:809`:
because `scalarSystem quadDecayStep` has uniform `q`-bounded growth with `a = 1`, `Σ_qD ≠ ℝ`. -/
theorem quadDecay_muSpectrum_ne_univ :
    muSpectrum quadExpGrowthRate (scalarSystem quadDecayStep) ≠ Set.univ := by
  intro hall
  have hsub := muSpectrum_subset_Icc_of_boundedGrowth quadDecay_hasBoundedGrowthWith_zero
  have hmem : (2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := hsub (by rw [hall]; trivial)
  rw [Set.mem_Icc] at hmem
  linarith

/-- Exact evaluation of `Σ_NqD = [-1, 1]` in Example 3.9. -/
theorem quadDecay_nmuSpectrum :
    nmuSpectrum quadExpGrowthRate (scalarSystem quadDecayStep) = Set.Icc (-1) 1 := by
  obtain ⟨_, h2, h3⟩ := spectrum_inclusions quadExpGrowthRate (scalarSystem quadDecayStep)
  have hsub_hi : nmuSpectrum quadExpGrowthRate (scalarSystem quadDecayStep) ⊆
      Set.Icc (-1) 1 :=
    Set.Subset.trans h3
      (muSpectrum_subset_Icc_of_boundedGrowth quadDecay_hasBoundedGrowthWith_zero)
  have hsub_lo : Set.Icc (-1 : ℝ) 1 ⊆
      nmuSpectrum quadExpGrowthRate (scalarSystem quadDecayStep) := by
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    have hcl := (isClosed_spectra quadExpGrowthRate (scalarSystem quadDecayStep)).2.1
    exact hcl.closure_subset_iff.mpr (Set.Subset.trans Ioo_subset_quadDecay_uppSNmuSpectrum h2)
  exact Set.Subset.antisymm hsub_hi hsub_lo

/-- Corrected evaluation of `Σ_qD = [-1, 1]` in Example 3.9. -/
theorem quadDecay_muSpectrum :
    muSpectrum quadExpGrowthRate (scalarSystem quadDecayStep) = Set.Icc (-1) 1 := by
  obtain ⟨_, _, h3⟩ := spectrum_inclusions quadExpGrowthRate (scalarSystem quadDecayStep)
  refine Set.Subset.antisymm
    (muSpectrum_subset_Icc_of_boundedGrowth quadDecay_hasBoundedGrowthWith_zero) ?_
  rwa [← quadDecay_nmuSpectrum]

/-- Exact evaluation of `Σ_sNqD^UPP = (-1, 1)` in Example 3.9: at `γ = -1` only
`P = 0` works, and at `γ = 1` only `P = 1` works. -/
theorem quadDecay_uppSNmuSpectrum :
    uppSNmuSpectrum quadExpGrowthRate (scalarSystem quadDecayStep) = Set.Ioo (-1) 1 := by
  have hne : ∀ m : ℤ, quadDecayStep m ≠ 0 := fun m ↦ by
    rw [quadDecayStep_apply]; exact (Real.exp_pos _).ne'
  have hpos : ∀ m : ℤ, 0 < quadDecayFund m := fun m ↦ by
    rw [quadDecayFund_apply]; exact Real.exp_pos _
  have hA : ∀ i : ℤ, IsUnit (scalarSystem quadDecayStep i) := fun i ↦
    isUnit_scalarSystem (hne i)
  have hnot_neg1 : (-1 : ℝ) ∉
      uppSNmuSpectrum quadExpGrowthRate (scalarSystem quadDecayStep) := by
    rw [mem_uppSNmuSpectrum_iff, not_not]
    have h0_proj : AdmitsSNMuDProj quadExpGrowthRate
        (weightedSystem quadExpGrowthRate (-1) (scalarSystem quadDecayStep)) (fun _ ↦ 0) :=
      admitsSNMuDProj_iff.mpr ⟨-1, 1 - (-1), 0, 2, quadDecay_weighted_sNqD_zero (by norm_num)⟩
    have hnot_1 : ¬ AdmitsSNMuDProj quadExpGrowthRate
        (weightedSystem quadExpGrowthRate (-1) (scalarSystem quadDecayStep)) (fun _ ↦ 1) := by
      intro h1
      rw [admitsSNMuDProj_iff] at h1
      rcases h1 with ⟨α, _, θ, _, hD⟩
      rw [admitsSNMuDWith_iff] at hD
      rcases hD with ⟨hα, _, _, _, K, hB⟩
      rw [hasDichotomyBounds_iff] at hB
      rcases hB with ⟨_, _, hfwd, _⟩
      have h1_eq_0 : (1 : ℝ) = 0 := by
        refine quadExpGrowthRate.eq_zero_of_le_mul_rpow_neg_atTop (C := K) zero_le_one
          (neg_pos.mpr hα) 0 fun k hk ↦ ?_
        have hf := hfwd k 0 hk
        rw [mul_one, fwdEvol_weightedSystem _ _ _ hk, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (quadExpGrowthRate.div_pos k 0) _),
          ← evolOp_of_le _ hk,
          norm_evolOp_scalarSystem_of_fundamental hne hpos quadDecayFund_step k 0] at hf
        have hlhs : (quadExpGrowthRate k / quadExpGrowthRate 0) ^ (-(-1 : ℝ)) *
            (quadDecayFund k / quadDecayFund 0) = 1 := by
          rw [quadExpGrowthRate_eq_exp, quadExpGrowthRate.apply_zero, div_one, ← Real.exp_mul,
            quadDecayFund_apply, quadDecayFund_apply, Int.cast_zero, zero_pow two_ne_zero,
            neg_zero, Real.exp_zero, div_one, ← Real.exp_add]
          rcases eq_or_lt_of_le hk with rfl | hk_pos
          · simp
          · rw [intSign_of_pos hk_pos]
            ring_nf
            exact Real.exp_zero
        rw [hlhs] at hf
        simpa only [quadExpGrowthRate.apply_zero, div_one, intSign_zero, zero_mul,
          Real.rpow_zero, mul_one, neg_neg] using hf
      norm_num at h1_eq_0
    refine ⟨admitsSNMuD_iff.mpr ⟨fun _ ↦ 0, h0_proj⟩, hasUPP_iff.mpr fun P Q hP hQ ↦ ?_⟩
    have hP0 : P = (fun _ ↦ 0) :=
      (eq_one_or_eq_zero_of_isInvariantProjector_fin_one hP.isInvariantProjector).resolve_left
        fun hP1 ↦ hnot_1 (hP1 ▸ hP)
    have hQ0 : Q = (fun _ ↦ 0) :=
      (eq_one_or_eq_zero_of_isInvariantProjector_fin_one hQ.isInvariantProjector).resolve_left
        fun hQ1 ↦ hnot_1 (hQ1 ▸ hQ)
    rw [hP0, hQ0]
  have hnot_pos1 : (1 : ℝ) ∉
      uppSNmuSpectrum quadExpGrowthRate (scalarSystem quadDecayStep) := by
    rw [mem_uppSNmuSpectrum_iff, not_not]
    have h1_proj : AdmitsSNMuDProj quadExpGrowthRate
        (weightedSystem quadExpGrowthRate 1 (scalarSystem quadDecayStep)) (fun _ ↦ 1) :=
      admitsSNMuDProj_iff.mpr ⟨-(1 + 1), 1, 2, 0, quadDecay_weighted_sNqD_one (by norm_num)⟩
    have hnot_0 : ¬ AdmitsSNMuDProj quadExpGrowthRate
        (weightedSystem quadExpGrowthRate 1 (scalarSystem quadDecayStep)) (fun _ ↦ 0) := by
      intro h0
      rw [admitsSNMuDProj_iff] at h0
      rcases h0 with ⟨_, β, _, ν, hD⟩
      rw [admitsSNMuDWith_iff] at hD
      rcases hD with ⟨_, hβ, _, _, K, hB⟩
      have hA1 : ∀ i : ℤ,
          IsUnit (weightedSystem quadExpGrowthRate 1 (scalarSystem quadDecayStep) i) :=
        fun i ↦ isUnit_weightedSystem_iff.mpr (hA i)
      rw [hasDichotomyBounds_iff_evolOp hA1] at hB
      rcases hB with ⟨_, _, _, hbwd⟩
      have h1_eq_0 : (1 : ℝ) = 0 := by
        refine quadExpGrowthRate.eq_zero_of_le_mul_rpow_pos_atBot (C := K) zero_le_one hβ 0
          fun k hk ↦ ?_
        have hb := hbwd k 0 hk
        rw [sub_zero, mul_one, evolOp_weightedSystem _ 1 hA k 0, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (quadExpGrowthRate.div_pos k 0) _),
          norm_evolOp_scalarSystem_of_fundamental hne hpos quadDecayFund_step k 0] at hb
        have hlhs : (quadExpGrowthRate k / quadExpGrowthRate 0) ^ (-(1 : ℝ)) *
            (quadDecayFund k / quadDecayFund 0) = 1 := by
          rw [quadExpGrowthRate_eq_exp, quadExpGrowthRate.apply_zero, div_one, ← Real.exp_mul,
            quadDecayFund_apply, quadDecayFund_apply, Int.cast_zero, zero_pow two_ne_zero,
            neg_zero, Real.exp_zero, div_one, ← Real.exp_add]
          rcases eq_or_lt_of_le hk with rfl | hk_neg
          · simp
          · rw [intSign_of_neg hk_neg]
            ring_nf
            exact Real.exp_zero
        rw [hlhs] at hb
        simpa only [quadExpGrowthRate.apply_zero, div_one, intSign_zero, zero_mul,
          Real.rpow_zero, mul_one] using hb
      norm_num at h1_eq_0
    refine ⟨admitsSNMuD_iff.mpr ⟨fun _ ↦ 1, h1_proj⟩, hasUPP_iff.mpr fun P Q hP hQ ↦ ?_⟩
    have hP1 : P = (fun _ ↦ 1) :=
      (eq_one_or_eq_zero_of_isInvariantProjector_fin_one hP.isInvariantProjector).resolve_right
        fun hP0 ↦ hnot_0 (hP0 ▸ hP)
    have hQ1 : Q = (fun _ ↦ 1) :=
      (eq_one_or_eq_zero_of_isInvariantProjector_fin_one hQ.isInvariantProjector).resolve_right
        fun hQ0 ↦ hnot_0 (hQ0 ▸ hQ)
    rw [hP1, hQ1]
  refine Set.Subset.antisymm (fun γ hγ ↦ ?_) Ioo_subset_quadDecay_uppSNmuSpectrum
  have hmem_Icc : γ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← quadDecay_nmuSpectrum]
    exact (spectrum_inclusions quadExpGrowthRate (scalarSystem quadDecayStep)).2.1 hγ
  rcases hmem_Icc with ⟨hlo, hhi⟩
  refine ⟨lt_of_le_of_ne hlo ?_, lt_of_le_of_ne hhi ?_⟩
  · rintro rfl
    exact hnot_neg1 hγ
  · rintro rfl
    exact hnot_pos1 hγ

/-! ### Example 3.10 and Remark 3.11: cosine-oscillation and four distinct
spectra -/

/-- Weighting `scalarSystem (cosOscStep ω a)` by `γ` with respect to `expGrowthRate` shifts the
drift parameter `ω` to `ω + γ`. -/
lemma weightedSystem_expGrowthRate_cosOsc (ω a γ : ℝ) :
    weightedSystem expGrowthRate γ (scalarSystem (cosOscStep ω a)) =
      scalarSystem (cosOscStep (ω + γ) a) := by
  funext k
  ext i j
  fin_cases i
  fin_cases j
  simp only [weightedSystem_apply, scalarSystem_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    smul_eq_mul, expGrowthRate_div_rpow, cosOscStep_eq, ← Real.exp_add]
  congr 1
  push_cast
  ring

private lemma cosOsc_admits_one_and_usp {ω' a : ℝ} (ha : 0 < a) (hω' : -ω' + a < 0) :
    AdmitsSNMuDWith expGrowthRate (scalarSystem (cosOscStep ω' a))
      (fun _ ↦ 1) (-ω' + a) 1 (2 * a) 0 ∧
      HasUSP (scalarSystem (cosOscStep ω' a)) := by
  have hne : ∀ m : ℤ, cosOscStep ω' a m ≠ 0 := cosOscStep_ne_zero ω' a
  have hA : ∀ m : ℤ, IsUnit (scalarSystem (cosOscStep ω' a) m) := fun m ↦
    isUnit_scalarSystem (hne m)
  have hevol_norm : ∀ k n : ℤ,
      ‖evolOp (scalarSystem (cosOscStep ω' a)) k n‖ = cosOscEvol ω' a k n := by
    intro k n
    rw [norm_evolOp_scalarSystem_of_fundamental hne (fun m ↦ cosOscEvol_pos ω' a m 0)
      (fun m ↦ cosOscEvol_add_one_left ω' a m 0),
      div_eq_iff (cosOscEvol_ne_zero ω' a n 0), cosOscEvol_comp]
  have hsNED : AdmitsSNMuDWith expGrowthRate (scalarSystem (cosOscStep ω' a))
      (fun _ ↦ 1) (-ω' + a) 1 (2 * a) 0 := by
    rw [admitsSNMuDWith_iff]
    refine ⟨hω', one_pos, by linarith, le_rfl, Real.exp (2 * a),
      hasDichotomyBounds_one_of_fwd (Real.one_le_exp (by linarith)) (fun k n hnk ↦ ?_) 1 0⟩
    rw [← evolOp_of_le _ hnk, hevol_norm, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign]
    exact cosOscEvol_le_of_le ha.le hnk
  have hUSP : HasUSP (scalarSystem (cosOscStep ω' a)) := by
    rw [hasUSP_iff]
    intro x hx hbdd
    by_contra hne0
    have hx0_ne : x 0 ≠ 0 := by
      intro hx0
      apply hne0
      funext k
      rw [hx.eq_evolOp hA k 0, hx0, map_zero, Pi.zero_apply]
    have hnorm0 : 0 < ‖x 0‖ := norm_pos_iff.mpr hx0_ne
    rw [Metric.isBounded_range_iff] at hbdd
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨m, hm⟩ := cosOscEvol_unbounded_atBot_of_gt (ω := ω') (a := a) (γ := 0)
      ha.le hω' ((B + ‖x 0‖) / ‖x 0‖)
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hm
    have hxm : ‖x (-(m : ℤ))‖ = cosOscEvol ω' a (-(m : ℤ)) 0 * ‖x 0‖ := by
      rw [hx.eq_evolOp hA (-(m : ℤ)) 0,
        evolOp_scalarSystem_of_fundamental hne (fun j ↦ (cosOscEvol_pos ω' a j 0).ne')
          (fun j ↦ cosOscEvol_add_one_left ω' a j 0),
        toEuclideanLin_scalarSystem_apply]
      have hdiv : cosOscEvol ω' a (-(m : ℤ)) 0 / cosOscEvol ω' a 0 0 =
          cosOscEvol ω' a (-(m : ℤ)) 0 := by simp
      rw [hdiv, norm_smul, Real.norm_eq_abs, abs_of_pos (cosOscEvol_pos ω' a _ 0)]
    have hd := hB (-(m : ℤ)) 0
    rw [dist_eq_norm] at hd
    have hle : ‖x (-(m : ℤ))‖ ≤ B + ‖x 0‖ := by linarith [norm_sub_norm_le (x (-m)) (x 0)]
    have hgt : B + ‖x 0‖ < cosOscEvol ω' a (-(m : ℤ)) 0 * ‖x 0‖ :=
      (div_lt_iff₀ hnorm0).mp hm
    linarith
  exact ⟨hsNED, hUSP⟩

private lemma cosOsc_admits_zero_and_usp {ω' a : ℝ} (ha : 0 < a) (hω' : 0 < -ω' - a) :
    AdmitsSNMuDWith expGrowthRate (scalarSystem (cosOscStep ω' a))
      (fun _ ↦ 0) (-1) (-ω' - a) 0 (2 * a) ∧
      HasUSP (scalarSystem (cosOscStep ω' a)) := by
  have hne : ∀ m : ℤ, cosOscStep ω' a m ≠ 0 := cosOscStep_ne_zero ω' a
  have hA : ∀ m : ℤ, IsUnit (scalarSystem (cosOscStep ω' a) m) := fun m ↦
    isUnit_scalarSystem (hne m)
  have hevol_norm : ∀ k n : ℤ,
      ‖evolOp (scalarSystem (cosOscStep ω' a)) k n‖ = cosOscEvol ω' a k n := by
    intro k n
    rw [norm_evolOp_scalarSystem_of_fundamental hne (fun m ↦ cosOscEvol_pos ω' a m 0)
      (fun m ↦ cosOscEvol_add_one_left ω' a m 0),
      div_eq_iff (cosOscEvol_ne_zero ω' a n 0), cosOscEvol_comp]
  have hsNED : AdmitsSNMuDWith expGrowthRate (scalarSystem (cosOscStep ω' a))
      (fun _ ↦ 0) (-1) (-ω' - a) 0 (2 * a) := by
    rw [admitsSNMuDWith_iff]
    refine ⟨by norm_num, hω', le_rfl, by linarith, Real.exp (2 * a),
      hasDichotomyBounds_zero_of_bwd hA (Real.one_le_exp (by linarith)) (fun k n hkn ↦ ?_)
        (-1) 0⟩
    rw [hevol_norm, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign]
    exact cosOscEvol_le_of_ge ha.le hkn
  have hUSP : HasUSP (scalarSystem (cosOscStep ω' a)) := by
    rw [hasUSP_iff]
    intro x hx hbdd
    by_contra hne0
    have hx0_ne : x 0 ≠ 0 := by
      intro hx0
      apply hne0
      funext k
      rw [hx.eq_evolOp hA k 0, hx0, map_zero, Pi.zero_apply]
    have hnorm0 : 0 < ‖x 0‖ := norm_pos_iff.mpr hx0_ne
    rw [Metric.isBounded_range_iff] at hbdd
    obtain ⟨B, hB⟩ := hbdd
    have hγ_lt : (0 : ℝ) < -ω' - a := hω'
    obtain ⟨m, hm⟩ := cosOscEvol_unbounded_atTop_of_lt (ω := ω') (a := a) (γ := 0)
      ha.le hγ_lt ((B + ‖x 0‖) / ‖x 0‖)
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hm
    have hxm : ‖x (m : ℤ)‖ = cosOscEvol ω' a (m : ℤ) 0 * ‖x 0‖ := by
      rw [hx.eq_evolOp hA (m : ℤ) 0,
        evolOp_scalarSystem_of_fundamental hne (fun j ↦ (cosOscEvol_pos ω' a j 0).ne')
          (fun j ↦ cosOscEvol_add_one_left ω' a j 0),
        toEuclideanLin_scalarSystem_apply]
      have hdiv : cosOscEvol ω' a (m : ℤ) 0 / cosOscEvol ω' a 0 0 =
          cosOscEvol ω' a (m : ℤ) 0 := by simp
      rw [hdiv, norm_smul, Real.norm_eq_abs, abs_of_pos (cosOscEvol_pos ω' a _ 0)]
    have hd := hB (m : ℤ) 0
    rw [dist_eq_norm] at hd
    have hle : ‖x (m : ℤ)‖ ≤ B + ‖x 0‖ := by linarith [norm_sub_norm_le (x m) (x 0)]
    have hgt : B + ‖x 0‖ < cosOscEvol ω' a (m : ℤ) 0 * ‖x 0‖ :=
      (div_lt_iff₀ hnorm0).mp hm
    linarith
  exact ⟨hsNED, hUSP⟩

private lemma cosOsc_fwd_lower_bounds {ω' a α β θ ν K : ℝ}
    (hB : HasDichotomyBounds expGrowthRate (scalarSystem (cosOscStep ω' a))
      (fun _ ↦ 1) K α β θ ν) :
    -ω' + a ≤ α ∧ 2 * a ≤ θ := by
  have hne : ∀ m : ℤ, cosOscStep ω' a m ≠ 0 := cosOscStep_ne_zero ω' a
  rw [hasDichotomyBounds_iff] at hB
  rcases hB with ⟨_, hK, hfwd, _⟩
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hle : ∀ k n : ℤ, n ≤ k →
      Real.exp (-0 * ((k : ℝ) - (n : ℝ))) * cosOscEvol ω' a k n ≤
        K * Real.exp (α * ((k : ℝ) - (n : ℝ))) * Real.exp (θ * |(n : ℝ)|) := by
    intro k n hnk
    have hf := hfwd k n hnk
    have hcos_div : cosOscEvol ω' a k 0 / cosOscEvol ω' a n 0 = cosOscEvol ω' a k n := by
      rw [div_eq_iff (cosOscEvol_ne_zero ω' a n 0), cosOscEvol_comp]
    rw [mul_one, ← evolOp_of_le _ hnk,
      norm_evolOp_scalarSystem_of_fundamental hne (fun m ↦ cosOscEvol_pos ω' a m 0)
        (fun m ↦ cosOscEvol_add_one_left ω' a m 0),
      hcos_div, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign] at hf
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using hf
  exact ⟨by linarith [le_alpha_of_cosOsc_fwd hK0 hle], two_mul_le_theta_of_cosOsc_fwd hK0 hle⟩

private lemma cosOsc_bwd_lower_bounds {ω' a α β θ ν K : ℝ}
    (hB : HasDichotomyBounds expGrowthRate (scalarSystem (cosOscStep ω' a))
      (fun _ ↦ 0) K α β θ ν) :
    β ≤ -ω' - a ∧ 2 * a ≤ ν := by
  have hne : ∀ m : ℤ, cosOscStep ω' a m ≠ 0 := cosOscStep_ne_zero ω' a
  have hA : ∀ m : ℤ, IsUnit (scalarSystem (cosOscStep ω' a) m) := fun m ↦
    isUnit_scalarSystem (hne m)
  rw [hasDichotomyBounds_iff_evolOp hA] at hB
  rcases hB with ⟨_, hK, _, hbwd⟩
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hle : ∀ k n : ℤ, k ≤ n →
      Real.exp (-0 * ((k : ℝ) - (n : ℝ))) * cosOscEvol ω' a k n ≤
        K * Real.exp (β * ((k : ℝ) - (n : ℝ))) * Real.exp (ν * |(n : ℝ)|) := by
    intro k n hkn
    have hb := hbwd k n hkn
    have hcos_div : cosOscEvol ω' a k 0 / cosOscEvol ω' a n 0 = cosOscEvol ω' a k n := by
      rw [div_eq_iff (cosOscEvol_ne_zero ω' a n 0), cosOscEvol_comp]
    rw [sub_zero, mul_one,
      norm_evolOp_scalarSystem_of_fundamental hne (fun m ↦ cosOscEvol_pos ω' a m 0)
        (fun m ↦ cosOscEvol_add_one_left ω' a m 0),
      hcos_div, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign] at hb
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using hb
  exact ⟨by linarith [beta_le_of_cosOsc_bwd hK0 hle], two_mul_le_nu_of_cosOsc_bwd hK0 hle⟩

/-- Explicit computation of all four exponential dichotomy spectra of the scalar cosine-oscillation
system (`Example 3.10`) for `0 < a`:
`Σ_sNED = Σ_sNED^UPP = [-ω - a, -ω + a]`, `Σ_NED = [-ω - 3a, -ω + 3a]`, and `Σ_ED = ℝ`. -/
theorem cosOsc_spectra {ω a : ℝ} (ha : 0 < a) :
    sNmuSpectrum expGrowthRate (scalarSystem (cosOscStep ω a)) = Set.Icc (-ω - a) (-ω + a) ∧
      uppSNmuSpectrum expGrowthRate (scalarSystem (cosOscStep ω a)) =
        Set.Icc (-ω - a) (-ω + a) ∧
      nmuSpectrum expGrowthRate (scalarSystem (cosOscStep ω a)) =
        Set.Icc (-ω - 3 * a) (-ω + 3 * a) ∧
      muSpectrum expGrowthRate (scalarSystem (cosOscStep ω a)) = Set.univ := by
  have hs_sub : Set.Icc (-ω - a) (-ω + a) ⊆
      sNmuSpectrum expGrowthRate (scalarSystem (cosOscStep ω a)) := by
    rintro γ ⟨hlo, hhi⟩
    rw [mem_sNmuSpectrum_iff, weightedSystem_expGrowthRate_cosOsc, admitsSNMuD_iff]
    rintro ⟨P, hP⟩
    rcases eq_one_or_eq_zero_of_isInvariantProjector_fin_one hP.isInvariantProjector with
      rfl | rfl
    · rw [admitsSNMuDProj_iff] at hP
      rcases hP with ⟨α, β, θ, ν, hD⟩
      rw [admitsSNMuDWith_iff] at hD
      rcases hD with ⟨hα, _, _, _, K, hB⟩
      have := (cosOsc_fwd_lower_bounds hB).1
      linarith
    · rw [admitsSNMuDProj_iff] at hP
      rcases hP with ⟨α, β, θ, ν, hD⟩
      rw [admitsSNMuDWith_iff] at hD
      rcases hD with ⟨_, hβ, _, _, K, hB⟩
      have := (cosOsc_bwd_lower_bounds hB).1
      linarith
  have hupp_sub : uppSNmuSpectrum expGrowthRate (scalarSystem (cosOscStep ω a)) ⊆
      Set.Icc (-ω - a) (-ω + a) := by
    intro γ hγ
    rw [Set.mem_Icc]
    by_contra! h_out
    rw [mem_uppSNmuSpectrum_iff, weightedSystem_expGrowthRate_cosOsc] at hγ
    by_cases hge : -ω - a ≤ γ
    · have hgt : -ω + a < γ := h_out hge
      obtain ⟨hsD, hUSP⟩ := cosOsc_admits_one_and_usp (ω' := ω + γ) ha (by linarith)
      have hProj : AdmitsSNMuDProj expGrowthRate (scalarSystem (cosOscStep (ω + γ) a))
          (fun _ ↦ 1) := admitsSNMuDProj_iff.mpr ⟨-(ω + γ) + a, 1, 2 * a, 0, hsD⟩
      exact hγ ⟨admitsSNMuD_iff.mpr ⟨fun _ ↦ 1, hProj⟩,
        (upp_and_splitting_of_sNmuD_of_usp hProj hUSP).2.2.2.2⟩
    · have hlt : γ < -ω - a := not_le.mp hge
      obtain ⟨hsD, hUSP⟩ := cosOsc_admits_zero_and_usp (ω' := ω + γ) ha (by linarith)
      have hProj : AdmitsSNMuDProj expGrowthRate (scalarSystem (cosOscStep (ω + γ) a))
          (fun _ ↦ 0) := admitsSNMuDProj_iff.mpr ⟨-1, -(ω + γ) - a, 0, 2 * a, hsD⟩
      exact hγ ⟨admitsSNMuD_iff.mpr ⟨fun _ ↦ 0, hProj⟩,
        (upp_and_splitting_of_sNmuD_of_usp hProj hUSP).2.2.2.2⟩
  obtain ⟨hinc1, _, _⟩ := spectrum_inclusions expGrowthRate (scalarSystem (cosOscStep ω a))
  have hs_eq : sNmuSpectrum expGrowthRate (scalarSystem (cosOscStep ω a)) =
      Set.Icc (-ω - a) (-ω + a) :=
    Set.Subset.antisymm (Set.Subset.trans hinc1 hupp_sub) hs_sub
  have hupp_eq : uppSNmuSpectrum expGrowthRate (scalarSystem (cosOscStep ω a)) =
      Set.Icc (-ω - a) (-ω + a) :=
    Set.Subset.antisymm hupp_sub (Set.Subset.trans hs_sub hinc1)
  have hnmu_eq : nmuSpectrum expGrowthRate (scalarSystem (cosOscStep ω a)) =
      Set.Icc (-ω - 3 * a) (-ω + 3 * a) := by
    ext γ
    rw [mem_nmuSpectrum_iff, weightedSystem_expGrowthRate_cosOsc, Set.mem_Icc]
    constructor
    · intro hnot
      by_contra! h_out
      by_cases hge : -ω - 3 * a ≤ γ
      · have hgt : -ω + 3 * a < γ := h_out hge
        obtain ⟨hsD, _⟩ := cosOsc_admits_one_and_usp (ω' := ω + γ) ha (by linarith)
        rw [admitsSNMuDWith_iff] at hsD
        rcases hsD with ⟨hα, hβ, hθ, hν, K, hB⟩
        exact hnot (admitsNMuD_iff.mpr ⟨fun _ ↦ 1, admitsNMuDProj_iff.mpr
          ⟨-(ω + γ) + a, 1, 2 * a, 0,
            admitsNMuDWith_iff.mpr ⟨hα, hβ, hθ, hν, by linarith, by linarith, K, hB⟩⟩⟩)
      · have hlt : γ < -ω - 3 * a := not_le.mp hge
        obtain ⟨hsD, _⟩ := cosOsc_admits_zero_and_usp (ω' := ω + γ) ha (by linarith)
        rw [admitsSNMuDWith_iff] at hsD
        rcases hsD with ⟨hα, hβ, hθ, hν, K, hB⟩
        exact hnot (admitsNMuD_iff.mpr ⟨fun _ ↦ 0, admitsNMuDProj_iff.mpr
          ⟨-1, -(ω + γ) - a, 0, 2 * a,
            admitsNMuDWith_iff.mpr ⟨hα, hβ, hθ, hν, by linarith, by linarith, K, hB⟩⟩⟩)
    · rintro ⟨hlo, hhi⟩ hnmu
      rw [admitsNMuD_iff] at hnmu
      rcases hnmu with ⟨P, hP⟩
      rcases eq_one_or_eq_zero_of_isInvariantProjector_fin_one
          hP.to_admitsSNMuDProj.isInvariantProjector with rfl | rfl
      · rw [admitsNMuDProj_iff] at hP
        rcases hP with ⟨α, β, θ, ν, hD⟩
        rw [admitsNMuDWith_iff] at hD
        rcases hD with ⟨_, _, _, _, hαθ, _, K, hB⟩
        obtain ⟨h1, h2⟩ := cosOsc_fwd_lower_bounds hB
        linarith
      · rw [admitsNMuDProj_iff] at hP
        rcases hP with ⟨α, β, θ, ν, hD⟩
        rw [admitsNMuDWith_iff] at hD
        rcases hD with ⟨_, _, _, _, _, hβν, K, hB⟩
        obtain ⟨h1, h2⟩ := cosOsc_bwd_lower_bounds hB
        linarith
  have hmu_eq : muSpectrum expGrowthRate (scalarSystem (cosOscStep ω a)) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro γ
    rw [mem_muSpectrum_iff, weightedSystem_expGrowthRate_cosOsc, admitsMuD_iff]
    rintro ⟨P, hP⟩
    rcases eq_one_or_eq_zero_of_isInvariantProjector_fin_one
        hP.to_admitsNMuDProj.to_admitsSNMuDProj.isInvariantProjector with rfl | rfl
    · rw [admitsMuDProj_iff] at hP
      rcases hP with ⟨α, β, hD⟩
      rw [admitsMuDWith_iff] at hD
      rcases hD with ⟨_, _, K, hB⟩
      have h2 := (cosOsc_fwd_lower_bounds hB).2
      linarith
    · rw [admitsMuDProj_iff] at hP
      rcases hP with ⟨α, β, hD⟩
      rw [admitsMuDWith_iff] at hD
      rcases hD with ⟨_, _, K, hB⟩
      have h2 := (cosOsc_bwd_lower_bounds hB).2
      linarith
  exact ⟨hs_eq, hupp_eq, hnmu_eq, hmu_eq⟩

/-- Scalar step multiplier `fourSpectraStep n = exp(-4(|n + 1| - |n|)) * cosOscStep 0 1 n` whose
four exponential dichotomy spectra (`expGrowthRate`) are all pairwise strictly distinct
(`Remark 3.11`, `Newintroresumida.tex:823–827`). -/
noncomputable def fourSpectraStep (n : ℤ) : ℝ :=
  Real.exp (-4 * (|((n + 1 : ℤ) : ℝ)| - |(n : ℝ)|)) * cosOscStep 0 1 n

/-- Fundamental solution `X(n) = exp(-4|n|) * cosOscEvol 0 1 n 0` of `fourSpectraStep`. -/
noncomputable def fourSpectraFund (n : ℤ) : ℝ :=
  Real.exp (-4 * |(n : ℝ)|) * cosOscEvol 0 1 n 0

private lemma fourSpectraFund_step (n : ℤ) :
    fourSpectraFund (n + 1) = fourSpectraStep n * fourSpectraFund n := by
  dsimp only [fourSpectraFund, fourSpectraStep]
  have hstep := cosOscEvol_add_one_left 0 1 n 0
  calc Real.exp (-4 * |((n + 1 : ℤ) : ℝ)|) * cosOscEvol 0 1 (n + 1) 0
      = (Real.exp (-4 * (|((n + 1 : ℤ) : ℝ)| - |(n : ℝ)|)) * Real.exp (-4 * |(n : ℝ)|)) *
          (cosOscStep 0 1 n * cosOscEvol 0 1 n 0) := by
            rw [← Real.exp_add, hstep]
            congr 2
            ring
    _ = (Real.exp (-4 * (|((n + 1 : ℤ) : ℝ)| - |(n : ℝ)|)) * cosOscStep 0 1 n) *
          (Real.exp (-4 * |(n : ℝ)|) * cosOscEvol 0 1 n 0) := by ring

/-- Concrete verification of Remark 3.11 (`Newintroresumida.tex:823–827`): on a single system
(`scalarSystem fourSpectraStep` with `expGrowthRate`), all four dichotomy spectra are strictly
ordered (`Σ_sNED ⊂ Σ_sNED^UPP ⊂ Σ_NED ⊂ Σ_ED`). -/
theorem fourSpectraStep_strict_chain :
    sNmuSpectrum expGrowthRate (scalarSystem fourSpectraStep) = ∅ ∧
      uppSNmuSpectrum expGrowthRate (scalarSystem fourSpectraStep) = Set.Ioo (-3) 3 ∧
      muSpectrum expGrowthRate (scalarSystem fourSpectraStep) = Set.univ ∧
      sNmuSpectrum expGrowthRate (scalarSystem fourSpectraStep) ⊂
        uppSNmuSpectrum expGrowthRate (scalarSystem fourSpectraStep) ∧
      uppSNmuSpectrum expGrowthRate (scalarSystem fourSpectraStep) ⊂
        nmuSpectrum expGrowthRate (scalarSystem fourSpectraStep) ∧
      nmuSpectrum expGrowthRate (scalarSystem fourSpectraStep) ⊂
        muSpectrum expGrowthRate (scalarSystem fourSpectraStep) := by
  have hne : ∀ m : ℤ, fourSpectraStep m ≠ 0 := fun m ↦
    mul_ne_zero (Real.exp_pos _).ne' (cosOscStep_ne_zero 0 1 m)
  have hpos : ∀ m : ℤ, 0 < fourSpectraFund m := fun m ↦
    mul_pos (Real.exp_pos _) (cosOscEvol_pos 0 1 m 0)
  have hA : ∀ m : ℤ, IsUnit (scalarSystem fourSpectraStep m) := fun m ↦
    isUnit_scalarSystem (hne m)
  have hevol : ∀ k n : ℤ,
      ‖evolOp (scalarSystem fourSpectraStep) k n‖ =
        Real.exp (-4 * (|(k : ℝ)| - |(n : ℝ)|)) * cosOscEvol 0 1 k n := by
    intro k n
    rw [norm_evolOp_scalarSystem_of_fundamental hne hpos fourSpectraFund_step k n]
    dsimp only [fourSpectraFund]
    have hcos : cosOscEvol 0 1 k 0 / cosOscEvol 0 1 n 0 = cosOscEvol 0 1 k n := by
      rw [div_eq_iff (cosOscEvol_ne_zero 0 1 n 0), cosOscEvol_comp]
    rw [mul_div_mul_comm, ← Real.exp_sub, hcos]
    congr 2
    ring
  have h_one : ∀ γ : ℝ, -3 < γ →
      AdmitsSNMuDProj expGrowthRate
        (weightedSystem expGrowthRate γ (scalarSystem fourSpectraStep)) (fun _ ↦ 1) := by
    intro γ hγ
    refine admitsSNMuDProj_iff.mpr ⟨-3 - γ, 1, 10, 0, admitsSNMuDWith_iff.mpr
      ⟨by linarith, one_pos, by norm_num, le_rfl, Real.exp 2,
        hasDichotomyBounds_one_of_fwd (Real.one_le_exp (by norm_num)) (fun k n hnk ↦ ?_) 1 0⟩⟩
    rw [fwdEvol_weightedSystem _ γ _ hnk, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (expGrowthRate.div_pos k n) _),
      ← evolOp_of_le _ hnk, hevol k n, expGrowthRate_div_rpow, expGrowthRate_div_rpow,
      expGrowthRate_rpow_intSign]
    have hcos_le := cosOscEvol_le_of_le (ω := 0) zero_le_one hnk
    have habs_le : -4 * (|(k : ℝ)| - |(n : ℝ)|) ≤ -4 * ((k : ℝ) - (n : ℝ)) + 8 * |(n : ℝ)| := by
      linarith [le_abs_self (k : ℝ), neg_le_abs (n : ℝ)]
    have h1 : Real.exp (-4 * (|(k : ℝ)| - |(n : ℝ)|)) ≤
        Real.exp (-4 * ((k : ℝ) - (n : ℝ)) + 8 * |(n : ℝ)|) := Real.exp_le_exp.mpr habs_le
    calc Real.exp (-γ * ((k : ℝ) - (n : ℝ))) *
          (Real.exp (-4 * (|(k : ℝ)| - |(n : ℝ)|)) * cosOscEvol 0 1 k n)
        ≤ Real.exp (-γ * ((k : ℝ) - (n : ℝ))) *
            (Real.exp (-4 * ((k : ℝ) - (n : ℝ)) + 8 * |(n : ℝ)|) *
              (Real.exp (2 * 1) * Real.exp ((-0 + 1) * ((k : ℝ) - (n : ℝ))) *
                Real.exp ((2 * 1) * |(n : ℝ)|))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 hcos_le (cosOscEvol_pos 0 1 k n).le (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp 2 * Real.exp ((-3 - γ) * ((k : ℝ) - (n : ℝ))) *
            Real.exp (10 * |(n : ℝ)|) := by
          simp only [ ← Real.exp_add]
          congr 1
          ring
  have h_zero : ∀ γ : ℝ, γ < 3 →
      AdmitsSNMuDProj expGrowthRate
        (weightedSystem expGrowthRate γ (scalarSystem fourSpectraStep)) (fun _ ↦ 0) := by
    intro γ hγ
    have hAγ : ∀ i : ℤ,
        IsUnit (weightedSystem expGrowthRate γ (scalarSystem fourSpectraStep) i) :=
      fun i ↦ isUnit_weightedSystem_iff.mpr (hA i)
    refine admitsSNMuDProj_iff.mpr ⟨-1, 3 - γ, 0, 10, admitsSNMuDWith_iff.mpr
      ⟨by norm_num, by linarith, le_rfl, by norm_num, Real.exp 2,
        hasDichotomyBounds_zero_of_bwd hAγ (Real.one_le_exp (by norm_num))
          (fun k n hkn ↦ ?_) (-1) 0⟩⟩
    rw [evolOp_weightedSystem _ γ hA k n, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (expGrowthRate.div_pos k n) _),
      hevol k n, expGrowthRate_div_rpow, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign]
    have hcos_le := cosOscEvol_le_of_ge (ω := 0) zero_le_one hkn
    have habs_le : -4 * (|(k : ℝ)| - |(n : ℝ)|) ≤ 4 * ((k : ℝ) - (n : ℝ)) + 8 * |(n : ℝ)| := by
      linarith [neg_le_abs (k : ℝ), le_abs_self (n : ℝ)]
    have h1 : Real.exp (-4 * (|(k : ℝ)| - |(n : ℝ)|)) ≤
        Real.exp (4 * ((k : ℝ) - (n : ℝ)) + 8 * |(n : ℝ)|) := Real.exp_le_exp.mpr habs_le
    calc Real.exp (-γ * ((k : ℝ) - (n : ℝ))) *
          (Real.exp (-4 * (|(k : ℝ)| - |(n : ℝ)|)) * cosOscEvol 0 1 k n)
        ≤ Real.exp (-γ * ((k : ℝ) - (n : ℝ))) *
            (Real.exp (4 * ((k : ℝ) - (n : ℝ)) + 8 * |(n : ℝ)|) *
              (Real.exp (2 * 1) * Real.exp ((-0 - 1) * ((k : ℝ) - (n : ℝ))) *
                Real.exp ((2 * 1) * |(n : ℝ)|))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 hcos_le (cosOscEvol_pos 0 1 k n).le (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp 2 * Real.exp ((3 - γ) * ((k : ℝ) - (n : ℝ))) *
            Real.exp (10 * |(n : ℝ)|) := by
          simp only [← Real.exp_add]
          congr 1
          ring
  have hf_lower : ∀ γ K α β θ ν : ℝ,
      HasDichotomyBounds expGrowthRate
        (weightedSystem expGrowthRate γ (scalarSystem fourSpectraStep))
        (fun _ ↦ 1) K α β θ ν → -3 - γ ≤ α ∧ 2 ≤ θ := by
    intro γ K α β θ ν hB
    rw [hasDichotomyBounds_iff] at hB
    rcases hB with ⟨_, hK, hfwd, _⟩
    have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hle : ∀ k n : ℤ, n ≤ k →
        Real.exp (-γ * ((k : ℝ) - (n : ℝ))) * cosOscEvol 4 1 k n ≤
          K * Real.exp (α * ((k : ℝ) - (n : ℝ))) * Real.exp (θ * |(n : ℝ)|) := by
      intro k n hnk
      have hf := hfwd k n hnk
      rw [mul_one, fwdEvol_weightedSystem _ γ _ hnk, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (expGrowthRate.div_pos k n) _),
        ← evolOp_of_le _ hnk, hevol k n, expGrowthRate_div_rpow, expGrowthRate_div_rpow,
        expGrowthRate_rpow_intSign] at hf
      have hge_cos : cosOscEvol 4 1 k n ≤
          Real.exp (-4 * (|(k : ℝ)| - |(n : ℝ)|)) * cosOscEvol 0 1 k n := by
        rw [cosOscEvol_eq, cosOscEvol_eq, ← Real.exp_add, Real.exp_le_exp]
        have htri : |(k : ℝ)| - |(n : ℝ)| ≤ (k : ℝ) - (n : ℝ) := by
          have hsub : (0 : ℝ) ≤ (k : ℝ) - (n : ℝ) := sub_nonneg.mpr (Int.cast_le.mpr hnk)
          have h1 := abs_sub_abs_le_abs_sub (k : ℝ) (n : ℝ)
          rwa [abs_of_nonneg hsub] at h1
        linarith
      exact le_trans
        (mul_le_mul_of_nonneg_left hge_cos (Real.exp_pos _).le) hf
    have h1 := le_alpha_of_cosOsc_fwd hK0 hle
    have h2 := two_mul_le_theta_of_cosOsc_fwd hK0 hle
    exact ⟨by linarith, by linarith⟩
  have hb_lower : ∀ γ K α β θ ν : ℝ,
      HasDichotomyBounds expGrowthRate
        (weightedSystem expGrowthRate γ (scalarSystem fourSpectraStep))
        (fun _ ↦ 0) K α β θ ν → β ≤ 3 - γ ∧ 2 ≤ ν := by
    intro γ K α β θ ν hB
    have hAγ : ∀ i : ℤ,
        IsUnit (weightedSystem expGrowthRate γ (scalarSystem fourSpectraStep) i) :=
      fun i ↦ isUnit_weightedSystem_iff.mpr (hA i)
    rw [hasDichotomyBounds_iff_evolOp hAγ] at hB
    rcases hB with ⟨_, hK, _, hbwd⟩
    have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hle : ∀ k n : ℤ, k ≤ n →
        Real.exp (-γ * ((k : ℝ) - (n : ℝ))) * cosOscEvol (-4) 1 k n ≤
          K * Real.exp (β * ((k : ℝ) - (n : ℝ))) * Real.exp (ν * |(n : ℝ)|) := by
      intro k n hkn
      have hb := hbwd k n hkn
      rw [sub_zero, mul_one, evolOp_weightedSystem _ γ hA k n, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (expGrowthRate.div_pos k n) _),
        hevol k n, expGrowthRate_div_rpow, expGrowthRate_div_rpow,
        expGrowthRate_rpow_intSign] at hb
      have hge_cos : cosOscEvol (-4) 1 k n ≤
          Real.exp (-4 * (|(k : ℝ)| - |(n : ℝ)|)) * cosOscEvol 0 1 k n := by
        rw [cosOscEvol_eq, cosOscEvol_eq, ← Real.exp_add, Real.exp_le_exp]
        have htri : |(k : ℝ)| - |(n : ℝ)| ≤ (n : ℝ) - (k : ℝ) := by
          have hsub : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Int.cast_le.mpr hkn)
          have h1 := abs_sub_abs_le_abs_sub (k : ℝ) (n : ℝ)
          rwa [abs_sub_comm, abs_of_nonneg hsub] at h1
        linarith
      exact le_trans
        (mul_le_mul_of_nonneg_left hge_cos (Real.exp_pos _).le) hb
    have h1 := beta_le_of_cosOsc_bwd hK0 hle
    have h2 := two_mul_le_nu_of_cosOsc_bwd hK0 hle
    exact ⟨by linarith, by linarith⟩
  have hs_empty : sNmuSpectrum expGrowthRate (scalarSystem fourSpectraStep) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro γ hγ
    rw [mem_sNmuSpectrum_iff] at hγ
    by_cases hgt : -3 < γ
    · exact hγ (admitsSNMuD_iff.mpr ⟨fun _ ↦ 1, h_one γ hgt⟩)
    · exact hγ (admitsSNMuD_iff.mpr ⟨fun _ ↦ 0, h_zero γ (by linarith)⟩)
  have hupp_eq : uppSNmuSpectrum expGrowthRate (scalarSystem fourSpectraStep) =
      Set.Ioo (-3) 3 := by
    ext γ
    rw [mem_uppSNmuSpectrum_iff, Set.mem_Ioo]
    constructor
    · intro hnot
      by_contra! h_out
      by_cases hlo : -3 < γ
      · have hge3 : 3 ≤ γ := h_out hlo
        have hnot0 : ¬ AdmitsSNMuDProj expGrowthRate
            (weightedSystem expGrowthRate γ (scalarSystem fourSpectraStep)) (fun _ ↦ 0) := by
          intro h0
          rw [admitsSNMuDProj_iff] at h0
          rcases h0 with ⟨α, β, θ, ν, hD⟩
          rw [admitsSNMuDWith_iff] at hD
          rcases hD with ⟨_, hβ, _, _, K, hB⟩
          have := (hb_lower γ K α β θ ν hB).1
          linarith
        refine hnot ⟨admitsSNMuD_iff.mpr ⟨fun _ ↦ 1, h_one γ hlo⟩,
          hasUPP_iff.mpr fun P Q hP hQ ↦ ?_⟩
        have hP1 := (eq_one_or_eq_zero_of_isInvariantProjector_fin_one
          hP.isInvariantProjector).resolve_right fun hP0 ↦ hnot0 (hP0 ▸ hP)
        have hQ1 := (eq_one_or_eq_zero_of_isInvariantProjector_fin_one
          hQ.isInvariantProjector).resolve_right fun hQ0 ↦ hnot0 (hQ0 ▸ hQ)
        rw [hP1, hQ1]
      · have hle_neg3 : γ ≤ -3 := not_lt.mp hlo
        have hnot1 : ¬ AdmitsSNMuDProj expGrowthRate
            (weightedSystem expGrowthRate γ (scalarSystem fourSpectraStep)) (fun _ ↦ 1) := by
          intro h1
          rw [admitsSNMuDProj_iff] at h1
          rcases h1 with ⟨α, β, θ, ν, hD⟩
          rw [admitsSNMuDWith_iff] at hD
          rcases hD with ⟨hα, _, _, _, K, hB⟩
          have := (hf_lower γ K α β θ ν hB).1
          linarith
        refine hnot ⟨admitsSNMuD_iff.mpr ⟨fun _ ↦ 0, h_zero γ (by linarith)⟩,
          hasUPP_iff.mpr fun P Q hP hQ ↦ ?_⟩
        have hP0 := (eq_one_or_eq_zero_of_isInvariantProjector_fin_one
          hP.isInvariantProjector).resolve_left fun hP1 ↦ hnot1 (hP1 ▸ hP)
        have hQ0 := (eq_one_or_eq_zero_of_isInvariantProjector_fin_one
          hQ.isInvariantProjector).resolve_left fun hQ1 ↦ hnot1 (hQ1 ▸ hQ)
        rw [hP0, hQ0]
    · rintro ⟨hlo, hhi⟩ ⟨_, hupp⟩
      have heq := congrFun (congrFun (congrFun
        (hasUPP_iff.mp hupp _ _ (h_one γ hlo) (h_zero γ hhi)) 0) 0) 0
      norm_num at heq
  have hmu_univ : muSpectrum expGrowthRate (scalarSystem fourSpectraStep) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro γ
    rw [mem_muSpectrum_iff, admitsMuD_iff]
    rintro ⟨P, hP⟩
    rcases eq_one_or_eq_zero_of_isInvariantProjector_fin_one
        hP.to_admitsNMuDProj.to_admitsSNMuDProj.isInvariantProjector with rfl | rfl
    · rw [admitsMuDProj_iff] at hP
      rcases hP with ⟨α, β, hD⟩
      rw [admitsMuDWith_iff] at hD
      rcases hD with ⟨_, _, K, hB⟩
      have := (hf_lower γ K α β 0 0 hB).2
      linarith
    · rw [admitsMuDProj_iff] at hP
      rcases hP with ⟨α, β, hD⟩
      rw [admitsMuDWith_iff] at hD
      rcases hD with ⟨_, _, K, hB⟩
      have := (hb_lower γ K α β 0 0 hB).2
      linarith
  have hBG : HasBoundedGrowthWith expGrowthRate 2 (Real.exp 2) 5
      (scalarSystem fourSpectraStep) := by
    rw [expGrowthRate_boundedGrowth_iff_multiplicative hA (by norm_num)
      (Real.one_le_exp (by norm_num)) (by norm_num)]
    intro k n
    rw [hevol k n, Real.rpow_def_of_pos (Real.exp_pos 5),
      Real.rpow_def_of_pos (Real.exp_pos 2), Real.log_exp, Real.log_exp]
    have hcos_g := cosOscEvol_le_growth_of_nonneg (ω := 0) (a := 1) le_rfl zero_le_one k n
    have habs_g : -4 * (|(k : ℝ)| - |(n : ℝ)|) ≤ 4 * |(k : ℝ) - (n : ℝ)| := by
      have h1 := abs_sub_abs_le_abs_sub (n : ℝ) (k : ℝ)
      rw [abs_sub_comm] at h1
      linarith
    calc Real.exp (-4 * (|(k : ℝ)| - |(n : ℝ)|)) * cosOscEvol 0 1 k n
        ≤ Real.exp (4 * |(k : ℝ) - (n : ℝ)|) *
            (Real.exp (2 * 1) * Real.exp ((0 + 1) * |(k : ℝ) - (n : ℝ)|) *
              Real.exp (2 * 1 * |(n : ℝ)|)) :=
          mul_le_mul (Real.exp_le_exp.mpr habs_g) hcos_g
            (cosOscEvol_pos 0 1 k n).le (Real.exp_pos _).le
      _ = Real.exp 2 * Real.exp (5 * |(k : ℝ) - (n : ℝ)|) * Real.exp (2 * |(n : ℝ)|) := by
          simp only [← Real.exp_add]
          congr 1
          ring
  obtain ⟨hinc1, hinc2, hinc3⟩ :=
    spectrum_inclusions expGrowthRate (scalarSystem fourSpectraStep)
  refine ⟨hs_empty, hupp_eq, hmu_univ, ?_, ?_, ?_⟩
  · refine Set.ssubset_iff_subset_ne.mpr ⟨hinc1, ?_⟩
    rw [hs_empty, hupp_eq]
    intro heq
    have h0 : (0 : ℝ) ∈ Set.Ioo (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
    rw [← heq] at h0
    exact Set.notMem_empty 0 h0
  · refine Set.ssubset_iff_subset_ne.mpr ⟨hinc2, ?_⟩
    intro heq
    have hcl : Set.Icc (-3 : ℝ) 3 ⊆
        nmuSpectrum expGrowthRate (scalarSystem fourSpectraStep) := by
      rw [← closure_Ioo (by norm_num : (-3 : ℝ) ≠ 3)]
      refine (isClosed_spectra expGrowthRate
        (scalarSystem fourSpectraStep)).2.1.closure_subset_iff.mpr ?_
      rwa [← hupp_eq]
    have hmem : (3 : ℝ) ∈ Set.Ioo (-3 : ℝ) 3 := by
      rw [← hupp_eq, heq]
      exact hcl ⟨by norm_num, le_rfl⟩
    rw [Set.mem_Ioo] at hmem
    linarith
  · refine Set.ssubset_iff_subset_ne.mpr ⟨hinc3, ?_⟩
    intro heq
    have hsub := nmuSpectrum_subset_Icc_of_boundedGrowth hBG
    have hmem : (8 : ℝ) ∈ Set.Icc (-(5 + 2) : ℝ) (5 + 2) := by
      apply hsub
      rw [heq, hmu_univ]
      trivial
    rw [Set.mem_Icc] at hmem
    linarith

/-! ### Dimension map on `ρ_sNμD^UPP(A)` (`Newintroresumida.tex:831–853`) -/

/-- Every `γ ∈ ρ_sNμD^UPP(A)` admits a unique `sNμD` invariant projector (`\label{772}(ii)`). -/
theorem existsUnique_proj_of_mem_uppSNmuResolvent {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} (hγ : γ ∈ uppSNmuResolvent μ A) :
    ∃! P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsSNMuDProj μ (weightedSystem μ γ A) P := by
  rw [mem_uppSNmuResolvent_iff] at hγ
  rcases hγ with ⟨hsD, hupp⟩
  rw [admitsSNMuD_iff] at hsD
  rcases hsD with ⟨P, hP⟩
  exact ⟨P, hP, fun Q hQ ↦ hasUPP_iff.mp hupp Q P hQ hP⟩

/-- The **dimension map** `dim : ρ_sNμD^UPP(A) → ℕ` mapping `γ` to the constant rank of the unique
invariant projector of `weightedSystem μ γ A` (`Definition 3.12`, `Newintroresumida.tex:831–833`).
-/
noncomputable def uppDimMap {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (γ : uppSNmuResolvent μ A) : ℕ :=
  ((existsUnique_proj_of_mem_uppSNmuResolvent γ.2).choose 0).rank

/-- Rank characterization of `uppDimMap`: if `P` is an `sNμD` projector for `γ ∈ ρ_sNμD^UPP(A)`,
then `uppDimMap μ A γ = (P n).rank` for every `n : ℤ`. -/
theorem uppDimMap_eq_rank {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (γ : uppSNmuResolvent μ A)
    (hP : AdmitsSNMuDProj μ (weightedSystem μ γ.1 A) P) (n : ℤ) :
    uppDimMap μ A γ = (P n).rank := by
  have hex := existsUnique_proj_of_mem_uppSNmuResolvent γ.2
  have heq : P = hex.choose := hex.choose_spec.2 P hP
  dsimp only [uppDimMap]
  rw [← heq]
  exact hP.isInvariantProjector.rank_eq 0 n

/-- Values of `uppDimMap` lie in `{0, 1, ..., d}`. -/
lemma uppDimMap_le {d : ℕ} (μ : DiscreteGrowthRate) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (γ : uppSNmuResolvent μ A) :
    uppDimMap μ A γ ≤ d := by
  let P := (existsUnique_proj_of_mem_uppSNmuResolvent γ.2).choose
  change (P 0).rank ≤ d
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  simpa [finrank_euclideanSpace_fin] using
    Submodule.finrank_le (LinearMap.range (Matrix.toEuclideanLin (P 0)))

/-- Local constancy of the dimension map on `ρ_sNμD^UPP(A)` (`Lemma 3.12`,
`Newintroresumida.tex:837–843`). -/
theorem isLocallyConstant_uppDimMap {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    IsLocallyConstant (uppDimMap μ A) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  have hPx := (existsUnique_proj_of_mem_uppSNmuResolvent x.2).choose_spec.1
  obtain ⟨ε, hε, hnhd⟩ := exists_nhds_admitsSNMuDProj_weightedSystem hPx
  refine ⟨Subtype.val ⁻¹' Set.Ioo (x.1 - ε) (x.1 + ε),
    isOpen_Ioo.preimage continuous_subtype_val, ⟨by linarith, by linarith⟩, fun y hy ↦ ?_⟩
  rw [uppDimMap_eq_rank y (hnhd y.1 hy) 0, uppDimMap_eq_rank x hPx 0]

/-- Constancy of `uppDimMap` on spectral gaps of `ρ_sNμD^UPP(A)`. -/
theorem uppDimMap_eq_of_connectedComponentIn_eq {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (x y : uppSNmuResolvent μ A)
    (hgap : connectedComponentIn (uppSNmuResolvent μ A) x.1 =
      connectedComponentIn (uppSNmuResolvent μ A) y.1) :
    uppDimMap μ A x = uppDimMap μ A y := by
  have hy_mem : y.1 ∈ connectedComponentIn (uppSNmuResolvent μ A) x.1 := by
    rw [hgap]
    exact mem_connectedComponentIn y.2
  rw [connectedComponentIn_eq_image x.2] at hy_mem
  rcases hy_mem with ⟨z, hz_cc, hzx⟩
  have hzy : z = y := Subtype.ext hzx
  subst hzy
  exact (isLocallyConstant_uppDimMap μ A).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent mem_connectedComponent hz_cc

/-! ### Subsection 3.2: consequences of the weighted USPP property -/

/-- System-level weighted USPP hypothesis (`Subsection 3.2`): every `(μ, γ)`-weighted system of
`A` satisfies `SatisfiesUSPPEquiv`. -/
def HasWeightedUSPP {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ γ : ℝ, SatisfiesUSPPEquiv μ (weightedSystem μ γ A)

@[grind =]
lemma hasWeightedUSPP_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    HasWeightedUSPP μ A ↔ ∀ γ : ℝ, SatisfiesUSPPEquiv μ (weightedSystem μ γ A) := by rfl

/-- The global `USPPConjecture` implies `HasWeightedUSPP μ A` for every `d ≥ 1`. -/
lemma hasWeightedUSPP_of_usppConjecture {d : ℕ} [NeZero d] (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (h : USPPConjecture) :
    HasWeightedUSPP μ A :=
  fun γ ↦ usppConjecture_iff.mp h d μ (weightedSystem μ γ A)

/-- Manifold-splitting accessor for `HasWeightedUSPP` at any `γ ∈ ρ_sNμD^UPP(A)`. -/
theorem HasWeightedUSPP.im_and_ker {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : HasWeightedUSPP μ A)
    {γ : ℝ} (hγ : γ ∈ uppSNmuResolvent μ A)
    (hP : AdmitsSNMuDProj μ (weightedSystem μ γ A) P) :
    projectorImageManifold P = stableManifold (weightedSystem μ γ A) ∧
      projectorKerManifold P = unstableManifold (weightedSystem μ γ A) := by
  rcases mem_uppSNmuResolvent_iff.mp hγ with ⟨hγ1, hγ2⟩
  exact (satisfiesUSPPEquiv_iff.mp (h γ) hγ1).2 (Or.inr hγ2) P hP

/-- Non-vacuity of `HasWeightedUSPP` beyond `NμD`: every scalar cosine-oscillation system with
`0 < a` unconditionally satisfies `HasWeightedUSPP expGrowthRate`, even though `0 ∈ Σ_NED \ Σ_sNED`
when `2a < ω < 3a`. -/
theorem cosOsc_hasWeightedUSPP {ω a : ℝ} (ha : 0 < a) :
    HasWeightedUSPP expGrowthRate (scalarSystem (cosOscStep ω a)) := by
  intro γ
  rw [satisfiesUSPPEquiv_iff]
  intro hsAdmits
  have hnot_mem : γ ∉ Set.Icc (-ω - a) (-ω + a) := by
    rw [← (cosOsc_spectra ha).1, mem_sNmuSpectrum_iff, not_not]
    exact hsAdmits
  rw [Set.mem_Icc] at hnot_mem
  push Not at hnot_mem
  rw [weightedSystem_expGrowthRate_cosOsc]
  by_cases hge : -ω - a ≤ γ
  · have hgt : -ω + a < γ := hnot_mem hge
    obtain ⟨hsD, hUSP⟩ := cosOsc_admits_one_and_usp (ω' := ω + γ) ha (by linarith)
    have hP1 : AdmitsSNMuDProj expGrowthRate (scalarSystem (cosOscStep (ω + γ) a))
        (fun _ ↦ 1) := admitsSNMuDProj_iff.mpr ⟨-(ω + γ) + a, 1, 2 * a, 0, hsD⟩
    have hUPP := (upp_and_splitting_of_sNmuD_of_usp hP1 hUSP).2.2.2.2
    refine ⟨⟨fun _ ↦ hUPP, fun _ ↦ hUSP⟩, fun _ P hP ↦ ?_⟩
    have hsp := upp_and_splitting_of_sNmuD_of_usp hP hUSP
    exact ⟨hsp.1, hsp.2.1⟩
  · have hlt : γ < -ω - a := not_le.mp hge
    obtain ⟨hsD, hUSP⟩ := cosOsc_admits_zero_and_usp (ω' := ω + γ) ha (by linarith)
    have hP0 : AdmitsSNMuDProj expGrowthRate (scalarSystem (cosOscStep (ω + γ) a))
        (fun _ ↦ 0) := admitsSNMuDProj_iff.mpr ⟨-1, -(ω + γ) - a, 0, 2 * a, hsD⟩
    have hUPP := (upp_and_splitting_of_sNmuD_of_usp hP0 hUSP).2.2.2.2
    refine ⟨⟨fun _ ↦ hUPP, fun _ ↦ hUSP⟩, fun _ P hP ↦ ?_⟩
    have hsp := upp_and_splitting_of_sNmuD_of_usp hP hUSP
    exact ⟨hsp.1, hsp.2.1⟩


end Papers.arxiv_2501_04676
