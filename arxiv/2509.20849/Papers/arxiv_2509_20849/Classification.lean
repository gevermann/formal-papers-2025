module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki, "Classification of Lipschitz derivatives in terms
of semicontinuity and the Baire limit functions", arXiv:2509.20849 (v1),
https://arxiv.org/abs/2509.20849v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_20849.Defs
public import Papers.arxiv_2509_20849.FamilySemicontinuity

/-!
# Classification of Lipschitz Derivatives

This module formalizes Section 5 ("Classification of the Lipschitz derivatives") of Maslyuchenko
and Wójcicki, *Classification of Lipschitz derivatives in terms of semicontinuity and the Baire
limit functions* (`arXiv:2509.20849v1`, lines 721--906).

For a continuous map `f : X → Y`, the lower-envelope radius functionals `littleLipSupRadius f r`
are upper semicontinuous for `r > 0`, making `littleLipschitzDeriv f` `fSigmaSets`-lower
semicontinuous; dually, `bigLipInfRadius f r` is lower semicontinuous for `r > 0`, making
`localLipschitzConstant f` `fSigmaSets`-upper semicontinuous on metric domains. For arbitrary maps
between extended pseudometric spaces, `localLipschitzDeriv f` is always upper semicontinuous.
Consequently, the finiteness and infinity loci belong to their canonical Borel classes
($\mathcal{G}_{\delta\sigma}$, $\mathcal{F}_{\sigma\delta}$, $\mathcal{F}_\sigma$,
$\mathcal{G}_\delta$, open, and closed).

## Main declarations

- `Papers.arxiv_2509_20849.upperSemicontinuous_littleLipSupRadius`: upper semicontinuity of
  `Papers.arxiv_2509_20849.littleLipSupRadius f r` for continuous `f`.
- `Papers.arxiv_2509_20849.familyLowerSemicontinuous_fSigmaSets_littleLipschitzDeriv`:
  `fSigmaSets`-lower semicontinuity of `Papers.arxiv_2509_20849.littleLipschitzDeriv f` for
  continuous `f`.
- `Papers.arxiv_2509_20849.lowerSemicontinuous_bigLipInfRadius`: lower semicontinuity of
  `Papers.arxiv_2509_20849.bigLipInfRadius f r` for continuous `f`.
- `Papers.arxiv_2509_20849.familyUpperSemicontinuous_fSigmaSets_localLipschitzConstant`:
  `fSigmaSets`-upper semicontinuity of `TauCeti.localLipschitzConstant f` for continuous `f` on a
  metric domain.
- `Papers.arxiv_2509_20849.familyUpperSemicontinuous_openSets_localLipschitzDeriv`:
  `openSets`-upper semicontinuity of `TauCeti.localLipschitzDeriv f` for any map `f`.
- `Papers.arxiv_2509_20849.littleLipschitzSet_mem_gDeltaSigmaSets`,
  `Papers.arxiv_2509_20849.littleLipschitzInfSet_mem_fSigmaDeltaSets`,
  `Papers.arxiv_2509_20849.bigLipschitzSet_mem_fSigmaSets`,
  `Papers.arxiv_2509_20849.bigLipschitzInfSet_mem_gDeltaSets`,
  `Papers.arxiv_2509_20849.isGδ_bigLipschitzInfSet`: Borel classification of the finiteness and
  infinity loci $\ell(f)$, $\ell^\infty(f)$, $L(f)$, and $L^\infty(f)$ for continuous `f`.
- `Papers.arxiv_2509_20849.isOpen_localLipschitzSet`,
  `Papers.arxiv_2509_20849.isClosed_localLipschitzInfSet`: openness of $\mathbb{L}(f)$ and
  closedness of $\mathbb{L}^\infty(f)$ for any map `f`.
- `Papers.arxiv_2509_20849.localLipschitzDeriv_sqrt_abs_lt_top_of_ne_zero`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_sqrt_abs_zero`,
  `Papers.arxiv_2509_20849.localLipschitzInfSet_sqrt_abs`,
  `Papers.arxiv_2509_20849.localLipschitzSet_sqrt_abs`,
  `Papers.arxiv_2509_20849.bigLipschitzInfSet_sqrt_abs`,
  `Papers.arxiv_2509_20849.bigLipschitzSet_sqrt_abs`,
  `Papers.arxiv_2509_20849.littleLipschitzInfSet_sqrt_abs`,
  `Papers.arxiv_2509_20849.littleLipschitzSet_sqrt_abs`,
  `Papers.arxiv_2509_20849.localLipschitzInfSet_indicator_Ici`,
  `Papers.arxiv_2509_20849.localLipschitzSet_indicator_Ici`: nontrivial real-line witnesses on
  `x ↦ Real.sqrt |x|` and the discontinuous step function `Ici 0`.

## Source correspondence

- Paper: `arXiv:2509.20849v1`, Section 5 ("Classification of the Lipschitz derivatives",
  lines 721--906):
  - `\label{lem:lip_r_upperSC}`: `Papers.arxiv_2509_20849.upperSemicontinuous_littleLipSupRadius`.
  - `\label{thm:lip_Fs_lowerSC}`:
    `Papers.arxiv_2509_20849.familyLowerSemicontinuous_fSigmaSets_littleLipschitzDeriv`.
  - `\label{lem:Lip_r_lowerSC}`: `Papers.arxiv_2509_20849.lowerSemicontinuous_bigLipInfRadius`.
  - `\label{thm:Lip_Fs_upperSC}`:
    `Papers.arxiv_2509_20849.familyUpperSemicontinuous_fSigmaSets_localLipschitzConstant`.
  - `\label{thm:ILip_upperSC}`:
    `Papers.arxiv_2509_20849.familyUpperSemicontinuous_openSets_localLipschitzDeriv`.
  - `\label{prp:lL}`: `Papers.arxiv_2509_20849.littleLipschitzSet_mem_gDeltaSigmaSets`,
    `Papers.arxiv_2509_20849.littleLipschitzInfSet_mem_fSigmaDeltaSets`,
    `Papers.arxiv_2509_20849.bigLipschitzSet_mem_fSigmaSets`,
    `Papers.arxiv_2509_20849.bigLipschitzInfSet_mem_gDeltaSets`,
    `Papers.arxiv_2509_20849.isGδ_bigLipschitzInfSet`.
  - `\label{prp:IL}`: `Papers.arxiv_2509_20849.isOpen_localLipschitzSet`,
    `Papers.arxiv_2509_20849.isClosed_localLipschitzInfSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_20849

open Filter Set Topology TauCeti
open scoped ENNReal NNReal

section LittleLipClassification

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

/-- For a continuous map `f : X → Y` from a pseudometric space to an extended pseudometric space
and a radius `r : ℝ`, the lower-envelope radius functional
`Papers.arxiv_2509_20849.littleLipSupRadius f r` is upper semicontinuous. -/
theorem upperSemicontinuous_littleLipSupRadius {f : X → Y} (hf : Continuous f)
    (r : ℝ) : UpperSemicontinuous (littleLipSupRadius f r) := by
  intro x₀ c hc
  obtain ⟨a, hla, hac⟩ := exists_between hc
  have ha_pos : 0 < a := zero_le.trans_lt hla
  have ha_top : a ≠ ⊤ := ne_top_of_lt hac
  let γ : ℝ := a.toReal
  have hγ_pos : 0 < γ := ENNReal.toReal_pos ha_pos.ne' ha_top
  have hγ_eq : ENNReal.ofReal γ = a := ENNReal.ofReal_toReal ha_top
  rw [← hγ_eq] at hla hac
  rw [littleLipSupRadius_def] at hla
  rcases iInf_lt_iff.1 hla with ⟨ρ, hρ⟩
  rcases iInf_lt_iff.1 hρ with ⟨hρ_pos, hρ⟩
  rcases iInf_lt_iff.1 hρ with ⟨hρ_lt_r, hbig_lt⟩
  obtain ⟨a₁, hba₁, ha₁γ⟩ := exists_between hbig_lt
  have ha₁_top : a₁ ≠ ⊤ := ne_top_of_lt (ha₁γ.trans ENNReal.ofReal_lt_top)
  let γ₁ : ℝ := a₁.toReal
  have hγ₁_nonneg : 0 ≤ γ₁ := ENNReal.toReal_nonneg
  have hγ₁_lt : γ₁ < γ := by
    simpa [ENNReal.toReal_ofReal hγ_pos.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top ha₁γ
  have hba₁' : bigLipRadius f ρ x₀ < ENNReal.ofReal γ₁ := by
    rwa [ENNReal.ofReal_toReal ha₁_top]
  have hquot_lt : (γ₁ / γ) * ρ < ρ := by
    have hlt1 : γ₁ / γ < 1 := (div_lt_one hγ_pos).2 hγ₁_lt
    nlinarith
  obtain ⟨ρ₁, hquot_lt_ρ₁, hρ₁_lt_ρ⟩ := exists_between hquot_lt
  have hρ₁_pos : 0 < ρ₁ :=
    lt_of_le_of_lt (mul_nonneg (div_nonneg hγ₁_nonneg hγ_pos.le) hρ_pos.le) hquot_lt_ρ₁
  have hρ₁_lt_r : ρ₁ < r := hρ₁_lt_ρ.trans hρ_lt_r
  have hmul_lt : γ₁ * ρ < γ * ρ₁ := by
    calc
      γ₁ * ρ = γ * ((γ₁ / γ) * ρ) := by rw [← mul_assoc, mul_div_cancel₀ _ hγ_pos.ne']
      _ < γ * ρ₁ := mul_lt_mul_of_pos_left hquot_lt_ρ₁ hγ_pos
  let ε : ℝ := γ * ρ₁ - γ₁ * ρ
  have hε : 0 < ε := sub_pos.2 hmul_lt
  have hcont : ∀ᶠ x in 𝓝 x₀, edist (f x) (f x₀) < ENNReal.ofReal ε := by
    have ht := (hf.edist (continuous_const (y := f x₀))).tendsto x₀
    rw [edist_self] at ht
    exact ht.eventually (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.2 hε))
  filter_upwards [Metric.ball_mem_nhds x₀ (sub_pos.2 hρ₁_lt_ρ), hcont] with x hx_dist hx_edist
  have hbig_le : bigLipRadius f ρ₁ x ≤ ENNReal.ofReal γ := by
    rw [bigLipRadius_def]
    refine iSup₂_le fun u hu ↦ ?_
    have hu₀ : u ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball] at hu hx_dist ⊢
      exact (dist_triangle u x x₀).trans_lt (by linarith)
    have hfu₀ : edist (f u) (f x₀) ≤ ENNReal.ofReal (γ₁ * ρ) := by
      have hdiv : edist (f u) (f x₀) / ENNReal.ofReal ρ ≤ ENNReal.ofReal γ₁ := by
        refine le_trans ?_ hba₁'.le
        rw [bigLipRadius_def]
        exact le_iSup₂_of_le u hu₀ le_rfl
      rw [ENNReal.ofReal_mul hγ₁_nonneg]
      exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hρ_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).1 hdiv
    have hfu : edist (f u) (f x) ≤ ENNReal.ofReal γ * ENNReal.ofReal ρ₁ := by
      rw [← ENNReal.ofReal_mul hγ_pos.le]
      calc
        edist (f u) (f x) ≤ edist (f u) (f x₀) + edist (f x₀) (f x) := edist_triangle _ _ _
        _ = edist (f u) (f x₀) + edist (f x) (f x₀) := by rw [edist_comm (f x₀) (f x)]
        _ ≤ ENNReal.ofReal (γ₁ * ρ) + ENNReal.ofReal ε := add_le_add hfu₀ hx_edist.le
        _ = ENNReal.ofReal (γ * ρ₁) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hγ₁_nonneg hρ_pos.le) hε.le]
          simp [ε]
    exact ENNReal.div_le_of_le_mul hfu
  have hsup_le : littleLipSupRadius f r x ≤ bigLipRadius f ρ₁ x := by
    rw [littleLipSupRadius_def]
    exact (iInf₂_le ρ₁ hρ₁_pos).trans (iInf_le _ hρ₁_lt_r)
  exact (hsup_le.trans hbig_le).trans_lt hac

/-- For a continuous map `f : X → Y` from a pseudometric space to an extended pseudometric space,
the little Lipschitz derivative
`fun x ↦ (Papers.arxiv_2509_20849.littleLipschitzDeriv f x : EReal)` is `fSigmaSets`-lower
semicontinuous. -/
theorem familyLowerSemicontinuous_fSigmaSets_littleLipschitzDeriv
    {f : X → Y} (hf : Continuous f) :
    FamilyLowerSemicontinuous (fSigmaSets X)
      (fun x ↦ (littleLipschitzDeriv f x : EReal)) := by
  have heq : (fun x ↦ (littleLipschitzDeriv f x : EReal)) =
      fun x ↦ ((⨆ n : ℕ, littleLipSupRadius f (1 / (n + 1 : ℝ)) x : ℝ≥0∞) : EReal) := by
    ext x
    rw [littleLipschitzDeriv_eq_iSup_nat_littleLipSupRadius]
  rw [heq]
  exact familyLowerSemicontinuous_coe_ennreal_iSup
    fun n ↦ upperSemicontinuous_littleLipSupRadius hf (1 / (n + 1 : ℝ))

/-- For a continuous map `f : X → Y` from a pseudometric space to an extended pseudometric space
and a radius `r : ℝ`, the upper-envelope radius functional
`Papers.arxiv_2509_20849.bigLipInfRadius f r` is lower semicontinuous. -/
theorem lowerSemicontinuous_bigLipInfRadius {f : X → Y} (hf : Continuous f)
    (r : ℝ) : LowerSemicontinuous (bigLipInfRadius f r) := by
  intro x₀ c hc
  have hc_top : c ≠ ⊤ := ne_top_of_lt hc
  let γ : ℝ := c.toReal
  have hγ_nonneg : 0 ≤ γ := ENNReal.toReal_nonneg
  have hγ_eq : ENNReal.ofReal γ = c := ENNReal.ofReal_toReal hc_top
  rw [← hγ_eq] at hc
  rw [bigLipInfRadius_def] at hc
  rcases lt_iSup_iff.1 hc with ⟨ρ, hρ⟩
  rcases lt_iSup_iff.1 hρ with ⟨hρ_pos, hρ⟩
  rcases lt_iSup_iff.1 hρ with ⟨hρ_lt_r, hbig_gt⟩
  obtain ⟨a₁, hγa₁, ha₁_lt⟩ := exists_between hbig_gt
  have ha₁_top : a₁ ≠ ⊤ := ne_top_of_lt ha₁_lt
  let γ₁ : ℝ := a₁.toReal
  have hγ_lt_γ₁ : γ < γ₁ := by
    simpa [ENNReal.toReal_ofReal hγ_nonneg] using ENNReal.toReal_strict_mono ha₁_top hγa₁
  have hγ₁_pos : 0 < γ₁ := hγ_nonneg.trans_lt hγ_lt_γ₁
  have ha₁_lt' : ENNReal.ofReal γ₁ < bigLipRadius f ρ x₀ := by
    rwa [ENNReal.ofReal_toReal ha₁_top]
  rw [bigLipRadius_def] at ha₁_lt'
  rcases lt_iSup_iff.1 ha₁_lt' with ⟨u, hu⟩
  rcases lt_iSup_iff.1 hu with ⟨hu_ball, hu_gt⟩
  have hfu_gt : ENNReal.ofReal (γ₁ * ρ) < edist (f u) (f x₀) := by
    rw [ENNReal.ofReal_mul hγ₁_pos.le]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hρ_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 hu_gt
  obtain ⟨ρ₁, hρ_lt_ρ₁, hρ₁_lt_r, hmul_lt⟩ :
      ∃ ρ₁ : ℝ, ρ < ρ₁ ∧ ρ₁ < r ∧ γ * ρ₁ < γ₁ * ρ := by
    by_cases hγ0 : γ = 0
    · obtain ⟨ρ₁, h1, h2⟩ := exists_between hρ_lt_r
      exact ⟨ρ₁, h1, h2, by simpa [hγ0] using mul_pos hγ₁_pos hρ_pos⟩
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_nonneg (Ne.symm hγ0)
      have hρ_lt_quot : ρ < (γ₁ / γ) * ρ := by
        have h1 : 1 < γ₁ / γ := (one_lt_div hγ_pos).2 hγ_lt_γ₁
        nlinarith
      obtain ⟨ρ₁, h1, h2⟩ := exists_between (lt_min hρ_lt_r hρ_lt_quot)
      refine ⟨ρ₁, h1, lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩
      have hlt_q : ρ₁ < (γ₁ / γ) * ρ := lt_of_lt_of_le h2 (min_le_right _ _)
      calc
        γ * ρ₁ < γ * ((γ₁ / γ) * ρ) := mul_lt_mul_of_pos_left hlt_q hγ_pos
        _ = γ₁ * ρ := by rw [← mul_assoc, mul_div_cancel₀ _ hγ_pos.ne']
  have hρ₁_pos : 0 < ρ₁ := hρ_pos.trans hρ_lt_ρ₁
  let ε : ℝ := γ₁ * ρ - γ * ρ₁
  have hε : 0 < ε := sub_pos.2 hmul_lt
  have hcont : ∀ᶠ x in 𝓝 x₀, edist (f x) (f x₀) < ENNReal.ofReal ε := by
    have ht := (hf.edist (continuous_const (y := f x₀))).tendsto x₀
    rw [edist_self] at ht
    exact ht.eventually (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.2 hε))
  filter_upwards [Metric.ball_mem_nhds x₀ (sub_pos.2 hρ_lt_ρ₁), hcont] with x hx_dist hx_edist
  have hu_x : u ∈ Metric.ball x ρ₁ := by
    rw [Metric.mem_ball] at hu_ball hx_dist ⊢
    calc
      dist u x ≤ dist u x₀ + dist x₀ x := dist_triangle u x₀ x
      _ = dist u x₀ + dist x x₀ := by rw [dist_comm x₀ x]
      _ < ρ + (ρ₁ - ρ) := add_lt_add hu_ball hx_dist
      _ = ρ₁ := by ring
  have hfxu_gt : ENNReal.ofReal (γ * ρ₁) < edist (f u) (f x) := by
    by_contra! hle
    have hsum : edist (f u) (f x₀) ≤ ENNReal.ofReal (γ₁ * ρ) := by
      calc
        edist (f u) (f x₀) ≤ edist (f u) (f x) + edist (f x) (f x₀) := edist_triangle _ _ _
        _ ≤ ENNReal.ofReal (γ * ρ₁) + ENNReal.ofReal ε := add_le_add hle hx_edist.le
        _ = ENNReal.ofReal (γ₁ * ρ) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hγ_nonneg hρ₁_pos.le) hε.le]
          simp [ε]
    exact hfu_gt.not_ge hsum
  have hdiv_gt : c < edist (f u) (f x) / ENNReal.ofReal ρ₁ := by
    rw [← hγ_eq]
    refine (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hρ₁_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    rwa [← ENNReal.ofReal_mul hγ_nonneg]
  have hdiv_le : edist (f u) (f x) / ENNReal.ofReal ρ₁ ≤ bigLipInfRadius f r x := by
    have h1 : edist (f u) (f x) / ENNReal.ofReal ρ₁ ≤ bigLipRadius f ρ₁ x := by
      rw [bigLipRadius_def]
      exact le_iSup₂_of_le u hu_x le_rfl
    have h2 : bigLipRadius f ρ₁ x ≤ bigLipInfRadius f r x := by
      rw [bigLipInfRadius_def]
      exact le_iSup_of_le ρ₁ (le_iSup_of_le hρ₁_pos (le_iSup_of_le hρ₁_lt_r le_rfl))
    exact h1.trans h2
  exact hdiv_gt.trans_le hdiv_le

/-- For a continuous map `f : X → Y` from a pseudometric space to an extended pseudometric space,
the finiteness locus `Papers.arxiv_2509_20849.littleLipschitzSet f` belongs to
`Papers.arxiv_2509_20849.gDeltaSigmaSets X`. -/
theorem littleLipschitzSet_mem_gDeltaSigmaSets {f : X → Y} (hf : Continuous f) :
    littleLipschitzSet f ∈ gDeltaSigmaSets X := by
  have hpre : (fun x ↦ (littleLipschitzDeriv f x : EReal)) ⁻¹' Set.Iio (⊤ : EReal) =
      littleLipschitzSet f := by
    ext x
    simp [mem_littleLipschitzSet, ← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff]
  have hmem :=
    (familyLowerSemicontinuous_fSigmaSets_littleLipschitzDeriv hf).preimage_Iio_top_mem_delta_compl
  rw [hpre, ← fSigmaDeltaSets_def, setFamilyCompl_fSigmaDeltaSets] at hmem
  exact hmem

/-- For a continuous map `f : X → Y` from a pseudometric space to an extended pseudometric space,
the infinity locus `Papers.arxiv_2509_20849.littleLipschitzInfSet f` belongs to
`Papers.arxiv_2509_20849.fSigmaDeltaSets X`. -/
theorem littleLipschitzInfSet_mem_fSigmaDeltaSets {f : X → Y}
    (hf : Continuous f) : littleLipschitzInfSet f ∈ fSigmaDeltaSets X := by
  rw [← setFamilyCompl_gDeltaSigmaSets, mem_setFamilyCompl_iff,
    littleLipschitzInfSet_eq_compl, compl_compl]
  exact littleLipschitzSet_mem_gDeltaSigmaSets hf

end LittleLipClassification

section BigLipClassification

variable {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]

/-- For a continuous map `f : X → Y` from a metric space to an extended pseudometric space, the big
Lipschitz derivative `fun x ↦ (TauCeti.localLipschitzConstant f x : EReal)` is
`fSigmaSets`-upper semicontinuous. -/
theorem familyUpperSemicontinuous_fSigmaSets_localLipschitzConstant
    {f : X → Y} (hf : Continuous f) :
    FamilyUpperSemicontinuous (fSigmaSets X)
      (fun x ↦ (localLipschitzConstant f x : EReal)) := by
  have heq : (fun x ↦ (localLipschitzConstant f x : EReal)) =
      fun x ↦ ((⨅ n : ℕ, bigLipInfRadius f (1 / (n + 1 : ℝ)) x : ℝ≥0∞) : EReal) := by
    ext x
    rw [localLipschitzConstant_eq_iInf_nat_bigLipInfRadius]
  rw [heq]
  exact familyUpperSemicontinuous_coe_ennreal_iInf
    fun n ↦ lowerSemicontinuous_bigLipInfRadius hf (1 / (n + 1 : ℝ))

/-- For a continuous map `f : X → Y` from a metric space to an extended pseudometric space, the
finiteness locus `Papers.arxiv_2509_20849.bigLipschitzSet f` belongs to
`Papers.arxiv_2509_20849.fSigmaSets X`. -/
theorem bigLipschitzSet_mem_fSigmaSets {f : X → Y} (hf : Continuous f) :
    bigLipschitzSet f ∈ fSigmaSets X := by
  have hpre : (fun x ↦ (localLipschitzConstant f x : EReal)) ⁻¹' Set.Iio (⊤ : EReal) =
      bigLipschitzSet f := by
    ext x
    simp [mem_bigLipschitzSet, ← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff]
  have hmem :=
    (familyUpperSemicontinuous_fSigmaSets_localLipschitzConstant hf).preimage_Iio_top_mem_sigma
  rw [hpre, setFamilySigma_fSigmaSets] at hmem
  exact hmem

/-- For a continuous map `f : X → Y` from a metric space to an extended pseudometric space, the
infinity locus `Papers.arxiv_2509_20849.bigLipschitzInfSet f` belongs to
`Papers.arxiv_2509_20849.gDeltaSets X`. -/
theorem bigLipschitzInfSet_mem_gDeltaSets {f : X → Y} (hf : Continuous f) :
    bigLipschitzInfSet f ∈ gDeltaSets X := by
  rw [← setFamilyCompl_fSigmaSets, mem_setFamilyCompl_iff,
    bigLipschitzInfSet_eq_compl, compl_compl]
  exact bigLipschitzSet_mem_fSigmaSets hf

/-- For a continuous map `f : X → Y` from a metric space to an extended pseudometric space, the
infinity locus `Papers.arxiv_2509_20849.bigLipschitzInfSet f` is a $G_\delta$-set. -/
theorem isGδ_bigLipschitzInfSet {f : X → Y} (hf : Continuous f) :
    IsGδ (bigLipschitzInfSet f) :=
  mem_gDeltaSets_iff_isGδ.1 (bigLipschitzInfSet_mem_gDeltaSets hf)

end BigLipClassification

section LocalLipClassification

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- For an arbitrary map `f : X → Y` between extended pseudometric spaces, the local Lipschitz
derivative `fun x ↦ (TauCeti.localLipschitzDeriv f x : EReal)` is `openSets`-upper
semicontinuous. -/
theorem familyUpperSemicontinuous_openSets_localLipschitzDeriv (f : X → Y) :
    FamilyUpperSemicontinuous (openSets X)
      (fun x ↦ (localLipschitzDeriv f x : EReal)) :=
  familyUpperSemicontinuous_openSets_iff.2
    (upperSemicontinuous_coe_ennreal_iff.2 (upperSemicontinuous_localLipschitzDeriv f))

/-- For an arbitrary map `f : X → Y` between extended pseudometric spaces, the finiteness locus
`Papers.arxiv_2509_20849.localLipschitzSet f` of the local Lipschitz derivative is open. -/
theorem isOpen_localLipschitzSet (f : X → Y) : IsOpen (localLipschitzSet f) := by
  have husc : UpperSemicontinuous (localLipschitzDeriv f) :=
    upperSemicontinuous_coe_ennreal_iff.1
      (familyUpperSemicontinuous_openSets_iff.1
        (familyUpperSemicontinuous_openSets_localLipschitzDeriv f))
  have hpre : localLipschitzSet f = (localLipschitzDeriv f) ⁻¹' Set.Iio ⊤ := by
    ext x
    simp [mem_localLipschitzSet]
  rw [hpre]
  exact husc.isOpen_preimage ⊤

/-- For an arbitrary map `f : X → Y` between extended pseudometric spaces, the infinity locus
`Papers.arxiv_2509_20849.localLipschitzInfSet f` of the local Lipschitz derivative is closed. -/
theorem isClosed_localLipschitzInfSet (f : X → Y) : IsClosed (localLipschitzInfSet f) := by
  rw [localLipschitzInfSet_eq_compl]
  exact (isOpen_localLipschitzSet f).isClosed_compl

end LocalLipClassification

section Witnesses

/-- At every nonzero point `x : ℝ`, the map `t ↦ Real.sqrt |t|` has finite local Lipschitz
derivative. -/
theorem localLipschitzDeriv_sqrt_abs_lt_top_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    localLipschitzDeriv (fun t : ℝ ↦ Real.sqrt |t|) x < ⊤ := by
  have hr : 0 < |x| / 2 := half_pos (abs_pos.2 hx)
  have hs_pos : 0 < 2 * Real.sqrt (|x| / 2) := mul_pos two_pos (Real.sqrt_pos.2 hr)
  let K : ℝ≥0 := ⟨1 / (2 * Real.sqrt (|x| / 2)), by positivity⟩
  have hlip : LipschitzOnWith K (fun t : ℝ ↦ Real.sqrt |t|) (Metric.ball x (|x| / 2)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    have hu_abs : |x| / 2 < |u| := by
      have h1 : |x| - |u| ≤ |x - u| := abs_sub_abs_le_abs_sub x u
      have h2 : |x - u| < |x| / 2 := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hu
      linarith
    have hv_abs : |x| / 2 < |v| := by
      have h1 : |x| - |v| ≤ |x - v| := abs_sub_abs_le_abs_sub x v
      have h2 : |x - v| < |x| / 2 := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hv
      linarith
    have hsu : Real.sqrt (|x| / 2) < Real.sqrt |u| := Real.sqrt_lt_sqrt hr.le hu_abs
    have hsv : Real.sqrt (|x| / 2) < Real.sqrt |v| := Real.sqrt_lt_sqrt hr.le hv_abs
    have hsum_ge : 2 * Real.sqrt (|x| / 2) ≤ Real.sqrt |u| + Real.sqrt |v| := by linarith
    have hsum_pos : 0 < Real.sqrt |u| + Real.sqrt |v| := hs_pos.trans_le hsum_ge
    have hprod : |(Real.sqrt |u| - Real.sqrt |v|)| * (Real.sqrt |u| + Real.sqrt |v|) =
        |(|u| - |v|)| := by
      rw [← abs_of_nonneg hsum_pos.le, ← abs_mul, mul_comm, ← sq_sub_sq,
        Real.sq_sqrt (abs_nonneg u), Real.sq_sqrt (abs_nonneg v)]
    have hmul : |(Real.sqrt |u| - Real.sqrt |v|)| * (2 * Real.sqrt (|x| / 2)) ≤ |u - v| := by
      calc
        |(Real.sqrt |u| - Real.sqrt |v|)| * (2 * Real.sqrt (|x| / 2))
            ≤ |(Real.sqrt |u| - Real.sqrt |v|)| * (Real.sqrt |u| + Real.sqrt |v|) :=
          mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
        _ = |(|u| - |v|)| := hprod
        _ ≤ |u - v| := abs_abs_sub_abs_le_abs_sub u v
    have hdiv : |(Real.sqrt |u| - Real.sqrt |v|)| ≤
        (1 / (2 * Real.sqrt (|x| / 2))) * |u - v| := by
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hs_pos).2 hmul
    rw [Real.dist_eq, Real.dist_eq]
    exact hdiv
  exact (hlip.localLipschitzDeriv_le (Metric.ball_mem_nhds x hr)).trans_lt ENNReal.coe_lt_top

/-- The map `t ↦ Real.sqrt |t|` on `ℝ` has infinite little Lipschitz derivative at `0`. -/
theorem littleLipschitzDeriv_sqrt_abs_zero :
    littleLipschitzDeriv (fun t : ℝ ↦ Real.sqrt |t|) 0 = ⊤ := by
  rw [littleLipschitzDeriv_eq_iSup_littleLipSupRadius, eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  let γ : ℝ := b.toReal + 1
  have hγ_pos : 0 < γ := by positivity
  let r₀ : ℝ := 1 / (2 * γ ^ 2)
  have hr₀_pos : 0 < r₀ := by positivity
  refine le_iSup₂_of_le r₀ hr₀_pos ?_
  rw [littleLipSupRadius_def]
  refine le_iInf fun r ↦ le_iInf fun hr0 ↦ le_iInf fun hr_lt ↦ ?_
  have hmul1 : r * (2 * γ ^ 2) < 1 := (lt_div_iff₀ (by positivity)).1 hr_lt
  have hsq : (γ * r) ^ 2 < r / 2 := by
    have h2 : γ ^ 2 * r ^ 2 < r / 2 := by nlinarith
    linarith [show (γ * r) ^ 2 = γ ^ 2 * r ^ 2 by ring]
  have hsqrt : γ * r < Real.sqrt (r / 2) := by
    calc
      γ * r ≤ |γ * r| := le_abs_self _
      _ = Real.sqrt ((γ * r) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ < Real.sqrt (r / 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hu_ball : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr0)]
    exact half_lt_self hr0
  have hb_le_γ : b ≤ ENNReal.ofReal γ := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt hb)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hγ_le_quot : ENNReal.ofReal γ ≤
      edist (Real.sqrt |r / 2|) (Real.sqrt |(0 : ℝ)|) / ENNReal.ofReal r := by
    refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hr0).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    rw [← ENNReal.ofReal_mul hγ_pos.le, edist_dist, Real.dist_eq, abs_zero, Real.sqrt_zero,
      sub_zero, abs_of_pos (half_pos hr0), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsqrt.le
  refine hb_le_γ.trans (hγ_le_quot.trans ?_)
  rw [bigLipRadius_def]
  exact le_iSup₂_of_le (r / 2) hu_ball le_rfl

/-- The infinity locus of `localLipschitzDeriv` for `x ↦ Real.sqrt |x|` on `ℝ` is `{0}`
(a nonempty closed proper subset of `ℝ`). -/
theorem localLipschitzInfSet_sqrt_abs :
    localLipschitzInfSet (fun x : ℝ ↦ Real.sqrt |x|) = {(0 : ℝ)} := by
  ext x
  rw [mem_localLipschitzInfSet, mem_singleton_iff]
  constructor
  · intro hx
    by_contra hx0
    exact (localLipschitzDeriv_sqrt_abs_lt_top_of_ne_zero hx0).ne hx
  · rintro rfl
    exact localLipschitzDeriv_sqrt_abs_zero

/-- The finiteness locus of `localLipschitzDeriv` for `x ↦ Real.sqrt |x|` on `ℝ` is `{0}ᶜ`
(a nonempty open proper subset of `ℝ`). -/
theorem localLipschitzSet_sqrt_abs :
    localLipschitzSet (fun x : ℝ ↦ Real.sqrt |x|) = ({(0 : ℝ)})ᶜ := by
  rw [← compl_compl (localLipschitzSet _), ← localLipschitzInfSet_eq_compl,
    localLipschitzInfSet_sqrt_abs]

/-- The infinity locus of `localLipschitzConstant` for `x ↦ Real.sqrt |x|` on `ℝ` is `{0}`
(a concrete $G_\delta$-set witness). -/
theorem bigLipschitzInfSet_sqrt_abs :
    bigLipschitzInfSet (fun x : ℝ ↦ Real.sqrt |x|) = {(0 : ℝ)} := by
  refine Subset.antisymm ?_ ?_
  · rw [← localLipschitzInfSet_sqrt_abs]
    exact bigLipschitzInfSet_subset_localLipschitzInfSet _
  · intro x hx
    rw [mem_singleton_iff.1 hx, mem_bigLipschitzInfSet]
    exact localLipschitzConstant_sqrt_abs_zero

/-- The finiteness locus of `localLipschitzConstant` for `x ↦ Real.sqrt |x|` on `ℝ` is `{0}ᶜ`
(a concrete $F_\sigma$-set witness). -/
theorem bigLipschitzSet_sqrt_abs :
    bigLipschitzSet (fun x : ℝ ↦ Real.sqrt |x|) = ({(0 : ℝ)})ᶜ := by
  rw [← compl_compl (bigLipschitzSet _), ← bigLipschitzInfSet_eq_compl, bigLipschitzInfSet_sqrt_abs]

/-- The infinity locus of `littleLipschitzDeriv` for `x ↦ Real.sqrt |x|` on `ℝ` is `{0}`
(a concrete $F_{\sigma\delta}$-set witness). -/
theorem littleLipschitzInfSet_sqrt_abs :
    littleLipschitzInfSet (fun x : ℝ ↦ Real.sqrt |x|) = {(0 : ℝ)} := by
  refine Subset.antisymm ?_ ?_
  · rw [← bigLipschitzInfSet_sqrt_abs]
    exact littleLipschitzInfSet_subset_bigLipschitzInfSet _
  · intro x hx
    rw [mem_singleton_iff.1 hx, mem_littleLipschitzInfSet]
    exact littleLipschitzDeriv_sqrt_abs_zero

/-- The finiteness locus of `littleLipschitzDeriv` for `x ↦ Real.sqrt |x|` on `ℝ` is `{0}ᶜ`
(a concrete $G_{\delta\sigma}$-set witness). -/
theorem littleLipschitzSet_sqrt_abs :
    littleLipschitzSet (fun x : ℝ ↦ Real.sqrt |x|) = ({(0 : ℝ)})ᶜ := by
  rw [← compl_compl (littleLipschitzSet _), ← littleLipschitzInfSet_eq_compl,
    littleLipschitzInfSet_sqrt_abs]

/-- For the discontinuous indicator `Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))`, the
infinity locus of `localLipschitzDeriv` is the closed set `{0}`. -/
theorem localLipschitzInfSet_indicator_Ici :
    localLipschitzInfSet (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) = {(0 : ℝ)} := by
  set f : ℝ → ℝ := Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))
  ext x
  rw [mem_localLipschitzInfSet, mem_singleton_iff]
  constructor
  · intro hx
    by_contra hx0
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · have hconst : LipschitzOnWith 0 f (Metric.ball x (-x)) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro u hu v hv
        have hu_neg : u < 0 := by
          have := (abs_lt.1 (Metric.mem_ball.1 hu)).2
          linarith
        have hv_neg : v < 0 := by
          have := (abs_lt.1 (Metric.mem_ball.1 hv)).2
          linarith
        have hu_not : u ∉ Set.Ici (0 : ℝ) := by simp [hu_neg]
        have hv_not : v ∉ Set.Ici (0 : ℝ) := by simp [hv_neg]
        simp [f, Set.indicator_of_notMem hu_not, Set.indicator_of_notMem hv_not]
      have hlt : localLipschitzDeriv f x < ⊤ :=
        (hconst.localLipschitzDeriv_le (Metric.ball_mem_nhds x (neg_pos.2 hx_neg))).trans_lt
          ENNReal.coe_lt_top
      exact hlt.ne hx
    · have hconst : LipschitzOnWith 0 f (Metric.ball x x) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro u hu v hv
        have hu_pos : 0 ≤ u := by
          have := (abs_lt.1 (Metric.mem_ball.1 hu)).1
          linarith
        have hv_pos : 0 ≤ v := by
          have := (abs_lt.1 (Metric.mem_ball.1 hv)).1
          linarith
        have hu_mem : u ∈ Set.Ici (0 : ℝ) := hu_pos
        have hv_mem : v ∈ Set.Ici (0 : ℝ) := hv_pos
        simp [f, Set.indicator_of_mem hu_mem, Set.indicator_of_mem hv_mem]
      have hlt : localLipschitzDeriv f x < ⊤ :=
        (hconst.localLipschitzDeriv_le (Metric.ball_mem_nhds x hx_pos)).trans_lt ENNReal.coe_lt_top
      exact hlt.ne hx
  · rintro rfl
    rw [localLipschitzDeriv_eq_iInf_ball, eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    refine le_iInf₂ fun r hr ↦ ?_
    let γ : ℝ := b.toReal + 1
    have hγ_pos : 0 < γ := by positivity
    let δ : ℝ := min (r / 2) (1 / γ)
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (one_div_pos.2 hγ_pos)
    have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hδ_le_inv : δ ≤ 1 / γ := min_le_right _ _
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr
    have hneg_mem : -δ ∈ Metric.ball (0 : ℝ) r := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt_r
    have hneg_ne : (-δ : ℝ) ≠ 0 := neg_ne_zero.2 hδ_pos.ne'
    have hb_le_γ : b ≤ ENNReal.ofReal γ := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_lt hb)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hγ_le_quot : ENNReal.ofReal γ ≤ edist (f (-δ)) (f 0) / edist (-δ) 0 := by
      have hed0 : edist (-δ : ℝ) 0 ≠ 0 := (edist_pos.2 hneg_ne).ne'
      refine (ENNReal.le_div_iff_mul_le (Or.inl hed0) (Or.inl (edist_ne_top _ _))).2 ?_
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hγ_pos.le]
      have hf_diff : dist (f (-δ)) (f 0) = 1 := by
        have hneg_not : (-δ : ℝ) ∉ Set.Ici (0 : ℝ) := by simp [hδ_pos]
        simp [f, Set.indicator_of_notMem hneg_not]
      have hd_eq : dist (-δ : ℝ) 0 = δ := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
      rw [hf_diff, hd_eq]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hγ_pos).1 hδ_le_inv)
    refine hb_le_γ.trans (hγ_le_quot.trans ?_)
    exact le_iSup₂_of_le (-δ) hneg_mem (le_iSup₂_of_le 0 h0_mem (le_iSup_of_le hneg_ne le_rfl))

/-- For the discontinuous indicator `Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))`, the
finiteness locus of `localLipschitzDeriv` is the open set `{0}ᶜ`. -/
theorem localLipschitzSet_indicator_Ici :
    localLipschitzSet (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) = ({(0 : ℝ)})ᶜ := by
  rw [← compl_compl (localLipschitzSet _), ← localLipschitzInfSet_eq_compl,
    localLipschitzInfSet_indicator_Ici]

end Witnesses

end Papers.arxiv_2509_20849
