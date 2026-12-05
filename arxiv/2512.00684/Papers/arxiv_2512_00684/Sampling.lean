module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Duan, Dongmei Chen, "Cosine-Similarity
   Methods for Efficient Training and Sampling in High-Dimensional Latent Spaces",
   arXiv:2512.00684 (v1), https://arxiv.org/abs/2512.00684v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2512_00684.Cosine

/-!
# Cosine-Similarity Adaptive Sampling and Time Warping

Formalization of Section 4 (Cosine Similarity Based Sampling Techniques) of Xu Duan and Dongmei
Chen, *Cosine-Similarity Methods for Efficient Training and Sampling in High-Dimensional Latent
Spaces* (`arXiv:2512.00684v1`), together with a formal analysis and repair of the adaptive step-size
monotonicity polarity in Eqs. (9)–(11).

## Main declarations

- `esserTimeShift`, `esserTimeShift_denom_pos`, `esserTimeShift_zero`, `esserTimeShift_one`,
  `esserTimeShift_self`, `one_sub_esserTimeShift`, `esserTimeShift_mem_Icc`,
  `esserTimeShift_strictMonoOn`, `esserTimeShift_odds_eq`, `esserTimeShift_comp`,
  `esserTimeShift_gt_of_lt`, `esserTimeShift_lt_of_gt`: Esser SNR time-warping reparameterization
  $t_m(t_n)$ (Eq. (8)) and its endpoint, identity, complement, unit-interval invariance, strict
  monotonicity, odds-ratio scaling, semigroup composition, and shift-direction properties.
- `normalizedControl`, `cosineControl`, `normalizedControl_mem_Icc`, `cosineControl_mem_Icc`:
  normalized disagreement control signal $\tilde{c} = (1 - \cos(\mathbf{x}, \mathbf{f})) / 2 \in
  [0, 1]$ (Eq. (9)).
- `sigmoidAlpha`, `adaptiveStepPaper`, `adaptiveStepFromVectorsPaper`,
  `adaptiveStepPaper_eq_sigmoid_neg_five_mul`: the paper's sigmoid weighting
  $\alpha(\tilde{c}) = \sigma(10(\tilde{c} - 1/2))$ (Eq. (10)) and adaptive step size
  $\Delta t = \Delta t_{\min} + (\Delta t_{\max} - \Delta t_{\min})\alpha$ (Eq. (11)).
- `adaptiveStepPaper_strictAnti`, `adaptiveStepPaper_one_lt_neg_one`,
  `adaptiveStepPaper_monotonicity_counterexample`: proof that the paper's Eqs. (9)–(11) formula is
  strictly decreasing in cosine similarity, along with a concrete counterexample on
  `EuclideanSpace ℝ (Fin 2)`.
- `sigmoidAlphaRepaired`, `adaptiveStepRepaired`, `adaptiveStepFromVectorsRepaired`,
  `adaptiveStepRepaired_eq_sigmoid_five_mul`, `adaptiveStepRepaired_strictMono`,
  `adaptiveStepRepaired_neg_one_lt_one`, `adaptiveStepFromVectorsRepaired_aligned_gt_opposed`:
  monotone repair keeping $\tilde{c} = (1 - \cos)/2$ intact and inverting the sigmoid /
  interpolation polarity ($\sigma(-10(\tilde{c} - 1/2)) = 1 - \alpha$).

## Source correspondence

All references are to compiled Section 4 of `main.tex`
(`arXiv:2512.00684v1`):

- Eq. (8): `esserTimeShift`, `esserTimeShift_denom_pos`,
  `esserTimeShift_zero`, `esserTimeShift_one`, `esserTimeShift_self`, `one_sub_esserTimeShift`,
  `esserTimeShift_mem_Icc`, `esserTimeShift_strictMonoOn`, `esserTimeShift_odds_eq`,
  `esserTimeShift_comp`, `esserTimeShift_gt_of_lt`, `esserTimeShift_lt_of_gt`.
- Eq. (9): `normalizedControl`, `cosineControl`, `cosineControl_mem_Icc`.
- Eq. (10): `sigmoidAlpha`.
- Eq. (11): `adaptiveStepPaper`, `adaptiveStepFromVectorsPaper`.

## Formalization notes

In Section 4 of `arXiv:2512.00684v1` (lines 158–164 and 183 of `main.tex`), the prose specifies
that large negative cosine similarity (sharp directional change) requires smaller step sizes and
high positive cosine similarity (smooth aligned regions) allows larger step sizes. Eq. (9) defines
$\tilde{c} = (1 - \cos(\mathbf{x}, \mathbf{f}))/2 \in [0, 1]$ as a directional-change signal
("larger whenever the drift direction differs sharply from the current state", line 171). However,
Eq. (10) applies the strictly increasing sigmoid $\alpha = \sigma(10(\tilde{c} - 0.5))$ and
Eq. (11) takes $\Delta t = \Delta t_{\min} + (\Delta t_{\max} - \Delta t_{\min})\alpha$ with
$\Delta t_{\min} < \Delta t_{\max}$. Consequently, `adaptiveStepPaper` is strictly decreasing
(`StrictAnti`) in cosine similarity `c`: aligned vectors (`cosSimilarity = 1`) receive smaller
step sizes than opposed vectors (`cosSimilarity = -1`). Keeping Eq. (9) intact and using
`1 - α = σ(-10(cTilde - 0.5))` (`sigmoidAlphaRepaired`) restores strict monotonicity in
`adaptiveStepRepaired_strictMono`.
-/

@[expose] public section

namespace Papers.arxiv_2512_00684

section EsserTimeShift

/-- Signal-to-noise ratio time-warping reparameterization mapping normalized time `t` from scale
`n` to scale `m`. -/
noncomputable def esserTimeShift (m n t : ℝ) : ℝ :=
  (Real.sqrt (m / n) * t) / (1 + (Real.sqrt (m / n) - 1) * t)

/-- Unfolding lemma for `esserTimeShift`. -/
theorem esserTimeShift_def (m n t : ℝ) :
    esserTimeShift m n t = (Real.sqrt (m / n) * t) / (1 + (Real.sqrt (m / n) - 1) * t) :=
  rfl

/-- The denominator of `esserTimeShift` is strictly positive for positive scale parameters and
normalized time `t ∈ [0, 1]`. -/
theorem esserTimeShift_denom_pos {m n t : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + (Real.sqrt (m / n) - 1) * t := by
  have hr : 0 < Real.sqrt (m / n) := Real.sqrt_pos.mpr (div_pos hm hn)
  have hsplit : 1 + (Real.sqrt (m / n) - 1) * t = (1 - t) + Real.sqrt (m / n) * t := by ring
  rw [hsplit]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · norm_num
  · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hrt : 0 < Real.sqrt (m / n) * t := mul_pos hr ht_pos
    linarith

/-- `esserTimeShift` fixes the left endpoint `0`. -/
theorem esserTimeShift_zero (m n : ℝ) : esserTimeShift m n 0 = 0 := by
  simp [esserTimeShift_def]

/-- `esserTimeShift` fixes the right endpoint `1` for positive scales. -/
theorem esserTimeShift_one {m n : ℝ} (hm : 0 < m) (hn : 0 < n) : esserTimeShift m n 1 = 1 := by
  have hr : 0 < Real.sqrt (m / n) := Real.sqrt_pos.mpr (div_pos hm hn)
  rw [esserTimeShift_def]
  have hnum : Real.sqrt (m / n) * 1 = Real.sqrt (m / n) := mul_one _
  have hden : 1 + (Real.sqrt (m / n) - 1) * 1 = Real.sqrt (m / n) := by ring
  rw [hnum, hden, div_self hr.ne']

/-- `esserTimeShift` reduces to the identity on `[0, 1]` when `m = n > 0`. -/
theorem esserTimeShift_self {m t : ℝ} (hm : 0 < m) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    esserTimeShift m m t = t := by
  have hden : 1 + (Real.sqrt (m / m) - 1) * t ≠ 0 :=
    (esserTimeShift_denom_pos hm hm ht).ne'
  rw [esserTimeShift_def, div_eq_iff hden, div_self hm.ne', Real.sqrt_one]
  ring

/-- Complement formula for `1 - esserTimeShift m n t` on `[0, 1]`. -/
theorem one_sub_esserTimeShift {m n t : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - esserTimeShift m n t = (1 - t) / (1 + (Real.sqrt (m / n) - 1) * t) := by
  have hden : 1 + (Real.sqrt (m / n) - 1) * t ≠ 0 :=
    (esserTimeShift_denom_pos hm hn ht).ne'
  rw [esserTimeShift_def, one_sub_div hden]
  congr 1
  ring

/-- `esserTimeShift m n` maps `[0, 1]` into `[0, 1]` for positive scales. -/
theorem esserTimeShift_mem_Icc {m n t : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    esserTimeShift m n t ∈ Set.Icc (0 : ℝ) 1 := by
  have hr : 0 ≤ Real.sqrt (m / n) := Real.sqrt_nonneg _
  have hden : 0 < 1 + (Real.sqrt (m / n) - 1) * t := esserTimeShift_denom_pos hm hn ht
  refine ⟨?_, ?_⟩
  · rw [esserTimeShift_def]
    exact div_nonneg (mul_nonneg hr ht.1) hden.le
  · rw [← sub_nonneg, one_sub_esserTimeShift hm hn ht]
    exact div_nonneg (sub_nonneg.mpr ht.2) hden.le

/-- `esserTimeShift m n` is strictly increasing on `[0, 1]` for positive scales. -/
theorem esserTimeShift_strictMonoOn {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    StrictMonoOn (esserTimeShift m n) (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hr : 0 < Real.sqrt (m / n) := Real.sqrt_pos.mpr (div_pos hm hn)
  have ha_den : 0 < 1 + (Real.sqrt (m / n) - 1) * a := esserTimeShift_denom_pos hm hn ha
  have hb_den : 0 < 1 + (Real.sqrt (m / n) - 1) * b := esserTimeShift_denom_pos hm hn hb
  rw [esserTimeShift_def, esserTimeShift_def, div_lt_div_iff₀ ha_den hb_den]
  have hdiff :
      Real.sqrt (m / n) * b * (1 + (Real.sqrt (m / n) - 1) * a) -
        Real.sqrt (m / n) * a * (1 + (Real.sqrt (m / n) - 1) * b) =
      Real.sqrt (m / n) * (b - a) := by
    ring
  linarith [mul_pos hr (sub_pos.mpr hab)]

/-- Odds-ratio scaling identity `t_m / (1 - t_m) = √(m / n) * (t / (1 - t))` on `[0, 1)`. -/
theorem esserTimeShift_odds_eq {m n t : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    esserTimeShift m n t / (1 - esserTimeShift m n t) = Real.sqrt (m / n) * (t / (1 - t)) := by
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hden : 1 + (Real.sqrt (m / n) - 1) * t ≠ 0 :=
    (esserTimeShift_denom_pos hm hn ht_icc).ne'
  rw [one_sub_esserTimeShift hm hn ht_icc, esserTimeShift_def,
    div_div_div_cancel_right₀ hden, mul_div_assoc]

/-- Semigroup composition law `esserTimeShift k m (esserTimeShift m n t) = esserTimeShift k n t` on
`[0, 1]` for positive scales. -/
theorem esserTimeShift_comp {k m n t : ℝ} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    esserTimeShift k m (esserTimeShift m n t) = esserTimeShift k n t := by
  have hr_prod : Real.sqrt (k / m) * Real.sqrt (m / n) = Real.sqrt (k / n) := by
    rw [← Real.sqrt_mul (div_pos hk hm).le, div_mul_div_cancel₀ hm.ne']
  have hd₂ : 1 + (Real.sqrt (m / n) - 1) * t ≠ 0 :=
    (esserTimeShift_denom_pos hm hn ht).ne'
  have hnum :
      Real.sqrt (k / m) * esserTimeShift m n t = (Real.sqrt (k / n) * t) /
        (1 + (Real.sqrt (m / n) - 1) * t) := by
    rw [esserTimeShift_def, mul_div_assoc', ← mul_assoc, hr_prod]
  have hden :
      1 + (Real.sqrt (k / m) - 1) * esserTimeShift m n t =
        (1 + (Real.sqrt (k / n) - 1) * t) / (1 + (Real.sqrt (m / n) - 1) * t) := by
    rw [esserTimeShift_def, mul_div_assoc', one_add_div hd₂]
    congr 1
    calc
      1 + (Real.sqrt (m / n) - 1) * t +
          (Real.sqrt (k / m) - 1) * (Real.sqrt (m / n) * t)
        = 1 + (Real.sqrt (k / m) * Real.sqrt (m / n) - 1) * t := by ring
      _ = 1 + (Real.sqrt (k / n) - 1) * t := by rw [hr_prod]
  rw [esserTimeShift_def, hnum, hden, div_div_div_cancel_right₀ hd₂, esserTimeShift_def]

/-- Increasing the scale parameter (`n < m`) strictly increases `esserTimeShift m n t` for
interior times `t ∈ (0, 1)`. -/
theorem esserTimeShift_gt_of_lt {m n t : ℝ} (hn : 0 < n) (hnm : n < m)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t < esserTimeShift m n t := by
  have hm : 0 < m := lt_trans hn hnm
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  have hden : 0 < 1 + (Real.sqrt (m / n) - 1) * t := esserTimeShift_denom_pos hm hn ht_icc
  have hr : 1 < Real.sqrt (m / n) := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
    exact (one_lt_div hn).mpr hnm
  rw [esserTimeShift_def, lt_div_iff₀ hden]
  have hdiff :
      Real.sqrt (m / n) * t - t * (1 + (Real.sqrt (m / n) - 1) * t) =
        (Real.sqrt (m / n) - 1) * t * (1 - t) := by
    ring
  have hpos : 0 < (Real.sqrt (m / n) - 1) * t * (1 - t) :=
    mul_pos (mul_pos (sub_pos.mpr hr) ht.1) (sub_pos.mpr ht.2)
  linarith

/-- Decreasing the scale parameter (`m < n`) strictly decreases `esserTimeShift m n t` for
interior times `t ∈ (0, 1)`. -/
theorem esserTimeShift_lt_of_gt {m n t : ℝ} (hm : 0 < m) (hmn : m < n)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    esserTimeShift m n t < t := by
  have hn : 0 < n := lt_trans hm hmn
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  have hden : 0 < 1 + (Real.sqrt (m / n) - 1) * t := esserTimeShift_denom_pos hm hn ht_icc
  have hr : Real.sqrt (m / n) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    norm_num
    exact (div_lt_one hn).mpr hmn
  rw [esserTimeShift_def, div_lt_iff₀ hden]
  have hdiff :
      t * (1 + (Real.sqrt (m / n) - 1) * t) - Real.sqrt (m / n) * t =
        (1 - Real.sqrt (m / n)) * t * (1 - t) := by
    ring
  have hpos : 0 < (1 - Real.sqrt (m / n)) * t * (1 - t) :=
    mul_pos (mul_pos (sub_pos.mpr hr) ht.1) (sub_pos.mpr ht.2)
  linarith

/-- Left-inverse property of `esserTimeShift` on `[0, 1]` when exchanging scales `m` and `n`. -/
theorem esserTimeShift_left_inv {m n t : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    esserTimeShift n m (esserTimeShift m n t) = t := by
  rw [esserTimeShift_comp hn hm hn ht, esserTimeShift_self hn ht]

/-- Derivative of `esserTimeShift m n` at `t ∈ [0, 1]` for positive scales `m, n`. -/
theorem hasDerivAt_esserTimeShift {m n t : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (esserTimeShift m n)
      (Real.sqrt (m / n) / (1 + (Real.sqrt (m / n) - 1) * t) ^ 2) t := by
  have hden : 1 + (Real.sqrt (m / n) - 1) * t ≠ 0 :=
    (esserTimeShift_denom_pos hm hn ht).ne'
  have hnum : HasDerivAt (fun s : ℝ => Real.sqrt (m / n) * s) (Real.sqrt (m / n) * 1) t :=
    (hasDerivAt_id t).const_mul (Real.sqrt (m / n))
  have hden_deriv :
      HasDerivAt (fun s : ℝ => 1 + (Real.sqrt (m / n) - 1) * s)
        (0 + (Real.sqrt (m / n) - 1) * 1) t :=
    (hasDerivAt_const t 1).add ((hasDerivAt_id t).const_mul (Real.sqrt (m / n) - 1))
  have hquot := hnum.div hden_deriv hden
  have hfun :
      ((fun s : ℝ => Real.sqrt (m / n) * s) /
        fun s : ℝ => 1 + (Real.sqrt (m / n) - 1) * s) = esserTimeShift m n := by
    funext s
    exact (esserTimeShift_def m n s).symm
  rw [hfun] at hquot
  convert hquot using 1
  ring

end EsserTimeShift

section AdaptiveStepSchedule

/-- Normalized control signal `(1 - c) / 2` transforming cosine similarity `c ∈ [-1, 1]` into
`[0, 1]`, increasing as directional disagreement grows. -/
noncomputable def normalizedControl (c : ℝ) : ℝ :=
  (1 - c) / 2

/-- Unfolding lemma for `normalizedControl`. -/
theorem normalizedControl_def (c : ℝ) : normalizedControl c = (1 - c) / 2 :=
  rfl

/-- `normalizedControl` maps `[-1, 1]` into `[0, 1]`. -/
theorem normalizedControl_mem_Icc {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    normalizedControl c ∈ Set.Icc (0 : ℝ) 1 := by
  rw [normalizedControl_def]
  constructor <;> linarith [hc.1, hc.2]

/-- `normalizedControl` is strictly decreasing in `c`. -/
theorem normalizedControl_strictAnti : StrictAnti normalizedControl := by
  intro a b hab
  rw [normalizedControl_def, normalizedControl_def]
  linarith

/-- Normalized cosine-similarity control signal between vectors `x` and `f` in a real inner
product space. -/
noncomputable def cosineControl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x f : E) : ℝ :=
  normalizedControl (cosSimilarity x f)

/-- Unfolding lemma for `cosineControl`. -/
theorem cosineControl_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x f : E) :
    cosineControl x f = normalizedControl (cosSimilarity x f) :=
  rfl

/-- `cosineControl x f` always lies in `[0, 1]`. -/
theorem cosineControl_mem_Icc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x f : E) : cosineControl x f ∈ Set.Icc (0 : ℝ) 1 :=
  normalizedControl_mem_Icc (cosSimilarity_mem_Icc x f)

/-- Sharp sigmoid transformation `Real.sigmoid (10 * (cTilde - 1 / 2))` applied to a control
signal `cTilde`. -/
noncomputable def sigmoidAlpha (cTilde : ℝ) : ℝ :=
  Real.sigmoid (10 * (cTilde - 1 / 2))

/-- Unfolding lemma for `sigmoidAlpha`. -/
theorem sigmoidAlpha_def (cTilde : ℝ) :
    sigmoidAlpha cTilde = Real.sigmoid (10 * (cTilde - 1 / 2)) :=
  rfl

/-- `sigmoidAlpha` takes values in the open unit interval `(0, 1)`. -/
theorem sigmoidAlpha_mem_Ioo (cTilde : ℝ) : sigmoidAlpha cTilde ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- `sigmoidAlpha` is strictly increasing on `ℝ`. -/
theorem sigmoidAlpha_strictMono : StrictMono sigmoidAlpha := by
  intro a b hab
  rw [sigmoidAlpha_def, sigmoidAlpha_def]
  exact Real.sigmoid_strictMono (by linarith)

/-- Adaptive step size formula as written in the source paper, interpolating between `dtMin` and
`dtMax` via `sigmoidAlpha (normalizedControl c)`. -/
noncomputable def adaptiveStepPaper (dtMin dtMax c : ℝ) : ℝ :=
  dtMin + (dtMax - dtMin) * sigmoidAlpha (normalizedControl c)

/-- Unfolding lemma for `adaptiveStepPaper`. -/
theorem adaptiveStepPaper_def (dtMin dtMax c : ℝ) :
    adaptiveStepPaper dtMin dtMax c =
      dtMin + (dtMax - dtMin) * sigmoidAlpha (normalizedControl c) :=
  rfl

/-- Vector-input adaptive step size formula from the source paper, evaluated at
`cosSimilarity x f`. -/
noncomputable def adaptiveStepFromVectorsPaper
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dtMin dtMax : ℝ) (x f : E) : ℝ :=
  adaptiveStepPaper dtMin dtMax (cosSimilarity x f)

/-- Unfolding lemma for `adaptiveStepFromVectorsPaper`. -/
theorem adaptiveStepFromVectorsPaper_def
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dtMin dtMax : ℝ) (x f : E) :
    adaptiveStepFromVectorsPaper dtMin dtMax x f =
      adaptiveStepPaper dtMin dtMax (cosSimilarity x f) :=
  rfl

/-- When `dtMin < dtMax`, `adaptiveStepPaper` takes values strictly inside `(dtMin, dtMax)`. -/
theorem adaptiveStepPaper_mem_Ioo {dtMin dtMax : ℝ} (h : dtMin < dtMax) (c : ℝ) :
    adaptiveStepPaper dtMin dtMax c ∈ Set.Ioo dtMin dtMax := by
  rw [adaptiveStepPaper_def]
  have hα := sigmoidAlpha_mem_Ioo (normalizedControl c)
  have hdiff : 0 < dtMax - dtMin := sub_pos.mpr h
  refine ⟨by linarith [mul_pos hdiff hα.1], ?_⟩
  have hmul : (dtMax - dtMin) * sigmoidAlpha (normalizedControl c) < dtMax - dtMin :=
    mul_lt_of_lt_one_right hdiff hα.2
  linarith

/-- When `dtMin < dtMax`, the source paper's adaptive step size `adaptiveStepPaper` is strictly
decreasing (`StrictAnti`) as a function of cosine similarity `c`, the reverse of the intended
monotone relationship. -/
theorem adaptiveStepPaper_strictAnti {dtMin dtMax : ℝ} (h : dtMin < dtMax) :
    StrictAnti (adaptiveStepPaper dtMin dtMax) := by
  intro a b hab
  rw [adaptiveStepPaper_def, adaptiveStepPaper_def]
  have hsig : sigmoidAlpha (normalizedControl b) < sigmoidAlpha (normalizedControl a) :=
    sigmoidAlpha_strictMono (normalizedControl_strictAnti hab)
  have hdiff : 0 < dtMax - dtMin := sub_pos.mpr h
  linarith [mul_lt_mul_of_pos_left hsig hdiff]

/-- Explicit counterexample on `EuclideanSpace ℝ (Fin 2)` showing that for `dtMin = 0.01` and
`dtMax = 0.1`, the paper's adaptive step formula assigns a strictly smaller step to aligned
vectors `(e₀, e₀)` (cosine similarity `1`) than to opposed vectors `(e₀, -e₀)` (cosine
similarity `-1`). -/
theorem adaptiveStepPaper_monotonicity_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    e₀ ≠ 0 ∧ ‖e₀‖ = 1 ∧
      cosSimilarity e₀ (-e₀) = -1 ∧
      cosSimilarity e₀ e₀ = 1 ∧
      cosSimilarity e₀ (-e₀) < cosSimilarity e₀ e₀ ∧
      adaptiveStepFromVectorsPaper 0.01 0.1 e₀ e₀ <
        adaptiveStepFromVectorsPaper 0.01 0.1 e₀ (-e₀) := by
  intro e₀
  have he0 : e₀ ≠ 0 := by simp [e₀, PiLp.single_eq_zero_iff]
  have hnorm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hcos_self : cosSimilarity e₀ e₀ = 1 := cosSimilarity_self he0
  have hcos_neg : cosSimilarity e₀ (-e₀) = -1 := by rw [cosSimilarity_neg_right, hcos_self]
  have hstep :
      adaptiveStepFromVectorsPaper 0.01 0.1 e₀ e₀ <
        adaptiveStepFromVectorsPaper 0.01 0.1 e₀ (-e₀) := by
    rw [adaptiveStepFromVectorsPaper_def, adaptiveStepFromVectorsPaper_def, hcos_self, hcos_neg]
    exact adaptiveStepPaper_strictAnti (by norm_num) (by norm_num)
  refine ⟨he0, hnorm, hcos_neg, hcos_self, ?_, hstep⟩
  linarith

/-- Repaired sigmoid weight `Real.sigmoid (-10 * (cTilde - 1 / 2)) = 1 - sigmoidAlpha cTilde`,
which decreases as directional disagreement `cTilde` grows. -/
noncomputable def sigmoidAlphaRepaired (cTilde : ℝ) : ℝ :=
  Real.sigmoid (-10 * (cTilde - 1 / 2))

/-- Unfolding lemma for `sigmoidAlphaRepaired`. -/
theorem sigmoidAlphaRepaired_def (cTilde : ℝ) :
    sigmoidAlphaRepaired cTilde = Real.sigmoid (-10 * (cTilde - 1 / 2)) :=
  rfl

/-- `sigmoidAlphaRepaired cTilde` equals `1 - sigmoidAlpha cTilde`. -/
theorem sigmoidAlphaRepaired_eq_one_sub (cTilde : ℝ) :
    sigmoidAlphaRepaired cTilde = 1 - sigmoidAlpha cTilde := by
  rw [sigmoidAlphaRepaired_def, sigmoidAlpha_def,
    show -10 * (cTilde - 1 / 2) = -(10 * (cTilde - 1 / 2)) by ring, Real.sigmoid_neg]

/-- `sigmoidAlphaRepaired` takes values in `(0, 1)`. -/
theorem sigmoidAlphaRepaired_mem_Ioo (cTilde : ℝ) :
    sigmoidAlphaRepaired cTilde ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- `sigmoidAlphaRepaired` is strictly decreasing on `ℝ`. -/
theorem sigmoidAlphaRepaired_strictAnti : StrictAnti sigmoidAlphaRepaired := by
  intro a b hab
  rw [sigmoidAlphaRepaired_def, sigmoidAlphaRepaired_def]
  exact Real.sigmoid_strictMono (by linarith)

/-- Repaired adaptive step size preserving `normalizedControl` while using `sigmoidAlphaRepaired`
(equivalently `dtMax - (dtMax - dtMin) * sigmoidAlpha (normalizedControl c)`). -/
noncomputable def adaptiveStepRepaired (dtMin dtMax c : ℝ) : ℝ :=
  dtMin + (dtMax - dtMin) * sigmoidAlphaRepaired (normalizedControl c)

/-- Unfolding lemma for `adaptiveStepRepaired`. -/
theorem adaptiveStepRepaired_def (dtMin dtMax c : ℝ) :
    adaptiveStepRepaired dtMin dtMax c =
      dtMin + (dtMax - dtMin) * sigmoidAlphaRepaired (normalizedControl c) :=
  rfl

/-- Equivalent interpolation form `dtMax - (dtMax - dtMin) * sigmoidAlpha (normalizedControl c)`
showing the repaired step directly in terms of the original `sigmoidAlpha`. -/
theorem adaptiveStepRepaired_eq_dtMax_sub (dtMin dtMax c : ℝ) :
    adaptiveStepRepaired dtMin dtMax c =
      dtMax - (dtMax - dtMin) * sigmoidAlpha (normalizedControl c) := by
  rw [adaptiveStepRepaired_def, sigmoidAlphaRepaired_eq_one_sub]
  ring

/-- Vector-input repaired adaptive step size evaluated at `cosSimilarity x f`. -/
noncomputable def adaptiveStepFromVectorsRepaired
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dtMin dtMax : ℝ) (x f : E) : ℝ :=
  adaptiveStepRepaired dtMin dtMax (cosSimilarity x f)

/-- Unfolding lemma for `adaptiveStepFromVectorsRepaired`. -/
theorem adaptiveStepFromVectorsRepaired_def
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dtMin dtMax : ℝ) (x f : E) :
    adaptiveStepFromVectorsRepaired dtMin dtMax x f =
      adaptiveStepRepaired dtMin dtMax (cosSimilarity x f) :=
  rfl

/-- When `dtMin < dtMax`, `adaptiveStepRepaired` takes values strictly inside `(dtMin, dtMax)`. -/
theorem adaptiveStepRepaired_mem_Ioo {dtMin dtMax : ℝ} (h : dtMin < dtMax) (c : ℝ) :
    adaptiveStepRepaired dtMin dtMax c ∈ Set.Ioo dtMin dtMax := by
  rw [adaptiveStepRepaired_def]
  have hα := sigmoidAlphaRepaired_mem_Ioo (normalizedControl c)
  have hdiff : 0 < dtMax - dtMin := sub_pos.mpr h
  refine ⟨by linarith [mul_pos hdiff hα.1], ?_⟩
  have hmul : (dtMax - dtMin) * sigmoidAlphaRepaired (normalizedControl c) < dtMax - dtMin :=
    mul_lt_of_lt_one_right hdiff hα.2
  linarith

/-- When `dtMin < dtMax`, `adaptiveStepRepaired` is strictly increasing (`StrictMono`) in cosine
similarity `c`. -/
theorem adaptiveStepRepaired_strictMono {dtMin dtMax : ℝ} (h : dtMin < dtMax) :
    StrictMono (adaptiveStepRepaired dtMin dtMax) := by
  intro a b hab
  rw [adaptiveStepRepaired_def, adaptiveStepRepaired_def]
  have hsig :
      sigmoidAlphaRepaired (normalizedControl a) <
        sigmoidAlphaRepaired (normalizedControl b) :=
    sigmoidAlphaRepaired_strictAnti (normalizedControl_strictAnti hab)
  have hdiff : 0 < dtMax - dtMin := sub_pos.mpr h
  linarith [mul_lt_mul_of_pos_left hsig hdiff]

/-- On `EuclideanSpace ℝ (Fin 2)`, for any `dtMin < dtMax`, the repaired adaptive step size
assigns a strictly larger step to aligned unit vectors `(e₀, e₀)` than to opposed unit vectors
`(e₀, -e₀)`. -/
theorem adaptiveStepFromVectorsRepaired_aligned_gt_opposed {dtMin dtMax : ℝ}
    (h : dtMin < dtMax) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    adaptiveStepFromVectorsRepaired dtMin dtMax e₀ (-e₀) <
      adaptiveStepFromVectorsRepaired dtMin dtMax e₀ e₀ := by
  intro e₀
  have he0 : e₀ ≠ 0 := by simp [e₀, PiLp.single_eq_zero_iff]
  rw [adaptiveStepFromVectorsRepaired_def, adaptiveStepFromVectorsRepaired_def,
    cosSimilarity_neg_right, cosSimilarity_self he0]
  exact adaptiveStepRepaired_strictMono h (by norm_num)

/-- Simplified form of the paper's adaptive step size directly in terms of `Real.sigmoid (-5 * c)`:
`10 * ((1 - c) / 2 - 1 / 2) = -5 * c`. -/
theorem adaptiveStepPaper_eq_sigmoid_neg_five_mul (dtMin dtMax c : ℝ) :
    adaptiveStepPaper dtMin dtMax c = dtMin + (dtMax - dtMin) * Real.sigmoid (-5 * c) := by
  rw [adaptiveStepPaper_def, sigmoidAlpha_def, normalizedControl_def]
  congr 3
  ring

/-- Simplified form of the repaired adaptive step size directly in terms of `Real.sigmoid (5 * c)`:
`-10 * ((1 - c) / 2 - 1 / 2) = 5 * c`. -/
theorem adaptiveStepRepaired_eq_sigmoid_five_mul (dtMin dtMax c : ℝ) :
    adaptiveStepRepaired dtMin dtMax c = dtMin + (dtMax - dtMin) * Real.sigmoid (5 * c) := by
  rw [adaptiveStepRepaired_def, sigmoidAlphaRepaired_def, normalizedControl_def]
  congr 3
  ring

/-- At the endpoints `c = ±1` of cosine similarity, when `dtMin < dtMax`, the paper's formula
assigns a strictly smaller step at `c = 1` (aligned) than at `c = -1` (opposed). -/
theorem adaptiveStepPaper_one_lt_neg_one {dtMin dtMax : ℝ} (h : dtMin < dtMax) :
    adaptiveStepPaper dtMin dtMax 1 < adaptiveStepPaper dtMin dtMax (-1) :=
  adaptiveStepPaper_strictAnti h (by norm_num)

/-- At the endpoints `c = ±1` of cosine similarity, when `dtMin < dtMax`, the repaired formula
assigns a strictly smaller step at `c = -1` (opposed) than at `c = 1` (aligned). -/
theorem adaptiveStepRepaired_neg_one_lt_one {dtMin dtMax : ℝ} (h : dtMin < dtMax) :
    adaptiveStepRepaired dtMin dtMax (-1) < adaptiveStepRepaired dtMin dtMax 1 :=
  adaptiveStepRepaired_strictMono h (by norm_num)

/-- Cosine similarity of a nonzero vector `x` with a positive scalar multiple `a • x` is `1`. -/
theorem cosSimilarity_smul_self_of_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) {a : ℝ} (ha : 0 < a) :
    cosSimilarity x (a • x) = 1 := by
  rw [cosSimilarity_smul_right_of_pos ha, cosSimilarity_self hx]

/-- Cosine similarity of a nonzero vector `x` with a negative scalar multiple `a • x` is `-1`. -/
theorem cosSimilarity_smul_self_of_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) {a : ℝ} (ha : a < 0) :
    cosSimilarity x (a • x) = -1 := by
  have ha' : 0 < -a := neg_pos.mpr ha
  have hneg : a • x = -((-a) • x) := by rw [neg_smul, neg_neg]
  rw [hneg, cosSimilarity_neg_right, cosSimilarity_smul_right_of_pos ha', cosSimilarity_self hx]

/-- Connecting the linear Gaussian probability flow ODE velocity
`v t x = ((2 * t - 1) / ((1 - t) ^ 2 + t ^ 2)) • x` (Section 3) with the Section 4 adaptive
schedule: for `x ≠ 0`, `t₁ < 1 / 2` gives anti-aligned velocity (`cosSimilarity = -1`),
`1 / 2 < t₂` gives aligned velocity (`cosSimilarity = 1`), and the repaired adaptive step size
strictly increases from `t₁` to `t₂` whenever `dtMin < dtMax`. -/
theorem adaptiveStepFromVectorsRepaired_radial_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) {t₁ t₂ dtMin dtMax : ℝ}
    (ht₁ : t₁ < 1 / 2) (ht₂ : 1 / 2 < t₂) (hdt : dtMin < dtMax) :
    let v : ℝ → E → E := fun t y => ((2 * t - 1) / ((1 - t) ^ 2 + t ^ 2)) • y
    cosSimilarity x (v t₁ x) = -1 ∧
      cosSimilarity x (v t₂ x) = 1 ∧
      adaptiveStepFromVectorsRepaired dtMin dtMax x (v t₁ x) <
        adaptiveStepFromVectorsRepaired dtMin dtMax x (v t₂ x) := by
  intro v
  have hden₁ : 0 < (1 - t₁) ^ 2 + t₁ ^ 2 := by nlinarith [sq_nonneg (t₁ - 1 / 2)]
  have hden₂ : 0 < (1 - t₂) ^ 2 + t₂ ^ 2 := by nlinarith [sq_nonneg (t₂ - 1 / 2)]
  have ha₁ : (2 * t₁ - 1) / ((1 - t₁) ^ 2 + t₁ ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hden₁
  have ha₂ : 0 < (2 * t₂ - 1) / ((1 - t₂) ^ 2 + t₂ ^ 2) :=
    div_pos (by linarith) hden₂
  have hcos₁ : cosSimilarity x (v t₁ x) = -1 := cosSimilarity_smul_self_of_neg hx ha₁
  have hcos₂ : cosSimilarity x (v t₂ x) = 1 := cosSimilarity_smul_self_of_pos hx ha₂
  refine ⟨hcos₁, hcos₂, ?_⟩
  rw [adaptiveStepFromVectorsRepaired_def, adaptiveStepFromVectorsRepaired_def, hcos₁, hcos₂]
  exact adaptiveStepRepaired_neg_one_lt_one hdt

end AdaptiveStepSchedule

end Papers.arxiv_2512_00684
