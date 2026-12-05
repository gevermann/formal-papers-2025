module

/- Source paper attribution (adapted work):
Title: Criticality conditions in the Derrida-Retaux model with a random number of terms
Authors: Alexey Lotnikov, Anna Kotova
Source: arXiv:2502.02535 (v1), https://arxiv.org/abs/2502.02535
Journal: Zapiski Nauchnykh Seminarov POMI, 2024, Vol. 535, pp. 141-149
Copyright: Copyright (c) 2025 Alexey Lotnikov, Anna Kotova
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2502_02535.Model
public import Papers.arxiv_2502_02535.PgfMoments

/-!
# Derrida–Retaux Discriminant, Integrability Propagation, and Generating-Function Identities

This module develops the discriminant functional $D_0(s, m)$, forward and reverse exponential-moment
integrability propagation under the one-step Derrida–Retaux transition, and the generating-function
and derivative evolution equations (`arXiv:2502.02535v1`, Section 2 and Section 3.1):

1. **Discriminant functional**:
   `Papers.arxiv_2502_02535.derridaRetauxDiscr` ($D(s, m) = (m - 1) s F_\mu'(s) - a F_\mu(s)$),
   evaluation at $s = 0$, derivative representations `derivWithin` and `deriv`, continuity on
   $[0, s_0]$, existence of a strictly smaller point in $(1, s_0)$ preserving positivity, and
   reverse deduction of weighted and power integrability from $D(s, m) > 0$.
2. **Forward integrability for bounded count laws**:
   integrability of $v^m$ and $m v^m$ when $N \le M$ almost surely, and propagation of power and
   weighted-power integrability across `Papers.arxiv_2502_02535.derridaRetauxStep` and
   `Papers.arxiv_2502_02535.derridaRetauxLaw`.
3. **Reverse integrability propagation**:
   extraction of $s^k$ and $k s^k$ integrability for `ProbabilityTheory.compoundRandomSumMeasure`,
   the offspring law $\mu$, and the composed generating weight $(G_\mu(s))^m$ / $m (G_\mu(s))^m$
   under `Papers.arxiv_2502_02535.derridaRetauxStep` when $\nu(\{0\}) = 0$.
4. **Generating-function and derivative recurrences**:
   Taylor coefficients of $G_\nu \circ G_\mu$ at $0$, the one-step generating-function identities
   (mass and `iteratedDeriv` forms), the first-moment generating-weight recurrence, and the
   left-derivative and two-sided-derivative evolution formulas.

## Main declarations

- `Papers.arxiv_2502_02535.derridaRetauxDiscr`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_def`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_eq_derivWithin`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_eq_deriv`,
  `Papers.arxiv_2502_02535.continuousOn_derridaRetauxDiscr_Icc`,
  `Papers.arxiv_2502_02535.exists_lt_pos_derridaRetauxDiscr_of_pos`,
  `Papers.arxiv_2502_02535.integrable_mul_pow_of_derridaRetauxDiscr_pos`,
  `Papers.arxiv_2502_02535.integrable_pow_of_derridaRetauxDiscr_pos`: discriminant API and
  positivity
  consequences.
- `Papers.arxiv_2502_02535.integrable_pow_of_ae_le`,
  `Papers.arxiv_2502_02535.integrable_mul_pow_of_ae_le`,
  `Papers.arxiv_2502_02535.integrable_pow_derridaRetauxStep_of_ae_le`,
  `Papers.arxiv_2502_02535.integrable_mul_pow_derridaRetauxStep_of_ae_le`,
  `Papers.arxiv_2502_02535.integrable_pow_derridaRetauxLaw_of_ae_le`,
  `Papers.arxiv_2502_02535.integrable_mul_pow_derridaRetauxLaw_of_ae_le`: forward integrability
  under
  almost-surely bounded count laws.
- `Papers.arxiv_2502_02535.integrable_pow_compoundRandomSumMeasure_of_derridaRetauxStep`,
  `Papers.arxiv_2502_02535.integrable_pow_of_integrable_pow_derridaRetauxStep`,
  `Papers.arxiv_2502_02535.integrable_pow_pgf_of_integrable_pow_derridaRetauxStep`,
  `Papers.arxiv_2502_02535.integrable_mul_pow_pgf_of_integrable_pow_derridaRetauxStep`,
  `Papers.arxiv_2502_02535.integrable_mul_pow_of_lt_of_integrable_pow_derridaRetauxStep`,
  `Papers.arxiv_2502_02535.integrable_mul_pow_compoundRandomSumMeasure_of_derridaRetauxStep`:
  reverse
  integrability extraction from `Papers.arxiv_2502_02535.derridaRetauxStep`.
- `Papers.arxiv_2502_02535.iteratedDeriv_comp_pgf_zero`,
  `Papers.arxiv_2502_02535.pgf_derridaRetauxStep_eq`,
  `Papers.arxiv_2502_02535.pgf_derridaRetauxStep_eq_iteratedDeriv`,
  `Papers.arxiv_2502_02535.pgfFirstMoment_derridaRetauxStep_eq`,
  `Papers.arxiv_2502_02535.derivWithin_pgf_derridaRetauxStep_Iic`,
  `Papers.arxiv_2502_02535.deriv_pgf_derridaRetauxStep_eq`: generating-function and derivative
  evolution
  identities.

## Source correspondence

- `main.tex` (`arXiv:2502.02535v1`):
  - Section 2 (`D_0(s, m)`): `Papers.arxiv_2502_02535.derridaRetauxDiscr` and its discriminant
    API.
  - Section 3.1 (`\eqref{3}`): `Papers.arxiv_2502_02535.iteratedDeriv_comp_pgf_zero`,
    `Papers.arxiv_2502_02535.pgf_derridaRetauxStep_eq`,
    `Papers.arxiv_2502_02535.pgf_derridaRetauxStep_eq_iteratedDeriv`.
  - Section 3.1 (`\eqref{4}`): `Papers.arxiv_2502_02535.pgfFirstMoment_derridaRetauxStep_eq`,
    `Papers.arxiv_2502_02535.derivWithin_pgf_derridaRetauxStep_Iic`,
    `Papers.arxiv_2502_02535.deriv_pgf_derridaRetauxStep_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2502_02535

open ProbabilityTheory

private lemma pgf_nonneg {μ : Measure ℕ} {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ TauCeti.Probability.pgf id μ s := by
  rw [TauCeti.Probability.pgf_def]
  exact integral_nonneg fun k ↦ pow_nonneg hs (id k)

private lemma integrable_pow_derridaRetauxStep_of_compound {a : ℕ} {ν μ : Measure ℕ} {s : ℝ}
    (hs : 1 ≤ s) (h : Integrable (fun k : ℕ ↦ s ^ k) (compoundRandomSumMeasure ν μ)) :
    Integrable (fun k : ℕ ↦ s ^ k) (derridaRetauxStep a ν μ) := by
  rw [derridaRetauxStep_def, integrable_map_measure .of_discrete .of_discrete]
  refine h.mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun k ↦ ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hs) _)]
  exact pow_le_pow_right₀ hs (Nat.sub_le k a)

private lemma integrable_mul_pow_derridaRetauxStep_of_compound {a : ℕ} {ν μ : Measure ℕ} {s : ℝ}
    (hs : 1 ≤ s) (h : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) (compoundRandomSumMeasure ν μ)) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) (derridaRetauxStep a ν μ) := by
  rw [derridaRetauxStep_def, integrable_map_measure .of_discrete .of_discrete]
  refine h.mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun k ↦ ?_)
  rw [Function.comp_apply,
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hs) _))]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le k a)) (pow_le_pow_right₀ hs (Nat.sub_le k a))
    (pow_nonneg (zero_le_one.trans hs) _) (Nat.cast_nonneg k)

private lemma eq_dirac_zero_of_singleton_zero_eq_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h0 : μ {0} = 1) : μ = Measure.dirac 0 := by
  have hcompl : μ ({0} : Set ℕ)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton 0)).mpr h0
  rw [Measure.ext_iff_singleton]
  intro k
  by_cases hk : k = 0
  · subst hk
    simp [h0]
  · have hk0 : μ {k} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hk) hcompl
    simp [hk0, hk]

private lemma compoundRandomSumMeasure_dirac_zero_right (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    compoundRandomSumMeasure ν (Measure.dirac 0) = Measure.dirac 0 := by
  rw [compoundRandomSumMeasure_def]
  have hpow : (Measure.dirac (0 : ℕ)).convolutionPower = fun _ ↦ Measure.dirac 0 := by
    funext m
    rw [Measure.convolutionPower_dirac, nsmul_zero]
  rw [hpow, Measure.bind_const, measure_univ, one_smul]

private lemma derridaRetauxStep_dirac_zero_right (a : ℕ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] : derridaRetauxStep a ν (Measure.dirac 0) = Measure.dirac 0 := by
  rw [derridaRetauxStep_def, compoundRandomSumMeasure_dirac_zero_right, Measure.map_dirac,
    Nat.zero_sub]

private lemma pgf_dirac_zero : TauCeti.Probability.pgf id (Measure.dirac 0) = fun _ ↦ (1 : ℝ) := by
  funext s
  rw [TauCeti.Probability.pgf_def, integral_dirac]
  simp

/-! ### 1. Derrida–Retaux discriminant -/

section Discriminant

/-- The Derrida–Retaux discriminant $D(s, m) = (m - 1) s F_\mu'(s) - a F_\mu(s)$ associated with
tax $a \in \mathbb{N}$, law $\mu$ on $\mathbb{N}$, evaluation point $s \in \mathbb{R}$, and
multiplier $m \in \mathbb{R}$. -/
def derridaRetauxDiscr (a : ℕ) (μ : Measure ℕ) (s m : ℝ) : ℝ :=
  (m - 1) * pgfFirstMoment s μ - (a : ℝ) * TauCeti.Probability.pgf id μ s

/-- Definitional unfolding of `Papers.arxiv_2502_02535.derridaRetauxDiscr`. -/
theorem derridaRetauxDiscr_def (a : ℕ) (μ : Measure ℕ) (s m : ℝ) :
    derridaRetauxDiscr a μ s m =
      (m - 1) * pgfFirstMoment s μ - (a : ℝ) * TauCeti.Probability.pgf id μ s := rfl

/-- At $s = 0$, `Papers.arxiv_2502_02535.derridaRetauxDiscr` evaluates to $-(a : \mathbb{R}) \cdot
\mu_{\mathbb{R}}(\{0\})$. -/
@[simp, grind =]
theorem derridaRetauxDiscr_zero (a : ℕ) (μ : Measure ℕ) (m : ℝ) :
    derridaRetauxDiscr a μ 0 m = -(a : ℝ) * μ.real {0} := by
  rw [derridaRetauxDiscr_def, pgfFirstMoment_zero, TauCeti.Probability.pgf_zero]
  ring

/-- Left-derivative expression for `Papers.arxiv_2502_02535.derridaRetauxDiscr` at $s_0 > 0$ when
$k \mapsto s_0^k$ and $k \mapsto k s_0^k$ are $\mu$-integrable. -/
theorem derridaRetauxDiscr_eq_derivWithin (a : ℕ) {μ : Measure ℕ} {s₀ : ℝ} (m : ℝ) (hs0 : 0 < s₀)
    (hpow : Integrable (fun k : ℕ ↦ s₀ ^ k) μ)
    (hmul : Integrable (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k) μ) :
    derridaRetauxDiscr a μ s₀ m =
      (m - 1) * s₀ * derivWithin (TauCeti.Probability.pgf id μ) (Set.Iic s₀) s₀ -
        (a : ℝ) * TauCeti.Probability.pgf id μ s₀ := by
  rw [derridaRetauxDiscr_def, derivWithin_pgf_Iic_of_integrable hs0 hpow hmul, mul_assoc,
    mul_div_cancel₀ _ hs0.ne']

/-- Two-sided derivative expression for `Papers.arxiv_2502_02535.derridaRetauxDiscr` at $s \in (0,
s_0)$
when $k \mapsto s_0^k$ is $\mu$-integrable. -/
theorem derridaRetauxDiscr_eq_deriv (a : ℕ) {μ : Measure ℕ} {s s₀ : ℝ} (m : ℝ) (hs : 0 < s)
    (hlt : s < s₀) (hpow : Integrable (fun k : ℕ ↦ s₀ ^ k) μ) :
    derridaRetauxDiscr a μ s m =
      (m - 1) * s * deriv (TauCeti.Probability.pgf id μ) s -
        (a : ℝ) * TauCeti.Probability.pgf id μ s := by
  rw [derridaRetauxDiscr_def, deriv_pgf_of_integrable_of_lt hs hlt hpow, mul_assoc,
    mul_div_cancel₀ _ hs.ne']

/-- Continuity of $s \mapsto D(s, m)$ on $[0, s_0]$ for $s_0 \ge 0$ when $k \mapsto s_0^k$ and
$k \mapsto k s_0^k$ are $\mu$-integrable. -/
theorem continuousOn_derridaRetauxDiscr_Icc (a : ℕ) {μ : Measure ℕ} {s₀ : ℝ} (m : ℝ)
    (hs0 : 0 ≤ s₀) (hpow : Integrable (fun k : ℕ ↦ s₀ ^ k) μ)
    (hmul : Integrable (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k) μ) :
    ContinuousOn (fun s ↦ derridaRetauxDiscr a μ s m) (Set.Icc 0 s₀) := by
  have hfn : (fun s ↦ derridaRetauxDiscr a μ s m) =
      fun s ↦ (m - 1) * pgfFirstMoment s μ - (a : ℝ) * TauCeti.Probability.pgf id μ s :=
    funext fun s ↦ derridaRetauxDiscr_def a μ s m
  rw [hfn]
  exact (continuousOn_const.mul (continuousOn_pgfFirstMoment_Icc hs0 hmul)).sub
    (continuousOn_const.mul (continuousOn_pgf_Icc_of_integrable hs0 hpow))

/-- If $\mu$ is a finite measure on $\mathbb{N}$, $s_0 > 1$, $k \mapsto k s_0^k$ is
$\mu$-integrable, and $D(s_0, m) > 0$, then there exists $s \in (1, s_0)$ with $D(s, m) > 0$. -/
theorem exists_lt_pos_derridaRetauxDiscr_of_pos {a : ℕ} {μ : Measure ℕ} [IsFiniteMeasure μ]
    {s₀ m : ℝ} (hs0 : 1 < s₀) (hmul : Integrable (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k) μ)
    (hpos : 0 < derridaRetauxDiscr a μ s₀ m) :
    ∃ s ∈ Set.Ioo 1 s₀, 0 < derridaRetauxDiscr a μ s m := by
  have hpow : Integrable (fun k : ℕ ↦ s₀ ^ k) μ :=
    integrable_pow_of_integrable_mul_pow hs0.le hmul
  have hcont := continuousOn_derridaRetauxDiscr_Icc a m (zero_le_one.trans hs0.le) hpow hmul
  have hwithin : ContinuousWithinAt (fun s ↦ derridaRetauxDiscr a μ s m) (Set.Icc 0 s₀) s₀ :=
    hcont s₀ ⟨zero_le_one.trans hs0.le, le_rfl⟩
  have hev : ∀ᶠ s in 𝓝[Set.Icc 0 s₀] s₀, 0 < derridaRetauxDiscr a μ s m :=
    hwithin.eventually (Ioi_mem_nhds hpos)
  have hle : 𝓝[<] s₀ ≤ 𝓝[Set.Icc 0 s₀] s₀ :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hs0) fun _ hs ↦
      ⟨zero_le_one.trans hs.1.le, hs.2.le⟩)
  obtain ⟨s, hspos, hsIoo⟩ := ((hev.filter_mono hle).and (Ioo_mem_nhdsLT hs0)).exists
  exact ⟨s, hsIoo, hspos⟩

/-- Positivity of $D(s, m)$ with $s \ge 1$ and $m > 1$ implies $\mu$-integrability of
$k \mapsto k s^k$. -/
theorem integrable_mul_pow_of_derridaRetauxDiscr_pos {a : ℕ} {μ : Measure ℕ} {s m : ℝ}
    (hs : 1 ≤ s) (hm : 1 < m) (hdiscr : 0 < derridaRetauxDiscr a μ s m) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ := by
  have hpgf_nn : 0 ≤ TauCeti.Probability.pgf id μ s := pgf_nonneg (zero_le_one.trans hs)
  have hmom_pos : 0 < pgfFirstMoment s μ := by
    rw [derridaRetauxDiscr_def] at hdiscr
    have ha_nn : 0 ≤ (a : ℝ) * TauCeti.Probability.pgf id μ s :=
      mul_nonneg (Nat.cast_nonneg a) hpgf_nn
    have hmul_pos : 0 < (m - 1) * pgfFirstMoment s μ := by linarith
    exact pos_of_mul_pos_right hmul_pos (sub_nonneg.mpr hm.le)
  by_contra hnot
  rw [pgfFirstMoment_def, integral_undef hnot] at hmom_pos
  exact lt_irrefl 0 hmom_pos

/-- For a finite measure $\mu$ on $\mathbb{N}$, positivity of $D(s, m)$ with $s \ge 1$ and $m > 1$
implies $\mu$-integrability of $k \mapsto s^k$. -/
theorem integrable_pow_of_derridaRetauxDiscr_pos {a : ℕ} {μ : Measure ℕ} [IsFiniteMeasure μ]
    {s m : ℝ} (hs : 1 ≤ s) (hm : 1 < m) (hdiscr : 0 < derridaRetauxDiscr a μ s m) :
    Integrable (fun k : ℕ ↦ s ^ k) μ :=
  integrable_pow_of_integrable_mul_pow hs
    (integrable_mul_pow_of_derridaRetauxDiscr_pos hs hm hdiscr)

end Discriminant

/-! ### 2. Forward integrability for bounded count laws -/

section ForwardIntegrability

/-- For a finite measure $\nu$ on $\mathbb{N}$ supported on $m \le M$ almost everywhere and
$v \ge 0$, $m \mapsto v^m$ is $\nu$-integrable. -/
theorem integrable_pow_of_ae_le {ν : Measure ℕ} [IsFiniteMeasure ν] {v M : ℝ} (hv : 0 ≤ v)
    (hM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M) : Integrable (fun m : ℕ ↦ v ^ m) ν := by
  let K : ℕ := Nat.floor (max M 0)
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((max 1 v) ^ K) ?_
  filter_upwards [hM] with m hm
  have hmK : m ≤ K := Nat.le_floor (hm.trans (le_max_left M 0))
  rw [Real.norm_of_nonneg (pow_nonneg hv m)]
  calc
    v ^ m ≤ (max 1 v) ^ m := pow_le_pow_left₀ hv (le_max_right 1 v) m
    _ ≤ (max 1 v) ^ K := pow_le_pow_right₀ (le_max_left 1 v) hmK

/-- For a finite measure $\nu$ on $\mathbb{N}$ supported on $m \le M$ almost everywhere and
$v \ge 0$, $m \mapsto m v^m$ is $\nu$-integrable. -/
theorem integrable_mul_pow_of_ae_le {ν : Measure ℕ} [IsFiniteMeasure ν] {v M : ℝ} (hv : 0 ≤ v)
    (hM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M) : Integrable (fun m : ℕ ↦ (m : ℝ) * v ^ m) ν := by
  let K : ℕ := Nat.floor (max M 0)
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    ((K : ℝ) * (max 1 v) ^ K) ?_
  filter_upwards [hM] with m hm
  have hmK : m ≤ K := Nat.le_floor (hm.trans (le_max_left M 0))
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hv m))]
  exact mul_le_mul (Nat.cast_le.mpr hmK)
    ((pow_le_pow_left₀ hv (le_max_right 1 v) m).trans
      (pow_le_pow_right₀ (le_max_left 1 v) hmK))
    (pow_nonneg hv m) (Nat.cast_nonneg K)

/-- For a finite measure $\nu$ on $\mathbb{N}$ with $m \le M$ almost everywhere and $s \ge 1$,
$\mu$-integrability of $k \mapsto s^k$ propagates across
`Papers.arxiv_2502_02535.derridaRetauxStep`. -/
theorem integrable_pow_derridaRetauxStep_of_ae_le {ν μ : Measure ℕ} [IsFiniteMeasure ν]
    (a : ℕ) {s M : ℝ} (hs : 1 ≤ s) (hM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M)
    (hμ : Integrable (fun k : ℕ ↦ s ^ k) μ) :
    Integrable (fun k : ℕ ↦ s ^ k) (derridaRetauxStep a ν μ) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hν : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m) ν :=
    integrable_pow_of_ae_le (pgf_nonneg hs0) hM
  exact integrable_pow_derridaRetauxStep_of_compound hs
    (integrable_pow_compoundRandomSumMeasure hs0 hμ hν)

/-- For a finite measure $\nu$ on $\mathbb{N}$ with $m \le M$ almost everywhere, a probability
measure $\mu$ on $\mathbb{N}$, and $s \ge 1$, $\mu$-integrability of $k \mapsto k s^k$ propagates
across `Papers.arxiv_2502_02535.derridaRetauxStep`. -/
theorem integrable_mul_pow_derridaRetauxStep_of_ae_le {ν μ : Measure ℕ} [IsFiniteMeasure ν]
    [IsProbabilityMeasure μ] (a : ℕ) {s M : ℝ} (hs : 1 ≤ s) (hM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M)
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) (derridaRetauxStep a ν μ) := by
  have hμ_pow : Integrable (fun k : ℕ ↦ s ^ k) μ := integrable_pow_of_integrable_mul_pow hs hμ
  have hν : Integrable (fun m : ℕ ↦ (m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ m) ν :=
    integrable_mul_pow_of_ae_le (pgf_nonneg (zero_le_one.trans hs)) hM
  exact integrable_mul_pow_derridaRetauxStep_of_compound hs
    (integrable_mul_pow_compoundRandomSumMeasure hs hμ_pow hμ hν)

/-- For a finite measure $\nu$ on $\mathbb{N}$ with $m \le M$ almost everywhere and $s \ge 1$,
$\mu_0$-integrability of $k \mapsto s^k$ propagates to every step of
`Papers.arxiv_2502_02535.derridaRetauxLaw`. -/
theorem integrable_pow_derridaRetauxLaw_of_ae_le {μ₀ ν : Measure ℕ} [IsFiniteMeasure ν]
    (a : ℕ) {s M : ℝ} (hs : 1 ≤ s) (hM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M)
    (hμ₀ : Integrable (fun k : ℕ ↦ s ^ k) μ₀) (n : ℕ) :
    Integrable (fun k : ℕ ↦ s ^ k) (derridaRetauxLaw a μ₀ ν n) := by
  induction n with
  | zero => rw [derridaRetauxLaw_zero]; exact hμ₀
  | succ n ih =>
    rw [derridaRetauxLaw_succ]
    exact integrable_pow_derridaRetauxStep_of_ae_le a hs hM ih

/-- For probability measures $\mu_0, \nu$ on $\mathbb{N}$ with $m \le M$ $\nu$-almost everywhere
and $s \ge 1$, $\mu_0$-integrability of $k \mapsto k s^k$ propagates to every step of
`Papers.arxiv_2502_02535.derridaRetauxLaw`. -/
theorem integrable_mul_pow_derridaRetauxLaw_of_ae_le {μ₀ ν : Measure ℕ} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure ν] (a : ℕ) {s M : ℝ} (hs : 1 ≤ s) (hM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M)
    (hμ₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ₀) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) (derridaRetauxLaw a μ₀ ν n) := by
  induction n with
  | zero => rw [derridaRetauxLaw_zero]; exact hμ₀
  | succ n ih =>
    rw [derridaRetauxLaw_succ]
    exact integrable_mul_pow_derridaRetauxStep_of_ae_le a hs hM ih

end ForwardIntegrability

/-! ### 3. Reverse integrability propagation -/

section ReverseIntegrability

/-- For $s \ge 1$, integrability of $k \mapsto s^k$ under
`Papers.arxiv_2502_02535.derridaRetauxStep`
implies integrability of $k \mapsto s^k$ under `ProbabilityTheory.compoundRandomSumMeasure`. -/
theorem integrable_pow_compoundRandomSumMeasure_of_derridaRetauxStep {a : ℕ} {ν μ : Measure ℕ}
    {s : ℝ} (hs : 1 ≤ s) (h : Integrable (fun k : ℕ ↦ s ^ k) (derridaRetauxStep a ν μ)) :
    Integrable (fun k : ℕ ↦ s ^ k) (compoundRandomSumMeasure ν μ) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  rw [derridaRetauxStep_def, integrable_map_measure .of_discrete .of_discrete] at h
  refine (h.const_mul (s ^ a)).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg hs0 k)]
  rcases le_or_gt a k with hak | hka
  · rw [Function.comp_apply, ← pow_add, add_tsub_cancel_of_le hak]
  · rw [Function.comp_apply, Nat.sub_eq_zero_of_le hka.le, pow_zero, mul_one]
    exact pow_le_pow_right₀ hs hka.le

/-- For probability measures $\nu, \mu$ on $\mathbb{N}$ with $\nu(\{0\}) = 0$ and $s \ge 1$,
integrability of $k \mapsto s^k$ under `Papers.arxiv_2502_02535.derridaRetauxStep` implies
$\mu$-integrability of $k \mapsto s^k$. -/
theorem integrable_pow_of_integrable_pow_derridaRetauxStep {a : ℕ} {ν μ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hν0 : ν {0} = 0) {s : ℝ} (hs : 1 ≤ s)
    (h : Integrable (fun k : ℕ ↦ s ^ k) (derridaRetauxStep a ν μ)) :
    Integrable (fun k : ℕ ↦ s ^ k) μ :=
  integrable_pow_of_integrable_pow_compoundRandomSumMeasure hν0 hs
    (integrable_pow_compoundRandomSumMeasure_of_derridaRetauxStep hs h)

/-- For probability measures $\nu, \mu$ on $\mathbb{N}$ with $\nu(\{0\}) = 0$ and $s \ge 1$,
integrability of $k \mapsto s^k$ under `Papers.arxiv_2502_02535.derridaRetauxStep` implies
$\nu$-integrability of $m \mapsto (G_\mu(s))^m$. -/
theorem integrable_pow_pgf_of_integrable_pow_derridaRetauxStep {a : ℕ} {ν μ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hν0 : ν {0} = 0) {s : ℝ} (hs : 1 ≤ s)
    (h : Integrable (fun k : ℕ ↦ s ^ k) (derridaRetauxStep a ν μ)) :
    Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m) ν :=
  integrable_pow_pgf_of_integrable_pow_compoundRandomSumMeasure hs
    (integrable_pow_of_integrable_pow_derridaRetauxStep hν0 hs h)
    (integrable_pow_compoundRandomSumMeasure_of_derridaRetauxStep hs h)

/-- For a finite-mean probability measure $\nu$ with $\nu(\{0\}) = 0$, a probability measure $\mu$,
and $1 \le s < s'$, integrability of $k \mapsto (s')^k$ under
`Papers.arxiv_2502_02535.derridaRetauxStep` implies $\nu$-integrability of $m \mapsto m
(G_\mu(s))^m$. -/
theorem integrable_mul_pow_pgf_of_integrable_pow_derridaRetauxStep {a : ℕ} {ν μ : Measure ℕ}
    [hν : HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (hν0 : ν {0} = 0) {s s' : ℝ}
    (hs : 1 ≤ s) (hlt : s < s')
    (h : Integrable (fun k : ℕ ↦ s' ^ k) (derridaRetauxStep a ν μ)) :
    Integrable (fun m : ℕ ↦ (m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ m) ν := by
  have hμ0_le : μ {0} ≤ 1 := (measure_mono (Set.subset_univ _)).trans measure_univ.le
  rcases eq_or_lt_of_le hμ0_le with hμ0 | hμ0
  · have hdirac : μ = Measure.dirac 0 := eq_dirac_zero_of_singleton_zero_eq_one hμ0
    rw [hdirac, pgf_dirac_zero]
    simpa using hν.integrable_natCast
  · have hs' : 1 ≤ s' := hs.trans hlt.le
    have hμ' : Integrable (fun k : ℕ ↦ s' ^ k) μ :=
      integrable_pow_of_integrable_pow_derridaRetauxStep hν0 hs' h
    have hν' : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s') ^ m) ν :=
      integrable_pow_pgf_of_integrable_pow_derridaRetauxStep hν0 hs' h
    have hv_nn : 0 ≤ TauCeti.Probability.pgf id μ s := pgf_nonneg (zero_le_one.trans hs)
    have hv_lt : TauCeti.Probability.pgf id μ s < TauCeti.Probability.pgf id μ s' :=
      strictMonoOn_pgf_of_singleton_zero_lt_one hμ0 (zero_le_one.trans hs) hlt hμ'
    exact integrable_mul_pow_of_lt_of_integrable_pow hv_nn hv_lt hν'

/-- For probability measures $\nu, \mu$ on $\mathbb{N}$ with $\nu(\{0\}) = 0$ and $1 \le s < s'$,
integrability of $k \mapsto (s')^k$ under `Papers.arxiv_2502_02535.derridaRetauxStep` implies
$\mu$-integrability of $k \mapsto k s^k$. -/
theorem integrable_mul_pow_of_lt_of_integrable_pow_derridaRetauxStep {a : ℕ} {ν μ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hν0 : ν {0} = 0) {s s' : ℝ}
    (hs : 1 ≤ s) (hlt : s < s')
    (h : Integrable (fun k : ℕ ↦ s' ^ k) (derridaRetauxStep a ν μ)) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ :=
  integrable_mul_pow_of_lt_of_integrable_pow (zero_le_one.trans hs) hlt
    (integrable_pow_of_integrable_pow_derridaRetauxStep hν0 (hs.trans hlt.le) h)

/-- For $1 \le s < s'$, integrability of $k \mapsto (s')^k$ under
`Papers.arxiv_2502_02535.derridaRetauxStep` implies integrability of $k \mapsto k s^k$ under
`ProbabilityTheory.compoundRandomSumMeasure`. -/
theorem integrable_mul_pow_compoundRandomSumMeasure_of_derridaRetauxStep {a : ℕ}
    {ν μ : Measure ℕ} {s s' : ℝ} (hs : 1 ≤ s) (hlt : s < s')
    (h : Integrable (fun k : ℕ ↦ s' ^ k) (derridaRetauxStep a ν μ)) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) (compoundRandomSumMeasure ν μ) :=
  integrable_mul_pow_of_lt_of_integrable_pow (zero_le_one.trans hs) hlt
    (integrable_pow_compoundRandomSumMeasure_of_derridaRetauxStep (hs.trans hlt.le) h)

end ReverseIntegrability

/-! ### 4. Generating-function evolution equations -/

section GeneratingFunctionIdentities

private lemma measure_singleton_lt_top_of_integrable_pow {ρ : Measure ℕ} {s : ℝ} (hs : 0 < s)
    (hpow : Integrable (fun k : ℕ ↦ s ^ k) ρ) (p : ℕ) : ρ {p} < ⊤ := by
  have h0 : ‖s ^ p‖ₑ ≠ 0 := by
    rw [eNorm_ne_zero]
    exact (pow_pos hs p).ne'
  have hin : IntegrableOn (fun k : ℕ ↦ s ^ k) {p} ρ := hpow.integrableOn
  rw [integrableOn_singleton_iff] at hin
  exact hin.resolve_left h0

private lemma integrable_singleton_indicator {ρ : Measure ℕ} (p : ℕ) (hfin : ρ {p} < ⊤)
    (c : ℝ) : Integrable (({p} : Set ℕ).indicator fun _ ↦ c) ρ := by
  rw [integrable_indicator_iff (measurableSet_singleton p), integrableOn_singleton_iff]
  exact Or.inr hfin

private lemma integral_singleton_indicator (ρ : Measure ℕ) (p : ℕ) (c : ℝ) :
    ∫ k : ℕ, ({p} : Set ℕ).indicator (fun _ ↦ c) k ∂ρ = ρ.real {p} * c := by
  rw [integral_indicator (measurableSet_singleton p), integral_singleton, smul_eq_mul]

private lemma sum_range_indicator_singleton (a k : ℕ) (f : ℕ → ℝ) (hk : k < a) :
    (∑ p ∈ Finset.range a, ({p} : Set ℕ).indicator (fun _ ↦ f p) k) = f k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro p _ hpk
    simp [Set.indicator_of_notMem, hpk.symm]
  · intro hmem
    exact absurd (Finset.mem_range.mpr hk) hmem

private lemma sum_range_indicator_singleton_of_le {a k : ℕ} (hak : a ≤ k) (f : ℕ → ℝ) :
    (∑ p ∈ Finset.range a, ({p} : Set ℕ).indicator (fun _ ↦ f p) k) = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpk : p ≠ k := ((Finset.mem_range.mp hp).trans_le hak).ne
  simp [Set.indicator_of_notMem, hpk.symm]

private lemma pow_div_pow_of_le {s : ℝ} (hs : 0 < s) {a k : ℕ} (hak : a ≤ k) :
    s ^ k / s ^ a = s ^ (k - a) := by
  have hk : (k - a) + a = k := Nat.sub_add_cancel hak
  nth_rw 1 [← hk]
  rw [pow_add, mul_div_cancel_right₀ _ (pow_pos hs a).ne']

private lemma pow_div_pow_of_lt {s : ℝ} (hs : 0 < s) {k a : ℕ} (hka : k < a) :
    s ^ k / s ^ a = 1 / s ^ (a - k) := by
  have ha : k + (a - k) = a := Nat.add_sub_of_le hka.le
  nth_rw 1 [← ha]
  rw [pow_add, div_mul_eq_div_div, div_self (pow_pos hs k).ne']

/-- For probability measures $\nu, \mu$ on $\mathbb{N}$, the $p$-th derivative of
$t \mapsto G_\nu(G_\mu(t))$ at $0$ equals $p!\,\mathcal{C}(\nu, \mu)_{\mathbb{R}}(\{p\})$. -/
theorem iteratedDeriv_comp_pgf_zero (ν μ : Measure ℕ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (p : ℕ) :
    iteratedDeriv p (fun t ↦ TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ t)) 0 =
      (p.factorial : ℝ) * (compoundRandomSumMeasure ν μ).real {p} := by
  have hev : (fun t : ℝ ↦ TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ t)) =ᶠ[𝓝 0]
      TauCeti.Probability.pgf id (compoundRandomSumMeasure ν μ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with t ht
    exact (pgf_compoundRandomSumMeasure ν μ ⟨ht.1.le, ht.2.le⟩).symm
  rw [hev.iteratedDeriv_eq p, TauCeti.Probability.iteratedDeriv_pgf_zero]

/-- Mass-series form of the generating-function recurrence for
`Papers.arxiv_2502_02535.derridaRetauxStep` at $s > 0$ when $k \mapsto s^k$ is integrable under
$\rho = \mathcal{C}(\nu, \mu)$. -/
theorem pgf_derridaRetauxStep_eq (a : ℕ) {ν μ : Measure ℕ} {s : ℝ} (hs : 0 < s)
    (h : Integrable (fun k : ℕ ↦ s ^ k) (compoundRandomSumMeasure ν μ)) :
    TauCeti.Probability.pgf id (derridaRetauxStep a ν μ) s =
      TauCeti.Probability.pgf id (compoundRandomSumMeasure ν μ) s / s ^ a +
        ∑ p ∈ Finset.range a,
          (compoundRandomSumMeasure ν μ).real {p} * (1 - 1 / s ^ (a - p)) := by
  have hpt : ∀ k : ℕ, s ^ (k - a) = s ^ k / s ^ a +
      ∑ p ∈ Finset.range a,
        ({p} : Set ℕ).indicator (fun _ ↦ 1 - 1 / s ^ (a - p)) k := fun k ↦ by
    by_cases hka : k < a
    · rw [Nat.sub_eq_zero_of_le hka.le, pow_zero,
        sum_range_indicator_singleton a k (fun p ↦ 1 - 1 / s ^ (a - p)) hka,
        pow_div_pow_of_lt hs hka]
      ring
    · have hak : a ≤ k := Nat.le_of_not_lt hka
      rw [sum_range_indicator_singleton_of_le hak, pow_div_pow_of_le hs hak, add_zero]
  have hfin : ∀ p : ℕ, (compoundRandomSumMeasure ν μ) {p} < ⊤ :=
    measure_singleton_lt_top_of_integrable_pow hs h
  have hint_sum : Integrable (fun k : ℕ ↦ ∑ p ∈ Finset.range a,
      ({p} : Set ℕ).indicator (fun _ ↦ 1 - 1 / s ^ (a - p)) k)
      (compoundRandomSumMeasure ν μ) :=
    integrable_finsetSum _ fun p _ ↦ integrable_singleton_indicator p (hfin p) _
  rw [TauCeti.Probability.pgf_def, derridaRetauxStep_def,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  simp only [id_eq]
  simp_rw [hpt]
  rw [integral_add (h.div_const (s ^ a)) hint_sum, integral_div,
    integral_finsetSum _ fun p _ ↦ integrable_singleton_indicator p (hfin p) _,
    ← TauCeti.Probability.pgf_def]
  change TauCeti.Probability.pgf id (compoundRandomSumMeasure ν μ) s / s ^ a + _ = _
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact integral_singleton_indicator (compoundRandomSumMeasure ν μ) p _

/-- Generating-function recurrence identity for `Papers.arxiv_2502_02535.derridaRetauxStep` at $s
> 0$
under probability laws $\nu, \mu$ and integrability of $s^k$ under $\mu$ and $(G_\mu(s))^m$
under $\nu$. -/
theorem pgf_derridaRetauxStep_eq_iteratedDeriv (a : ℕ) {ν μ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 < s)
    (hμ : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hν : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m) ν) :
    TauCeti.Probability.pgf id (derridaRetauxStep a ν μ) s =
      TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ a +
        ∑ p ∈ Finset.range a,
          iteratedDeriv p (fun t ↦ TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ t))
              0 /
            (p.factorial : ℝ) * (1 - 1 / s ^ (a - p)) := by
  have hcomp := integrable_pow_compoundRandomSumMeasure hs.le hμ hν
  rw [pgf_derridaRetauxStep_eq a hs hcomp,
    pgf_compoundRandomSumMeasure_of_integrable hs.le hμ hν]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [iteratedDeriv_comp_pgf_zero ν μ p,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr p.factorial_ne_zero)]

/-- First-moment generating-weight recurrence for `Papers.arxiv_2502_02535.derridaRetauxStep` at
$s > 0$
when $k \mapsto s^k$ and $k \mapsto k s^k$ are integrable under $\rho = \mathcal{C}(\nu, \mu)$. -/
theorem pgfFirstMoment_derridaRetauxStep_eq (a : ℕ) {ν μ : Measure ℕ} {s : ℝ} (hs : 0 < s)
    (hpow : Integrable (fun k : ℕ ↦ s ^ k) (compoundRandomSumMeasure ν μ))
    (hmul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) (compoundRandomSumMeasure ν μ)) :
    pgfFirstMoment s (derridaRetauxStep a ν μ) =
      pgfFirstMoment s (compoundRandomSumMeasure ν μ) / s ^ a -
        (a : ℝ) * (TauCeti.Probability.pgf id (compoundRandomSumMeasure ν μ) s / s ^ a) +
        ∑ p ∈ Finset.range a,
          (compoundRandomSumMeasure ν μ).real {p} * ((a - p : ℝ) / s ^ (a - p)) := by
  have hpt : ∀ k : ℕ, ((k - a : ℕ) : ℝ) * s ^ (k - a) =
      ((k : ℝ) * s ^ k) / s ^ a - (a : ℝ) * (s ^ k / s ^ a) +
        ∑ p ∈ Finset.range a,
          ({p} : Set ℕ).indicator (fun _ ↦ (a - p : ℝ) / s ^ (a - p)) k := fun k ↦ by
    by_cases hka : k < a
    · rw [Nat.sub_eq_zero_of_le hka.le, Nat.cast_zero, zero_mul,
        sum_range_indicator_singleton a k (fun p ↦ (a - p : ℝ) / s ^ (a - p)) hka,
        mul_div_assoc, pow_div_pow_of_lt hs hka]
      ring
    · have hak : a ≤ k := Nat.le_of_not_lt hka
      rw [sum_range_indicator_singleton_of_le hak, add_zero, Nat.cast_sub hak,
        mul_div_assoc, pow_div_pow_of_le hs hak]
      ring
  have hfin : ∀ p : ℕ, (compoundRandomSumMeasure ν μ) {p} < ⊤ :=
    measure_singleton_lt_top_of_integrable_pow hs hpow
  have hint1 : Integrable (fun k : ℕ ↦ ((k : ℝ) * s ^ k) / s ^ a - (a : ℝ) * (s ^ k / s ^ a))
      (compoundRandomSumMeasure ν μ) :=
    (hmul.div_const (s ^ a)).sub ((hpow.div_const (s ^ a)).const_mul (a : ℝ))
  have hint2 : Integrable (fun k : ℕ ↦ ∑ p ∈ Finset.range a,
      ({p} : Set ℕ).indicator (fun _ ↦ (a - p : ℝ) / s ^ (a - p)) k)
      (compoundRandomSumMeasure ν μ) :=
    integrable_finsetSum _ fun p _ ↦ integrable_singleton_indicator p (hfin p) _
  rw [pgfFirstMoment_def, derridaRetauxStep_def,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [hpt]
  rw [integral_add hint1 hint2,
    integral_sub (hmul.div_const (s ^ a)) ((hpow.div_const (s ^ a)).const_mul (a : ℝ)),
    integral_div, integral_const_mul, integral_div,
    ← pgfFirstMoment_def, ← TauCeti.Probability.pgf_def,
    integral_finsetSum _ fun p _ ↦ integrable_singleton_indicator p (hfin p) _]
  change _ - (a : ℝ) * (TauCeti.Probability.pgf id (compoundRandomSumMeasure ν μ) s / s ^ a) +
    _ = _
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact integral_singleton_indicator (compoundRandomSumMeasure ν μ) p _

private lemma pgfFirstMoment_derridaRetauxStep_div_eq (a : ℕ) {ν μ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {s Dν Dμ : ℝ} (hs : 1 ≤ s)
    (hμ_pow : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hμ_mul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ)
    (hν_pow : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m) ν)
    (hν_mul : Integrable (fun m : ℕ ↦ (m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ m) ν)
    (hDμ : Dμ = pgfFirstMoment s μ / s)
    (hDν : Dν = pgfFirstMoment (TauCeti.Probability.pgf id μ s) ν /
      TauCeti.Probability.pgf id μ s) :
    pgfFirstMoment s (derridaRetauxStep a ν μ) / s =
      Dν * Dμ / s ^ a -
        (a : ℝ) * (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ (a + 1)) +
        ∑ p ∈ Finset.range a,
          iteratedDeriv p (fun t ↦ TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ t))
              0 *
            ((a - p : ℝ) / (p.factorial : ℝ)) * (1 / s ^ (a - p + 1)) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hv_pos : 0 < TauCeti.Probability.pgf id μ s :=
    zero_lt_one.trans_le (one_le_pgf_of_one_le hs hμ_pow)
  have hcomp_pow := integrable_pow_compoundRandomSumMeasure hs_pos.le hμ_pow hν_pow
  have hcomp_mul := integrable_mul_pow_compoundRandomSumMeasure hs hμ_pow hμ_mul hν_mul
  rw [pgfFirstMoment_derridaRetauxStep_eq a hs_pos hcomp_pow hcomp_mul,
    pgfFirstMoment_compoundRandomSumMeasure hs hμ_pow hμ_mul hν_mul,
    pgf_compoundRandomSumMeasure_of_integrable hs_pos.le hμ_pow hν_pow,
    hDμ, hDν]
  have hsum : (∑ p ∈ Finset.range a,
      (compoundRandomSumMeasure ν μ).real {p} * ((a - p : ℝ) / s ^ (a - p))) / s =
      ∑ p ∈ Finset.range a,
        iteratedDeriv p (fun t ↦ TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ t))
            0 *
          ((a - p : ℝ) / (p.factorial : ℝ)) * (1 / s ^ (a - p + 1)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [iteratedDeriv_comp_pgf_zero ν μ p, pow_succ]
    have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
    have hsp : s ^ (a - p) ≠ 0 := (pow_pos hs_pos _).ne'
    field_simp [hs_pos.ne', hfac, hsp]
  have hterm1 : (pgfFirstMoment (TauCeti.Probability.pgf id μ s) ν /
        TauCeti.Probability.pgf id μ s * pgfFirstMoment s μ / s ^ a -
      (a : ℝ) * (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ a)) / s =
      (pgfFirstMoment (TauCeti.Probability.pgf id μ s) ν / TauCeti.Probability.pgf id μ s) *
          (pgfFirstMoment s μ / s) / s ^ a -
        (a : ℝ) *
          (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ (a + 1)) := by
    rw [pow_succ]
    have hsa : s ^ a ≠ 0 := (pow_pos hs_pos a).ne'
    field_simp [hs_pos.ne', hv_pos.ne', hsa]
  rw [add_div, hterm1, hsum]

/-- Left-derivative recurrence identity (`Set.Iic s₀`) for
`Papers.arxiv_2502_02535.derridaRetauxStep`
at $s_0 \ge 1$ under probability laws $\nu, \mu$ and first-moment integrability at $s_0$ and
$G_\mu(s_0)$. -/
theorem derivWithin_pgf_derridaRetauxStep_Iic (a : ℕ) {ν μ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {s₀ : ℝ} (hs0 : 1 ≤ s₀)
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k) μ)
    (hν : Integrable (fun m : ℕ ↦ (m : ℝ) * (TauCeti.Probability.pgf id μ s₀) ^ m) ν) :
    derivWithin (TauCeti.Probability.pgf id (derridaRetauxStep a ν μ)) (Set.Iic s₀) s₀ =
      derivWithin (TauCeti.Probability.pgf id ν) (Set.Iic (TauCeti.Probability.pgf id μ s₀))
          (TauCeti.Probability.pgf id μ s₀) *
        derivWithin (TauCeti.Probability.pgf id μ) (Set.Iic s₀) s₀ / s₀ ^ a -
        (a : ℝ) * (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s₀) /
          s₀ ^ (a + 1)) +
        ∑ p ∈ Finset.range a,
          iteratedDeriv p (fun t ↦ TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ t))
              0 *
            ((a - p : ℝ) / (p.factorial : ℝ)) * (1 / s₀ ^ (a - p + 1)) := by
  have hs0_pos : 0 < s₀ := zero_lt_one.trans_le hs0
  have hμ_pow : Integrable (fun k : ℕ ↦ s₀ ^ k) μ :=
    integrable_pow_of_integrable_mul_pow hs0 hμ
  have hv0_ge : 1 ≤ TauCeti.Probability.pgf id μ s₀ := one_le_pgf_of_one_le hs0 hμ_pow
  have hv0_pos : 0 < TauCeti.Probability.pgf id μ s₀ := zero_lt_one.trans_le hv0_ge
  have hν_pow : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s₀) ^ m) ν :=
    integrable_pow_of_integrable_mul_pow hv0_ge hν
  have hcomp_pow := integrable_pow_compoundRandomSumMeasure hs0_pos.le hμ_pow hν_pow
  have hcomp_mul := integrable_mul_pow_compoundRandomSumMeasure hs0 hμ_pow hμ hν
  have hstep_pow := integrable_pow_derridaRetauxStep_of_compound (a := a) hs0 hcomp_pow
  have hstep_mul := integrable_mul_pow_derridaRetauxStep_of_compound (a := a) hs0 hcomp_mul
  rw [derivWithin_pgf_Iic_of_integrable hs0_pos hstep_pow hstep_mul]
  exact pgfFirstMoment_derridaRetauxStep_div_eq a hs0 hμ_pow hμ hν_pow hν
    (derivWithin_pgf_Iic_of_integrable hs0_pos hμ_pow hμ)
    (derivWithin_pgf_Iic_of_integrable hv0_pos hν_pow hν)

/-- Two-sided derivative recurrence identity for `Papers.arxiv_2502_02535.derridaRetauxStep` at
$s \in [1, s_0)$ under probability laws $\nu, \mu$ when $s_0^k$ is $\mu$-integrable and
$(G_\mu(s_0))^m$ is $\nu$-integrable. -/
theorem deriv_pgf_derridaRetauxStep_eq (a : ℕ) {ν μ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {s s₀ : ℝ} (hs : 1 ≤ s) (hlt : s < s₀)
    (hμ : Integrable (fun k : ℕ ↦ s₀ ^ k) μ)
    (hν : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s₀) ^ m) ν) :
    deriv (TauCeti.Probability.pgf id (derridaRetauxStep a ν μ)) s =
      deriv (TauCeti.Probability.pgf id ν) (TauCeti.Probability.pgf id μ s) *
        deriv (TauCeti.Probability.pgf id μ) s / s ^ a -
        (a : ℝ) * (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ (a + 1)) +
        ∑ p ∈ Finset.range a,
          iteratedDeriv p (fun t ↦ TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ t))
              0 *
            ((a - p : ℝ) / (p.factorial : ℝ)) * (1 / s ^ (a - p + 1)) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hμ0_le : μ {0} ≤ 1 := (measure_mono (Set.subset_univ _)).trans measure_univ.le
  rcases eq_or_lt_of_le hμ0_le with hμ0 | hμ0
  · have hdirac : μ = Measure.dirac 0 := eq_dirac_zero_of_singleton_zero_eq_one hμ0
    subst hdirac
    have hcomp := compoundRandomSumMeasure_dirac_zero_right ν
    have hiter : ∀ p : ℕ,
        iteratedDeriv p
          (fun t ↦ TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id (Measure.dirac 0) t))
          0 = (p.factorial : ℝ) * (Measure.dirac (0 : ℕ)).real {p} := fun p ↦ by
      rw [iteratedDeriv_comp_pgf_zero ν (Measure.dirac 0) p, hcomp]
    simp_rw [hiter]
    rw [derridaRetauxStep_dirac_zero_right, pgf_dirac_zero, deriv_const,
      mul_zero, zero_div, zero_sub]
    simp only [TauCeti.Probability.pgf_one, probReal_univ]
    cases a with
    | zero => simp
    | succ b =>
      have hsum : (∑ p ∈ Finset.range (b + 1),
          ((p.factorial : ℝ) * (Measure.dirac (0 : ℕ)).real {p}) *
            ((((b + 1 : ℕ) : ℝ) - (p : ℝ)) / (p.factorial : ℝ)) *
            (1 / s ^ (b + 1 - p + 1))) = ((b + 1 : ℕ) : ℝ) / s ^ (b + 1 + 1) := by
        rw [Finset.sum_eq_single 0]
        · simp [Measure.real, div_eq_mul_inv]
        · intro p _ hp0
          simp [Measure.real, hp0]
        · intro h0
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos b)) h0
      rw [hsum]
      ring
  · have hs0 : 1 ≤ s₀ := hs.trans hlt.le
    have hμ_pow : Integrable (fun k : ℕ ↦ s ^ k) μ :=
      integrable_pow_of_le hs_pos.le hlt.le hμ
    have hμ_mul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ :=
      integrable_mul_pow_of_lt_of_integrable_pow hs_pos.le hlt hμ
    have hv_ge : 1 ≤ TauCeti.Probability.pgf id μ s := one_le_pgf_of_one_le hs hμ_pow
    have hv_pos : 0 < TauCeti.Probability.pgf id μ s := zero_lt_one.trans_le hv_ge
    have hv_lt : TauCeti.Probability.pgf id μ s < TauCeti.Probability.pgf id μ s₀ :=
      strictMonoOn_pgf_of_singleton_zero_lt_one hμ0 hs_pos.le hlt hμ
    have hν_pow : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m) ν :=
      integrable_pow_of_le hv_pos.le hv_lt.le hν
    have hν_mul : Integrable (fun m : ℕ ↦ (m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ m) ν :=
      integrable_mul_pow_of_lt_of_integrable_pow hv_pos.le hv_lt hν
    have hcomp_pow₀ : Integrable (fun k : ℕ ↦ s₀ ^ k) (compoundRandomSumMeasure ν μ) :=
      integrable_pow_compoundRandomSumMeasure (zero_le_one.trans hs0) hμ hν
    have hstep_pow₀ := integrable_pow_derridaRetauxStep_of_compound (a := a) hs0 hcomp_pow₀
    rw [deriv_pgf_of_integrable_of_lt hs_pos hlt hstep_pow₀]
    exact pgfFirstMoment_derridaRetauxStep_div_eq a hs hμ_pow hμ_mul hν_pow hν_mul
      (deriv_pgf_of_integrable_of_lt hs_pos hlt hμ)
      (deriv_pgf_of_integrable_of_lt hv_pos hv_lt hν)

end GeneratingFunctionIdentities

end Papers.arxiv_2502_02535
