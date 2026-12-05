module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Risk level dependent Minimax Quantile lower bounds for
   Interactive Statistical Decision Making", arXiv:2510.05808 (v1),
   https://arxiv.org/abs/2510.05808v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Decision.Risk.Defs
public import TauCeti.Probability.Quantile

/-!
# Interactive Statistical Decision Making: Minimax Risk and Quantiles

Formalization of Section 2 (Definitions 1–4), Section 3.1 (Theorems 1–2), and the weak-quantile
comparison framework of Section 4 of Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and
Mikael Skoglund, *Risk level dependent Minimax Quantile lower bounds for Interactive Statistical
Decision Making* (`arXiv:2510.05808v1`, `ICASSP.tex`).

## Main declarations

- **Definitions 1–4 (`ICASSP.tex` Section 2, lines 121–158) and canonical bridges**:
  - `Papers.arxiv_2510_05808.isdmMinimaxRisk`,
    `Papers.arxiv_2510_05808.isdmMinimaxRisk_def`,
    `Papers.arxiv_2510_05808.isdmMinimaxRisk_eq_minimaxRisk`,
    `Papers.arxiv_2510_05808.isdmMinimaxRisk_eq_iInf_iSup_ofReal_integral`,
    `Papers.arxiv_2510_05808.isdmMinimaxRisk_eq_ofReal_iInf_iSup_integral`.
  - `Papers.arxiv_2510_05808.lossQuantile`, `Papers.arxiv_2510_05808.lossQuantile_def`,
    `Papers.arxiv_2510_05808.measure_lt_lossQuantile_le`,
    `Papers.arxiv_2510_05808.lossQuantile_le_iff`,
    `Papers.arxiv_2510_05808.lt_lossQuantile_iff`,
    `Papers.arxiv_2510_05808.lossQuantile_antitone`,
    `Papers.arxiv_2510_05808.lossQuantile_eq_ofReal_quantile_map`.
  - `Papers.arxiv_2510_05808.isdmMinimaxQuantile`,
    `Papers.arxiv_2510_05808.isdmMinimaxQuantile_def`,
    `Papers.arxiv_2510_05808.isdmMinimaxQuantile_antitone`.
  - `Papers.arxiv_2510_05808.isdmLowerMinimaxQuantile`,
    `Papers.arxiv_2510_05808.isdmLowerMinimaxQuantile_def`,
    `Papers.arxiv_2510_05808.isdmLowerMinimaxQuantile_of_isEmpty`,
    `Papers.arxiv_2510_05808.isdmLowerMinimaxQuantile_le_iff`,
    `Papers.arxiv_2510_05808.lt_isdmLowerMinimaxQuantile_iff`,
    `Papers.arxiv_2510_05808.isdmLowerMinimaxQuantile_antitone`.
- **Theorem 1 — Quantile-to-expectation in ISDM (`ICASSP.tex` lines 174–186)**:
  - `Papers.arxiv_2510_05808.isdmMinimaxQuantile_mul_le_isdmMinimaxRisk`,
    `Papers.arxiv_2510_05808.mul_toReal_isdmMinimaxQuantile_le_toReal_isdmMinimaxRisk`.
- **Theorem 2 — Lower minimax quantile relation (`\label{thm:lower-minimax-quantile-relation}`,
  `ICASSP.tex` lines 190–208)**:
  - `Papers.arxiv_2510_05808.isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile`,
    `Papers.arxiv_2510_05808.isdmMinimaxQuantile_le_isdmLowerMinimaxQuantile_sub`,
    `Papers.arxiv_2510_05808.countable_isdmMinimaxQuantile_ne_isdmLowerMinimaxQuantile`,
    `Papers.arxiv_2510_05808.le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_tail`,
    `Papers.arxiv_2510_05808.le_isdmMinimaxQuantile_of_lt_iInf_iSup_tail`,
    `Papers.arxiv_2510_05808.le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_real_tail`,
    `Papers.arxiv_2510_05808.le_isdmMinimaxQuantile_of_lt_iInf_iSup_real_tail`.
- **Section 4 — Weak quantiles and weak-tail mapping (`\label{sec:related}`, `ICASSP.tex`
  lines 522–524)**:
  - `Papers.arxiv_2510_05808.weakLossQuantile`,
    `Papers.arxiv_2510_05808.isdmMinimaxWeakQuantile`,
    `Papers.arxiv_2510_05808.weakLossQuantile_eq_lossQuantile`,
    `Papers.arxiv_2510_05808.isdmMinimaxWeakQuantile_eq_isdmMinimaxQuantile`,
    `Papers.arxiv_2510_05808.le_isdmMinimaxWeakQuantile_of_forall_exists_weak_tail_gt`,
    `Papers.arxiv_2510_05808.exists_weak_tail_ge_counterexample`.
- **Non-vacuity sanity check**:
  - `Papers.arxiv_2510_05808.exists_isdm_strictQuantile_gap_witness`.

## Source correspondence

- `ICASSP.tex` Definitions 1–4 (lines 112–158): `isdmMinimaxRisk`,
  `isdmMinimaxRisk_eq_minimaxRisk`, `lossQuantile`, `lossQuantile_eq_ofReal_quantile_map`,
  `isdmMinimaxQuantile`, `isdmLowerMinimaxQuantile`.
- `ICASSP.tex` Theorem 1 (lines 174–186): `isdmMinimaxQuantile_mul_le_isdmMinimaxRisk`,
  `mul_toReal_isdmMinimaxQuantile_le_toReal_isdmMinimaxRisk`.
- `ICASSP.tex` Theorem 2 (`\label{thm:lower-minimax-quantile-relation}`, lines 190–208):
  `isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile`,
  `isdmMinimaxQuantile_le_isdmLowerMinimaxQuantile_sub`,
  `countable_isdmMinimaxQuantile_ne_isdmLowerMinimaxQuantile`,
  `le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_tail`,
  `le_isdmMinimaxQuantile_of_lt_iInf_iSup_tail`,
  `le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_real_tail`,
  `le_isdmMinimaxQuantile_of_lt_iInf_iSup_real_tail`.
- `ICASSP.tex` Section 4 (`\label{sec:related}`, line 522): `weakLossQuantile`,
  `isdmMinimaxWeakQuantile`, `weakLossQuantile_eq_lossQuantile`,
  `isdmMinimaxWeakQuantile_eq_isdmMinimaxQuantile`,
  `le_isdmMinimaxWeakQuantile_of_forall_exists_weak_tail_gt`,
  `exists_weak_tail_ge_counterexample`.

## Formalization notes

All definitions and theorems in Section 2 and Section 3.1 of `arXiv:2510.05808v1` hold
unconditionally as stated. In the prose comparison of Section 4 (`ICASSP.tex` line 522), the
sentence "if, for every $\mathrm{ALG}$, there exists $M \in \mathcal{M}$ with
$\mathbb{P}^{M,\mathrm{ALG}}(L \ge b) \ge p$, then $\mathfrak{M}_W(p) \ge b$" requires a strict
probability comparison $\mathbb{P}^{M,\mathrm{ALG}}(L \ge b) > p$ when the loss distribution has
an atom (`le_isdmMinimaxWeakQuantile_of_forall_exists_weak_tail_gt`); with a non-strict bound
$\ge p$, `exists_weak_tail_ge_counterexample` exhibits a Bernoulli loss at $b = 1$, $p = 1/2$
where $\mathbb{P}(L \ge 1) = 1/2 \ge p$ while $\mathfrak{M}_W(1/2) = 0 < 1$. See
`Papers/arxiv_2510_05808/README.md`.
-/

namespace Papers.arxiv_2510_05808

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

public section

/-! ### Section 2: ISDM Minimax Risk and Quantiles (Definitions 1–4) -/

/-- The minimax risk $\mathfrak{M} := \inf_{\mathrm{ALG} \in \mathcal{D}} \sup_{M \in \mathcal{M}}
\mathbb{E}^{M,\mathrm{ALG}}[L(M,X)]$ of an interactive statistical decision making problem,
valued in $\mathbb{R}_{\ge 0}^\infty$ via Lebesgue integration of `ENNReal.ofReal (L m x)`. -/
noncomputable def isdmMinimaxRisk {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) : ℝ≥0∞ :=
  ⨅ alg : D, ⨆ m : M, ∫⁻ x, ENNReal.ofReal (L m x) ∂(P m alg)

/-- Definitional unfolding lemma for `isdmMinimaxRisk`. -/
theorem isdmMinimaxRisk_def {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) :
    isdmMinimaxRisk P L = ⨅ alg : D, ⨆ m : M, ∫⁻ x, ENNReal.ofReal (L m x) ∂(P m alg) := by
  rfl

/-- Canonical estimation specialization: when algorithms are Markov kernels `κ : Kernel Z X`
composed with a data-generating kernel `P₀ : Kernel M Z`, `isdmMinimaxRisk` coincides with
`ProbabilityTheory.minimaxRisk`. -/
theorem isdmMinimaxRisk_eq_minimaxRisk {M Z X : Type*} [MeasurableSpace M]
    [MeasurableSpace Z] [MeasurableSpace X] (P₀ : Kernel M Z) (L : M → X → ℝ) :
    isdmMinimaxRisk (fun m (κ : {κ : Kernel Z X // IsMarkovKernel κ}) ↦ (κ.1 ∘ₖ P₀) m) L =
      ProbabilityTheory.minimaxRisk (fun m x ↦ ENNReal.ofReal (L m x)) P₀ := by
  rw [isdmMinimaxRisk_def, ProbabilityTheory.minimaxRisk, iInf_subtype]

/-- Bochner integral bridge for `isdmMinimaxRisk` when the non-negative loss `L m` is integrable
under each law `P m alg`. -/
theorem isdmMinimaxRisk_eq_iInf_iSup_ofReal_integral
    {X M D : Type*} [MeasurableSpace X] (P : M → D → Measure X) (L : M → X → ℝ)
    (hL_nn : ∀ m x, 0 ≤ L m x) (hL_int : ∀ m alg, Integrable (L m) (P m alg)) :
    isdmMinimaxRisk P L = ⨅ alg : D, ⨆ m : M, ENNReal.ofReal (∫ x, L m x ∂(P m alg)) := by
  simp_rw [isdmMinimaxRisk, ← ofReal_integral_eq_lintegral_ofReal (hL_int _ _)
    (Filter.Eventually.of_forall (hL_nn _))]

/-- Extended-to-real Bochner integral bridge for `isdmMinimaxRisk` on nonempty model and algorithm
classes when each `L m` is non-negative, integrable, and has bounded-above worst-case expected
loss for each algorithm. -/
theorem isdmMinimaxRisk_eq_ofReal_iInf_iSup_integral
    {X M D : Type*} [MeasurableSpace X] [Nonempty M] [Nonempty D]
    (P : M → D → Measure X) (L : M → X → ℝ)
    (hL_nn : ∀ m x, 0 ≤ L m x) (hL_int : ∀ m alg, Integrable (L m) (P m alg))
    (hL_bdd : ∀ alg, BddAbove (Set.range fun m ↦ ∫ x, L m x ∂(P m alg))) :
    isdmMinimaxRisk P L = ENNReal.ofReal (⨅ alg : D, ⨆ m : M, ∫ x, L m x ∂(P m alg)) := by
  rw [isdmMinimaxRisk_eq_iInf_iSup_ofReal_integral P L hL_nn hL_int]
  have h_nn : ∀ alg : D, 0 ≤ ⨆ m : M, ∫ x, L m x ∂(P m alg) := fun alg ↦ by
    obtain ⟨m₀⟩ := ‹Nonempty M›
    exact (integral_nonneg (hL_nn m₀)).trans (le_ciSup (hL_bdd alg) m₀)
  have h_sup : ∀ alg : D,
      (⨆ m : M, ENNReal.ofReal (∫ x, L m x ∂(P m alg))) =
        ENNReal.ofReal (⨆ m : M, ∫ x, L m x ∂(P m alg)) := fun alg ↦ by
    refine le_antisymm (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (le_ciSup (hL_bdd alg) m)) ?_
    obtain ⟨C, hC⟩ := hL_bdd alg
    have h_top : (⨆ m : M, ENNReal.ofReal (∫ x, L m x ∂(P m alg))) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
        (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (hC ⟨m, rfl⟩))
    rw [← ENNReal.ofReal_toReal h_top]
    exact ENNReal.ofReal_le_ofReal (ciSup_le fun m ↦ (ENNReal.ofReal_le_iff_le_toReal h_top).1
      (le_iSup (fun m' ↦ ENNReal.ofReal (∫ x, L m' x ∂(P m' alg))) m))
  simp_rw [h_sup]
  refine le_antisymm ?_ (le_iInf fun alg ↦ ENNReal.ofReal_le_ofReal (ciInf_le ⟨0, by
    rintro _ ⟨alg', rfl⟩; exact h_nn alg'⟩ alg))
  obtain ⟨alg₀⟩ := ‹Nonempty D›
  have h_top : (⨅ alg : D, ENNReal.ofReal (⨆ m : M, ∫ x, L m x ∂(P m alg))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ alg₀)
  rw [← ENNReal.ofReal_toReal h_top]
  exact ENNReal.ofReal_le_ofReal (le_ciInf fun alg ↦
    (ENNReal.le_ofReal_iff_toReal_le h_top (h_nn alg)).1
      (iInf_le (fun alg' ↦ ENNReal.ofReal (⨆ m : M, ∫ x, L m x ∂(P m alg'))) alg))

/-- The $(1 - \delta)$-quantile of a real-valued loss $L$ under measure $P$:
$\mathrm{Quantile}(1 - \delta, P, L) := \inf \{r \in [0, \infty] : P(L(X) > r) \le \delta\}$. -/
noncomputable def lossQuantile {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (P : Measure X) (L : X → ℝ) : ℝ≥0∞ :=
  ⨅ r : {r : ℝ≥0∞ // P {x | r < ENNReal.ofReal (L x)} ≤ ENNReal.ofReal δ}, r.1

/-- Definitional unfolding lemma for `lossQuantile`. -/
theorem lossQuantile_def {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (P : Measure X) (L : X → ℝ) :
    lossQuantile δ P L =
      ⨅ r : {r : ℝ≥0∞ // P {x | r < ENNReal.ofReal (L x)} ≤ ENNReal.ofReal δ}, r.1 := by
  rfl

/-- Right-continuity of the tail probability at `lossQuantile`: the tail event above
`lossQuantile δ P L` has measure at most `ENNReal.ofReal δ`. -/
theorem measure_lt_lossQuantile_le {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (P : Measure X) (L : X → ℝ) :
    P {x | lossQuantile δ P L < ENNReal.ofReal (L x)} ≤ ENNReal.ofReal δ := by
  set q := lossQuantile δ P L
  rcases eq_or_ne q ⊤ with hq | hq
  · simp [hq]
  · let r : ℕ → ℝ≥0∞ := fun n ↦ q + ((n : ℝ≥0∞) + 1)⁻¹
    have hr_mono : Monotone fun n ↦ {x | r n < ENNReal.ofReal (L x)} := by
      intro m n hmn x hx
      rw [mem_ofPred_eq] at hx ⊢
      have hle : r n ≤ r m := by dsimp only [r]; gcongr
      exact lt_of_le_of_lt hle hx
    have hr_union : (⋃ n : ℕ, {x | r n < ENNReal.ofReal (L x)}) =
        {x | q < ENNReal.ofReal (L x)} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨n, hn⟩ ↦ lt_of_le_of_lt le_self_add hn, fun hx ↦ ?_⟩
      have hx_nn : 0 ≤ L x := by
        by_contra! h
        rw [ENNReal.ofReal_of_nonpos h.le] at hx
        exact not_lt_zero hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (sub_pos.2 ((ENNReal.toReal_lt_toReal hq ENNReal.ofReal_ne_top).2 hx))
      rw [ENNReal.toReal_ofReal hx_nn] at hn
      have h_lt_real : q.toReal + 1 / ((n : ℝ) + 1) < L x := add_lt_of_lt_sub_left hn
      refine ⟨n, ?_⟩
      have hr_eq : r n = ENNReal.ofReal (q.toReal + 1 / ((n : ℝ) + 1)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hq,
          one_div, ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      rw [hr_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) h_lt_real)).2 h_lt_real
    rw [← hr_union, hr_mono.measure_iUnion]
    refine iSup_le fun n ↦ ?_
    obtain ⟨s, hs⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hq (ENNReal.inv_ne_zero.2
      (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)))
    exact (measure_mono fun x hx ↦ lt_of_le_of_lt hs.le hx).trans s.2

/-- Galois characterization of `lossQuantile`: `lossQuantile δ P L ≤ r` if and only if the tail
measure above `r` is at most `ENNReal.ofReal δ`. -/
@[simp, grind =]
theorem lossQuantile_le_iff {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (P : Measure X) (L : X → ℝ) (r : ℝ≥0∞) :
    lossQuantile δ P L ≤ r ↔ P {x | r < ENNReal.ofReal (L x)} ≤ ENNReal.ofReal δ := by
  refine ⟨fun hr ↦ ?_, fun hr ↦
    iInf_le (fun s : {s : ℝ≥0∞ // P {x | s < ENNReal.ofReal (L x)} ≤ ENNReal.ofReal δ} ↦ s.1)
      ⟨r, hr⟩⟩
  exact (measure_mono fun x hx ↦ lt_of_le_of_lt hr hx).trans (measure_lt_lossQuantile_le δ P L)

/-- Strict inequality characterization of `lossQuantile`: `r < lossQuantile δ P L` if and only if
the tail measure above `r` strictly exceeds `ENNReal.ofReal δ`. -/
@[simp, grind =]
theorem lt_lossQuantile_iff {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (P : Measure X) (L : X → ℝ) (r : ℝ≥0∞) :
    r < lossQuantile δ P L ↔ ENNReal.ofReal δ < P {x | r < ENNReal.ofReal (L x)} := by
  rw [← not_le, lossQuantile_le_iff, not_le]

/-- `lossQuantile` is antitone in the risk level `δ`. -/
theorem lossQuantile_antitone {X : Type*} [MeasurableSpace X]
    (P : Measure X) (L : X → ℝ) :
    Antitone (fun δ ↦ lossQuantile δ P L) := by
  intro δ₁ δ₂ hδ
  rw [lossQuantile_le_iff]
  exact (measure_lt_lossQuantile_le δ₁ P L).trans (ENNReal.ofReal_le_ofReal hδ)

/-- Canonical pushforward quantile bridge: for a probability measure `P`, a measurable loss `L`,
and an interior risk level `δ ∈ (0, 1)`, `lossQuantile δ P L` coincides with
`ENNReal.ofReal ((P.map L).quantile (1 - δ))`. -/
theorem lossQuantile_eq_ofReal_quantile_map {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {L : X → ℝ} (hL_meas : Measurable L)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    lossQuantile δ P L = ENNReal.ofReal ((P.map L).quantile (1 - δ)) := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.2 hδ1
  have h1δ_lt : 1 - δ < 1 := sub_lt_self 1 hδ0
  have h_equiv : ∀ r : ℝ≥0∞,
      lossQuantile δ P L ≤ r ↔ ENNReal.ofReal ((P.map L).quantile (1 - δ)) ≤ r := by
    intro r
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · simp
    · rw [← ENNReal.ofReal_toReal hr_top, lossQuantile_le_iff]
      have hr0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
      have hset : {x | ENNReal.ofReal r.toReal < ENNReal.ofReal (L x)} = {x | r.toReal < L x} := by
        ext x
        simp only [mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0]
      have hcdf : cdf (P.map L) r.toReal = 1 - P.real {x | r.toReal < L x} := by
        rw [cdf_eq_real, measureReal_def, Measure.map_apply hL_meas measurableSet_Iic,
          ← measureReal_def]
        have hcompl : (L ⁻¹' Iic r.toReal) = {x | r.toReal < L x}ᶜ := by
          ext x
          simp
        rw [hcompl, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hL_meas)]
      rw [hset, ENNReal.ofReal_le_ofReal_iff hr0, Measure.quantile_le_iff (P.map L) h1δ_pos h1δ_lt,
        hcdf, ← ofReal_measureReal, ENNReal.ofReal_le_ofReal_iff hδ0.le]
      constructor <;> intro h <;> linarith
  exact le_antisymm ((h_equiv _).2 le_rfl) ((h_equiv _).1 le_rfl)

/-- The (strict) minimax quantile $\mathfrak{M}(\delta) := \inf_{\mathrm{ALG} \in \mathcal{D}}
\sup_{M \in \mathcal{M}} \mathrm{Quantile}(1 - \delta, \mathbb{P}^{M,\mathrm{ALG}}, L)$. -/
noncomputable def isdmMinimaxQuantile {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ alg : D, ⨆ m : M, lossQuantile δ (P m alg) (L m)

/-- Definitional unfolding lemma for `isdmMinimaxQuantile`. -/
theorem isdmMinimaxQuantile_def {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) :
    isdmMinimaxQuantile P L δ = ⨅ alg : D, ⨆ m : M, lossQuantile δ (P m alg) (L m) := by
  rfl

/-- `isdmMinimaxQuantile` is antitone in the risk level `δ`. -/
theorem isdmMinimaxQuantile_antitone {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) :
    Antitone (isdmMinimaxQuantile P L) := by
  intro δ₁ δ₂ hδ
  exact iInf_mono fun alg ↦ iSup_mono fun m ↦ lossQuantile_antitone (P m alg) (L m) hδ

/-- The lower minimax quantile $\mathfrak{M}_{-}(\delta) := \inf \{r \in [0, \infty] :
\inf_{\mathrm{ALG} \in \mathcal{D}} \sup_{M \in \mathcal{M}}
\mathbb{P}^{M,\mathrm{ALG}}(L(M,X) > r) \le \delta\}$. -/
noncomputable def isdmLowerMinimaxQuantile {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ r : {r : ℝ≥0∞ // (⨅ alg : D, ⨆ m : M, P m alg {x | r < ENNReal.ofReal (L m x)}) ≤
    ENNReal.ofReal δ}, r.1

/-- Definitional unfolding lemma for `isdmLowerMinimaxQuantile`. -/
theorem isdmLowerMinimaxQuantile_def {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) :
    isdmLowerMinimaxQuantile P L δ =
      ⨅ r : {r : ℝ≥0∞ // (⨅ alg : D, ⨆ m : M, P m alg {x | r < ENNReal.ofReal (L m x)}) ≤
        ENNReal.ofReal δ}, r.1 := by
  rfl

/-- On an empty algorithm class `D`, `isdmLowerMinimaxQuantile P L δ` equals `⊤`. -/
@[simp]
theorem isdmLowerMinimaxQuantile_of_isEmpty {X M D : Type*} [MeasurableSpace X] [IsEmpty D]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) :
    isdmLowerMinimaxQuantile P L δ = ⊤ := by
  rw [isdmLowerMinimaxQuantile_def]
  have h_empty : IsEmpty {r : ℝ≥0∞ //
      (⨅ alg : D, ⨆ m : M, P m alg {x | r < ENNReal.ofReal (L m x)}) ≤ ENNReal.ofReal δ} := by
    refine ⟨fun s ↦ ?_⟩
    have h := s.2
    rw [iInf_of_empty, top_le_iff] at h
    exact ENNReal.ofReal_ne_top h
  exact iInf_of_empty _

/-- Characterization of `isdmLowerMinimaxQuantile P L δ ≤ r` via all strict upper thresholds
`r' > r`. -/
@[simp, grind =]
theorem isdmLowerMinimaxQuantile_le_iff {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) (r : ℝ≥0∞) :
    isdmLowerMinimaxQuantile P L δ ≤ r ↔
      ∀ r' > r, (⨅ alg : D, ⨆ m : M, P m alg {x | r' < ENNReal.ofReal (L m x)}) ≤
        ENNReal.ofReal δ := by
  refine ⟨fun hr r' hr' ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨s, hs⟩ := iInf_lt_iff.1 (lt_of_le_of_lt hr hr')
    refine le_trans (iInf_mono fun alg ↦ iSup_mono fun m ↦ measure_mono fun x hx ↦ ?_) s.2
    exact lt_of_le_of_lt hs.le hx
  · by_contra! hlt
    obtain ⟨r', hr₁, hr₂⟩ := exists_between hlt
    exact absurd (iInf_le (fun s : {s : ℝ≥0∞ //
      (⨅ alg : D, ⨆ m : M, P m alg {x | s < ENNReal.ofReal (L m x)}) ≤ ENNReal.ofReal δ} ↦ s.1)
      ⟨r', hr r' hr₁⟩) (not_le.2 hr₂)

/-- Strict inequality characterization of `isdmLowerMinimaxQuantile`. -/
@[simp, grind =]
theorem lt_isdmLowerMinimaxQuantile_iff {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) (r : ℝ≥0∞) :
    r < isdmLowerMinimaxQuantile P L δ ↔
      ∃ r' > r, ENNReal.ofReal δ <
        ⨅ alg : D, ⨆ m : M, P m alg {x | r' < ENNReal.ofReal (L m x)} := by
  rw [← not_le, isdmLowerMinimaxQuantile_le_iff]
  push Not
  rfl

/-- `isdmLowerMinimaxQuantile` is antitone in the risk level `δ`. -/
theorem isdmLowerMinimaxQuantile_antitone {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) :
    Antitone (isdmLowerMinimaxQuantile P L) := by
  intro δ₁ δ₂ hδ
  rw [isdmLowerMinimaxQuantile_le_iff]
  intro r' hr'
  exact ((isdmLowerMinimaxQuantile_le_iff P L δ₁ _).1 le_rfl r' hr').trans
    (ENNReal.ofReal_le_ofReal hδ)

/-! ### Section 3.1: Bridges Between Tails, Quantiles, and Expectation (Theorems 1–2) -/

/-- **Quantile-to-expectation in ISDM**: for every measure family `P`, measurable non-negative
loss `L`, and positive risk level $\delta > 0$ (in particular all probability laws and all
$\delta \in (0, 1]$), $\delta \, \mathfrak{M}(\delta) \le \mathfrak{M}$. -/
theorem isdmMinimaxQuantile_mul_le_isdmMinimaxRisk
    {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X)
    (L : M → X → ℝ) (hL_meas : ∀ m, Measurable (L m)) (hL_nn : ∀ m x, 0 ≤ L m x)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ENNReal.ofReal δ * isdmMinimaxQuantile P L δ ≤ isdmMinimaxRisk P L := by
  have hδ_ne_zero : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ0).ne'
  rw [isdmMinimaxQuantile_def, isdmMinimaxRisk_def,
    ENNReal.mul_iInf_of_ne hδ_ne_zero ENNReal.ofReal_ne_top]
  refine iInf_mono fun alg ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun m ↦ ?_
  let Lnn : X → ℝ≥0 := fun x ↦ ⟨L m x, hL_nn m x⟩
  have hL_eq : ∀ x, ENNReal.ofReal (L m x) = (Lnn x : ℝ≥0∞) :=
    fun x ↦ ENNReal.ofReal_eq_coe_nnreal (hL_nn m x)
  have hLnn_meas : Measurable (fun x ↦ (Lnn x : ℝ≥0∞)) := by
    simpa only [← hL_eq] using (hL_meas m).ennreal_ofReal
  simp_rw [hL_eq]
  by_contra! hlt
  have hdiv : (∫⁻ x, (Lnn x : ℝ≥0∞) ∂(P m alg)) / ENNReal.ofReal δ <
      lossQuantile δ (P m alg) (L m) :=
    ENNReal.div_lt_of_lt_mul' hlt
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hdiv
  have h_lt : ENNReal.ofReal δ < P m alg {x | r < (Lnn x : ℝ≥0∞)} := by
    simpa only [hL_eq] using (lt_lossQuantile_iff δ (P m alg) (L m) r).1 hr₂
  have htail : ENNReal.ofReal δ ≤ P m alg {x | r ≤ (Lnn x : ℝ≥0∞)} :=
    h_lt.le.trans (measure_mono fun x hx ↦ by rw [mem_ofPred_eq] at hx ⊢; exact le_of_lt hx)
  have hmarkov : ENNReal.ofReal δ * r ≤ ∫⁻ x, (Lnn x : ℝ≥0∞) ∂(P m alg) := by
    calc
      ENNReal.ofReal δ * r = r * ENNReal.ofReal δ := mul_comm _ _
      _ ≤ r * P m alg {x | r ≤ (Lnn x : ℝ≥0∞)} := by gcongr
      _ ≤ ∫⁻ x, (Lnn x : ℝ≥0∞) ∂(P m alg) := mul_meas_ge_le_lintegral hLnn_meas r
  exact absurd ((ENNReal.le_div_iff_mul_le (Or.inl hδ_ne_zero)
    (Or.inl ENNReal.ofReal_ne_top)).2 (mul_comm r (ENNReal.ofReal δ) ▸ hmarkov)) (not_le.2 hr₁)

/-- Real-valued corollary of `isdmMinimaxQuantile_mul_le_isdmMinimaxRisk` when the minimax risk
is finite: $\delta \, \mathfrak{M}(\delta) \le \mathfrak{M}$ in $\mathbb{R}$. -/
theorem mul_toReal_isdmMinimaxQuantile_le_toReal_isdmMinimaxRisk
    {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X)
    (L : M → X → ℝ) (hL_meas : ∀ m, Measurable (L m)) (hL_nn : ∀ m x, 0 ≤ L m x)
    {δ : ℝ} (hδ0 : 0 < δ) (h_fin : isdmMinimaxRisk P L ≠ ⊤) :
    δ * (isdmMinimaxQuantile P L δ).toReal ≤ (isdmMinimaxRisk P L).toReal := by
  have h_ineq := isdmMinimaxQuantile_mul_le_isdmMinimaxRisk P L hL_meas hL_nn hδ0
  have hq_fin : isdmMinimaxQuantile P L δ ≠ ⊤ := by
    intro hq_top
    rw [hq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ0).ne', top_le_iff] at h_ineq
    exact h_fin h_ineq
  rw [← ENNReal.ofReal_toReal hq_fin, ← ENNReal.ofReal_mul hδ0.le] at h_ineq
  exact (ENNReal.ofReal_le_iff_le_toReal h_fin).1 h_ineq

/-- Lower minimax quantile is at most strict minimax quantile:
$\mathfrak{M}_{-}(\delta) \le \mathfrak{M}(\delta)$ for every $\delta \in \mathbb{R}$. -/
theorem isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile
    {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) :
    isdmLowerMinimaxQuantile P L δ ≤ isdmMinimaxQuantile P L δ := by
  rw [isdmLowerMinimaxQuantile_le_iff]
  intro r' hr'
  obtain ⟨alg, halg⟩ := iInf_lt_iff.1 hr'
  refine iInf_le_of_le alg (iSup_le fun m ↦ ?_)
  exact (lossQuantile_le_iff δ (P m alg) (L m) r').1 ((le_iSup _ m).trans halg.le)

/-- Slack sandwich between strict and lower minimax quantiles: for every $\delta \in (0, 1]$ and
$\xi \in (0, \delta)$, $\mathfrak{M}(\delta) \le \mathfrak{M}_{-}(\delta - \xi)$. -/
theorem isdmMinimaxQuantile_le_isdmLowerMinimaxQuantile_sub
    {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) δ) :
    isdmMinimaxQuantile P L δ ≤ isdmLowerMinimaxQuantile P L (δ - ξ) := by
  by_contra! hlt
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hlt
  obtain ⟨s, hs⟩ := iInf_lt_iff.1 hr₁
  have h_inf_lt : (⨅ alg : D, ⨆ m : M, P m alg {x | r < ENNReal.ofReal (L m x)}) <
      ENNReal.ofReal δ := by
    refine lt_of_le_of_lt (le_trans (iInf_mono fun alg ↦ iSup_mono fun m ↦
      measure_mono fun x hx ↦ lt_of_le_of_lt hs.le hx) s.2) ?_
    exact (ENNReal.ofReal_lt_ofReal_iff hδ.1).2 (sub_lt_self δ hξ.1)
  obtain ⟨alg, halg⟩ := iInf_lt_iff.1 h_inf_lt
  have h_sup_le : (⨆ m : M, lossQuantile δ (P m alg) (L m)) ≤ r := by
    refine iSup_le fun m ↦ (lossQuantile_le_iff δ (P m alg) (L m) r).2 ?_
    exact (le_iSup (fun m' ↦ P m' alg {x | r < ENNReal.ofReal (L m' x)}) m).trans halg.le
  exact absurd ((iInf_le (fun alg' ↦ ⨆ m : M, lossQuantile δ (P m alg') (L m)) alg).trans
    h_sup_le) (not_le.2 hr₂)

/-- Countable exception set between strict and lower minimax quantiles:
$\{\delta \in (0, 1] : \mathfrak{M}(\delta) \ne \mathfrak{M}_{-}(\delta)\}$ is countable. -/
theorem countable_isdmMinimaxQuantile_ne_isdmLowerMinimaxQuantile
    {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) :
    {δ ∈ Set.Ioc (0 : ℝ) 1 |
      isdmMinimaxQuantile P L δ ≠ isdmLowerMinimaxQuantile P L δ}.Countable := by
  classical
  let S := {δ ∈ Set.Ioc (0 : ℝ) 1 |
    isdmMinimaxQuantile P L δ ≠ isdmLowerMinimaxQuantile P L δ}
  have h_rat : ∀ δ : S, ∃ q : ℚ,
      isdmLowerMinimaxQuantile P L δ.1 < ENNReal.ofReal q ∧
        ENNReal.ofReal q < isdmMinimaxQuantile P L δ.1 := by
    rintro ⟨δ, _, hne⟩
    have hlt : isdmLowerMinimaxQuantile P L δ < isdmMinimaxQuantile P L δ :=
      lt_of_le_of_ne (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile P L δ) hne.symm
    have h_nn : 0 ≤ (isdmLowerMinimaxQuantile P L δ).toReal := ENNReal.toReal_nonneg
    rcases eq_or_ne (isdmMinimaxQuantile P L δ) ⊤ with htop | hfin
    · obtain ⟨q, hq⟩ := exists_rat_gt (isdmLowerMinimaxQuantile P L δ).toReal
      refine ⟨q, ?_, htop ▸ ENNReal.ofReal_lt_top⟩
      rwa [← ENNReal.ofReal_toReal hlt.ne_top,
        ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt h_nn hq)]
    · have hlt_real : (isdmLowerMinimaxQuantile P L δ).toReal <
          (isdmMinimaxQuantile P L δ).toReal :=
        (ENNReal.toReal_lt_toReal hlt.ne_top hfin).2 hlt
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt_real
      refine ⟨q, ?_, ?_⟩
      · rwa [← ENNReal.ofReal_toReal hlt.ne_top,
          ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt h_nn hq₁)]
      · rwa [← ENNReal.ofReal_toReal hfin,
          ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt h_nn (hq₁.trans hq₂))]
  choose f hf using h_rat
  have hinj : Function.Injective f := by
    rintro ⟨δ₁, hδ₁, hne₁⟩ ⟨δ₂, hδ₂, hne₂⟩ hfeq
    ext
    by_contra! hne
    wlog h12 : δ₁ < δ₂ generalizing δ₁ δ₂
    · exact this δ₂ hδ₂ hne₂ δ₁ hδ₁ hne₁ hfeq.symm hne.symm (hne.lt_or_gt.resolve_left h12)
    have hle := isdmMinimaxQuantile_le_isdmLowerMinimaxQuantile_sub P L hδ₂
      ⟨sub_pos.2 h12, sub_lt_self δ₂ hδ₁.1⟩
    rw [sub_sub_cancel] at hle
    exact absurd ((hf ⟨δ₂, hδ₂, hne₂⟩).2.trans_le hle |>.trans
      (hfeq ▸ (hf ⟨δ₁, hδ₁, hne₁⟩).1)) (lt_irrefl _)
  exact hinj.countable

/-- Tail-to-quantile conversion for `isdmLowerMinimaxQuantile`: if the worst-case tail probability
above `ENNReal.ofReal r` uniformly exceeds `ENNReal.ofReal δ`, then
`ENNReal.ofReal r ≤ isdmLowerMinimaxQuantile P L δ`. -/
theorem le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_tail
    {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ r : ℝ)
    (h_tail : ENNReal.ofReal δ <
      ⨅ alg : D, ⨆ m : M, P m alg {x | ENNReal.ofReal r < ENNReal.ofReal (L m x)}) :
    ENNReal.ofReal r ≤ isdmLowerMinimaxQuantile P L δ := by
  refine le_iInf fun s ↦ ?_
  by_contra! hlt
  have hle : (⨅ alg : D, ⨆ m : M, P m alg {x | ENNReal.ofReal r < ENNReal.ofReal (L m x)}) ≤
      ENNReal.ofReal δ :=
    (iInf_mono fun alg ↦ iSup_mono fun m ↦ measure_mono fun x hx ↦
      lt_trans hlt hx).trans s.2
  exact absurd hle (not_le.2 h_tail)

/-- Tail-to-quantile conversion for `isdmMinimaxQuantile`: if the worst-case tail probability
above `ENNReal.ofReal r` uniformly exceeds `ENNReal.ofReal δ`, then
`ENNReal.ofReal r ≤ isdmMinimaxQuantile P L δ`. -/
theorem le_isdmMinimaxQuantile_of_lt_iInf_iSup_tail
    {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ r : ℝ)
    (h_tail : ENNReal.ofReal δ <
      ⨅ alg : D, ⨆ m : M, P m alg {x | ENNReal.ofReal r < ENNReal.ofReal (L m x)}) :
    ENNReal.ofReal r ≤ isdmMinimaxQuantile P L δ :=
  (le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_tail P L δ r h_tail).trans
    (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile P L δ)

/-- Real-threshold tail-to-quantile conversion for `isdmLowerMinimaxQuantile`: for any `r ≥ 0`,
if $\inf_{\mathrm{ALG}} \sup_M \mathbb{P}^{M,\mathrm{ALG}}(L(M,X) > r) > \delta$, then
$\mathfrak{M}_{-}(\delta) \ge r$. -/
theorem le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_real_tail
    {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h_tail : ENNReal.ofReal δ < ⨅ alg : D, ⨆ m : M, P m alg {x | r < L m x}) :
    ENNReal.ofReal r ≤ isdmLowerMinimaxQuantile P L δ := by
  refine le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_tail P L δ r ?_
  have hset : ∀ m : M, {x | ENNReal.ofReal r < ENNReal.ofReal (L m x)} = {x | r < L m x} := by
    intro m; ext x; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr
  simpa only [hset] using h_tail

/-- Real-threshold tail-to-quantile conversion for `isdmMinimaxQuantile`: for any `r ≥ 0`,
if $\inf_{\mathrm{ALG}} \sup_M \mathbb{P}^{M,\mathrm{ALG}}(L(M,X) > r) > \delta$, then
$\mathfrak{M}(\delta) \ge r$. -/
theorem le_isdmMinimaxQuantile_of_lt_iInf_iSup_real_tail
    {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h_tail : ENNReal.ofReal δ < ⨅ alg : D, ⨆ m : M, P m alg {x | r < L m x}) :
    ENNReal.ofReal r ≤ isdmMinimaxQuantile P L δ :=
  (le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_real_tail P L δ hr h_tail).trans
    (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile P L δ)

/-! ### Section 4: Weak Quantiles and Weak-Tail Mapping -/

/-- Weak $(1 - \delta)$-quantile of a real-valued loss $L$ under measure $P$, defined via weak
upper tails: $\mathrm{WQuantile}(1 - \delta, P, L) :=
\inf \{r \in [0, \infty] : P(L(X) \ge r) \le \delta\}$. -/
noncomputable def weakLossQuantile {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (P : Measure X) (L : X → ℝ) : ℝ≥0∞ :=
  ⨅ r : {r : ℝ≥0∞ // P {x | r ≤ ENNReal.ofReal (L x)} ≤ ENNReal.ofReal δ}, r.1

/-- Definitional unfolding lemma for `weakLossQuantile`. -/
theorem weakLossQuantile_def {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (P : Measure X) (L : X → ℝ) :
    weakLossQuantile δ P L =
      ⨅ r : {r : ℝ≥0∞ // P {x | r ≤ ENNReal.ofReal (L x)} ≤ ENNReal.ofReal δ}, r.1 := by
  rfl

/-- Minimax weak quantile $\mathfrak{M}_W(\delta) := \inf_{\mathrm{ALG} \in \mathcal{D}}
\sup_{M \in \mathcal{M}} \mathrm{WQuantile}(1 - \delta, \mathbb{P}^{M,\mathrm{ALG}}, L)$. -/
noncomputable def isdmMinimaxWeakQuantile {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ alg : D, ⨆ m : M, weakLossQuantile δ (P m alg) (L m)

/-- Definitional unfolding lemma for `isdmMinimaxWeakQuantile`. -/
theorem isdmMinimaxWeakQuantile_def {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) :
    isdmMinimaxWeakQuantile P L δ = ⨅ alg : D, ⨆ m : M, weakLossQuantile δ (P m alg) (L m) := by
  rfl

/-- Although weak-tail events $\{L \ge r\}$ and strict-tail events $\{L > r\}$ differ at atoms of
$L$, their infimal $(1 - \delta)$-quantiles coincide identically:
`weakLossQuantile δ P L = lossQuantile δ P L`. -/
@[simp]
theorem weakLossQuantile_eq_lossQuantile {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (P : Measure X) (L : X → ℝ) :
    weakLossQuantile δ P L = lossQuantile δ P L := by
  rw [weakLossQuantile_def]
  refine le_antisymm ?_ ?_
  · rw [lossQuantile_def]
    refine le_iInf fun s ↦ ?_
    by_contra! hlt
    obtain ⟨r', hr₁, hr₂⟩ := exists_between hlt
    have hr'_adm : P {x | r' ≤ ENNReal.ofReal (L x)} ≤ ENNReal.ofReal δ :=
      (measure_mono fun x hx ↦ by
        rw [mem_ofPred_eq] at hx ⊢
        exact lt_of_lt_of_le hr₁ hx).trans s.2
    exact absurd (iInf_le
      (fun u : {u : ℝ≥0∞ // P {x | u ≤ ENNReal.ofReal (L x)} ≤ ENNReal.ofReal δ} ↦ u.1)
      ⟨r', hr'_adm⟩) (not_le.2 hr₂)
  · refine le_iInf fun s ↦ (lossQuantile_le_iff δ P L s.1).2 ?_
    exact (measure_mono fun x hx ↦ by
      rw [mem_ofPred_eq] at hx ⊢
      exact hx.le).trans s.2

/-- The minimax weak quantile coincides identically with the strict minimax quantile:
`isdmMinimaxWeakQuantile P L δ = isdmMinimaxQuantile P L δ`. -/
@[simp]
theorem isdmMinimaxWeakQuantile_eq_isdmMinimaxQuantile {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (δ : ℝ) :
    isdmMinimaxWeakQuantile P L δ = isdmMinimaxQuantile P L δ := by
  simp_rw [isdmMinimaxWeakQuantile_def, isdmMinimaxQuantile_def, weakLossQuantile_eq_lossQuantile]

/-- Strict-inequality weak-tail-to-weak-quantile mapping: if for every algorithm `alg : D` there
exists a model `m : M` with $\mathbb{P}^{m,\mathrm{alg}}(L(m,X) \ge b) > p$, then
$\mathfrak{M}_W(p) \ge b$. -/
theorem le_isdmMinimaxWeakQuantile_of_forall_exists_weak_tail_gt
    {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) (L : M → X → ℝ) (p b : ℝ)
    (h_tail : ∀ alg : D, ∃ m : M, ENNReal.ofReal p < P m alg {x | b ≤ L m x}) :
    ENNReal.ofReal b ≤ isdmMinimaxWeakQuantile P L p := by
  rw [isdmMinimaxWeakQuantile_def]
  refine le_iInf fun alg ↦ ?_
  obtain ⟨m, hm⟩ := h_tail alg
  refine le_trans ?_ (le_iSup (fun m' ↦ weakLossQuantile p (P m' alg) (L m')) m)
  rw [weakLossQuantile_def]
  refine le_iInf fun s ↦ ?_
  by_contra! hlt
  have hsub : {x | b ≤ L m x} ⊆ {x | s.1 ≤ ENNReal.ofReal (L m x)} := by
    intro x hx
    rw [mem_ofPred_eq] at hx ⊢
    exact hlt.le.trans (ENNReal.ofReal_le_ofReal hx)
  exact absurd ((measure_mono hsub).trans s.2) (not_le.2 hm)

/-- Counterexample to the non-strict weak-tail mapping: on two-element model and algorithm classes
`Bool` with interactive Bernoulli laws on `Bool`, indicator loss
$L(m, x) = \mathbf{1}_{x = \mathrm{true}}$, $b = 1$, and $p = 1/2$, every algorithm `alg` faces a
model `m = !alg` with $\mathbb{P}^{m,\mathrm{alg}}(L \ge b) = 1/2 \ge p$, yet
$\mathfrak{M}_W(p) = 0 < b$. -/
theorem exists_weak_tail_ge_counterexample :
    ∃ (P : Bool → Bool → Measure Bool) (L : Bool → Bool → ℝ) (p b : ℝ),
      (∀ m alg, IsProbabilityMeasure (P m alg)) ∧
      (∀ alg : Bool, P alg alg ≠ P (!alg) alg) ∧
      (∀ m : Bool, P m m ≠ P m (!m)) ∧
      (∀ m, Measurable (L m)) ∧
      (∀ m x, 0 ≤ L m x) ∧
      p ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < b ∧
      (∀ alg : Bool, ∃ m : Bool, ENNReal.ofReal p ≤ P m alg {x | b ≤ L m x}) ∧
      isdmMinimaxWeakQuantile P L p = 0 ∧
      isdmMinimaxWeakQuantile P L p < ENNReal.ofReal b := by
  let P : Bool → Bool → Measure Bool := fun m alg ↦
    if alg = m then
      ENNReal.ofReal (3 / 4) • Measure.dirac false + ENNReal.ofReal (1 / 4) • Measure.dirac true
    else
      ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true
  let L : Bool → Bool → ℝ := fun _ x ↦ if x then 1 else 0
  refine ⟨P, L, 1 / 2, 1, ?_, ?_, ?_, fun _ ↦ Measurable.of_discrete,
    fun _ x ↦ by cases x <;> norm_num [L], ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
  · intro m alg
    refine ⟨?_⟩
    by_cases h : alg = m <;> simp only [P, h, ↓reduceIte, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one] <;>
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num
  · intro alg h
    have h1 := congr_arg (fun μ : Measure Bool ↦ μ {true}) h
    cases alg <;> simp [P] at h1
  · intro m h
    have h1 := congr_arg (fun μ : Measure Bool ↦ μ {true}) h
    cases m <;> simp [P] at h1
  · intro alg
    refine ⟨!alg, ?_⟩
    have hne : alg ≠ !alg := by cases alg <;> decide
    have hset : {x : Bool | (1 : ℝ) ≤ L (!alg) x} = {true} := by
      ext x; cases x <;> simp [L]
    rw [hset]
    simp [P, hne]
  · have hq0 : isdmMinimaxWeakQuantile P L (1 / 2) = 0 := by
      rw [isdmMinimaxWeakQuantile_eq_isdmMinimaxQuantile, isdmMinimaxQuantile_def]
      refine le_antisymm (iInf_le_of_le false (iSup_le fun m ↦ ?_)) zero_le
      rw [lossQuantile_le_iff]
      have hset : {x : Bool | (0 : ℝ≥0∞) < ENNReal.ofReal (L m x)} = {true} := by
        ext x; cases x <;> simp [L]
      rw [hset]
      cases m <;> simp [P]
      norm_num
    exact ⟨hq0, hq0 ▸ ENNReal.ofReal_pos.2 (by norm_num)⟩

/-! ### Non-Vacuity Sanity Check -/

/-- Non-vacuity witness on `Bool`: there exist interactive probability laws `P`, a measurable
non-negative loss `L`, and a risk level `δ ∈ (0, 1]` such that the lower and strict minimax
quantiles are strictly positive, finite, and equal, while the quantile-to-expectation bound
is strict. -/
theorem exists_isdm_strictQuantile_gap_witness :
    ∃ (P : Bool → Bool → Measure Bool) (L : Bool → Bool → ℝ) (δ : ℝ),
      (∀ m alg, IsProbabilityMeasure (P m alg)) ∧
      (∀ m, Measurable (L m)) ∧
      (∀ m x, 0 ≤ L m x) ∧
      δ ∈ Set.Ioc (0 : ℝ) 1 ∧
      0 < isdmLowerMinimaxQuantile P L δ ∧
      isdmLowerMinimaxQuantile P L δ = isdmMinimaxQuantile P L δ ∧
      isdmMinimaxQuantile P L δ < ⊤ ∧
      ENNReal.ofReal δ * isdmMinimaxQuantile P L δ < isdmMinimaxRisk P L := by
  let P : Bool → Bool → Measure Bool := fun m alg ↦
    if alg = m then
      ENNReal.ofReal (3 / 4) • Measure.dirac false + ENNReal.ofReal (1 / 4) • Measure.dirac true
    else
      ENNReal.ofReal (1 / 4) • Measure.dirac false + ENNReal.ofReal (3 / 4) • Measure.dirac true
  let L : Bool → Bool → ℝ := fun _ x ↦ if x then 4 else 1
  refine ⟨P, L, (1 / 2 : ℝ), ?_, ?_, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro m alg
    refine ⟨?_⟩
    by_cases h : alg = m <;> simp only [P, h, ↓reduceIte, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one] <;>
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num
  · intro m; exact Measurable.of_discrete
  · intro m x; cases x <;> simp [L]
  · have h_upper : isdmMinimaxQuantile P L (1 / 2) ≤ ENNReal.ofReal 4 := by
      refine iInf_le_of_le false (iSup_le fun m ↦ (lossQuantile_le_iff _ _ _ _).2 ?_)
      have h_empty : {x : Bool | ENNReal.ofReal 4 < ENNReal.ofReal (L m x)} = ∅ := by
        ext x; cases x <;> simp [L]
      rw [h_empty, measure_empty]; exact zero_le
    have h_lower : ENNReal.ofReal 4 ≤ isdmLowerMinimaxQuantile P L (1 / 2) := by
      refine le_iInf fun s ↦ ?_
      by_contra! hlt
      have h_le : ENNReal.ofReal (3 / 4) ≤ ENNReal.ofReal (1 / 2) := by
        refine le_trans (le_iInf fun alg ↦ le_trans ?_
          (le_iSup (fun m ↦ P m alg {x | s.1 < ENNReal.ofReal (L m x)}) (!alg))) s.2
        have h_ne : alg ≠ !alg := by cases alg <;> decide
        have h_mem : true ∈ {x : Bool | s.1 < ENNReal.ofReal (L (!alg) x)} := by simpa [L] using hlt
        exact le_trans (by simp [P, h_ne]) (measure_mono (singleton_subset_iff.2 h_mem))
      exact absurd ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h_le) (by norm_num)
    have h_val : isdmMinimaxQuantile P L (1 / 2) = ENNReal.ofReal 4 :=
      le_antisymm h_upper (h_lower.trans (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile P L _))
    refine ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) h_lower,
      le_antisymm (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile P L _) (h_upper.trans h_lower),
      h_val ▸ ENNReal.ofReal_lt_top, ?_⟩
    rw [h_val, ← ENNReal.ofReal_mul (by norm_num)]
    have h_risk : ENNReal.ofReal (13 / 4) ≤ isdmMinimaxRisk P L := by
      refine le_iInf fun alg ↦ le_trans ?_
        (le_iSup (fun m ↦ ∫⁻ x, ENNReal.ofReal (L m x) ∂(P m alg)) (!alg))
      have h_ne : alg ≠ !alg := by cases alg <;> decide
      simp only [P, h_ne, ↓reduceIte, lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac, L, Bool.false_eq_true, smul_eq_mul]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)) h_risk

end

end Papers.arxiv_2510_05808
