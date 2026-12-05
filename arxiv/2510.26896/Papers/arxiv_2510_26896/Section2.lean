module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, "Admissible
   perturbations of a multivalued Picard operator: Ćirić contraction condition; fixed point
   and stability results", arXiv:2510.26896, https://arxiv.org/abs/2510.26896. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26896.Section1

/-!
# Section 2: Admissible Perturbations of Multivalued Ćirić Operators and Stability

This module formalizes Section 2 of Cristina Gheorghe, "Admissible perturbations of a multivalued
Picard operator: Ćirić contraction condition; fixed point and stability results"
(`arXiv:2510.26896`), excluding Example 2 (treated in `Examples.lean`).

## Main declarations

- `Papers.«arxiv-2510.26896».setValuedIter_admissiblePerturb_succ`,
  `Papers.«arxiv-2510.26896».l3`, `Papers.«arxiv-2510.26896».l4`:
  set-valued iterate recurrence for $T_G$ and union Hausdorff scaling estimates.
- `Papers.«arxiv-2510.26896».th55tg_part1`, `Papers.«arxiv-2510.26896».th55tg_part2`,
  `Papers.«arxiv-2510.26896».th55tg_part3`:
  strict fixed-point coincidence, geometric convergence of $T^n(x)$, and linear
  retraction–displacement bounds for operators whose admissible perturbation $T_G$ is Ćirić.
- `Papers.«arxiv-2510.26896».HasDataDependence`, `Papers.«arxiv-2510.26896».hasDataDependence_def`,
  `Papers.«arxiv-2510.26896».hasDataDependence_iff`,
  `Papers.«arxiv-2510.26896».HasDataDependence.exists_dist_le`,
  `Papers.«arxiv-2510.26896».th_dde`, `Papers.«arxiv-2510.26896».thCondPicard`,
  `Papers.«arxiv-2510.26896».thCondPicard_exists`:
  data dependence for strict fixed points in the Ćirić and $\Psi$-MP settings.
- `Papers.«arxiv-2510.26896».IsUlamHyersStable`, `Papers.«arxiv-2510.26896».isUlamHyersStable_def`,
  `Papers.«arxiv-2510.26896».isUlamHyersStable_iff`, `Papers.«arxiv-2510.26896».th_uh_explicit`,
  `Papers.«arxiv-2510.26896».th_uh`:
  Ulam–Hyers stability of $T(x) = \{x\}$ with explicit constant
  $L(1 + \beta)/(1 - \alpha - \beta - \gamma)$.
- `Papers.«arxiv-2510.26896».IsWellPosedStrictFixedPt`,
  `Papers.«arxiv-2510.26896».isWellPosedStrictFixedPt_def`,
  `Papers.«arxiv-2510.26896».isWellPosedStrictFixedPt_iff`,
  `Papers.«arxiv-2510.26896».th_wp_of_iii`, `Papers.«arxiv-2510.26896».th_wp_of_ii`:
  well-posedness of the strict fixed-point problem via either comparison condition.
- `Papers.«arxiv-2510.26896».HasOstrowskiProperty`,
  `Papers.«arxiv-2510.26896».hasOstrowskiProperty_def`,
  `Papers.«arxiv-2510.26896».hasOstrowskiProperty_iff`,
  `Papers.«arxiv-2510.26896».cauchyToeplitz_lemma`,
  `Papers.«arxiv-2510.26896».th_ostrowski_of_ii`,
  `Papers.«arxiv-2510.26896».th_ostrowski_of_ii_iii`:
  Cauchy–Toeplitz convolution convergence and the Ostrowski stability property from `(ii)` alone
  and under both `(ii)` and `(iii)`.
- `Papers.«arxiv-2510.26896».thstrongQC`, `Papers.«arxiv-2510.26896».remark_weakQC`,
  `Papers.«arxiv-2510.26896».remark_alpha_contraction`,
  `Papers.«arxiv-2510.26896».remark_ciric_reich_rus`,
  `Papers.«arxiv-2510.26896».remark_combined_ciric_reich_rus`:
  quasi-contraction, weak quasi-contraction, $\alpha$-contraction, and Ćirić–Reich–Rus
  specializations.

## Source correspondence

- Iterate recurrence (`main.tex:222–228`): `setValuedIter_admissiblePerturb_succ`.
- Union scaling lemmas (`\label{l3}`, `\label{l4}`): `l3`, `l4`.
- Admissible-perturbation Ćirić theorem (`\label{th55tg}`): `th55tg_part1`, `th55tg_part2`,
  `th55tg_part3`.
- Subsection 2.1 Data dependence (`\label{def DDE}`, `main.tex:371–394`, `\label{ThCondPicard}`):
  `HasDataDependence`, `HasDataDependence.exists_dist_le`, `th_dde`, `thCondPicard`,
  `thCondPicard_exists`.
- Subsection 2.2 Ulam–Hyers stability (`\label{def UH}`, `main.tex:437–466`): `IsUlamHyersStable`,
  `th_uh_explicit`, `th_uh`.
- Subsection 2.3 Well-posedness (`\label{def WP}`, `main.tex:471–507`):
  `IsWellPosedStrictFixedPt`, `th_wp_of_iii`, `th_wp_of_ii`.
- Subsection 2.4 Ostrowski stability (`\label{def OP}`, `\label{CauchyToeplitzlema}`,
  `main.tex:515–551`): `HasOstrowskiProperty`, `cauchyToeplitz_lemma`, `th_ostrowski_of_ii`,
  `th_ostrowski_of_ii_iii`.
- Subsection 2.5 Quasi-contractions and remarks (`\label{def QC}`, `\label{thstrongQC}`,
  `\label{def weakQC}`, `main.tex:585–619`): `thstrongQC`, `remark_weakQC`,
  `remark_alpha_contraction`, `remark_ciric_reich_rus`, `remark_combined_ciric_reich_rus`.

## Formalization notes

- In `def UH` (`main.tex:431–436`), the right-hand side of the stability bound $d(y^*, x^*) \le
  \varepsilon$ omits the constant factor $c$ (whereas the theorem at `main.tex:461–464` proves
  $d(y^*, x^*) \le c \varepsilon$ with $c = L(1 + \beta) / (1 - \alpha - \beta - \gamma)$);
  `IsUlamHyersStable` includes the factor $c > 0$.
- The proof of the Ostrowski stability theorem (`main.tex:547`) invokes the step
  $D(v_{n+1}, T_G(v_n)) \le L D(v_{n+1}, T(v_n))$ from $D(x, T_G(x)) \le L D(x, T(x))$ with
  $v_{n+1} \neq v_n$, which does not hold in general (refuted by
  `Papers.«arxiv-2510.26896».counterexample_ostrowski_off_diagonal_gap` in `Counterexamples.lean`
  and documented under `## Formalization Notes` in `Papers/arxiv-2510.26896/README.md`).
  The Ostrowski stability conclusion itself holds from `(ii)` alone (`th_ostrowski_of_ii`, and
  with both `(ii)` and `(iii)` in `th_ostrowski_of_ii_iii`).
- In the combined Ćirić–Reich–Rus remark (`main.tex:607–614`), the stated condition
  $\alpha + 2\beta < 1$ omits $+ 2\gamma$ and is refuted on $\mathbb{R}$ by
  `Papers.«arxiv-2510.26896».counterexample_combined_ciric_reich_rus` in `Counterexamples.lean`;
  `remark_combined_ciric_reich_rus` proves the result under the sharp hypothesis
  $\alpha + 2\beta + 2\gamma < 1$.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2510_26896

private lemma exists_ciric_strictFixedPt_data {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X} (hT : ∀ x, (T x).Nonempty)
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x)) :
    Metric.IsMultivaluedCiricWith α β γ (Function.admissiblePerturb G T) ∧
      ∃ xStar : X,
        xStar ∈ Function.strictMultivaluedFixedPoints T ∧
        Function.IsStrictMultivaluedFixedPt (Function.admissiblePerturb G T) xStar ∧
        Function.multivaluedFixedPoints T = {xStar} ∧
        Function.strictMultivaluedFixedPoints T = {xStar} := by
  have hciric : Metric.IsMultivaluedCiricWith α β γ (Function.admissiblePerturb G T) :=
    Metric.isMultivaluedCiricWith_iff.mpr
      ⟨Function.admissiblePerturb_nonempty G hT, hα, hβ, hγ, hsum, hcir⟩
  rcases hsfix with ⟨xStar, hxStar⟩
  have hxStar_TG : Function.IsStrictMultivaluedFixedPt (Function.admissiblePerturb G T) xStar :=
    (hG.isStrictMultivaluedFixedPt_iff T xStar).mpr hxStar
  have hinv := lema1 hG T
  exact ⟨hciric, xStar, hxStar, hxStar_TG,
    hinv.1 ▸ hciric.multivaluedFixedPoints_eq_singleton hxStar_TG,
    hinv.2 ▸ hciric.strictMultivaluedFixedPoints_eq_singleton hxStar_TG⟩

private lemma ciric_scaled_coeff_bounds {α β γ l : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsum : α + β + γ < 1) (hl : l ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ l * ((α + β) / (1 - γ)) ∧ l * ((α + β) / (1 - γ)) < 1 := by
  have h1γ : 0 < 1 - γ := by linarith
  have hk0 : 0 ≤ (α + β) / (1 - γ) := div_nonneg (add_nonneg hα hβ) h1γ.le
  have hk1 : (α + β) / (1 - γ) < 1 := (div_lt_one h1γ).mpr (by linarith)
  refine ⟨mul_nonneg hl.1.le hk0, ?_⟩
  calc l * ((α + β) / (1 - γ)) ≤ l * 1 := mul_le_mul_of_nonneg_left hk1.le hl.1.le
    _ = l := mul_one l
    _ < 1 := hl.2

private lemma infDist_tendsto_zero_of_infEDist {X : Type*} [MetricSpace X]
    {u : ℕ → X} {S : ℕ → Set X}
    (hu : Filter.Tendsto (fun n ↦ Metric.infEDist (u n) (S n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ Metric.infDist (u n) (S n)) Filter.atTop (nhds 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu
  rw [ENNReal.toReal_zero] at h
  exact h

/-! ### Set-Valued Iterates and Union Hausdorff Scaling Lemmas -/

/-- Successor recurrence for the set-valued iterates of an admissible perturbation:
$T_G^{n+1}(x) = \bigcup_{y \in T_G^n(x)} G(y, T(y))$. -/
theorem setValuedIter_admissiblePerturb_succ {X : Type*} (G : X → X → X) (T : X → Set X)
    (n : ℕ) (x : X) :
    Function.setValuedIter (Function.admissiblePerturb G T) (n + 1) x =
      ⋃ y ∈ Function.setValuedIter (Function.admissiblePerturb G T) n x, G y '' T y :=
  rfl

/-- Union scaling comparison against a singleton $\{x^*\}$: if
$\widehat{d}_{\mathrm{H}}(T(x), \{x^*\}) \le l \, \widehat{d}_{\mathrm{H}}(T_G(x), \{x^*\})$
pointwise, then the same bound passes to unions over any nonempty set $Y$. -/
theorem l3 {X : Type*} [PseudoEMetricSpace X] {G : X → X → X} {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty) {Y : Set X} (hY : Y.Nonempty) {xStar : X} {l : ℝ}
    (hle : ∀ x, Metric.hausdorffEDist (T x) {xStar} ≤
      ENNReal.ofReal l * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar}) :
    Metric.hausdorffEDist (⋃ y ∈ Y, T y) {xStar} ≤
      ENNReal.ofReal l * Metric.hausdorffEDist (⋃ y ∈ Y, Function.admissiblePerturb G T y)
        {xStar} :=
  Metric.hausdorffEDist_iUnion_singleton_right_mono hY (fun y _ ↦ hT y)
    (fun y _ ↦ Function.admissiblePerturb_nonempty G hT y) (fun y _ ↦ hle y)

/-- Union contraction estimate for an admissible perturbation against a singleton $\{x^*\}$: if
$\widehat{d}_{\mathrm{H}}(T_G(x), \{x^*\}) \le k \, \widehat{d}(x, x^*)$ pointwise, then
$\widehat{d}_{\mathrm{H}}\bigl(\bigcup_{y \in Y} T_G(y), \{x^*\}\bigr) \le
k \, \widehat{d}_{\mathrm{H}}(Y, \{x^*\})$ for every nonempty $Y \subseteq X$. -/
theorem l4 {X : Type*} [PseudoEMetricSpace X] {G : X → X → X} {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty) {Y : Set X} (hY : Y.Nonempty) {xStar : X} {k : ℝ}
    (hle : ∀ x, Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} ≤
      ENNReal.ofReal k * edist x xStar) :
    Metric.hausdorffEDist (⋃ y ∈ Y, Function.admissiblePerturb G T y) {xStar} ≤
      ENNReal.ofReal k * Metric.hausdorffEDist Y {xStar} :=
  Metric.hausdorffEDist_iUnion_singleton_right_le hY
    (fun y _ ↦ Function.admissiblePerturb_nonempty G hT y) (fun y _ ↦ hle y)

/-! ### Main Admissible-Perturbation Ćirić Theorem -/

/-- Part (i) of the admissible-perturbation Ćirić principle: if $T_G$ satisfies a multivalued
Ćirić contraction condition and $\mathrm{SFix}(T) \neq \emptyset$, then
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{x^*\}$. -/
theorem th55tg_part1 {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x)) :
    ∃ xStar : X,
      Function.multivaluedFixedPoints T = {xStar} ∧
      Function.strictMultivaluedFixedPoints T = {xStar} := by
  rcases exists_ciric_strictFixedPt_data hG (fun x ↦ (hT x).1) hsfix hα hβ hγ hsum hcir with
    ⟨_, xStar, _, _, hfix, hsfix_eq⟩
  exact ⟨xStar, hfix, hsfix_eq⟩

/-- Part (ii) of the admissible-perturbation Ćirić principle: under the additional singleton
comparison $H(T(x), \{x^*\}) \le l H(T_G(x), \{x^*\})$ with $l \in (0, 1)$, the set-valued
iterates $T^n(x)$ converge in Pompeiu–Hausdorff distance to $\{x^*\}$ for every $x \in X$. -/
theorem th55tg_part2 {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x))
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hii : ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal l * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar}) :
    ∃ xStar : X,
      Function.multivaluedFixedPoints T = {xStar} ∧
      Function.strictMultivaluedFixedPoints T = {xStar} ∧
      ∀ x : X, Filter.Tendsto
        (fun n ↦ Metric.hausdorffEDist (Function.setValuedIter T n x) {xStar})
        Filter.atTop (nhds 0) := by
  rcases exists_ciric_strictFixedPt_data hG (fun x ↦ (hT x).1) hsfix hα hβ hγ hsum hcir with
    ⟨hciric, xStar, hxStar, hxStar_TG, hfix, hsfix_eq⟩
  set k : ℝ := (α + β) / (1 - γ)
  have hlk_lt : l * k < 1 := (ciric_scaled_coeff_bounds hα hβ hsum hl).2
  have hbound : ∀ x : X, ∀ n : ℕ,
      Metric.hausdorffEDist (Function.setValuedIter T n x) {xStar} ≤
        ENNReal.ofReal (l * k) ^ n * edist x xStar := by
    intro x n
    induction n with
    | zero => simp [Metric.hausdorffEDist_singleton]
    | succ m ih =>
      rw [Function.setValuedIter_succ, pow_succ', mul_assoc]
      have hne : (Function.setValuedIter T m x).Nonempty :=
        Function.setValuedIter_nonempty (fun y ↦ (hT y).1) m x
      have h1 := l3 (fun y ↦ (hT y).1) hne (fun y ↦ hii xStar hxStar y)
      have h2 := l4 (fun y ↦ (hT y).1) hne
        (fun y ↦ hciric.hausdorffEDist_singleton_le hxStar_TG y)
      calc Metric.hausdorffEDist (⋃ y ∈ Function.setValuedIter T m x, T y) {xStar}
          ≤ ENNReal.ofReal l * Metric.hausdorffEDist
              (⋃ y ∈ Function.setValuedIter T m x, Function.admissiblePerturb G T y) {xStar} := h1
        _ ≤ ENNReal.ofReal l *
              (ENNReal.ofReal k * Metric.hausdorffEDist (Function.setValuedIter T m x) {xStar}) :=
            mul_le_mul_right h2 _
        _ = ENNReal.ofReal (l * k) *
              Metric.hausdorffEDist (Function.setValuedIter T m x) {xStar} := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hl.1.le]
        _ ≤ ENNReal.ofReal (l * k) * (ENNReal.ofReal (l * k) ^ m * edist x xStar) :=
            mul_le_mul_right ih _
  refine ⟨xStar, hfix, hsfix_eq, fun x ↦ ?_⟩
  have hlk_enn : ENNReal.ofReal (l * k) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlk_lt
  have hpow : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (l * k) ^ n * edist x xStar)
      Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlk_enn)
      (Or.inr (edist_ne_top x xStar)) tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ ↦ zero_le)
    (hbound x)

/-- Part (iii) of the admissible-perturbation Ćirić principle: under the gap comparison
$D(x, T_G(x)) \le L D(x, T(x))$ with $L > 0$, $T$ satisfies a linear retraction–displacement
estimate with constant $(1 + \gamma) L / ((1 - \alpha - \beta)\xi)$ for some $\xi \in (0, 1)$. -/
theorem th55tg_part3 {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x))
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (Function.admissiblePerturb G T x) ≤ L * Metric.infDist x (T x)) :
    ∃ xStar : X,
      Function.multivaluedFixedPoints T = {xStar} ∧
      Function.strictMultivaluedFixedPoints T = {xStar} ∧
      ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X,
        dist x xStar ≤ (1 + γ) * L / ((1 - α - β) * ξ) * Metric.infDist x (T x) := by
  rcases exists_ciric_strictFixedPt_data hG (fun x ↦ (hT x).1) hsfix hα hβ hγ hsum hcir with
    ⟨hciric, xStar, _, hxStar_TG, hfix, hsfix_eq⟩
  rcases hciric.retraction_displacement hxStar_TG with ⟨ξ, hξ, hretr⟩
  have h1ab : 0 < 1 - α - β := by linarith
  have hC_pos : 0 < (1 + γ) / ((1 - α - β) * ξ) :=
    div_pos (by linarith) (mul_pos h1ab hξ.1)
  refine ⟨xStar, hfix, hsfix_eq, ξ, hξ, fun x ↦ ?_⟩
  have hdiv : Metric.infDist x (Function.admissiblePerturb G T x) / L ≤ Metric.infDist x (T x) :=
    (div_le_iff₀ hL).mpr (by rw [mul_comm]; exact hiii x)
  calc dist x xStar
      ≤ (1 + γ) / ((1 - α - β) * ξ) * Metric.infDist x (Function.admissiblePerturb G T x) :=
        hretr x
    _ = (1 + γ) / ((1 - α - β) * ξ) *
          (Metric.infDist x (Function.admissiblePerturb G T x) / L) * L := by
        field_simp [hL.ne']
    _ ≤ (1 + γ) / ((1 - α - β) * ξ) * Metric.infDist x (T x) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hC_pos.le) hL.le
    _ = (1 + γ) * L / ((1 - α - β) * ξ) * Metric.infDist x (T x) := by ring

/-! ### Data Dependence of the Strict Fixed Point -/

/-- The strict fixed-point problem $T(x) = \{x\}$ has the *data dependence property* if there
exists $c > 0$ such that whenever a nonempty-valued operator $F$ has $\mathrm{SFix}(F) \neq
\emptyset$ and $\widehat{d}_{\mathrm{H}}(T(x), F(x)) \le \eta$ everywhere for some $\eta > 0$,
every $x^* \in \mathrm{SFix}(T)$ and $u^* \in \mathrm{SFix}(F)$ satisfy
$d(x^*, u^*) \le c \eta$. -/
def HasDataDependence {X : Type*} [MetricSpace X] (T : X → Set X) : Prop :=
  ∃ c > (0 : ℝ), ∀ (F : X → Set X), (∀ x, (F x).Nonempty) →
    (Function.strictMultivaluedFixedPoints F).Nonempty →
    ∀ η > (0 : ℝ), (∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η) →
    ∀ xStar ∈ Function.strictMultivaluedFixedPoints T,
      ∀ uStar ∈ Function.strictMultivaluedFixedPoints F,
      dist xStar uStar ≤ c * η

/-- Definitional unfolding of `HasDataDependence`. -/
lemma hasDataDependence_def {X : Type*} [MetricSpace X] (T : X → Set X) :
    HasDataDependence T =
      (∃ c > (0 : ℝ), ∀ (F : X → Set X), (∀ x, (F x).Nonempty) →
        (Function.strictMultivaluedFixedPoints F).Nonempty →
        ∀ η > (0 : ℝ), (∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η) →
        ∀ xStar ∈ Function.strictMultivaluedFixedPoints T,
          ∀ uStar ∈ Function.strictMultivaluedFixedPoints F,
          dist xStar uStar ≤ c * η) := rfl

/-- Characterization of `HasDataDependence`. -/
@[grind =]
lemma hasDataDependence_iff {X : Type*} [MetricSpace X] {T : X → Set X} :
    HasDataDependence T ↔
      ∃ c > (0 : ℝ), ∀ (F : X → Set X), (∀ x, (F x).Nonempty) →
        (Function.strictMultivaluedFixedPoints F).Nonempty →
        ∀ η > (0 : ℝ), (∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η) →
        ∀ xStar ∈ Function.strictMultivaluedFixedPoints T,
          ∀ uStar ∈ Function.strictMultivaluedFixedPoints F,
          dist xStar uStar ≤ c * η := Iff.rfl

/-- Existential data-dependence form: if $T$ has the data dependence property and $F$ is an
$\eta$-perturbation with $\mathrm{SFix}(F) \neq \emptyset$, then for any
$x^* \in \mathrm{SFix}(T)$ there exist $u^* \in \mathrm{SFix}(F)$ and $c > 0$ with
$d(x^*, u^*) \le c \eta$. -/
theorem HasDataDependence.exists_dist_le {X : Type*} [MetricSpace X] {T : X → Set X}
    (hT : HasDataDependence T) {F : X → Set X} (hF : ∀ x, (F x).Nonempty)
    (hsfixF : (Function.strictMultivaluedFixedPoints F).Nonempty) {η : ℝ} (hη : 0 < η)
    (hTF : ∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η)
    {xStar : X} (hxStar : xStar ∈ Function.strictMultivaluedFixedPoints T) :
    ∃ uStar ∈ Function.strictMultivaluedFixedPoints F,
      ∃ c > (0 : ℝ), dist xStar uStar ≤ c * η := by
  rcases hT with ⟨c, hc, hdata⟩
  rcases hsfixF with ⟨uStar, huStar⟩
  exact ⟨uStar, huStar, c, hc, hdata F hF ⟨uStar, huStar⟩ η hη hTF xStar hxStar uStar huStar⟩

private lemma infDist_le_of_strictFixedPt_hausdorffEDist_le {X : Type*} [MetricSpace X]
    {T F : X → Set X} {uStar : X} (hTu : (T uStar).Nonempty)
    (huStar : uStar ∈ Function.strictMultivaluedFixedPoints F) {η : ℝ} (hη : 0 ≤ η)
    (hTF : Metric.hausdorffEDist (T uStar) (F uStar) ≤ ENNReal.ofReal η) :
    Metric.infDist uStar (T uStar) ≤ η := by
  have hFu : F uStar = {uStar} := huStar
  have hed : Metric.infEDist uStar (T uStar) ≤ ENNReal.ofReal η := by
    calc Metric.infEDist uStar (T uStar)
        ≤ Metric.hausdorffEDist {uStar} (T uStar) :=
          Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_singleton uStar)
      _ = Metric.hausdorffEDist (T uStar) (F uStar) := by
          rw [Metric.hausdorffEDist_comm, hFu]
      _ ≤ ENNReal.ofReal η := hTF
  rw [Metric.infDist, ← ENNReal.ofReal_le_ofReal_iff hη,
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top hTu)]
  exact hed

/-- Data dependence of the strict fixed point under the admissible-perturbation Ćirić and
gap-comparison hypotheses. -/
theorem th_dde {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x))
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (Function.admissiblePerturb G T x) ≤ L * Metric.infDist x (T x)) :
    HasDataDependence T := by
  rcases th55tg_part3 hG hT hsfix hα hβ hγ hsum hcir hL hiii with
    ⟨xStar, _, hsfix_eq, ξ, hξ, hretr⟩
  have h1ab : 0 < 1 - α - β := by linarith
  have hc_pos : 0 < (1 + γ) * L / ((1 - α - β) * ξ) :=
    div_pos (mul_pos (by linarith) hL) (mul_pos h1ab hξ.1)
  refine ⟨(1 + γ) * L / ((1 - α - β) * ξ), hc_pos,
    fun F _ _ η hη hTF x₀ hx₀ uStar huStar ↦ ?_⟩
  have hx₀_eq : x₀ = xStar := by simpa [hsfix_eq] using hx₀
  subst hx₀_eq
  have hinf : Metric.infDist uStar (T uStar) ≤ η :=
    infDist_le_of_strictFixedPt_hausdorffEDist_le (hT uStar).1 huStar hη.le (hTF uStar)
  rw [dist_comm]
  exact (hretr uStar).trans (mul_le_mul_of_nonneg_left hinf hc_pos.le)

/-- Retraction-displacement and data-dependence estimate for an operator whose admissible
perturbation $T_G$ satisfies the $\Psi$-strong retraction-displacement condition (`Ψ`-MP). -/
theorem thCondPicard {X : Type*} [MetricSpace X] {T F : X → Set X} {G : X → X → X}
    (hT : ∀ x, (T x).Nonempty) (hG : Function.IsAdmissiblePerturbMap G) {xStar : X}
    (hsfixT : Function.strictMultivaluedFixedPoints T = {xStar}) {Ψ : ℝ → ℝ}
    (hTG : Metric.IsPsiMultivaluedPicard (Function.admissiblePerturb G T) Ψ)
    {c : ℝ} (hc : 0 < c)
    (hcomp : ∀ x : X,
      Metric.infDist x (Function.admissiblePerturb G T x) ≤ c * Metric.infDist x (T x))
    {η : ℝ} (hη : 0 < η)
    (hTF : ∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η) :
    (∀ x : X, dist x xStar ≤ Ψ (c * Metric.infDist x (T x))) ∧
      ∀ yStar ∈ Function.strictMultivaluedFixedPoints F, dist xStar yStar ≤ Ψ (c * η) := by
  have hmono : MonotoneOn Ψ (Set.Ici 0) := hTG.2.1
  have hretr : ∀ x : X, dist x xStar ≤ Ψ (Metric.infDist x (Function.admissiblePerturb G T x)) := by
    have hxStar_TG :
        xStar ∈ Function.strictMultivaluedFixedPoints (Function.admissiblePerturb G T) := by
      rw [hG.strictMultivaluedFixedPoints_eq T, hsfixT]
      exact Set.mem_singleton xStar
    exact hTG.2.2.2.2 xStar hxStar_TG
  have hpart1 : ∀ x : X, dist x xStar ≤ Ψ (c * Metric.infDist x (T x)) := fun x ↦
    (hretr x).trans <| hmono Metric.infDist_nonneg
      (mul_nonneg hc.le Metric.infDist_nonneg) (hcomp x)
  refine ⟨hpart1, fun yStar hyStar ↦ ?_⟩
  have hinf : Metric.infDist yStar (T yStar) ≤ η :=
    infDist_le_of_strictFixedPt_hausdorffEDist_le (hT yStar) hyStar hη.le (hTF yStar)
  rw [dist_comm]
  exact (hpart1 yStar).trans <| hmono (mul_nonneg hc.le Metric.infDist_nonneg)
    (mul_nonneg hc.le hη.le) (mul_le_mul_of_nonneg_left hinf hc.le)

/-- Existential corollary of `thCondPicard` when $\mathrm{SFix}(F)$ is additionally assumed
nonempty, exhibiting a strict fixed point $y^* \in \mathrm{SFix}(F)$ within $\Psi(c\eta)$ of
$x^*$. -/
theorem thCondPicard_exists {X : Type*} [MetricSpace X] {T F : X → Set X} {G : X → X → X}
    (hT : ∀ x, (T x).Nonempty) (hG : Function.IsAdmissiblePerturbMap G) {xStar : X}
    (hsfixT : Function.strictMultivaluedFixedPoints T = {xStar})
    (hsfixF : (Function.strictMultivaluedFixedPoints F).Nonempty) {Ψ : ℝ → ℝ}
    (hTG : Metric.IsPsiMultivaluedPicard (Function.admissiblePerturb G T) Ψ)
    {c : ℝ} (hc : 0 < c)
    (hcomp : ∀ x : X,
      Metric.infDist x (Function.admissiblePerturb G T x) ≤ c * Metric.infDist x (T x))
    {η : ℝ} (hη : 0 < η)
    (hTF : ∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η) :
    (∀ x : X, dist x xStar ≤ Ψ (c * Metric.infDist x (T x))) ∧
      ∃ yStar ∈ Function.strictMultivaluedFixedPoints F, dist xStar yStar ≤ Ψ (c * η) := by
  rcases thCondPicard hT hG hsfixT hTG hc hcomp hη hTF with ⟨h1, h2⟩
  rcases hsfixF with ⟨yStar, hyStar⟩
  exact ⟨h1, yStar, hyStar, h2 yStar hyStar⟩

/-! ### Ulam–Hyers Stability -/

/-- The strict fixed-point problem $T(x) = \{x\}$ is *Ulam–Hyers stable* if there exists $c > 0$
such that for every $\varepsilon > 0$ and every $y \in X$ with
$\widehat{D}(y, T(y)) \le \varepsilon$, there is $x^* \in \mathrm{SFix}(T)$ satisfying
$d(y, x^*) \le c \varepsilon$. -/
def IsUlamHyersStable {X : Type*} [MetricSpace X] (T : X → Set X) : Prop :=
  ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ y : X,
    Metric.infEDist y (T y) ≤ ENNReal.ofReal ε →
      ∃ xStar ∈ Function.strictMultivaluedFixedPoints T, dist y xStar ≤ c * ε

/-- Definitional unfolding of `IsUlamHyersStable`. -/
lemma isUlamHyersStable_def {X : Type*} [MetricSpace X] (T : X → Set X) :
    IsUlamHyersStable T =
      (∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ y : X,
        Metric.infEDist y (T y) ≤ ENNReal.ofReal ε →
          ∃ xStar ∈ Function.strictMultivaluedFixedPoints T, dist y xStar ≤ c * ε) := rfl

/-- Characterization of `IsUlamHyersStable`. -/
@[grind =]
lemma isUlamHyersStable_iff {X : Type*} [MetricSpace X] {T : X → Set X} :
    IsUlamHyersStable T ↔
      ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ y : X,
        Metric.infEDist y (T y) ≤ ENNReal.ofReal ε →
          ∃ xStar ∈ Function.strictMultivaluedFixedPoints T, dist y xStar ≤ c * ε := Iff.rfl

/-- Explicit Ulam–Hyers stability bound for $T(x) = \{x\}$ with stability constant
$c = L(1 + \beta) / (1 - \alpha - \beta - \gamma)$. -/
theorem th_uh_explicit {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X} (hT : ∀ x, (T x).Nonempty)
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x))
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (Function.admissiblePerturb G T x) ≤ L * Metric.infDist x (T x)) :
    ∀ ε > (0 : ℝ), ∀ y : X,
      Metric.infEDist y (T y) ≤ ENNReal.ofReal ε →
        ∃ xStar ∈ Function.strictMultivaluedFixedPoints T,
          dist y xStar ≤ L * (1 + β) / (1 - α - β - γ) * ε := by
  rcases exists_ciric_strictFixedPt_data hG hT hsfix hα hβ hγ hsum hcir with
    ⟨hciric, xStar, hxStar, hxStar_TG, _, _⟩
  intro ε hε y hy
  refine ⟨xStar, hxStar, ?_⟩
  have hed : edist y xStar ≤
      Metric.infEDist y (Function.admissiblePerturb G T y) +
        Metric.hausdorffEDist (Function.admissiblePerturb G T y) {xStar} :=
    Metric.edist_le_of_infEDist_add_hausdorffEDist_singleton
      (Function.admissiblePerturb G T y) y xStar
  have hfin1 : Metric.infEDist y (Function.admissiblePerturb G T y) ≠ ⊤ :=
    Metric.infEDist_ne_top (hciric.nonempty y)
  have hfin2 : Metric.hausdorffEDist (Function.admissiblePerturb G T y) {xStar} ≠ ⊤ := by
    simpa only [Function.isStrictMultivaluedFixedPt_iff.mp hxStar_TG] using
      hciric.hausdorffEDist_ne_top y xStar
  have hdist_tri : dist y xStar ≤
      Metric.infDist y (Function.admissiblePerturb G T y) +
        Metric.hausdorffDist (Function.admissiblePerturb G T y) {xStar} := by
    have hle : ENNReal.ofReal (dist y xStar) ≤
        ENNReal.ofReal (Metric.infDist y (Function.admissiblePerturb G T y) +
          Metric.hausdorffDist (Function.admissiblePerturb G T y) {xStar}) := by
      rw [← edist_dist,
        ENNReal.ofReal_add Metric.infDist_nonneg Metric.hausdorffDist_nonneg,
        Metric.infDist, ENNReal.ofReal_toReal hfin1,
        Metric.hausdorffDist, ENNReal.ofReal_toReal hfin2]
      exact hed
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg Metric.infDist_nonneg Metric.hausdorffDist_nonneg)).mp hle
  have hcir_real := hciric.hausdorffDist_le xStar y
  rw [Metric.hausdorffDist_comm, Function.isStrictMultivaluedFixedPt_iff.mp hxStar_TG,
    Metric.infDist_singleton, dist_comm xStar y] at hcir_real
  have hgap_tri : Metric.infDist xStar (Function.admissiblePerturb G T y) ≤
      Metric.infDist y (Function.admissiblePerturb G T y) + dist y xStar := by
    simpa only [dist_comm xStar y] using
      Metric.infDist_le_infDist_add_dist (x := xStar) (y := y)
        (s := Function.admissiblePerturb G T y)
  have hinfT_le : Metric.infDist y (T y) ≤ ε := by
    rw [Metric.infDist, ← ENNReal.ofReal_le_ofReal_iff hε.le,
      ENNReal.ofReal_toReal (Metric.infEDist_ne_top (hT y))]
    exact hy
  have hcomb : (1 - α - β - γ) * dist y xStar ≤ (1 + β) * (L * ε) := by
    have h1 : (1 - α - β - γ) * dist y xStar ≤
        (1 + β) * Metric.infDist y (Function.admissiblePerturb G T y) := by
      nlinarith [hdist_tri, hcir_real, hgap_tri, hβ]
    have h2 : Metric.infDist y (Function.admissiblePerturb G T y) ≤ L * ε :=
      (hiii y).trans (mul_le_mul_of_nonneg_left hinfT_le hL.le)
    nlinarith [hβ]
  have h1abg : 0 < 1 - α - β - γ := by linarith
  exact ((le_div_iff₀' h1abg).mpr hcomb).trans_eq (by ring)

/-- Ulam–Hyers stability of the strict fixed-point problem $T(x) = \{x\}$ under the
admissible-perturbation Ćirić and gap-comparison hypotheses. -/
theorem th_uh {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X} (hT : ∀ x, (T x).Nonempty)
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x))
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (Function.admissiblePerturb G T x) ≤ L * Metric.infDist x (T x)) :
    IsUlamHyersStable T := by
  have hc_pos : 0 < L * (1 + β) / (1 - α - β - γ) :=
    div_pos (mul_pos hL (by linarith)) (by linarith)
  exact ⟨L * (1 + β) / (1 - α - β - γ), hc_pos,
    th_uh_explicit hG hT hsfix hα hβ hγ hsum hcir hL hiii⟩

/-! ### Well-Posedness of the Strict Fixed-Point Problem -/

/-- The strict fixed-point problem $T(x) = \{x\}$ is *well-posed* (in the sense of
Reich–Zaslavski) if $\mathrm{SFix}(T) = \{x^*\}$ for a unique $x^* \in X$ and every
approximating sequence $(u_n)$ with $\widehat{D}(u_n, T(u_n)) \to 0$ converges to $x^*$. -/
def IsWellPosedStrictFixedPt {X : Type*} [MetricSpace X] (T : X → Set X) : Prop :=
  ∃ xStar : X, Function.strictMultivaluedFixedPoints T = {xStar} ∧
    ∀ u : ℕ → X,
      Filter.Tendsto (fun n ↦ Metric.infEDist (u n) (T (u n))) Filter.atTop (nhds 0) →
      Filter.Tendsto u Filter.atTop (nhds xStar)

/-- Definitional unfolding of `IsWellPosedStrictFixedPt`. -/
lemma isWellPosedStrictFixedPt_def {X : Type*} [MetricSpace X] (T : X → Set X) :
    IsWellPosedStrictFixedPt T =
      (∃ xStar : X, Function.strictMultivaluedFixedPoints T = {xStar} ∧
        ∀ u : ℕ → X,
          Filter.Tendsto (fun n ↦ Metric.infEDist (u n) (T (u n))) Filter.atTop (nhds 0) →
          Filter.Tendsto u Filter.atTop (nhds xStar)) := rfl

/-- Characterization of `IsWellPosedStrictFixedPt`. -/
@[grind =]
lemma isWellPosedStrictFixedPt_iff {X : Type*} [MetricSpace X] {T : X → Set X} :
    IsWellPosedStrictFixedPt T ↔
      ∃ xStar : X, Function.strictMultivaluedFixedPoints T = {xStar} ∧
        ∀ u : ℕ → X,
          Filter.Tendsto (fun n ↦ Metric.infEDist (u n) (T (u n))) Filter.atTop (nhds 0) →
          Filter.Tendsto u Filter.atTop (nhds xStar) := Iff.rfl

/-- Well-posedness of the strict fixed-point problem $T(x) = \{x\}$ from the gap-comparison
hypothesis $D(x, T_G(x)) \le L D(x, T(x))$ alone. -/
theorem th_wp_of_iii {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x))
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (Function.admissiblePerturb G T x) ≤ L * Metric.infDist x (T x)) :
    IsWellPosedStrictFixedPt T := by
  rcases th55tg_part3 hG hT hsfix hα hβ hγ hsum hcir hL hiii with
    ⟨xStar, _, hsfix_eq, ξ, _, hretr⟩
  refine ⟨xStar, hsfix_eq, fun u hu ↦ ?_⟩
  have hinf_lim := infDist_tendsto_zero_of_infEDist hu
  have hrhs : Filter.Tendsto
      (fun n ↦ (1 + γ) * L / ((1 - α - β) * ξ) * Metric.infDist (u n) (T (u n)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hinf_lim
  exact tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ dist_nonneg) fun n ↦ hretr (u n)

/-- Well-posedness of the strict fixed-point problem $T(x) = \{x\}$ from the singleton
Hausdorff comparison $H(T(x), \{x^*\}) \le l H(T_G(x), \{x^*\})$ alone. -/
theorem th_wp_of_ii {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x))
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hii : ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal l * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar}) :
    IsWellPosedStrictFixedPt T := by
  rcases exists_ciric_strictFixedPt_data hG (fun x ↦ (hT x).1) hsfix hα hβ hγ hsum hcir with
    ⟨hciric, xStar, hxStar, hxStar_TG, _, hsfix_eq⟩
  set k : ℝ := (α + β) / (1 - γ)
  have hr_bounds := ciric_scaled_coeff_bounds hα hβ hsum hl
  have hr0 : 0 ≤ l * k := hr_bounds.1
  have hr1 : l * k < 1 := hr_bounds.2
  have h1r : 0 < 1 - l * k := by linarith
  have hbound : ∀ x : X, dist x xStar ≤ (1 - l * k)⁻¹ * Metric.infDist x (T x) := fun x ↦ by
    have hed : edist x xStar ≤
        Metric.infEDist x (T x) + ENNReal.ofReal (l * k) * edist x xStar := by
      calc edist x xStar
          ≤ Metric.infEDist x (T x) + Metric.hausdorffEDist (T x) {xStar} :=
            Metric.edist_le_of_infEDist_add_hausdorffEDist_singleton (T x) x xStar
        _ ≤ Metric.infEDist x (T x) +
              ENNReal.ofReal l * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} :=
            add_le_add le_rfl (hii xStar hxStar x)
        _ ≤ Metric.infEDist x (T x) +
              ENNReal.ofReal l * (ENNReal.ofReal k * edist x xStar) :=
            add_le_add le_rfl (mul_le_mul_right (hciric.hausdorffEDist_singleton_le hxStar_TG x) _)
        _ = Metric.infEDist x (T x) + ENNReal.ofReal (l * k) * edist x xStar := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hl.1.le]
    rw [edist_dist, ← ENNReal.ofReal_mul hr0,
      ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top (hT x).1), ← Metric.infDist,
      ← ENNReal.ofReal_add Metric.infDist_nonneg (mul_nonneg hr0 dist_nonneg),
      ENNReal.ofReal_le_ofReal_iff
        (add_nonneg Metric.infDist_nonneg (mul_nonneg hr0 dist_nonneg))] at hed
    have hmul : (1 - l * k) * dist x xStar ≤ Metric.infDist x (T x) := by linarith
    calc dist x xStar
        = (1 - l * k)⁻¹ * ((1 - l * k) * dist x xStar) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1r.ne', one_mul]
      _ ≤ (1 - l * k)⁻¹ * Metric.infDist x (T x) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1r.le)
  refine ⟨xStar, hsfix_eq, fun u hu ↦ ?_⟩
  have hinf_lim := infDist_tendsto_zero_of_infEDist hu
  have hrhs : Filter.Tendsto (fun n ↦ (1 - l * k)⁻¹ * Metric.infDist (u n) (T (u n)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hinf_lim
  exact tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ dist_nonneg) fun n ↦ hbound (u n)

/-! ### Ostrowski Stability Property -/

/-- The strict fixed-point problem $T(x) = \{x\}$ has the *Ostrowski stability property* if
$\mathrm{SFix}(T) = \{x^*\}$ for a unique $x^* \in X$ and every sequence $(v_n)$ satisfying
$\widehat{D}(v_{n+1}, T(v_n)) \to 0$ converges to $x^*$. -/
def HasOstrowskiProperty {X : Type*} [MetricSpace X] (T : X → Set X) : Prop :=
  ∃ xStar : X, Function.strictMultivaluedFixedPoints T = {xStar} ∧
    ∀ v : ℕ → X,
      Filter.Tendsto (fun n ↦ Metric.infEDist (v (n + 1)) (T (v n))) Filter.atTop (nhds 0) →
      Filter.Tendsto v Filter.atTop (nhds xStar)

/-- Definitional unfolding of `HasOstrowskiProperty`. -/
lemma hasOstrowskiProperty_def {X : Type*} [MetricSpace X] (T : X → Set X) :
    HasOstrowskiProperty T =
      (∃ xStar : X, Function.strictMultivaluedFixedPoints T = {xStar} ∧
        ∀ v : ℕ → X,
          Filter.Tendsto (fun n ↦ Metric.infEDist (v (n + 1)) (T (v n))) Filter.atTop (nhds 0) →
          Filter.Tendsto v Filter.atTop (nhds xStar)) := rfl

/-- Characterization of `HasOstrowskiProperty`. -/
@[grind =]
lemma hasOstrowskiProperty_iff {X : Type*} [MetricSpace X] {T : X → Set X} :
    HasOstrowskiProperty T ↔
      ∃ xStar : X, Function.strictMultivaluedFixedPoints T = {xStar} ∧
        ∀ v : ℕ → X,
          Filter.Tendsto (fun n ↦ Metric.infEDist (v (n + 1)) (T (v n))) Filter.atTop (nhds 0) →
          Filter.Tendsto v Filter.atTop (nhds xStar) := Iff.rfl

/-- Cauchy–Toeplitz convolution lemma: for any summable nonnegative sequence $(a_n)$ and any
sequence $(b_n)$ converging to $0$, the discrete convolution $\sum_{k=0}^n a_{n-k} b_k$ converges
to $0$. -/
theorem cauchyToeplitz_lemma {a b : ℕ → ℝ} (ha₀ : ∀ n, 0 ≤ a n) (ha_sum : Summable a)
    (hb : Filter.Tendsto b Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), a (n - k) * b k)
      Filter.atTop (nhds 0) :=
  Metric.tendsto_sum_range_mul_zero_of_summable ha₀ ha_sum hb

/-- Ostrowski stability of the strict fixed-point problem $T(x) = \{x\}$ deduced directly from the
singleton Hausdorff comparison $H(T(x), \{x^*\}) \le l H(T_G(x), \{x^*\})$, without assuming
or invoking any gap comparison `(iii)`. -/
theorem th_ostrowski_of_ii {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X} (hT : ∀ x, (T x).Nonempty)
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x))
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hii : ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal l * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar}) :
    HasOstrowskiProperty T := by
  rcases exists_ciric_strictFixedPt_data hG hT hsfix hα hβ hγ hsum hcir with
    ⟨hciric, xStar, hxStar, hxStar_TG, _, hsfix_eq⟩
  set k : ℝ := (α + β) / (1 - γ)
  set r : ℝ := l * k
  have hr_bounds := ciric_scaled_coeff_bounds hα hβ hsum hl
  have hr0 : 0 ≤ r := hr_bounds.1
  have hr1 : r < 1 := hr_bounds.2
  refine ⟨xStar, hsfix_eq, fun v hv ↦ ?_⟩
  let b : ℕ → ℝ := fun n ↦ Metric.infDist (v (n + 1)) (T (v n))
  have hb : Filter.Tendsto b Filter.atTop (nhds 0) := infDist_tendsto_zero_of_infEDist hv
  have hstep : ∀ n : ℕ, dist (v (n + 1)) xStar ≤ b n + r * dist (v n) xStar := fun n ↦ by
    have hed : edist (v (n + 1)) xStar ≤
        Metric.infEDist (v (n + 1)) (T (v n)) + ENNReal.ofReal r * edist (v n) xStar := by
      calc edist (v (n + 1)) xStar
          ≤ Metric.infEDist (v (n + 1)) (T (v n)) + Metric.hausdorffEDist (T (v n)) {xStar} :=
            Metric.edist_le_of_infEDist_add_hausdorffEDist_singleton (T (v n)) (v (n + 1)) xStar
        _ ≤ Metric.infEDist (v (n + 1)) (T (v n)) +
              ENNReal.ofReal l *
                Metric.hausdorffEDist (Function.admissiblePerturb G T (v n)) {xStar} :=
            add_le_add le_rfl (hii xStar hxStar (v n))
        _ ≤ Metric.infEDist (v (n + 1)) (T (v n)) +
              ENNReal.ofReal l * (ENNReal.ofReal k * edist (v n) xStar) :=
            add_le_add le_rfl
              (mul_le_mul_right (hciric.hausdorffEDist_singleton_le hxStar_TG (v n)) _)
        _ = Metric.infEDist (v (n + 1)) (T (v n)) + ENNReal.ofReal r * edist (v n) xStar := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hl.1.le]
    rw [edist_dist, edist_dist (v n) xStar, ← ENNReal.ofReal_mul hr0,
      ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top (hT (v n))), ← Metric.infDist,
      ← ENNReal.ofReal_add Metric.infDist_nonneg (mul_nonneg hr0 dist_nonneg)] at hed
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg Metric.infDist_nonneg (mul_nonneg hr0 dist_nonneg))).mp hed
  have hrec : ∀ n : ℕ, dist (v (n + 1)) xStar ≤
      (∑ k ∈ Finset.range (n + 1), r ^ (n - k) * b k) + r ^ (n + 1) * dist (v 0) xStar := by
    intro n
    induction n with
    | zero => simpa using hstep 0
    | succ m ih =>
      have h1 := (hstep (m + 1)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hr0))
      have hsum_eq : r * ∑ k ∈ Finset.range (m + 1), r ^ (m - k) * b k =
          ∑ k ∈ Finset.range (m + 1), r ^ (m + 1 - k) * b k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hexp : m + 1 - k = (m - k) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      have hsplit : ∑ k ∈ Finset.range (m + 2), r ^ (m + 1 - k) * b k =
          (∑ k ∈ Finset.range (m + 1), r ^ (m + 1 - k) * b k) + b (m + 1) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      rw [mul_add, hsum_eq, ← mul_assoc, ← pow_succ'] at h1
      linarith [hsplit]
  have hconv : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * b k)
      Filter.atTop (nhds 0) :=
    cauchyToeplitz_lemma (fun n ↦ pow_nonneg hr0 n) (summable_geometric_of_lt_one hr0 hr1) hb
  have hrem : Filter.Tendsto (fun n : ℕ ↦ r ^ (n + 1) * dist (v 0) xStar)
      Filter.atTop (nhds 0) := by
    have hr_pow : Filter.Tendsto (fun n : ℕ ↦ r ^ (n + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [zero_mul] using hr_pow.mul tendsto_const_nhds
  have hrhs : Filter.Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), r ^ (n - k) * b k) +
        r ^ (n + 1) * dist (v 0) xStar)
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hconv.add hrem
  have hsucc : Filter.Tendsto (fun n ↦ v (n + 1)) Filter.atTop (nhds xStar) :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
        (fun _ ↦ dist_nonneg) hrec
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hsucc

/-- Ostrowski stability of the strict fixed-point problem $T(x) = \{x\}$ under both comparisons
`(ii)` and `(iii)` as stated in Subsection 2.4 (`main.tex:515–551`); the proof uses only `(ii)`. -/
theorem th_ostrowski_of_ii_iii {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x))
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hii : ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal l * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar})
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (Function.admissiblePerturb G T x) ≤ L * Metric.infDist x (T x)) :
    HasOstrowskiProperty T := by
  rcases th55tg_part3 hG hT hsfix hα hβ hγ hsum hcir hL hiii with
    ⟨xStar, _, hsfix_eq, _⟩
  rcases th_ostrowski_of_ii hG (fun x ↦ (hT x).1) hsfix hα hβ hγ hsum hcir hl hii with
    ⟨yStar, hyStar_eq, hconv⟩
  have hyStar_eq' : yStar = xStar := by
    have hmem : yStar ∈ Function.strictMultivaluedFixedPoints T := by
      rw [hyStar_eq]
      exact Set.mem_singleton yStar
    simpa [hsfix_eq] using hmem
  exact ⟨xStar, hsfix_eq, hyStar_eq' ▸ hconv⟩

/-! ### Quasi-Contraction, Weak Quasi-Contraction, and α-Contraction Specializations -/

/-- An operator $T$ whose admissible perturbation $T_G$ is Ćirić with $\mathrm{SFix}(T) \neq
\emptyset$ and $H(T(x), \{x^*\}) \le l H(T_G(x), \{x^*\})$ ($l \in (0, 1)$) is a multivalued
quasi-contraction. -/
theorem thstrongQC {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X} (hT : ∀ x, (T x).Nonempty)
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x))
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hii : ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal l * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar}) :
    Metric.IsMultivaluedQuasiContraction T := by
  rcases exists_ciric_strictFixedPt_data hG hT hsfix hα hβ hγ hsum hcir with
    ⟨hciric, xStar, hxStar, hxStar_TG, _, hsfix_eq⟩
  set r : ℝ := l * ((α + β) / (1 - γ))
  have hr_bounds := ciric_scaled_coeff_bounds hα hβ hsum hl
  have hr0 : 0 ≤ r := hr_bounds.1
  have hr1 : r < 1 := hr_bounds.2
  refine ⟨⟨xStar, hxStar⟩, (r + 1) / 2, ⟨by linarith, by linarith⟩, fun yStar hyStar x ↦ ?_⟩
  have hyStar_eq : yStar = xStar := by simpa [hsfix_eq] using hyStar
  subst hyStar_eq
  calc Metric.hausdorffEDist (T x) {yStar}
      ≤ ENNReal.ofReal l * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {yStar} :=
        hii yStar hyStar x
    _ ≤ ENNReal.ofReal l * (ENNReal.ofReal ((α + β) / (1 - γ)) * edist x yStar) :=
        mul_le_mul_right (hciric.hausdorffEDist_singleton_le hxStar_TG x) _
    _ = ENNReal.ofReal r * edist x yStar := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hl.1.le]
    _ ≤ ENNReal.ofReal ((r + 1) / 2) * edist x yStar :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- Weak quasi-contraction remark: replacing the Hausdorff comparison by the gap comparison
$\widehat{D}(x^*, T(x)) \le l \, \widehat{D}(x^*, T_G(x))$ yields that $T$ is a weak
multivalued quasi-contraction. -/
theorem remark_weakQC {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X} (hT : ∀ x, (T x).Nonempty)
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T x))
    (hweak : ∃ l ∈ Set.Ioo (0 : ℝ) 1,
      ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
        Metric.infEDist xStar (T x) ≤
          ENNReal.ofReal l * Metric.infEDist xStar (Function.admissiblePerturb G T x)) :
    Metric.IsWeakMultivaluedQuasiContraction T := by
  rcases exists_ciric_strictFixedPt_data hG hT hsfix hα hβ hγ hsum hcir with
    ⟨hciric, xStar, hxStar, hxStar_TG, _, hsfix_eq⟩
  rcases hweak with ⟨l, hl, hle⟩
  set r : ℝ := l * ((α + β) / (1 - γ))
  have hr_bounds := ciric_scaled_coeff_bounds hα hβ hsum hl
  have hr0 : 0 ≤ r := hr_bounds.1
  have hr1 : r < 1 := hr_bounds.2
  refine ⟨⟨xStar, hxStar⟩, (r + 1) / 2, ⟨by linarith, by linarith⟩, fun yStar hyStar x ↦ ?_⟩
  have hyStar_eq : yStar = xStar := by simpa [hsfix_eq] using hyStar
  subst hyStar_eq
  have hset_le : Metric.infEDist yStar (Function.admissiblePerturb G T x) ≤
      Metric.hausdorffEDist (Function.admissiblePerturb G T x) {yStar} := by
    rw [Metric.hausdorffEDist_comm]
    exact Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_singleton yStar)
  calc Metric.infEDist yStar (T x)
      ≤ ENNReal.ofReal l * Metric.infEDist yStar (Function.admissiblePerturb G T x) :=
        hle yStar hyStar x
    _ ≤ ENNReal.ofReal l * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {yStar} :=
        mul_le_mul_right hset_le _
    _ ≤ ENNReal.ofReal l * (ENNReal.ofReal ((α + β) / (1 - γ)) * edist x yStar) :=
        mul_le_mul_right (hciric.hausdorffEDist_singleton_le hxStar_TG x) _
    _ = ENNReal.ofReal r * edist x yStar := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hl.1.le]
    _ ≤ ENNReal.ofReal ((r + 1) / 2) * edist x yStar :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- Specialization of the admissible-perturbation Ćirić theorem to $\alpha$-contractions
($\alpha \in (0, 1)$, $\beta = \gamma = 0$). -/
theorem remark_alpha_contraction {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y) :
    ∃ xStar : X,
      Function.multivaluedFixedPoints T = {xStar} ∧
      Function.strictMultivaluedFixedPoints T = {xStar} ∧
      (∀ l ∈ Set.Ioo (0 : ℝ) 1,
        (∀ xStar' ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
          Metric.hausdorffEDist (T x) {xStar'} ≤
            ENNReal.ofReal l * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar'}) →
        ∀ x : X, Filter.Tendsto
          (fun n ↦ Metric.hausdorffEDist (Function.setValuedIter T n x) {xStar})
          Filter.atTop (nhds 0)) ∧
      (∀ L > (0 : ℝ),
        (∀ x : X, Metric.infDist x (Function.admissiblePerturb G T x) ≤
          L * Metric.infDist x (T x)) →
        ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X,
          dist x xStar ≤ L / ((1 - α) * ξ) * Metric.infDist x (T x)) := by
  have hsum : α + 0 + 0 < 1 := by linarith [hα.2]
  have hcir' : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal 0 * Metric.infEDist x (Function.admissiblePerturb G T y) +
          ENNReal.ofReal 0 * Metric.infEDist y (Function.admissiblePerturb G T x) := by
    intro x y
    simpa only [ENNReal.ofReal_zero, zero_mul, add_zero] using hcir x y
  rcases th55tg_part1 hG hT hsfix hα.1.le le_rfl le_rfl hsum hcir' with
    ⟨xStar, hfix, hsfix_eq⟩
  refine ⟨xStar, hfix, hsfix_eq, fun l hl hii ↦ ?_, fun L hL hiii ↦ ?_⟩
  · rcases th55tg_part2 hG hT hsfix hα.1.le le_rfl le_rfl hsum hcir' hl hii with
      ⟨yStar, _, hyStar_sfix, htend⟩
    have hyStar_eq : yStar = xStar := by
      have hmem : yStar ∈ Function.strictMultivaluedFixedPoints T := by
        rw [hyStar_sfix]
        exact Set.mem_singleton yStar
      simpa [hsfix_eq] using hmem
    exact hyStar_eq ▸ htend
  · rcases th55tg_part3 hG hT hsfix hα.1.le le_rfl le_rfl hsum hcir' hL hiii with
      ⟨yStar, _, hyStar_sfix, ξ, hξ, hretr⟩
    have hyStar_eq : yStar = xStar := by
      have hmem : yStar ∈ Function.strictMultivaluedFixedPoints T := by
        rw [hyStar_sfix]
        exact Set.mem_singleton yStar
      simpa [hsfix_eq] using hmem
    refine ⟨ξ, hξ, fun x ↦ ?_⟩
    simpa only [hyStar_eq, add_zero, one_mul, sub_zero] using hretr x

/-- Specialization to Ćirić–Reich–Rus admissible perturbations (`main.tex:600–606`): if
$T_G$ satisfies $H(T_G(x), T_G(y)) \le \alpha d(x, y) + \beta D(x, T_G(x)) + \gamma D(y, T_G(y))$
with $\alpha, \beta, \gamma > 0$ and $\alpha + 2\beta < 1$, then $\mathrm{Fix}(T) =
\mathrm{SFix}(T) = \{x^*\}$ and $\widehat{d}_{\mathrm{H}}(T_G(x), \{x^*\}) \le
\frac{\alpha + \beta}{1 - \beta} \widehat{d}(x, x^*)$. -/
theorem remark_ciric_reich_rus {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty)
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + 2 * β < 1)
    (hcrr : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T x) +
          ENNReal.ofReal γ * Metric.infEDist y (Function.admissiblePerturb G T y)) :
    ∃ xStar : X,
      Function.multivaluedFixedPoints T = {xStar} ∧
      Function.strictMultivaluedFixedPoints T = {xStar} ∧
      ∀ x : X, Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} ≤
        ENNReal.ofReal ((α + β) / (1 - β)) * edist x xStar := by
  rcases hsfix with ⟨xStar, hxStar⟩
  have hxStar_TG : Function.IsStrictMultivaluedFixedPt (Function.admissiblePerturb G T) xStar :=
    (hG.isStrictMultivaluedFixedPt_iff T xStar).mpr hxStar
  have h1β : 0 < 1 - β := by linarith
  have hk0 : 0 ≤ (α + β) / (1 - β) := div_nonneg (by linarith) h1β.le
  have hk1 : (α + β) / (1 - β) < 1 := (div_lt_one h1β).mpr (by linarith)
  have hsing : ∀ x : X, Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} ≤
      ENNReal.ofReal ((α + β) / (1 - β)) * edist x xStar := by
    intro x
    have h1 := hcrr x xStar
    have hγ0 : 0 ≤ γ := hγ.le
    rw [Function.isStrictMultivaluedFixedPt_iff.mp hxStar_TG,
      Metric.infEDist_zero_of_mem (Set.mem_singleton xStar), mul_zero, add_zero] at h1
    have hfin_rhs : ENNReal.ofReal α * edist x xStar +
        ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T x) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top x xStar),
         ENNReal.mul_ne_top ENNReal.ofReal_ne_top
           (Metric.infEDist_ne_top (Function.admissiblePerturb_nonempty G hT x))⟩
    have hfin_lhs : Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_rhs h1
    have hDx : Metric.infEDist x (Function.admissiblePerturb G T x) ≤
        edist x xStar + Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} := by
      have htri : Metric.infEDist x (Function.admissiblePerturb G T x) ≤
          edist x xStar + Metric.infEDist xStar (Function.admissiblePerturb G T x) :=
        Metric.infEDist_le_edist_add_infEDist
      have hinf : Metric.infEDist xStar (Function.admissiblePerturb G T x) ≤
          Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} := by
        rw [Metric.hausdorffEDist_comm]
        exact Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_singleton xStar)
      exact htri.trans (add_le_add le_rfl hinf)
    have h2 : Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} ≤
        ENNReal.ofReal (α + β) * edist x xStar +
          ENNReal.ofReal β * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} := by
      calc Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar}
          ≤ ENNReal.ofReal α * edist x xStar +
              ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T x) := h1
        _ ≤ ENNReal.ofReal α * edist x xStar +
              ENNReal.ofReal β *
                (edist x xStar +
                  Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar}) :=
            add_le_add le_rfl (mul_le_mul_right hDx _)
        _ = ENNReal.ofReal (α + β) * edist x xStar +
              ENNReal.ofReal β *
                Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} := by
            rw [mul_add, ← add_assoc, ← add_mul, ← ENNReal.ofReal_add hα.le hβ.le]
    have hsplit : ENNReal.ofReal (1 - β) *
          Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} +
        ENNReal.ofReal β * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} =
        Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} := by
      rw [← add_mul, ← ENNReal.ofReal_add h1β.le hβ.le, sub_add_cancel, ENNReal.ofReal_one, one_mul]
    have h2' : ENNReal.ofReal (1 - β) *
          Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} +
        ENNReal.ofReal β * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} ≤
        ENNReal.ofReal (α + β) * edist x xStar +
          ENNReal.ofReal β * Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} := by
      nth_rw 1 [← hsplit] at h2
      exact h2
    have hsub := (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_lhs)).mp h2'
    have hmul := mul_le_mul_right hsub (ENNReal.ofReal (1 - β)⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1β.le), inv_mul_cancel₀ h1β.ne',
      ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1β.le),
      inv_mul_eq_div] at hmul
    exact hmul
  have heq_sfix : ∀ y : X, Function.IsMultivaluedFixedPt T y → y = xStar := by
    intro y hy
    have hy_TG : Function.IsMultivaluedFixedPt (Function.admissiblePerturb G T) y :=
      (hG.isMultivaluedFixedPt_iff T y).mpr hy
    have hed : edist y xStar ≤ ENNReal.ofReal ((α + β) / (1 - β)) * edist y xStar := by
      have h1 : edist y xStar ≤
          Metric.hausdorffEDist (Function.admissiblePerturb G T y) {xStar} := by
        simpa only [Metric.infEDist_singleton] using
          Metric.infEDist_le_hausdorffEDist_of_mem
            (s := Function.admissiblePerturb G T y) (t := {xStar}) hy_TG
      exact h1.trans (hsing y)
    have hdist : dist y xStar ≤ ((α + β) / (1 - β)) * dist y xStar := by
      rw [edist_dist, ← ENNReal.ofReal_mul hk0] at hed
      have htr := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hk0 dist_nonneg) hed
      rwa [ENNReal.toReal_ofReal dist_nonneg] at htr
    exact dist_eq_zero.mp
      (le_antisymm (by nlinarith [dist_nonneg (x := y) (y := xStar)]) dist_nonneg)
  refine ⟨xStar, ?_, ?_, hsing⟩
  · ext y
    exact ⟨fun hy ↦ heq_sfix y hy,
      fun hy ↦ hy.symm ▸ Function.IsStrictMultivaluedFixedPt.isMultivaluedFixedPt hxStar⟩
  · ext y
    exact ⟨fun hy ↦ heq_sfix y (Function.IsStrictMultivaluedFixedPt.isMultivaluedFixedPt hy),
      fun hy ↦ hy.symm ▸ hxStar⟩

/-- Specialization to combined Ćirić–Reich–Rus admissible perturbations (`main.tex:607–614`):
if $T_G$ satisfies $H(T_G(x), T_G(y)) \le \alpha d(x, y) + \beta [D(x, T_G(x)) + D(y, T_G(y))] +
\gamma [D(x, T_G(y)) + D(y, T_G(x))]$ with $\alpha, \beta, \gamma > 0$ and
$\alpha + 2\beta + 2\gamma < 1$, then $\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{x^*\}$ and
$\widehat{d}_{\mathrm{H}}(T_G(x), \{x^*\}) \le
\frac{\alpha + \beta + \gamma}{1 - \beta - \gamma} \widehat{d}(x, x^*)$. -/
theorem remark_combined_ciric_reich_rus {X : Type*} [MetricSpace X] {G : X → X → X}
    (hG : Function.IsAdmissiblePerturbMap G) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty)
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + 2 * β + 2 * γ < 1)
    (hcomb : ∀ x y : X,
      Metric.hausdorffEDist (Function.admissiblePerturb G T x)
          (Function.admissiblePerturb G T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β *
            (Metric.infEDist x (Function.admissiblePerturb G T x) +
              Metric.infEDist y (Function.admissiblePerturb G T y)) +
          ENNReal.ofReal γ *
            (Metric.infEDist x (Function.admissiblePerturb G T y) +
              Metric.infEDist y (Function.admissiblePerturb G T x))) :
    ∃ xStar : X,
      Function.multivaluedFixedPoints T = {xStar} ∧
      Function.strictMultivaluedFixedPoints T = {xStar} ∧
      ∀ x : X, Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} ≤
        ENNReal.ofReal ((α + β + γ) / (1 - β - γ)) * edist x xStar := by
  rcases hsfix with ⟨xStar, hxStar⟩
  have hxStar_TG : Function.IsStrictMultivaluedFixedPt (Function.admissiblePerturb G T) xStar :=
    (hG.isStrictMultivaluedFixedPt_iff T xStar).mpr hxStar
  have h1βγ : 0 < 1 - β - γ := by linarith
  have hk0 : 0 ≤ (α + β + γ) / (1 - β - γ) := div_nonneg (by linarith) h1βγ.le
  have hk1 : (α + β + γ) / (1 - β - γ) < 1 := (div_lt_one h1βγ).mpr (by linarith)
  have hsing : ∀ x : X, Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} ≤
      ENNReal.ofReal ((α + β + γ) / (1 - β - γ)) * edist x xStar := by
    intro x
    have h1 := hcomb x xStar
    rw [Function.isStrictMultivaluedFixedPt_iff.mp hxStar_TG,
      Metric.infEDist_zero_of_mem (Set.mem_singleton xStar), add_zero,
      Metric.infEDist_singleton] at h1
    have hfin_rhs : ENNReal.ofReal α * edist x xStar +
        ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T x) +
        ENNReal.ofReal γ *
          (edist x xStar + Metric.infEDist xStar (Function.admissiblePerturb G T x)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top x xStar),
           ENNReal.mul_ne_top ENNReal.ofReal_ne_top
             (Metric.infEDist_ne_top (Function.admissiblePerturb_nonempty G hT x))⟩,
         ENNReal.mul_ne_top ENNReal.ofReal_ne_top
           (ENNReal.add_ne_top.mpr ⟨edist_ne_top x xStar,
             Metric.infEDist_ne_top (Function.admissiblePerturb_nonempty G hT x)⟩)⟩
    have hfin_lhs : Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_rhs h1
    have hinf : Metric.infEDist xStar (Function.admissiblePerturb G T x) ≤
        Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} := by
      rw [Metric.hausdorffEDist_comm]
      exact Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_singleton xStar)
    have hDx : Metric.infEDist x (Function.admissiblePerturb G T x) ≤
        edist x xStar + Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} :=
      Metric.infEDist_le_edist_add_infEDist.trans (add_le_add le_rfl hinf)
    have h2 : Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} ≤
        ENNReal.ofReal (α + β + γ) * edist x xStar +
          ENNReal.ofReal (β + γ) *
            Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} := by
      calc Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar}
          ≤ ENNReal.ofReal α * edist x xStar +
              ENNReal.ofReal β * Metric.infEDist x (Function.admissiblePerturb G T x) +
              ENNReal.ofReal γ *
                (edist x xStar + Metric.infEDist xStar (Function.admissiblePerturb G T x)) := h1
        _ ≤ ENNReal.ofReal α * edist x xStar +
              ENNReal.ofReal β *
                (edist x xStar +
                  Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar}) +
              ENNReal.ofReal γ *
                (edist x xStar +
                  Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar}) :=
            add_le_add (add_le_add le_rfl (mul_le_mul_right hDx _))
              (mul_le_mul_right (add_le_add le_rfl hinf) _)
        _ = ENNReal.ofReal (α + β + γ) * edist x xStar +
              ENNReal.ofReal (β + γ) *
                Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} := by
            rw [ENNReal.ofReal_add (add_nonneg hα.le hβ.le) hγ.le,
              ENNReal.ofReal_add hα.le hβ.le,
              ENNReal.ofReal_add hβ.le hγ.le]
            ring
    have hsplit : ENNReal.ofReal (1 - β - γ) *
          Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} +
        ENNReal.ofReal (β + γ) *
          Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} =
        Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} := by
      rw [← add_mul, ← ENNReal.ofReal_add h1βγ.le (add_nonneg hβ.le hγ.le),
        show 1 - β - γ + (β + γ) = 1 by ring, ENNReal.ofReal_one, one_mul]
    have h2' : ENNReal.ofReal (1 - β - γ) *
          Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} +
        ENNReal.ofReal (β + γ) *
          Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} ≤
        ENNReal.ofReal (α + β + γ) * edist x xStar +
          ENNReal.ofReal (β + γ) *
            Metric.hausdorffEDist (Function.admissiblePerturb G T x) {xStar} := by
      nth_rw 1 [← hsplit] at h2
      exact h2
    have hsub := (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_lhs)).mp h2'
    have hmul := mul_le_mul_right hsub (ENNReal.ofReal (1 - β - γ)⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1βγ.le), inv_mul_cancel₀ h1βγ.ne',
      ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1βγ.le),
      inv_mul_eq_div] at hmul
    exact hmul
  have heq_sfix : ∀ y : X, Function.IsMultivaluedFixedPt T y → y = xStar := by
    intro y hy
    have hy_TG : Function.IsMultivaluedFixedPt (Function.admissiblePerturb G T) y :=
      (hG.isMultivaluedFixedPt_iff T y).mpr hy
    have hed : edist y xStar ≤ ENNReal.ofReal ((α + β + γ) / (1 - β - γ)) * edist y xStar := by
      have h1 : edist y xStar ≤
          Metric.hausdorffEDist (Function.admissiblePerturb G T y) {xStar} := by
        simpa only [Metric.infEDist_singleton] using
          Metric.infEDist_le_hausdorffEDist_of_mem
            (s := Function.admissiblePerturb G T y) (t := {xStar}) hy_TG
      exact h1.trans (hsing y)
    have hdist : dist y xStar ≤ ((α + β + γ) / (1 - β - γ)) * dist y xStar := by
      rw [edist_dist, ← ENNReal.ofReal_mul hk0] at hed
      have htr := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hk0 dist_nonneg) hed
      rwa [ENNReal.toReal_ofReal dist_nonneg] at htr
    exact dist_eq_zero.mp
      (le_antisymm (by nlinarith [dist_nonneg (x := y) (y := xStar)]) dist_nonneg)
  refine ⟨xStar, ?_, ?_, hsing⟩
  · ext y
    exact ⟨fun hy ↦ heq_sfix y hy,
      fun hy ↦ hy.symm ▸ Function.IsStrictMultivaluedFixedPt.isMultivaluedFixedPt hxStar⟩
  · ext y
    exact ⟨fun hy ↦ heq_sfix y (Function.IsStrictMultivaluedFixedPt.isMultivaluedFixedPt hy),
      fun hy ↦ hy.symm ▸ hxStar⟩

end Papers.arxiv_2510_26896
