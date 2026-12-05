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

public import Papers.arxiv_2510_26896.Section2

/-!
# Section 3: Takahashi Admissible Perturbations and Stability Results

This module formalizes Section 3.1 (`main.tex:620-783`) and
Remark 3.2 (`main.tex:787-795`) of Cristina Gheorghe, "Admissible perturbations of a multivalued
Picard operator: Ćirić contraction condition; fixed point and stability results"
(`arXiv:2510.26896`).

## Main declarations

- `Papers.«arxiv-2510.26896».takahashiAdmissiblePerturb`,
  `Papers.«arxiv-2510.26896».takahashiAdmissiblePerturb_def`,
  `Papers.«arxiv-2510.26896».takahashiAdmissiblePerturb_apply`,
  `Papers.«arxiv-2510.26896».mem_takahashiAdmissiblePerturb_iff`,
  `Papers.«arxiv-2510.26896».takahashiAdmissiblePerturb_isAdmissiblePerturbMap`,
  `Papers.«arxiv-2510.26896».takahashiAdmissiblePerturb_eq_iUnion`,
  `Papers.«arxiv-2510.26896».coe_image_takahashiAdmissiblePerturb_ofConvex`:
  Takahashi admissible perturbation $T_W(x) = \{W(x, y, \lambda) : y \in T(x)\}$, its union
  representation, and its ambient affine formula on convex subsets of normed spaces.
- `Papers.«arxiv-2510.26896».thTW_part1`, `Papers.«arxiv-2510.26896».thTW_part2`,
  `Papers.«arxiv-2510.26896».thTW_part3_sharp`, `Papers.«arxiv-2510.26896».thTW_part3`:
  strict fixed-point coincidence, geometric convergence of $T^n(x)$, and linear
  retraction–displacement estimates for Takahashi admissible perturbations.
- `Papers.«arxiv-2510.26896».thTW_dde`, `Papers.«arxiv-2510.26896».thTW_condPicard`,
  `Papers.«arxiv-2510.26896».thTW_condPicard_exists`:
  data dependence for Takahashi admissible perturbations in the Ćirić and $\Psi$-MP settings.
- `Papers.«arxiv-2510.26896».thTW_uh_explicit`, `Papers.«arxiv-2510.26896».thTW_uh`:
  Ulam–Hyers stability for Takahashi admissible perturbations.
- `Papers.«arxiv-2510.26896».thTW_wp`, `Papers.«arxiv-2510.26896».thTW_wp_of_ii`,
  `Papers.«arxiv-2510.26896».thTW_wp_of_ii_iii`:
  well-posedness of $T(x) = \{x\}$ with respect to a Takahashi admissible perturbation.
- `Papers.«arxiv-2510.26896».thTW_ostrowski`,
  `Papers.«arxiv-2510.26896».thTW_ostrowski_of_ii_iii`:
  Ostrowski stability property with respect to a Takahashi admissible perturbation.
- `Papers.«arxiv-2510.26896».thTW_strongQC`:
  repaired multivalued quasi-contraction theorem for Takahashi admissible perturbations.

## Source correspondence

- Takahashi convex metric spaces and Takahashi admissible perturbation (`\label{dW}`,
  `main.tex:622-643`): `Metric.TakahashiConvexStructure` (from
  `PaperLib.Topology.MetricSpace.TakahashiConvex`), `takahashiAdmissiblePerturb`,
  `takahashiAdmissiblePerturb_isAdmissiblePerturbMap`, `takahashiAdmissiblePerturb_eq_iUnion`.
- Main Takahashi Ćirić theorem (`\label{thTW}`, `main.tex:644-673`): `thTW_part1`,
  `thTW_part2`, `thTW_part3_sharp`, `thTW_part3`.
- Data dependence (`main.tex:675-715`): `thTW_dde`, `thTW_condPicard`,
  `thTW_condPicard_exists`.
- Ulam–Hyers stability (`main.tex:717-729`): `thTW_uh_explicit`, `thTW_uh`.
- Well-posedness (`main.tex:731-748`): `thTW_wp`, `thTW_wp_of_ii`, `thTW_wp_of_ii_iii`.
- Ostrowski stability (`main.tex:750-767`): `thTW_ostrowski`, `thTW_ostrowski_of_ii_iii`.
- Quasi-contraction theorem (`main.tex:769-783`): `thTW_strongQC`.
- Remark 3.2 (`main.tex:787-795`): `coe_image_takahashiAdmissiblePerturb_ofConvex`.

## Formalization notes

- In the final theorem of Subsection 3.1 (`main.tex:769-783`), the source states that $T$ is a
  multivalued quasi-contraction under the hypotheses of Theorem `\ref{thTW}` together with
  condition `(iii)` ($D(x, W(x, T(x), \lambda)) \le L \, D(x, T(x))$ for some $L > 0$).
  Condition `(iii)` alone bounds only the point-to-set gap and fails to control
  $H(T(x), \{x^*\})$ (refuted in `Counterexamples.lean` via
  `counterexample_takahashi_quasiContraction_of_iii`). Replacing `(iii)` by condition `(ii)`
  ($H(T(x), \{x^*\}) \le l \, H(W(x, T(x), \lambda), \{x^*\})$ for some $l \in (0, 1)$, matching
  Theorem `\ref{thstrongQC}` at `main.tex:557-580`) yields `thTW_strongQC`.
- As in Subsection 2.4 (`main.tex:547`), the Ostrowski stability result holds directly from
  condition `(ii)` (`thTW_ostrowski`), without needing the invalid off-diagonal gap step from
  `(iii)` (`thTW_ostrowski_of_ii_iii`).
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2510_26896

/-! ### Takahashi Admissible Perturbations -/

/-- The Takahashi admissible perturbation $T_W(x) = \{W(x, y, \lambda) : y \in T(x)\}$ of a
multivalued operator $T : X \to \mathcal{P}(X)$ with respect to a Takahashi convex structure $W$
and weight $\lambda \in [0, 1]$. -/
def takahashiAdmissiblePerturb {X : Type*} [MetricSpace X]
    (W : Metric.TakahashiConvexStructure X) (lam : unitInterval) (T : X → Set X) (x : X) :
    Set X :=
  Function.admissiblePerturb (fun a b ↦ W.combo a b lam) T x

/-- Definitional unfolding of `takahashiAdmissiblePerturb`. -/
lemma takahashiAdmissiblePerturb_def {X : Type*} [MetricSpace X]
    (W : Metric.TakahashiConvexStructure X) (lam : unitInterval) (T : X → Set X) (x : X) :
    takahashiAdmissiblePerturb W lam T x =
      Function.admissiblePerturb (fun a b ↦ W.combo a b lam) T x :=
  rfl

/-- Image characterization $T_W(x) = \{W(x, y, \lambda) : y \in T(x)\}$. -/
@[simp, grind =]
lemma takahashiAdmissiblePerturb_apply {X : Type*} [MetricSpace X]
    (W : Metric.TakahashiConvexStructure X) (lam : unitInterval) (T : X → Set X) (x : X) :
    takahashiAdmissiblePerturb W lam T x = (fun y ↦ W.combo x y lam) '' T x :=
  Function.admissiblePerturb_def _ T x

/-- Membership characterization for `takahashiAdmissiblePerturb`. -/
@[grind =]
lemma mem_takahashiAdmissiblePerturb_iff {X : Type*} [MetricSpace X]
    {W : Metric.TakahashiConvexStructure X} {lam : unitInterval} {T : X → Set X} {x z : X} :
    z ∈ takahashiAdmissiblePerturb W lam T x ↔ ∃ y ∈ T x, W.combo x y lam = z :=
  Function.mem_admissiblePerturb_iff

/-- For every $\lambda \in [0, 1)$, the Takahashi convex combination
$(x, y) \mapsto W(x, y, \lambda)$ is an admissible perturbation map. -/
theorem takahashiAdmissiblePerturb_isAdmissiblePerturbMap {X : Type*} [MetricSpace X]
    (W : Metric.TakahashiConvexStructure X) {lam : unitInterval} (hlam : (lam : ℝ) < 1) :
    Function.IsAdmissiblePerturbMap (fun a b ↦ W.combo a b lam) :=
  W.isAdmissiblePerturbMap hlam

/-- Union representation $T_W(x) = \bigcup_{y \in T(x)} \{W(x, y, \lambda)\}$. -/
theorem takahashiAdmissiblePerturb_eq_iUnion {X : Type*} [MetricSpace X]
    (W : Metric.TakahashiConvexStructure X) (lam : unitInterval) (T : X → Set X) (x : X) :
    takahashiAdmissiblePerturb W lam T x = ⋃ y ∈ T x, {W.combo x y lam} := by
  ext z
  simp [eq_comm]

/-- Ambient vector-space formula (Remark 3.2): on a convex subset $X$ of a real normed space $V$
equipped with its canonical affine Takahashi convex structure, coercing $T_W(x)$ to $V$ yields
$\lambda x + (1 - \lambda) T(x)$. -/
theorem coe_image_takahashiAdmissiblePerturb_ofConvex {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {X : Set V} (hX : Convex ℝ X) (lam : unitInterval) (T : X → Set X)
    (x : X) :
    ((↑) : X → V) '' takahashiAdmissiblePerturb (Metric.TakahashiConvexStructure.ofConvex hX)
        lam T x =
      (fun v : V ↦ (lam : ℝ) • (x : V) + (1 - (lam : ℝ)) • v) '' (((↑) : X → V) '' T x) := by
  rw [takahashiAdmissiblePerturb_apply, ← Set.image_comp, ← Set.image_comp]
  rfl

/-! ### Main Takahashi Admissible Perturbation Ćirić Theorem -/

/-- Part (i) of the Takahashi admissible-perturbation Ćirić principle: if $T_W$ satisfies a
multivalued Ćirić contraction condition for $\lambda \in [0, 1)$ and $\mathrm{SFix}(T) \neq
\emptyset$, then $\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{x^*\}$. -/
theorem thTW_part1 {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x)) :
    ∃ xStar : X,
      Function.multivaluedFixedPoints T = {xStar} ∧
      Function.strictMultivaluedFixedPoints T = {xStar} :=
  th55tg_part1 (W.isAdmissiblePerturbMap hlam) hT hsfix hα hβ hγ hsum hcir

/-- Part (ii) of the Takahashi admissible-perturbation Ćirić principle: under the singleton
comparison $H(T(x), \{x^*\}) \le l H(T_W(x), \{x^*\})$ with $l \in (0, 1)$, the set-valued
iterates $T^n(x)$ converge in Pompeiu–Hausdorff distance to $\{x^*\}$ for every $x \in X$. -/
theorem thTW_part2 {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hii : ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal l *
          Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x) {xStar}) :
    ∃ xStar : X,
      Function.multivaluedFixedPoints T = {xStar} ∧
      Function.strictMultivaluedFixedPoints T = {xStar} ∧
      ∀ x : X, Filter.Tendsto
        (fun n ↦ Metric.hausdorffEDist (Function.setValuedIter T n x) {xStar})
        Filter.atTop (nhds 0) :=
  th55tg_part2 (W.isAdmissiblePerturbMap hlam) hT hsfix hα hβ hγ hsum hcir hl hii

/-- Sharp form of part (iii) of the Takahashi admissible-perturbation Ćirić principle with
retraction–displacement denominator $(1 - \alpha - \beta)\xi$. -/
theorem thTW_part3_sharp {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤ L * Metric.infDist x (T x)) :
    ∃ xStar : X,
      Function.multivaluedFixedPoints T = {xStar} ∧
      Function.strictMultivaluedFixedPoints T = {xStar} ∧
      ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X,
        dist x xStar ≤ (1 + γ) * L / ((1 - α - β) * ξ) * Metric.infDist x (T x) :=
  th55tg_part3 (W.isAdmissiblePerturbMap hlam) hT hsfix hα hβ hγ hsum hcir hL hiii

/-- Part (iii) of the Takahashi admissible-perturbation Ćirić principle with retraction–displacement
constant $(1 + \gamma) L / ((1 - \alpha - \gamma)\xi)$ for some $\xi \in (0, 1)$. -/
theorem thTW_part3 {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤ L * Metric.infDist x (T x)) :
    ∃ xStar : X,
      Function.multivaluedFixedPoints T = {xStar} ∧
      Function.strictMultivaluedFixedPoints T = {xStar} ∧
      ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X,
        dist x xStar ≤ (1 + γ) * L / ((1 - α - γ) * ξ) * Metric.infDist x (T x) := by
  rcases thTW_part3_sharp W hlam hT hsfix hα hβ hγ hsum hcir hL hiii with
    ⟨xStar, hfix, hsfix_eq, ξ, hξ, hretr⟩
  have h1ab : 0 < 1 - α - β := by linarith
  have h1ag : 0 < 1 - α - γ := by linarith
  set s : ℝ := min 1 ((1 - α - β) / (1 - α - γ))
  have hs_pos : 0 < s := lt_min zero_lt_one (div_pos h1ab h1ag)
  have hs_le_one : s ≤ 1 := min_le_left _ _
  have hs_le_ratio : s ≤ (1 - α - β) / (1 - α - γ) := min_le_right _ _
  refine ⟨xStar, hfix, hsfix_eq, ξ * s, ⟨mul_pos hξ.1 hs_pos, ?_⟩, fun x ↦ ?_⟩
  · calc ξ * s ≤ ξ * 1 := mul_le_mul_of_nonneg_left hs_le_one hξ.1.le
      _ = ξ := mul_one ξ
      _ < 1 := hξ.2
  · have hden_le : (1 - α - γ) * (ξ * s) ≤ (1 - α - β) * ξ := by
      have hmul : (1 - α - γ) * s ≤ 1 - α - β := (le_div_iff₀' h1ag).mp hs_le_ratio
      calc (1 - α - γ) * (ξ * s) = ξ * ((1 - α - γ) * s) := by ring
        _ ≤ ξ * (1 - α - β) := mul_le_mul_of_nonneg_left hmul hξ.1.le
        _ = (1 - α - β) * ξ := by ring
    have hden_pos : 0 < (1 - α - γ) * (ξ * s) := mul_pos h1ag (mul_pos hξ.1 hs_pos)
    have hnum_nonneg : 0 ≤ (1 + γ) * L := mul_nonneg (by linarith) hL.le
    have hcoeff : (1 + γ) * L / ((1 - α - β) * ξ) ≤ (1 + γ) * L / ((1 - α - γ) * (ξ * s)) :=
      div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    exact (hretr x).trans (mul_le_mul_of_nonneg_right hcoeff Metric.infDist_nonneg)

/-! ### Data Dependence for Takahashi Admissible Perturbations -/

/-- Data dependence of the strict fixed-point problem $T(x) = \{x\}$ when the Takahashi admissible
perturbation $T_W$ satisfies the Ćirić contraction and gap-comparison hypotheses. -/
theorem thTW_dde {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤ L * Metric.infDist x (T x)) :
    HasDataDependence T :=
  th_dde (W.isAdmissiblePerturbMap hlam) hT hsfix hα hβ hγ hsum hcir hL hiii

/-- General $\Psi$-MP retraction-displacement and data-dependence estimates for a Takahashi
admissible perturbation $T_W$. -/
theorem thTW_condPicard {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T F : X → Set X}
    (hT : ∀ x, (T x).Nonempty) {xStar : X}
    (hsfixT : Function.strictMultivaluedFixedPoints T = {xStar}) {Ψ : ℝ → ℝ}
    (hTW : Metric.IsPsiMultivaluedPicard (takahashiAdmissiblePerturb W lam T) Ψ)
    {c : ℝ} (hc : 0 < c)
    (hcomp : ∀ x : X,
      Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤ c * Metric.infDist x (T x))
    {η : ℝ} (hη : 0 < η)
    (hTF : ∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η) :
    (∀ x : X, dist x xStar ≤ Ψ (c * Metric.infDist x (T x))) ∧
      ∀ yStar ∈ Function.strictMultivaluedFixedPoints F, dist xStar yStar ≤ Ψ (c * η) :=
  thCondPicard hT (W.isAdmissiblePerturbMap hlam) hsfixT hTW hc hcomp hη hTF

/-- Existential corollary of `thTW_condPicard` when $\mathrm{SFix}(F) \neq \emptyset$. -/
theorem thTW_condPicard_exists {X : Type*} [MetricSpace X]
    (W : Metric.TakahashiConvexStructure X) {lam : unitInterval} (hlam : (lam : ℝ) < 1)
    {T F : X → Set X} (hT : ∀ x, (T x).Nonempty) {xStar : X}
    (hsfixT : Function.strictMultivaluedFixedPoints T = {xStar})
    (hsfixF : (Function.strictMultivaluedFixedPoints F).Nonempty) {Ψ : ℝ → ℝ}
    (hTW : Metric.IsPsiMultivaluedPicard (takahashiAdmissiblePerturb W lam T) Ψ)
    {c : ℝ} (hc : 0 < c)
    (hcomp : ∀ x : X,
      Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤ c * Metric.infDist x (T x))
    {η : ℝ} (hη : 0 < η)
    (hTF : ∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η) :
    (∀ x : X, dist x xStar ≤ Ψ (c * Metric.infDist x (T x))) ∧
      ∃ yStar ∈ Function.strictMultivaluedFixedPoints F, dist xStar yStar ≤ Ψ (c * η) :=
  thCondPicard_exists hT (W.isAdmissiblePerturbMap hlam) hsfixT hsfixF hTW hc hcomp hη hTF

/-! ### Ulam–Hyers Stability for Takahashi Admissible Perturbations -/

/-- Explicit Ulam–Hyers stability bound for $T(x) = \{x\}$ with stability constant
$L(1 + \beta) / (1 - \alpha - \beta - \gamma)$ under a Takahashi admissible perturbation. -/
theorem thTW_uh_explicit {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤ L * Metric.infDist x (T x)) :
    ∀ ε > (0 : ℝ), ∀ y : X,
      Metric.infEDist y (T y) ≤ ENNReal.ofReal ε →
        ∃ xStar ∈ Function.strictMultivaluedFixedPoints T,
          dist y xStar ≤ L * (1 + β) / (1 - α - β - γ) * ε :=
  th_uh_explicit (W.isAdmissiblePerturbMap hlam) (fun x ↦ (hT x).1) hsfix hα hβ hγ hsum hcir hL hiii

/-- Ulam–Hyers stability of the strict fixed-point problem $T(x) = \{x\}$ with respect to a
Takahashi admissible perturbation. -/
theorem thTW_uh {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤ L * Metric.infDist x (T x)) :
    IsUlamHyersStable T :=
  th_uh (W.isAdmissiblePerturbMap hlam) (fun x ↦ (hT x).1) hsfix hα hβ hγ hsum hcir hL hiii

/-! ### Well-Posedness for Takahashi Admissible Perturbations -/

/-- Well-posedness of the strict fixed-point problem $T(x) = \{x\}$ from the gap comparison
$D(x, T_W(x)) \le L \, D(x, T(x))$ alone. -/
theorem thTW_wp {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤ L * Metric.infDist x (T x)) :
    IsWellPosedStrictFixedPt T :=
  th_wp_of_iii (W.isAdmissiblePerturbMap hlam) hT hsfix hα hβ hγ hsum hcir hL hiii

/-- Well-posedness of the strict fixed-point problem $T(x) = \{x\}$ from the singleton Hausdorff
comparison $H(T(x), \{x^*\}) \le l \, H(T_W(x), \{x^*\})$ alone. -/
theorem thTW_wp_of_ii {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hii : ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal l *
          Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x) {xStar}) :
    IsWellPosedStrictFixedPt T :=
  th_wp_of_ii (W.isAdmissiblePerturbMap hlam) hT hsfix hα hβ hγ hsum hcir hl hii

/-- Well-posedness of the strict fixed-point problem $T(x) = \{x\}$ assuming both comparisons
`(ii)` and `(iii)` as stated in Section 3.1. -/
theorem thTW_wp_of_ii_iii {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hii : ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal l *
          Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x) {xStar})
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤ L * Metric.infDist x (T x)) :
    IsWellPosedStrictFixedPt T := by
  rcases thTW_wp_of_ii W hlam hT hsfix hα hβ hγ hsum hcir hl hii with ⟨xStar, hsfix_eq, _⟩
  rcases thTW_wp W hlam hT hsfix hα hβ hγ hsum hcir hL hiii with ⟨yStar, hyStar_eq, hconv⟩
  have hyStar_eq' : yStar = xStar := by
    have hmem : yStar ∈ Function.strictMultivaluedFixedPoints T := by
      rw [hyStar_eq]
      exact Set.mem_singleton yStar
    simpa [hsfix_eq] using hmem
  exact ⟨xStar, hsfix_eq, hyStar_eq' ▸ hconv⟩

/-! ### Ostrowski Stability Property for Takahashi Admissible Perturbations -/

/-- Ostrowski stability of the strict fixed-point problem $T(x) = \{x\}$ deduced directly from the
singleton Hausdorff comparison $H(T(x), \{x^*\}) \le l \, H(T_W(x), \{x^*\})$, without assuming
or invoking any gap comparison `(iii)`. -/
theorem thTW_ostrowski {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hii : ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal l *
          Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x) {xStar}) :
    HasOstrowskiProperty T :=
  th_ostrowski_of_ii (W.isAdmissiblePerturbMap hlam) (fun x ↦ (hT x).1) hsfix hα hβ hγ hsum
    hcir hl hii

/-- Ostrowski stability of the strict fixed-point problem $T(x) = \{x\}$ under both comparisons
`(ii)` and `(iii)` as stated in Section 3.1 (the proof uses only `(ii)`). -/
theorem thTW_ostrowski_of_ii_iii {X : Type*} [MetricSpace X]
    (W : Metric.TakahashiConvexStructure X) {lam : unitInterval} (hlam : (lam : ℝ) < 1)
    {T : X → Set X} (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hii : ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal l *
          Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x) {xStar})
    {L : ℝ} (hL : 0 < L)
    (hiii : ∀ x : X,
      Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤ L * Metric.infDist x (T x)) :
    HasOstrowskiProperty T := by
  rcases thTW_part3_sharp W hlam hT hsfix hα hβ hγ hsum hcir hL hiii with
    ⟨xStar, _, hsfix_eq, _⟩
  rcases thTW_ostrowski W hlam hT hsfix hα hβ hγ hsum hcir hl hii with
    ⟨yStar, hyStar_eq, hconv⟩
  have hyStar_eq' : yStar = xStar := by
    have hmem : yStar ∈ Function.strictMultivaluedFixedPoints T := by
      rw [hyStar_eq]
      exact Set.mem_singleton yStar
    simpa [hsfix_eq] using hmem
  exact ⟨xStar, hsfix_eq, hyStar_eq' ▸ hconv⟩

/-! ### Quasi-Contraction Condition for Takahashi Admissible Perturbations -/

/-- Repaired quasi-contraction theorem for a Takahashi admissible perturbation: if $T_W$ satisfies
the Ćirić contraction condition with $\mathrm{SFix}(T) \neq \emptyset$ and the singleton
Hausdorff comparison `(ii)` ($H(T(x), \{x^*\}) \le l \, H(T_W(x), \{x^*\})$ for some
$l \in (0, 1)$), then $T$ is a multivalued quasi-contraction. (Condition `(iii)` alone does not
imply quasi-contractivity, as refuted in `Counterexamples.lean`.) -/
theorem thTW_strongQC {X : Type*} [MetricSpace X] (W : Metric.TakahashiConvexStructure X)
    {lam : unitInterval} (hlam : (lam : ℝ) < 1) {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X,
      Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x)
          (takahashiAdmissiblePerturb W lam T y) ≤
        ENNReal.ofReal α * edist x y +
          ENNReal.ofReal β * Metric.infEDist x (takahashiAdmissiblePerturb W lam T y) +
          ENNReal.ofReal γ * Metric.infEDist y (takahashiAdmissiblePerturb W lam T x))
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hii : ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal l *
          Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x) {xStar}) :
    Metric.IsMultivaluedQuasiContraction T :=
  thstrongQC (W.isAdmissiblePerturbMap hlam) (fun x ↦ (hT x).1) hsfix hα hβ hγ hsum hcir hl hii

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness for Condition `(ii)` and `Ψ`-MP -/

/-- Unconditional non-degenerate multivalued witness on $\mathbb{R}$ (`T(x) = [-|x|/4, |x|/4]`,
`W = TakahashiConvexStructure.ofNormedSpace ℝ`, `λ = 3/4`, `F(x) = [1 - |x - 1|/4, 1 + |x - 1|/4]`):
simultaneously witnesses nontrivial set values, `SFix(T) = {0}`, `SFix(F) = {1}`, Ćirić
contractivity of `T_W`, condition `(ii)`, weak condition `(ii)`, condition `(iii)`, and bounded
perturbation `H(T x, F x) ≤ 5/4`, thereby jointly instantiating `th55tg_part2`, `th_wp_of_ii`,
`th_ostrowski_of_ii`, `th_ostrowski_of_ii_iii`, `thstrongQC`, `remark_weakQC`,
`thCondPicard_exists`, `thTW_part2`, `thTW_wp_of_ii`, `thTW_wp_of_ii_iii`, `thTW_ostrowski`,
`thTW_ostrowski_of_ii_iii`, `thTW_strongQC`, and `thTW_condPicard_exists`. -/
theorem joint_condition_ii_witness :
    let W := Metric.TakahashiConvexStructure.ofNormedSpace ℝ
    let lam : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
    let T : ℝ → Set ℝ := fun x ↦ Set.Icc (-|x| / 4) (|x| / 4)
    let F : ℝ → Set ℝ := fun x ↦ Set.Icc (1 - |x - 1| / 4) (1 + |x - 1| / 4)
    (T (4 : ℝ)).Nontrivial ∧
      (F (5 : ℝ)).Nontrivial ∧
      (∀ x : ℝ, (T x).Nonempty ∧ IsClosed (T x)) ∧
      Function.strictMultivaluedFixedPoints T = {0} ∧
      Function.strictMultivaluedFixedPoints F = {1} ∧
      Metric.IsMultivaluedCiricWith (13 / 16) 0 0 (takahashiAdmissiblePerturb W lam T) ∧
      (∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : ℝ,
        Metric.hausdorffEDist (T x) {xStar} ≤
          ENNReal.ofReal (1 / 2) *
            Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x) {xStar}) ∧
      (∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : ℝ,
        Metric.infEDist xStar (T x) ≤
          ENNReal.ofReal (1 / 2) *
            Metric.infEDist xStar (takahashiAdmissiblePerturb W lam T x)) ∧
      (∀ x : ℝ,
        Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤
          (1 / 2) * Metric.infDist x (T x)) ∧
      (∀ x : ℝ, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal (5 / 4)) := by
  intro W lam T F
  have hG_eq : ∀ x y : ℝ, W.combo x y lam = (3 / 4 : ℝ) * x + (1 / 4 : ℝ) * y := fun x y ↦ by
    dsimp [W, lam]
    ring
  have hTW_eq : ∀ x : ℝ, takahashiAdmissiblePerturb W lam T x =
      Set.Icc ((3 / 4 : ℝ) * x - |x| / 16) ((3 / 4 : ℝ) * x + |x| / 16) := fun x ↦ by
    ext z
    rw [mem_takahashiAdmissiblePerturb_iff]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      rw [hG_eq]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hz1, hz2⟩
      refine ⟨4 * (z - (3 / 4 : ℝ) * x), ⟨by linarith, by linarith⟩, ?_⟩
      rw [hG_eq]; ring
  have hT_ne : ∀ x : ℝ, (T x).Nonempty := fun x ↦
    ⟨0, by dsimp [T]; constructor <;> linarith [abs_nonneg x]⟩
  have hT_zero_mem : ∀ x : ℝ, (0 : ℝ) ∈ T x := fun x ↦ by
    dsimp [T]; constructor <;> linarith [abs_nonneg x]
  have hTW_ne : ∀ x : ℝ, (takahashiAdmissiblePerturb W lam T x).Nonempty :=
    fun x ↦ ⟨W.combo x 0 lam, mem_takahashiAdmissiblePerturb_iff.mpr ⟨0, hT_zero_mem x, rfl⟩⟩
  have hIcc_proj : ∀ {a₁ b₁ a₂ b₂ u : ℝ}, a₂ ≤ b₂ → u ∈ Set.Icc a₁ b₁ →
      ∃ v ∈ Set.Icc a₂ b₂, dist u v ≤ max |a₁ - a₂| |b₁ - b₂| := by
    intro a₁ b₁ a₂ b₂ u hab₂ hu
    refine ⟨min b₂ (max a₂ u), ⟨le_min hab₂ (le_max_left _ _), min_le_left _ _⟩, ?_⟩
    rw [Real.dist_eq]
    rcases le_total u a₂ with hua | hau
    · rw [max_eq_left hua, min_eq_right hab₂, abs_of_nonpos (sub_nonpos.mpr hua)]
      refine le_max_of_le_left ?_
      rw [abs_of_nonpos (by linarith [hu.1])]
      linarith [hu.1]
    · rw [max_eq_right hau]
      rcases le_total b₂ u with hbu | hub
      · rw [min_eq_left hbu, abs_of_nonneg (sub_nonneg.mpr hbu)]
        refine le_max_of_le_right ?_
        rw [abs_of_nonneg (by linarith [hu.2])]
        linarith [hu.2]
      · rw [min_eq_right hub, sub_self, abs_zero]
        exact le_max_of_le_left (abs_nonneg _)
  have hIcc_hd : ∀ {a₁ b₁ a₂ b₂ : ℝ}, a₁ ≤ b₁ → a₂ ≤ b₂ →
      Metric.hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) ≤ max |a₁ - a₂| |b₁ - b₂| := by
    intro a₁ b₁ a₂ b₂ hab₁ hab₂
    refine Metric.hausdorffDist_le_of_mem_dist (le_max_of_le_left (abs_nonneg _))
      (fun u hu ↦ hIcc_proj hab₂ hu) fun v hv ↦ ?_
    rcases hIcc_proj hab₁ hv with ⟨u, hu, hdist⟩
    rw [abs_sub_comm a₂ a₁, abs_sub_comm b₂ b₁] at hdist
    exact ⟨u, hu, by simpa only [dist_comm v u] using hdist⟩
  have hsfixT : Function.strictMultivaluedFixedPoints T = {0} := by
    ext x
    simp only [Function.mem_strictMultivaluedFixedPoints, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h0 : (0 : ℝ) ∈ ({x} : Set ℝ) := by rw [← hx]; exact hT_zero_mem x
      exact (Set.mem_singleton_iff.mp h0).symm
    · rintro rfl
      ext y
      simp [T, le_antisymm_iff]
  have hsfixF : Function.strictMultivaluedFixedPoints F = {1} := by
    ext x
    simp only [Function.mem_strictMultivaluedFixedPoints, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h1 : (1 : ℝ) ∈ ({x} : Set ℝ) := by
        rw [← hx]; dsimp [F]; constructor <;> linarith [abs_nonneg (x - 1)]
      exact (Set.mem_singleton_iff.mp h1).symm
    · rintro rfl
      ext y
      simp [F, le_antisymm_iff]
  have hT_hd0 : ∀ x : ℝ, Metric.hausdorffDist (T x) {0} = |x| / 4 := fun x ↦ by
    have hfin : Metric.hausdorffEDist (T x) {0} ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hT_ne x) (Set.singleton_nonempty 0)
        (Metric.isBounded_Icc _ _) Bornology.isBounded_singleton
    refine le_antisymm ?_ ?_
    · refine Metric.hausdorffDist_le_of_mem_dist (by positivity)
        (fun u hu ↦ ⟨0, Set.mem_singleton 0, by
          rw [Real.dist_eq, sub_zero]
          exact abs_le.mpr ⟨by linarith [hu.1], hu.2⟩⟩)
        (fun v hv ↦ ⟨0, hT_zero_mem x, by
          rw [Set.mem_singleton_iff.mp hv, Real.dist_eq, sub_zero, abs_zero]
          positivity⟩)
    · have hmem : |x| / 4 ∈ T x := ⟨by linarith [abs_nonneg x], le_rfl⟩
      calc |x| / 4 = Metric.infDist (|x| / 4) {0} := by
            rw [Metric.infDist_singleton, Real.dist_eq, sub_zero,
              abs_of_nonneg (div_nonneg (abs_nonneg x) (by norm_num))]
        _ ≤ Metric.hausdorffDist (T x) {0} := Metric.infDist_le_hausdorffDist_of_mem hmem hfin
  have hTW_hd0 : ∀ x : ℝ,
      (1 / 2 : ℝ) * |x| ≤ Metric.hausdorffDist (takahashiAdmissiblePerturb W lam T x) {0} := by
    intro x
    have hfin : Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x) {0} ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hTW_ne x) (Set.singleton_nonempty 0)
        (by rw [hTW_eq x]; exact Metric.isBounded_Icc _ _) Bornology.isBounded_singleton
    by_cases hx : 0 ≤ x
    · have hmem : (13 / 16 : ℝ) * x ∈ takahashiAdmissiblePerturb W lam T x := by
        rw [hTW_eq x, abs_of_nonneg hx]
        exact ⟨by linarith, by linarith⟩
      calc (1 / 2 : ℝ) * |x|
          = (1 / 2 : ℝ) * x := by rw [abs_of_nonneg hx]
        _ ≤ (13 / 16 : ℝ) * x := by linarith
        _ = Metric.infDist ((13 / 16 : ℝ) * x) {0} := by
            rw [Metric.infDist_singleton, Real.dist_eq, sub_zero,
              abs_of_nonneg (mul_nonneg (by norm_num) hx)]
        _ ≤ Metric.hausdorffDist (takahashiAdmissiblePerturb W lam T x) {0} :=
            Metric.infDist_le_hausdorffDist_of_mem hmem hfin
    · push Not at hx
      have hmem : (13 / 16 : ℝ) * x ∈ takahashiAdmissiblePerturb W lam T x := by
        rw [hTW_eq x, abs_of_neg hx]
        exact ⟨by linarith, by linarith⟩
      calc (1 / 2 : ℝ) * |x|
          = -(1 / 2 : ℝ) * x := by rw [abs_of_neg hx]; ring
        _ ≤ -(13 / 16 : ℝ) * x := by linarith
        _ = Metric.infDist ((13 / 16 : ℝ) * x) {0} := by
            rw [Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_neg (by nlinarith)]
            ring
        _ ≤ Metric.hausdorffDist (takahashiAdmissiblePerturb W lam T x) {0} :=
            Metric.infDist_le_hausdorffDist_of_mem hmem hfin
  have hii_real : ∀ x : ℝ,
      Metric.hausdorffDist (T x) {0} ≤
        (1 / 2 : ℝ) * Metric.hausdorffDist (takahashiAdmissiblePerturb W lam T x) {0} := by
    intro x
    rw [hT_hd0 x]
    linarith [hTW_hd0 x]
  refine ⟨⟨-1, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
    ⟨0, ⟨by norm_num, by norm_num⟩, 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
    fun x ↦ ⟨hT_ne x, isClosed_Icc⟩, hsfixT, hsfixF, ?_, ?_, ?_, ?_, ?_⟩
  · refine Metric.isMultivaluedCiricWith_of_hausdorffDist hTW_ne ?_ (by norm_num) le_rfl le_rfl
      (by norm_num) fun x y ↦ ?_
    · intro x y
      rw [hTW_eq x, hTW_eq y]
      exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        ⟨(3 / 4 : ℝ) * x, by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩
        ⟨(3 / 4 : ℝ) * y, by linarith [abs_nonneg y], by linarith [abs_nonneg y]⟩
        (Metric.isBounded_Icc _ _) (Metric.isBounded_Icc _ _)
    · simp only [zero_mul, add_zero]
      rw [hTW_eq x, hTW_eq y]
      have hlo : |(3 / 4 : ℝ) * x - |x| / 16 - ((3 / 4 : ℝ) * y - |y| / 16)| ≤
          (13 / 16 : ℝ) * dist x y := by
        rw [Real.dist_eq,
          show (3 / 4 : ℝ) * x - |x| / 16 - ((3 / 4 : ℝ) * y - |y| / 16) =
            (3 / 4 : ℝ) * (x - y) - (|x| - |y|) / 16 by ring]
        have h1 : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
        calc |(3 / 4 : ℝ) * (x - y) - (|x| - |y|) / 16|
            ≤ |(3 / 4 : ℝ) * (x - y)| + |(|x| - |y|) / 16| := abs_sub _ _
          _ = (3 / 4 : ℝ) * |x - y| + |(|x| - |y|)| / 16 := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
                abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
          _ ≤ (3 / 4 : ℝ) * |x - y| + |x - y| / 16 := by linarith
          _ = (13 / 16 : ℝ) * |x - y| := by ring
      have hhi : |(3 / 4 : ℝ) * x + |x| / 16 - ((3 / 4 : ℝ) * y + |y| / 16)| ≤
          (13 / 16 : ℝ) * dist x y := by
        rw [Real.dist_eq,
          show (3 / 4 : ℝ) * x + |x| / 16 - ((3 / 4 : ℝ) * y + |y| / 16) =
            (3 / 4 : ℝ) * (x - y) + (|x| - |y|) / 16 by ring]
        have h1 : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
        calc |(3 / 4 : ℝ) * (x - y) + (|x| - |y|) / 16|
            ≤ |(3 / 4 : ℝ) * (x - y)| + |(|x| - |y|) / 16| := abs_add_le _ _
          _ = (3 / 4 : ℝ) * |x - y| + |(|x| - |y|)| / 16 := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
                abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
          _ ≤ (3 / 4 : ℝ) * |x - y| + |x - y| / 16 := by linarith
          _ = (13 / 16 : ℝ) * |x - y| := by ring
      exact (hIcc_hd (by linarith [abs_nonneg x]) (by linarith [abs_nonneg y])).trans
        (max_le hlo hhi)
  · intro xStar hxStar x
    have hxStar_eq : xStar = 0 := by simpa [hsfixT] using hxStar
    subst hxStar_eq
    have hfin1 : Metric.hausdorffEDist (T x) {0} ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hT_ne x) (Set.singleton_nonempty 0)
        (Metric.isBounded_Icc _ _) Bornology.isBounded_singleton
    have hfin2 : Metric.hausdorffEDist (takahashiAdmissiblePerturb W lam T x) {0} ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hTW_ne x) (Set.singleton_nonempty 0)
        (by rw [hTW_eq x]; exact Metric.isBounded_Icc _ _) Bornology.isBounded_singleton
    have hle := ENNReal.ofReal_le_ofReal (hii_real x)
    rwa [Metric.hausdorffDist, ENNReal.ofReal_toReal hfin1,
      ENNReal.ofReal_mul (by norm_num),
      Metric.hausdorffDist, ENNReal.ofReal_toReal hfin2] at hle
  · intro xStar hxStar x
    have hxStar_eq : xStar = 0 := by simpa [hsfixT] using hxStar
    subst hxStar_eq
    rw [Metric.infEDist_zero_of_mem (hT_zero_mem x)]
    exact bot_le
  · intro x
    have h1 : Metric.infDist x (takahashiAdmissiblePerturb W lam T x) ≤ (1 / 4 : ℝ) * |x| := by
      have hmem : (3 / 4 : ℝ) * x ∈ takahashiAdmissiblePerturb W lam T x := by
        rw [hTW_eq x]; exact ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩
      calc Metric.infDist x (takahashiAdmissiblePerturb W lam T x)
          ≤ dist x ((3 / 4 : ℝ) * x) := Metric.infDist_le_dist_of_mem hmem
        _ = (1 / 4 : ℝ) * |x| := by
            rw [Real.dist_eq, show x - (3 / 4 : ℝ) * x = (1 / 4 : ℝ) * x by ring,
              abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have h2 : (3 / 4 : ℝ) * |x| ≤ Metric.infDist x (T x) := by
      refine (Metric.le_infDist (hT_ne x)).mpr fun z ⟨hz1, hz2⟩ ↦ ?_
      rw [Real.dist_eq]
      have hz_abs : |z| ≤ |x| / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [abs_sub_abs_le_abs_sub x z]
    linarith [abs_nonneg x]
  · intro x
    have hF_ne : (F x).Nonempty := ⟨1, by dsimp [F]; constructor <;> linarith [abs_nonneg (x - 1)]⟩
    have hfin : Metric.hausdorffEDist (T x) (F x) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hT_ne x) hF_ne
        (Metric.isBounded_Icc _ _) (Metric.isBounded_Icc _ _)
    have hlo : |-|x| / 4 - (1 - |x - 1| / 4)| ≤ 5 / 4 := by
      rw [show -|x| / 4 - (1 - |x - 1| / 4) = -1 + (|x - 1| - |x|) / 4 by ring]
      have habs : |(|x - 1| - |x|) / 4| ≤ 1 / 4 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        have h1 : |(|x - 1| - |x|)| ≤ 1 := by
          simpa using abs_abs_sub_abs_le_abs_sub (x - 1) x
        linarith
      have htri : |-1 + (|x - 1| - |x|) / 4| ≤ |-1| + |(|x - 1| - |x|) / 4| := abs_add_le _ _
      rw [abs_neg, abs_one] at htri
      linarith
    have hhi : |(|x| / 4) - (1 + |x - 1| / 4)| ≤ 5 / 4 := by
      rw [show |x| / 4 - (1 + |x - 1| / 4) = -1 + (|x| - |x - 1|) / 4 by ring]
      have habs : |(|x| - |x - 1|) / 4| ≤ 1 / 4 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        have h1 : |(|x| - |x - 1|)| ≤ 1 := by
          simpa using abs_abs_sub_abs_le_abs_sub x (x - 1)
        linarith
      have htri : |-1 + (|x| - |x - 1|) / 4| ≤ |-1| + |(|x| - |x - 1|) / 4| := abs_add_le _ _
      rw [abs_neg, abs_one] at htri
      linarith
    have hhd : Metric.hausdorffDist (T x) (F x) ≤ 5 / 4 :=
      (hIcc_hd (by linarith [abs_nonneg x]) (by linarith [abs_nonneg (x - 1)])).trans
        (max_le hlo hhi)
    have hle := ENNReal.ofReal_le_ofReal hhd
    rwa [Metric.hausdorffDist, ENNReal.ofReal_toReal hfin] at hle

end Papers.arxiv_2510_26896
