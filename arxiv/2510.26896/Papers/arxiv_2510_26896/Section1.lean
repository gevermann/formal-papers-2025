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

public import PaperLib.Topology.FixedPoint.MultivaluedPicard

/-!
# Section 1: Introduction, Terminology, and Ćirić Preliminaries

This module formalizes Section 1 and the Terminology and notations section of Cristina Gheorghe,
"Admissible perturbations of a multivalued Picard operator: Ćirić contraction condition; fixed point
and stability results" (`arXiv:2510.26896`), excluding Example 1 (which is treated separately).

## Main declarations

- `Papers.«arxiv-2510.26896».convex_affine_isAdmissiblePerturbMap`,
  `Papers.«arxiv-2510.26896».convex_affine_admissiblePerturb_eq`,
  `Papers.«arxiv-2510.26896».coe_image_convex_affine_admissiblePerturb`,
  `Papers.«arxiv-2510.26896».mem_convex_affine_admissiblePerturb_iff`:
  affine convex admissible perturbation maps and pointwise image characterization.
- `Papers.«arxiv-2510.26896».lema1`: invariance of fixed-point and strict fixed-point sets
  under admissible perturbations.
- `Papers.«arxiv-2510.26896».operatorGraph`, `Papers.«arxiv-2510.26896».operatorGraph_def`,
  `Papers.«arxiv-2510.26896».mem_operatorGraph_iff`: graph $\mathrm{Graph}(T)$ of a multivalued
  operator.
- `Papers.«arxiv-2510.26896».excessEDist`, `Papers.«arxiv-2510.26896».excessEDist_def`,
  `Papers.«arxiv-2510.26896».excessEDist_le_iff`,
  `Papers.«arxiv-2510.26896».hausdorffEDist_eq_sup_excessEDist`: excess functional $e(A, B)$
  and Pompeiu–Hausdorff decomposition.
- `Papers.«arxiv-2510.26896».setInfDist_le_dist_of_mem`,
  `Papers.«arxiv-2510.26896».le_setInfDist`: gap functional $D(A, B)$ bounds.
- `Papers.«arxiv-2510.26896».th55`, `Papers.«arxiv-2510.26896».lemmaProof`: multivalued Ćirić
  strict fixed-point, iteration convergence, retraction–displacement, and quasi-contractive
  singleton estimates.

## Source correspondence

- Section 1 (`\label{d0}`, `\label{tg}`, affine convex example, `\label{lema1}`):
  `Function.IsAdmissiblePerturbMap` and `Function.admissiblePerturb` (from
  `PaperLib.Topology.FixedPoint.MultivaluedPicard`), `convex_affine_isAdmissiblePerturbMap`,
  `convex_affine_admissiblePerturb_eq`, `lema1`.
- Terminology and notations (`\mathrm{Fix}(T)`, `\mathrm{SFix}(T)`, `\mathrm{Graph}(T)`, gap
  functional $D$, excess functional $e$, Pompeiu–Hausdorff functional $H$, multivalued Picard
  and strong retraction–displacement conditions): `Function.multivaluedFixedPoints`,
  `Function.strictMultivaluedFixedPoints`, `operatorGraph`, `Metric.setInfDist`,
  `setInfDist_le_dist_of_mem`, `le_setInfDist`, `excessEDist`,
  `hausdorffEDist_eq_sup_excessEDist`, `Metric.IsMultivaluedPicard`,
  `Metric.IsPsiMultivaluedPicard`.
- Preliminary Ćirić theorem and corollary (`\label{th55}`, `\label{lemmaProof}`):
  `th55`, `lemmaProof`.

## Formalization notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2510_26896

/-! ### Admissible Perturbations and Fixed-Point Invariance -/

/-- On a convex subset $X$ of a real vector space with parameter $\lambda \in (0, 1)$, the
affine combination $(x, y) \mapsto \lambda x + (1 - \lambda) y$ defines an admissible
perturbation map on $X$. -/
theorem convex_affine_isAdmissiblePerturbMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    {X : Set V} (hX : Convex ℝ X) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    Function.IsAdmissiblePerturbMap (fun x y : X ↦
      (⟨lam • (x : V) + (1 - lam) • (y : V),
        hX x.2 y.2 hlam.1.le (sub_nonneg.mpr hlam.2.le) (add_sub_cancel lam 1)⟩ : X)) :=
  hX.isAdmissiblePerturbMap_affine hlam.1.le hlam.2

/-- The admissible perturbation of a multivalued operator $T$ on a convex subset $X$ by the
affine combination $(x, y) \mapsto \lambda x + (1 - \lambda) y$ equals the pointwise affine
image of $T(x)$. -/
theorem convex_affine_admissiblePerturb_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {X : Set V} (hX : Convex ℝ X) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (T : X → Set X) (x : X) :
    Function.admissiblePerturb
        (fun a b : X ↦
          (⟨lam • (a : V) + (1 - lam) • (b : V),
            hX a.2 b.2 hlam.1.le (sub_nonneg.mpr hlam.2.le) (add_sub_cancel lam 1)⟩ : X))
        T x =
      (fun y : X ↦
        (⟨lam • (x : V) + (1 - lam) • (y : V),
          hX x.2 y.2 hlam.1.le (sub_nonneg.mpr hlam.2.le) (add_sub_cancel lam 1)⟩ : X)) '' T x :=
  Function.admissiblePerturb_def _ T x

/-- Ambient vector-space image formula for the affine convex admissible perturbation: coercing
$T_G(x)$ to $V$ gives $\{\lambda x + (1 - \lambda) y \mid y \in T(x)\}$. -/
theorem coe_image_convex_affine_admissiblePerturb {V : Type*} [AddCommGroup V] [Module ℝ V]
    {X : Set V} (hX : Convex ℝ X) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (T : X → Set X) (x : X) :
    ((↑) : X → V) '' Function.admissiblePerturb
        (fun a b : X ↦
          (⟨lam • (a : V) + (1 - lam) • (b : V),
            hX a.2 b.2 hlam.1.le (sub_nonneg.mpr hlam.2.le) (add_sub_cancel lam 1)⟩ : X))
        T x =
      (fun v : V ↦ lam • (x : V) + (1 - lam) • v) '' (((↑) : X → V) '' T x) := by
  rw [convex_affine_admissiblePerturb_eq hX hlam T x, ← Set.image_comp, ← Set.image_comp]
  rfl

/-- Membership characterization for the affine convex admissible perturbation $T_G(x)$. -/
lemma mem_convex_affine_admissiblePerturb_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {X : Set V} (hX : Convex ℝ X) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {T : X → Set X} {x z : X} :
    z ∈ Function.admissiblePerturb
        (fun a b : X ↦
          (⟨lam • (a : V) + (1 - lam) • (b : V),
            hX a.2 b.2 hlam.1.le (sub_nonneg.mpr hlam.2.le) (add_sub_cancel lam 1)⟩ : X))
        T x ↔
      ∃ y ∈ T x, (z : V) = lam • (x : V) + (1 - lam) • (y : V) := by
  rw [Function.mem_admissiblePerturb_iff]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ (congrArg Subtype.val h).symm, fun h ↦ Subtype.ext h.symm⟩

/-- Invariance of both fixed points and strict fixed points under an admissible perturbation:
$\mathrm{Fix}(T_G) = \mathrm{Fix}(T)$ and $\mathrm{SFix}(T_G) = \mathrm{SFix}(T)$. -/
theorem lema1 {X : Type*} {G : X → X → X} (hG : Function.IsAdmissiblePerturbMap G)
    (T : X → Set X) :
    Function.multivaluedFixedPoints (Function.admissiblePerturb G T) =
        Function.multivaluedFixedPoints T ∧
      Function.strictMultivaluedFixedPoints (Function.admissiblePerturb G T) =
        Function.strictMultivaluedFixedPoints T :=
  ⟨hG.multivaluedFixedPoints_eq T, hG.strictMultivaluedFixedPoints_eq T⟩

/-! ### Graph, Excess, and Gap Functionals -/

/-- The graph $\mathrm{Graph}(T) = \{(x, y) \in X \times X \mid y \in T(x)\}$ of a multivalued
operator $T : X \to \mathcal{P}(X)$. -/
def operatorGraph {X : Type*} (T : X → Set X) : Set (X × X) :=
  {p | p.2 ∈ T p.1}

/-- Definitional unfolding of `operatorGraph`. -/
lemma operatorGraph_def {X : Type*} (T : X → Set X) :
    operatorGraph T = {p | p.2 ∈ T p.1} := rfl

/-- Membership characterization for `operatorGraph`. -/
@[simp, grind =]
lemma mem_operatorGraph_iff {X : Type*} {T : X → Set X} {p : X × X} :
    p ∈ operatorGraph T ↔ p.2 ∈ T p.1 := Iff.rfl

/-- The extended excess functional $e(A, B) = \sup_{a \in A} \widehat{D}(a, B)$ of $A$ over $B$
in a pseudo-emetric space. -/
noncomputable def excessEDist {X : Type*} [PseudoEMetricSpace X] (A B : Set X) : ℝ≥0∞ :=
  ⨆ a ∈ A, Metric.infEDist a B

/-- Definitional unfolding of `excessEDist`. -/
lemma excessEDist_def {X : Type*} [PseudoEMetricSpace X] (A B : Set X) :
    excessEDist A B = ⨆ a ∈ A, Metric.infEDist a B := rfl

/-- Characterization of an upper bound on the extended excess functional $e(A, B)$. -/
lemma excessEDist_le_iff {X : Type*} [PseudoEMetricSpace X] {A B : Set X} {r : ℝ≥0∞} :
    excessEDist A B ≤ r ↔ ∀ a ∈ A, Metric.infEDist a B ≤ r := by
  rw [excessEDist_def, iSup₂_le_iff]

/-- Decomposition of the extended Pompeiu–Hausdorff distance as the supremum of the two directed
excesses: $\widehat{d}_{\mathrm{H}}(A, B) = \max\{e(A, B), e(B, A)\}$. -/
theorem hausdorffEDist_eq_sup_excessEDist {X : Type*} [PseudoEMetricSpace X] (A B : Set X) :
    Metric.hausdorffEDist A B = excessEDist A B ⊔ excessEDist B A := by
  rw [Metric.hausdorffEDist_def, excessEDist_def, excessEDist_def]

/-- Upper bound for the real set-to-set gap functional: $D(A, B) \le d(a, b)$ whenever
$a \in A$ and $b \in B$. -/
theorem setInfDist_le_dist_of_mem {X : Type*} [PseudoMetricSpace X] {A B : Set X} {a b : X}
    (ha : a ∈ A) (hb : b ∈ B) : Metric.setInfDist A B ≤ dist a b :=
  Metric.setInfDist_le_dist ha hb

/-- Lower-bound characterization for the real set-to-set gap functional between nonempty sets:
$r \le D(A, B) \iff \forall a \in A, \forall b \in B,\, r \le d(a, b)$. -/
theorem le_setInfDist {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ} :
    r ≤ Metric.setInfDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, r ≤ dist a b :=
  Metric.le_setInfDist_iff hA hB

/-! ### Multivalued Ćirić Fixed-Point Preliminaries -/

/-- Multivalued Ćirić fixed-point, iteration, and retraction–displacement principle: a
nonempty-closed-valued Ćirić operator on a metric space with a strict fixed point has
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{x^*\}$, convergent set-valued iterates
$T^n(x) \xrightarrow{H} \{x^*\}$, and a linear retraction–displacement estimate. -/
theorem th55 {X : Type*} [MetricSpace X] {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X, Metric.hausdorffEDist (T x) (T y) ≤
      ENNReal.ofReal α * edist x y + ENNReal.ofReal β * Metric.infEDist x (T y) +
        ENNReal.ofReal γ * Metric.infEDist y (T x)) :
    ∃ xStar : X,
      Function.multivaluedFixedPoints T = {xStar} ∧
      Function.strictMultivaluedFixedPoints T = {xStar} ∧
      (∀ x : X, Filter.Tendsto
        (fun n ↦ Metric.hausdorffEDist (Function.setValuedIter T n x) {xStar})
        Filter.atTop (nhds 0)) ∧
      (∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X,
        dist x xStar ≤ (1 + γ) / ((1 - α - β) * ξ) * Metric.infDist x (T x)) := by
  have hciric : Metric.IsMultivaluedCiricWith α β γ T :=
    Metric.isMultivaluedCiricWith_iff.mpr ⟨fun x ↦ (hT x).1, hα, hβ, hγ, hsum, hcir⟩
  rcases hsfix with ⟨xStar, hxStar⟩
  exact ⟨xStar,
    hciric.multivaluedFixedPoints_eq_singleton hxStar,
    hciric.strictMultivaluedFixedPoints_eq_singleton hxStar,
    hciric.tendsto_setValuedIter hxStar,
    hciric.retraction_displacement hxStar⟩

/-- Quasi-contractive singleton estimate for a multivalued Ćirić operator: if $T$ satisfies the
Ćirić contraction condition and $\mathrm{SFix}(T) \neq \emptyset$, then
$\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{x^*\}$ and
$H(T(x), \{x^*\}) \le \frac{\alpha + \beta}{1 - \gamma} d(x, x^*)$ in both extended and
real-valued Hausdorff distances. -/
theorem lemmaProof {X : Type*} [MetricSpace X] {T : X → Set X}
    (hT : ∀ x, (T x).Nonempty ∧ IsClosed (T x))
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hcir : ∀ x y : X, Metric.hausdorffEDist (T x) (T y) ≤
      ENNReal.ofReal α * edist x y + ENNReal.ofReal β * Metric.infEDist x (T y) +
        ENNReal.ofReal γ * Metric.infEDist y (T x)) :
    ∃ xStar : X,
      Function.strictMultivaluedFixedPoints T = {xStar} ∧
      Function.multivaluedFixedPoints T = {xStar} ∧
      (∀ x : X, Metric.hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal ((α + β) / (1 - γ)) * edist x xStar) ∧
      (∀ x : X, Metric.hausdorffDist (T x) {xStar} ≤ (α + β) / (1 - γ) * dist x xStar) := by
  have hciric : Metric.IsMultivaluedCiricWith α β γ T :=
    Metric.isMultivaluedCiricWith_iff.mpr ⟨fun x ↦ (hT x).1, hα, hβ, hγ, hsum, hcir⟩
  rcases hsfix with ⟨xStar, hxStar⟩
  have h1γ : 0 < 1 - γ := by linarith
  have hk0 : 0 ≤ (α + β) / (1 - γ) := div_nonneg (add_nonneg hα hβ) h1γ.le
  refine ⟨xStar,
    hciric.strictMultivaluedFixedPoints_eq_singleton hxStar,
    hciric.multivaluedFixedPoints_eq_singleton hxStar,
    fun x ↦ hciric.hausdorffEDist_singleton_le hxStar x,
    fun x ↦ ?_⟩
  have hed := hciric.hausdorffEDist_singleton_le hxStar x
  rw [edist_dist, ← ENNReal.ofReal_mul hk0] at hed
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hk0 dist_nonneg) hed

end Papers.arxiv_2510_26896
