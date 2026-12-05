module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Construction of
   graph-directed invariant sets of weak contractions on semi-metric spaces", arXiv:2503.23423,
   https://arxiv.org/abs/2503.23423, DOI: https://doi.org/10.1007/s00010-025-01189-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23423.SemimetricPreliminaries

/-!
# Hyperspaces, Hausdorff–Pompeiu Premetrics, Product Spaces, and Graph-Directed Operators

This module formalizes Subsections 2.4–2.5 (together with the graph-directed set operator and
invariance framework from Section 1.1) of Kazuki Okamura, *Construction of graph-directed
invariant sets of weak contractions on semi-metric spaces* (`arXiv:2503.23423v2`).

## Main declarations

- `Metric.SemimetricBoundedSet`, `Metric.SemimetricClosedBoundedSet`,
  `Metric.SemimetricCompactSet`, `Metric.IsSemimetricCompact.isSemimetricBounded`,
  `Metric.SemimetricCompactSet.toSemimetricClosedBoundedSet`: the hyperspaces $\mathcal{F}(X)$,
  $\overline{\mathcal{F}}(X)$, and $\mathcal{K}(X)$ with their canonical inclusions.
- `Metric.semimetricHausdorffEDist`, `Metric.semimetricHausdorffDist`,
  `Metric.isSymmetricPremetric_semimetricHausdorffDist`,
  `Metric.semimetricTriangleModulus_semimetricHausdorffDist_le`,
  `Metric.isNormalPremetric_semimetricHausdorffDist`,
  `Metric.isRegularPremetric_semimetricHausdorffDist`,
  `Metric.isSemimetric_semimetricHausdorffDist`: the Hausdorff–Pompeiu distance $d_{HP}$, its
  normal and regular premetric structure on $\mathcal{F}(X)$, and its semimetric structure on
  $\overline{\mathcal{F}}(X)$.
- `Metric.nonempty_and_bounded_iUnion_image`, `Metric.semimetricHausdorffDist_iUnion_image_le`:
  action and Hausdorff–Pompeiu contraction inequality for finite families of right-continuous
  $\varphi_i$-contractions on $\mathcal{F}(X)$.
- `Metric.ThreeBlock`, `Metric.threeBlockDist`, `Metric.PosNeOneReal`,
  `Metric.posNeOneHalfAddOne`: sharpness counterexamples under standard Lean axioms for the
  omitted normality hypothesis on $\mathcal{F}(X)$ and non-preservation of closed sets under
  contractions on incomplete spaces.
- `Metric.piMaxSemimetric`, `Metric.IsSemimetric.piMax`, `Metric.IsNormalSemimetric.piMax`,
  `Metric.IsRegularSemimetric.piMax`, `Metric.IsSemimetricComplete.piMax`,
  `Metric.piMaxHausdorffDist`, `Metric.isSymmetricPremetric_piMaxHausdorffDist`,
  `Metric.isNormalPremetric_piMaxHausdorffDist`, `Metric.isRegularPremetric_piMaxHausdorffDist`:
  $\ell^\infty$ product semimetrics $d_\infty$ on $X^q$ and $d_{HP}^\infty$ on $\mathcal{F}(X)^q$.
- `Dynamics.gdSetOp`, `Dynamics.IsGDSubinvariant`, `Dynamics.IsGDInvariant`,
  `Dynamics.gdMaxComparison`, `Dynamics.gdBoundedOp`,
  `Dynamics.isSemimetricPhiContraction_gdBoundedOp`, `Dynamics.gdSetOp_preserves_compact`,
  `Dynamics.gdCompactOp`: graph-directed set operator $T$, subinvariance/invariance, and induced
  contractions and compact-set operators on $\mathcal{F}(X)^q$ and $\mathcal{K}(X)^q$.

## Source correspondence

- Source file: `gdset-arXiv-v2.tex` (`arXiv:2503.23423v2`)
- Section 1.1 (`lines 143–172`) and `\eqref{eq:def-T}`: `Metric.SemimetricCompactSet`,
  `Dynamics.gdSetOp`, `Dynamics.IsGDSubinvariant`, `Dynamics.IsGDInvariant`.
- Subsection 2.4 (`lines 412–542`) and `\label{lem:HP-normal-and-regular}`:
  `Metric.SemimetricBoundedSet`, `Metric.SemimetricClosedBoundedSet`,
  `Metric.semimetricHausdorffEDist`, `Metric.semimetricHausdorffDist`,
  `Metric.semimetricHausdorffEDist_lt_top`, `Metric.isSymmetricPremetric_semimetricHausdorffDist`,
  `Metric.semimetricTriangleModulus_semimetricHausdorffDist_le`,
  `Metric.isNormalPremetric_semimetricHausdorffDist`,
  `Metric.isRegularPremetric_semimetricHausdorffDist`.
- `\label{lem:weak-contraction-semimet-HP}`: `Metric.nonempty_and_bounded_iUnion_image`,
  `Metric.semimetricHausdorffDist_iUnion_image_le`, `Metric.ThreeBlock`, `Metric.threeBlockDist`,
  `Metric.not_isSemimetricBounded_threeBlock_union`.
- `\label{rem:closed}`: `Metric.PosNeOneReal`, `Metric.posNeOneLtOneSet`,
  `Metric.posNeOneHalfAddOne`, `Metric.not_isClosed_image_posNeOneLtOneSet`.
- `\label{lem:HP-is-semi-metric-if-closed}`: `Metric.semimetricHausdorffDist_eq_zero_iff_eq`,
  `Metric.isSemimetric_semimetricHausdorffDist`.
- `\label{subsec:product-space}` (`lines 545–623`) and `\label{lem:product-semimetric}`:
  `Metric.piMaxSemimetric`, `Metric.IsSemimetric.piMax`,
  `Metric.semimetricTriangleModulus_piMax_le`, `Metric.IsNormalSemimetric.piMax`,
  `Metric.IsRegularSemimetric.piMax`, `Metric.IsSemimetricComplete.piMax`,
  `Metric.IsSemimetricCompact.isSemimetricBounded`,
  `Metric.SemimetricCompactSet.toSemimetricClosedBoundedSet`.
- `\label{lem:product-HP-semi-metric}`: `Metric.piMaxHausdorffDist`,
  `Metric.isSymmetricPremetric_piMaxHausdorffDist`, `Metric.isNormalPremetric_piMaxHausdorffDist`,
  `Metric.isRegularPremetric_piMaxHausdorffDist`,
  `Metric.semimetricHausdorffEDist_threeBlock_eq_top`.
- `\label{lem:weak-contraction-HP-product}` and `line 622`: `Dynamics.gdMaxComparison`,
  `Dynamics.isRightContComparison_gdMaxComparison`, `Dynamics.gdSetOp_preserves_bounded`,
  `Dynamics.gdBoundedOp`, `Dynamics.isSemimetricPhiContraction_gdBoundedOp`,
  `Dynamics.gdSetOp_preserves_compact`, `Dynamics.gdCompactOp`.
-/

@[expose] public section

open Filter Set Topology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_23423

namespace Metric

/-! ### Hyperspace carriers $\mathcal{F}(X)$, $\overline{\mathcal{F}}(X)$, and $\mathcal{K}(X)$ -/

section HyperspaceCarriers

variable {X : Type*}

/-- The hyperspace $\mathcal{F}(X)$ of nonempty $d$-bounded subsets of $X$. -/
def SemimetricBoundedSet (d : X → X → ℝ) : Type _ :=
  {A : Set X // A.Nonempty ∧ IsSemimetricBounded d A}

/-- Coercion of `Metric.SemimetricBoundedSet d` to `Set X`. -/
instance instCoeOutSemimetricBoundedSet {d : X → X → ℝ} :
    CoeOut (SemimetricBoundedSet d) (Set X) := ⟨Subtype.val⟩

@[ext] theorem SemimetricBoundedSet.ext {d : X → X → ℝ} {A B : SemimetricBoundedSet d}
    (h : (A : Set X) = (B : Set X)) : A = B := Subtype.ext h
theorem SemimetricBoundedSet.nonempty {d : X → X → ℝ} (A : SemimetricBoundedSet d) :
    (A : Set X).Nonempty := A.2.1
theorem SemimetricBoundedSet.isBounded {d : X → X → ℝ} (A : SemimetricBoundedSet d) :
    IsSemimetricBounded d (A : Set X) := A.2.2

/-- Singleton `{x}` as an element of `Metric.SemimetricBoundedSet d`. -/
def SemimetricBoundedSet.singleton (d : X → X → ℝ) (x : X) : SemimetricBoundedSet d :=
  ⟨{x}, Set.singleton_nonempty x, ⟨x, max (d x x + 1) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    Set.singleton_subset_iff.mpr (mem_semimetricBall_iff.mpr
      (lt_of_lt_of_le (lt_add_one (d x x)) (le_max_left _ _)))⟩⟩
@[simp, grind =] theorem SemimetricBoundedSet.coe_singleton (d : X → X → ℝ) (x : X) :
    ((SemimetricBoundedSet.singleton d x : SemimetricBoundedSet d) : Set X) = {x} := rfl

/-- On any nonempty type $X$, `Metric.SemimetricBoundedSet d` is nonempty. -/
instance instNonemptySemimetricBoundedSet [Nonempty X] (d : X → X → ℝ) :
    Nonempty (SemimetricBoundedSet d) :=
  let ⟨x₀⟩ := ‹Nonempty X›; ⟨SemimetricBoundedSet.singleton d x₀⟩

/-- The hyperspace $\overline{\mathcal{F}}(X)$ of nonempty $d$-bounded $d$-closed subsets of $X$. -/
def SemimetricClosedBoundedSet (d : X → X → ℝ) : Type _ :=
  {A : Set X // A.Nonempty ∧ IsSemimetricBounded d A ∧ IsSemimetricClosed d A}

/-- Coercion of `Metric.SemimetricClosedBoundedSet d` to `Set X`. -/
instance instCoeOutSemimetricClosedBoundedSet {d : X → X → ℝ} :
    CoeOut (SemimetricClosedBoundedSet d) (Set X) := ⟨Subtype.val⟩

@[ext] theorem SemimetricClosedBoundedSet.ext {d : X → X → ℝ} {A B : SemimetricClosedBoundedSet d}
    (h : (A : Set X) = (B : Set X)) : A = B := Subtype.ext h
theorem SemimetricClosedBoundedSet.nonempty {d : X → X → ℝ} (A : SemimetricClosedBoundedSet d) :
    (A : Set X).Nonempty := A.2.1
theorem SemimetricClosedBoundedSet.isBounded {d : X → X → ℝ} (A : SemimetricClosedBoundedSet d) :
    IsSemimetricBounded d (A : Set X) := A.2.2.1
theorem SemimetricClosedBoundedSet.isClosed {d : X → X → ℝ} (A : SemimetricClosedBoundedSet d) :
    IsSemimetricClosed d (A : Set X) := A.2.2.2

/-- Inclusion $\overline{\mathcal{F}}(X) \hookrightarrow \mathcal{F}(X)$. -/
def SemimetricClosedBoundedSet.toSemimetricBoundedSet {d : X → X → ℝ}
    (A : SemimetricClosedBoundedSet d) : SemimetricBoundedSet d := ⟨A.1, A.2.1, A.2.2.1⟩
@[simp, grind =] theorem SemimetricClosedBoundedSet.coe_toSemimetricBoundedSet {d : X → X → ℝ}
    (A : SemimetricClosedBoundedSet d) :
    ((A.toSemimetricBoundedSet : SemimetricBoundedSet d) : Set X) = (A : Set X) := rfl

/-- On a nonempty regular semimetric space, $\overline{\mathcal{F}}(X)$ is nonempty. -/
theorem SemimetricClosedBoundedSet.nonempty_of_isRegularSemimetric [Nonempty X] {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) : Nonempty (SemimetricClosedBoundedSet d) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hK : IsSemimetricCompact d ({x₀} : Set X) := @isCompact_singleton X (semimetricTopology d) x₀
  exact ⟨⟨{x₀}, Set.singleton_nonempty x₀,
    (SemimetricBoundedSet.singleton d x₀).isBounded, hK.isSemimetricClosed hd⟩⟩

/-- The hyperspace $\mathcal{K}(X)$ of nonempty $d$-compact subsets of $X$. -/
def SemimetricCompactSet (d : X → X → ℝ) : Type _ :=
  {A : Set X // A.Nonempty ∧ IsSemimetricCompact d A}

/-- Coercion of `Metric.SemimetricCompactSet d` to `Set X`. -/
instance instCoeOutSemimetricCompactSet {d : X → X → ℝ} :
    CoeOut (SemimetricCompactSet d) (Set X) := ⟨Subtype.val⟩

@[ext] theorem SemimetricCompactSet.ext {d : X → X → ℝ} {A B : SemimetricCompactSet d}
    (h : (A : Set X) = (B : Set X)) : A = B := Subtype.ext h
theorem SemimetricCompactSet.nonempty {d : X → X → ℝ} (A : SemimetricCompactSet d) :
    (A : Set X).Nonempty := A.2.1
theorem SemimetricCompactSet.isCompact {d : X → X → ℝ} (A : SemimetricCompactSet d) :
    IsSemimetricCompact d (A : Set X) := A.2.2

/-- Singleton `{x}` as an element of `Metric.SemimetricCompactSet d`. -/
def SemimetricCompactSet.singleton (d : X → X → ℝ) (x : X) : SemimetricCompactSet d :=
  ⟨{x}, Set.singleton_nonempty x, @isCompact_singleton X (semimetricTopology d) x⟩
@[simp, grind =] theorem SemimetricCompactSet.coe_singleton (d : X → X → ℝ) (x : X) :
    ((SemimetricCompactSet.singleton d x : SemimetricCompactSet d) : Set X) = {x} := rfl

/-- On any nonempty type $X$, `Metric.SemimetricCompactSet d` is nonempty. -/
instance instNonemptySemimetricCompactSet [Nonempty X] (d : X → X → ℝ) :
    Nonempty (SemimetricCompactSet d) :=
  let ⟨x₀⟩ := ‹Nonempty X›; ⟨SemimetricCompactSet.singleton d x₀⟩

/-- On a nonempty normal regular semimetric space, every $d$-compact subset is $d$-bounded. -/
theorem IsSemimetricCompact.isSemimetricBounded [Nonempty X] {d : X → X → ℝ}
    (hnorm : IsNormalSemimetric d) (hreg : IsRegularSemimetric d) {K : Set X}
    (hK : IsSemimetricCompact d K) : IsSemimetricBounded d K := by
  have hrel : IsSemimetricRelCompact d K := by
    rw [isSemimetricRelCompact_iff, (hK.isSemimetricClosed hreg).semimetricClosure_eq]; exact hK
  have h0 : semimetricKuratowski d K < ENNReal.ofReal 1 := by
    rw [semimetricKuratowski_eq_zero_of_isSemimetricRelCompact hreg hrel]
    exact ENNReal.ofReal_pos.mpr zero_lt_one
  obtain ⟨_, s, hs, hcov⟩ := exists_finset_cover_of_semimetricKuratowski_lt h0
  exact (isSemimetricBounded_biUnion_finset hnorm hs
    (fun x _ ↦ ⟨x, 1, zero_lt_one, Subset.rfl⟩)).mono hcov

/-- Inclusion $\mathcal{K}(X) \hookrightarrow \overline{\mathcal{F}}(X)$ on a normal regular
semimetric space. -/
def SemimetricCompactSet.toSemimetricClosedBoundedSet {d : X → X → ℝ}
    (hnorm : IsNormalSemimetric d) (hreg : IsRegularSemimetric d) (K : SemimetricCompactSet d) :
    SemimetricClosedBoundedSet d :=
  have _ : Nonempty X := let ⟨x₀, _⟩ := K.nonempty; ⟨x₀⟩
  ⟨K.1, K.nonempty, K.isCompact.isSemimetricBounded hnorm hreg,
    K.isCompact.isSemimetricClosed hreg⟩
@[simp, grind =] theorem SemimetricCompactSet.coe_toSemimetricClosedBoundedSet {d : X → X → ℝ}
    (hnorm : IsNormalSemimetric d) (hreg : IsRegularSemimetric d) (K : SemimetricCompactSet d) :
    ((K.toSemimetricClosedBoundedSet hnorm hreg : SemimetricClosedBoundedSet d) : Set X) =
      (K : Set X) := rfl

end HyperspaceCarriers

/-! ### Hausdorff–Pompeiu distance and Subsection 2.4 -/

section HausdorffPompeiuDistance

variable {X : Type*}

/-- Extended-real Hausdorff–Pompeiu distance
$d_{HP}(A, B) = \inf\{r > 0 \mid A \subseteq B(r) \wedge B \subseteq A(r)\} \in [0, \infty]$. -/
noncomputable def semimetricHausdorffEDist (d : X → X → ℝ) (A B : Set X) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ r₀ : ℝ, 0 < r₀ ∧ r = ENNReal.ofReal r₀ ∧
    A ⊆ semimetricThickening d B r₀ ∧ B ⊆ semimetricThickening d A r₀}
theorem semimetricHausdorffEDist_def (d : X → X → ℝ) (A B : Set X) :
    semimetricHausdorffEDist d A B =
      sInf {r : ℝ≥0∞ | ∃ r₀ : ℝ, 0 < r₀ ∧ r = ENNReal.ofReal r₀ ∧
        A ⊆ semimetricThickening d B r₀ ∧ B ⊆ semimetricThickening d A r₀} := rfl

/-- Real-valued Hausdorff–Pompeiu distance $(d_{HP}(A, B)).\mathrm{toReal}$. -/
noncomputable def semimetricHausdorffDist (d : X → X → ℝ) (A B : Set X) : ℝ :=
  (semimetricHausdorffEDist d A B).toReal
theorem semimetricHausdorffDist_def (d : X → X → ℝ) (A B : Set X) :
    semimetricHausdorffDist d A B = (semimetricHausdorffEDist d A B).toReal := rfl

/-- Nonnegativity of `Metric.semimetricHausdorffDist`. -/
theorem semimetricHausdorffDist_nonneg (d : X → X → ℝ) (A B : Set X) :
    0 ≤ semimetricHausdorffDist d A B := ENNReal.toReal_nonneg

/-- Upper bound on `semimetricHausdorffEDist` from mutual $r_0$-neighborhood inclusions. -/
theorem semimetricHausdorffEDist_le_of_thickening {d : X → X → ℝ} {A B : Set X} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hAB : A ⊆ semimetricThickening d B r₀)
    (hBA : B ⊆ semimetricThickening d A r₀) :
    semimetricHausdorffEDist d A B ≤ ENNReal.ofReal r₀ := sInf_le ⟨r₀, hr₀, rfl, hAB, hBA⟩

/-- Upper bound on `semimetricHausdorffDist` from mutual $r_0$-neighborhood inclusions. -/
theorem semimetricHausdorffDist_le_of_thickening {d : X → X → ℝ} {A B : Set X} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hAB : A ⊆ semimetricThickening d B r₀)
    (hBA : B ⊆ semimetricThickening d A r₀) : semimetricHausdorffDist d A B ≤ r₀ := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (semimetricHausdorffEDist_le_of_thickening hr₀ hAB hBA)
  rwa [ENNReal.toReal_ofReal hr₀.le] at hle

/-- Extraction of mutual $r$-neighborhood inclusions whenever
`semimetricHausdorffEDist d A B < ENNReal.ofReal r`. -/
theorem subset_semimetricThickening_of_semimetricHausdorffEDist_lt {d : X → X → ℝ} {A B : Set X}
    {r : ℝ} (hlt : semimetricHausdorffEDist d A B < ENNReal.ofReal r) :
    0 < r ∧ A ⊆ semimetricThickening d B r ∧ B ⊆ semimetricThickening d A r := by
  have hr : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hlt)
  obtain ⟨_, ⟨r₀, _, rfl, hAB, hBA⟩, hr₀_lt⟩ := sInf_lt_iff.mp hlt
  have hle : r₀ ≤ r := ((ENNReal.ofReal_lt_ofReal_iff hr).mp hr₀_lt).le
  exact ⟨hr, hAB.trans (semimetricThickening_mono_radius B hle),
    hBA.trans (semimetricThickening_mono_radius A hle)⟩

/-- Extraction of mutual $r$-neighborhood inclusions from `semimetricHausdorffDist d A B < r` when
`semimetricHausdorffEDist d A B ≠ ⊤`. -/
theorem subset_semimetricThickening_of_semimetricHausdorffDist_lt {d : X → X → ℝ} {A B : Set X}
    (hfin : semimetricHausdorffEDist d A B ≠ ⊤) {r : ℝ}
    (hlt : semimetricHausdorffDist d A B < r) :
    0 < r ∧ A ⊆ semimetricThickening d B r ∧ B ⊆ semimetricThickening d A r := by
  have hr : 0 < r := (semimetricHausdorffDist_nonneg d A B).trans_lt hlt
  have he : semimetricHausdorffEDist d A B < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hfin]; exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hlt
  exact subset_semimetricThickening_of_semimetricHausdorffEDist_lt he

/-- Symmetry of `Metric.semimetricHausdorffEDist`. -/
theorem semimetricHausdorffEDist_comm (d : X → X → ℝ) (A B : Set X) :
    semimetricHausdorffEDist d A B = semimetricHausdorffEDist d B A := by
  simp only [semimetricHausdorffEDist_def, and_comm (a := A ⊆ _) (b := B ⊆ _)]

/-- Symmetry of `Metric.semimetricHausdorffDist`. -/
theorem semimetricHausdorffDist_comm (d : X → X → ℝ) (A B : Set X) :
    semimetricHausdorffDist d A B = semimetricHausdorffDist d B A := by
  rw [semimetricHausdorffDist_def, semimetricHausdorffDist_def, semimetricHausdorffEDist_comm]

/-- Vanishing of `semimetricHausdorffEDist d A A` when $d$ vanishes on the diagonal. -/
theorem semimetricHausdorffEDist_self {d : X → X → ℝ} (h0 : ∀ x, d x x = 0) (A : Set X) :
    semimetricHausdorffEDist d A A = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  have hpos : 0 < (ε : ℝ) := by exact_mod_cast hε
  simpa [ENNReal.ofReal_coe_nnreal] using semimetricHausdorffEDist_le_of_thickening hpos
    (subset_semimetricThickening h0 hpos) (subset_semimetricThickening h0 hpos)

/-- Vanishing of `semimetricHausdorffDist d A A` when $d$ vanishes on the diagonal. -/
theorem semimetricHausdorffDist_self {d : X → X → ℝ} (h0 : ∀ x, d x x = 0) (A : Set X) :
    semimetricHausdorffDist d A A = 0 := by
  rw [semimetricHausdorffDist_def, semimetricHausdorffEDist_self h0, ENNReal.toReal_zero]

/-- On singletons $\{x\}$ and $\{y\}$, `semimetricHausdorffDist d {x} {y} = d x y` for any
semimetric $d$. -/
theorem semimetricHausdorffDist_singleton {d : X → X → ℝ} (hd : IsSemimetric d) (x y : X) :
    semimetricHausdorffDist d {x} {y} = d x y := by
  have heq : semimetricHausdorffEDist d {x} {y} = ENNReal.ofReal (d x y) := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      (le_sInf fun r ⟨r₀, _, hr_eq, hxy, _⟩ ↦ ?_)
    · have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
      have hr₀ : 0 < d x y + (ε : ℝ) := add_pos_of_nonneg_of_pos (hd.nonneg x y) hε_pos
      have h1 : ({x} : Set X) ⊆ semimetricThickening d {y} (d x y + (ε : ℝ)) := by
        simp [hd.comm y x, hε_pos]
      have h2 : ({y} : Set X) ⊆ semimetricThickening d {x} (d x y + (ε : ℝ)) := by simp [hε_pos]
      calc semimetricHausdorffEDist d {x} {y}
          ≤ ENNReal.ofReal (d x y + (ε : ℝ)) := semimetricHausdorffEDist_le_of_thickening hr₀ h1 h2
        _ = ENNReal.ofReal (d x y) + ε := by
            rw [ENNReal.ofReal_add (hd.nonneg x y) hε_pos.le, ENNReal.ofReal_coe_nnreal]
    · subst hr_eq
      have hlt : d y x < r₀ := by simpa using hxy (Set.mem_singleton x)
      exact ENNReal.ofReal_le_ofReal (hd.comm x y ▸ hlt.le)
  rw [semimetricHausdorffDist_def, heq, ENNReal.toReal_ofReal (hd.nonneg x y)]

/-- Finiteness $d_{HP}(A, B) < \top$ on nonempty bounded subsets of a normal semimetric space. -/
theorem semimetricHausdorffEDist_lt_top {d : X → X → ℝ} (hd : IsNormalSemimetric d) {A B : Set X}
    (hAne : A.Nonempty) (hAbdd : IsSemimetricBounded d A)
    (hBne : B.Nonempty) (hBbdd : IsSemimetricBounded d B) :
    semimetricHausdorffEDist d A B < ⊤ := by
  have hnn := hd.isSemimetric.nonneg
  obtain ⟨x₀, hx₀⟩ := hAne; obtain ⟨y₀, hy₀⟩ := hBne
  have hdiamA := (isSemimetricBounded_iff_semimetricDiam_lt_top hd ⟨x₀, hx₀⟩).mp hAbdd
  have hdiamB := (isSemimetricBounded_iff_semimetricDiam_lt_top hd ⟨y₀, hy₀⟩).mp hBbdd
  let R₁ : ℝ := (semimetricTriangleModulus d (d y₀ x₀) (semimetricDiam d A).toReal).toReal
  let R₂ : ℝ := (semimetricTriangleModulus d (d x₀ y₀) (semimetricDiam d B).toReal).toReal
  let r₀ : ℝ := max R₁ R₂ + 1
  have hr₀ : 0 < r₀ := lt_of_le_of_lt (ENNReal.toReal_nonneg.trans (le_max_left R₁ R₂))
    (lt_add_one _)
  have hAB : A ⊆ semimetricThickening d B r₀ := fun x hx ↦
    mem_semimetricThickening_iff.mpr ⟨y₀, hy₀,
      ((hd.isNormalPremetric.dist_le_toReal_triangleModulus (hnn y₀ x₀) ENNReal.toReal_nonneg
        le_rfl (dist_le_toReal_semimetricDiam hnn hdiamA.ne hx₀ hx)).trans
        (le_max_left R₁ R₂)).trans_lt (lt_add_one _)⟩
  have hBA : B ⊆ semimetricThickening d A r₀ := fun y hy ↦
    mem_semimetricThickening_iff.mpr ⟨x₀, hx₀,
      ((hd.isNormalPremetric.dist_le_toReal_triangleModulus (hnn x₀ y₀) ENNReal.toReal_nonneg
        le_rfl (dist_le_toReal_semimetricDiam hnn hdiamB.ne hy₀ hy)).trans
        (le_max_right R₁ R₂)).trans_lt (lt_add_one _)⟩
  exact (semimetricHausdorffEDist_le_of_thickening hr₀ hAB hBA).trans_lt ENNReal.ofReal_lt_top

/-- On a normal semimetric space, $d_{HP}$ is a symmetric premetric on $\mathcal{F}(X)$. -/
theorem isSymmetricPremetric_semimetricHausdorffDist {d : X → X → ℝ} (hd : IsNormalSemimetric d) :
    QuasiUniformity.IsSymmetricPremetric
      (fun A B : SemimetricBoundedSet d ↦ semimetricHausdorffDist d A B) :=
  ⟨⟨fun A B ↦ semimetricHausdorffDist_nonneg d A B,
    fun A ↦ semimetricHausdorffDist_self hd.isSemimetric.self A⟩,
    fun A B ↦ semimetricHausdorffDist_comm d A B⟩

private lemma semimetricThickening_trans {d : X → X → ℝ} (hd : IsNormalSemimetric d)
    {A B C : Set X} {r₁ r₂ ε : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hε : 0 < ε)
    (hAB : A ⊆ semimetricThickening d B r₁) (hBC : B ⊆ semimetricThickening d C r₂) :
    A ⊆ semimetricThickening d C ((semimetricTriangleModulus d r₁ r₂).toReal + ε) := fun x hx ↦ by
  obtain ⟨y, hy, hyx⟩ := mem_semimetricThickening_iff.mp (hAB hx)
  obtain ⟨z, hz, hzy⟩ := mem_semimetricThickening_iff.mp (hBC hy)
  refine mem_semimetricThickening_iff.mpr ⟨z, hz, ?_⟩
  have hle := hd.isNormalPremetric.dist_le_toReal_triangleModulus hr₂ hr₁ hzy.le hyx.le
  rw [semimetricTriangleModulus_symm hd.isSemimetric.comm r₂ r₁] at hle
  linarith

/-- Triangle modulus bound $\Phi_{d_{HP}}(u, v) \le \Phi_d(u + \varepsilon, v + \varepsilon)$ for
$u, v \ge 0$ and $\varepsilon > 0$ on $\mathcal{F}(X)$ when $(X, d)$ is normal. -/
theorem semimetricTriangleModulus_semimetricHausdorffDist_le {d : X → X → ℝ}
    (hd : IsNormalSemimetric d) {u v ε : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hε : 0 < ε) :
    semimetricTriangleModulus
      (fun A B : SemimetricBoundedSet d ↦ semimetricHausdorffDist d A B) u v ≤
      semimetricTriangleModulus d (u + ε) (v + ε) := by
  rw [semimetricTriangleModulus_def]
  have hr₁ : 0 < u + ε := add_pos_of_nonneg_of_pos hu hε
  have hr₂ : 0 < v + ε := add_pos_of_nonneg_of_pos hv hε
  refine iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun C ↦
    iSup_le fun hAB_le ↦ iSup_le fun hBC_le ↦ ?_
  have hAB_cov := subset_semimetricThickening_of_semimetricHausdorffDist_lt
    (semimetricHausdorffEDist_lt_top hd A.nonempty A.isBounded B.nonempty B.isBounded).ne
    (lt_add_of_le_of_pos hAB_le hε)
  have hBC_cov := subset_semimetricThickening_of_semimetricHausdorffDist_lt
    (semimetricHausdorffEDist_lt_top hd B.nonempty B.isBounded C.nonempty C.isBounded).ne
    (lt_add_of_le_of_pos hBC_le hε)
  have hAC_le : semimetricHausdorffDist d A C ≤
      (semimetricTriangleModulus d (u + ε) (v + ε)).toReal := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let δ' : ℝ := δ / 2
    have hδ' : 0 < δ' := half_pos hδ
    have hrad : 0 < (semimetricTriangleModulus d (u + ε) (v + ε)).toReal + δ' :=
      add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ'
    have h1 := semimetricThickening_trans hd hr₁.le hr₂.le hδ' hAB_cov.2.1 hBC_cov.2.1
    have h2 : (C : Set X) ⊆ semimetricThickening d A
        ((semimetricTriangleModulus d (u + ε) (v + ε)).toReal + δ') := by
      have hsym := semimetricThickening_trans hd hr₂.le hr₁.le hδ' hBC_cov.2.2 hAB_cov.2.2
      rwa [semimetricTriangleModulus_symm hd.isSemimetric.comm (v + ε) (u + ε)] at hsym
    exact (semimetricHausdorffDist_le_of_thickening hrad h1 h2).trans_lt (by dsimp [δ']; linarith)
  exact (ENNReal.ofReal_le_ofReal hAC_le).trans_eq
    (ENNReal.ofReal_toReal (hd.isNormalPremetric.triangleModulus_ne_top hr₁.le hr₂.le))

/-- On a normal semimetric space, $(\mathcal{F}(X), d_{HP})$ satisfies the normal property. -/
theorem isNormalPremetric_semimetricHausdorffDist {d : X → X → ℝ} (hd : IsNormalSemimetric d) :
    IsNormalPremetric (fun A B : SemimetricBoundedSet d ↦ semimetricHausdorffDist d A B) := by
  refine ⟨isSymmetricPremetric_semimetricHausdorffDist hd, fun u hu v hv ↦ ?_⟩
  exact ((semimetricTriangleModulus_semimetricHausdorffDist_le hd hu hv zero_lt_one).trans_lt
    (hd.isNormalPremetric.triangleModulus_lt_top (by linarith) (by linarith))).ne

/-- On a normal regular semimetric space, $(\mathcal{F}(X), d_{HP})$ satisfies the regular property.
-/
theorem isRegularPremetric_semimetricHausdorffDist {d : X → X → ℝ}
    (hnorm : IsNormalSemimetric d) (hreg : IsRegularSemimetric d) :
    IsRegularPremetric (fun A B : SemimetricBoundedSet d ↦ semimetricHausdorffDist d A B) := by
  refine isRegularPremetric_of_tendsto_nhdsWithin_zero
    (isSymmetricPremetric_semimetricHausdorffDist hnorm) ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have htend := (isRegularSemimetric_iff_tendsto_triangleModulus.mp hreg).2
  obtain ⟨δ, hδ, hball⟩ := _root_.Metric.eventually_nhds_iff.mp (htend.eventually (Iio_mem_nhds hη))
  refine eventually_nhdsWithin_iff.mpr
    (_root_.Metric.eventually_nhds_iff.mpr ⟨δ / 2, half_pos hδ, ?_⟩)
  rintro ⟨u, v⟩ hp ⟨hu, hv⟩
  change 0 ≤ u at hu; change 0 ≤ v at hv
  rw [Prod.dist_eq] at hp
  have hu_lt : u < δ / 2 := by
    have h1 := (le_max_left _ _).trans_lt hp
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hu] at h1
  have hv_lt : v < δ / 2 := by
    have h2 := (le_max_right _ _).trans_lt hp
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hv] at h2
  have hmem : dist (u + δ / 4, v + δ / 4) (0, 0) < δ := by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · change dist (u + δ / 4) 0 < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    · change dist (v + δ / 4) 0 < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  exact (semimetricTriangleModulus_semimetricHausdorffDist_le hnorm hu hv (by linarith)).trans
    (hball hmem).le

/-- Every $\varphi$-contraction on a normal semimetric space maps bounded sets to bounded sets. -/
theorem IsSemimetricPhiContraction.isSemimetricBounded_image {d : X → X → ℝ} {φ : ℝ → ℝ}
    {f : X → X} (hT : IsSemimetricPhiContraction d φ f) (hd : IsNormalSemimetric d)
    (hφ : IsComparisonFunction φ) {A : Set X} (hA : IsSemimetricBounded d A) :
    IsSemimetricBounded d (f '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨x₀, r₀, hr₀, _⟩ := hA; exact ⟨x₀, r₀, hr₀, by simp⟩
  · have hnn := hd.isSemimetric.nonneg
    have hdiam := (isSemimetricBounded_iff_semimetricDiam_lt_top hd hne).mp hA
    let D : ℝ := (semimetricDiam d A).toReal
    refine (isSemimetricBounded_iff_semimetricDiam_lt_top hd (hne.image f)).mpr ?_
    refine (iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ ?_).trans_lt
      (ENNReal.ofReal_lt_top (r := φ D))
    rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩
    exact ENNReal.ofReal_le_ofReal ((hT x y).trans
      (hφ.monotoneOn (hnn x y) ENNReal.toReal_nonneg
        (dist_le_toReal_semimetricDiam hnn hdiam.ne hx hy)))

/-- Single-map Hausdorff–Pompeiu contraction bound $d_{HP}(f(A), f(B)) \le \varphi(d_{HP}(A, B))$
for a right-continuous $\varphi$-contraction when $d_{HP}(A, B) \ne \top$. -/
theorem semimetricHausdorffDist_image_le {d : X → X → ℝ} {φ : ℝ → ℝ} {f : X → X}
    (hd : IsSemimetric d) (hφ : IsRightContComparison φ) (hf : IsSemimetricPhiContraction d φ f)
    {A B : Set X} (hfin : semimetricHausdorffEDist d A B ≠ ⊤) :
    semimetricHausdorffDist d (f '' A) (f '' B) ≤ φ (semimetricHausdorffDist d A B) := by
  refine hφ.le_apply_of_forall_gt (semimetricHausdorffDist_nonneg d A B) fun r hr ↦ ?_
  obtain ⟨hr_pos, hAB, hBA⟩ := subset_semimetricThickening_of_semimetricHausdorffDist_lt hfin hr
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hrad : 0 < φ r + δ := add_pos_of_nonneg_of_pos
    (hφ.isComparisonFunction.apply_nonneg hr_pos.le) hδ
  have himg : ∀ (S U : Set X), S ⊆ semimetricThickening d U r →
      f '' S ⊆ semimetricThickening d (f '' U) (φ r + δ) := by
    rintro S U hSU _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := mem_semimetricThickening_iff.mp (hSU hx)
    refine mem_semimetricThickening_iff.mpr ⟨f y, Set.mem_image_of_mem f hy, ?_⟩
    linarith [(hf y x).trans (hφ.isComparisonFunction.monotoneOn (hd.nonneg y x) hr_pos.le hyx.le)]
  exact (semimetricHausdorffDist_le_of_thickening hrad (himg A B hAB) (himg B A hBA)).trans_lt
    (by dsimp [δ]; linarith)

/-- `Finset`-union subadditivity for `semimetricHausdorffDist` when each pair has finite
`semimetricHausdorffEDist`. -/
theorem semimetricHausdorffDist_biUnion_finset_le {ι : Type*} {d : X → X → ℝ} {s : Finset ι}
    (hs : s.Nonempty) {A B : ι → Set X}
    (hfin : ∀ i ∈ s, semimetricHausdorffEDist d (A i) (B i) ≠ ⊤) :
    semimetricHausdorffDist d (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) ≤
      s.sup' hs (fun i ↦ semimetricHausdorffDist d (A i) (B i)) := by
  set M : ℝ := s.sup' hs (fun i ↦ semimetricHausdorffDist d (A i) (B i))
  obtain ⟨i₀, hi₀⟩ := hs
  have hM_nn : 0 ≤ M := (semimetricHausdorffDist_nonneg d (A i₀) (B i₀)).trans
    (Finset.le_sup' (fun i ↦ semimetricHausdorffDist d (A i) (B i)) hi₀)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r : ℝ := M + ε / 2
  have hr : 0 < r := add_pos_of_nonneg_of_pos hM_nn (half_pos hε)
  have hcov : ∀ i ∈ s, A i ⊆ semimetricThickening d (B i) r ∧
      B i ⊆ semimetricThickening d (A i) r := fun i hi ↦ by
    have hlt : semimetricHausdorffDist d (A i) (B i) < r :=
      (Finset.le_sup' (fun j ↦ semimetricHausdorffDist d (A j) (B j)) hi).trans_lt
        (lt_add_of_pos_right M (half_pos hε))
    exact (subset_semimetricThickening_of_semimetricHausdorffDist_lt (hfin i hi) hlt).2
  have hAB : (⋃ i ∈ s, A i) ⊆ semimetricThickening d (⋃ j ∈ s, B j) r :=
    iUnion₂_subset fun i hi ↦ (hcov i hi).1.trans
      (semimetricThickening_mono_set (subset_biUnion_of_mem hi) r)
  have hBA : (⋃ i ∈ s, B i) ⊆ semimetricThickening d (⋃ j ∈ s, A j) r :=
    iUnion₂_subset fun i hi ↦ (hcov i hi).2.trans
      (semimetricThickening_mono_set (subset_biUnion_of_mem hi) r)
  exact (semimetricHausdorffDist_le_of_thickening hr hAB hBA).trans_lt (by dsimp [r]; linarith)

/-- Finite-family union preservation on $\mathcal{F}(X)$ for right-continuous
$\varphi_i$-contractions on a normal semimetric space. -/
theorem nonempty_and_bounded_iUnion_image {n : ℕ} [NeZero n] {d : X → X → ℝ}
    (hd : IsNormalSemimetric d) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, IsRightContComparison (φ i))
    {f : Fin n → X → X} (hf : ∀ i, IsSemimetricPhiContraction d (φ i) (f i))
    (A : SemimetricBoundedSet d) :
    (⋃ i : Fin n, f i '' (A : Set X)).Nonempty ∧
      IsSemimetricBounded d (⋃ i : Fin n, f i '' (A : Set X)) := by
  refine ⟨(A.nonempty.image (f 0)).mono (Set.subset_iUnion _ 0), ?_⟩
  have heq : (⋃ i : Fin n, f i '' (A : Set X)) =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), f i '' (A : Set X) := by simp
  rw [heq]
  exact isSemimetricBounded_biUnion_finset hd Finset.univ_nonempty fun i _ ↦
    (hf i).isSemimetricBounded_image hd (hφ i).isComparisonFunction A.isBounded

/-- Hausdorff–Pompeiu contraction inequality on $\mathcal{F}(X)$ for a finite family of
right-continuous $\varphi_i$-contractions on a normal semimetric space, together with
right-continuity of $\max_i \varphi_i$. -/
theorem semimetricHausdorffDist_iUnion_image_le {n : ℕ} [NeZero n] {d : X → X → ℝ}
    (hd : IsNormalSemimetric d) {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, IsRightContComparison (φ i))
    {f : Fin n → X → X} (hf : ∀ i, IsSemimetricPhiContraction d (φ i) (f i))
    (A B : SemimetricBoundedSet d) :
    let φ_max := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ φ i t)
    semimetricHausdorffDist d (⋃ i : Fin n, f i '' (A : Set X))
        (⋃ i : Fin n, f i '' (B : Set X)) ≤
      φ_max (semimetricHausdorffDist d A B) ∧ IsRightContComparison φ_max := by
  intro φ_max
  refine ⟨?_, IsRightContComparison.finsetSup' Finset.univ_nonempty fun i _ ↦ hφ i⟩
  have hfinAB : semimetricHausdorffEDist d A B ≠ ⊤ :=
    (semimetricHausdorffEDist_lt_top hd A.nonempty A.isBounded B.nonempty B.isBounded).ne
  have hfin_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      semimetricHausdorffEDist d (f i '' (A : Set X)) (f i '' (B : Set X)) ≠ ⊤ := fun i _ ↦
    (semimetricHausdorffEDist_lt_top hd (A.nonempty.image (f i))
      ((hf i).isSemimetricBounded_image hd (hφ i).isComparisonFunction A.isBounded)
      (B.nonempty.image (f i))
      ((hf i).isSemimetricBounded_image hd (hφ i).isComparisonFunction B.isBounded)).ne
  have heqA : (⋃ i : Fin n, f i '' (A : Set X)) =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), f i '' (A : Set X) := by simp
  have heqB : (⋃ i : Fin n, f i '' (B : Set X)) =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), f i '' (B : Set X) := by simp
  rw [heqA, heqB]
  refine (semimetricHausdorffDist_biUnion_finset_le Finset.univ_nonempty hfin_i).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ ?_)
  exact (semimetricHausdorffDist_image_le hd.isSemimetric (hφ i) (hf i) hfinAB).trans
    (Finset.le_sup' (fun j : Fin n ↦ φ j (semimetricHausdorffDist d A B)) hi)

/-- On a normal regular semimetric space, $d_{HP}(A, B) = 0 \iff A = B$ for nonempty bounded closed
subsets $A, B \subseteq X$. -/
theorem semimetricHausdorffDist_eq_zero_iff_eq {d : X → X → ℝ} (hnorm : IsNormalSemimetric d)
    (hreg : IsRegularSemimetric d) {A B : Set X}
    (hAne : A.Nonempty) (hAbdd : IsSemimetricBounded d A) (hAcl : IsSemimetricClosed d A)
    (hBne : B.Nonempty) (hBbdd : IsSemimetricBounded d B) (hBcl : IsSemimetricClosed d B) :
    semimetricHausdorffDist d A B = 0 ↔ A = B := by
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ hEq ▸ semimetricHausdorffDist_self hnorm.isSemimetric.self A⟩
  have hfin := (semimetricHausdorffEDist_lt_top hnorm hAne hAbdd hBne hBbdd).ne
  have hsub : ∀ (S U : Set X), IsSemimetricClosed d U →
      (∀ r > 0, S ⊆ semimetricThickening d U r) → S ⊆ U := fun S U hUcl hcov x hx ↦ by
    have hex : ∀ n : ℕ, ∃ y ∈ U, d x y < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨y, hy, hyx⟩ := mem_semimetricThickening_iff.mp (hcov (1 / ((n : ℝ) + 1))
        (by positivity) hx)
      exact ⟨y, hy, hnorm.isSemimetric.comm x y ▸ hyx⟩
    choose u hu_mem hu_lt using hex
    have htend : Tendsto (fun n ↦ d x (u n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ hnorm.isSemimetric.nonneg x (u n))
        fun n ↦ (hu_lt n).le
    rw [← hUcl.semimetricClosure_eq, mem_semimetricClosure_iff_exists_seq_tendsto hreg]
    exact ⟨u, hu_mem, htend⟩
  have hcovAB : ∀ r > 0, A ⊆ semimetricThickening d B r ∧ B ⊆ semimetricThickening d A r :=
    fun r hr ↦ (subset_semimetricThickening_of_semimetricHausdorffDist_lt hfin (h0 ▸ hr)).2
  exact le_antisymm (hsub A B hBcl fun r hr ↦ (hcovAB r hr).1)
    (hsub B A hAcl fun r hr ↦ (hcovAB r hr).2)

/-- On a normal regular semimetric space, $d_{HP}$ is a semimetric on
$\overline{\mathcal{F}}(X)$. -/
theorem isSemimetric_semimetricHausdorffDist {d : X → X → ℝ} (hnorm : IsNormalSemimetric d)
    (hreg : IsRegularSemimetric d) :
    IsSemimetric (fun A B : SemimetricClosedBoundedSet d ↦ semimetricHausdorffDist d A B) := by
  rw [isSemimetric_iff]
  exact ⟨fun A B ↦ semimetricHausdorffDist_nonneg d A B,
    fun A B ↦ (semimetricHausdorffDist_eq_zero_iff_eq hnorm hreg A.nonempty A.isBounded A.isClosed
      B.nonempty B.isBounded B.isClosed).trans SemimetricClosedBoundedSet.ext_iff.symm,
    fun A B ↦ semimetricHausdorffDist_comm d A B⟩

end HausdorffPompeiuDistance

/-! ### Sharpness counterexample for the omitted normality hypothesis on $\mathcal{F}(X)$ -/

section ThreeBlockCounterexample

/-- Three-block countable carrier `Fin 3 × ℕ` witnessing failure of bounded union and finite
Hausdorff–Pompeiu distance without `IsNormalSemimetric`. -/
abbrev ThreeBlock : Type := Fin 3 × ℕ

/-- Complete regular non-normal semimetric on `Metric.ThreeBlock`: $0$ on the diagonal, $2$ within
block $0$, $1$ within blocks $1$ and $2$, and $p_2 + q_2 + 4$ across distinct blocks. -/
def threeBlockDist (p q : ThreeBlock) : ℝ :=
  if p = q then 0
  else if p.1 = q.1 then (if p.1 = 0 then 2 else 1)
  else (p.2 : ℝ) + (q.2 : ℝ) + 4
theorem threeBlockDist_def (p q : ThreeBlock) :
    threeBlockDist p q =
      if p = q then 0
      else if p.1 = q.1 then (if p.1 = 0 then 2 else 1)
      else (p.2 : ℝ) + (q.2 : ℝ) + 4 := rfl

private lemma one_le_threeBlockDist_of_ne {p q : ThreeBlock} (hpq : p ≠ q) :
    1 ≤ threeBlockDist p q := by
  simp only [threeBlockDist_def, hpq, ↓reduceIte]
  split_ifs
  · norm_num
  · exact le_rfl
  · linarith [Nat.cast_nonneg (α := ℝ) p.2, Nat.cast_nonneg (α := ℝ) q.2]

/-- `Metric.threeBlockDist` is a semimetric on `Metric.ThreeBlock`. -/
theorem isSemimetric_threeBlockDist : IsSemimetric threeBlockDist := by
  rw [isSemimetric_iff]
  refine ⟨fun p q ↦ ?_, fun p q ↦ ?_, fun p q ↦ ?_⟩
  · by_cases hpq : p = q
    · simp [threeBlockDist_def, hpq]
    · linarith [one_le_threeBlockDist_of_ne hpq]
  · by_cases hpq : p = q
    · simp [threeBlockDist_def, hpq]
    · exact ⟨fun h0 ↦ by linarith [one_le_threeBlockDist_of_ne hpq], fun h ↦ False.elim (hpq h)⟩
  · by_cases hpq : p = q
    · subst hpq; rfl
    · have hqp : q ≠ p := Ne.symm hpq
      simp only [threeBlockDist_def, hpq, hqp, ↓reduceIte]
      by_cases h1 : p.1 = q.1
      · simp [h1]
      · have h2 : q.1 ≠ p.1 := Ne.symm h1
        simp only [h1, h2, ↓reduceIte]; ring

/-- `Metric.threeBlockDist` is a regular semimetric on `Metric.ThreeBlock`. -/
theorem isRegularSemimetric_threeBlockDist : IsRegularSemimetric threeBlockDist := by
  rw [isRegularSemimetric_iff]
  refine ⟨isSemimetric_threeBlockDist, fun ε hε ↦ ⟨1 / 2, by norm_num, fun x y z hxy hyz ↦ ?_⟩⟩
  have h1 : x = y := by by_contra hne; linarith [one_le_threeBlockDist_of_ne hne]
  have h2 : y = z := by by_contra hne; linarith [one_le_threeBlockDist_of_ne hne]
  subst h1 h2; simpa [threeBlockDist_def] using hε

/-- `Metric.threeBlockDist` is complete on `Metric.ThreeBlock`. -/
theorem isSemimetricComplete_threeBlockDist : IsSemimetricComplete threeBlockDist := by
  rw [isSemimetricComplete_iff]
  intro u hu
  obtain ⟨N, hN⟩ := isSemimetricCauchy_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have heq : u N = u n := by
    by_contra hne; linarith [one_le_threeBlockDist_of_ne hne, hN le_rfl hn]
  simpa [← heq, threeBlockDist_def] using hε

/-- `Metric.threeBlockDist` is not normal ($\Phi_d(2, 4) = \top$). -/
theorem not_isNormalSemimetric_threeBlockDist : ¬ IsNormalSemimetric threeBlockDist := by
  intro hnorm
  obtain ⟨k, hk⟩ := exists_nat_gt (semimetricTriangleModulus threeBlockDist 2 4).toReal
  have h1 : threeBlockDist ((0 : Fin 3), k) ((0 : Fin 3), 0) ≤ 2 := by
    simp only [threeBlockDist_def]; split_ifs <;> norm_num
  have h2 : threeBlockDist ((0 : Fin 3), 0) ((1 : Fin 3), 0) ≤ 4 := by
    have hne : ((0 : Fin 3), (0 : ℕ)) ≠ ((1 : Fin 3), (0 : ℕ)) := by decide
    have hfst : (0 : Fin 3) ≠ 1 := by decide
    simp [threeBlockDist_def, hne, hfst]
  have h3 : threeBlockDist ((0 : Fin 3), k) ((1 : Fin 3), 0) = (k : ℝ) + 4 := by
    have hfst : (0 : Fin 3) ≠ 1 := by decide
    have hne : ((0 : Fin 3), k) ≠ ((1 : Fin 3), 0) := fun h ↦ hfst (congrArg Prod.fst h)
    simp [threeBlockDist_def, hne, hfst]
  linarith [hnorm.isNormalPremetric.dist_le_toReal_triangleModulus (by norm_num) (by norm_num)
    h1 h2]

/-- Map sending block $0$ to block $1$ preserving the second coordinate, and collapsing blocks
$1, 2$ to `(1, 0)`. -/
def threeBlockMap₁ (p : ThreeBlock) : ThreeBlock := if p.1 = 0 then (1, p.2) else (1, 0)

/-- Map sending block $0$ to block $2$ preserving the second coordinate, and collapsing blocks
$1, 2$ to `(2, 0)`. -/
def threeBlockMap₂ (p : ThreeBlock) : ThreeBlock := if p.1 = 0 then (2, p.2) else (2, 0)

private lemma isContraction_threeBlockMap_aux (idx : Fin 3) (hidx : idx ≠ 0) :
    IsSemimetricPhiContraction threeBlockDist (fun t ↦ max 0 (t / 2))
      (fun p : ThreeBlock ↦ if p.1 = 0 then (idx, p.2) else (idx, 0)) := by
  intro p q
  change threeBlockDist (if p.1 = 0 then (idx, p.2) else (idx, 0))
    (if q.1 = 0 then (idx, q.2) else (idx, 0)) ≤ max 0 (threeBlockDist p q / 2)
  set fp : ThreeBlock := if p.1 = 0 then (idx, p.2) else (idx, 0)
  set fq : ThreeBlock := if q.1 = 0 then (idx, q.2) else (idx, 0)
  have hfp1 : fp.1 = idx := by dsimp [fp]; split_ifs <;> rfl
  have hfq1 : fq.1 = idx := by dsimp [fq]; split_ifs <;> rfl
  by_cases hfeq : fp = fq
  · simp only [threeBlockDist_def, hfeq, ↓reduceIte]; exact le_max_left 0 _
  · have hdist_f : threeBlockDist fp fq = 1 := by
      simp [threeBlockDist_def, hfeq, hfp1, hfq1, hidx]
    rw [hdist_f]
    have hpq : p ≠ q := fun h ↦ hfeq (by subst h; rfl)
    have hge2 : 2 ≤ threeBlockDist p q := by
      simp only [threeBlockDist_def, hpq, ↓reduceIte]
      by_cases h1 : p.1 = q.1
      · have hq0 : q.1 = 0 := by
          by_contra hq0
          have hp0 : p.1 ≠ 0 := h1.symm ▸ hq0
          exact hfeq (by simp [fp, fq, hp0, hq0])
        simp [h1, hq0]
      · simp only [h1, ↓reduceIte]
        linarith [Nat.cast_nonneg (α := ℝ) p.2, Nat.cast_nonneg (α := ℝ) q.2]
    exact le_trans (by linarith : (1 : ℝ) ≤ threeBlockDist p q / 2) (le_max_right 0 _)

/-- Both `threeBlockMap₁` and `threeBlockMap₂` are $\varphi$-contractions for
$\varphi(t) = \max(0, t / 2)$ with respect to `Metric.threeBlockDist`. -/
theorem isSemimetricPhiContraction_threeBlockMaps :
    IsSemimetricPhiContraction threeBlockDist (fun t ↦ max 0 (t / 2)) threeBlockMap₁ ∧
      IsSemimetricPhiContraction threeBlockDist (fun t ↦ max 0 (t / 2)) threeBlockMap₂ :=
  ⟨isContraction_threeBlockMap_aux 1 (by decide), isContraction_threeBlockMap_aux 2 (by decide)⟩

/-- Block $0$ is nonempty and bounded under `Metric.threeBlockDist`, yet the union of its images
under `threeBlockMap₁` and `threeBlockMap₂` is unbounded. -/
theorem not_isSemimetricBounded_threeBlock_union :
    let A₀ : Set ThreeBlock := {p | p.1 = 0}
    A₀.Nonempty ∧ IsSemimetricBounded threeBlockDist A₀ ∧
      ¬ IsSemimetricBounded threeBlockDist (threeBlockMap₁ '' A₀ ∪ threeBlockMap₂ '' A₀) := by
  intro A₀
  refine ⟨⟨(0, 0), rfl⟩, ⟨(0, 0), 3, by norm_num, fun p hp ↦ ?_⟩, ?_⟩
  · have hp0 : p.1 = 0 := hp
    simp only [mem_semimetricBall_iff, threeBlockDist_def, hp0, ↓reduceIte]
    split_ifs <;> norm_num
  · rintro ⟨x₀, r₀, _, hsub⟩
    obtain ⟨k, hk⟩ := exists_nat_ge r₀
    by_cases hx1 : x₀.1 = 1
    · have hx2 : x₀.1 ≠ 2 := by rw [hx1]; decide
      have hmem : ((2 : Fin 3), k) ∈ threeBlockMap₁ '' A₀ ∪ threeBlockMap₂ '' A₀ :=
        Or.inr ⟨(0, k), rfl, by simp [threeBlockMap₂]⟩
      have hlt : threeBlockDist x₀ (2, k) < r₀ := hsub hmem
      have hne : x₀ ≠ (2, k) := fun h ↦ hx2 (congrArg Prod.fst h)
      simp only [threeBlockDist_def, hne, hx2, ↓reduceIte] at hlt
      linarith [Nat.cast_nonneg (α := ℝ) x₀.2]
    · have hmem : ((1 : Fin 3), k) ∈ threeBlockMap₁ '' A₀ ∪ threeBlockMap₂ '' A₀ :=
        Or.inl ⟨(0, k), rfl, by simp [threeBlockMap₁]⟩
      have hlt : threeBlockDist x₀ (1, k) < r₀ := hsub hmem
      have hne : x₀ ≠ (1, k) := fun h ↦ hx1 (congrArg Prod.fst h)
      simp only [threeBlockDist_def, hne, hx1, ↓reduceIte] at hlt
      linarith [Nat.cast_nonneg (α := ℝ) x₀.2]

/-- Blocks $1$ and $2$ are nonempty bounded subsets under `Metric.threeBlockDist` whose
Hausdorff–Pompeiu distance is $\top$. -/
theorem semimetricHausdorffEDist_threeBlock_eq_top :
    let A₁ : Set ThreeBlock := {p | p.1 = 1}
    let A₂ : Set ThreeBlock := {p | p.1 = 2}
    A₁.Nonempty ∧ IsSemimetricBounded threeBlockDist A₁ ∧
      A₂.Nonempty ∧ IsSemimetricBounded threeBlockDist A₂ ∧
      semimetricHausdorffEDist threeBlockDist A₁ A₂ = ⊤ := by
  intro A₁ A₂
  have hbdd_blk : ∀ (idx : Fin 3), idx ≠ 0 → IsSemimetricBounded threeBlockDist {p | p.1 = idx} :=
    fun idx hidx ↦ ⟨(idx, 0), 2, by norm_num, fun p hp ↦ by
      have hp_idx : p.1 = idx := hp
      simp only [mem_semimetricBall_iff, threeBlockDist_def, hp_idx, hidx, ↓reduceIte]
      split_ifs <;> norm_num⟩
  refine ⟨⟨(1, 0), rfl⟩, hbdd_blk 1 (by decide), ⟨(2, 0), rfl⟩, hbdd_blk 2 (by decide),
    eq_top_iff.mpr (le_sInf ?_)⟩
  rintro _ ⟨r₀, _, rfl, h12, _⟩
  obtain ⟨k, hk⟩ := exists_nat_ge r₀
  obtain ⟨q, hq, hqk⟩ := mem_semimetricThickening_iff.mp (h12 (rfl : ((1 : Fin 3), k).1 = 1))
  have hfst : q.1 ≠ 1 := by rw [hq]; decide
  have hne : q ≠ (1, k) := fun h ↦ hfst (congrArg Prod.fst h)
  simp only [threeBlockDist_def, hne, hfst, ↓reduceIte] at hqk
  linarith [Nat.cast_nonneg (α := ℝ) q.2]

end ThreeBlockCounterexample

/-! ### Counterexample for non-preservation of closed sets under contractions -/

section ClosedImageCounterexample

/-- Punctured half-line $(0, \infty) \setminus \{1\}$ equipped with the Euclidean metric. -/
abbrev PosNeOneReal : Type := {x : ℝ // 0 < x ∧ x ≠ 1}

/-- The subset $A = \{x \in (0, \infty) \setminus \{1\} \mid x < 1\}$. -/
def posNeOneLtOneSet : Set PosNeOneReal := {x : PosNeOneReal | (x : ℝ) < 1}

/-- Contraction $f(x) = x / 2 + 1$ on `(0, ∞) \ {1}`. -/
noncomputable def posNeOneHalfAddOne (x : PosNeOneReal) : PosNeOneReal :=
  ⟨(x : ℝ) / 2 + 1, ⟨by linarith [x.2.1], by linarith [x.2.1]⟩⟩

/-- On `PosNeOneReal`, `posNeOneLtOneSet` is closed and `posNeOneHalfAddOne` is a
$(1/2)$-contraction, yet the image `posNeOneHalfAddOne '' posNeOneLtOneSet` is not closed. -/
theorem not_isClosed_image_posNeOneLtOneSet :
    IsClosed posNeOneLtOneSet ∧
      IsSemimetricPhiContraction dist (fun t ↦ (1 / 2 : ℝ) * t) posNeOneHalfAddOne ∧
      ¬ IsClosed (posNeOneHalfAddOne '' posNeOneLtOneSet) := by
  refine ⟨?_, fun x y ↦ ?_, fun hcl ↦ ?_⟩
  · have heq : posNeOneLtOneSet = Subtype.val ⁻¹' Set.Iic (1 : ℝ) := by
      ext x; simp only [posNeOneLtOneSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
      exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle x.2.2⟩
    exact heq ▸ isClosed_Iic.preimage continuous_subtype_val
  · simp only [Subtype.dist_eq, Real.dist_eq, posNeOneHalfAddOne]
    have hsub : (x.1 / 2 + 1) - (y.1 / 2 + 1) = (1 / 2 : ℝ) * (x.1 - y.1) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · let z : PosNeOneReal := ⟨3 / 2, ⟨by norm_num, by norm_num⟩⟩
    let u : ℕ → PosNeOneReal := fun n ↦
      ⟨1 - 1 / ((n : ℝ) + 2), by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
        have hgt0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
        exact ⟨by linarith, by linarith⟩⟩
    have hu_mem : ∀ n, posNeOneHalfAddOne (u n) ∈ posNeOneHalfAddOne '' posNeOneLtOneSet :=
      fun n ↦ ⟨u n, by
        change (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity], rfl⟩
    have hu_tend : Tendsto (fun n ↦ posNeOneHalfAddOne (u n)) atTop (𝓝 z) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / (((n + 1 : ℕ) : ℝ) + 1)))
          atTop (𝓝 0) := by
        simpa using ((tendsto_add_atTop_iff_nat 1).mpr
          tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
      refine h0.congr' (Eventually.of_forall fun n ↦ ?_)
      simp only [Subtype.dist_eq, Real.dist_eq, posNeOneHalfAddOne, u, z]
      have hpos : 0 < (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2)) := by positivity
      have hdiff : ((1 - 1 / ((n : ℝ) + 2)) / 2 + 1) - 3 / 2 =
          -((1 / 2 : ℝ) * (1 / ((n : ℝ) + 2))) := by ring
      rw [hdiff, abs_neg, abs_of_pos hpos]; push_cast; ring
    obtain ⟨w, hwA, hwz⟩ := hcl.mem_of_tendsto hu_tend (Eventually.of_forall hu_mem)
    have hw_lt : (w : ℝ) < 1 := hwA
    have hw_eq : (w : ℝ) / 2 + 1 = 3 / 2 := congrArg Subtype.val hwz
    linarith

end ClosedImageCounterexample

/-! ### $\ell^\infty$ product semimetrics and Hausdorff–Pompeiu product space -/

section ProductSpaces

variable {X : Type*}

/-- The $\ell^\infty$ product distance $d_\infty(\mathbf{x}, \mathbf{y}) =
\max_{i \in \mathrm{Fin}\;q} d(x_i, y_i)$ on `Fin q → X`. -/
noncomputable def piMaxSemimetric {q : ℕ} [NeZero q] (d : X → X → ℝ) (x y : Fin q → X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ d (x i) (y i))
theorem piMaxSemimetric_def {q : ℕ} [NeZero q] (d : X → X → ℝ) (x y : Fin q → X) :
    piMaxSemimetric d x y = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ d (x i) (y i)) := rfl

/-- Coordinatewise bound `d (x i) (y i) ≤ piMaxSemimetric d x y`. -/
theorem le_piMaxSemimetric {q : ℕ} [NeZero q] (d : X → X → ℝ) (x y : Fin q → X) (i : Fin q) :
    d (x i) (y i) ≤ piMaxSemimetric d x y :=
  Finset.le_sup' (fun j ↦ d (x j) (y j)) (Finset.mem_univ i)

@[simp, grind =] theorem piMaxSemimetric_le_iff {q : ℕ} [NeZero q] {d : X → X → ℝ}
    {x y : Fin q → X} {r : ℝ} :
    piMaxSemimetric d x y ≤ r ↔ ∀ i : Fin q, d (x i) (y i) ≤ r := by simp [piMaxSemimetric_def]

@[simp, grind =] theorem piMaxSemimetric_lt_iff {q : ℕ} [NeZero q] {d : X → X → ℝ}
    {x y : Fin q → X} {r : ℝ} :
    piMaxSemimetric d x y < r ↔ ∀ i : Fin q, d (x i) (y i) < r := by simp [piMaxSemimetric_def]

/-- On any pseudometric space $X$, `piMaxSemimetric dist` agrees with `dist` on `Fin q → X`. -/
@[simp] theorem piMaxSemimetric_dist {q : ℕ} [NeZero q] [PseudoMetricSpace X]
    (x y : Fin q → X) : piMaxSemimetric (dist : X → X → ℝ) x y = dist x y :=
  le_antisymm (piMaxSemimetric_le_iff.mpr fun i ↦ dist_le_pi_dist x y i)
    ((dist_pi_le_iff (dist_nonneg.trans (le_piMaxSemimetric dist x y 0))).mpr
      fun i ↦ le_piMaxSemimetric dist x y i)

/-- `piMaxSemimetric` preserves `QuasiUniformity.IsSymmetricPremetric`. -/
theorem isSymmetricPremetric_piMaxSemimetric {q : ℕ} [NeZero q] {d : X → X → ℝ}
    (hd : QuasiUniformity.IsSymmetricPremetric d) :
    QuasiUniformity.IsSymmetricPremetric (piMaxSemimetric (q := q) d) :=
  ⟨⟨fun x y ↦ (hd.isPremetric.nonneg (x 0) (y 0)).trans (le_piMaxSemimetric d x y 0),
    fun x ↦ le_antisymm (piMaxSemimetric_le_iff.mpr fun i ↦ (hd.isPremetric.self (x i)).le)
      ((hd.isPremetric.nonneg (x 0) (x 0)).trans (le_piMaxSemimetric d x x 0))⟩,
    fun x y ↦ by simp only [piMaxSemimetric_def, hd.symm]⟩

/-- If $(X, d)$ is a semimetric space, then $(X^q, d_\infty)$ is a semimetric space. -/
theorem IsSemimetric.piMax {q : ℕ} [NeZero q] {d : X → X → ℝ} (hd : IsSemimetric d) :
    IsSemimetric (piMaxSemimetric (q := q) d) :=
  isSemimetric_iff_isSymmetricPremetric.mpr
    ⟨isSymmetricPremetric_piMaxSemimetric (IsSemimetric.isSymmetricPremetric hd),
      fun x y h0 ↦ funext fun i ↦
      hd.eq_of_eq_zero (le_antisymm ((le_piMaxSemimetric d x y i).trans_eq h0)
        (hd.nonneg (x i) (y i)))⟩

/-- Exact identity $\Phi_{d_\infty}(u, v) = \Phi_d(u, v)$ for `Metric.piMaxSemimetric`. -/
theorem semimetricTriangleModulus_piMax_eq {q : ℕ} [NeZero q] (d : X → X → ℝ) (u v : ℝ) :
    semimetricTriangleModulus (piMaxSemimetric (q := q) d) u v =
      semimetricTriangleModulus d u v := by
  rw [semimetricTriangleModulus_def, semimetricTriangleModulus_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hxy ↦ iSup_le fun hyz ↦ ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin q ↦ d (x i) (z i))
    rw [piMaxSemimetric_def, hi₀]
    exact le_iSup_of_le (x i₀) <| le_iSup_of_le (y i₀) <| le_iSup_of_le (z i₀) <|
      le_iSup_of_le ((le_piMaxSemimetric d x y i₀).trans hxy) <|
      le_iSup_of_le ((le_piMaxSemimetric d y z i₀).trans hyz) le_rfl
  · refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hxy ↦ iSup_le fun hyz ↦ ?_
    have hconst : ∀ a b : X, piMaxSemimetric (q := q) d (fun _ ↦ a) (fun _ ↦ b) = d a b :=
      fun a b ↦ by simp [piMaxSemimetric_def]
    exact le_iSup_of_le (fun _ ↦ x) <| le_iSup_of_le (fun _ ↦ y) <| le_iSup_of_le (fun _ ↦ z) <|
      le_iSup_of_le (by rwa [hconst]) <| le_iSup_of_le (by rwa [hconst]) (by rw [hconst])

/-- Triangle modulus bound $\Phi_{d_\infty}(u, v) \le \Phi_d(u, v)$. -/
theorem semimetricTriangleModulus_piMax_le {q : ℕ} [NeZero q] (d : X → X → ℝ) (u v : ℝ) :
    semimetricTriangleModulus (piMaxSemimetric (q := q) d) u v ≤ semimetricTriangleModulus d u v :=
  (semimetricTriangleModulus_piMax_eq d u v).le

/-- `piMaxSemimetric` preserves `Metric.IsNormalPremetric`. -/
theorem IsNormalPremetric.piMax {q : ℕ} [NeZero q] {d : X → X → ℝ} (hd : IsNormalPremetric d) :
    IsNormalPremetric (piMaxSemimetric (q := q) d) :=
  ⟨isSymmetricPremetric_piMaxSemimetric hd.isSymmetricPremetric, fun u hu v hv ↦
    (semimetricTriangleModulus_piMax_eq (q := q) d u v).symm ▸ hd.triangleModulus_ne_top hu hv⟩

/-- `piMaxSemimetric` preserves `Metric.IsNormalSemimetric`. -/
theorem IsNormalSemimetric.piMax {q : ℕ} [NeZero q] {d : X → X → ℝ} (hd : IsNormalSemimetric d) :
    IsNormalSemimetric (piMaxSemimetric (q := q) d) :=
  ⟨IsSemimetric.piMax hd.isSemimetric, hd.isNormalPremetric.piMax.2⟩

/-- `piMaxSemimetric` preserves `Metric.IsRegularPremetric`. -/
theorem IsRegularPremetric.piMax {q : ℕ} [NeZero q] {d : X → X → ℝ} (hd : IsRegularPremetric d) :
    IsRegularPremetric (piMaxSemimetric (q := q) d) := by
  refine ⟨isSymmetricPremetric_piMaxSemimetric hd.isSymmetricPremetric, ?_⟩
  have heq : (fun p : ℝ × ℝ ↦ semimetricTriangleModulus (piMaxSemimetric (q := q) d) p.1 p.2) =
      fun p : ℝ × ℝ ↦ semimetricTriangleModulus d p.1 p.2 :=
    funext fun p ↦ semimetricTriangleModulus_piMax_eq d p.1 p.2
  exact heq ▸ hd.2

/-- `piMaxSemimetric` preserves `Metric.IsRegularSemimetric`. -/
theorem IsRegularSemimetric.piMax {q : ℕ} [NeZero q] {d : X → X → ℝ} (hd : IsRegularSemimetric d) :
    IsRegularSemimetric (piMaxSemimetric (q := q) d) :=
  (isRegularPremetric_iff_isRegularSemimetric (IsSemimetric.piMax hd.isSemimetric)).mp
    (IsRegularSemimetric.isRegularPremetric hd).piMax

/-- `piMaxSemimetric` preserves `Metric.IsSemimetricComplete` for any semimetric $d$. -/
theorem IsSemimetricComplete.piMax {q : ℕ} [NeZero q] {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) : IsSemimetricComplete (piMaxSemimetric (q := q) d) := by
  rw [isSemimetricComplete_iff]
  intro u hu
  have hcoord : ∀ i : Fin q, ∃ x_i : X, Tendsto (fun n ↦ d x_i (u n i)) atTop (𝓝 0) := fun i ↦
    isSemimetricComplete_iff.mp hcomp (fun n ↦ u n i) (isSemimetricCauchy_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := isSemimetricCauchy_iff.mp hu ε hε
      exact ⟨N, fun m n hm hn ↦ (le_piMaxSemimetric d (u m) (u n) i).trans_lt (hN hm hn)⟩)
  choose x hx using hcoord
  refine ⟨x, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hN : ∀ i : Fin q, ∃ N : ℕ, ∀ n ≥ N, dist (d (x i) (u n i)) 0 < ε :=
    fun i ↦ Metric.tendsto_atTop.mp (hx i) ε hε
  choose idx hidx using hN
  refine ⟨Finset.univ.sup idx, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ piMaxSemimetric d x (u n) :=
    (hd.nonneg (x 0) (u n 0)).trans (le_piMaxSemimetric d x (u n) 0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, piMaxSemimetric_lt_iff]
  intro i
  have hi := hidx i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (x i) (u n i))] at hi

/-- Product Hausdorff–Pompeiu distance $d_{HP}^\infty(\mathbf{A}, \mathbf{B}) =
\max_{i \in \mathrm{Fin}\;q} d_{HP}(A_i, B_i)$ on `Fin q → SemimetricBoundedSet d`. -/
noncomputable def piMaxHausdorffDist {q : ℕ} [NeZero q] (d : X → X → ℝ) :
    (Fin q → SemimetricBoundedSet d) → (Fin q → SemimetricBoundedSet d) → ℝ :=
  piMaxSemimetric (fun A B : SemimetricBoundedSet d ↦ semimetricHausdorffDist d A B)
theorem piMaxHausdorffDist_def {q : ℕ} [NeZero q] (d : X → X → ℝ)
    (A B : Fin q → SemimetricBoundedSet d) :
    piMaxHausdorffDist d A B =
      piMaxSemimetric (fun S T : SemimetricBoundedSet d ↦ semimetricHausdorffDist d S T) A B := rfl

/-- Coordinatewise bound `semimetricHausdorffDist d (A i) (B i) ≤ piMaxHausdorffDist d A B`. -/
theorem le_piMaxHausdorffDist {q : ℕ} [NeZero q] (d : X → X → ℝ)
    (A B : Fin q → SemimetricBoundedSet d) (i : Fin q) :
    semimetricHausdorffDist d (A i) (B i) ≤ piMaxHausdorffDist d A B :=
  le_piMaxSemimetric (fun S T : SemimetricBoundedSet d ↦ semimetricHausdorffDist d S T) A B i

@[simp, grind =] theorem piMaxHausdorffDist_le_iff {q : ℕ} [NeZero q] {d : X → X → ℝ}
    {A B : Fin q → SemimetricBoundedSet d} {r : ℝ} :
    piMaxHausdorffDist d A B ≤ r ↔ ∀ i : Fin q, semimetricHausdorffDist d (A i) (B i) ≤ r :=
  piMaxSemimetric_le_iff

@[simp, grind =] theorem piMaxHausdorffDist_lt_iff {q : ℕ} [NeZero q] {d : X → X → ℝ}
    {A B : Fin q → SemimetricBoundedSet d} {r : ℝ} :
    piMaxHausdorffDist d A B < r ↔ ∀ i : Fin q, semimetricHausdorffDist d (A i) (B i) < r :=
  piMaxSemimetric_lt_iff

/-- On a normal semimetric space, $d_{HP}^\infty$ is a symmetric premetric on $\mathcal{F}(X)^q$. -/
theorem isSymmetricPremetric_piMaxHausdorffDist {q : ℕ} [NeZero q] {d : X → X → ℝ}
    (hd : IsNormalSemimetric d) :
    QuasiUniformity.IsSymmetricPremetric (piMaxHausdorffDist (q := q) d) :=
  isSymmetricPremetric_piMaxSemimetric (isSymmetricPremetric_semimetricHausdorffDist hd)

/-- On a normal semimetric space, $(\mathcal{F}(X)^q, d_{HP}^\infty)$ satisfies the normal property.
-/
theorem isNormalPremetric_piMaxHausdorffDist {q : ℕ} [NeZero q] {d : X → X → ℝ}
    (hd : IsNormalSemimetric d) : IsNormalPremetric (piMaxHausdorffDist (q := q) d) :=
  (isNormalPremetric_semimetricHausdorffDist hd).piMax

/-- On a normal regular semimetric space, $(\mathcal{F}(X)^q, d_{HP}^\infty)$ satisfies the regular
property. -/
theorem isRegularPremetric_piMaxHausdorffDist {q : ℕ} [NeZero q] {d : X → X → ℝ}
    (hnorm : IsNormalSemimetric d) (hreg : IsRegularSemimetric d) :
    IsRegularPremetric (piMaxHausdorffDist (q := q) d) :=
  (isRegularPremetric_semimetricHausdorffDist hnorm hreg).piMax

end ProductSpaces

end Metric

/-! ### Graph-directed set operator and weakly contractive Markov system -/

namespace Dynamics

section GraphDirectedSystem

variable {X : Type*} {q : ℕ} {E : Fin q → Fin q → Type*}

/-- The graph-directed set operator
$T(\mathbf{H})_i = \bigcup_{j = 1}^q \bigcup_{e \in E_{i, j}} f_e(H_j)$ on `Fin q → Set X`. -/
def gdSetOp (f : ∀ i j, E i j → X → X) (H : Fin q → Set X) (i : Fin q) : Set X :=
  ⋃ (j : Fin q) (e : E i j), f i j e '' H j
theorem gdSetOp_def (f : ∀ i j, E i j → X → X) (H : Fin q → Set X) (i : Fin q) :
    gdSetOp f H i = ⋃ (j : Fin q) (e : E i j), f i j e '' H j := rfl

@[simp, grind =] theorem mem_gdSetOp_iff {f : ∀ i j, E i j → X → X} {H : Fin q → Set X}
    {i : Fin q} {x : X} :
    x ∈ gdSetOp f H i ↔ ∃ (j : Fin q) (e : E i j), ∃ y ∈ H j, f i j e y = x := by
  simp [gdSetOp_def]

/-- Isotonicity of `Dynamics.gdSetOp` with respect to pointwise subset inclusion. -/
theorem gdSetOp_mono (f : ∀ i j, E i j → X → X) {H₁ H₂ : Fin q → Set X} (h : H₁ ≤ H₂) :
    gdSetOp f H₁ ≤ gdSetOp f H₂ := fun i x hx ↦ by
  obtain ⟨j, e, y, hy, rfl⟩ := mem_gdSetOp_iff.mp hx
  exact mem_gdSetOp_iff.mpr ⟨j, e, y, h j hy, rfl⟩

/-- `Dynamics.gdSetOp f` is monotone on `Fin q → Set X`. -/
theorem monotone_gdSetOp (f : ∀ i j, E i j → X → X) : Monotone (gdSetOp f) :=
  fun _ _ h ↦ gdSetOp_mono f h

/-- `Dynamics.gdSetOp` commutes with arbitrary indexed unions. -/
theorem gdSetOp_iUnion {ι : Type*} (f : ∀ i j, E i j → X → X) (H : ι → Fin q → Set X)
    (i : Fin q) :
    gdSetOp f (fun j ↦ ⋃ n : ι, H n j) i = ⋃ n : ι, gdSetOp f (H n) i := by
  ext x; simp only [mem_gdSetOp_iff, Set.mem_iUnion]; aesop

/-- If every vertex $i$ has at least one outgoing edge and every $H_j$ is nonempty, then every
$T(\mathbf{H})_i$ is nonempty. -/
theorem gdSetOp_nonempty (f : ∀ i j, E i j → X → X) (hE : ∀ i, ∃ j, Nonempty (E i j))
    {H : Fin q → Set X} (hH : ∀ j, (H j).Nonempty) (i : Fin q) :
    (gdSetOp f H i).Nonempty := by
  obtain ⟨j, ⟨e⟩⟩ := hE i; obtain ⟨y, hy⟩ := hH j
  exact ⟨f i j e y, mem_gdSetOp_iff.mpr ⟨j, e, y, hy, rfl⟩⟩

/-- Subinvariance $\mathbf{H} \le T(\mathbf{H})$ ($H_i \subseteq T(\mathbf{H})_i$ for all $i$). -/
def IsGDSubinvariant (f : ∀ i j, E i j → X → X) (H : Fin q → Set X) : Prop := H ≤ gdSetOp f H
theorem isGDSubinvariant_def (f : ∀ i j, E i j → X → X) (H : Fin q → Set X) :
    IsGDSubinvariant f H = (H ≤ gdSetOp f H) := rfl
@[simp, grind =] theorem isGDSubinvariant_iff {f : ∀ i j, E i j → X → X} {H : Fin q → Set X} :
    IsGDSubinvariant f H ↔ ∀ i, H i ⊆ gdSetOp f H i := Iff.rfl

/-- Invariance $T(\mathbf{H}) = \mathbf{H}$. -/
def IsGDInvariant (f : ∀ i j, E i j → X → X) (H : Fin q → Set X) : Prop := gdSetOp f H = H
theorem isGDInvariant_def (f : ∀ i j, E i j → X → X) (H : Fin q → Set X) :
    IsGDInvariant f H = (gdSetOp f H = H) := rfl
@[simp, grind =] theorem isGDInvariant_iff {f : ∀ i j, E i j → X → X} {H : Fin q → Set X} :
    IsGDInvariant f H ↔ gdSetOp f H = H := Iff.rfl

/-- Pointwise maximum comparison function $\phi(t) = \max_{i, j} \max_{e \in E_{i, j}} \phi_e(t)$
across all edges of a finite graph-directed system with at least one outgoing edge per vertex. -/
noncomputable def gdMaxComparison [NeZero q] [∀ i j, Fintype (E i j)]
    (hE : ∀ i, ∃ j, Nonempty (E i j)) (φ : ∀ i j, E i j → ℝ → ℝ) (t : ℝ) : ℝ :=
  (Finset.univ : Finset (Σ i : Fin q, Σ j : Fin q, E i j)).sup'
    (let ⟨j, ⟨e⟩⟩ := hE 0; ⟨⟨0, j, e⟩, Finset.mem_univ _⟩)
    (fun p ↦ φ p.1 p.2.1 p.2.2 t)
theorem gdMaxComparison_def [NeZero q] [∀ i j, Fintype (E i j)]
    (hE : ∀ i, ∃ j, Nonempty (E i j)) (φ : ∀ i j, E i j → ℝ → ℝ) (t : ℝ) :
    gdMaxComparison hE φ t =
      (Finset.univ : Finset (Σ i : Fin q, Σ j : Fin q, E i j)).sup'
        (let ⟨j, ⟨e⟩⟩ := hE 0; ⟨⟨0, j, e⟩, Finset.mem_univ _⟩)
        (fun p ↦ φ p.1 p.2.1 p.2.2 t) := rfl

/-- Each edge comparison profile $\varphi_e$ is bounded above by `Dynamics.gdMaxComparison`. -/
theorem le_gdMaxComparison [NeZero q] [∀ i j, Fintype (E i j)]
    (hE : ∀ i, ∃ j, Nonempty (E i j)) (φ : ∀ i j, E i j → ℝ → ℝ)
    (i j : Fin q) (e : E i j) (t : ℝ) : φ i j e t ≤ gdMaxComparison hE φ t :=
  Finset.le_sup' (fun p : Σ i, Σ j, E i j ↦ φ p.1 p.2.1 p.2.2 t) (Finset.mem_univ ⟨i, j, e⟩)

/-- `Dynamics.gdMaxComparison` is a right-continuous comparison function whenever every edge
profile $\varphi_e$ is a right-continuous comparison function. -/
theorem isRightContComparison_gdMaxComparison [NeZero q] [∀ i j, Fintype (E i j)]
    (hE : ∀ i, ∃ j, Nonempty (E i j)) {φ : ∀ i j, E i j → ℝ → ℝ}
    (hφ : ∀ i j e, IsRightContComparison (φ i j e)) :
    IsRightContComparison (gdMaxComparison hE φ) :=
  IsRightContComparison.finsetSup' _ fun p _ ↦ hφ p.1 p.2.1 p.2.2

private lemma gdSetOp_eq_biUnion_univ [∀ i j, Fintype (E i j)] (f : ∀ i j, E i j → X → X)
    (H : Fin q → Set X) (i : Fin q) :
    gdSetOp f H i =
      ⋃ p ∈ (Finset.univ : Finset (Σ j : Fin q, E i j)), f i p.1 p.2 '' H p.1 := by
  ext x; simp [mem_gdSetOp_iff, Sigma.exists]

/-- `Dynamics.gdSetOp` preserves tuples of nonempty $d$-bounded subsets on a normal semimetric
space. -/
theorem gdSetOp_preserves_bounded [∀ i j, Finite (E i j)] {d : X → X → ℝ}
    (hd : Metric.IsNormalSemimetric d) (hE : ∀ i, ∃ j, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j e, IsComparisonFunction (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j e, Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    {H : Fin q → Set X} (hH : ∀ i, (H i).Nonempty ∧ Metric.IsSemimetricBounded d (H i)) :
    ∀ i, (gdSetOp f H i).Nonempty ∧ Metric.IsSemimetricBounded d (gdSetOp f H i) := fun i ↦ by
  let _ : ∀ a b, Fintype (E a b) := fun a b ↦ Fintype.ofFinite (E a b)
  refine ⟨gdSetOp_nonempty f hE (fun j ↦ (hH j).1) i, ?_⟩
  rw [gdSetOp_eq_biUnion_univ]
  have hs : (Finset.univ : Finset (Σ j : Fin q, E i j)).Nonempty :=
    let ⟨j, ⟨e⟩⟩ := hE i; ⟨⟨j, e⟩, Finset.mem_univ _⟩
  exact Metric.isSemimetricBounded_biUnion_finset hd hs fun p _ ↦
    (hf i p.1 p.2).isSemimetricBounded_image hd (hφ i p.1 p.2) (hH p.1).2

/-- Graph-directed operator $T : \mathcal{F}(X)^q \to \mathcal{F}(X)^q$ on nonempty bounded sets of
a normal semimetric space. -/
def gdBoundedOp [∀ i j, Finite (E i j)] {d : X → X → ℝ} (hd : Metric.IsNormalSemimetric d)
    (hE : ∀ i, ∃ j, Nonempty (E i j)) {φ : ∀ i j, E i j → ℝ → ℝ}
    (hφ : ∀ i j e, IsRightContComparison (φ i j e)) {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j e, Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    (H : Fin q → Metric.SemimetricBoundedSet d) (i : Fin q) :
    Metric.SemimetricBoundedSet d :=
  let h := gdSetOp_preserves_bounded hd hE (fun a b e ↦ (hφ a b e).isComparisonFunction) hf
    (fun j ↦ ⟨(H j).nonempty, (H j).isBounded⟩) i
  ⟨gdSetOp f (fun j ↦ (H j : Set X)) i, h.1, h.2⟩

@[simp, grind =] theorem coe_gdBoundedOp [∀ i j, Finite (E i j)] {d : X → X → ℝ}
    (hd : Metric.IsNormalSemimetric d) (hE : ∀ i, ∃ j, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j e, IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j e, Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    (H : Fin q → Metric.SemimetricBoundedSet d) (i : Fin q) :
    ((gdBoundedOp hd hE hφ hf H i : Metric.SemimetricBoundedSet d) : Set X) =
      gdSetOp f (fun j ↦ (H j : Set X)) i := rfl

@[simp] theorem coe_iterate_gdBoundedOp [∀ i j, Finite (E i j)] {d : X → X → ℝ}
    (hd : Metric.IsNormalSemimetric d) (hE : ∀ i, ∃ j, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j e, IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j e, Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    (n : ℕ) (H : Fin q → Metric.SemimetricBoundedSet d) (i : Fin q) :
    (((gdBoundedOp hd hE hφ hf)^[n] H i : Metric.SemimetricBoundedSet d) : Set X) =
      (gdSetOp f)^[n] (fun j ↦ (H j : Set X)) i := by
  induction n generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_gdBoundedOp,
      show (fun j ↦ (((gdBoundedOp hd hE hφ hf)^[k] H j : Metric.SemimetricBoundedSet d) : Set X)) =
        (gdSetOp f)^[k] (fun j ↦ (H j : Set X)) from funext ih]

/-- On $(\mathcal{F}(X)^q, d_{HP}^\infty)$, `Dynamics.gdBoundedOp` is a $\phi$-contraction for
$\phi = \mathrm{gdMaxComparison}\;hE\;\varphi$. -/
theorem isSemimetricPhiContraction_gdBoundedOp [NeZero q] [∀ i j, Fintype (E i j)]
    {d : X → X → ℝ} (hd : Metric.IsNormalSemimetric d) (hE : ∀ i, ∃ j, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j e, IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j e, Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    Metric.IsSemimetricPhiContraction (Metric.piMaxHausdorffDist d) (gdMaxComparison hE φ)
      (gdBoundedOp hd hE hφ hf) := by
  intro A B
  rw [Metric.piMaxHausdorffDist_le_iff]
  intro i
  simp only [coe_gdBoundedOp, gdSetOp_eq_biUnion_univ]
  have hs : (Finset.univ : Finset (Σ j : Fin q, E i j)).Nonempty :=
    let ⟨j, ⟨e⟩⟩ := hE i; ⟨⟨j, e⟩, Finset.mem_univ _⟩
  have hfin_edge : ∀ p ∈ (Finset.univ : Finset (Σ j : Fin q, E i j)),
      Metric.semimetricHausdorffEDist d (f i p.1 p.2 '' (A p.1 : Set X))
        (f i p.1 p.2 '' (B p.1 : Set X)) ≠ ⊤ := fun p _ ↦
    (Metric.semimetricHausdorffEDist_lt_top hd ((A p.1).nonempty.image _)
      ((hf i p.1 p.2).isSemimetricBounded_image hd (hφ i p.1 p.2).isComparisonFunction
        (A p.1).isBounded)
      ((B p.1).nonempty.image _)
      ((hf i p.1 p.2).isSemimetricBounded_image hd (hφ i p.1 p.2).isComparisonFunction
        (B p.1).isBounded)).ne
  refine (Metric.semimetricHausdorffDist_biUnion_finset_le hs hfin_edge).trans
    (Finset.sup'_le hs _ fun p _ ↦ ?_)
  have hfinAB : Metric.semimetricHausdorffEDist d (A p.1) (B p.1) ≠ ⊤ :=
    (Metric.semimetricHausdorffEDist_lt_top hd (A p.1).nonempty (A p.1).isBounded
      (B p.1).nonempty (B p.1).isBounded).ne
  calc Metric.semimetricHausdorffDist d (f i p.1 p.2 '' (A p.1 : Set X))
        (f i p.1 p.2 '' (B p.1 : Set X))
      ≤ φ i p.1 p.2 (Metric.semimetricHausdorffDist d (A p.1) (B p.1)) :=
        Metric.semimetricHausdorffDist_image_le hd.isSemimetric (hφ i p.1 p.2) (hf i p.1 p.2)
          hfinAB
    _ ≤ φ i p.1 p.2 (Metric.piMaxHausdorffDist d A B) :=
        (hφ i p.1 p.2).isComparisonFunction.monotoneOn
          (Metric.semimetricHausdorffDist_nonneg d (A p.1) (B p.1))
          ((Metric.semimetricHausdorffDist_nonneg d (A 0) (B 0)).trans
            (Metric.le_piMaxHausdorffDist d A B 0))
          (Metric.le_piMaxHausdorffDist d A B p.1)
    _ ≤ gdMaxComparison hE φ (Metric.piMaxHausdorffDist d A B) :=
        le_gdMaxComparison hE φ i p.1 p.2 _

/-- `Dynamics.gdSetOp` preserves tuples of nonempty $d$-compact subsets when each edge map is a
$\varphi_e$-contraction for a comparison function $\varphi_e$ on a semimetric space $(X, d)$. -/
theorem gdSetOp_preserves_compact [∀ i j, Finite (E i j)] {d : X → X → ℝ}
    (hd : _root_.Metric.IsSemimetric d) (hE : ∀ i, ∃ j, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j e, IsComparisonFunction (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j e, Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    {H : Fin q → Set X} (hH : ∀ i, (H i).Nonempty ∧ Metric.IsSemimetricCompact d (H i)) :
    ∀ i, (gdSetOp f H i).Nonempty ∧ Metric.IsSemimetricCompact d (gdSetOp f H i) := fun i ↦ by
  let _ : ∀ a b, Fintype (E a b) := fun a b ↦ Fintype.ofFinite (E a b)
  refine ⟨gdSetOp_nonempty f hE (fun j ↦ (hH j).1) i, ?_⟩
  rw [gdSetOp_eq_biUnion_univ]
  exact Metric.IsSemimetricCompact.biUnion_finset Finset.univ fun p _ ↦
    (hH p.1).2.image_of_continuous ((hf i p.1 p.2).continuous hd.nonneg (hφ i p.1 p.2))

/-- Graph-directed operator $T : \mathcal{K}(X)^q \to \mathcal{K}(X)^q$ on nonempty compact sets. -/
def gdCompactOp [∀ i j, Finite (E i j)] {d : X → X → ℝ} (hd : _root_.Metric.IsSemimetric d)
    (hE : ∀ i, ∃ j, Nonempty (E i j)) {φ : ∀ i j, E i j → ℝ → ℝ}
    (hφ : ∀ i j e, IsComparisonFunction (φ i j e)) {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j e, Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    (H : Fin q → Metric.SemimetricCompactSet d) (i : Fin q) :
    Metric.SemimetricCompactSet d :=
  let h := gdSetOp_preserves_compact hd hE hφ hf (fun j ↦ ⟨(H j).nonempty, (H j).isCompact⟩) i
  ⟨gdSetOp f (fun j ↦ (H j : Set X)) i, h.1, h.2⟩

@[simp, grind =] theorem coe_gdCompactOp [∀ i j, Finite (E i j)] {d : X → X → ℝ}
    (hd : _root_.Metric.IsSemimetric d) (hE : ∀ i, ∃ j, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j e, IsComparisonFunction (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j e, Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    (H : Fin q → Metric.SemimetricCompactSet d) (i : Fin q) :
    ((gdCompactOp hd hE hφ hf H i : Metric.SemimetricCompactSet d) : Set X) =
      gdSetOp f (fun j ↦ (H j : Set X)) i := rfl

end GraphDirectedSystem

end Dynamics

end Papers.arxiv_2503_23423
