module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Adrian Petrușel,
   "Strict fixed point problem, stability results and retraction displacement condition for
   Picard operators", arXiv:2503.00207, https://arxiv.org/abs/2503.00207. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.MultivaluedWellPosed
public import PaperLib.Topology.FixedPoint.Ostrowski
public import PaperLib.Analysis.Variational.Ekeland

/-!
# Definitions and Terminology for Multivalued Picard Operators and Contraction Principles

This module formalizes the foundational definitions, functionals, and stability properties from
Cristina Gheorghe and Adrian Petrușel, *"Strict fixed point problem, stability results and
retraction displacement condition for Picard operators"* (`arXiv:2503.00207`):

- Nonempty-valued ($P(X)$) and nonempty-bounded-valued ($P_b(X)$) multivalued operators, building on
  `Metric.IsNonemptyClosedValued` ($P_{cl}(X)$), `Metric.IsCompactValued` ($P_{cp}(X)$),
  `Metric.IsClosedBoundedValued` ($CB(X)$), `Function.multivaluedFixedPoints` ($\mathrm{Fix}(T)$),
  and `Function.strictMultivaluedFixedPoints` ($\mathrm{SFix}(T)$) from
  `PaperLib.Topology.FixedPoint.MultivaluedWellPosed`.
- The graph $\mathrm{Graph}(T)$, the gap functional $D(A, B)$, the excess functional $e(A, B)$, and
  their relationships with `Metric.hausdorffEDist` and `Metric.hausdorffDist`.
- Sequences of successive approximations, multivalued weakly Picard ($\mathcal{MWP}$) operators
  (Definition 1), multivalued set iterates $T^n(x)$, multivalued Picard ($\mathcal{MP}$) operators
  (Definition 2), $\Psi$-multivalued Picard ($\Psi$-$\mathcal{MP}$) operators (Definition 3), and
  the strong retraction-displacement condition.
- Well-posedness of the strict fixed point problem $T(x) = \{x\}$ in the sense of Reich and
  Zaslavski, the Ostrowski stability property, the data dependence property for strict fixed points,
  Ulam–Hyers stability, and the multivalued strong quasi-contraction condition (together with
  uniqueness of the strict fixed point for strong quasi-contractions).
- Multivalued Ćirić type, Ćirić–Reich–Rus type, and combined Hardy–Rogers type contraction
  conditions.

## Main declarations

- `Papers.arxiv_2503_00207.IsNonemptyValued`,
  `Papers.arxiv_2503_00207.IsNonemptyBoundedValued`,
  `Papers.arxiv_2503_00207.multivaluedGraph`
- `Papers.arxiv_2503_00207.gapEDist`, `Papers.arxiv_2503_00207.gapDist`,
  `Papers.arxiv_2503_00207.excessEDist`, `Papers.arxiv_2503_00207.excessDist`,
  `Papers.arxiv_2503_00207.hausdorffEDist_eq_max_excessEDist`,
  `Papers.arxiv_2503_00207.hausdorffDist_eq_max_excessDist`,
  `Papers.arxiv_2503_00207.infDist_le_hausdorffDist_of_mem`,
  `Papers.arxiv_2503_00207.hausdorffEDist_singleton_right_of_nonempty`,
  `Papers.arxiv_2503_00207.dist_le_hausdorffDist_singleton_right`,
  `Papers.arxiv_2503_00207.hausdorffEDist_singleton_right_le_of_forall_dist_le`,
  `Papers.arxiv_2503_00207.hausdorffDist_singleton_right_le_of_forall_dist_le`
- `Papers.arxiv_2503_00207.IsSuccessiveApproximation`,
  `Papers.arxiv_2503_00207.IsMWPOperator`,
  `Papers.arxiv_2503_00207.multivaluedSetImage`,
  `Papers.arxiv_2503_00207.multivaluedIterate`,
  `Papers.arxiv_2503_00207.IsMultivaluedPicard`,
  `Papers.arxiv_2503_00207.IsPsiMultivaluedPicard`,
  `Papers.arxiv_2503_00207.HasStrongRetractionDisplacement`
- `Papers.arxiv_2503_00207.IsReichZaslavskiWellPosed`,
  `Papers.arxiv_2503_00207.HasOstrowskiStability`,
  `Papers.arxiv_2503_00207.HasStrictDataDependence`,
  `Papers.arxiv_2503_00207.IsUlamHyersStable`,
  `Papers.arxiv_2503_00207.IsMultivaluedStrongQuasiContraction`,
  `Papers.arxiv_2503_00207.IsMultivaluedStrongQuasiContraction.strictFixedPoints_eq_singleton`
- `Papers.arxiv_2503_00207.IsMultivaluedCiricContraction`,
  `Papers.arxiv_2503_00207.IsMultivaluedCiricReichRusContraction`,
  `Papers.arxiv_2503_00207.IsMultivaluedHardyRogersContraction`
-/

public section

namespace Papers.arxiv_2503_00207

open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Topology

/-! ### Multivalued Operator Families and Graphs -/

section OperatorFamilies

variable {X : Type*}

/-- A multivalued operator $T : X \to \mathcal{P}(X)$ takes values in the family $P(X)$ of nonempty
subsets of $X$ if $T(x)$ is nonempty for every $x \in X$ (`main.tex` line 77). -/
def IsNonemptyValued (T : X → Set X) : Prop :=
  ∀ x : X, (T x).Nonempty

lemma isNonemptyValued_def (T : X → Set X) :
    IsNonemptyValued T = (∀ x : X, (T x).Nonempty) := by rfl

@[simp]
lemma isNonemptyValued_iff {T : X → Set X} :
    IsNonemptyValued T ↔ ∀ x : X, (T x).Nonempty := by rfl

lemma IsNonemptyValued.nonempty {T : X → Set X} (hT : IsNonemptyValued T) (x : X) :
    (T x).Nonempty := hT x

/-- Every nonempty-closed-valued operator ($T : X \to P_{cl}(X)$) is nonempty-valued. -/
lemma isNonemptyValued_of_isNonemptyClosedValued [TopologicalSpace X] {T : X → Set X}
    (hT : Metric.IsNonemptyClosedValued T) : IsNonemptyValued T :=
  fun x ↦ hT.nonempty x

/-- Every closed-bounded-valued operator ($T : X \to CB(X)$) is nonempty-valued. -/
lemma isNonemptyValued_of_isClosedBoundedValued [PseudoMetricSpace X] {T : X → Set X}
    (hT : Metric.IsClosedBoundedValued T) : IsNonemptyValued T :=
  fun x ↦ hT.nonempty x

/-- A multivalued operator $T : X \to \mathcal{P}(X)$ takes values in the family $P_b(X)$ of
nonempty bounded subsets of a pseudometric space $X$ if $T(x)$ is nonempty and bounded for every
$x \in X$ (`main.tex` line 543). -/
def IsNonemptyBoundedValued [PseudoMetricSpace X] (T : X → Set X) : Prop :=
  ∀ x : X, (T x).Nonempty ∧ Bornology.IsBounded (T x)

lemma isNonemptyBoundedValued_def [PseudoMetricSpace X] (T : X → Set X) :
    IsNonemptyBoundedValued T = (∀ x : X, (T x).Nonempty ∧ Bornology.IsBounded (T x)) := by rfl

@[simp]
lemma isNonemptyBoundedValued_iff [PseudoMetricSpace X] {T : X → Set X} :
    IsNonemptyBoundedValued T ↔ ∀ x : X, (T x).Nonempty ∧ Bornology.IsBounded (T x) := by rfl

lemma IsNonemptyBoundedValued.nonempty [PseudoMetricSpace X] {T : X → Set X}
    (hT : IsNonemptyBoundedValued T) (x : X) : (T x).Nonempty := (hT x).1

lemma IsNonemptyBoundedValued.isBounded [PseudoMetricSpace X] {T : X → Set X}
    (hT : IsNonemptyBoundedValued T) (x : X) : Bornology.IsBounded (T x) := (hT x).2

lemma IsNonemptyBoundedValued.isNonemptyValued [PseudoMetricSpace X] {T : X → Set X}
    (hT : IsNonemptyBoundedValued T) : IsNonemptyValued T :=
  fun x ↦ (hT x).1

lemma IsNonemptyBoundedValued.hausdorffEDist_ne_top [PseudoMetricSpace X] {T : X → Set X}
    (hT : IsNonemptyBoundedValued T) (x y : X) :
    Metric.hausdorffEDist (T x) (T y) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hT.nonempty x) (hT.nonempty y)
    (hT.isBounded x) (hT.isBounded y)

lemma IsNonemptyBoundedValued.hausdorffEDist_singleton_ne_top [PseudoMetricSpace X] {T : X → Set X}
    (hT : IsNonemptyBoundedValued T) (x y : X) :
    Metric.hausdorffEDist {x} (T y) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (singleton_nonempty x) (hT.nonempty y)
    isBounded_singleton (hT.isBounded y)

/-- The graph $\mathrm{Graph}(T) := \{(x, y) \in X \times X : y \in T(x)\}$ of a multivalued
operator $T : X \to \mathcal{P}(X)$ (`main.tex` lines 87–90). -/
def multivaluedGraph (T : X → Set X) : Set (X × X) :=
  {p : X × X | p.2 ∈ T p.1}

lemma multivaluedGraph_def (T : X → Set X) :
    multivaluedGraph T = {p : X × X | p.2 ∈ T p.1} := by rfl

@[simp]
lemma mem_multivaluedGraph_iff {T : X → Set X} {p : X × X} :
    p ∈ multivaluedGraph T ↔ p.2 ∈ T p.1 := by rfl

end OperatorFamilies

/-! ### Gap, Excess, and Pompeiu–Hausdorff Functionals -/

section Functionals

variable {X : Type*} [PseudoMetricSpace X]

/-- The extended gap functional $D_e(A, B) := \inf\{d_e(a, b) : a \in A,\; b \in B\}$ in
$\mathbb{R}_{\ge 0}^\infty$ (`main.tex` lines 96–100). -/
noncomputable def gapEDist (A B : Set X) : ℝ≥0∞ :=
  ⨅ a ∈ A, Metric.infEDist a B

lemma gapEDist_def (A B : Set X) :
    gapEDist A B = ⨅ a ∈ A, Metric.infEDist a B := by rfl

/-- The real gap functional $D(A, B) := \inf\{d(a, b) : a \in A,\; b \in B\}$ (`main.tex`
lines 96–100). -/
noncomputable def gapDist (A B : Set X) : ℝ :=
  (gapEDist A B).toReal

lemma gapDist_def (A B : Set X) :
    gapDist A B = (gapEDist A B).toReal := by rfl

@[simp]
theorem gapEDist_singleton_left (x : X) (B : Set X) :
    gapEDist {x} B = Metric.infEDist x B := by
  simp [gapEDist]

@[simp]
theorem gapDist_singleton_left (x : X) (B : Set X) :
    gapDist {x} B = Metric.infDist x B := by
  simp [gapDist, Metric.infDist]

@[simp]
theorem gapEDist_singleton_right (A : Set X) (y : X) :
    gapEDist A {y} = Metric.infEDist y A := by
  rw [gapEDist, Metric.infEDist]
  refine iInf_congr fun a ↦ iInf_congr fun _ ↦ ?_
  rw [Metric.infEDist_singleton, edist_comm]

@[simp]
theorem gapDist_singleton_right (A : Set X) (y : X) :
    gapDist A {y} = Metric.infDist y A := by
  simp [gapDist, Metric.infDist]

theorem gapDist_nonneg (A B : Set X) : 0 ≤ gapDist A B :=
  ENNReal.toReal_nonneg

/-- The extended excess functional $e_e(A, B) := \sup\{D_e(a, B) : a \in A\}$ in
$\mathbb{R}_{\ge 0}^\infty$ (`main.tex` lines 102–106). -/
noncomputable def excessEDist (A B : Set X) : ℝ≥0∞ :=
  ⨆ a ∈ A, Metric.infEDist a B

lemma excessEDist_def (A B : Set X) :
    excessEDist A B = ⨆ a ∈ A, Metric.infEDist a B := by rfl

/-- The real excess functional $e(A, B) := \sup\{D(a, B) : a \in A\}$ when finite (`main.tex`
lines 102–106). -/
noncomputable def excessDist (A B : Set X) : ℝ :=
  (excessEDist A B).toReal

lemma excessDist_def (A B : Set X) :
    excessDist A B = (excessEDist A B).toReal := by rfl

/-- The Pompeiu–Hausdorff extended functional equals $\max\{e_e(A, B), e_e(B, A)\}$ (`main.tex`
lines 108–113). -/
theorem hausdorffEDist_eq_max_excessEDist (A B : Set X) :
    Metric.hausdorffEDist A B = max (excessEDist A B) (excessEDist B A) :=
  Metric.hausdorffEDist_def A B

/-- When $H_e(A, B) \ne \top$, the real Pompeiu–Hausdorff distance satisfies
$H(A, B) = \max\{e(A, B), e(B, A)\}$ (`main.tex` lines 108–113). -/
theorem hausdorffDist_eq_max_excessDist {A B : Set X} (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    Metric.hausdorffDist A B = max (excessDist A B) (excessDist B A) := by
  have h1 : excessEDist A B ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (by rw [hausdorffEDist_eq_max_excessEDist]; exact le_max_left _ _)
  have h2 : excessEDist B A ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (by rw [hausdorffEDist_eq_max_excessEDist]; exact le_max_right _ _)
  rw [Metric.hausdorffDist, hausdorffEDist_eq_max_excessEDist, ENNReal.toReal_max h1 h2,
    excessDist, excessDist]

/-- Point-to-set distance from $a \in A$ to $B$ is bounded by $H(A, B)$ when
$H_e(A, B) \ne \top$. -/
theorem infDist_le_hausdorffDist_of_mem {A B : Set X} {a : X} (ha : a ∈ A)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    Metric.infDist a B ≤ Metric.hausdorffDist A B := by
  rw [Metric.infDist, Metric.hausdorffDist]
  exact ENNReal.toReal_mono hfin (Metric.infEDist_le_hausdorffEDist_of_mem ha)

/-- For a singleton $\{x^*\}$ and any nonempty set $A$,
$H_e(A, \{x^*\}) = \sup_{a \in A} d_e(a, x^*)$. -/
theorem hausdorffEDist_singleton_right_of_nonempty {A : Set X} (hA : A.Nonempty) (x_star : X) :
    Metric.hausdorffEDist A {x_star} = ⨆ a ∈ A, edist a x_star := by
  rw [Metric.hausdorffEDist_def]
  have hleft : (⨆ a ∈ A, Metric.infEDist a {x_star}) = ⨆ a ∈ A, edist a x_star := by
    simp only [Metric.infEDist_singleton]
  have hright : (⨆ b ∈ ({x_star} : Set X), Metric.infEDist b A) ≤ ⨆ a ∈ A, edist a x_star := by
    rcases hA with ⟨a₀, ha₀⟩
    simp only [iSup_singleton]
    exact (Metric.infEDist_le_edist_of_mem ha₀).trans
      (by simpa [edist_comm] using le_iSup₂ (f := fun a (_ : a ∈ A) ↦ edist a x_star) a₀ ha₀)
  rw [hleft, sup_eq_left.mpr hright]

/-- For a nonempty set $A$ with $H_e(A, \{x^*\}) \ne \top$, $a \in A$ implies
$d(a, x^*) \le H(A, \{x^*\})$. -/
theorem dist_le_hausdorffDist_singleton_right {A : Set X} {a x_star : X} (ha : a ∈ A)
    (hfin : Metric.hausdorffEDist A {x_star} ≠ ⊤) :
    dist a x_star ≤ Metric.hausdorffDist A {x_star} := by
  simpa only [Metric.infDist_singleton] using infDist_le_hausdorffDist_of_mem ha hfin

/-- For a nonempty set $A \subseteq X$ and $x^* \in X$, if every $a \in A$ satisfies
$d(a, x^*) \le C$, then $H_e(A, \{x^*\}) \le \mathrm{ofReal}(C)$. -/
theorem hausdorffEDist_singleton_right_le_of_forall_dist_le {A : Set X} (hA : A.Nonempty)
    {x_star : X} {C : ℝ} (hd : ∀ a ∈ A, dist a x_star ≤ C) :
    Metric.hausdorffEDist A {x_star} ≤ ENNReal.ofReal C := by
  rw [hausdorffEDist_singleton_right_of_nonempty hA x_star]
  refine iSup₂_le fun a ha ↦ ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hd a ha)

theorem hausdorffDist_singleton_right_le_of_forall_dist_le {A : Set X} (hA : A.Nonempty)
    {x_star : X} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ a ∈ A, dist a x_star ≤ C) :
    Metric.hausdorffDist A {x_star} ≤ C := by
  have hed : Metric.hausdorffEDist A {x_star} ≤ ENNReal.ofReal C :=
    hausdorffEDist_singleton_right_le_of_forall_dist_le hA hd
  rw [Metric.hausdorffDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans (by rw [ENNReal.toReal_ofReal hC])

end Functionals

/-! ### Weakly Picard Operators, Successive Approximations, Iterates, and Picard Operators -/

section PicardOperators

variable {X : Type*}

/-- A sequence $(u_n)_{n \in \mathbb{N}}$ in $X$ is a *sequence of successive approximations* of
$T : X \to \mathcal{P}(X)$ starting at $(x, y)$ if $u_0 = x$, $u_1 = y$, and $u_{n+1} \in T(u_n)$
for all $n \in \mathbb{N}$ (Remark 1, `main.tex` lines 124–126). -/
def IsSuccessiveApproximation (T : X → Set X) (x y : X) (u : ℕ → X) : Prop :=
  u 0 = x ∧ u 1 = y ∧ ∀ n : ℕ, u (n + 1) ∈ T (u n)

lemma isSuccessiveApproximation_def (T : X → Set X) (x y : X) (u : ℕ → X) :
    IsSuccessiveApproximation T x y u =
      (u 0 = x ∧ u 1 = y ∧ ∀ n : ℕ, u (n + 1) ∈ T (u n)) := by rfl

@[simp]
lemma isSuccessiveApproximation_iff {T : X → Set X} {x y : X} {u : ℕ → X} :
    IsSuccessiveApproximation T x y u ↔
      u 0 = x ∧ u 1 = y ∧ ∀ n : ℕ, u (n + 1) ∈ T (u n) := by rfl

/-- Definition 1 (`\label{def2}`, `main.tex` lines 116–123): An operator $T : X \to P(X)$ is a
*multivalued weakly Picard ($\mathcal{MWP}$) operator* if $T$ is nonempty-valued and for each
$x \in X$ and each $y \in T(x)$ there exists a sequence of successive approximations starting at
$(x, y)$ converging to a fixed point of $T$. -/
def IsMWPOperator [TopologicalSpace X] (T : X → Set X) : Prop :=
  IsNonemptyValued T ∧
    ∀ x : X, ∀ y ∈ T x, ∃ u : ℕ → X,
      IsSuccessiveApproximation T x y u ∧
        ∃ z ∈ Function.multivaluedFixedPoints T, Filter.Tendsto u Filter.atTop (nhds z)

lemma isMWPOperator_def [TopologicalSpace X] (T : X → Set X) :
    IsMWPOperator T =
      (IsNonemptyValued T ∧
        ∀ x : X, ∀ y ∈ T x, ∃ u : ℕ → X,
          IsSuccessiveApproximation T x y u ∧
            ∃ z ∈ Function.multivaluedFixedPoints T,
              Filter.Tendsto u Filter.atTop (nhds z)) := by rfl

@[simp]
lemma isMWPOperator_iff [TopologicalSpace X] {T : X → Set X} :
    IsMWPOperator T ↔
      IsNonemptyValued T ∧
        ∀ x : X, ∀ y ∈ T x, ∃ u : ℕ → X,
          IsSuccessiveApproximation T x y u ∧
            ∃ z ∈ Function.multivaluedFixedPoints T, Filter.Tendsto u Filter.atTop (nhds z) := by
  rfl

/-- A closed-valued operator satisfies `Metric.IsMultivaluedWeaklyPicard` if and only if it
satisfies `IsMWPOperator`. -/
theorem isMultivaluedWeaklyPicard_iff_isMWPOperator [TopologicalSpace X] {T : X → Set X}
    (hclosed : Metric.IsClosedValued T) :
    Metric.IsMultivaluedWeaklyPicard T ↔ IsMWPOperator T := by
  simp only [Metric.isMultivaluedWeaklyPicard_iff, isMWPOperator_iff,
    isSuccessiveApproximation_iff, Metric.isNonemptyClosedValued_iff, isNonemptyValued_iff]
  refine and_congr ⟨fun h x ↦ (h x).1, fun h x ↦ ⟨h x, hclosed x⟩⟩ (forall_congr' fun x ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ exists_congr fun u ↦ by tauto)

/-- The multivalued set image $T(Y) := \bigcup_{u \in Y} T(u)$ of a subset $Y \subseteq X$ under
$T : X \to \mathcal{P}(X)$ (`main.tex` line 188). -/
def multivaluedSetImage (T : X → Set X) (Y : Set X) : Set X :=
  ⋃ u ∈ Y, T u

lemma multivaluedSetImage_def (T : X → Set X) (Y : Set X) :
    multivaluedSetImage T Y = ⋃ u ∈ Y, T u := by rfl

@[simp]
lemma mem_multivaluedSetImage_iff {T : X → Set X} {Y : Set X} {v : X} :
    v ∈ multivaluedSetImage T Y ↔ ∃ u ∈ Y, v ∈ T u := by
  simp [multivaluedSetImage]

@[simp]
lemma multivaluedSetImage_singleton (T : X → Set X) (x : X) :
    multivaluedSetImage T {x} = T x := by
  ext v
  simp

lemma IsNonemptyValued.nonempty_multivaluedSetImage {T : X → Set X} (hT : IsNonemptyValued T)
    {Y : Set X} (hY : Y.Nonempty) : (multivaluedSetImage T Y).Nonempty := by
  rcases hY with ⟨u, hu⟩
  rcases hT u with ⟨v, hv⟩
  exact ⟨v, mem_multivaluedSetImage_iff.mpr ⟨u, hu, hv⟩⟩

/-- The sequence of multivalued iterates $T^n(x)$ of $T : X \to \mathcal{P}(X)$, defined by
$T^0(x) = \{x\}$ and $T^{n+1}(x) = T(T^n(x)) = \bigcup_{u \in T^n(x)} T(u)$ so that
$T^1(x) = T(x)$ (`main.tex` lines 131, 177–197). -/
@[expose]
def multivaluedIterate (T : X → Set X) : ℕ → X → Set X
  | 0, x => {x}
  | n + 1, x => multivaluedSetImage T (multivaluedIterate T n x)

@[simp]
lemma multivaluedIterate_zero (T : X → Set X) (x : X) :
    multivaluedIterate T 0 x = {x} := rfl

@[simp]
lemma multivaluedIterate_succ (T : X → Set X) (n : ℕ) (x : X) :
    multivaluedIterate T (n + 1) x = multivaluedSetImage T (multivaluedIterate T n x) := rfl

lemma multivaluedIterate_one (T : X → Set X) (x : X) :
    multivaluedIterate T 1 x = T x := by
  simp [multivaluedIterate]

lemma IsNonemptyValued.nonempty_multivaluedIterate {T : X → Set X} (hT : IsNonemptyValued T)
    (n : ℕ) (x : X) : (multivaluedIterate T n x).Nonempty := by
  induction n with
  | zero => exact singleton_nonempty x
  | succ k ih => exact hT.nonempty_multivaluedSetImage ih

/-- Definition 2 (`main.tex` lines 127–133): An operator $T : X \to P(X)$ is a *multivalued Picard
($\mathcal{MP}$) operator* if $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{x^*\}$ for some $x^* \in X$
and $T^n(x) \xrightarrow{H} \{x^*\}$ as $n \to \infty$ for every $x \in X$. -/
def IsMultivaluedPicard [PseudoMetricSpace X] (T : X → Set X) : Prop :=
  IsNonemptyValued T ∧
    ∃ x_star : X,
      Function.strictMultivaluedFixedPoints T = {x_star} ∧
      Function.multivaluedFixedPoints T = {x_star} ∧
      ∀ x : X,
        Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (multivaluedIterate T n x) {x_star})
          Filter.atTop (nhds 0)

lemma isMultivaluedPicard_def [PseudoMetricSpace X] (T : X → Set X) :
    IsMultivaluedPicard T =
      (IsNonemptyValued T ∧
        ∃ x_star : X,
          Function.strictMultivaluedFixedPoints T = {x_star} ∧
          Function.multivaluedFixedPoints T = {x_star} ∧
          ∀ x : X,
            Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (multivaluedIterate T n x) {x_star})
              Filter.atTop (nhds 0)) := by rfl

@[simp]
lemma isMultivaluedPicard_iff [PseudoMetricSpace X] {T : X → Set X} :
    IsMultivaluedPicard T ↔
      IsNonemptyValued T ∧
        ∃ x_star : X,
          Function.strictMultivaluedFixedPoints T = {x_star} ∧
          Function.multivaluedFixedPoints T = {x_star} ∧
          ∀ x : X,
            Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (multivaluedIterate T n x) {x_star})
              Filter.atTop (nhds 0) := by rfl

/-- An increasing mapping $\Psi : \mathbb{R}_+ \to \mathbb{R}_+$ that is continuous at $0$ with
$\Psi(0) = 0$ (Definition 3, `main.tex` lines 134–137). -/
def IsComparisonPsi (Ψ : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ Ψ t) ∧ MonotoneOn Ψ (Set.Ici 0) ∧ ContinuousWithinAt Ψ (Set.Ici 0) 0 ∧ Ψ 0 = 0

lemma isComparisonPsi_def (Ψ : ℝ → ℝ) :
    IsComparisonPsi Ψ =
      ((∀ t ≥ 0, 0 ≤ Ψ t) ∧ MonotoneOn Ψ (Set.Ici 0) ∧
        ContinuousWithinAt Ψ (Set.Ici 0) 0 ∧ Ψ 0 = 0) := by rfl

@[simp]
lemma isComparisonPsi_iff {Ψ : ℝ → ℝ} :
    IsComparisonPsi Ψ ↔
      (∀ t ≥ 0, 0 ≤ Ψ t) ∧ MonotoneOn Ψ (Set.Ici 0) ∧
        ContinuousWithinAt Ψ (Set.Ici 0) 0 ∧ Ψ 0 = 0 := by rfl

/-- Any linear scaling $\Psi(t) = C t$ with $C \ge 0$ satisfies `IsComparisonPsi`. -/
theorem isComparisonPsi_mul_const {C : ℝ} (hC : 0 ≤ C) :
    IsComparisonPsi (fun t : ℝ ↦ C * t) := by
  refine ⟨fun t ht ↦ mul_nonneg hC ht, fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hC, ?_,
    mul_zero C⟩
  exact (continuous_const.mul continuous_id).continuousWithinAt

/-- Definition 3 (`main.tex` lines 134–137): A multivalued Picard operator $T : X \to P(X)$ is a
*$\Psi$-multivalued Picard ($\Psi$-$\mathcal{MP}$) operator* if $\Psi$ is a comparison function and
the unique strict fixed point $x^*$ satisfies $d(x, x^*) \le \Psi(D(x, T(x)))$ for all $x \in X$. -/
def IsPsiMultivaluedPicard [PseudoMetricSpace X] (Ψ : ℝ → ℝ) (T : X → Set X) : Prop :=
  IsComparisonPsi Ψ ∧ IsNonemptyValued T ∧
    ∃ x_star : X,
      Function.strictMultivaluedFixedPoints T = {x_star} ∧
      Function.multivaluedFixedPoints T = {x_star} ∧
      (∀ x : X,
        Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (multivaluedIterate T n x) {x_star})
          Filter.atTop (nhds 0)) ∧
      (∀ x : X, dist x x_star ≤ Ψ (Metric.infDist x (T x)))

lemma isPsiMultivaluedPicard_def [PseudoMetricSpace X] (Ψ : ℝ → ℝ) (T : X → Set X) :
    IsPsiMultivaluedPicard Ψ T =
      (IsComparisonPsi Ψ ∧ IsNonemptyValued T ∧
        ∃ x_star : X,
          Function.strictMultivaluedFixedPoints T = {x_star} ∧
          Function.multivaluedFixedPoints T = {x_star} ∧
          (∀ x : X,
            Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (multivaluedIterate T n x) {x_star})
              Filter.atTop (nhds 0)) ∧
          (∀ x : X, dist x x_star ≤ Ψ (Metric.infDist x (T x)))) := by rfl

@[simp]
lemma isPsiMultivaluedPicard_iff [PseudoMetricSpace X] {Ψ : ℝ → ℝ} {T : X → Set X} :
    IsPsiMultivaluedPicard Ψ T ↔
      IsComparisonPsi Ψ ∧ IsNonemptyValued T ∧
        ∃ x_star : X,
          Function.strictMultivaluedFixedPoints T = {x_star} ∧
          Function.multivaluedFixedPoints T = {x_star} ∧
          (∀ x : X,
            Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (multivaluedIterate T n x) {x_star})
              Filter.atTop (nhds 0)) ∧
          (∀ x : X, dist x x_star ≤ Ψ (Metric.infDist x (T x))) := by rfl

lemma IsPsiMultivaluedPicard.isMultivaluedPicard [PseudoMetricSpace X] {Ψ : ℝ → ℝ} {T : X → Set X}
    (h : IsPsiMultivaluedPicard Ψ T) : IsMultivaluedPicard T := by
  rcases h with ⟨-, hne, x_star, hsfix, hfix, htend, -⟩
  exact ⟨hne, x_star, hsfix, hfix, htend⟩

/-- Remark 2 (`main.tex` lines 138–140): $T$ satisfies the *strong retraction-displacement
condition* if it has a unique strict fixed point $\mathrm{SFix}(T) = \{x^*\}$ and there exists a
comparison function $\Psi$ such that $d(x, x^*) \le \Psi(D(x, T(x)))$ for all $x \in X$. -/
def HasStrongRetractionDisplacement [PseudoMetricSpace X] (T : X → Set X) : Prop :=
  ∃ Ψ : ℝ → ℝ, IsComparisonPsi Ψ ∧
    ∃ x_star : X,
      Function.strictMultivaluedFixedPoints T = {x_star} ∧
      ∀ x : X, dist x x_star ≤ Ψ (Metric.infDist x (T x))

lemma hasStrongRetractionDisplacement_def [PseudoMetricSpace X] (T : X → Set X) :
    HasStrongRetractionDisplacement T =
      (∃ Ψ : ℝ → ℝ, IsComparisonPsi Ψ ∧
        ∃ x_star : X,
          Function.strictMultivaluedFixedPoints T = {x_star} ∧
          ∀ x : X, dist x x_star ≤ Ψ (Metric.infDist x (T x))) := by rfl

@[simp]
lemma hasStrongRetractionDisplacement_iff [PseudoMetricSpace X] {T : X → Set X} :
    HasStrongRetractionDisplacement T ↔
      ∃ Ψ : ℝ → ℝ, IsComparisonPsi Ψ ∧
        ∃ x_star : X,
          Function.strictMultivaluedFixedPoints T = {x_star} ∧
          ∀ x : X, dist x x_star ≤ Ψ (Metric.infDist x (T x)) := by rfl

lemma IsPsiMultivaluedPicard.hasStrongRetractionDisplacement [PseudoMetricSpace X] {Ψ : ℝ → ℝ}
    {T : X → Set X} (h : IsPsiMultivaluedPicard Ψ T) : HasStrongRetractionDisplacement T := by
  rcases h with ⟨hΨ, -, x_star, hsfix, -, -, hbound⟩
  exact ⟨Ψ, hΨ, x_star, hsfix, hbound⟩

end PicardOperators

/-! ### Stability, Well-Posedness, and Strong Quasi-Contraction Conditions -/

section StabilityDefinitions

variable {X : Type*} [PseudoMetricSpace X]

/-- Definition 2.2 (`main.tex` lines 224–228): The strict fixed point problem $T(x) = \{x\}$ is
*well-posed in the sense of Reich and Zaslavski* if $\mathrm{SFix}(T) = \{x^*\}$ for some
$x^* \in X$ and every sequence $(u_n)_{n \in \mathbb{N}}$ in $X$ satisfying
$D(u_n, T(u_n)) \to 0$ converges to $x^*$. -/
def IsReichZaslavskiWellPosed (T : X → Set X) : Prop :=
  ∃ x_star : X,
    Function.strictMultivaluedFixedPoints T = {x_star} ∧
    ∀ u : ℕ → X,
      Filter.Tendsto (fun n ↦ Metric.infDist (u n) (T (u n))) Filter.atTop (nhds 0) →
      Filter.Tendsto u Filter.atTop (nhds x_star)

lemma isReichZaslavskiWellPosed_def (T : X → Set X) :
    IsReichZaslavskiWellPosed T =
      (∃ x_star : X,
        Function.strictMultivaluedFixedPoints T = {x_star} ∧
        ∀ u : ℕ → X,
          Filter.Tendsto (fun n ↦ Metric.infDist (u n) (T (u n))) Filter.atTop (nhds 0) →
          Filter.Tendsto u Filter.atTop (nhds x_star)) := by rfl

@[simp]
lemma isReichZaslavskiWellPosed_iff {T : X → Set X} :
    IsReichZaslavskiWellPosed T ↔
      ∃ x_star : X,
        Function.strictMultivaluedFixedPoints T = {x_star} ∧
        ∀ u : ℕ → X,
          Filter.Tendsto (fun n ↦ Metric.infDist (u n) (T (u n))) Filter.atTop (nhds 0) →
          Filter.Tendsto u Filter.atTop (nhds x_star) := by rfl

/-- Well-posedness in the sense of Reich and Zaslavski implies Pompeiu–Hausdorff endpoint
well-posedness `Metric.IsMultivaluedWellPosed`. -/
theorem IsReichZaslavskiWellPosed.isMultivaluedWellPosed {T : X → Set X}
    (h : IsReichZaslavskiWellPosed T) :
    Metric.IsMultivaluedWellPosed T := by
  rcases h with ⟨x_star, hsfix, hu⟩
  rw [Metric.isMultivaluedWellPosed_iff]
  refine ⟨x_star, hsfix, fun u htend ↦ ?_⟩
  have hle : ∀ n, Metric.infEDist (u n) (T (u n)) ≤ Metric.hausdorffEDist {u n} (T (u n)) :=
    fun n ↦ Metric.infEDist_le_hausdorffEDist_of_mem (mem_singleton (u n))
  have hinf_edist : Filter.Tendsto (fun n ↦ Metric.infEDist (u n) (T (u n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ zero_le) hle
  have hinf_dist : Filter.Tendsto (fun n ↦ Metric.infDist (u n) (T (u n))) atTop (𝓝 0) := by
    simpa only [Metric.infDist, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hinf_edist
  exact tendsto_iff_dist_tendsto_zero.mp (hu u hinf_dist)

/-- The strong retraction-displacement condition implies well-posedness of the strict fixed point
problem in the sense of Reich and Zaslavski. -/
theorem HasStrongRetractionDisplacement.isReichZaslavskiWellPosed {T : X → Set X}
    (h : HasStrongRetractionDisplacement T) : IsReichZaslavskiWellPosed T := by
  rcases h with ⟨Ψ, ⟨-, -, hcont, hΨ0⟩, x_star, hsfix, hbound⟩
  refine ⟨x_star, hsfix, fun u hu ↦ tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hΨ_tend : Filter.Tendsto (fun n ↦ Ψ (Metric.infDist (u n) (T (u n)))) atTop (𝓝 0) := by
    rw [← hΨ0]
    exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg))
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hbound (u n)) hΨ_tend

/-- Definition 2.4 (`main.tex` lines 250–254): The strict fixed point problem $T(x) = \{x\}$ has
the *Ostrowski stability property* if $\mathrm{SFix}(T) = \{x^*\}$ for some $x^* \in X$ and every
sequence $(v_n)_{n \in \mathbb{N}}$ in $X$ satisfying $D(v_{n+1}, T(v_n)) \to 0$ converges to
$x^*$. -/
def HasOstrowskiStability (T : X → Set X) : Prop :=
  ∃ x_star : X,
    Function.strictMultivaluedFixedPoints T = {x_star} ∧
    ∀ v : ℕ → X,
      Filter.Tendsto (fun n ↦ Metric.infDist (v (n + 1)) (T (v n))) Filter.atTop (nhds 0) →
      Filter.Tendsto v Filter.atTop (nhds x_star)

lemma hasOstrowskiStability_def (T : X → Set X) :
    HasOstrowskiStability T =
      (∃ x_star : X,
        Function.strictMultivaluedFixedPoints T = {x_star} ∧
        ∀ v : ℕ → X,
          Filter.Tendsto (fun n ↦ Metric.infDist (v (n + 1)) (T (v n))) Filter.atTop (nhds 0) →
          Filter.Tendsto v Filter.atTop (nhds x_star)) := by rfl

@[simp]
lemma hasOstrowskiStability_iff {T : X → Set X} :
    HasOstrowskiStability T ↔
      ∃ x_star : X,
        Function.strictMultivaluedFixedPoints T = {x_star} ∧
        ∀ v : ℕ → X,
          Filter.Tendsto (fun n ↦ Metric.infDist (v (n + 1)) (T (v n))) Filter.atTop (nhds 0) →
          Filter.Tendsto v Filter.atTop (nhds x_star) := by rfl

/-- Definition 2.7 (`\label{def DDE}`, `main.tex` lines 287–294): The strict fixed point problem
$T(x) = \{x\}$ has the *data dependence property* if there exists $c > 0$ such that for every
multivalued operator $F : X \to P(X)$ with $\mathrm{SFix}(F) \ne \emptyset$ and every $\eta > 0$
satisfying $H(T(x), F(x)) \le \eta$ for all $x \in X$, for each $x^* \in \mathrm{SFix}(T)$ there
exists $u^* \in \mathrm{SFix}(F)$ such that $d(x^*, u^*) \le c \eta$. -/
def HasStrictDataDependence (T : X → Set X) : Prop :=
  ∃ c > 0,
    ∀ F : X → Set X, IsNonemptyValued F → (Function.strictMultivaluedFixedPoints F).Nonempty →
      ∀ η > 0, (∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η) →
        ∀ x_star ∈ Function.strictMultivaluedFixedPoints T,
          ∃ u_star ∈ Function.strictMultivaluedFixedPoints F, dist x_star u_star ≤ c * η

lemma hasStrictDataDependence_def (T : X → Set X) :
    HasStrictDataDependence T =
      (∃ c > 0,
        ∀ F : X → Set X, IsNonemptyValued F → (Function.strictMultivaluedFixedPoints F).Nonempty →
          ∀ η > 0, (∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η) →
            ∀ x_star ∈ Function.strictMultivaluedFixedPoints T,
              ∃ u_star ∈ Function.strictMultivaluedFixedPoints F,
                dist x_star u_star ≤ c * η) := by rfl

@[simp]
lemma hasStrictDataDependence_iff {T : X → Set X} :
    HasStrictDataDependence T ↔
      ∃ c > 0,
        ∀ F : X → Set X, IsNonemptyValued F → (Function.strictMultivaluedFixedPoints F).Nonempty →
          ∀ η > 0, (∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η) →
            ∀ x_star ∈ Function.strictMultivaluedFixedPoints T,
              ∃ u_star ∈ Function.strictMultivaluedFixedPoints F,
                dist x_star u_star ≤ c * η := by rfl

/-- Definition 2.9 (`main.tex` lines 307–312): The strict fixed point problem $T(x) = \{x\}$ is
*Ulam–Hyers stable* if there exists $c > 0$ such that for any $\varepsilon > 0$ and any
$y^* \in X$ satisfying $D(y^*, T(y^*)) \le \varepsilon$, there exists $x^* \in \mathrm{SFix}(T)$
such that $d(y^*, x^*) \le c \varepsilon$. -/
def IsUlamHyersStable (T : X → Set X) : Prop :=
  ∃ c > 0,
    ∀ ε > 0, ∀ y_star : X, Metric.infDist y_star (T y_star) ≤ ε →
      ∃ x_star ∈ Function.strictMultivaluedFixedPoints T, dist y_star x_star ≤ c * ε

lemma isUlamHyersStable_def (T : X → Set X) :
    IsUlamHyersStable T =
      (∃ c > 0,
        ∀ ε > 0, ∀ y_star : X, Metric.infDist y_star (T y_star) ≤ ε →
          ∃ x_star ∈ Function.strictMultivaluedFixedPoints T,
            dist y_star x_star ≤ c * ε) := by rfl

@[simp]
lemma isUlamHyersStable_iff {T : X → Set X} :
    IsUlamHyersStable T ↔
      ∃ c > 0,
        ∀ ε > 0, ∀ y_star : X, Metric.infDist y_star (T y_star) ≤ ε →
          ∃ x_star ∈ Function.strictMultivaluedFixedPoints T, dist y_star x_star ≤ c * ε := by rfl

/-- Definition 2.12 (`main.tex` lines 345–349): An operator $T : X \to P(X)$ is a *multivalued
strong quasi-contraction* if $\mathrm{SFix}(T) \ne \emptyset$ and there exists $l \in (0, 1)$ such
that $D(T(x), x^*) \le l d(x, x^*)$ for all $x^* \in \mathrm{SFix}(T)$ and all $x \in X$. -/
def IsMultivaluedStrongQuasiContraction (T : X → Set X) : Prop :=
  (Function.strictMultivaluedFixedPoints T).Nonempty ∧
    ∃ l ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x_star ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
        Metric.infDist x_star (T x) ≤ l * dist x x_star

lemma isMultivaluedStrongQuasiContraction_def (T : X → Set X) :
    IsMultivaluedStrongQuasiContraction T =
      ((Function.strictMultivaluedFixedPoints T).Nonempty ∧
        ∃ l ∈ Set.Ioo (0 : ℝ) 1,
          ∀ x_star ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
            Metric.infDist x_star (T x) ≤ l * dist x x_star) := by rfl

@[simp]
lemma isMultivaluedStrongQuasiContraction_iff {T : X → Set X} :
    IsMultivaluedStrongQuasiContraction T ↔
      (Function.strictMultivaluedFixedPoints T).Nonempty ∧
        ∃ l ∈ Set.Ioo (0 : ℝ) 1,
          ∀ x_star ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
            Metric.infDist x_star (T x) ≤ l * dist x x_star := by rfl

end StabilityDefinitions

/-- Remark 2.13 (`main.tex` lines 350–357): If $T$ is a multivalued strong quasi-contraction on a
metric space $X$, then $\mathrm{SFix}(T) = \{x^*\}$ for a unique $x^* \in X$. -/
theorem IsMultivaluedStrongQuasiContraction.strictFixedPoints_eq_singleton
    {X : Type*} [MetricSpace X] {T : X → Set X} (hT : IsMultivaluedStrongQuasiContraction T) :
    ∃ x_star : X, Function.strictMultivaluedFixedPoints T = {x_star} := by
  rcases hT with ⟨⟨x_star, hx_star⟩, l, ⟨_, hl1⟩, hbound⟩
  refine ⟨x_star, Set.Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr hx_star)⟩
  have hle : Metric.infDist x_star (T y) ≤ l * dist y x_star := hbound x_star hx_star y
  rw [Function.mem_strictMultivaluedFixedPoints.mp hy, Metric.infDist_singleton,
    dist_comm x_star y] at hle
  have h0 : dist y x_star = 0 := by
    nlinarith [dist_nonneg (x := y) (y := x_star)]
  exact dist_eq_zero.mp h0

/-! ### Contraction-Type Conditions (Ćirić, Ćirić–Reich–Rus, and Hardy–Rogers) -/

section ContractionConditions

variable {X : Type*} [PseudoMetricSpace X]

/-- The multivalued Ćirić type contraction inequality from Section 2 (`main.tex` lines 148–151):
$H(T(x), T(y)) \le \alpha d(x, y) + \beta D(x, T(y)) + \gamma D(y, T(x))$ for all $x, y \in X$,
with $\alpha, \beta, \gamma \ge 0$ and $\alpha + \beta + \gamma < 1$. -/
def IsMultivaluedCiricContraction (α β γ : ℝ) (T : X → Set X) : Prop :=
  0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ < 1 ∧
    ∀ x y : X,
      Metric.hausdorffEDist (T x) (T y) ≤
        ENNReal.ofReal (α * dist x y + β * Metric.infDist x (T y) + γ * Metric.infDist y (T x))

lemma isMultivaluedCiricContraction_def (α β γ : ℝ) (T : X → Set X) :
    IsMultivaluedCiricContraction α β γ T =
      (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ < 1 ∧
        ∀ x y : X,
          Metric.hausdorffEDist (T x) (T y) ≤
            ENNReal.ofReal
              (α * dist x y + β * Metric.infDist x (T y) + γ * Metric.infDist y (T x))) := by rfl

@[simp]
lemma isMultivaluedCiricContraction_iff {α β γ : ℝ} {T : X → Set X} :
    IsMultivaluedCiricContraction α β γ T ↔
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ < 1 ∧
        ∀ x y : X,
          Metric.hausdorffEDist (T x) (T y) ≤
            ENNReal.ofReal
              (α * dist x y + β * Metric.infDist x (T y) + γ * Metric.infDist y (T x)) := by rfl

lemma IsMultivaluedCiricContraction.hausdorffEDist_ne_top {α β γ : ℝ} {T : X → Set X}
    (h : IsMultivaluedCiricContraction α β γ T) (x y : X) :
    Metric.hausdorffEDist (T x) (T y) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.2.2.2.2 x y)

lemma IsMultivaluedCiricContraction.hausdorffDist_le {α β γ : ℝ} {T : X → Set X}
    (h : IsMultivaluedCiricContraction α β γ T) (x y : X) :
    Metric.hausdorffDist (T x) (T y) ≤
      α * dist x y + β * Metric.infDist x (T y) + γ * Metric.infDist y (T x) := by
  rcases h with ⟨hα, hβ, hγ, _, hH⟩
  have h1 : 0 ≤ dist x y := dist_nonneg
  have h2 : 0 ≤ Metric.infDist x (T y) := Metric.infDist_nonneg
  have h3 : 0 ≤ Metric.infDist y (T x) := Metric.infDist_nonneg
  have hrhs : 0 ≤ α * dist x y + β * Metric.infDist x (T y) + γ * Metric.infDist y (T x) := by
    positivity
  rw [Metric.hausdorffDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hH x y)).trans
    (by rw [ENNReal.toReal_ofReal hrhs])

/-- When $T$ has finite Hausdorff distances, the Ćirić contraction condition is equivalent to the
real `Metric.hausdorffDist` inequality. -/
theorem isMultivaluedCiricContraction_iff_hausdorffDist {α β γ : ℝ} {T : X → Set X}
    (hfin : ∀ x y : X, Metric.hausdorffEDist (T x) (T y) ≠ ⊤) :
    IsMultivaluedCiricContraction α β γ T ↔
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ < 1 ∧
        ∀ x y : X,
          Metric.hausdorffDist (T x) (T y) ≤
            α * dist x y + β * Metric.infDist x (T y) + γ * Metric.infDist y (T x) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.hausdorffDist_le⟩, ?_⟩
  rintro ⟨hα, hβ, hγ, habc, hH⟩
  refine ⟨hα, hβ, hγ, habc, fun x y ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (hfin x y)]
  exact ENNReal.ofReal_le_ofReal (hH x y)

/-- The multivalued Ćirić–Reich–Rus type contraction inequality from Section 3 (`main.tex`
lines 377–379):
$H(T(x), T(y)) \le \alpha d(x, y) + \beta D(x, T(x)) + \gamma D(y, T(y))$ for all $x, y \in X$,
with $\alpha, \beta, \gamma \ge 0$ and $\alpha < 1$. -/
def IsMultivaluedCiricReichRusContraction (α β γ : ℝ) (T : X → Set X) : Prop :=
  0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α < 1 ∧
    ∀ x y : X,
      Metric.hausdorffEDist (T x) (T y) ≤
        ENNReal.ofReal (α * dist x y + β * Metric.infDist x (T x) + γ * Metric.infDist y (T y))

lemma isMultivaluedCiricReichRusContraction_def (α β γ : ℝ) (T : X → Set X) :
    IsMultivaluedCiricReichRusContraction α β γ T =
      (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α < 1 ∧
        ∀ x y : X,
          Metric.hausdorffEDist (T x) (T y) ≤
            ENNReal.ofReal
              (α * dist x y + β * Metric.infDist x (T x) + γ * Metric.infDist y (T y))) := by rfl

@[simp]
lemma isMultivaluedCiricReichRusContraction_iff {α β γ : ℝ} {T : X → Set X} :
    IsMultivaluedCiricReichRusContraction α β γ T ↔
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α < 1 ∧
        ∀ x y : X,
          Metric.hausdorffEDist (T x) (T y) ≤
            ENNReal.ofReal
              (α * dist x y + β * Metric.infDist x (T x) + γ * Metric.infDist y (T y)) := by rfl

lemma IsMultivaluedCiricReichRusContraction.hausdorffEDist_ne_top {α β γ : ℝ} {T : X → Set X}
    (h : IsMultivaluedCiricReichRusContraction α β γ T) (x y : X) :
    Metric.hausdorffEDist (T x) (T y) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.2.2.2.2 x y)

lemma IsMultivaluedCiricReichRusContraction.hausdorffDist_le {α β γ : ℝ} {T : X → Set X}
    (h : IsMultivaluedCiricReichRusContraction α β γ T) (x y : X) :
    Metric.hausdorffDist (T x) (T y) ≤
      α * dist x y + β * Metric.infDist x (T x) + γ * Metric.infDist y (T y) := by
  rcases h with ⟨hα, hβ, hγ, _, hH⟩
  have h1 : 0 ≤ dist x y := dist_nonneg
  have h2 : 0 ≤ Metric.infDist x (T x) := Metric.infDist_nonneg
  have h3 : 0 ≤ Metric.infDist y (T y) := Metric.infDist_nonneg
  have hrhs : 0 ≤ α * dist x y + β * Metric.infDist x (T x) + γ * Metric.infDist y (T y) := by
    positivity
  rw [Metric.hausdorffDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hH x y)).trans
    (by rw [ENNReal.toReal_ofReal hrhs])

/-- When $T$ has finite Hausdorff distances, the Ćirić–Reich–Rus contraction condition is
equivalent to the real `Metric.hausdorffDist` inequality. -/
theorem isMultivaluedCiricReichRusContraction_iff_hausdorffDist {α β γ : ℝ} {T : X → Set X}
    (hfin : ∀ x y : X, Metric.hausdorffEDist (T x) (T y) ≠ ⊤) :
    IsMultivaluedCiricReichRusContraction α β γ T ↔
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α < 1 ∧
        ∀ x y : X,
          Metric.hausdorffDist (T x) (T y) ≤
            α * dist x y + β * Metric.infDist x (T x) + γ * Metric.infDist y (T y) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.hausdorffDist_le⟩, ?_⟩
  rintro ⟨hα, hβ, hγ, ha1, hH⟩
  refine ⟨hα, hβ, hγ, ha1, fun x y ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (hfin x y)]
  exact ENNReal.ofReal_le_ofReal (hH x y)

/-- The combined Hardy–Rogers / Ćirić–Reich–Rus contraction inequality from Remark 3.3 (`main.tex`
lines 491–496):
$H(T(x), T(y)) \le \alpha d(x, y) + \beta [D(x, T(x)) + D(y, T(y))] +
\gamma [D(x, T(y)) + D(y, T(x))]$ for all $x, y \in X$, with $\alpha, \beta, \gamma \ge 0$ and
$\alpha + 2 \gamma < 1$. -/
def IsMultivaluedHardyRogersContraction (α β γ : ℝ) (T : X → Set X) : Prop :=
  0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + 2 * γ < 1 ∧
    ∀ x y : X,
      Metric.hausdorffEDist (T x) (T y) ≤
        ENNReal.ofReal
          (α * dist x y + β * (Metric.infDist x (T x) + Metric.infDist y (T y)) +
            γ * (Metric.infDist x (T y) + Metric.infDist y (T x)))

lemma isMultivaluedHardyRogersContraction_def (α β γ : ℝ) (T : X → Set X) :
    IsMultivaluedHardyRogersContraction α β γ T =
      (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + 2 * γ < 1 ∧
        ∀ x y : X,
          Metric.hausdorffEDist (T x) (T y) ≤
            ENNReal.ofReal
              (α * dist x y + β * (Metric.infDist x (T x) + Metric.infDist y (T y)) +
                γ * (Metric.infDist x (T y) + Metric.infDist y (T x)))) := by rfl

@[simp]
lemma isMultivaluedHardyRogersContraction_iff {α β γ : ℝ} {T : X → Set X} :
    IsMultivaluedHardyRogersContraction α β γ T ↔
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + 2 * γ < 1 ∧
        ∀ x y : X,
          Metric.hausdorffEDist (T x) (T y) ≤
            ENNReal.ofReal
              (α * dist x y + β * (Metric.infDist x (T x) + Metric.infDist y (T y)) +
                γ * (Metric.infDist x (T y) + Metric.infDist y (T x))) := by rfl

lemma IsMultivaluedHardyRogersContraction.hausdorffEDist_ne_top {α β γ : ℝ} {T : X → Set X}
    (h : IsMultivaluedHardyRogersContraction α β γ T) (x y : X) :
    Metric.hausdorffEDist (T x) (T y) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.2.2.2.2 x y)

lemma IsMultivaluedHardyRogersContraction.hausdorffDist_le {α β γ : ℝ} {T : X → Set X}
    (h : IsMultivaluedHardyRogersContraction α β γ T) (x y : X) :
    Metric.hausdorffDist (T x) (T y) ≤
      α * dist x y + β * (Metric.infDist x (T x) + Metric.infDist y (T y)) +
        γ * (Metric.infDist x (T y) + Metric.infDist y (T x)) := by
  rcases h with ⟨hα, hβ, hγ, _, hH⟩
  have h1 : 0 ≤ dist x y := dist_nonneg
  have h2 : 0 ≤ Metric.infDist x (T x) := Metric.infDist_nonneg
  have h3 : 0 ≤ Metric.infDist y (T y) := Metric.infDist_nonneg
  have h4 : 0 ≤ Metric.infDist x (T y) := Metric.infDist_nonneg
  have h5 : 0 ≤ Metric.infDist y (T x) := Metric.infDist_nonneg
  have hrhs :
      0 ≤ α * dist x y + β * (Metric.infDist x (T x) + Metric.infDist y (T y)) +
        γ * (Metric.infDist x (T y) + Metric.infDist y (T x)) := by
    positivity
  rw [Metric.hausdorffDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hH x y)).trans
    (by rw [ENNReal.toReal_ofReal hrhs])

end ContractionConditions

end Papers.arxiv_2503_00207
