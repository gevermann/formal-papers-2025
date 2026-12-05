module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Byakuno, "A sequence of compact
   metric spaces and an isometric embedding into the Gromov-Hausdorff space", arXiv:2507.07449v2,
   https://arxiv.org/abs/2507.07449. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_07449/README.md.
-/

public import Papers.arxiv_2507_07449.IsometricEmbedding
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Applications: Hausdorff-Dimension Levels, $\ell^\infty$ Boxes, and Bounded Euclidean Subspaces

This module formalizes the Remark, Corollary 1.4, and Proposition 1.2 of Takuma Byakuno's preprint
*A sequence of compact metric spaces and an isometric embedding into the Gromov-Hausdorff space*
(`arXiv:2507.07449v2`), together with counterexamples documenting two mathematical discrepancies in
the source preprint and concrete non-vacuity witnesses:

- **Closed subsets and Hausdorff-dimension levels ($\mathcal{W}_a$)**:
  - `ghSubBall`, `ProdGHSubBall`, `sumMapSubtype`, and `isometry_sumMap_subtype_of_closed`
    (repaired Remark): if `S : Set GHSpace` is closed under `sumMap hr_pos hr_sum`, then
    `ProdGHSubBall hr_pos hr_sum S` embeds isometrically into `S`.
  - `ghDimH` and `ghHausdorffLevel`: the Hausdorff dimension of a compact metric class and the
    level set $\mathcal{W}_a = \{p \in \mathcal{M} \mid \dim_H(p) = a\}$.
  - `ghDimH_toGHSpace_sumSpace`, `ghDimH_sumMap`, `sumMap_mem_ghHausdorffLevel`, and
    `isometry_sumMap_ghHausdorffLevel`: countable stability of Hausdorff dimension on `SumSpace`
    yields an isometric embedding of `ProdGHSubBall hr_pos hr_sum (ghHausdorffLevel a)` into
    `ghHausdorffLevel a` (and its intersection with `ghSphere (36 * (∑' n, r n) - 3 * r 0)`).
- **Isometric embedding of $\ell^\infty$ boxes**:
  - `twoPtSet` ($\mathbbm{2} = \{-1, 1\}$), `scaledTwo` ($t\mathbbm{2}$ for $t > 0$ and $\mathbf{1}$
    for $t \le 0$), `ghDiam_scaledTwo`, and `dist_scaledTwo`.
  - `ellInftyBox` and `ellInftyBoxEmbed`: applying `sumMap` to the doubled sequence `2 * r` gives
    an isometric embedding of $\{x \in \ell^\infty \mid \forall n,\ 0 \le x_n \le r_n\}$ into
    `ghSphere (72 * (∑' n, r n) - 6 * r 0) ⊆ GHSpace`, proving
    `exists_isometry_ellInftyBox_to_GHSpace`.
- **Bounded subspaces of $(\mathbb{R}^n, \|\cdot\|_\infty)$**:
  - `exists_isometry_bounded_fin_fun_to_GHSpace`: every bounded subset `S : Set (Fin n → ℝ)`
    embeds isometrically into `GHSpace` by shifting, zero-padding, and applying
    `ellInftyBoxEmbed` to a geometric series.
- **Counterexamples for source discrepancies and non-vacuity witnesses**:
  - `erratum_cor_1_4_scaledTwo_not_mem_ghBall` and `erratum_cor_1_4_no_isometry_Icc_to_ghBall`.
  - `erratum_remark_counterexample_countable_set`.
  - Concrete non-vacuity witnesses on `r n = (1 / 2) ^ (n + 1)` for `ProdGHBall`,
    `ghHausdorffLevel 0`, and `ghHausdorffLevel 1`.

## Main declarations

- `Papers.arxiv_2507_07449.ghSubBall`, `Papers.arxiv_2507_07449.ProdGHSubBall`,
  `Papers.arxiv_2507_07449.sumMapSubtype`,
  `Papers.arxiv_2507_07449.isometry_sumMap_subtype_of_closed`
- `Papers.arxiv_2507_07449.ghDimH`, `Papers.arxiv_2507_07449.ghHausdorffLevel`,
  `Papers.arxiv_2507_07449.ghDimH_toGHSpace_sumSpace`, `Papers.arxiv_2507_07449.ghDimH_sumMap`,
  `Papers.arxiv_2507_07449.sumMap_mem_ghHausdorffLevel`,
  `Papers.arxiv_2507_07449.isometry_sumMap_ghHausdorffLevel`
- `Papers.arxiv_2507_07449.twoPtSet`, `Papers.arxiv_2507_07449.scaledTwo`,
  `Papers.arxiv_2507_07449.ghDiam_scaledTwo`, `Papers.arxiv_2507_07449.dist_scaledTwo`
- `Papers.arxiv_2507_07449.ellInftyBox`, `Papers.arxiv_2507_07449.ellInftyBoxEmbed`,
  `Papers.arxiv_2507_07449.isometry_ellInftyBoxEmbed`,
  `Papers.arxiv_2507_07449.ellInftyBoxEmbed_mem_ghSphere`,
  `Papers.arxiv_2507_07449.exists_isometry_ellInftyBox_to_GHSpace`
- `Papers.arxiv_2507_07449.exists_isometry_bounded_fin_fun_to_GHSpace`
- `Papers.arxiv_2507_07449.erratum_cor_1_4_scaledTwo_not_mem_ghBall`,
  `Papers.arxiv_2507_07449.erratum_cor_1_4_no_isometry_Icc_to_ghBall`,
  `Papers.arxiv_2507_07449.erratum_remark_counterexample_countable_set`

## Source correspondence

In `CP_GHBs2GHBs.tex` (`arXiv:2507.07449v2`):
- Remark (lines 354–371): `ghSubBall`, `ProdGHSubBall`, `isometry_sumMap_subtype_of_closed`,
  `ghDimH`, `ghHausdorffLevel`, `ghDimH_toGHSpace_sumSpace`, `ghDimH_sumMap`,
  `sumMap_mem_ghHausdorffLevel`, `isometry_sumMap_ghHausdorffLevel`.
- Corollary 1.4 (lines 138–142 and 372–379): `twoPtSet`, `scaledTwo`,
  `ghDiam_scaledTwo`, `dist_scaledTwo`, `ellInftyBox`, `ellInftyBoxEmbed`,
  `isometry_ellInftyBoxEmbed`, `ellInftyBoxEmbed_mem_ghSphere`,
  `exists_isometry_ellInftyBox_to_GHSpace`.
- Proposition 1.2 (lines 120–123):
  `exists_isometry_bounded_fin_fun_to_GHSpace`.

## Mathematical remarks

1. In the Section 3 Remark (line 356), the closure hypothesis on $\mathcal{X} \subseteq \mathcal{M}$
   is written $\bigsqcup_{0 \le \lambda \le \omega + 1} X_\lambda \in \mathcal{M}$ rather than
   $\in \mathcal{X}$. Since $\mathfrak{S}_r(X)$ always lies in $\mathcal{M}$, the literal
   hypothesis holds for any countable subset $S \subseteq \mathcal{M}$, while $\prod_n S_{r_n}$
   is uncountable (`erratum_remark_counterexample_countable_set`). The intended hypothesis requires
   closure in $S$ (`isometry_sumMap_subtype_of_closed`).
2. In the proof of Corollary 1.4 (line 378), $x_n \mathbbm{2}$ has diameter $2x_n \le 2r_n$ rather
   than $\le r_n$, so $x_n \mathbbm{2} \notin \mathcal{B}_{\le r_n}$ whenever $x_n > r_n / 2$
   (`erratum_cor_1_4_scaledTwo_not_mem_ghBall`); moreover, $[0, t]$ admits no isometric embedding
   into $\mathcal{B}_{\le t}$ because $\mathrm{diam}(\mathcal{B}_{\le t}) \le t/2$
   (`erratum_cor_1_4_no_isometry_Icc_to_ghBall`). Applying Theorem 1.3 to $2r_n$ embeds the box
   into $\mathcal{B}_{72c - 6r_0}$ (`ellInftyBoxEmbed_mem_ghSphere`).
-/

@[expose] public section

namespace Papers.arxiv_2507_07449

open Filter Function GromovHausdorff Metric Set
open scoped ENNReal Topology

/-! ### Closed Subsets of `GHSpace` and Hausdorff-Dimension Levels -/

section ClosedSubsetsAndDimH

/-- The intersection of a subset `S : Set GHSpace` with the Gromov–Hausdorff ball `ghBall s`. -/
def ghSubBall (S : Set GHSpace) (s : ℝ) : Set GHSpace :=
  S ∩ ghBall s

/-- Definitional formula for `ghSubBall`. -/
lemma ghSubBall_def (S : Set GHSpace) (s : ℝ) : ghSubBall S s = S ∩ ghBall s :=
  rfl

/-- Membership characterization for `ghSubBall`. -/
@[simp, grind =]
lemma mem_ghSubBall_iff {S : Set GHSpace} {s : ℝ} {p : GHSpace} :
    p ∈ ghSubBall S s ↔ p ∈ S ∧ p ∈ ghBall s :=
  Iff.rfl

/-- The $\ell^\infty$ product $\prod_{n=0}^{\infty} (S \cap \mathcal{B}_{\le r_n})$ realized as a
subtype of `ProdGHBall hr_pos hr_sum`. -/
abbrev ProdGHSubBall {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (S : Set GHSpace) : Type :=
  {X : ProdGHBall hr_pos hr_sum // ∀ n, X.seq n ∈ S}

/-- Every coordinate of `X : ProdGHSubBall hr_pos hr_sum S` lies in `ghSubBall S (r n)`. -/
lemma seq_mem_ghSubBall {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    {S : Set GHSpace} (X : ProdGHSubBall hr_pos hr_sum S) (n : ℕ) :
    X.1.seq n ∈ ghSubBall S (r n) :=
  ⟨X.2 n, X.1.mem_ball n⟩

/-- The restriction of `sumMap hr_pos hr_sum` to `ProdGHSubBall hr_pos hr_sum S` when `S` is closed
under `sumMap hr_pos hr_sum`. -/
noncomputable def sumMapSubtype {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    {S : Set GHSpace}
    (hclosed : ∀ X : ProdGHBall hr_pos hr_sum, (∀ n, X.seq n ∈ S) → sumMap hr_pos hr_sum X ∈ S)
    (X : ProdGHSubBall hr_pos hr_sum S) : S :=
  ⟨sumMap hr_pos hr_sum X.1, hclosed X.1 X.2⟩

/-- Definitional formula for `sumMapSubtype`. -/
lemma sumMapSubtype_def {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    {S : Set GHSpace}
    (hclosed : ∀ X : ProdGHBall hr_pos hr_sum, (∀ n, X.seq n ∈ S) → sumMap hr_pos hr_sum X ∈ S)
    (X : ProdGHSubBall hr_pos hr_sum S) :
    sumMapSubtype hr_pos hr_sum hclosed X = ⟨sumMap hr_pos hr_sum X.1, hclosed X.1 X.2⟩ :=
  rfl

/-- Coercion of `sumMapSubtype hr_pos hr_sum hclosed X` to `GHSpace`. -/
@[simp, grind =]
lemma coe_sumMapSubtype {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    {S : Set GHSpace}
    {hclosed : ∀ X : ProdGHBall hr_pos hr_sum, (∀ n, X.seq n ∈ S) → sumMap hr_pos hr_sum X ∈ S}
    (X : ProdGHSubBall hr_pos hr_sum S) :
    (sumMapSubtype hr_pos hr_sum hclosed X : GHSpace) = sumMap hr_pos hr_sum X.1 :=
  rfl

/-- Repaired closure remark: whenever `S : Set GHSpace` is closed under `sumMap hr_pos hr_sum`,
the induced map `ProdGHSubBall hr_pos hr_sum S → S` is an isometric embedding. -/
theorem isometry_sumMap_subtype_of_closed {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) {S : Set GHSpace}
    (hclosed : ∀ X : ProdGHBall hr_pos hr_sum, (∀ n, X.seq n ∈ S) → sumMap hr_pos hr_sum X ∈ S) :
    Isometry (sumMapSubtype hr_pos hr_sum hclosed) :=
  Isometry.of_dist_eq fun X Y ↦ by
    rw [Subtype.dist_eq, coe_sumMapSubtype, coe_sumMapSubtype, dist_sumMap_eq, Subtype.dist_eq]

/-- The sphere-valued restriction of `sumMap hr_pos hr_sum` to `ProdGHSubBall hr_pos hr_sum S`
when `S` is closed under `sumMap hr_pos hr_sum`. -/
noncomputable def sumMapSubtypeSphere {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    {S : Set GHSpace}
    (hclosed : ∀ X : ProdGHBall hr_pos hr_sum, (∀ n, X.seq n ∈ S) → sumMap hr_pos hr_sum X ∈ S)
    (X : ProdGHSubBall hr_pos hr_sum S) :
    (S ∩ ghSphere (36 * (∑' n, r n) - 3 * r 0) : Set GHSpace) :=
  ⟨sumMap hr_pos hr_sum X.1, hclosed X.1 X.2, sumMap_mem_ghSphere X.1⟩

/-- Coercion of `sumMapSubtypeSphere hr_pos hr_sum hclosed X` to `GHSpace`. -/
@[simp, grind =]
lemma coe_sumMapSubtypeSphere {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    {S : Set GHSpace}
    {hclosed : ∀ X : ProdGHBall hr_pos hr_sum, (∀ n, X.seq n ∈ S) → sumMap hr_pos hr_sum X ∈ S}
    (X : ProdGHSubBall hr_pos hr_sum S) :
    (sumMapSubtypeSphere hr_pos hr_sum hclosed X : GHSpace) = sumMap hr_pos hr_sum X.1 :=
  rfl

/-- The sphere-valued restriction `sumMapSubtypeSphere` is an isometric embedding. -/
theorem isometry_sumMap_subtypeSphere_of_closed {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) {S : Set GHSpace}
    (hclosed : ∀ X : ProdGHBall hr_pos hr_sum, (∀ n, X.seq n ∈ S) → sumMap hr_pos hr_sum X ∈ S) :
    Isometry (sumMapSubtypeSphere hr_pos hr_sum hclosed) :=
  Isometry.of_dist_eq fun X Y ↦ by
    rw [Subtype.dist_eq, coe_sumMapSubtypeSphere, coe_sumMapSubtypeSphere, dist_sumMap_eq,
      Subtype.dist_eq]

/-- The Hausdorff dimension of a class in `GromovHausdorff.GHSpace`, measured on its canonical
compact metric representative. -/
noncomputable def ghDimH (p : GHSpace) : ℝ≥0∞ :=
  dimH (univ : Set p.Rep)

/-- Definitional formula for `ghDimH`. -/
lemma ghDimH_def (p : GHSpace) : ghDimH p = dimH (univ : Set p.Rep) :=
  rfl

/-- The Hausdorff dimension `ghDimH (toGHSpace X)` equals `dimH (univ : Set X)`. -/
@[simp, grind =]
theorem ghDimH_toGHSpace (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghDimH (toGHSpace X) = dimH (univ : Set X) := by
  have heq : toGHSpace (toGHSpace X).Rep = toGHSpace X := GHSpace.toGHSpace_rep _
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 heq
  exact e.dimH_univ

/-- The Hausdorff dimension of the one-point Gromov–Hausdorff class `toGHSpace PUnit` is `0`. -/
theorem ghDimH_punit : ghDimH (toGHSpace PUnit) = 0 := by
  rw [ghDimH_toGHSpace, dimH_subsingleton subsingleton_univ]

/-- The Hausdorff-dimension level subset $\mathcal{W}_a = \{p \in \mathcal{M} \mid \dim_H(p) = a\}$
of `GromovHausdorff.GHSpace`. -/
def ghHausdorffLevel (a : ℝ≥0∞) : Set GHSpace :=
  {p | ghDimH p = a}

/-- Definitional formula for `ghHausdorffLevel`. -/
lemma ghHausdorffLevel_def (a : ℝ≥0∞) : ghHausdorffLevel a = {p | ghDimH p = a} :=
  rfl

/-- Membership characterization for `ghHausdorffLevel`. -/
@[simp, grind =]
lemma mem_ghHausdorffLevel_iff {a : ℝ≥0∞} {p : GHSpace} :
    p ∈ ghHausdorffLevel a ↔ ghDimH p = a :=
  Iff.rfl

/-- The Hausdorff dimension of `toGHSpace (SumSpace hr_pos hr_sum X hX)` equals the supremum of
the Hausdorff dimensions `ghDimH (X n)`. -/
theorem ghDimH_toGHSpace_sumSpace {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    {X : ℕ → GHSpace} {hX : ∀ n, X n ∈ ghBall (r n)} :
    ghDimH (toGHSpace (SumSpace hr_pos hr_sum X hX)) = ⨆ n : ℕ, ghDimH (X n) := by
  rw [ghDimH_toGHSpace]
  have huniv : (univ : Set (SumSpace hr_pos hr_sum X hX)) =
      ⋃ α : SumIndex, range (sumFiberIncl hr_pos hr_sum X hX α) := by
    ext x
    simp only [mem_univ, mem_iUnion, mem_range, true_iff]
    exact ⟨x.idx, x.pt, rfl⟩
  rw [huniv, dimH_iUnion]
  have hfib : ∀ α : SumIndex,
      dimH (range (sumFiberIncl hr_pos hr_sum X hX α)) = dimH (univ : Set (SumFiber X α)) := by
    intro α
    rw [← image_univ]
    exact (isometry_sumFiberIncl α).dimH_image univ
  simp_rw [hfib]
  refine le_antisymm (iSup_le fun α ↦ ?_) (iSup_le fun n ↦ ?_)
  · cases α with
    | zero =>
      rw [dimH_subsingleton (subsingleton_univ (α := SumFiber X .zero))]
      exact zero_le
    | nat n =>
      exact le_iSup (fun m ↦ ghDimH (X m)) n
    | omega =>
      rw [dimH_subsingleton (subsingleton_univ (α := SumFiber X .omega))]
      exact zero_le
    | omegaSucc =>
      rw [dimH_subsingleton (subsingleton_univ (α := SumFiber X .omegaSucc))]
      exact zero_le
  · exact le_iSup (fun α : SumIndex ↦ dimH (univ : Set (SumFiber X α))) (.nat n)

/-- The Hausdorff dimension of `sumMap hr_pos hr_sum X` equals `⨆ n : ℕ, ghDimH (X.seq n)`. -/
@[simp, grind =]
theorem ghDimH_sumMap {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    (X : ProdGHBall hr_pos hr_sum) :
    ghDimH (sumMap hr_pos hr_sum X) = ⨆ n : ℕ, ghDimH (X.seq n) :=
  ghDimH_toGHSpace_sumSpace

/-- If every coordinate `X.seq n` has Hausdorff dimension `a`, then `sumMap hr_pos hr_sum X` also
lies in `ghHausdorffLevel a`. -/
theorem sumMap_mem_ghHausdorffLevel {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n}
    {hr_sum : Summable r} {a : ℝ≥0∞} {X : ProdGHBall hr_pos hr_sum}
    (hX : ∀ n, X.seq n ∈ ghHausdorffLevel a) :
    sumMap hr_pos hr_sum X ∈ ghHausdorffLevel a := by
  rw [mem_ghHausdorffLevel_iff, ghDimH_sumMap]
  have hseq : (fun n ↦ ghDimH (X.seq n)) = fun _ ↦ a := by
    funext n
    exact mem_ghHausdorffLevel_iff.1 (hX n)
  rw [hseq, iSup_const]

/-- The restriction of `sumMap hr_pos hr_sum` mapping
`ProdGHSubBall hr_pos hr_sum (ghHausdorffLevel a)` into `ghHausdorffLevel a`. -/
noncomputable def sumMapHausdorffLevel {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) (a : ℝ≥0∞)
    (X : ProdGHSubBall hr_pos hr_sum (ghHausdorffLevel a)) : ghHausdorffLevel a :=
  sumMapSubtype hr_pos hr_sum (fun _ hX ↦ sumMap_mem_ghHausdorffLevel hX) X

/-- Definitional formula for `sumMapHausdorffLevel`. -/
lemma sumMapHausdorffLevel_def {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (a : ℝ≥0∞) (X : ProdGHSubBall hr_pos hr_sum (ghHausdorffLevel a)) :
    sumMapHausdorffLevel hr_pos hr_sum a X =
      ⟨sumMap hr_pos hr_sum X.1, sumMap_mem_ghHausdorffLevel X.2⟩ :=
  rfl

/-- Coercion of `sumMapHausdorffLevel hr_pos hr_sum a X` to `GHSpace`. -/
@[simp, grind =]
lemma coe_sumMapHausdorffLevel {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    {a : ℝ≥0∞} (X : ProdGHSubBall hr_pos hr_sum (ghHausdorffLevel a)) :
    (sumMapHausdorffLevel hr_pos hr_sum a X : GHSpace) = sumMap hr_pos hr_sum X.1 :=
  rfl

/-- The map `sumMapHausdorffLevel hr_pos hr_sum a` is an isometric embedding from
`ProdGHSubBall hr_pos hr_sum (ghHausdorffLevel a)` into `ghHausdorffLevel a`. -/
theorem isometry_sumMap_ghHausdorffLevel {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) (a : ℝ≥0∞) :
    Isometry (sumMapHausdorffLevel hr_pos hr_sum a) :=
  isometry_sumMap_subtype_of_closed hr_pos hr_sum (fun _ hX ↦ sumMap_mem_ghHausdorffLevel hX)

/-- The sphere-valued restriction of `sumMap hr_pos hr_sum` mapping
`ProdGHSubBall hr_pos hr_sum (ghHausdorffLevel a)` into
`ghHausdorffLevel a ∩ ghSphere (36 * (∑' n, r n) - 3 * r 0)`. -/
noncomputable def sumMapHausdorffLevelSphere {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) (a : ℝ≥0∞)
    (X : ProdGHSubBall hr_pos hr_sum (ghHausdorffLevel a)) :
    (ghHausdorffLevel a ∩ ghSphere (36 * (∑' n, r n) - 3 * r 0) : Set GHSpace) :=
  sumMapSubtypeSphere hr_pos hr_sum (fun _ hX ↦ sumMap_mem_ghHausdorffLevel hX) X

/-- Coercion of `sumMapHausdorffLevelSphere hr_pos hr_sum a X` to `GHSpace`. -/
@[simp, grind =]
lemma coe_sumMapHausdorffLevelSphere {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    {a : ℝ≥0∞} (X : ProdGHSubBall hr_pos hr_sum (ghHausdorffLevel a)) :
    (sumMapHausdorffLevelSphere hr_pos hr_sum a X : GHSpace) = sumMap hr_pos hr_sum X.1 :=
  rfl

/-- The sphere-valued map `sumMapHausdorffLevelSphere hr_pos hr_sum a` is an isometric embedding
into `ghHausdorffLevel a ∩ ghSphere (36 * (∑' n, r n) - 3 * r 0)`. -/
theorem isometry_sumMap_ghHausdorffLevelSphere {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) (a : ℝ≥0∞) :
    Isometry (sumMapHausdorffLevelSphere hr_pos hr_sum a) :=
  isometry_sumMap_subtypeSphere_of_closed hr_pos hr_sum
    (fun _ hX ↦ sumMap_mem_ghHausdorffLevel hX)

end ClosedSubsetsAndDimH

/-! ### Two-Point Scaling and Isometric Embedding of $\ell^\infty$ Boxes -/

section EllInftyBox

/-- The two-point subset `{-1, 1}` of `ℝ`. -/
def twoPtSet : Set ℝ :=
  {-1, 1}

/-- Definitional formula for `twoPtSet`. -/
lemma twoPtSet_def : twoPtSet = ({-1, 1} : Set ℝ) :=
  rfl

/-- Membership characterization for `twoPtSet`. -/
@[simp, grind =]
lemma mem_twoPtSet_iff {x : ℝ} : x ∈ twoPtSet ↔ x = -1 ∨ x = 1 :=
  Iff.rfl

/-- `twoPtSet` is compact as a subtype of `ℝ`. -/
instance instCompactSpaceTwoPtSet : CompactSpace twoPtSet := by
  refine isCompact_iff_compactSpace.mp ?_
  rw [twoPtSet_def]
  exact ((Set.finite_singleton (1 : ℝ)).insert (-1)).isCompact

/-- `twoPtSet` is nonempty, witnessed by `1`. -/
instance instNonemptyTwoPtSet : Nonempty twoPtSet :=
  ⟨⟨1, mem_twoPtSet_iff.2 (Or.inr rfl)⟩⟩

/-- `twoPtSet` is finite (and hence countable) as a subtype of `ℝ`. -/
instance instFiniteTwoPtSet : Finite twoPtSet := by
  have hfin : twoPtSet.Finite := by
    rw [twoPtSet_def]
    exact (Set.finite_singleton (1 : ℝ)).insert (-1)
  exact hfin.to_subtype

/-- The metric diameter of `twoPtSet` as a subset of `ℝ` equals `2`. -/
theorem diam_twoPtSet_set : Metric.diam twoPtSet = 2 := by
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rw [mem_twoPtSet_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rw [Real.dist_eq] <;> norm_num
  · have hmem1 : (-1 : ℝ) ∈ twoPtSet := mem_twoPtSet_iff.2 (Or.inl rfl)
    have hmem2 : (1 : ℝ) ∈ twoPtSet := mem_twoPtSet_iff.2 (Or.inr rfl)
    have hfin : twoPtSet.Finite := by
      rw [twoPtSet_def]
      exact (Set.finite_singleton (1 : ℝ)).insert (-1)
    have hd : dist (-1 : ℝ) 1 = 2 := by rw [Real.dist_eq]; norm_num
    exact hd ▸ dist_le_diam_of_mem hfin.isBounded hmem1 hmem2

/-- The metric diameter of `univ : Set twoPtSet` equals `2`. -/
@[simp, grind =]
theorem diam_twoPtSet : Metric.diam (univ : Set twoPtSet) = 2 := by
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (by norm_num) fun x _ y _ ↦ ?_
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rw [mem_twoPtSet_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      rw [Subtype.dist_eq, Real.dist_eq] <;> norm_num
  · let x₀ : twoPtSet := ⟨-1, mem_twoPtSet_iff.2 (Or.inl rfl)⟩
    let x₁ : twoPtSet := ⟨1, mem_twoPtSet_iff.2 (Or.inr rfl)⟩
    have hd : dist x₀ x₁ = 2 := by simp [x₀, x₁, Subtype.dist_eq, Real.dist_eq]; norm_num
    exact hd ▸ dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x₀) (mem_univ x₁)

/-- The scaled two-point Gromov–Hausdorff class `t • {-1, 1}` for `0 < t`, extended to
`toGHSpace PUnit.{1}` for `t ≤ 0`. -/
noncomputable def scaledTwo (t : ℝ) : GHSpace :=
  if h : 0 < t then
    let _ : Fact (0 < t) := ⟨h⟩
    toGHSpace (ScaledSpace t twoPtSet)
  else
    toGHSpace PUnit.{1}

/-- Definitional formula for `scaledTwo`. -/
lemma scaledTwo_def (t : ℝ) :
    scaledTwo t =
      if h : 0 < t then
        let _ : Fact (0 < t) := ⟨h⟩
        toGHSpace (ScaledSpace t twoPtSet)
      else
        toGHSpace PUnit.{1} :=
  rfl

/-- Characterization of `scaledTwo t` when `0 < t`. -/
lemma scaledTwo_of_pos {t : ℝ} (ht : 0 < t) :
    let _ : Fact (0 < t) := ⟨ht⟩
    scaledTwo t = toGHSpace (ScaledSpace t twoPtSet) := by
  rw [scaledTwo_def]
  exact dite_eq_left ht

/-- Characterization of `scaledTwo t` when `t ≤ 0`. -/
lemma scaledTwo_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    scaledTwo t = toGHSpace PUnit.{1} := by
  rw [scaledTwo_def]
  exact dite_eq_right (not_lt_of_ge ht)

/-- At `t = 0`, `scaledTwo 0` equals the one-point class `toGHSpace PUnit.{1}`. -/
@[simp]
lemma scaledTwo_zero : scaledTwo 0 = toGHSpace PUnit.{1} :=
  scaledTwo_of_nonpos le_rfl

/-- For `0 ≤ t`, the Gromov–Hausdorff diameter of `scaledTwo t` equals `2 * t`. -/
theorem ghDiam_scaledTwo {t : ℝ} (ht : 0 ≤ t) : ghDiam (scaledTwo t) = 2 * t := by
  rcases lt_or_eq_of_le ht with hpos | rfl
  · let _ : Fact (0 < t) := ⟨hpos⟩
    rw [scaledTwo_of_pos hpos, ghDiam_toGHSpace, diam_scaledSpace, diam_twoPtSet, mul_comm]
  · rw [scaledTwo_zero, ghDiam_punit, mul_zero]

/-- For `0 ≤ s` and `0 ≤ t`, the Gromov–Hausdorff distance between `scaledTwo s` and
`scaledTwo t` equals `|s - t|`. -/
theorem dist_scaledTwo {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (scaledTwo s) (scaledTwo t) = |s - t| := by
  rcases lt_or_eq_of_le hs with hspos | rfl <;> rcases lt_or_eq_of_le ht with htpos | rfl
  · let _ : Fact (0 < s) := ⟨hspos⟩
    let _ : Fact (0 < t) := ⟨htpos⟩
    rw [scaledTwo_of_pos hspos, scaledTwo_of_pos htpos]
    change ghDist (ScaledSpace s twoPtSet) (ScaledSpace t twoPtSet) = |s - t|
    rw [ghDist_scaledSpace_self twoPtSet, diam_twoPtSet]
    ring
  · let _ : Fact (0 < s) := ⟨hspos⟩
    rw [scaledTwo_of_pos hspos, scaledTwo_zero]
    change ghDist (ScaledSpace s twoPtSet) PUnit.{1} = |s - 0|
    rw [ghDist_punit_eq_half_diam, diam_scaledSpace, diam_twoPtSet, sub_zero, abs_of_pos hspos]
    ring
  · let _ : Fact (0 < t) := ⟨htpos⟩
    rw [scaledTwo_zero, scaledTwo_of_pos htpos, dist_comm]
    change ghDist (ScaledSpace t twoPtSet) PUnit.{1} = |0 - t|
    rw [ghDist_punit_eq_half_diam, diam_scaledSpace, diam_twoPtSet, zero_sub, abs_neg,
      abs_of_pos htpos]
    ring
  · rw [dist_self, sub_self, abs_zero]

/-- For every `t : ℝ`, `scaledTwo t` has Hausdorff dimension `0`. -/
@[simp]
theorem ghDimH_scaledTwo (t : ℝ) : ghDimH (scaledTwo t) = 0 := by
  by_cases ht : 0 < t
  · let _ : Fact (0 < t) := ⟨ht⟩
    rw [scaledTwo_of_pos ht, ghDimH_toGHSpace]
    have hfin : Finite (ScaledSpace t twoPtSet) :=
      Finite.of_injective ScaledSpace.val fun x y h ↦ ScaledSpace.ext h
    exact dimH_countable (Set.to_countable _)
  · rw [scaledTwo_of_nonpos (le_of_not_gt ht), ghDimH_punit]

/-- The $\ell^\infty$ coordinate box $\{x \in \ell^\infty(\mathbb{N}, \mathbb{R}) \mid
\forall n,\ 0 \le x_n \le r_n\}$. -/
def ellInftyBox (r : ℕ → ℝ) : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
  {x | ∀ n, 0 ≤ x n ∧ x n ≤ r n}

/-- Definitional formula for `ellInftyBox`. -/
lemma ellInftyBox_def (r : ℕ → ℝ) :
    ellInftyBox r = {x : lp (fun _ : ℕ ↦ ℝ) ⊤ | ∀ n, 0 ≤ x n ∧ x n ≤ r n} :=
  rfl

/-- Membership characterization for `ellInftyBox`. -/
@[simp, grind =]
lemma mem_ellInftyBox_iff {r : ℕ → ℝ} {x : lp (fun _ : ℕ ↦ ℝ) ⊤} :
    x ∈ ellInftyBox r ↔ ∀ n, 0 ≤ x n ∧ x n ≤ r n :=
  Iff.rfl

/-- Mapping `ellInftyBox r` into `ProdGHBall` for the doubled sequence `2 * r` via
`n ↦ scaledTwo (x n)`. -/
noncomputable def ellInftyBoxToProdGHBall {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) (x : ellInftyBox r) :
    ProdGHBall (fun n ↦ mul_pos zero_lt_two (hr_pos n)) (hr_sum.mul_left 2) where
  seq n := scaledTwo (x.1 n)
  mem_ball n := by
    have hx := (mem_ellInftyBox_iff.1 x.2) n
    rw [mem_ghBall_iff, ghDiam_scaledTwo hx.1]
    exact mul_le_mul_of_nonneg_left hx.2 zero_le_two

/-- Coordinate application formula for `ellInftyBoxToProdGHBall`. -/
@[simp, grind =]
lemma ellInftyBoxToProdGHBall_seq {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (x : ellInftyBox r) (n : ℕ) :
    (ellInftyBoxToProdGHBall hr_pos hr_sum x).seq n = scaledTwo (x.1 n) :=
  rfl

/-- `ellInftyBoxToProdGHBall hr_pos hr_sum` is an isometry from `ellInftyBox r` into the
$\ell^\infty$ product `ProdGHBall` for `2 * r`. -/
theorem isometry_ellInftyBoxToProdGHBall {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) :
    Isometry (ellInftyBoxToProdGHBall hr_pos hr_sum) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_prodGHBall_def, Subtype.dist_eq, dist_eq_norm, lp.norm_eq_ciSup]
  refine iSup_congr fun n ↦ ?_
  have hx := (mem_ellInftyBox_iff.1 x.2) n
  have hy := (mem_ellInftyBox_iff.1 y.2) n
  rw [ellInftyBoxToProdGHBall_seq, ellInftyBoxToProdGHBall_seq, dist_scaledTwo hx.1 hy.1,
    lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]

/-- The isometric embedding of `ellInftyBox r` into `GromovHausdorff.GHSpace`, obtained by
composing `ellInftyBoxToProdGHBall` with `sumMap` for the doubled sequence `2 * r`. -/
noncomputable def ellInftyBoxEmbed {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (x : ellInftyBox r) : GHSpace :=
  sumMap (fun n ↦ mul_pos zero_lt_two (hr_pos n)) (hr_sum.mul_left 2)
    (ellInftyBoxToProdGHBall hr_pos hr_sum x)

/-- Definitional formula for `ellInftyBoxEmbed`. -/
lemma ellInftyBoxEmbed_def {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (x : ellInftyBox r) :
    ellInftyBoxEmbed hr_pos hr_sum x =
      sumMap (fun n ↦ mul_pos zero_lt_two (hr_pos n)) (hr_sum.mul_left 2)
        (ellInftyBoxToProdGHBall hr_pos hr_sum x) :=
  rfl

/-- Exact distance preservation for `ellInftyBoxEmbed`. -/
theorem dist_ellInftyBoxEmbed_eq {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (x y : ellInftyBox r) :
    dist (ellInftyBoxEmbed hr_pos hr_sum x) (ellInftyBoxEmbed hr_pos hr_sum y) = dist x y := by
  rw [ellInftyBoxEmbed_def, ellInftyBoxEmbed_def, dist_sumMap_eq,
    (isometry_ellInftyBoxToProdGHBall hr_pos hr_sum).dist_eq]

/-- `ellInftyBoxEmbed hr_pos hr_sum` is an isometric embedding from `ellInftyBox r` into
`GromovHausdorff.GHSpace`. -/
theorem isometry_ellInftyBoxEmbed {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r) :
    Isometry (ellInftyBoxEmbed hr_pos hr_sum) :=
  isometry_sumMap.comp (isometry_ellInftyBoxToProdGHBall hr_pos hr_sum)

/-- Every image of `ellInftyBoxEmbed hr_pos hr_sum` lies on the Gromov–Hausdorff sphere
`ghSphere (72 * (∑' n, r n) - 6 * r 0)`. -/
theorem ellInftyBoxEmbed_mem_ghSphere {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) (x : ellInftyBox r) :
    ellInftyBoxEmbed hr_pos hr_sum x ∈ ghSphere (72 * (∑' n, r n) - 6 * r 0) := by
  have hmem := sumMap_mem_ghSphere (ellInftyBoxToProdGHBall hr_pos hr_sum x)
  rw [mem_ghSphere_iff, (hr_sum.hasSum.mul_left 2).tsum_eq] at hmem
  rw [mem_ghSphere_iff, ellInftyBoxEmbed_def, hmem]
  ring

/-- The sphere-valued restriction of `ellInftyBoxEmbed hr_pos hr_sum` into
`ghSphere (72 * (∑' n, r n) - 6 * r 0)`. -/
noncomputable def ellInftyBoxEmbedSphere {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) (x : ellInftyBox r) :
    ghSphere (72 * (∑' n, r n) - 6 * r 0) :=
  ⟨ellInftyBoxEmbed hr_pos hr_sum x, ellInftyBoxEmbed_mem_ghSphere hr_pos hr_sum x⟩

/-- The sphere-valued embedding `ellInftyBoxEmbedSphere hr_pos hr_sum` is an isometric
embedding. -/
theorem isometry_ellInftyBoxEmbedSphere {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) :
    Isometry (ellInftyBoxEmbedSphere hr_pos hr_sum) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [Subtype.dist_eq]
    exact dist_ellInftyBoxEmbed_eq hr_pos hr_sum x y

/-- For any positive summable sequence `r : ℕ → ℝ`, the $\ell^\infty$ box `ellInftyBox r`
embeds isometrically into `GromovHausdorff.GHSpace`. -/
theorem exists_isometry_ellInftyBox_to_GHSpace {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) :
    ∃ f : ellInftyBox r → GHSpace, Isometry f :=
  ⟨ellInftyBoxEmbed hr_pos hr_sum, isometry_ellInftyBoxEmbed hr_pos hr_sum⟩

/-- For any positive summable sequence `r : ℕ → ℝ`, `ellInftyBox r` embeds isometrically into
`ghSphere (72 * (∑' n, r n) - 6 * r 0)`. -/
theorem exists_isometry_ellInftyBox_to_ghSphere {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) :
    ∃ f : ellInftyBox r → ghSphere (72 * (∑' n, r n) - 6 * r 0), Isometry f :=
  ⟨ellInftyBoxEmbedSphere hr_pos hr_sum, isometry_ellInftyBoxEmbedSphere hr_pos hr_sum⟩

end EllInftyBox

/-! ### Bounded Subspaces of $(\mathbb{R}^n, \|\cdot\|_\infty)$ -/

section BoundedFinFun

private noncomputable def finFunShiftPad {n : ℕ} (S : Set (Fin n → ℝ)) (M : ℝ)
    (hM_nn : 0 ≤ M) (hS_bound : ∀ x ∈ S, ∀ i : Fin n, |x i| ≤ M) (x : S) :
    ellInftyBox (fun k : ℕ ↦ (2 : ℝ) ^ n * (2 * M + 1) * (1 / 2 : ℝ) ^ k) :=
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ n * (2 * M + 1) * (1 / 2 : ℝ) ^ k
  let g : ℕ → ℝ := fun k ↦ if hk : k < n then x.1 ⟨k, hk⟩ + M else 0
  have hg_mem : Memℓp g ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨2 * M, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only [g]
    split_ifs with hk
    · have hxi := hS_bound x.1 x.2 ⟨k, hk⟩
      have hlo : 0 ≤ x.1 ⟨k, hk⟩ + M := by linarith [(abs_le.1 hxi).1]
      have hhi : x.1 ⟨k, hk⟩ + M ≤ 2 * M := by linarith [(abs_le.1 hxi).2]
      rw [Real.norm_eq_abs, abs_of_nonneg hlo]
      exact hhi
    · rw [norm_zero]
      linarith
  ⟨⟨g, hg_mem⟩, fun k ↦ by
    dsimp only [g, r]
    split_ifs with hk
    · have hxi := hS_bound x.1 x.2 ⟨k, hk⟩
      have hlo : 0 ≤ x.1 ⟨k, hk⟩ + M := by linarith [(abs_le.1 hxi).1]
      have hhi : x.1 ⟨k, hk⟩ + M ≤ 2 * M := by linarith [(abs_le.1 hxi).2]
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk.le
      have hone : (1 : ℝ) ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k := by
        have hmul : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
          rw [← mul_pow]
          norm_num
        calc
          (1 : ℝ) = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := hmul.symm
          _ ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow (by positivity)
      have h2M : 2 * M ≤ (2 : ℝ) ^ n * (2 * M + 1) * (1 / 2 : ℝ) ^ k := by
        have hstep : 2 * M ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k * (2 * M + 1) := by
          nlinarith
        linarith
      exact ⟨hlo, hhi.trans h2M⟩
    · exact ⟨le_rfl, by positivity⟩⟩

private lemma isometry_finFunShiftPad {n : ℕ} (S : Set (Fin n → ℝ)) (M : ℝ)
    (hM_nn : 0 ≤ M) (hS_bound : ∀ x ∈ S, ∀ i : Fin n, |x i| ≤ M) :
    Isometry (finFunShiftPad S M hM_nn hS_bound) := by
  refine Isometry.of_dist_eq fun x y ↦ le_antisymm ?_ ?_
  · rw [Subtype.dist_eq, dist_eq_norm, lp.norm_eq_ciSup]
    refine ciSup_le fun k ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    change |((if hk : k < n then x.1 ⟨k, hk⟩ + M else 0) -
        (if hk : k < n then y.1 ⟨k, hk⟩ + M else 0))| ≤ dist x y
    split_ifs with hk
    · have hsub : (x.1 ⟨k, hk⟩ + M) - (y.1 ⟨k, hk⟩ + M) = x.1 ⟨k, hk⟩ - y.1 ⟨k, hk⟩ := by ring
      rw [hsub, ← Real.dist_eq, Subtype.dist_eq]
      exact dist_le_pi_dist x.1 y.1 ⟨k, hk⟩
    · rw [sub_self, abs_zero]
      exact dist_nonneg
  · rw [Subtype.dist_eq]
    refine (dist_pi_le_iff dist_nonneg).2 fun i ↦ ?_
    have hnorm := lp.norm_apply_le_norm ENNReal.top_ne_zero
      ((finFunShiftPad S M hM_nn hS_bound x).1 - (finFunShiftPad S M hM_nn hS_bound y).1) i.1
    rw [← dist_eq_norm, ← Subtype.dist_eq] at hnorm
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hnorm
    change |((if hk : i.1 < n then x.1 ⟨i.1, hk⟩ + M else 0) -
        (if hk : i.1 < n then y.1 ⟨i.1, hk⟩ + M else 0))| ≤
      dist (finFunShiftPad S M hM_nn hS_bound x) (finFunShiftPad S M hM_nn hS_bound y) at hnorm
    simp only [dite_eq_left i.isLt, Fin.eta] at hnorm
    simpa only [add_sub_add_right_eq_sub, ← Real.dist_eq] using hnorm

/-- Every bounded metric subspace `S` of `(Fin n → ℝ)` (equipped with the $\ell^\infty$ metric)
can be isometrically embedded into `GromovHausdorff.GHSpace`. -/
theorem exists_isometry_bounded_fin_fun_to_GHSpace {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : Bornology.IsBounded S) :
    ∃ f : S → GHSpace, Isometry f := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall (0 : Fin n → ℝ)
  set M : ℝ := max C 0
  have hM_nn : 0 ≤ M := le_max_right C 0
  have hS_bound : ∀ x ∈ S, ∀ i : Fin n, |x i| ≤ M := fun x hx i ↦ by
    have hmem : dist x (0 : Fin n → ℝ) ≤ C := mem_closedBall.1 (hC hx)
    have hcoord : dist (x i) 0 ≤ dist x (0 : Fin n → ℝ) := dist_le_pi_dist x 0 i
    rw [Real.dist_eq, sub_zero] at hcoord
    exact hcoord.trans (hmem.trans (le_max_left C 0))
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ n * (2 * M + 1) * (1 / 2 : ℝ) ^ k
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by positivity
  have hr_sum : Summable r := by
    have hmul := summable_geometric_two.mul_left ((2 : ℝ) ^ n * (2 * M + 1))
    simpa only [r, mul_assoc] using hmul
  exact ⟨ellInftyBoxEmbed hr_pos hr_sum ∘ finFunShiftPad S M hM_nn hS_bound,
    (isometry_ellInftyBoxEmbed hr_pos hr_sum).comp
      (isometry_finFunShiftPad S M hM_nn hS_bound)⟩

end BoundedFinFun

/-! ### Counterexamples for Source Discrepancies -/

section SourceErrata

/-- Erratum counterexample for the proof of the $\ell^\infty$-box embedding: for every `t > 0`,
`scaledTwo t` has diameter `2 * t > t`, so `scaledTwo t ∉ ghBall t`. -/
theorem erratum_cor_1_4_scaledTwo_not_mem_ghBall {t : ℝ} (ht : 0 < t) :
    scaledTwo t ∉ ghBall t := by
  rw [mem_ghBall_iff, ghDiam_scaledTwo ht.le]
  linarith

/-- Erratum counterexample for the proof of the $\ell^\infty$-box embedding: for every `t > 0`,
there is no isometric embedding from `Set.Icc (0 : ℝ) t` into `ghBall t`, because
`diam (ghBall t) ≤ t / 2 < t`. -/
theorem erratum_cor_1_4_no_isometry_Icc_to_ghBall {t : ℝ} (ht : 0 < t) :
    ¬ ∃ f : Set.Icc (0 : ℝ) t → ghBall t, Isometry f := by
  rintro ⟨f, hf⟩
  let a : Set.Icc (0 : ℝ) t := ⟨0, left_mem_Icc.2 ht.le⟩
  let b : Set.Icc (0 : ℝ) t := ⟨t, right_mem_Icc.2 ht.le⟩
  have hdist_ab : dist a b = t := by
    rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht]
  have hf_ab : dist (f a) (f b) = t := by
    rw [hf.dist_eq, hdist_ab]
  have hfa_le : ghDiam (f a).1 ≤ t := mem_ghBall_iff.1 (f a).2
  have hfb_le : ghDiam (f b).1 ≤ t := mem_ghBall_iff.1 (f b).2
  have hgh : dist (f a) (f b) ≤ (1 / 2) * t := by
    rw [Subtype.dist_eq, dist_ghDist]
    have hle := ghDist_le_half_max_diam (f a).1.Rep (f b).1.Rep
    exact hle.trans (mul_le_mul_of_nonneg_left (max_le hfa_le hfb_le) (by norm_num))
  linarith

/-- The positive summable geometric sequence `n ↦ (1 / 2) ^ (n + 1)` used in counterexamples and
non-vacuity witnesses. -/
noncomputable def halfPowSeq (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1)

/-- Positivity of `halfPowSeq`. -/
lemma halfPowSeq_pos (n : ℕ) : 0 < halfPowSeq n := by
  dsimp only [halfPowSeq]
  positivity

/-- Summability of `halfPowSeq`. -/
lemma halfPowSeq_summable : Summable halfPowSeq := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) = halfPowSeq := by
    funext n
    simp only [halfPowSeq, pow_succ']
  rw [← h]
  exact summable_geometric_two.mul_left (1 / 2)

/-- The infinite sum `∑' n, halfPowSeq n` equals `1`. -/
@[simp]
theorem tsum_halfPowSeq : ∑' n, halfPowSeq n = 1 := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) = halfPowSeq := by
    funext n
    simp only [halfPowSeq, pow_succ']
  rw [← h, (hasSum_geometric_two.mul_left (1 / 2 : ℝ)).tsum_eq]
  norm_num

/-- The countable subset `S := {toGHSpace PUnit.{1}} ∪ range (n ↦ scaledTwo ((1 / 2) ^ (n + 2)))`
of `GromovHausdorff.GHSpace`. -/
noncomputable def erratumRemarkSet : Set GHSpace :=
  {toGHSpace PUnit.{1}} ∪ range (fun n : ℕ ↦ scaledTwo ((1 / 2 : ℝ) ^ (n + 2)))

/-- `erratumRemarkSet` is countable. -/
theorem countable_erratumRemarkSet : erratumRemarkSet.Countable :=
  (countable_singleton _).union (countable_range _)

private noncomputable def boolSeqToProdGHSubBall (b : ℕ → Bool) :
    ProdGHSubBall halfPowSeq_pos halfPowSeq_summable erratumRemarkSet :=
  ⟨⟨fun n ↦ if b n then scaledTwo ((1 / 2 : ℝ) ^ (n + 2)) else toGHSpace PUnit.{1},
    fun n ↦ by
      rw [mem_ghBall_iff]
      split_ifs
      · rw [ghDiam_scaledTwo (by positivity)]
        have hpow : 2 * (1 / 2 : ℝ) ^ (n + 2) = halfPowSeq n := by
          simp only [halfPowSeq, pow_succ']
          ring
        exact hpow.le
      · rw [ghDiam_punit]
        exact (halfPowSeq_pos n).le⟩,
    fun n ↦ by
      dsimp only
      split_ifs
      · exact Or.inr ⟨n, rfl⟩
      · exact Or.inl (mem_singleton _)⟩

private lemma boolSeqToProdGHSubBall_injective : Injective boolSeqToProdGHSubBall := by
  intro b₁ b₂ hb
  funext n
  have hseq : (boolSeqToProdGHSubBall b₁).1.seq n = (boolSeqToProdGHSubBall b₂).1.seq n :=
    congrFun (congrArg ProdGHBall.seq (congrArg Subtype.val hb)) n
  change (if b₁ n then scaledTwo ((1 / 2 : ℝ) ^ (n + 2)) else toGHSpace PUnit.{1}) =
      (if b₂ n then scaledTwo ((1 / 2 : ℝ) ^ (n + 2)) else toGHSpace PUnit.{1}) at hseq
  cases hb1 : b₁ n <;> cases hb2 : b₂ n
  · rfl
  · rw [hb1, hb2] at hseq
    simp only [Bool.false_eq_true, ↓reduceIte] at hseq
    have hd := congrArg ghDiam hseq
    rw [ghDiam_punit, ghDiam_scaledTwo (by positivity)] at hd
    have hpos : (0 : ℝ) < 2 * (1 / 2 : ℝ) ^ (n + 2) := by positivity
    linarith
  · rw [hb1, hb2] at hseq
    simp only [Bool.false_eq_true, ↓reduceIte] at hseq
    have hd := congrArg ghDiam hseq
    rw [ghDiam_punit, ghDiam_scaledTwo (by positivity)] at hd
    have hpos : (0 : ℝ) < 2 * (1 / 2 : ℝ) ^ (n + 2) := by positivity
    linarith
  · rfl

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro hcount
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n ↦ !(g n n)
  obtain ⟨k, hk⟩ := hg d
  have hkk : g k k = !(g k k) := congrFun hk k
  cases h : g k k <;> rw [h] at hkk <;> cases hkk

/-- Counterexample showing that closure in `GHSpace` alone does not yield an embedding into a
subset `S`: taking `r n = (1 / 2) ^ (n + 1)` and
`S = {toGHSpace PUnit.{1}} ∪ range (n ↦ scaledTwo ((1 / 2) ^ (n + 2)))`, `Countable S` and every
`sumMap` image lies in `GHSpace`, yet `ProdGHSubBall halfPowSeq_pos halfPowSeq_summable S` cannot
embed isometrically into `S` because `ℕ → Bool` injects into it. -/
theorem erratum_remark_counterexample_countable_set :
    Countable erratumRemarkSet ∧
      (∀ X : ProdGHBall halfPowSeq_pos halfPowSeq_summable,
        sumMap halfPowSeq_pos halfPowSeq_summable X ∈ (univ : Set GHSpace)) ∧
      ¬ ∃ f : ProdGHSubBall halfPowSeq_pos halfPowSeq_summable erratumRemarkSet →
        erratumRemarkSet, Isometry f := by
  refine ⟨countable_erratumRemarkSet.to_subtype, fun _ ↦ trivial, ?_⟩
  rintro ⟨f, hf⟩
  have hcount_sub : Countable erratumRemarkSet := countable_erratumRemarkSet.to_subtype
  have hinj : Injective (f ∘ boolSeqToProdGHSubBall) :=
    hf.injective.comp boolSeqToProdGHSubBall_injective
  exact not_countable_nat_to_bool hinj.countable

end SourceErrata

/-! ### Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-vacuity witness in `ProdGHBall halfPowSeq_pos halfPowSeq_summable` with
`seq n = scaledTwo ((1 / 2) ^ (n + 2))`. -/
noncomputable def witnessProdGHBallX : ProdGHBall halfPowSeq_pos halfPowSeq_summable where
  seq n := scaledTwo ((1 / 2 : ℝ) ^ (n + 2))
  mem_ball n := by
    rw [mem_ghBall_iff, ghDiam_scaledTwo (by positivity)]
    have hpow : 2 * (1 / 2 : ℝ) ^ (n + 2) = halfPowSeq n := by
      simp only [halfPowSeq, pow_succ']
      ring
    exact hpow.le

/-- Concrete constant one-point witness in `ProdGHBall halfPowSeq_pos halfPowSeq_summable`. -/
noncomputable def witnessProdGHBallY : ProdGHBall halfPowSeq_pos halfPowSeq_summable where
  seq _ := toGHSpace PUnit.{1}
  mem_ball n := punit_mem_ghBall (halfPowSeq_pos n).le

/-- Exact distance computation on the concrete witness pair:
`dist (sumMap ... witnessProdGHBallX) (sumMap ... witnessProdGHBallY) = 1 / 4`. -/
theorem dist_sumMap_witnessProdGHBall :
    dist (sumMap halfPowSeq_pos halfPowSeq_summable witnessProdGHBallX)
      (sumMap halfPowSeq_pos halfPowSeq_summable witnessProdGHBallY) = 1 / 4 := by
  rw [dist_sumMap_eq, dist_prodGHBall_def]
  have hterm : ∀ n : ℕ,
      dist (witnessProdGHBallX.seq n) (witnessProdGHBallY.seq n) = (1 / 2 : ℝ) ^ (n + 2) := by
    intro n
    dsimp only [witnessProdGHBallX, witnessProdGHBallY]
    rw [← scaledTwo_zero, dist_scaledTwo (by positivity) le_rfl, sub_zero,
      abs_of_nonneg (by positivity)]
  simp_rw [hterm]
  refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
  · have hle : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  · have h0 : ((1 / 2 : ℝ) ^ (0 + 2)) = 1 / 4 := by norm_num
    have hbdd : BddAbove (range fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) := by
      refine ⟨1 / 4, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hle : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    exact h0 ▸ le_ciSup hbdd 0

/-- Exact diameter computation on `witnessProdGHBallX`:
`ghDiam (sumMap halfPowSeq_pos halfPowSeq_summable witnessProdGHBallX) = 69 / 2`. -/
theorem ghDiam_sumMap_witnessProdGHBall :
    ghDiam (sumMap halfPowSeq_pos halfPowSeq_summable witnessProdGHBallX) = 69 / 2 := by
  rw [ghDiam_sumMap, tsum_halfPowSeq]
  change 36 * 1 - 3 * ((1 / 2 : ℝ) ^ (0 + 1)) = 69 / 2
  norm_num

/-- `toGHSpace PUnit.{1}` belongs to `ghHausdorffLevel 0`. -/
theorem punit_mem_ghHausdorffLevel_zero : toGHSpace PUnit.{1} ∈ ghHausdorffLevel 0 := by
  rw [mem_ghHausdorffLevel_iff, ghDimH_punit]

/-- `scaledTwo 1` belongs to `ghHausdorffLevel 0`. -/
theorem scaledTwo_one_mem_ghHausdorffLevel_zero : scaledTwo 1 ∈ ghHausdorffLevel 0 := by
  rw [mem_ghHausdorffLevel_iff, ghDimH_scaledTwo]

/-- Concrete witness in `ProdGHSubBall halfPowSeq_pos halfPowSeq_summable (ghHausdorffLevel 0)`. -/
noncomputable def witnessHausdorffZero :
    ProdGHSubBall halfPowSeq_pos halfPowSeq_summable (ghHausdorffLevel 0) :=
  ⟨witnessProdGHBallX, fun n ↦ by
    rw [mem_ghHausdorffLevel_iff]
    exact ghDimH_scaledTwo _⟩

/-- The `sumMapHausdorffLevel` image of `witnessHausdorffZero` has diameter `69 / 2`. -/
theorem ghDiam_witnessHausdorffZero :
    ghDiam (sumMapHausdorffLevel halfPowSeq_pos halfPowSeq_summable 0 witnessHausdorffZero :
      GHSpace) = 69 / 2 :=
  ghDiam_sumMap_witnessProdGHBall

/-- The `sumMapHausdorffLevel` image of `witnessHausdorffZero` has Hausdorff dimension `0`. -/
theorem ghDimH_witnessHausdorffZero :
    ghDimH (sumMapHausdorffLevel halfPowSeq_pos halfPowSeq_summable 0 witnessHausdorffZero :
      GHSpace) = 0 :=
  mem_ghHausdorffLevel_iff.1 (sumMapHausdorffLevel halfPowSeq_pos halfPowSeq_summable 0
    witnessHausdorffZero).2

private lemma dimH_unitInterval : dimH (univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
  rw [← isometry_subtype_coe.dimH_image, image_univ, Subtype.range_coe]
  have hint : (interior (Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨1 / 2, by rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
  simpa only [Module.finrank_self, Nat.cast_one] using Real.dimH_of_nonempty_interior hint

private lemma dimH_scaled_unitInterval {t : ℝ} [Fact (0 < t)] :
    dimH (univ : Set (ScaledSpace t (Set.Icc (0 : ℝ) 1))) = 1 := by
  have ht : 0 < t := Fact.out
  let f : Set.Icc (0 : ℝ) 1 → ScaledSpace t (Set.Icc (0 : ℝ) 1) := ScaledSpace.mk
  have hsurj : Surjective f := fun x ↦ ⟨x.val, rfl⟩
  have hlip : LipschitzWith (Real.toNNReal t) f :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal t ht.le, dist_eq]
  have hanti : AntilipschitzWith (Real.toNNReal t⁻¹) f :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      rw [Real.coe_toNNReal t⁻¹ (inv_nonneg.2 ht.le), dist_eq, ← mul_assoc,
        inv_mul_cancel₀ ht.ne', one_mul]
  rw [← hsurj.range_eq, ← image_univ, ← dimH_unitInterval]
  exact le_antisymm (hlip.dimH_image_le _) (hanti.le_dimH_image _)

private lemma diam_unitInterval : Metric.diam (univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
    let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
    have hd : dist x₀ x₁ = 1 := by simp [x₀, x₁, Subtype.dist_eq, Real.dist_eq]
    exact hd.symm.trans_le
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x₀) (mem_univ x₁))

/-- Concrete positive-dimension witness in
`ProdGHSubBall halfPowSeq_pos halfPowSeq_summable (ghHausdorffLevel 1)` built from scaled unit
intervals. -/
noncomputable def witnessHausdorffOne :
    ProdGHSubBall halfPowSeq_pos halfPowSeq_summable (ghHausdorffLevel 1) :=
  ⟨⟨fun n ↦
      let _ : Fact (0 < halfPowSeq n) := ⟨halfPowSeq_pos n⟩
      toGHSpace (ScaledSpace (halfPowSeq n) (Set.Icc (0 : ℝ) 1)),
    fun n ↦ by
      let _ : Fact (0 < halfPowSeq n) := ⟨halfPowSeq_pos n⟩
      rw [mem_ghBall_iff, ghDiam_toGHSpace, diam_scaledSpace, diam_unitInterval, mul_one]⟩,
    fun n ↦ by
      let _ : Fact (0 < halfPowSeq n) := ⟨halfPowSeq_pos n⟩
      rw [mem_ghHausdorffLevel_iff, ghDimH_toGHSpace, dimH_scaled_unitInterval]⟩

/-- The `sumMapHausdorffLevel` image of `witnessHausdorffOne` has diameter `69 / 2`. -/
theorem ghDiam_witnessHausdorffOne :
    ghDiam (sumMapHausdorffLevel halfPowSeq_pos halfPowSeq_summable 1 witnessHausdorffOne :
      GHSpace) = 69 / 2 := by
  rw [coe_sumMapHausdorffLevel, ghDiam_sumMap, tsum_halfPowSeq]
  change 36 * 1 - 3 * ((1 / 2 : ℝ) ^ (0 + 1)) = 69 / 2
  norm_num

/-- The `sumMapHausdorffLevel` image of `witnessHausdorffOne` has Hausdorff dimension `1`. -/
theorem ghDimH_witnessHausdorffOne :
    ghDimH (sumMapHausdorffLevel halfPowSeq_pos halfPowSeq_summable 1 witnessHausdorffOne :
      GHSpace) = 1 :=
  mem_ghHausdorffLevel_iff.1 (sumMapHausdorffLevel halfPowSeq_pos halfPowSeq_summable 1
    witnessHausdorffOne).2

end NonVacuityWitnesses

end Papers.arxiv_2507_07449
