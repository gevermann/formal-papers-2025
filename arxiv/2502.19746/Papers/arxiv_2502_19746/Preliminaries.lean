module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Byakuno, "An Isometric Embedding of
   the $\ell^\infty$ product space of two bounded subspaces of the Gromov-Hausdorff Space into the
   Gromov-Hausdorff Space", arXiv:2502.19746, https://arxiv.org/abs/2502.19746. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence

/-!
# Preliminaries on the Gromov–Hausdorff Space and Real-Line Embedding

This module formalizes Section 2 and the foundational Section 1 properties of Takuma Byakuno,
*An Isometric Embedding of the $\ell^\infty$ product space of two bounded subspaces of the
Gromov-Hausdorff Space into the Gromov-Hausdorff Space*
(`GHBs2GHBs.tex`, `arXiv:2502.19746`):

- Relational image (`GromovHausdorff.relImage`) and relational inverse
  (`GromovHausdorff.relInv`), together with membership, monotonicity, singleton, and round-trip
  inclusion lemmas.
- Bridges between `GromovHausdorff.IsMetricCorrespondence`,
  `GromovHausdorff.correspondenceDistortion`, and `GromovHausdorff.ghDist`.
- Characterization of `GromovHausdorff.GHSpace` (`GromovHausdorff.ghSpace_characterization`),
  isometry congruence (`GromovHausdorff.ghDist_congr`), diameter (`GromovHausdorff.ghDiam`),
  the diameter bound `GromovHausdorff.ghDist_le_max_diam`, and the $2$-Lipschitz continuity of
  `GromovHausdorff.ghDiam` (`GromovHausdorff.lipschitzWith_ghDiam`), yielding uniform diameter
  bounds on bounded subsets of `GHSpace`.
- Diameter-bounded subspaces $\mathcal{M}_{\le r}$ (`GromovHausdorff.ghBall`) and diameter spheres
  $\mathcal{B}(r)$ (`GromovHausdorff.ghSphere`).
- Exact Gromov–Hausdorff distance between intervals $[0, a]$ and $[0, b]$
  (`GromovHausdorff.ghDist_Icc_zero_eq`) and the isometric embedding of bounded subsets of
  $\mathbb{R}$ into `GHSpace` (`GromovHausdorff.intervalGH`,
  `GromovHausdorff.exists_isometry_to_ghSpace_of_isBounded_real`).

## Main declarations

- `GromovHausdorff.relImage`, `GromovHausdorff.relInv`,
  `GromovHausdorff.subset_relImage_relInv_relImage`: relational image, relational inverse, and
  double-image inclusion for metric correspondences.
- `GromovHausdorff.isMetricCorrespondence_iff_relImage`,
  `GromovHausdorff.IsMetricCorrespondence.relInv`,
  `GromovHausdorff.ghDist_le_half_correspondenceDistortion`,
  `GromovHausdorff.exists_isMetricCorrespondence_correspondenceDistortion_lt`,
  `GromovHausdorff.abs_dist_sub_le_correspondenceDistortion_of_compact`,
  `GromovHausdorff.correspondenceDistortion_le_of_compact`: correspondence and distortion bridges.
- `GromovHausdorff.ghSpace_characterization`, `GromovHausdorff.ghDist_congr`,
  `GromovHausdorff.ghDiam`, `GromovHausdorff.ghDist_le_half_max_diam`,
  `GromovHausdorff.ghDist_le_max_diam`, `GromovHausdorff.abs_diam_sub_le_two_mul_ghDist`,
  `GromovHausdorff.abs_ghDiam_sub_le_two_mul_dist`, `GromovHausdorff.lipschitzWith_ghDiam`,
  `GromovHausdorff.bddAbove_ghDiam_image_of_isBounded`,
  `GromovHausdorff.exists_pos_forall_ghDiam_le_of_isBounded`: characterization, diameter bounds,
  and $2$-Lipschitz continuity on `GHSpace`.
- `GromovHausdorff.ghBall`, `GromovHausdorff.ghSphere`, `GromovHausdorff.isBounded_ghBall`,
  `GromovHausdorff.nonempty_ghBall_of_nonneg`: subspaces $\mathcal{M}_{\le r}$ and $\mathcal{B}(r)$.
- `GromovHausdorff.intervalGH`, `GromovHausdorff.ghDist_Icc_zero_eq`,
  `GromovHausdorff.dist_intervalGH_eq`,
  `GromovHausdorff.exists_isometry_to_ghSpace_of_isBounded_real`: real-line isometric embedding.

## Source correspondence

In `GHBs2GHBs.tex`:
- Section 1 (`lines 113–118`): `GromovHausdorff.ghSpace_characterization`.
- Section 1 (`lines 138–142`): `GromovHausdorff.ghBall`, `GromovHausdorff.ghBall_def`,
  `GromovHausdorff.ghSphere`, `GromovHausdorff.ghSphere_def`, `GromovHausdorff.mem_ghBall_iff`,
  `GromovHausdorff.mem_ghSphere_iff`, `GromovHausdorff.ghSphere_subset_ghBall`,
  `GromovHausdorff.ghBall_mono`, `GromovHausdorff.isBounded_ghBall`,
  `GromovHausdorff.nonempty_ghBall_of_nonneg`.
- Section 1 (`line 162`): `GromovHausdorff.intervalGH`, `GromovHausdorff.intervalGH_def`,
  `GromovHausdorff.ghDist_Icc_zero_eq`, `GromovHausdorff.dist_intervalGH_eq`,
  `GromovHausdorff.exists_isometry_to_ghSpace_of_isBounded_real`.
- Section 2 (`lines 165–175`): `GromovHausdorff.relImage`, `GromovHausdorff.relImage_def`,
  `GromovHausdorff.mem_relImage`, `GromovHausdorff.relImage_singleton`,
  `GromovHausdorff.relImage_mono`, `GromovHausdorff.subset_relImage_relInv_relImage`,
  `GromovHausdorff.relInv`, `GromovHausdorff.relInv_def`, `GromovHausdorff.mem_relInv`,
  `GromovHausdorff.relInv_relInv`, `GromovHausdorff.relInv_eq_preimage_swap`.
- Section 2 (`lines 176–188`): `GromovHausdorff.isMetricCorrespondence_iff_relImage`,
  `GromovHausdorff.IsMetricCorrespondence.relInv`,
  `GromovHausdorff.correspondenceDistortion_relInv`,
  `GromovHausdorff.ghDist_le_half_correspondenceDistortion`,
  `GromovHausdorff.exists_isMetricCorrespondence_correspondenceDistortion_lt`,
  `GromovHausdorff.abs_dist_sub_le_correspondenceDistortion_of_compact`,
  `GromovHausdorff.correspondenceDistortion_le_of_compact`.
- Section 2 (`lines 190–206`): `GromovHausdorff.ghDist_congr`, `GromovHausdorff.ghDiam`,
  `GromovHausdorff.ghDiam_def`, `GromovHausdorff.ghDiam_nonneg`,
  `GromovHausdorff.ghDiam_toGHSpace`, `GromovHausdorff.ghDist_le_half_max_diam`,
  `GromovHausdorff.ghDist_le_max_diam`, `GromovHausdorff.abs_diam_sub_le_two_mul_ghDist`,
  `GromovHausdorff.abs_ghDiam_sub_le_two_mul_dist`, `GromovHausdorff.lipschitzWith_ghDiam`,
  `GromovHausdorff.bddAbove_ghDiam_image_of_isBounded`,
  `GromovHausdorff.exists_pos_forall_ghDiam_le_of_isBounded`.

-/

public section

open Metric Set GromovHausdorff

namespace Papers.arxiv_2502_19746

/-! ### Relational Image and Inverse -/

section Relations

variable {X Y : Type*}

/-- The image $R[A] = \{y \in Y \mid \exists a \in A, (a, y) \in R\}$ of a subset $A \subseteq X$
under a relation $R \subseteq X \times Y$. -/
def relImage (R : Set (X × Y)) (A : Set X) : Set Y :=
  {y | ∃ a ∈ A, (a, y) ∈ R}

/-- Definitional formula for `GromovHausdorff.relImage`. -/
lemma relImage_def (R : Set (X × Y)) (A : Set X) :
    relImage R A = {y : Y | ∃ a ∈ A, (a, y) ∈ R} := by
  rfl

/-- Membership characterization for `GromovHausdorff.relImage`. -/
@[simp, grind =]
lemma mem_relImage {R : Set (X × Y)} {A : Set X} {y : Y} :
    y ∈ relImage R A ↔ ∃ a ∈ A, (a, y) ∈ R := by
  rfl

/-- The relational image of a singleton $\{x\}$ under $R$ is $\{y \in Y \mid (x, y) \in R\}$. -/
@[simp, grind =]
lemma relImage_singleton (R : Set (X × Y)) (x : X) :
    relImage R {x} = {y : Y | (x, y) ∈ R} := by
  ext y
  simp

/-- Monotonicity of `GromovHausdorff.relImage` with respect to subset inclusion. -/
lemma relImage_mono {R : Set (X × Y)} {A B : Set X} (hAB : A ⊆ B) :
    relImage R A ⊆ relImage R B :=
  fun _ ⟨a, ha, hay⟩ ↦ ⟨a, hAB ha, hay⟩

/-- The inverse relation $R^{-1} = \{(y, x) \mid (x, y) \in R\} \subseteq Y \times X$ of a
relation $R \subseteq X \times Y$. -/
def relInv (R : Set (X × Y)) : Set (Y × X) :=
  {p | (p.2, p.1) ∈ R}

/-- Definitional formula for `GromovHausdorff.relInv`. -/
lemma relInv_def (R : Set (X × Y)) :
    relInv R = {p : Y × X | (p.2, p.1) ∈ R} := by
  rfl

/-- Membership characterization for `GromovHausdorff.relInv`. -/
@[simp, grind =]
lemma mem_relInv {R : Set (X × Y)} {p : Y × X} :
    p ∈ relInv R ↔ (p.2, p.1) ∈ R := by
  rfl

/-- Taking the inverse relation twice returns the original relation. -/
@[simp]
lemma relInv_relInv (R : Set (X × Y)) : relInv (relInv R) = R := by
  rfl

/-- The inverse relation `GromovHausdorff.relInv R` equals `Prod.swap ⁻¹' R`. -/
lemma relInv_eq_preimage_swap (R : Set (X × Y)) : relInv R = Prod.swap ⁻¹' R := by
  rfl

/-- Any subset $A \subseteq X$ is contained in $R^{-1}[R[A]]$ whenever $R$ is a metric
correspondence. -/
lemma subset_relImage_relInv_relImage {R : Set (X × Y)} (hR : IsMetricCorrespondence R)
    (A : Set X) : A ⊆ relImage (relInv R) (relImage R A) := by
  intro x hx
  obtain ⟨y, hy⟩ := (isMetricCorrespondence_iff.1 hR).1 x
  exact ⟨y, ⟨x, hx, hy⟩, hy⟩

end Relations

/-! ### Correspondence and Distortion Bridges -/

section CorrespondenceBridges

variable {X Y : Type*}

/-- A relation $R \subseteq X \times Y$ is a metric correspondence if and only if $R[\{x\}]$ and
$R^{-1}[\{y\}]$ are nonempty for every $x \in X$ and $y \in Y$. -/
lemma isMetricCorrespondence_iff_relImage {R : Set (X × Y)} :
    IsMetricCorrespondence R ↔
      (∀ x : X, (relImage R {x}).Nonempty) ∧
        (∀ y : Y, (relImage (relInv R) {y}).Nonempty) := by
  rw [isMetricCorrespondence_iff]
  simp [Set.Nonempty]

/-- The inverse of a metric correspondence is again a metric correspondence. -/
lemma IsMetricCorrespondence.relInv {R : Set (X × Y)} (hR : IsMetricCorrespondence R) :
    IsMetricCorrespondence (_root_.Papers.arxiv_2502_19746.relInv R) := by
  rw [relInv_eq_preimage_swap]
  exact hR.swap

/-- Taking the inverse relation preserves `GromovHausdorff.correspondenceDistortion`. -/
@[simp, grind =]
lemma correspondenceDistortion_relInv [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) :
    correspondenceDistortion (relInv R) = correspondenceDistortion R := by
  rw [relInv_eq_preimage_swap, correspondenceDistortion_swap]

/-- Pointwise distortion bound on compact pseudometric spaces: for any $(x, y), (\xi, \eta) \in R$,
$|d_X(x, \xi) - d_Y(y, \eta)| \le \mathrm{dis}(R)$. -/
theorem abs_dist_sub_le_correspondenceDistortion_of_compact [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] {R : Set (X × Y)} {p q : X × Y}
    (hp : p ∈ R) (hq : q ∈ R) :
    |dist p.1 q.1 - dist p.2 q.2| ≤ correspondenceDistortion R :=
  abs_dist_sub_le_correspondenceDistortion (correspondenceEDistortion_ne_top R) hp hq

/-- Upper bound on `GromovHausdorff.correspondenceDistortion` from a uniform pairwise bound
$c \ge 0$ on all pairs in $R$. -/
theorem correspondenceDistortion_le_of_compact [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R : Set (X × Y)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ c) :
    correspondenceDistortion R ≤ c := by
  have hed : correspondenceEDistortion R ≤ ENNReal.ofReal c := by
    rw [correspondenceEDistortion_def]
    refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h p hp q hq)
  rw [correspondenceDistortion_def]
  simpa only [ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hed

/-- For any metric correspondence $R$ between nonempty compact metric spaces $X$ and $Y$,
$d_{\mathrm{GH}}(X, Y) \le \frac{1}{2}\mathrm{dis}(R)$. -/
theorem ghDist_le_half_correspondenceDistortion [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {R : Set (X × Y)}
    (hR : IsMetricCorrespondence R) :
    ghDist X Y ≤ correspondenceDistortion R / 2 :=
  ghDist_le_of_isMetricCorrespondence hR fun _ hp _ hq ↦ by
    linarith [abs_dist_sub_le_correspondenceDistortion_of_compact hp hq]

/-- If $d_{\mathrm{GH}}(X, Y) < r$, then there exists a metric correspondence $R$ between $X$ and
$Y$ with $\mathrm{dis}(R) < 2r$. -/
theorem exists_isMetricCorrespondence_correspondenceDistortion_lt [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {r : ℝ} (hr : ghDist X Y < r) :
    ∃ R : Set (X × Y), IsMetricCorrespondence R ∧ correspondenceDistortion R < 2 * r := by
  set S := correspondenceDistortion '' {R : Set (X × Y) | IsMetricCorrespondence R}
  have hS_ne : S.Nonempty := ⟨_, univ, isMetricCorrespondence_univ, rfl⟩
  have hsInf_lt : sInf S < 2 * r := by
    have hgh := ghDist_eq_half_sInf_correspondenceDistortion (X := X) (Y := Y)
    linarith
  obtain ⟨_, ⟨R, hR, rfl⟩, hRlt⟩ := exists_lt_of_csInf_lt hS_ne hsInf_lt
  exact ⟨R, hR, hRlt⟩

end CorrespondenceBridges

/-! ### Characterization, Congruence, Diameter, and 2-Lipschitz Continuity -/

section DiameterAndCharacterization

/-- Gromov–Hausdorff distance is invariant under replacing the first space by an isometric copy. -/
theorem ghDist_congr {X Y Z : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    (e : X ≃ᵢ Z) : ghDist X Y = ghDist Z Y := by
  rw [ghDist, ghDist, toGHSpace_eq_toGHSpace_iff_isometryEquiv.2 ⟨e⟩]

/-- The diameter $\mathrm{diam}(p)$ of a point $p \in \mathcal{M}$, defined via its canonical
compact metric representative `p.Rep`. -/
noncomputable def ghDiam (p : GHSpace) : ℝ :=
  diam (univ : Set p.Rep)

/-- Definitional formula for `GromovHausdorff.ghDiam`. -/
lemma ghDiam_def (p : GHSpace) : ghDiam p = diam (univ : Set p.Rep) := by
  rfl

/-- The diameter of any point in `GHSpace` is nonnegative. -/
lemma ghDiam_nonneg (p : GHSpace) : 0 ≤ ghDiam p :=
  diam_nonneg

/-- On the image `toGHSpace X` of a nonempty compact metric space $X$, `ghDiam` recovers the
diameter of $X$. -/
@[simp, grind =]
lemma ghDiam_toGHSpace {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghDiam (toGHSpace X) = diam (univ : Set X) := by
  rw [ghDiam_def]
  have heq : toGHSpace (toGHSpace X).Rep = toGHSpace X := GHSpace.toGHSpace_rep (toGHSpace X)
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 heq
  simpa only [e.range_eq_univ] using e.isometry.diam_range.symm

/-- For nonempty compact metric spaces $X$ and $Y$,
$d_{\mathrm{GH}}(X, Y) \le \frac{1}{2} \max\{\mathrm{diam}(X), \mathrm{diam}(Y)\}$. -/
theorem ghDist_le_half_max_diam {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y ≤ max (diam (univ : Set X)) (diam (univ : Set Y)) / 2 := by
  have hmax_nn : 0 ≤ max (diam (univ : Set X)) (diam (univ : Set Y)) :=
    le_trans diam_nonneg (le_max_left _ _)
  have hdis : correspondenceDistortion (univ : Set (X × Y)) ≤
      max (diam (univ : Set X)) (diam (univ : Set Y)) := by
    refine correspondenceDistortion_le_of_compact hmax_nn fun p _ q _ ↦ ?_
    have hx := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ p.1) (mem_univ q.1)
    have hy := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ p.2) (mem_univ q.2)
    have hx_nn : 0 ≤ dist p.1 q.1 := dist_nonneg
    have hy_nn : 0 ≤ dist p.2 q.2 := dist_nonneg
    exact abs_le.2
      ⟨by linarith [le_max_right (diam (univ : Set X)) (diam (univ : Set Y))],
        by linarith [le_max_left (diam (univ : Set X)) (diam (univ : Set Y))]⟩
  exact (ghDist_le_half_correspondenceDistortion isMetricCorrespondence_univ).trans
    (div_le_div_of_nonneg_right hdis zero_le_two)

/-- For nonempty compact metric spaces $X$ and $Y$,
$d_{\mathrm{GH}}(X, Y) \le \max\{\mathrm{diam}(X), \mathrm{diam}(Y)\}$. -/
theorem ghDist_le_max_diam {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y ≤ max (diam (univ : Set X)) (diam (univ : Set Y)) := by
  have hmax_nn : 0 ≤ max (diam (univ : Set X)) (diam (univ : Set Y)) :=
    le_trans diam_nonneg (le_max_left _ _)
  exact ghDist_le_half_max_diam.trans (half_le_self hmax_nn)

private lemma diam_le_diam_add_correspondenceDistortion {A B : Type*} [MetricSpace A]
    [CompactSpace A] [MetricSpace B] [CompactSpace B]
    {R : Set (A × B)} (hR : IsMetricCorrespondence R) :
    diam (univ : Set A) ≤ diam (univ : Set B) + correspondenceDistortion R := by
  refine diam_le_of_forall_dist_le
    (add_nonneg diam_nonneg (correspondenceDistortion_nonneg R)) fun a₀ _ a₁ _ ↦ ?_
  obtain ⟨b₀, hb₀⟩ := (isMetricCorrespondence_iff.1 hR).1 a₀
  obtain ⟨b₁, hb₁⟩ := (isMetricCorrespondence_iff.1 hR).1 a₁
  have hdis := (abs_le.1 (abs_dist_sub_le_correspondenceDistortion_of_compact hb₀ hb₁)).2
  have hb_diam := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ b₀) (mem_univ b₁)
  linarith

/-- For nonempty compact metric spaces $X$ and $Y$,
$|\mathrm{diam}(X) - \mathrm{diam}(Y)| \le 2\,d_{\mathrm{GH}}(X, Y)$. -/
theorem abs_diam_sub_le_two_mul_ghDist {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    |diam (univ : Set X) - diam (univ : Set Y)| ≤ 2 * ghDist X Y := by
  set S := correspondenceDistortion '' {R : Set (X × Y) | IsMetricCorrespondence R}
  have hS_ne : S.Nonempty := ⟨_, univ, isMetricCorrespondence_univ, rfl⟩
  have hle : |diam (univ : Set X) - diam (univ : Set Y)| ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨R, hR, rfl⟩
    have hXY := diam_le_diam_add_correspondenceDistortion hR
    have hYX := diam_le_diam_add_correspondenceDistortion (IsMetricCorrespondence.relInv hR)
    rw [correspondenceDistortion_relInv] at hYX
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hgh := ghDist_eq_half_sInf_correspondenceDistortion (X := X) (Y := Y)
  linarith

/-- For any $p, q \in \mathcal{M}$,
$|\mathrm{diam}(p) - \mathrm{diam}(q)| \le 2\,\mathrm{dist}(p, q)$. -/
theorem abs_ghDiam_sub_le_two_mul_dist (p q : GHSpace) :
    |ghDiam p - ghDiam q| ≤ 2 * dist p q := by
  rw [ghDiam_def, ghDiam_def, dist_ghDist]
  exact abs_diam_sub_le_two_mul_ghDist

/-- The diameter functional `GromovHausdorff.ghDiam : GHSpace → ℝ` is $2$-Lipschitz. -/
theorem lipschitzWith_ghDiam : LipschitzWith 2 ghDiam := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  simpa [Real.dist_eq] using abs_ghDiam_sub_le_two_mul_dist p q

/-- The image of any bounded subset of `GHSpace` under `GromovHausdorff.ghDiam` is bounded above. -/
theorem bddAbove_ghDiam_image_of_isBounded {s : Set GHSpace} (hs : Bornology.IsBounded s) :
    BddAbove (ghDiam '' s) :=
  (lipschitzWith_ghDiam.isBounded_image hs).bddAbove

/-- For any bounded subset $s \subseteq \mathcal{M}$, there exists $r > 0$ such that every
$Z \in s$ satisfies $\mathrm{diam}(Z) \le r$. -/
theorem exists_pos_forall_ghDiam_le_of_isBounded {s : Set GHSpace} (hs : Bornology.IsBounded s) :
    ∃ r > 0, ∀ p ∈ s, ghDiam p ≤ r := by
  obtain ⟨C, hC⟩ := bddAbove_ghDiam_image_of_isBounded hs
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun p hp ↦ ?_⟩
  exact (hC ⟨p, hp, rfl⟩).trans (le_max_left C 1)

/-- Characterization of `GHSpace`:
1. Every $p \in \mathcal{M}$ is represented by a nonempty compact metric space `p.Rep` with
   `toGHSpace p.Rep = p`.
2. Every nonempty compact metric space $X$ is isometric to `p.Rep` for some $p \in \mathcal{M}$.
3. Two elements $p, q \in \mathcal{M}$ with isometric representatives are equal. -/
theorem ghSpace_characterization.{u} :
    (∀ p : GHSpace, CompactSpace p.Rep ∧ Nonempty p.Rep ∧ toGHSpace p.Rep = p) ∧
      (∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X],
        ∃ p : GHSpace, Nonempty (X ≃ᵢ p.Rep)) ∧
      (∀ p q : GHSpace, Nonempty (p.Rep ≃ᵢ q.Rep) → p = q) := by
  refine ⟨fun p ↦ ⟨inferInstance, inferInstance, p.toGHSpace_rep⟩, fun X _ _ _ ↦ ?_,
    fun p q h ↦ ?_⟩
  · refine ⟨toGHSpace X, ?_⟩
    exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 (GHSpace.toGHSpace_rep (toGHSpace X)).symm
  · have hrep := toGHSpace_eq_toGHSpace_iff_isometryEquiv.2 h
    rwa [p.toGHSpace_rep, q.toGHSpace_rep] at hrep

end DiameterAndCharacterization

/-! ### Diameter-Bounded Subspaces $\mathcal{M}_{\le r}$ and Diameter Spheres $\mathcal{B}(r)$ -/

section Subspaces

/-- The subspace $\mathcal{M}_{\le r} = \{Z \in \mathcal{M} \mid \mathrm{diam}(Z) \le r\}$ of
compact metric spaces up to isometry with diameter at most $r$. -/
def ghBall (r : ℝ) : Set GHSpace :=
  {Z | ghDiam Z ≤ r}

/-- The subspace $\mathcal{B}(r) = \{Z \in \mathcal{M} \mid \mathrm{diam}(Z) = r\}$ of compact
metric spaces up to isometry with diameter equal to $r$. -/
def ghSphere (r : ℝ) : Set GHSpace :=
  {Z | ghDiam Z = r}

/-- Definitional formula for `GromovHausdorff.ghBall`. -/
lemma ghBall_def (r : ℝ) : ghBall r = {Z : GHSpace | ghDiam Z ≤ r} := by
  rfl

/-- Definitional formula for `GromovHausdorff.ghSphere`. -/
lemma ghSphere_def (r : ℝ) : ghSphere r = {Z : GHSpace | ghDiam Z = r} := by
  rfl

/-- Membership characterization for `GromovHausdorff.ghBall`. -/
@[simp, grind =]
lemma mem_ghBall_iff {r : ℝ} {Z : GHSpace} : Z ∈ ghBall r ↔ ghDiam Z ≤ r := by
  rfl

/-- Membership characterization for `GromovHausdorff.ghSphere`. -/
@[simp, grind =]
lemma mem_ghSphere_iff {r : ℝ} {Z : GHSpace} : Z ∈ ghSphere r ↔ ghDiam Z = r := by
  rfl

/-- The diameter sphere $\mathcal{B}(r)$ is contained in $\mathcal{M}_{\le r}$. -/
lemma ghSphere_subset_ghBall {r : ℝ} : ghSphere r ⊆ ghBall r :=
  fun _ h ↦ le_of_eq h

/-- Monotonicity of `GromovHausdorff.ghBall` in the radius parameter $r$. -/
lemma ghBall_mono {r s : ℝ} (hrs : r ≤ s) : ghBall r ⊆ ghBall s :=
  fun _ h ↦ h.trans hrs

/-- Every diameter-bounded subspace $\mathcal{M}_{\le r}$ is bounded in `GHSpace`. -/
theorem isBounded_ghBall (r : ℝ) : Bornology.IsBounded (ghBall r) := by
  refine isBounded_iff.2 ⟨r, fun p hp q hq ↦ ?_⟩
  rw [dist_ghDist]
  refine ghDist_le_max_diam.trans (max_le ?_ ?_)
  · exact mem_ghBall_iff.1 hp
  · exact mem_ghBall_iff.1 hq

/-- For $r \ge 0$, the subspace $\mathcal{M}_{\le r}$ is nonempty (witnessed by a one-point
space). -/
lemma nonempty_ghBall_of_nonneg {r : ℝ} (hr : 0 ≤ r) : (ghBall r).Nonempty := by
  refine ⟨toGHSpace Unit, mem_ghBall_iff.2 ?_⟩
  rw [ghDiam_toGHSpace, diam_subsingleton subsingleton_univ]
  exact hr

end Subspaces

/-! ### Isometric Embedding of Bounded Subsets of $\mathbb{R}$ -/

section RealLineEmbedding

private lemma diam_univ_Icc_zero {b : ℝ} (hb : 0 ≤ b) :
    diam (univ : Set (Icc (0 : ℝ) b)) = b := by
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le hb fun x _ y _ ↦ ?_
    change |(x : ℝ) - y| ≤ b
    exact abs_le.2 ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  · let p₀ : Icc (0 : ℝ) b := ⟨0, le_rfl, hb⟩
    let p₁ : Icc (0 : ℝ) b := ⟨b, hb, le_rfl⟩
    have hle := dist_le_diam_of_mem (isCompact_univ (X := Icc (0 : ℝ) b)).isBounded
      (mem_univ p₀) (mem_univ p₁)
    have hd : dist p₀ p₁ = b := by
      change |(0 : ℝ) - b| = b
      rw [zero_sub, abs_neg, abs_of_nonneg hb]
    rwa [hd] at hle

private lemma ghDist_Icc_zero_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    [Nonempty (Icc (0 : ℝ) a)] [Nonempty (Icc (0 : ℝ) b)] :
    ghDist (Icc (0 : ℝ) a) (Icc (0 : ℝ) b) ≤ (b - a) / 2 := by
  let R : Set (Icc (0 : ℝ) a × Icc (0 : ℝ) b) :=
    {p | 0 ≤ (p.2 : ℝ) - p.1 ∧ (p.2 : ℝ) - p.1 ≤ b - a}
  have hR : IsMetricCorrespondence R := by
    refine isMetricCorrespondence_iff.2 ⟨fun t ↦ ?_, fun s ↦ ?_⟩
    · refine ⟨⟨t.1, t.2.1, t.2.2.trans hab⟩, ?_⟩
      change 0 ≤ (t : ℝ) - t ∧ (t : ℝ) - t ≤ b - a
      exact ⟨by linarith, by linarith⟩
    · by_cases hs : (s : ℝ) ≤ a
      · refine ⟨⟨s.1, s.2.1, hs⟩, ?_⟩
        change 0 ≤ (s : ℝ) - s ∧ (s : ℝ) - s ≤ b - a
        exact ⟨by linarith, by linarith⟩
      · refine ⟨⟨a, ha, le_rfl⟩, ?_⟩
        change 0 ≤ (s : ℝ) - a ∧ (s : ℝ) - a ≤ b - a
        exact ⟨by linarith, by linarith [s.2.2]⟩
  refine ghDist_le_of_isMetricCorrespondence hR fun p hp q hq ↦ ?_
  have hp' : 0 ≤ (p.2 : ℝ) - p.1 ∧ (p.2 : ℝ) - p.1 ≤ b - a := hp
  have hq' : 0 ≤ (q.2 : ℝ) - q.1 ∧ (q.2 : ℝ) - q.1 ≤ b - a := hq
  have hd : |dist p.1 q.1 - dist p.2 q.2| ≤ |((p.1 : ℝ) - q.1) - ((p.2 : ℝ) - q.2)| :=
    abs_abs_sub_abs_le_abs_sub ((p.1 : ℝ) - q.1) ((p.2 : ℝ) - q.2)
  have hbound : |((p.1 : ℝ) - q.1) - ((p.2 : ℝ) - q.2)| ≤ b - a :=
    abs_le.2 ⟨by linarith [hp'.1, hq'.2], by linarith [hp'.2, hq'.1]⟩
  exact hd.trans (hbound.trans_eq (by ring))

/-- Exact Gromov–Hausdorff distance between compact intervals $[0, a]$ and $[0, b]$ with
$a, b \ge 0$: $d_{\mathrm{GH}}([0, a], [0, b]) = |a - b| / 2$. -/
theorem ghDist_Icc_zero_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    [Nonempty (Icc (0 : ℝ) a)] [Nonempty (Icc (0 : ℝ) b)] :
    ghDist (Icc (0 : ℝ) a) (Icc (0 : ℝ) b) = |a - b| / 2 := by
  refine le_antisymm ?_ ?_
  · rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
      exact ghDist_Icc_zero_le_of_le ha hab
    · rw [ghDist, dist_comm, ← ghDist, abs_of_nonneg (sub_nonneg.2 hba)]
      exact ghDist_Icc_zero_le_of_le hb hba
  · have hlow := abs_diam_sub_le_two_mul_ghDist (X := Icc (0 : ℝ) a) (Y := Icc (0 : ℝ) b)
    rw [diam_univ_Icc_zero ha, diam_univ_Icc_zero hb] at hlow
    linarith

/-- Embeds a real number $x$ into `GHSpace` via the compact interval $[0, 2 \max\{x, 0\}]$. -/
noncomputable def intervalGH (x : ℝ) : GHSpace :=
  @toGHSpace (Icc (0 : ℝ) (2 * max x 0)) inferInstance inferInstance
    ⟨⟨0, le_rfl, mul_nonneg zero_le_two (le_max_right x 0)⟩⟩

/-- Definitional formula for `GromovHausdorff.intervalGH`. -/
lemma intervalGH_def (x : ℝ) [Nonempty (Icc (0 : ℝ) (2 * max x 0))] :
    intervalGH x = toGHSpace (Icc (0 : ℝ) (2 * max x 0)) := by
  rfl

/-- For nonnegative real numbers $x, y \ge 0$, `intervalGH` preserves distance:
$\mathrm{dist}(\mathrm{intervalGH}(x), \mathrm{intervalGH}(y)) = |x - y|$. -/
theorem dist_intervalGH_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (intervalGH x) (intervalGH y) = |x - y| := by
  have hx' : 0 ≤ 2 * max x 0 := by positivity
  have hy' : 0 ≤ 2 * max y 0 := by positivity
  let _ : Nonempty (Icc (0 : ℝ) (2 * max x 0)) := ⟨⟨0, le_rfl, hx'⟩⟩
  let _ : Nonempty (Icc (0 : ℝ) (2 * max y 0)) := ⟨⟨0, le_rfl, hy'⟩⟩
  rw [intervalGH_def, intervalGH_def, ← ghDist, ghDist_Icc_zero_eq hx' hy',
    max_eq_left hx, max_eq_left hy, ← mul_sub, abs_mul, abs_of_nonneg zero_le_two]
  ring

/-- Every bounded subset $A \subseteq \mathbb{R}$ admits an isometric embedding into
`GHSpace`. -/
theorem exists_isometry_to_ghSpace_of_isBounded_real {A : Set ℝ} (hA : Bornology.IsBounded A) :
    ∃ f : A → GHSpace, Isometry f := by
  obtain ⟨C, hC⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.1 hA
  refine ⟨fun x ↦ intervalGH (x.1 + C), Isometry.of_dist_eq fun x y ↦ ?_⟩
  have hx0 : 0 ≤ x.1 + C := by
    have hx := mem_closedBall_zero_iff.1 (hC x.2)
    linarith [(abs_le.1 hx).1]
  have hy0 : 0 ≤ y.1 + C := by
    have hy := mem_closedBall_zero_iff.1 (hC y.2)
    linarith [(abs_le.1 hy).1]
  rw [dist_intervalGH_eq hx0 hy0]
  change |(x.1 + C) - (y.1 + C)| = |(x.1 : ℝ) - y.1|
  ring_nf

end RealLineEmbedding

end Papers.arxiv_2502_19746

end
