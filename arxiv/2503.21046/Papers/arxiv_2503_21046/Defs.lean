module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fletcher Gates, Scott Rodney, "Geometric
   Structure in Weighted Alpert Wavelets", arXiv:2503.21046, https://arxiv.org/abs/2503.21046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Preliminaries: Dyadic Grids, Component Spaces, and Alpert Spaces (`arXiv:2503.21046`, Section 2)

This module formalizes the geometric and functional-analytic preliminaries of Section 2
("Preliminaries") of Fletcher Gates and Scott Rodney, *Geometric Structure in Weighted Alpert
Wavelets* (`arXiv:2503.21046`):

- Coordinate-parallel cubes $Q = \prod_{i=1}^n [a_i, b_i) \subseteq \mathbb{R}^n$ with side length
  $l(Q) = b_i - a_i > 0$ (`cube`, `IsCube`, `sideLength`).
- Dyadic grids $D$ on $\mathbb{R}^n$, children $C(Q)$ of cardinality $2^n$, parent $P(Q)$, and the
  standard dyadic grid instance (`IsDyadicGrid`, `children`, `parent`, `standardDyadicGrid`).
- Locally square-integrable functions $L^2_{\mathrm{loc}}(\mu)$, cube-supported $L^2_Q(\mu)$,
  component spaces $P_{Q,U}(\mu)$ (Definition 1), Alpert spaces $L^2_{Q,U,V}(\mu)$ (Definition 2),
  and their finite-dimensionality for finite generator sets $U$.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_21046

/-! ## Coordinate Cubes and Side Lengths -/

/-- A coordinate-parallel half-open cube $\prod_{i=1}^n [a_i, a_i + l) \subseteq \mathbb{R}^n$
with lower corner `a : Fin n → ℝ` and side length `l : ℝ`. -/
def cube {n : ℕ} (a : Fin n → ℝ) (l : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i => Set.Ico (a i) (a i + l)

theorem cube_def {n : ℕ} (a : Fin n → ℝ) (l : ℝ) :
    cube a l = Set.pi Set.univ fun i => Set.Ico (a i) (a i + l) := by rfl

@[simp]
theorem mem_cube_iff {n : ℕ} {a : Fin n → ℝ} {l : ℝ} {x : Fin n → ℝ} :
    x ∈ cube a l ↔ ∀ i : Fin n, a i ≤ x i ∧ x i < a i + l := by simp [cube]

/-- A subset $Q \subseteq \mathbb{R}^n$ is a cube if $Q = \prod_{i=1}^n [a_i, a_i + l)$ for some
corner $a \in \mathbb{R}^n$ and positive side length $l > 0$. -/
def IsCube {n : ℕ} (Q : Set (Fin n → ℝ)) : Prop :=
  ∃ (a : Fin n → ℝ) (l : ℝ), 0 < l ∧ Q = cube a l

theorem isCube_iff {n : ℕ} {Q : Set (Fin n → ℝ)} :
    IsCube Q ↔ ∃ (a : Fin n → ℝ) (l : ℝ), 0 < l ∧ Q = cube a l := by rfl

theorem isCube_cube {n : ℕ} (a : Fin n → ℝ) {l : ℝ} (hl : 0 < l) :
    IsCube (cube a l) := ⟨a, l, hl, rfl⟩

theorem mem_self_cube {n : ℕ} (a : Fin n → ℝ) {l : ℝ} (hl : 0 < l) :
    a ∈ cube a l :=
  mem_cube_iff.mpr fun i => ⟨le_rfl, lt_add_of_pos_right (a i) hl⟩

theorem IsCube.nonempty {n : ℕ} {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) : Q.Nonempty := by
  rcases hQ with ⟨a, l, hl, rfl⟩
  exact ⟨a, mem_self_cube a hl⟩

theorem measurableSet_cube {n : ℕ} (a : Fin n → ℝ) (l : ℝ) :
    MeasurableSet (cube a l) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem IsCube.measurableSet {n : ℕ} {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) :
    MeasurableSet Q := by
  rcases hQ with ⟨a, l, _, rfl⟩
  exact measurableSet_cube a l

theorem cube_subset_compact {n : ℕ} (a : Fin n → ℝ) (l : ℝ) :
    cube a l ⊆ Set.pi Set.univ fun i => Set.Icc (a i) (a i + l) :=
  fun _ hx i _ => ⟨((mem_cube_iff.mp hx) i).1, le_of_lt ((mem_cube_iff.mp hx) i).2⟩

theorem isCompact_closedCube {n : ℕ} (a : Fin n → ℝ) (l : ℝ) :
    IsCompact (Set.pi Set.univ fun i : Fin n => Set.Icc (a i) (a i + l)) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem measure_cube_lt_top {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ]
    (a : Fin n → ℝ) (l : ℝ) : μ (cube a l) < ⊤ :=
  (measure_mono (cube_subset_compact a l)).trans_lt (isCompact_closedCube a l).measure_lt_top

theorem IsCube.measure_lt_top {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ]
    {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) : μ Q < ⊤ := by
  rcases hQ with ⟨a, l, _, rfl⟩
  exact measure_cube_lt_top μ a l

theorem IsCube.measure_ne_top {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ]
    {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) : μ Q ≠ ⊤ :=
  (hQ.measure_lt_top μ).ne

theorem eval_image_cube {n : ℕ} (a : Fin n → ℝ) {l : ℝ} (hl : 0 < l) (i : Fin n) :
    (fun x : Fin n → ℝ => x i) '' cube a l = Set.Ico (a i) (a i + l) := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_cube_iff.mp hx) i
  · intro ht
    refine ⟨Function.update a i t, mem_cube_iff.mpr fun j => ?_, Function.update_self i t a⟩
    by_cases hji : j = i
    · subst hji; simpa using ht
    · rw [Function.update_of_ne hji]
      exact ⟨le_rfl, lt_add_of_pos_right (a j) hl⟩

theorem cube_origin_and_length_unique {n : ℕ} [NeZero n] {a₁ a₂ : Fin n → ℝ} {l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (h : cube a₁ l₁ = cube a₂ l₂) :
    a₁ = a₂ ∧ l₁ = l₂ := by
  have hIco : ∀ i : Fin n, Set.Ico (a₁ i) (a₁ i + l₁) = Set.Ico (a₂ i) (a₂ i + l₂) := fun i => by
    rw [← eval_image_cube a₁ hl₁ i, ← eval_image_cube a₂ hl₂ i, h]
  have ha : a₁ = a₂ := funext fun i => by
    have hi := congrArg sInf (hIco i)
    rwa [csInf_Ico (lt_add_of_pos_right (a₁ i) hl₁),
      csInf_Ico (lt_add_of_pos_right (a₂ i) hl₂)] at hi
  subst ha
  refine ⟨rfl, ?_⟩
  have h0 := congrArg sSup (hIco (0 : Fin n))
  rw [csSup_Ico (lt_add_of_pos_right (a₁ 0) hl₁),
    csSup_Ico (lt_add_of_pos_right (a₁ 0) hl₂)] at h0
  linarith

/-- The side length $l(Q)$ of a cube $Q \subseteq \mathbb{R}^n$ (defaulting to `0` if $Q$ is not
a cube). -/
noncomputable def sideLength {n : ℕ} (Q : Set (Fin n → ℝ)) : ℝ := by
  classical exact if h : IsCube Q then h.choose_spec.choose else 0

@[simp]
theorem sideLength_cube {n : ℕ} [NeZero n] (a : Fin n → ℝ) {l : ℝ} (hl : 0 < l) :
    sideLength (cube a l) = l := by
  classical
  have hQ : IsCube (cube a l) := isCube_cube a hl
  simp only [sideLength, hQ, ↓reduceDIte]
  exact (cube_origin_and_length_unique hQ.choose_spec.choose_spec.1 hl
    hQ.choose_spec.choose_spec.2.symm).2

theorem IsCube.sideLength_pos {n : ℕ} {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) :
    0 < sideLength Q := by
  classical
  simp only [sideLength, hQ, ↓reduceDIte]
  exact hQ.choose_spec.choose_spec.1

theorem IsCube.exists_eq_cube {n : ℕ} [NeZero n] {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) :
    ∃ a : Fin n → ℝ, Q = cube a (sideLength Q) := by
  rcases hQ with ⟨a, l, hl, rfl⟩
  exact ⟨a, by rw [sideLength_cube a hl]⟩

theorem volume_cube {n : ℕ} (a : Fin n → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    volume (cube a l) = ENNReal.ofReal (l ^ n) := by
  rw [cube, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow hl]

/-! ## Dyadic Grids, Children $C(Q)$, and Parent $P(Q)$ -/

/-- A dyadic grid $D$ on $\mathbb{R}^n$ (`main.tex` lines 116–121):
1. Every cube $Q \in D$ is a cube with $l(Q) = 2^m$ for some $m \in \mathbb{Z}$.
2. Every cube $Q \in D$ with $l(Q) = 2^m$ is contained in some $R \in D$ with $l(R) = 2^{m+1}$.
3. For every $m \in \mathbb{Z}$, the subset of all cubes in $D$ with length $2^m$ partitions
   $\mathbb{R}^n$. -/
structure IsDyadicGrid {n : ℕ} (D : Set (Set (Fin n → ℝ))) : Prop where
  isCube : ∀ Q ∈ D, IsCube Q
  exists_scale : ∀ Q ∈ D, ∃ m : ℤ, sideLength Q = (2 : ℝ) ^ m
  exists_parent : ∀ Q ∈ D, ∀ m : ℤ, sideLength Q = (2 : ℝ) ^ m →
    ∃ R ∈ D, Q ⊆ R ∧ sideLength R = (2 : ℝ) ^ (m + 1)
  iUnion_scale : ∀ m : ℤ, ⋃ Q ∈ {Q ∈ D | sideLength Q = (2 : ℝ) ^ m}, Q = Set.univ
  pairwiseDisjoint_scale : ∀ m : ℤ,
    {Q ∈ D | sideLength Q = (2 : ℝ) ^ m}.PairwiseDisjoint id

/-- The set of cubes in $D$ of scale $m \in \mathbb{Z}$ (side length $2^m$). -/
def dyadicLayer {n : ℕ} (D : Set (Set (Fin n → ℝ))) (m : ℤ) : Set (Set (Fin n → ℝ)) :=
  {Q ∈ D | sideLength Q = (2 : ℝ) ^ m}

@[simp]
theorem mem_dyadicLayer_iff {n : ℕ} {D : Set (Set (Fin n → ℝ))} {m : ℤ} {Q : Set (Fin n → ℝ)} :
    Q ∈ dyadicLayer D m ↔ Q ∈ D ∧ sideLength Q = (2 : ℝ) ^ m := by rfl

/-- The set of children $C(Q)$ of $Q$ in a dyadic grid $D$ (`main.tex` line 122):
all cubes $Q' \in D$ contained in $Q$ with side length $l(Q)/2 = 2^{m-1}$. -/
def children {n : ℕ} (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) :
    Set (Set (Fin n → ℝ)) :=
  {Q' ∈ D | Q' ⊆ Q ∧ sideLength Q' = sideLength Q / 2}

@[simp]
theorem mem_children_iff {n : ℕ} {D : Set (Set (Fin n → ℝ))} {Q Q' : Set (Fin n → ℝ)} :
    Q' ∈ children D Q ↔ Q' ∈ D ∧ Q' ⊆ Q ∧ sideLength Q' = sideLength Q / 2 := by rfl

/-- The parent $P(Q)$ of $Q$ in a dyadic grid $D$ (`main.tex` line 122): the unique cube in $D$
containing $Q$ with side length $2 l(Q) = 2^{m+1}$ (defaulting to $Q$ if none exists). -/
noncomputable def parent {n : ℕ} (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) := by
  classical
  exact if h : ∃ R ∈ D, Q ⊆ R ∧ sideLength R = 2 * sideLength Q then h.choose else Q

theorem IsDyadicGrid.exists_parent_mul {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    ∃ R ∈ D, Q ⊆ R ∧ sideLength R = 2 * sideLength Q := by
  rcases hD.exists_scale Q hQ with ⟨m, hm⟩
  rcases hD.exists_parent Q hQ m hm with ⟨R, hRD, hQR, hRlen⟩
  refine ⟨R, hRD, hQR, ?_⟩
  rw [hRlen, hm, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]

theorem IsDyadicGrid.parent_spec {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    parent D Q ∈ D ∧ Q ⊆ parent D Q ∧ sideLength (parent D Q) = 2 * sideLength Q := by
  classical
  have hex := hD.exists_parent_mul hQ
  simp only [parent, hex, ↓reduceDIte]
  exact hex.choose_spec

theorem IsDyadicGrid.parent_mem {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    parent D Q ∈ D := (hD.parent_spec hQ).1

theorem IsDyadicGrid.subset_parent {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    Q ⊆ parent D Q := (hD.parent_spec hQ).2.1

theorem IsDyadicGrid.sideLength_parent {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    sideLength (parent D Q) = 2 * sideLength Q := (hD.parent_spec hQ).2.2

theorem IsDyadicGrid.eq_of_mem_layer_of_not_disjoint {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {m : ℤ} {Q₁ Q₂ : Set (Fin n → ℝ)}
    (h₁ : Q₁ ∈ dyadicLayer D m) (h₂ : Q₂ ∈ dyadicLayer D m) (hnd : ¬Disjoint Q₁ Q₂) :
    Q₁ = Q₂ := by
  by_contra hne
  exact hnd (hD.pairwiseDisjoint_scale m h₁ h₂ hne)

theorem IsDyadicGrid.parent_unique {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q R : Set (Fin n → ℝ)} (hQ : Q ∈ D) (hR : R ∈ D)
    (hQR : Q ⊆ R) (hRlen : sideLength R = 2 * sideLength Q) :
    R = parent D Q := by
  rcases hD.exists_scale Q hQ with ⟨m, hm⟩
  have h1 : R ∈ dyadicLayer D (m + 1) :=
    ⟨hR, by rw [hRlen, hm, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]⟩
  have h2 : parent D Q ∈ dyadicLayer D (m + 1) :=
    ⟨hD.parent_mem hQ, by
      rw [hD.sideLength_parent hQ, hm, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]⟩
  apply hD.eq_of_mem_layer_of_not_disjoint h1 h2
  rw [Set.not_disjoint_iff]
  rcases (hD.isCube Q hQ).nonempty with ⟨x, hx⟩
  exact ⟨x, hQR hx, hD.subset_parent hQ hx⟩

theorem IsDyadicGrid.mem_children_iff_parent_eq {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q Q' : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    Q' ∈ children D Q ↔ Q' ∈ D ∧ parent D Q' = Q := by
  rw [mem_children_iff]
  constructor
  · rintro ⟨hQ'D, hsub, hlen⟩
    exact ⟨hQ'D, (hD.parent_unique hQ'D hQ hsub (by linarith)).symm⟩
  · rintro ⟨hQ'D, rfl⟩
    have hlen := hD.sideLength_parent hQ'D
    exact ⟨hQ'D, hD.subset_parent hQ'D, by linarith⟩

theorem IsDyadicGrid.children_subset_dyadicLayer {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (_hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} {m : ℤ}
    (_hQ : Q ∈ D) (hm : sideLength Q = (2 : ℝ) ^ m) :
    children D Q ⊆ dyadicLayer D (m - 1) := fun _ hQ' =>
  ⟨hQ'.1, by rw [hQ'.2.2, hm, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]⟩

theorem IsDyadicGrid.pairwiseDisjoint_children {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    (children D Q).PairwiseDisjoint id := by
  rcases hD.exists_scale Q hQ with ⟨m, hm⟩
  exact (hD.pairwiseDisjoint_scale (m - 1)).subset (hD.children_subset_dyadicLayer hQ hm)

theorem IsDyadicGrid.biUnion_children {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    ⋃ Q' ∈ children D Q, Q' = Q := by
  apply Subset.antisymm (iUnion₂_subset fun _ hQ' => hQ'.2.1)
  intro x hx
  rcases hD.exists_scale Q hQ with ⟨m, hm⟩
  have huniv : ⋃ Q' ∈ dyadicLayer D (m - 1), Q' = Set.univ := hD.iUnion_scale (m - 1)
  have hxU : x ∈ ⋃ Q' ∈ dyadicLayer D (m - 1), Q' := by rw [huniv]; trivial
  rcases mem_iUnion₂.mp hxU with ⟨Q', hQ'layer, hxQ'⟩
  refine mem_iUnion₂.mpr ⟨Q', (hD.mem_children_iff_parent_eq hQ).mpr ⟨hQ'layer.1, ?_⟩, hxQ'⟩
  have hP : parent D Q' ∈ dyadicLayer D m := ⟨hD.parent_mem hQ'layer.1, by
    rw [hD.sideLength_parent hQ'layer.1, hQ'layer.2, mul_comm,
      ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]⟩
  exact hD.eq_of_mem_layer_of_not_disjoint hP ⟨hQ, hm⟩
    (Set.not_disjoint_iff.mpr ⟨x, hD.subset_parent hQ'layer.1 hxQ', hx⟩)

/-- The standard dyadic grid on $\mathbb{R}^n$ formed by `TauCeti.dyadicCube m k`
for $m \in \mathbb{Z}$ and $k : \mathrm{Fin}\ n \to \mathbb{Z}$. -/
def standardDyadicGrid (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  {Q | ∃ (m : ℤ) (k : Fin n → ℤ), Q = TauCeti.dyadicCube m k}

@[simp]
theorem mem_standardDyadicGrid_iff {n : ℕ} {Q : Set (Fin n → ℝ)} :
    Q ∈ standardDyadicGrid n ↔ ∃ (m : ℤ) (k : Fin n → ℤ), Q = TauCeti.dyadicCube m k := by rfl

theorem dyadicCube_eq_cube {n : ℕ} (m : ℤ) (k : Fin n → ℤ) :
    TauCeti.dyadicCube m k =
      cube (fun i => (k i : ℝ) * (2 : ℝ) ^ m) ((2 : ℝ) ^ m) := by
  rw [TauCeti.dyadicCube_eq_pi, cube]; congr 1; ext i; ring_nf

theorem isDyadicGrid_standardDyadicGrid (n : ℕ) [NeZero n] :
    IsDyadicGrid (standardDyadicGrid n) where
  isCube := by
    rintro Q ⟨m, k, rfl⟩
    rw [dyadicCube_eq_cube]
    exact isCube_cube _ (by positivity)
  exists_scale := by
    rintro Q ⟨m, k, rfl⟩
    refine ⟨m, ?_⟩
    rw [dyadicCube_eq_cube, sideLength_cube _ (by positivity)]
  exists_parent := by
    rintro Q ⟨m, k, rfl⟩ m' hm'
    rw [dyadicCube_eq_cube, sideLength_cube _ (by positivity)] at hm'
    have hm : m = m' :=
      (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hm'
    subst hm
    rcases TauCeti.dyadicCube_nonempty m k with ⟨x, hx⟩
    refine ⟨TauCeti.dyadicCube (m + 1) (TauCeti.dyadicIndex (m + 1) x),
      ⟨m + 1, TauCeti.dyadicIndex (m + 1) x, rfl⟩,
      TauCeti.dyadicCube_subset_dyadicCube (by omega) hx, ?_⟩
    rw [dyadicCube_eq_cube, sideLength_cube _ (by positivity)]
  iUnion_scale := by
    intro m
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨TauCeti.dyadicCube m (TauCeti.dyadicIndex m x), ?_,
      TauCeti.mem_dyadicCube_dyadicIndex m x⟩
    refine ⟨⟨m, TauCeti.dyadicIndex m x, rfl⟩, ?_⟩
    rw [dyadicCube_eq_cube, sideLength_cube _ (by positivity)]
  pairwiseDisjoint_scale := by
    rintro m Q₁ ⟨⟨m₁, k₁, rfl⟩, hlen₁⟩ Q₂ ⟨⟨m₂, k₂, rfl⟩, hlen₂⟩ hne
    rw [dyadicCube_eq_cube, sideLength_cube _ (by positivity)] at hlen₁ hlen₂
    have hm₁ : m₁ = m :=
      (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hlen₁
    have hm₂ : m₂ = m :=
      (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hlen₂
    subst hm₁ hm₂
    rw [Function.onFun, id, id, TauCeti.disjoint_dyadicCube]
    intro hk
    exact hne (hk ▸ rfl)

/-! ## Function Spaces: $L^2_{\mathrm{loc}}(\mu)$, $L^2_Q(\mu)$, Component & Alpert Spaces -/

/-- A function $f : \mathbb{R}^n \to \mathbb{R}$ is locally square-integrable with respect to
$\mu$ ($f \in L^2_{\mathrm{loc}}(\mu)$) if its restriction to every compact subset
$K \subseteq \mathbb{R}^n$ belongs to $L^2(\mu)$. -/
def MemL2Loc {n : ℕ} (μ : Measure (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ K : Set (Fin n → ℝ), IsCompact K → MemLp (K.indicator f) 2 μ

/-- The set $L^2_{\mathrm{loc}}(\mu)$ of locally square-integrable functions on $\mathbb{R}^n$. -/
def l2Loc {n : ℕ} (μ : Measure (Fin n → ℝ)) : Set ((Fin n → ℝ) → ℝ) :=
  {f | MemL2Loc μ f}

@[simp]
theorem mem_l2Loc_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} :
    f ∈ l2Loc μ ↔ MemL2Loc μ f := by
  rfl

theorem MemL2Loc.memLp_indicator_of_subset_compact {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : MemL2Loc μ f) {S K : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) (hK : IsCompact K) (hSK : S ⊆ K) :
    MemLp (S.indicator f) 2 μ := by
  have hKLP : MemLp (K.indicator f) 2 μ := hf K hK
  have eq_ind : S.indicator f = S.indicator (K.indicator f) := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx, hSK hx]
    · simp [hx]
  rw [eq_ind, memLp_indicator_iff_restrict hS.nullMeasurableSet]
  exact hKLP.restrict S

theorem MemL2Loc.memLp_indicator_cube {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : MemL2Loc μ f) {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) :
    MemLp (Q.indicator f) 2 μ := by
  rcases hQ with ⟨a, l, _, rfl⟩
  exact hf.memLp_indicator_of_subset_compact (measurableSet_cube a l)
    (isCompact_closedCube a l) (cube_subset_compact a l)

theorem memL2Loc_of_continuous {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ]
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) : MemL2Loc μ f := fun K hK => by
  rcases hK.exists_bound_of_continuousOn hf.continuousOn with ⟨M, hM⟩
  exact TauCeti.memLp_indicator_of_continuousOn_of_norm_le hK.measurableSet hK.measure_lt_top.ne
    hf.continuousOn hM

theorem memL2Loc_const {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ] (c : ℝ) :
    MemL2Loc μ (fun _ => c) := memL2Loc_of_continuous μ continuous_const

theorem memL2Loc_one {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ] :
    MemL2Loc μ (1 : (Fin n → ℝ) → ℝ) := memL2Loc_of_continuous μ continuous_const

theorem coeFn_memL2Loc {n : ℕ} {μ : Measure (Fin n → ℝ)} (f : Lp ℝ 2 μ) :
    MemL2Loc μ f :=
  fun _ hK => (Lp.memLp f).indicator hK.measurableSet.nullMeasurableSet

/-- Projection of the indicator $\mathbf{1}_S f$ into $L^2(\mu) = \mathrm{Lp}\ \mathbb{R}\ 2\ \mu$,
returning `0` if $\mathbf{1}_S f \notin L^2(\mu)$. -/
noncomputable def restrictToLp {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) : Lp ℝ 2 μ := by
  classical exact if h : MemLp (S.indicator f) 2 μ then h.toLp (S.indicator f) else 0

@[simp]
theorem restrictToLp_of_memLp {n : ℕ} {μ : Measure (Fin n → ℝ)} {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp (S.indicator f) 2 μ) :
    restrictToLp μ S f = hf.toLp (S.indicator f) := by
  classical simp [restrictToLp, hf]

theorem coeFn_restrictToLp {n : ℕ} {μ : Measure (Fin n → ℝ)} {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp (S.indicator f) 2 μ) :
    ⇑(restrictToLp μ S f) =ᵐ[μ] S.indicator f := by
  rw [restrictToLp_of_memLp hf]; exact hf.coeFn_toLp

theorem inner_restrictToLp {n : ℕ} {μ : Measure (Fin n → ℝ)} (g : Lp ℝ 2 μ)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) {f : (Fin n → ℝ) → ℝ}
    (hf : MemLp (S.indicator f) 2 μ) :
    inner ℝ g (restrictToLp μ S f) = ∫ x in S, g x * f x ∂μ := by
  rw [restrictToLp_of_memLp hf, L2.inner_toLp g hf, ← integral_indicator hS]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  by_cases hx : x ∈ S <;> simp [hx, mul_comm]

/-- The subspace $L^2_Q(\mu) \subseteq L^2(\mu)$ of functions supported on $Q$
(`main.tex` line 124). -/
noncomputable def L2Cube {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ)) :
    Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {f : Lp ℝ 2 μ | ∀ᵐ x ∂μ, x ∉ Q → f x = 0}
  add_mem' {f g} hf hg := by
    change ∀ᵐ x ∂μ, x ∉ Q → (f + g) x = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd hfx hgx hxQ
    rw [hadd, Pi.add_apply, hfx hxQ, hgx hxQ, add_zero]
  zero_mem' := by
    change ∀ᵐ x ∂μ, x ∉ Q → (0 : Lp ℝ 2 μ) x = 0
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x h0 _
    exact h0
  smul_mem' c {f} hf := by
    change ∀ᵐ x ∂μ, x ∉ Q → (c • f) x = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with x hsmul hfx hxQ
    rw [hsmul, Pi.smul_apply, hfx hxQ, smul_zero]

@[simp]
theorem mem_L2Cube_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} {Q : Set (Fin n → ℝ)} {f : Lp ℝ 2 μ} :
    f ∈ L2Cube μ Q ↔ ∀ᵐ x ∂μ, x ∉ Q → f x = 0 := by rfl

/-- Definition 1 (Component Space, `main.tex` lines 126–128 and 315–317):
For a set $Q$ (either a dyadic cube $Q \in D$ or a dyadic top $T \in \tau(D)$) and a set of
functions $U$, the component space $P_{Q,U}(\mu) \subseteq L^2(\mu)$ is the subspace of $L^2(\mu)$
consisting of all square-integrable restrictions $\mathbf{1}_Q p$ of functions
$p \in \mathrm{Span}_{\mathbb{R}}(U)$. -/
noncomputable def componentSpace {n : ℕ} (μ : Measure (Fin n → ℝ)) (Q : Set (Fin n → ℝ))
    (U : Set ((Fin n → ℝ) → ℝ)) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {g : Lp ℝ 2 μ | ∃ p ∈ Submodule.span ℝ U,
    ∃ hp : MemLp (Q.indicator p) 2 μ, g = hp.toLp (Q.indicator p)}
  add_mem' := by
    rintro _ _ ⟨p₁, hp₁, hL₁, rfl⟩ ⟨p₂, hp₂, hL₂, rfl⟩
    have h_ind : Q.indicator (p₁ + p₂) = Q.indicator p₁ + Q.indicator p₂ :=
      Set.indicator_add Q p₁ p₂
    have hL : MemLp (Q.indicator (p₁ + p₂)) 2 μ := h_ind ▸ hL₁.add hL₂
    refine ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, hL, ?_⟩
    rw [← MemLp.toLp_add hL₁ hL₂]
    exact (MemLp.toLp_congr hL (hL₁.add hL₂) (Filter.EventuallyEq.of_eq h_ind)).symm
  zero_mem' := by
    have h_ind : Q.indicator (0 : (Fin n → ℝ) → ℝ) = (0 : (Fin n → ℝ) → ℝ) :=
      Set.indicator_zero' ℝ
    have hL : MemLp (Q.indicator (0 : (Fin n → ℝ) → ℝ)) 2 μ := by rw [h_ind]; exact MemLp.zero
    refine ⟨0, Submodule.zero_mem _, hL, ?_⟩
    ext1
    filter_upwards [Lp.coeFn_zero ℝ 2 μ, hL.coeFn_toLp] with x hx0 hxt
    rw [hx0, hxt, h_ind, Pi.zero_apply]
  smul_mem' := by
    rintro c _ ⟨p, hp, hLp, rfl⟩
    have h_ind : Q.indicator (c • p) = c • Q.indicator p := Set.indicator_const_smul Q c p
    have hL : MemLp (Q.indicator (c • p)) 2 μ := h_ind ▸ hLp.const_smul c
    refine ⟨c • p, Submodule.smul_mem _ c hp, hL, ?_⟩
    rw [← MemLp.toLp_const_smul c hLp]
    exact (MemLp.toLp_congr hL (hLp.const_smul c) (Filter.EventuallyEq.of_eq h_ind)).symm

theorem mem_componentSpace_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} {Q : Set (Fin n → ℝ)}
    {U : Set ((Fin n → ℝ) → ℝ)} {g : Lp ℝ 2 μ} :
    g ∈ componentSpace μ Q U ↔ ∃ p ∈ Submodule.span ℝ U,
      ∃ hp : MemLp (Q.indicator p) 2 μ, g = hp.toLp (Q.indicator p) := by rfl

theorem restrictToLp_mem_componentSpace {n : ℕ} {μ : Measure (Fin n → ℝ)} {Q : Set (Fin n → ℝ)}
    {U : Set ((Fin n → ℝ) → ℝ)} {p : (Fin n → ℝ) → ℝ} (hp : p ∈ U) :
    restrictToLp μ Q p ∈ componentSpace μ Q U := by
  classical
  by_cases hL : MemLp (Q.indicator p) 2 μ
  · rw [restrictToLp_of_memLp hL]
    exact ⟨p, Submodule.subset_span hp, hL, rfl⟩
  · have h0 : restrictToLp μ Q p = 0 := by simp [restrictToLp, hL]
    rw [h0]
    exact (componentSpace μ Q U).zero_mem

theorem memLp_indicator_of_mem_span {n : ℕ} {μ : Measure (Fin n → ℝ)} {Q : Set (Fin n → ℝ)}
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : ∀ p ∈ U, MemLp (Q.indicator p) 2 μ)
    {p : (Fin n → ℝ) → ℝ} (hp : p ∈ Submodule.span ℝ U) :
    MemLp (Q.indicator p) 2 μ := by
  induction hp using Submodule.span_induction with
  | mem u hu => exact hU u hu
  | zero =>
    rw [Set.indicator_zero' ℝ]
    exact MemLp.zero
  | add a b _ _ ha hb =>
    exact (Set.indicator_add Q a b) ▸ (ha.add hb)
  | smul c a _ ha =>
    exact (Set.indicator_const_smul Q c a) ▸ (ha.const_smul c)

theorem componentSpace_eq_span_image {n : ℕ} {μ : Measure (Fin n → ℝ)} {Q : Set (Fin n → ℝ)}
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : ∀ p ∈ U, MemLp (Q.indicator p) 2 μ) :
    componentSpace μ Q U = Submodule.span ℝ (restrictToLp μ Q '' U) := by
  apply le_antisymm
  · rintro g ⟨p, hp, hLp, rfl⟩
    induction hp using Submodule.span_induction with
    | mem u hu =>
      have h1 : hLp.toLp (Q.indicator u) = restrictToLp μ Q u :=
        (restrictToLp_of_memLp hLp).symm
      rw [h1]
      exact Submodule.subset_span ⟨u, hu, rfl⟩
    | zero =>
      have h0 : hLp.toLp (Q.indicator (0 : (Fin n → ℝ) → ℝ)) = 0 := by
        ext1
        filter_upwards [hLp.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with x hx1 hx2
        rw [hx1, hx2, Set.indicator_zero' ℝ, Pi.zero_apply]
      rw [h0]
      exact Submodule.zero_mem _
    | add x y hxMem hyMem ihx ihy =>
      have hLx := memLp_indicator_of_mem_span hU hxMem
      have hLy := memLp_indicator_of_mem_span hU hyMem
      have h_eq : hLp.toLp (Q.indicator (x + y)) =
          hLx.toLp (Q.indicator x) + hLy.toLp (Q.indicator y) := by
        rw [← MemLp.toLp_add hLx hLy]
        exact MemLp.toLp_congr hLp (hLx.add hLy)
          (Filter.EventuallyEq.of_eq (Set.indicator_add Q x y))
      rw [h_eq]
      exact Submodule.add_mem _ (ihx hLx) (ihy hLy)
    | smul c x hxMem ihx =>
      have hLx := memLp_indicator_of_mem_span hU hxMem
      have h_eq : hLp.toLp (Q.indicator (c • x)) = c • hLx.toLp (Q.indicator x) := by
        rw [← MemLp.toLp_const_smul c hLx]
        exact MemLp.toLp_congr hLp (hLx.const_smul c)
          (Filter.EventuallyEq.of_eq (Set.indicator_const_smul Q c x))
      rw [h_eq]
      exact Submodule.smul_mem _ c (ihx hLx)
  · rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    exact restrictToLp_mem_componentSpace hp

theorem componentSpace_mono {n : ℕ} {μ : Measure (Fin n → ℝ)} {Q : Set (Fin n → ℝ)}
    {U V : Set ((Fin n → ℝ) → ℝ)} (hUV : U ⊆ V) :
    componentSpace μ Q U ≤ componentSpace μ Q V := by
  rintro g ⟨p, hp, hLp, rfl⟩
  exact ⟨p, Submodule.span_mono hUV hp, hLp, rfl⟩

theorem componentSpace_le_L2Cube {n : ℕ} {μ : Measure (Fin n → ℝ)} {Q : Set (Fin n → ℝ)}
    {U : Set ((Fin n → ℝ) → ℝ)} :
    componentSpace μ Q U ≤ L2Cube μ Q := by
  rintro g ⟨p, _, hLp, rfl⟩
  rw [mem_L2Cube_iff]
  filter_upwards [hLp.coeFn_toLp] with x hx hxQ
  rw [hx, Set.indicator_of_notMem hxQ]

/-- The ambient multi-child component space $L^2_{Q,U,\varnothing}(\mu) =
\bigoplus_{Q' \in C(Q)} P_{Q',U}(\mu)$ on a cube $Q \in D$. -/
noncomputable def alpertAmbientSpace {n : ℕ} (μ : Measure (Fin n → ℝ))
    (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) (U : Set ((Fin n → ℝ) → ℝ)) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  ⨆ Q' ∈ children D Q, componentSpace μ Q' U

/-- Unfolding equation for $L^2_{Q,U,\varnothing}(\mu) = \bigoplus_{Q' \in C(Q)} P_{Q',U}(\mu)$. -/
theorem alpertAmbientSpace_def {n : ℕ} (μ : Measure (Fin n → ℝ))
    (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) (U : Set ((Fin n → ℝ) → ℝ)) :
    alpertAmbientSpace μ D Q U = ⨆ Q' ∈ children D Q, componentSpace μ Q' U := by rfl

/-- Definition 2 (Alpert Space, `main.tex` lines 130–134):
The Alpert space $L^2_{Q,U,V}(\mu)$ is the subspace of $L^2_{Q,U,\varnothing}(\mu)$ consisting of
functions orthogonal on $Q$ to every function $q \in V$:
$\int_Q f(x) q(x)\,d\mu(x) = 0$ for all $q \in V$. -/
noncomputable def alpertSpace {n : ℕ} (μ : Measure (Fin n → ℝ))
    (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) (U V : Set ((Fin n → ℝ) → ℝ)) :
    Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {f ∈ alpertAmbientSpace μ D Q U | ∀ q ∈ V, inner ℝ f (restrictToLp μ Q q) = 0}
  add_mem' := by
    rintro f g ⟨hf, hfo⟩ ⟨hg, hgo⟩
    refine ⟨Submodule.add_mem _ hf hg, fun q hq => ?_⟩
    rw [inner_add_left, hfo q hq, hgo q hq, add_zero]
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => inner_zero_left _⟩
  smul_mem' := by
    rintro c f ⟨hf, hfo⟩
    refine ⟨Submodule.smul_mem _ c hf, fun q hq => ?_⟩
    rw [inner_smul_left, hfo q hq, MulZeroClass.mul_zero]

@[simp]
theorem mem_alpertSpace_iff_inner {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} {U V : Set ((Fin n → ℝ) → ℝ)}
    {f : Lp ℝ 2 μ} :
    f ∈ alpertSpace μ D Q U V ↔
      f ∈ alpertAmbientSpace μ D Q U ∧ ∀ q ∈ V, inner ℝ f (restrictToLp μ Q q) = 0 := by
  rfl

theorem mem_alpertSpace_iff {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} (hQ : IsCube Q)
    {U V : Set ((Fin n → ℝ) → ℝ)} (hV : V ⊆ l2Loc μ) {f : Lp ℝ 2 μ} :
    f ∈ alpertSpace μ D Q U V ↔
      f ∈ alpertAmbientSpace μ D Q U ∧ ∀ q ∈ V, ∫ x in Q, f x * q x ∂μ = 0 := by
  rw [mem_alpertSpace_iff_inner]
  refine and_congr_right fun _ => forall₂_congr fun q hq => ?_
  rw [inner_restrictToLp f hQ.measurableSet ((hV hq).memLp_indicator_cube hQ)]

@[simp]
theorem alpertSpace_empty {n : ℕ} (μ : Measure (Fin n → ℝ))
    (D : Set (Set (Fin n → ℝ))) (Q : Set (Fin n → ℝ)) (U : Set ((Fin n → ℝ) → ℝ)) :
    alpertSpace μ D Q U ∅ = alpertAmbientSpace μ D Q U := by
  ext f
  simp

theorem alpertSpace_eq_inf_orthogonal {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {D : Set (Set (Fin n → ℝ))} {Q : Set (Fin n → ℝ)} (hQ : IsCube Q)
    {U V : Set ((Fin n → ℝ) → ℝ)} (hV : V ⊆ l2Loc μ) :
    alpertSpace μ D Q U V = alpertAmbientSpace μ D Q U ⊓ (componentSpace μ Q V)ᗮ := by
  have hVlp : ∀ q ∈ V, MemLp (Q.indicator q) 2 μ :=
    fun q hq => (hV hq).memLp_indicator_cube hQ
  ext f
  rw [Submodule.mem_inf, mem_alpertSpace_iff_inner, componentSpace_eq_span_image hVlp]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hf g hg
    induction hg using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨q, hq, rfl⟩
      rw [real_inner_comm]
      exact hf q hq
    | zero => exact inner_zero_left f
    | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul c x _ ihx => rw [inner_smul_left, ihx, MulZeroClass.mul_zero]
  · intro hf q hq
    rw [real_inner_comm]
    exact hf (restrictToLp μ Q q) (Submodule.subset_span ⟨q, hq, rfl⟩)

/-! ## Finiteness of Children and Finite-Dimensionality of Component and Alpert Spaces -/

theorem IsCube.volume_eq {n : ℕ} {Q : Set (Fin n → ℝ)} (hQ : IsCube Q) :
    volume Q = ENNReal.ofReal (sideLength Q ^ n) := by
  rcases hQ with ⟨a, l, hl, rfl⟩
  by_cases hn : n = 0
  · subst hn
    rw [volume_cube a (le_of_lt hl), pow_zero, pow_zero]
  · have : NeZero n := ⟨hn⟩
    rw [sideLength_cube a hl, volume_cube a (le_of_lt hl)]

theorem IsDyadicGrid.finite_children {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    (children D Q).Finite := by
  have hQcube : IsCube Q := hD.isCube Q hQ
  have hl : 0 < sideLength Q := hQcube.sideLength_pos
  have hvpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((sideLength Q / 2) ^ n) :=
    ENNReal.ofReal_pos.mpr (pow_pos (half_pos hl) n)
  have hvtop : ENNReal.ofReal ((sideLength Q / 2) ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcard : ∀ s : Finset (Set (Fin n → ℝ)),
      ↑s ⊆ children D Q → s.card ≤ 2 ^ n := by
    intro s hs
    have hdisj : (s : Set (Set (Fin n → ℝ))).PairwiseDisjoint id :=
      (hD.pairwiseDisjoint_children hQ).subset hs
    have hmeas : ∀ Q' ∈ s, MeasurableSet Q' :=
      fun Q' hQ' => (hD.isCube Q' (hs hQ').1).measurableSet
    have hsub : ⋃ Q' ∈ s, Q' ⊆ Q := iUnion₂_subset fun Q' hQ' => (hs hQ').2.1
    have hvol_le : ∑ Q' ∈ s, volume Q' ≤ volume Q := by
      have hsum : volume (⋃ Q' ∈ s, Q') = ∑ Q' ∈ s, volume Q' :=
        measure_biUnion_finset hdisj hmeas
      rw [← hsum]
      exact measure_mono hsub
    have hvol_child : ∀ Q' ∈ s, volume Q' = ENNReal.ofReal ((sideLength Q / 2) ^ n) :=
      fun Q' hQ' => by rw [(hD.isCube Q' (hs hQ').1).volume_eq, (hs hQ').2.2]
    rw [Finset.sum_congr rfl hvol_child, Finset.sum_const, nsmul_eq_mul,
      hQcube.volume_eq] at hvol_le
    have hpow : sideLength Q ^ n = (2 : ℝ) ^ n * (sideLength Q / 2) ^ n := by
      rw [← mul_pow, mul_div_cancel₀ _ (by norm_num)]
    have h2 : (2 : ℝ≥0∞) ^ n = ((2 ^ n : ℕ) : ℝ≥0∞) := by norm_cast
    rw [hpow, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, h2] at hvol_le
    exact Nat.cast_le.mp ((ENNReal.mul_le_mul_iff_left hvpos.ne' hvtop).mp hvol_le)
  by_contra hinf
  rcases Set.Infinite.exists_subset_card_eq hinf (2 ^ n + 1) with ⟨s, hs, hscard⟩
  have hle := hcard s hs
  omega

theorem IsDyadicGrid.ncard_children {n : ℕ} {D : Set (Set (Fin n → ℝ))}
    (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    (children D Q).ncard = 2 ^ n := by
  have hfin := hD.finite_children hQ
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hQcube : IsCube Q := hD.isCube Q hQ
  have hl : 0 < sideLength Q := hQcube.sideLength_pos
  have hvpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((sideLength Q / 2) ^ n) :=
    ENNReal.ofReal_pos.mpr (pow_pos (half_pos hl) n)
  have hvtop : ENNReal.ofReal ((sideLength Q / 2) ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdisj : (hfin.toFinset : Set (Set (Fin n → ℝ))).PairwiseDisjoint id := by
    rw [Set.Finite.coe_toFinset]
    exact hD.pairwiseDisjoint_children hQ
  have hmeas : ∀ Q' ∈ hfin.toFinset, MeasurableSet Q' :=
    fun Q' hQ' => (hD.isCube Q' ((hfin.mem_toFinset.mp hQ').1)).measurableSet
  have hvol_eq : ∑ Q' ∈ hfin.toFinset, volume Q' = volume Q := by
    have hsum : volume (⋃ Q' ∈ hfin.toFinset, Q') = ∑ Q' ∈ hfin.toFinset, volume Q' :=
      measure_biUnion_finset hdisj hmeas
    rw [← hsum]
    congr 1
    simpa using hD.biUnion_children hQ
  have hvol_child : ∀ Q' ∈ hfin.toFinset,
      volume Q' = ENNReal.ofReal ((sideLength Q / 2) ^ n) := by
    intro Q' hQ'
    have hQ'c := hfin.mem_toFinset.mp hQ'
    rw [(hD.isCube Q' hQ'c.1).volume_eq, hQ'c.2.2]
  rw [Finset.sum_congr rfl hvol_child, Finset.sum_const, nsmul_eq_mul,
    hQcube.volume_eq] at hvol_eq
  have hpow : sideLength Q ^ n = (2 : ℝ) ^ n * (sideLength Q / 2) ^ n := by
    rw [← mul_pow, mul_div_cancel₀ _ (by norm_num)]
  have h2 : (2 : ℝ≥0∞) ^ n = ((2 ^ n : ℕ) : ℝ≥0∞) := by norm_cast
  rw [hpow, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, h2] at hvol_eq
  exact Nat.cast_injective ((ENNReal.mul_left_inj hvpos.ne' hvtop).mp hvol_eq)

/-- Subspace of $\mathrm{Span}_{\mathbb{R}}(U)$ consisting of functions whose restriction to $S$
belongs to $L^2(\mu)$. -/
private noncomputable def sqIntegrableSpanSubmodule {n : ℕ} (μ : Measure (Fin n → ℝ))
    (S : Set (Fin n → ℝ)) (U : Set ((Fin n → ℝ) → ℝ)) :
    Submodule ℝ (Submodule.span ℝ U) where
  carrier := {p : Submodule.span ℝ U | MemLp (S.indicator p.1) 2 μ}
  add_mem' {p q} hp hq := by
    change MemLp (S.indicator (p.1 + q.1)) 2 μ
    have h : S.indicator (p.1 + q.1) = S.indicator p.1 + S.indicator q.1 :=
      Set.indicator_add S p.1 q.1
    exact h ▸ (hp.add hq)
  zero_mem' := by
    change MemLp (S.indicator (0 : (Fin n → ℝ) → ℝ)) 2 μ
    rw [Set.indicator_zero' ℝ]
    exact MemLp.zero
  smul_mem' c {p} hp := by
    change MemLp (S.indicator (c • p.1)) 2 μ
    have h : S.indicator (c • p.1) = c • S.indicator p.1 := Set.indicator_const_smul S c p.1
    exact h ▸ (hp.const_smul c)

private noncomputable def sqIntegrableSpanToLp {n : ℕ} (μ : Measure (Fin n → ℝ))
    (S : Set (Fin n → ℝ)) (U : Set ((Fin n → ℝ) → ℝ)) :
    sqIntegrableSpanSubmodule μ S U →ₗ[ℝ] Lp ℝ 2 μ where
  toFun p := p.2.toLp (S.indicator p.1.1)
  map_add' p q := by
    dsimp
    rw [← MemLp.toLp_add p.2 q.2]
    exact MemLp.toLp_congr _ (p.2.add q.2)
      (Filter.EventuallyEq.of_eq (Set.indicator_add S p.1.1 q.1.1))
  map_smul' c p := by
    dsimp
    rw [← MemLp.toLp_const_smul c p.2]
    exact MemLp.toLp_congr _ (p.2.const_smul c)
      (Filter.EventuallyEq.of_eq (Set.indicator_const_smul S c p.1.1))

theorem finiteDimensional_componentSpace {n : ℕ} (μ : Measure (Fin n → ℝ))
    (S : Set (Fin n → ℝ)) {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) :
    FiniteDimensional ℝ (componentSpace μ S U) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ U) :=
    FiniteDimensional.span_of_finite ℝ hU
  have hrange : LinearMap.range (sqIntegrableSpanToLp μ S U) = componentSpace μ S U := by
    ext g
    simp only [LinearMap.mem_range, mem_componentSpace_iff]
    constructor
    · rintro ⟨⟨⟨p, hp⟩, hLp⟩, rfl⟩
      exact ⟨p, hp, hLp, rfl⟩
    · rintro ⟨p, hp, hLp, rfl⟩
      exact ⟨⟨⟨p, hp⟩, hLp⟩, rfl⟩
  rw [← hrange]
  infer_instance

theorem finiteDimensional_alpertAmbientSpace {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) :
    FiniteDimensional ℝ (alpertAmbientSpace μ D Q U) := by
  classical
  have hfin := hD.finite_children hQ
  have heq : alpertAmbientSpace μ D Q U =
      hfin.toFinset.sup (fun Q' => componentSpace μ Q' U) := by
    simp [alpertAmbientSpace, Finset.sup_eq_iSup]
  rw [heq]
  have hcomp : ∀ Q' : Set (Fin n → ℝ), FiniteDimensional ℝ (componentSpace μ Q' U) :=
    fun Q' => finiteDimensional_componentSpace μ Q' hU
  induction hfin.toFinset using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    infer_instance
  | @insert a s _ ih =>
    rw [Finset.sup_insert]
    have : FiniteDimensional ℝ (componentSpace μ a U) := hcomp a
    exact Submodule.finiteDimensional_sup (componentSpace μ a U) _

theorem finiteDimensional_alpertSpace {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    {U : Set ((Fin n → ℝ) → ℝ)} (hU : U.Finite) (V : Set ((Fin n → ℝ) → ℝ)) :
    FiniteDimensional ℝ (alpertSpace μ D Q U V) := by
  have : FiniteDimensional ℝ (alpertAmbientSpace μ D Q U) :=
    finiteDimensional_alpertAmbientSpace μ hD hQ hU
  have hle : alpertSpace μ D Q U V ≤ alpertAmbientSpace μ D Q U := fun _ hf => hf.1
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end Papers.arxiv_2503_21046
