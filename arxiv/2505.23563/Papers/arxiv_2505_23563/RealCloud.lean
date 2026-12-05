module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Nesterov, "On the Gromov-Hausdorff
   distance between the cloud of bounded metric spaces and a cloud with nontrivial stabilizer",
   arXiv:2505.23563, https://arxiv.org/abs/2505.23563v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.HausdorffGeodesic

/-!
# Cloud of the Real Line and the Non-Ultrametric Inequality

This module formalizes Section 5 of B. A. Nesterov's paper under standard Lean axioms:
the complementary-interval lower bound for subsets of $\mathbb{R}$, the construction of
$\widetilde{\mathbb{R}} = (\mathbb{R} \times \{0\}) \cup \{(0, 1)\} \subseteq
\mathbb{R}^2_{\ell^1}$,
the distance bounds relating $\mathbb{Z}$, $\widetilde{\mathbb{R}}$, and $\mathbb{R}$, and the
consequent failure of the basepoint ultrametric inequality in the real-line cloud $[\mathbb{R}]$.

## Main declarations

- `Papers.arxiv_2505_23563.correspondenceEGHDist_real_subtype_ge_of_Ioo_subset_compl`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_real_subtype_ge_of_ordConnected_ediam`,
  `Papers.arxiv_2505_23563.lemmaDiamDist`: lower bound $|\mathbb{R}, X| \ge d$ when
  $\mathbb{R} \setminus X$ contains an interval of diameter at least $2d$.
- `Papers.arxiv_2505_23563.tildeRealSet`, `Papers.arxiv_2505_23563.TildeReal`,
  `Papers.arxiv_2505_23563.tildeRealBase`, `Papers.arxiv_2505_23563.tildeRealApex`:
  the subspace $\widetilde{\mathbb{R}}$ inside the $\ell^1$-plane `Metric.ProdL1 ℝ ℝ`.
- `Papers.arxiv_2505_23563.correspondenceEGHDist_int_real`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_tildeReal_real`,
  `Papers.arxiv_2505_23563.two_thirds_le_correspondenceEGHDist_int_tildeReal`,
  `Papers.arxiv_2505_23563.thrmRUltraMetric`,
  `Papers.arxiv_2505_23563.thrmRUltraMetric_realization`: exact and sharp Gromov–Hausdorff
  distance bounds for $\mathbb{Z}$, $\widetilde{\mathbb{R}}$, and $\mathbb{R}$.
- `Papers.arxiv_2505_23563.intCloud`, `Papers.arxiv_2505_23563.tildeRealCloud`,
  `Papers.arxiv_2505_23563.non_ultrametric_realCloud`,
  `Papers.arxiv_2505_23563.intULiftCloud`, `Papers.arxiv_2505_23563.tildeRealULiftCloud`,
  `Papers.arxiv_2505_23563.non_ultrametric_realULiftCloud`: failure of the ultrametric
  inequality in `Metric.GHCloud ℝ` and `Metric.GHCloud (ULift ℝ)`.

## Source correspondence

- `\label{lemmaDiamDist}`:
  `Papers.arxiv_2505_23563.correspondenceEGHDist_real_subtype_ge_of_Ioo_subset_compl`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_subtype_real_ge_of_Ioo_subset_compl`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_real_subtype_ge_of_ordConnected_ediam`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_subtype_real_ge_of_ordConnected_ediam`,
  `Papers.arxiv_2505_23563.lemmaDiamDist`,
  `Papers.arxiv_2505_23563.lemmaDiamDist_comm`
- Construction of $\widetilde{\mathbb{R}}$:
  `Papers.arxiv_2505_23563.tildeRealSet`, `Papers.arxiv_2505_23563.TildeReal`,
  `Papers.arxiv_2505_23563.tildeRealBase`, `Papers.arxiv_2505_23563.tildeRealApex`
- `\label{thrmRUltraMetric}`:
  `Papers.arxiv_2505_23563.correspondenceEGHDist_int_real`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_tildeReal_real_le`,
  `Papers.arxiv_2505_23563.correspondenceEGHDist_tildeReal_real`,
  `Papers.arxiv_2505_23563.two_thirds_le_correspondenceEGHDist_int_tildeReal`,
  `Papers.arxiv_2505_23563.half_lt_correspondenceEGHDist_int_tildeReal`,
  `Papers.arxiv_2505_23563.thrmRUltraMetric`,
  `Papers.arxiv_2505_23563.thrmRUltraMetric_realization`,
  `Papers.arxiv_2505_23563.non_ultrametric_realCloud`,
  `Papers.arxiv_2505_23563.non_ultrametric_realULiftCloud`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal

universe u

namespace Papers.arxiv_2505_23563

/-! ### Complementary Interval Lower Bound -/

section ComplementaryInterval

/-- If the complement of $X \subseteq \mathbb{R}$ contains the open interval $(a - d, a + d)$,
then $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\mathbb{R}, X) \ge \mathrm{ENNReal.ofReal}(d)$. -/
theorem correspondenceEGHDist_real_subtype_ge_of_Ioo_subset_compl {X : Set ℝ} {a d : ℝ}
    (hI : Set.Ioo (a - d) (a + d) ⊆ Xᶜ) :
    ENNReal.ofReal d ≤ Metric.correspondenceEGHDist ℝ X := by
  rcases le_or_gt d 0 with hd | hd
  · simp [ENNReal.ofReal_of_nonpos hd]
  · rw [Metric.correspondenceEGHDist_comm,
      Metric.correspondenceEGHDist_subtype_real_eq_hausdorffEDist, Metric.hausdorffEDist_comm]
    refine le_trans (Metric.le_infEDist.mpr fun x hx ↦ ?_)
      (Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_univ a))
    have hx_not : x ∉ Set.Ioo (a - d) (a + d) := fun hmem ↦ hI hmem hx
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx_not
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hx_not with hle | hge
    · exact (by linarith : d ≤ a - x).trans (le_abs_self _)
    · exact (by linarith : d ≤ x - a).trans (by simpa only [neg_sub] using neg_le_abs (a - x))

/-- Symmetric form of `correspondenceEGHDist_real_subtype_ge_of_Ioo_subset_compl`. -/
theorem correspondenceEGHDist_subtype_real_ge_of_Ioo_subset_compl {X : Set ℝ} {a d : ℝ}
    (hI : Set.Ioo (a - d) (a + d) ⊆ Xᶜ) :
    ENNReal.ofReal d ≤ Metric.correspondenceEGHDist X ℝ := by
  rw [Metric.correspondenceEGHDist_comm]
  exact correspondenceEGHDist_real_subtype_ge_of_Ioo_subset_compl hI

/-- Extended-diameter interval lower bound: if an interval $J \subseteq \mathbb{R} \setminus X$ has
extended diameter at least $2d$, then
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\mathbb{R}, X) \ge \mathrm{ENNReal.ofReal}(d)$. -/
theorem correspondenceEGHDist_real_subtype_ge_of_ordConnected_ediam {X J : Set ℝ} {d : ℝ}
    (hJ : J.OrdConnected) (hJX : J ⊆ Xᶜ) (hd : ENNReal.ofReal (2 * d) ≤ Metric.ediam J) :
    ENNReal.ofReal d ≤ Metric.correspondenceEGHDist ℝ X := by
  rcases le_or_gt d 0 with hd0 | hd0
  · simp [ENNReal.ofReal_of_nonpos hd0]
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rcases le_or_gt d (ε : ℝ) with hdε | hdε
    · exact (ENNReal.ofReal_le_ofReal hdε).trans
        (by rw [ENNReal.ofReal_coe_nnreal]; exact le_add_self)
    · set r : ℝ := d - (ε : ℝ)
      have hr : 0 < r := sub_pos.mpr hdε
      have h2r_lt : ENNReal.ofReal (2 * r) < Metric.ediam J :=
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by dsimp only [r]; linarith [NNReal.coe_pos.mpr hε])).trans_le hd
      have hex : ∃ x ∈ J, ∃ y ∈ J, ENNReal.ofReal (2 * r) < edist x y := by
        by_contra hno
        push Not at hno
        exact h2r_lt.not_ge (Metric.ediam_le hno)
      obtain ⟨x, hxJ, y, hyJ, hxy⟩ := hex
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hxy
      set u : ℝ := min x y
      set v : ℝ := max x y
      have huJ : u ∈ J := min_rec' (fun z ↦ z ∈ J) hxJ hyJ
      have hvJ : v ∈ J := max_rec' (fun z ↦ z ∈ J) hxJ hyJ
      have huv : 2 * r < v - u := by
        dsimp only [u, v]
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_right h]
          rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hxy; exact hxy
        · rw [min_eq_right h, max_eq_left h]
          rw [abs_of_nonneg (sub_nonneg.mpr h)] at hxy; exact hxy
      set a : ℝ := (u + v) / 2
      have hI : Set.Ioo (a - r) (a + r) ⊆ Xᶜ := fun z hz ↦
        hJX (hJ.out huJ hvJ ⟨by dsimp only [a] at hz; linarith [hz.1],
          by dsimp only [a] at hz; linarith [hz.2]⟩)
      have hge := correspondenceEGHDist_real_subtype_ge_of_Ioo_subset_compl hI
      calc
        ENNReal.ofReal d = ENNReal.ofReal (r + (ε : ℝ)) := by dsimp only [r]; ring_nf
        _ = ENNReal.ofReal r + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add hr.le ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        _ ≤ Metric.correspondenceEGHDist ℝ X + ε := add_le_add hge le_rfl

/-- Symmetric form of `correspondenceEGHDist_real_subtype_ge_of_ordConnected_ediam`. -/
theorem correspondenceEGHDist_subtype_real_ge_of_ordConnected_ediam {X J : Set ℝ} {d : ℝ}
    (hJ : J.OrdConnected) (hJX : J ⊆ Xᶜ) (hd : ENNReal.ofReal (2 * d) ≤ Metric.ediam J) :
    ENNReal.ofReal d ≤ Metric.correspondenceEGHDist X ℝ := by
  rw [Metric.correspondenceEGHDist_comm]
  exact correspondenceEGHDist_real_subtype_ge_of_ordConnected_ediam hJ hJX hd

/-- Bounded-interval lower bound: if $J \subseteq \mathbb{R} \setminus X$ is a bounded interval
with diameter at least $2d$, then
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\mathbb{R}, X) \ge \mathrm{ENNReal.ofReal}(d)$. -/
theorem lemmaDiamDist {X J : Set ℝ} {d : ℝ} (hJ : J.OrdConnected) (hJX : J ⊆ Xᶜ)
    (hJbdd : Bornology.IsBounded J) (hd : 2 * d ≤ Metric.diam J) :
    ENNReal.ofReal d ≤ Metric.correspondenceEGHDist ℝ X := by
  have hed : ENNReal.ofReal (2 * d) ≤ Metric.ediam J := by
    rw [← ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hJbdd), ← Metric.diam]
    exact ENNReal.ofReal_le_ofReal hd
  exact correspondenceEGHDist_real_subtype_ge_of_ordConnected_ediam hJ hJX hed

/-- Symmetric form of `lemmaDiamDist`. -/
theorem lemmaDiamDist_comm {X J : Set ℝ} {d : ℝ} (hJ : J.OrdConnected) (hJX : J ⊆ Xᶜ)
    (hJbdd : Bornology.IsBounded J) (hd : 2 * d ≤ Metric.diam J) :
    ENNReal.ofReal d ≤ Metric.correspondenceEGHDist X ℝ := by
  rw [Metric.correspondenceEGHDist_comm]
  exact lemmaDiamDist hJ hJX hJbdd hd

end ComplementaryInterval

/-! ### Construction of $\widetilde{\mathbb{R}}$ and Isometric Embedding of $\mathbb{Z}$ -/

section TildeRealAndInt

/-- Underlying subset $(\mathbb{R} \times \{0\}) \cup \{(0, 1)\}$ inside the $\ell^1$-plane
`Metric.ProdL1 ℝ ℝ`. -/
def tildeRealSet : Set (Metric.ProdL1 ℝ ℝ) :=
  {p | p.snd = 0} ∪ {(⟨0, 1⟩ : Metric.ProdL1 ℝ ℝ)}

/-- Equational unfolding of `tildeRealSet`. -/
theorem tildeRealSet_def :
    tildeRealSet = {p : Metric.ProdL1 ℝ ℝ | p.snd = 0} ∪ {⟨0, 1⟩} := rfl

/-- Membership characterization for `tildeRealSet`. -/
@[simp, grind =]
theorem mem_tildeRealSet_iff {p : Metric.ProdL1 ℝ ℝ} :
    p ∈ tildeRealSet ↔ p.snd = 0 ∨ p = ⟨0, 1⟩ := Iff.rfl

/-- The metric space $\widetilde{\mathbb{R}} = (\mathbb{R} \times \{0\}) \cup \{(0, 1)\}$ endowed
with the restricted $\ell^1$-metric on $\mathbb{R}^2$. -/
abbrev TildeReal : Type := tildeRealSet

/-- Canonical embedding sending $x \in \mathbb{R}$ to $(x, 0) \in \widetilde{\mathbb{R}}$. -/
def tildeRealBase (x : ℝ) : TildeReal := ⟨⟨x, 0⟩, Or.inl rfl⟩

/-- Equational unfolding of `tildeRealBase`. -/
theorem tildeRealBase_def (x : ℝ) : tildeRealBase x = ⟨⟨x, 0⟩, Or.inl rfl⟩ := rfl

@[simp, grind =]
theorem tildeRealBase_val_fst (x : ℝ) : ((tildeRealBase x : Metric.ProdL1 ℝ ℝ).fst) = x := rfl

@[simp, grind =]
theorem tildeRealBase_val_snd (x : ℝ) : ((tildeRealBase x : Metric.ProdL1 ℝ ℝ).snd) = 0 := rfl

/-- `tildeRealBase` is injective. -/
theorem tildeRealBase_injective : Function.Injective tildeRealBase := fun _ _ h ↦
  congrArg (fun p : TildeReal ↦ (p : Metric.ProdL1 ℝ ℝ).fst) h

@[simp, grind =]
theorem tildeRealBase_inj {x y : ℝ} : tildeRealBase x = tildeRealBase y ↔ x = y :=
  tildeRealBase_injective.eq_iff

/-- The distinguished apex point $(0, 1) \in \widetilde{\mathbb{R}}$. -/
def tildeRealApex : TildeReal := ⟨⟨0, 1⟩, Or.inr rfl⟩

/-- Equational unfolding of `tildeRealApex`. -/
theorem tildeRealApex_def : tildeRealApex = ⟨⟨0, 1⟩, Or.inr rfl⟩ := rfl

@[simp, grind =]
theorem tildeRealApex_val_fst : ((tildeRealApex : Metric.ProdL1 ℝ ℝ).fst) = 0 := rfl

@[simp, grind =]
theorem tildeRealApex_val_snd : ((tildeRealApex : Metric.ProdL1 ℝ ℝ).snd) = 1 := rfl

instance instNonemptyTildeReal : Nonempty TildeReal := ⟨tildeRealApex⟩

instance instInhabitedTildeReal : Inhabited TildeReal := ⟨tildeRealBase 0⟩

@[simp]
theorem tildeRealApex_ne_tildeRealBase (x : ℝ) : tildeRealApex ≠ tildeRealBase x := fun h ↦ by
  have hsnd := congrArg (fun p : TildeReal ↦ (p : Metric.ProdL1 ℝ ℝ).snd) h
  norm_num at hsnd

@[simp]
theorem tildeRealBase_ne_tildeRealApex (x : ℝ) : tildeRealBase x ≠ tildeRealApex :=
  (tildeRealApex_ne_tildeRealBase x).symm

/-- Dichotomy: every point of $\widetilde{\mathbb{R}}$ is either $(0, 1)$ or $(x, 0)$ for some
$x \in \mathbb{R}$. -/
theorem eq_tildeRealApex_or_exists_tildeRealBase (y : TildeReal) :
    y = tildeRealApex ∨ ∃ x : ℝ, y = tildeRealBase x := by
  rcases y.2 with hy | hy
  · refine Or.inr ⟨(y : Metric.ProdL1 ℝ ℝ).fst, Subtype.ext ?_⟩
    ext
    · rfl
    · exact hy
  · exact Or.inl (Subtype.ext hy)

/-- Distance along the base line $\mathbb{R} \times \{0\} \subseteq \widetilde{\mathbb{R}}$. -/
@[simp, grind =]
theorem dist_tildeRealBase (x y : ℝ) : dist (tildeRealBase x) (tildeRealBase y) = |x - y| := by
  simp [Subtype.dist_eq, Metric.ProdL1.dist_eq, Real.dist_eq, tildeRealBase]

/-- The map $x \mapsto (x, 0)$ is an isometric embedding of $\mathbb{R}$ into
$\widetilde{\mathbb{R}}$. -/
theorem isometry_tildeRealBase : Isometry tildeRealBase :=
  Isometry.of_dist_eq fun x y ↦ by rw [dist_tildeRealBase, Real.dist_eq]

/-- Distance between $(0, 1)$ and $(x, 0)$ in $\widetilde{\mathbb{R}}$. -/
@[simp, grind =]
theorem dist_tildeRealApex_tildeRealBase (x : ℝ) :
    dist tildeRealApex (tildeRealBase x) = |x| + 1 := by
  simp [Subtype.dist_eq, Metric.ProdL1.dist_eq, Real.dist_eq, tildeRealApex, tildeRealBase]

/-- Distance between $(x, 0)$ and $(0, 1)$ in $\widetilde{\mathbb{R}}$. -/
@[simp, grind =]
theorem dist_tildeRealBase_tildeRealApex (x : ℝ) :
    dist (tildeRealBase x) tildeRealApex = |x| + 1 := by
  rw [dist_comm, dist_tildeRealApex_tildeRealBase]

/-- Membership in `Metric.intIntervalUnion 0` characterizes integers in $\mathbb{R}$. -/
theorem mem_intIntervalUnion_zero_iff {x : ℝ} :
    x ∈ Metric.intIntervalUnion 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  rw [Metric.mem_intIntervalUnion_iff]
  exact exists_congr fun n ↦ by rw [sub_zero, add_zero]; exact le_antisymm_iff.symm

/-- Isometric equivalence between $\mathbb{Z}$ and `Metric.intIntervalUnion 0` inside
$\mathbb{R}$. -/
def intIsometryEquivIntIntervalUnionZero : ℤ ≃ᵢ Metric.intIntervalUnion 0 where
  toFun n := ⟨(n : ℝ), mem_intIntervalUnion_zero_iff.mpr ⟨n, rfl⟩⟩
  invFun x := (mem_intIntervalUnion_zero_iff.mp x.2).choose
  left_inv n := Int.cast_injective (mem_intIntervalUnion_zero_iff.mp
    (mem_intIntervalUnion_zero_iff.mpr ⟨n, rfl⟩)).choose_spec
  right_inv x := Subtype.ext (mem_intIntervalUnion_zero_iff.mp x.2).choose_spec
  isometry_toFun := Isometry.of_dist_eq fun m n ↦ by
    rw [Subtype.dist_eq, Int.dist_eq, Real.dist_eq]

@[simp, grind =]
theorem intIsometryEquivIntIntervalUnionZero_apply (n : ℤ) :
    (intIsometryEquivIntIntervalUnionZero n : ℝ) = (n : ℝ) := by
  simp [intIsometryEquivIntIntervalUnionZero]

/-- Isometric equivalence between $\mathbb{Z}$ and `Set.range ((↑) : ℤ → ℝ)`. -/
def intIsometryEquivRange : ℤ ≃ᵢ Set.range ((↑) : ℤ → ℝ) :=
  (Isometry.of_dist_eq fun m n ↦ by rw [Int.dist_eq, Real.dist_eq]).isometryEquivOnRange

@[simp, grind =]
theorem intIsometryEquivRange_apply (n : ℤ) :
    (intIsometryEquivRange n : ℝ) = (n : ℝ) := rfl

end TildeRealAndInt

/-! ### Distances Between $\mathbb{Z}$, $\widetilde{\mathbb{R}}$, and $\mathbb{R}$ -/

section RealCloudDistances

/-- Exact Gromov–Hausdorff distance between $\mathbb{Z}$ and $\mathbb{R}$ equals $1 / 2$. -/
theorem correspondenceEGHDist_int_real :
    Metric.correspondenceEGHDist ℤ ℝ = ENNReal.ofReal (1 / 2) := by
  rw [Metric.correspondenceEGHDist_isometryEquiv_left intIsometryEquivIntIntervalUnionZero,
    Metric.correspondenceEGHDist_intIntervalUnion_real le_rfl (by norm_num)]
  norm_num

/-- Upper bound $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\mathbb{Z}, \mathbb{R}) \le 1 / 2$. -/
theorem correspondenceEGHDist_int_real_le :
    Metric.correspondenceEGHDist ℤ ℝ ≤ ENNReal.ofReal (1 / 2) :=
  correspondenceEGHDist_int_real.le

/-- $\mathbb{Z}$ lies at finite Gromov–Hausdorff distance from $\mathbb{R}$. -/
theorem correspondenceEGHDist_int_real_lt_top :
    Metric.correspondenceEGHDist ℤ ℝ < ⊤ :=
  correspondenceEGHDist_int_real_le.trans_lt ENNReal.ofReal_lt_top

/-- Upper bound $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\widetilde{\mathbb{R}}, \mathbb{R})
\le 1 / 2$, realized in the $\ell^1$-plane by embedding $\mathbb{R}$ along
$y = 1 / 2$. -/
theorem correspondenceEGHDist_tildeReal_real_le :
    Metric.correspondenceEGHDist TildeReal ℝ ≤ ENNReal.ofReal (1 / 2) := by
  let f : TildeReal → Metric.ProdL1 ℝ ℝ := Subtype.val
  let g : ℝ → Metric.ProdL1 ℝ ℝ := fun x ↦ ⟨x, 1 / 2⟩
  have hf : Isometry f := isometry_subtype_coe
  have hg : Isometry g := Isometry.of_dist_eq fun x y ↦ by
    simp [g, Metric.ProdL1.dist_eq]
  refine (Metric.correspondenceEGHDist_le_hausdorffEDist_of_isometry hf hg).trans ?_
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · rintro _ ⟨p, rfl⟩
    refine ⟨g (p : Metric.ProdL1 ℝ ℝ).fst, Set.mem_range_self _, ?_⟩
    rw [edist_dist, Metric.ProdL1.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
      zero_add]
    rcases eq_tildeRealApex_or_exists_tildeRealBase p with rfl | ⟨x, rfl⟩
    · rw [tildeRealApex_val_snd]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [tildeRealBase_val_snd]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rintro _ ⟨x, rfl⟩
    refine ⟨f (tildeRealBase x), Set.mem_range_self _, ?_⟩
    rw [edist_dist, Metric.ProdL1.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [f, g, tildeRealBase_val_fst, tildeRealBase_val_snd, sub_self, abs_zero, zero_add]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Lower bound $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\widetilde{\mathbb{R}}, \mathbb{R})
\ge 1 / 2$: no correspondence with finite distortion $< 1$ can exist because the apex image and
base image would separate $\mathbb{R}$. -/
theorem half_le_correspondenceEGHDist_tildeReal_real :
    ENNReal.ofReal (1 / 2) ≤ Metric.correspondenceEGHDist TildeReal ℝ := by
  rw [show (1 / 2 : ℝ) = 1 / 2 by rfl, ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_one, Metric.correspondenceEGHDist_def]
  gcongr
  refine le_iInf₂ fun R hR ↦ ?_
  by_cases hfin : Metric.edistortion R = ⊤
  · rw [hfin]; exact le_top
  rw [← Metric.ofReal_distortion hfin, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  push Not at hlt
  set σ : ℝ := Metric.distortion R
  set A : Set ℝ := {z | (tildeRealApex, z) ∈ R}
  set B : Set ℝ := {z | ∃ x : ℝ, (tildeRealBase x, z) ∈ R}
  have hAne : A.Nonempty := hR.1 tildeRealApex
  have hBne : B.Nonempty := let ⟨z, hz⟩ := hR.1 (tildeRealBase 0); ⟨z, 0, hz⟩
  have hAB : A ∪ B = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦ by
    obtain ⟨p, hp⟩ := hR.2 z
    rcases eq_tildeRealApex_or_exists_tildeRealBase p with rfl | ⟨x, rfl⟩
    · exact Or.inl hp
    · exact Or.inr ⟨x, hp⟩
  have hsep : ∀ y ∈ A, ∀ z ∈ B, 1 - σ ≤ dist y z := fun y hy z ⟨x, hx⟩ ↦ by
    have hsub := (abs_le.mp (Metric.abs_dist_sub_le_distortion hfin hy hx)).2
    rw [dist_tildeRealApex_tildeRealBase] at hsub
    linarith [abs_nonneg x]
  set r : ℝ := (1 - σ) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  let U : Set ℝ := Metric.thickening r A
  let V : Set ℝ := Metric.thickening r B
  have hdisj : Disjoint U V := Set.disjoint_left.mpr fun w hwU hwV ↦ by
    rw [Metric.mem_thickening_iff] at hwU hwV
    obtain ⟨y, hyA, hwy⟩ := hwU
    obtain ⟨z, hzB, hwz⟩ := hwV
    linarith [dist_triangle y w z, dist_comm y w, hsep y hyA z hzB,
      show (2 : ℝ) * r = 1 - σ by dsimp only [r]; ring]
  have hcover : (Set.univ : Set ℝ) ⊆ U ∪ V := by
    rw [← hAB]
    exact Set.union_subset_union (Metric.self_subset_thickening hr A)
      (Metric.self_subset_thickening hr B)
  have hU_ne : (Set.univ ∩ U).Nonempty :=
    let ⟨y, hy⟩ := hAne; ⟨y, Set.mem_univ y, Metric.self_subset_thickening hr A hy⟩
  have hV_ne : (Set.univ ∩ V).Nonempty :=
    let ⟨z, hz⟩ := hBne; ⟨z, Set.mem_univ z, Metric.self_subset_thickening hr B hz⟩
  have hconn := isPreconnected_univ (α := ℝ) U V Metric.isOpen_thickening Metric.isOpen_thickening
    hcover hU_ne hV_ne
  obtain ⟨w, _, hwU, hwV⟩ := hconn
  exact Set.disjoint_left.mp hdisj hwU hwV

/-- Exact Gromov–Hausdorff distance between $\widetilde{\mathbb{R}}$ and $\mathbb{R}$ equals
$1 / 2$. -/
theorem correspondenceEGHDist_tildeReal_real :
    Metric.correspondenceEGHDist TildeReal ℝ = ENNReal.ofReal (1 / 2) :=
  le_antisymm correspondenceEGHDist_tildeReal_real_le half_le_correspondenceEGHDist_tildeReal_real

/-- $\widetilde{\mathbb{R}}$ lies at finite Gromov–Hausdorff distance from $\mathbb{R}$. -/
theorem correspondenceEGHDist_tildeReal_real_lt_top :
    Metric.correspondenceEGHDist TildeReal ℝ < ⊤ :=
  correspondenceEGHDist_tildeReal_real_le.trans_lt ENNReal.ofReal_lt_top

private lemma correspondenceEGHDist_real_abs_ge {ε : ℝ} (hε : 0 < ε) :
    Metric.correspondenceEGHDist ℝ {x : ℝ | ε ≤ |x|} ≤ ENNReal.ofReal ε := by
  rw [Metric.correspondenceEGHDist_comm,
    Metric.correspondenceEGHDist_subtype_real_eq_hausdorffEDist]
  refine Metric.hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, Set.mem_univ x, by simp⟩)
    fun z _ ↦ ?_
  rcases le_or_gt ε |z| with hz | hz
  · exact ⟨z, hz, by simp⟩
  · rcases le_or_gt 0 z with hz0 | hz0
    · refine ⟨ε, ?_, ?_⟩
      · change ε ≤ |ε|
        rw [abs_of_pos hε]
      · rw [abs_of_nonneg hz0] at hz
        rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    · refine ⟨-ε, ?_, ?_⟩
      · change ε ≤ |-ε|
        rw [abs_neg, abs_of_pos hε]
      · rw [abs_of_neg hz0] at hz
        rw [edist_dist, Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma correspondenceEGHDist_real_int_subset_ge {X' : Set ℤ} {i₀ : ℤ} (hi₀ : i₀ ∉ X') :
    (1 : ℝ≥0∞) ≤ Metric.correspondenceEGHDist ℝ X' := by
  let SX : Set ℝ := Set.range (fun k : X' ↦ (k.1 : ℝ))
  let heX : X' ≃ᵢ SX :=
    (Isometry.of_dist_eq fun a b ↦ by
      rw [Subtype.dist_eq, Int.dist_eq, Real.dist_eq]).isometryEquivOnRange
  have hI_SX : Set.Ioo ((i₀ : ℝ) - 1) ((i₀ : ℝ) + 1) ⊆ SXᶜ := by
    rintro x ⟨hx1, hx2⟩ ⟨k, rfl⟩
    have hlt1 : (i₀ : ℝ) - 1 < ((k : ℤ) : ℝ) := hx1
    have hlt2 : ((k : ℤ) : ℝ) < (i₀ : ℝ) + 1 := hx2
    have hlt1' : i₀ - 1 < (k : ℤ) := by exact_mod_cast hlt1
    have hlt2' : (k : ℤ) < i₀ + 1 := by exact_mod_cast hlt2
    have hkeq : (k : ℤ) = i₀ := by omega
    exact hi₀ (hkeq ▸ k.2)
  rw [Metric.correspondenceEGHDist_isometryEquiv_right heX]
  simpa only [ENNReal.ofReal_one] using
    correspondenceEGHDist_real_subtype_ge_of_Ioo_subset_compl hI_SX

private lemma correspondenceEGHDist_tildeReal_compl_ball_le {ε : ℝ} (hε : 0 < ε) :
    Metric.correspondenceEGHDist ℝ
      ({y : TildeReal | y = tildeRealApex ∨ ∃ x : ℝ, y = tildeRealBase x ∧ |x| < ε}ᶜ :
        Set TildeReal) ≤ ENNReal.ofReal ε := by
  let B : Set TildeReal := {y | y = tildeRealApex ∨ ∃ x : ℝ, y = tildeRealBase x ∧ |x| < ε}
  let Y' : Set TildeReal := Bᶜ
  let SY : Set ℝ := {x : ℝ | ε ≤ |x|}
  have heY_mem : ∀ y : Y', ε ≤ |(y.1 : Metric.ProdL1 ℝ ℝ).fst| := fun ⟨y, hy⟩ ↦ by
    rcases eq_tildeRealApex_or_exists_tildeRealBase y with rfl | ⟨x, rfl⟩
    · exact False.elim (hy (Or.inl rfl))
    · rw [tildeRealBase_val_fst]
      by_contra hlt_x
      push Not at hlt_x
      exact hy (Or.inr ⟨x, rfl, hlt_x⟩)
  have heY_base : ∀ x : SY, tildeRealBase x.1 ∈ Y' := fun ⟨x, hx⟩ hB ↦ by
    rcases hB with h | ⟨x', hx', hlt_x'⟩
    · exact tildeRealBase_ne_tildeRealApex x h
    · have hx_eq : x = x' := tildeRealBase_inj.mp hx'
      subst hx_eq
      exact hx.not_gt hlt_x'
  let eY : Y' ≃ᵢ SY :=
    { toFun := fun y ↦ ⟨(y.1 : Metric.ProdL1 ℝ ℝ).fst, heY_mem y⟩
      invFun := fun x ↦ ⟨tildeRealBase x.1, heY_base x⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        rcases eq_tildeRealApex_or_exists_tildeRealBase y with rfl | ⟨x, rfl⟩
        · exact False.elim (hy (Or.inl rfl))
        · rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
      isometry_toFun := Isometry.of_dist_eq fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ by
        rcases eq_tildeRealApex_or_exists_tildeRealBase y₁ with rfl | ⟨x₁, rfl⟩
        · exact False.elim (hy₁ (Or.inl rfl))
        · rcases eq_tildeRealApex_or_exists_tildeRealBase y₂ with rfl | ⟨x₂, rfl⟩
          · exact False.elim (hy₂ (Or.inl rfl))
          · rw [Subtype.dist_eq, Subtype.dist_eq, dist_tildeRealBase, Real.dist_eq]
            rfl }
  rw [Metric.correspondenceEGHDist_isometryEquiv_right eY]
  exact correspondenceEGHDist_real_abs_ge hε

private lemma distortion_int_tildeReal_ge_four_thirds {R : Set (ℤ × TildeReal)}
    (hR : Metric.IsCorrespondence R) (hfin : Metric.edistortion R ≠ ⊤) :
    4 / 3 ≤ Metric.distortion R := by
  by_contra hlt
  push Not at hlt
  set σ : ℝ := Metric.distortion R
  set ε : ℝ := (max 0 (σ - 1) + 1 / 3) / 2
  have hε_pos : 0 < ε := by
    have := le_max_left (0 : ℝ) (σ - 1)
    dsimp only [ε]; linarith
  have hε_lt : ε < 1 / 3 := by
    have hmax : max 0 (σ - 1) < 1 / 3 := max_lt (by norm_num) (by linarith)
    dsimp only [ε]; linarith
  have hσ_lt : σ < 1 + ε := by
    have hle : σ - 1 ≤ max 0 (σ - 1) := le_max_right 0 (σ - 1)
    have hmax0 : max 0 (σ - 1) < 1 / 3 := max_lt (by norm_num) (by linarith)
    have hmax : max 0 (σ - 1) < ε := by dsimp only [ε]; linarith
    linarith
  obtain ⟨i₀, hi₀⟩ := hR.2 tildeRealApex
  let B : Set TildeReal := {y | y = tildeRealApex ∨ ∃ x : ℝ, y = tildeRealBase x ∧ |x| < ε}
  have hi₀_B : ∀ y : TildeReal, (i₀, y) ∈ R → y ∈ B := fun y hy ↦ by
    have hsub := (abs_le.mp (Metric.abs_dist_sub_le_distortion hfin hi₀ hy)).1
    have hi₀_dist : dist i₀ i₀ = 0 := dist_self i₀
    have hsub' : -σ ≤ dist i₀ i₀ - dist tildeRealApex y := hsub
    rw [hi₀_dist, zero_sub] at hsub'
    rcases eq_tildeRealApex_or_exists_tildeRealBase y with rfl | ⟨x, rfl⟩
    · exact Or.inl rfl
    · rw [dist_tildeRealApex_tildeRealBase] at hsub'
      exact Or.inr ⟨x, rfl, by linarith⟩
  let Y' : Set TildeReal := Bᶜ
  let X' : Set ℤ := {k : ℤ | ∃ y ∈ Y', (k, y) ∈ R}
  let R' : Set (X' × Y') := {p | (p.1.1, p.2.1) ∈ R}
  have hR' : Metric.IsCorrespondence R' := by
    refine ⟨fun k ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, hy, hky⟩ := k.2
      exact ⟨⟨y, hy⟩, hky⟩
    · obtain ⟨k, hky⟩ := hR.2 y.1
      exact ⟨⟨k, ⟨y.1, y.2, hky⟩⟩, hky⟩
  have hedR' : Metric.edistortion R' ≤ ENNReal.ofReal σ := by
    rw [Metric.edistortion_le_iff]
    intro p hp q hq
    rw [Subtype.dist_eq, Subtype.dist_eq, Metric.ofReal_distortion hfin]
    exact Metric.edist_dist_le_edistortion (p := (p.1.1, p.2.1)) (q := (q.1.1, q.2.1)) hp hq
  have hXY' : Metric.correspondenceEGHDist X' Y' ≤ ENNReal.ofReal σ / 2 := by
    rw [Metric.correspondenceEGHDist_def]
    exact ENNReal.div_le_div_right (iInf₂_le_of_le R' hR' hedR') 2
  have hi₀_not_X' : i₀ ∉ X' := fun ⟨y, hyY', hi₀y⟩ ↦ hyY' (hi₀_B y hi₀y)
  have h1_le_X' : (1 : ℝ≥0∞) ≤ Metric.correspondenceEGHDist ℝ X' :=
    correspondenceEGHDist_real_int_subset_ge hi₀_not_X'
  have hY'_le : Metric.correspondenceEGHDist ℝ Y' ≤ ENNReal.ofReal ε :=
    correspondenceEGHDist_tildeReal_compl_ball_le hε_pos
  have h1_le_sum : ENNReal.ofReal 1 ≤ ENNReal.ofReal (ε + σ / 2) := by
    calc
      ENNReal.ofReal 1 = 1 := ENNReal.ofReal_one
      _ ≤ Metric.correspondenceEGHDist ℝ X' := h1_le_X'
      _ ≤ Metric.correspondenceEGHDist ℝ Y' + Metric.correspondenceEGHDist Y' X' :=
          Metric.correspondenceEGHDist_triangle ℝ Y' X'
      _ = Metric.correspondenceEGHDist ℝ Y' + Metric.correspondenceEGHDist X' Y' := by
          rw [Metric.correspondenceEGHDist_comm Y' X']
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal σ / 2 := add_le_add hY'_le hXY'
      _ = ENNReal.ofReal (ε + σ / 2) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos zero_lt_two,
            ENNReal.ofReal_add hε_pos.le (div_nonneg (Metric.distortion_nonneg R) zero_le_two)]
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg hε_pos.le (div_nonneg (Metric.distortion_nonneg R) zero_le_two))).mp h1_le_sum
  linarith

/-- Sharp lower bound $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\mathbb{Z}, \widetilde{\mathbb{R}})
\ge 2 / 3$ between $\mathbb{Z}$ and $\widetilde{\mathbb{R}}$. -/
theorem two_thirds_le_correspondenceEGHDist_int_tildeReal :
    ENNReal.ofReal (2 / 3) ≤ Metric.correspondenceEGHDist ℤ TildeReal := by
  have h23 : ENNReal.ofReal (2 / 3) = ENNReal.ofReal (4 / 3) / 2 := by
    rw [show (2 / 3 : ℝ) = (4 / 3) / 2 by norm_num, ENNReal.ofReal_div_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  rw [h23, Metric.correspondenceEGHDist_def]
  gcongr
  refine le_iInf₂ fun R hR ↦ ?_
  by_cases hfin : Metric.edistortion R = ⊤
  · rw [hfin]; exact le_top
  rw [← Metric.ofReal_distortion hfin]
  exact ENNReal.ofReal_le_ofReal (distortion_int_tildeReal_ge_four_thirds hR hfin)

/-- Symmetric form of `two_thirds_le_correspondenceEGHDist_int_tildeReal`. -/
theorem two_thirds_le_correspondenceEGHDist_tildeReal_int :
    ENNReal.ofReal (2 / 3) ≤ Metric.correspondenceEGHDist TildeReal ℤ := by
  rw [Metric.correspondenceEGHDist_comm]
  exact two_thirds_le_correspondenceEGHDist_int_tildeReal

/-- Strict inequality $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\mathbb{Z}, \widetilde{\mathbb{R}})
> 1 / 2$. -/
theorem half_lt_correspondenceEGHDist_int_tildeReal :
    ENNReal.ofReal (1 / 2) < Metric.correspondenceEGHDist ℤ TildeReal :=
  ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)).trans_le
    two_thirds_le_correspondenceEGHDist_int_tildeReal

/-- Symmetric strict inequality
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\widetilde{\mathbb{R}}, \mathbb{Z}) > 1 / 2$. -/
theorem half_lt_correspondenceEGHDist_tildeReal_int :
    ENNReal.ofReal (1 / 2) < Metric.correspondenceEGHDist TildeReal ℤ := by
  rw [Metric.correspondenceEGHDist_comm]
  exact half_lt_correspondenceEGHDist_int_tildeReal

/-- Finite Gromov–Hausdorff distance between $\mathbb{Z}$ and $\widetilde{\mathbb{R}}$
(bounded above by $1$). -/
theorem correspondenceEGHDist_int_tildeReal_le_one :
    Metric.correspondenceEGHDist ℤ TildeReal ≤ ENNReal.ofReal 1 := by
  calc
    Metric.correspondenceEGHDist ℤ TildeReal
      ≤ Metric.correspondenceEGHDist ℤ ℝ + Metric.correspondenceEGHDist ℝ TildeReal :=
        Metric.correspondenceEGHDist_triangle ℤ ℝ TildeReal
    _ = Metric.correspondenceEGHDist ℤ ℝ + Metric.correspondenceEGHDist TildeReal ℝ := by
        rw [Metric.correspondenceEGHDist_comm ℝ TildeReal]
    _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) :=
        add_le_add correspondenceEGHDist_int_real_le correspondenceEGHDist_tildeReal_real_le
    _ = ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- $\mathbb{Z}$ and $\widetilde{\mathbb{R}}$ lie at finite Gromov–Hausdorff distance. -/
theorem correspondenceEGHDist_int_tildeReal_lt_top :
    Metric.correspondenceEGHDist ℤ TildeReal < ⊤ :=
  correspondenceEGHDist_int_tildeReal_le_one.trans_lt ENNReal.ofReal_lt_top

/-- Combined statement for $\mathbb{Z}$ and $\widetilde{\mathbb{R}}$:
$|\mathbb{Z}, \mathbb{R}| \le 1 / 2$, $|\widetilde{\mathbb{R}}, \mathbb{R}| \le 1 / 2$, and
$|\mathbb{Z}, \widetilde{\mathbb{R}}| > 1 / 2$. -/
theorem thrmRUltraMetric :
    (Metric.correspondenceEGHDist ℤ ℝ ≤ ENNReal.ofReal (1 / 2) ∧
      Metric.correspondenceEGHDist TildeReal ℝ ≤ ENNReal.ofReal (1 / 2)) ∧
      ENNReal.ofReal (1 / 2) < Metric.correspondenceEGHDist ℤ TildeReal :=
  ⟨⟨correspondenceEGHDist_int_real_le, correspondenceEGHDist_tildeReal_real_le⟩,
    half_lt_correspondenceEGHDist_int_tildeReal⟩

/-- Isometric-realization version of `thrmRUltraMetric` via `Metric.realizationEGHDist`. -/
theorem thrmRUltraMetric_realization :
    (Metric.realizationEGHDist ℤ ℝ ≤ ENNReal.ofReal (1 / 2) ∧
      Metric.realizationEGHDist TildeReal ℝ ≤ ENNReal.ofReal (1 / 2)) ∧
      ENNReal.ofReal (1 / 2) < Metric.realizationEGHDist ℤ TildeReal := by
  simpa only [Metric.realizationEGHDist_eq_correspondenceEGHDist] using thrmRUltraMetric

end RealCloudDistances

/-! ### Cloud Elements and Non-Ultrametric Inequality in $[\mathbb{R}]$ -/

section RealCloudElements

private lemma correspondenceEGHDist_ulift_left (X Y : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] :
    Metric.correspondenceEGHDist (ULift.{u} X) Y = Metric.correspondenceEGHDist X Y := by
  rw [Metric.correspondenceEGHDist_comm, Metric.correspondenceEGHDist_ulift_right,
    Metric.correspondenceEGHDist_comm]

/-- The class of $\mathbb{Z}$ in `Metric.GHCloud ℝ`. -/
def intCloud : Metric.GHCloud ℝ :=
  Metric.GHCloud.mkOfFinite ℤ correspondenceEGHDist_int_real_lt_top

/-- Equational unfolding of `intCloud`. -/
theorem intCloud_def :
    intCloud = Metric.GHCloud.mkOfFinite ℤ correspondenceEGHDist_int_real_lt_top := rfl

/-- The class of $\widetilde{\mathbb{R}}$ in `Metric.GHCloud ℝ`. -/
def tildeRealCloud : Metric.GHCloud ℝ :=
  Metric.GHCloud.mkOfFinite TildeReal correspondenceEGHDist_tildeReal_real_lt_top

/-- Equational unfolding of `tildeRealCloud`. -/
theorem tildeRealCloud_def :
    tildeRealCloud =
      Metric.GHCloud.mkOfFinite TildeReal correspondenceEGHDist_tildeReal_real_lt_top := rfl

/-- Distance from `intCloud` to the real-line basepoint equals $1 / 2$. -/
theorem dist_intCloud_basepoint : dist intCloud Metric.GHCloud.basepoint = 1 / 2 := by
  rw [intCloud_def, Metric.GHCloud.basepoint_def, Metric.GHCloud.dist_mkOfFinite,
    correspondenceEGHDist_int_real, ENNReal.toReal_ofReal (by norm_num)]

/-- Distance from `tildeRealCloud` to the real-line basepoint equals $1 / 2$. -/
theorem dist_tildeRealCloud_basepoint :
    dist tildeRealCloud Metric.GHCloud.basepoint = 1 / 2 := by
  rw [tildeRealCloud_def, Metric.GHCloud.basepoint_def, Metric.GHCloud.dist_mkOfFinite,
    correspondenceEGHDist_tildeReal_real, ENNReal.toReal_ofReal (by norm_num)]

/-- The maximum distance from `intCloud` and `tildeRealCloud` to the real-line basepoint equals
$1 / 2$. -/
theorem max_dist_intCloud_tildeRealCloud_basepoint :
    max (dist intCloud Metric.GHCloud.basepoint)
      (dist tildeRealCloud Metric.GHCloud.basepoint) = 1 / 2 := by
  rw [dist_intCloud_basepoint, dist_tildeRealCloud_basepoint, max_self]

/-- Lower bound $2 / 3 \le \mathrm{dist}(\mathrm{intCloud}, \mathrm{tildeRealCloud})$ in
`Metric.GHCloud ℝ`. -/
theorem two_thirds_le_dist_intCloud_tildeRealCloud :
    2 / 3 ≤ dist intCloud tildeRealCloud := by
  rw [intCloud_def, tildeRealCloud_def, Metric.GHCloud.dist_mkOfFinite]
  have hne : Metric.correspondenceEGHDist ℤ TildeReal ≠ ⊤ :=
    correspondenceEGHDist_int_tildeReal_lt_top.ne
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)] using
    ENNReal.toReal_mono hne two_thirds_le_correspondenceEGHDist_int_tildeReal

/-- Strict lower bound $1 / 2 < \mathrm{dist}(\mathrm{intCloud}, \mathrm{tildeRealCloud})$ in
`Metric.GHCloud ℝ`. -/
theorem half_lt_dist_intCloud_tildeRealCloud :
    1 / 2 < dist intCloud tildeRealCloud := by
  linarith [two_thirds_le_dist_intCloud_tildeRealCloud]

/-- Failure of the ultrametric inequality in `Metric.GHCloud ℝ` relative to `GHCloud.basepoint`. -/
theorem non_ultrametric_realCloud :
    max (dist intCloud Metric.GHCloud.basepoint) (dist tildeRealCloud Metric.GHCloud.basepoint) <
      dist intCloud tildeRealCloud := by
  rw [max_dist_intCloud_tildeRealCloud_basepoint]
  exact half_lt_dist_intCloud_tildeRealCloud

/-- `ULift.{u} ℤ` lies at finite Gromov–Hausdorff distance from `ULift.{u} ℝ`. -/
theorem correspondenceEGHDist_ulift_int_real_lt_top :
    Metric.correspondenceEGHDist (ULift.{u} ℤ) (ULift.{u} ℝ) < ⊤ := by
  rw [correspondenceEGHDist_ulift_left, Metric.correspondenceEGHDist_ulift_right]
  exact correspondenceEGHDist_int_real_lt_top

/-- `ULift.{u} TildeReal` lies at finite Gromov–Hausdorff distance from `ULift.{u} ℝ`. -/
theorem correspondenceEGHDist_ulift_tildeReal_real_lt_top :
    Metric.correspondenceEGHDist (ULift.{u} TildeReal) (ULift.{u} ℝ) < ⊤ := by
  rw [correspondenceEGHDist_ulift_left, Metric.correspondenceEGHDist_ulift_right]
  exact correspondenceEGHDist_tildeReal_real_lt_top

/-- Universe-polymorphic class of $\mathbb{Z}$ inside `Metric.GHCloud.{u} (ULift.{u} ℝ)`. -/
def intULiftCloud : Metric.GHCloud.{u} (ULift.{u} ℝ) :=
  Metric.GHCloud.mkOfFinite (ULift.{u} ℤ) correspondenceEGHDist_ulift_int_real_lt_top

/-- Equational unfolding of `intULiftCloud`. -/
theorem intULiftCloud_def :
    intULiftCloud.{u} =
      Metric.GHCloud.mkOfFinite (ULift.{u} ℤ) correspondenceEGHDist_ulift_int_real_lt_top := rfl

/-- Universe-polymorphic class of $\widetilde{\mathbb{R}}$ inside
`Metric.GHCloud.{u} (ULift.{u} ℝ)`. -/
def tildeRealULiftCloud : Metric.GHCloud.{u} (ULift.{u} ℝ) :=
  Metric.GHCloud.mkOfFinite (ULift.{u} TildeReal) correspondenceEGHDist_ulift_tildeReal_real_lt_top

/-- Equational unfolding of `tildeRealULiftCloud`. -/
theorem tildeRealULiftCloud_def :
    tildeRealULiftCloud.{u} =
      Metric.GHCloud.mkOfFinite (ULift.{u} TildeReal)
        correspondenceEGHDist_ulift_tildeReal_real_lt_top := rfl

/-- Distance from `intULiftCloud` to the real-line basepoint equals $1 / 2$. -/
theorem dist_intULiftCloud_basepoint :
    dist intULiftCloud.{u} Metric.GHCloud.basepoint = 1 / 2 := by
  rw [intULiftCloud_def, Metric.GHCloud.basepoint_def, Metric.GHCloud.dist_mkOfFinite,
    correspondenceEGHDist_ulift_left, Metric.correspondenceEGHDist_ulift_right,
    correspondenceEGHDist_int_real, ENNReal.toReal_ofReal (by norm_num)]

/-- Distance from `tildeRealULiftCloud` to the real-line basepoint equals $1 / 2$. -/
theorem dist_tildeRealULiftCloud_basepoint :
    dist tildeRealULiftCloud.{u} Metric.GHCloud.basepoint = 1 / 2 := by
  rw [tildeRealULiftCloud_def, Metric.GHCloud.basepoint_def, Metric.GHCloud.dist_mkOfFinite,
    correspondenceEGHDist_ulift_left, Metric.correspondenceEGHDist_ulift_right,
    correspondenceEGHDist_tildeReal_real, ENNReal.toReal_ofReal (by norm_num)]

/-- The maximum distance from `intULiftCloud` and `tildeRealULiftCloud` to the real-line basepoint
equals $1 / 2$. -/
theorem max_dist_intULiftCloud_tildeRealULiftCloud_basepoint :
    max (dist intULiftCloud.{u} Metric.GHCloud.basepoint)
      (dist tildeRealULiftCloud.{u} Metric.GHCloud.basepoint) = 1 / 2 := by
  rw [dist_intULiftCloud_basepoint, dist_tildeRealULiftCloud_basepoint, max_self]

/-- Lower bound $2 / 3 \le \mathrm{dist}(\mathrm{intULiftCloud}, \mathrm{tildeRealULiftCloud})$ in
`Metric.GHCloud.{u} (ULift.{u} ℝ)`. -/
theorem two_thirds_le_dist_intULiftCloud_tildeRealULiftCloud :
    2 / 3 ≤ dist intULiftCloud.{u} tildeRealULiftCloud.{u} := by
  rw [intULiftCloud_def, tildeRealULiftCloud_def, Metric.GHCloud.dist_mkOfFinite,
    correspondenceEGHDist_ulift_left, Metric.correspondenceEGHDist_ulift_right]
  have hne : Metric.correspondenceEGHDist ℤ TildeReal ≠ ⊤ :=
    correspondenceEGHDist_int_tildeReal_lt_top.ne
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)] using
    ENNReal.toReal_mono hne two_thirds_le_correspondenceEGHDist_int_tildeReal

/-- Strict lower bound
$1 / 2 < \mathrm{dist}(\mathrm{intULiftCloud}, \mathrm{tildeRealULiftCloud})$ in
`Metric.GHCloud.{u} (ULift.{u} ℝ)`. -/
theorem half_lt_dist_intULiftCloud_tildeRealULiftCloud :
    1 / 2 < dist intULiftCloud.{u} tildeRealULiftCloud.{u} := by
  linarith [two_thirds_le_dist_intULiftCloud_tildeRealULiftCloud.{u}]

/-- Universe-polymorphic failure of the ultrametric inequality in
`Metric.GHCloud.{u} (ULift.{u} ℝ)`. -/
theorem non_ultrametric_realULiftCloud :
    max (dist intULiftCloud.{u} Metric.GHCloud.basepoint)
        (dist tildeRealULiftCloud.{u} Metric.GHCloud.basepoint) <
      dist intULiftCloud.{u} tildeRealULiftCloud.{u} := by
  rw [max_dist_intULiftCloud_tildeRealULiftCloud_basepoint]
  exact half_lt_dist_intULiftCloud_tildeRealULiftCloud

end RealCloudElements

end Papers.arxiv_2505_23563
