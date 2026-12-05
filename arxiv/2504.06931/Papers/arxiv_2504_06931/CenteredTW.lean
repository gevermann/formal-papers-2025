module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr V. Maslyuchenko, Ziemowit M.
   Wójcicki, "Centered Takagi--van der Waerden functions and their Lipschitz derivatives",
   arXiv:2504.06931 (v1), https://arxiv.org/abs/2504.06931v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Centered Takagi–van der Waerden Functions on Metric Spaces

This module formalizes the construction and fundamental analytic properties of Takagi–van der
Waerden functions centered at a subset `A` of a metric space `X`, under standard Lean axioms.

We first establish the properties of `ε`-dense, `ε`-separated (`Metric.IsSeparatedBy`), and
maximal `ε`-separated subsets in a metric space (and relative to an ambient subset `G ⊆ X`),
including their characterization via infimum distance, Zorn extension from any `ε`-separated seed,
equivalence between maximality and `ε`-density for `ε > 0`, and closedness of `ε`-separated sets.

Given real parameters `a, b, c` and a centering set `A ⊆ X`, we define the concentric open
thickenings `G_n = B(A, c / a^n)` (`twOpenBall`), their closed complements `F_n = G_nᶜ`
(`twComplBall`), and the node sets `T_n = F_n ∪ S_n` (`twNodeSet`) associated with maximal
`(1 / a^n)`-separated subsets `S_n ⊆ G_n`. We construct ascending node sequences `(T_n)_{n ≥ 0}`
recursively whenever `1 ≤ a` and `0 ≤ c`, introduce the centered Takagi–van der Waerden series
`f(x) = ∑' n, b^n d(x, T_n)` together with its partial sums `s_n` and remainders `r_n`, and prove
uniform convergence, continuity, global upper and lower bounds, vanishing of `r_n` outside `G_n`,
and the `b^n / (b - 1)`-Lipschitz bound on `s_n`.

## Main declarations

* `Papers.arxiv_2504_06931.IsEpsDense`: `ε`-density predicate `∀ x, ∃ s ∈ S, dist x s < ε`.
* `Papers.arxiv_2504_06931.IsMaxEpsSeparated`, `Papers.arxiv_2504_06931.IsMaxEpsSeparatedIn`:
  maximal `ε`-separated sets in `X` and relative to `G ⊆ X`, with subspace equivalence
  `isMaxEpsSeparatedIn_iff_subtype`.
* `Papers.arxiv_2504_06931.lipschitzWith_one_infDist`,
  `Papers.arxiv_2504_06931.isEpsDense_iff_forall_infEDist_lt`,
  `Papers.arxiv_2504_06931.isEpsDense_iff_forall_infDist_lt`: `1`-Lipschitz property of
  `x ↦ d(x, S)` and infimum-distance characterizations of `ε`-density.
* `Papers.arxiv_2504_06931.exists_isMaxEpsSeparated_superset`,
  `Papers.arxiv_2504_06931.exists_isMaxEpsSeparatedIn_superset`: Zorn extension of `ε`-separated
  sets to maximal `ε`-separated supersets.
* `Papers.arxiv_2504_06931.isMaxEpsSeparated_iff_isEpsDense`,
  `Papers.arxiv_2504_06931.isMaxEpsSeparatedIn_iff_forall_exists_lt`,
  `Papers.arxiv_2504_06931.isClosed_of_isSeparatedBy`: density characterization and closedness of
  `ε`-separated sets for `0 < ε`.
* `Papers.arxiv_2504_06931.twOpenBall`, `Papers.arxiv_2504_06931.twComplBall`,
  `Papers.arxiv_2504_06931.twNodeSet`: concentric thickenings `G_n`, complements `F_n`, and node
  sets `T_n = F_n ∪ S_n`.
* `Papers.arxiv_2504_06931.IsCenteredTWSeq`,
  `Papers.arxiv_2504_06931.IsMonotoneCenteredTWSeq`,
  `Papers.arxiv_2504_06931.centeredTWFun`,
  `Papers.arxiv_2504_06931.centeredTWPartialSum`,
  `Papers.arxiv_2504_06931.centeredTWRemainder`,
  `Papers.arxiv_2504_06931.IsCenteredTW`,
  `Papers.arxiv_2504_06931.IsMonotoneCenteredTW`: centered Takagi–van der Waerden sequences,
  series, partial sums, remainders, and function predicates.
* `Papers.arxiv_2504_06931.exists_isMonotoneCenteredTWSeq`,
  `Papers.arxiv_2504_06931.exists_isMonotoneCenteredTW`,
  `Papers.arxiv_2504_06931.exists_isCenteredTW`: recursive construction of monotone centered
  Takagi–van der Waerden sequences and functions.
* `Papers.arxiv_2504_06931.continuous_centeredTWRemainder`,
  `Papers.arxiv_2504_06931.centeredTWRemainder_le`,
  `Papers.arxiv_2504_06931.centeredTWRemainder_eq_zero_of_mem_twComplBall`,
  `Papers.arxiv_2504_06931.continuous_of_isCenteredTW`,
  `Papers.arxiv_2504_06931.le_of_isCenteredTW`,
  `Papers.arxiv_2504_06931.lipschitzWith_centeredTWPartialSum`,
  `Papers.arxiv_2504_06931.isCenteredTWSeq_continuous_bounds_and_lipschitz`: continuity, uniform
  bounds, exterior vanishing, and partial-sum Lipschitz estimates for centered Takagi–van der
  Waerden functions.
* `Papers.arxiv_2504_06931.exists_monotoneCenteredTW_unitInterval_real`: concrete intended-domain
  witness on `ℝ` centered at `[0, 1]` with parameters `(a, b, c) = (4, 3, 1)`.

## Source correspondence

* Section 3 definitions (`centeredTW.tex`, lines 448–460) — `IsEpsDense`, `Metric.IsSeparatedBy`,
  `IsMaxEpsSeparated`, `IsMaxEpsSeparatedIn`, `isMaxEpsSeparatedIn_iff_subtype`.
* `\label{rem:epsilon_dense_lip}` (Remark 3.1, lines 461–465) — `lipschitzWith_one_infDist`,
  `isEpsDense_iff_forall_infEDist_lt`, `isEpsDense_iff_forall_infDist_lt`.
* Proposition 3.2 (lines 469–473) — `exists_isMaxEpsSeparated_superset`,
  `exists_isMaxEpsSeparatedIn_superset`.
* Proposition 3.3 (lines 480–484) — `isMaxEpsSeparated_iff_isEpsDense`,
  `isMaxEpsSeparatedIn_iff_forall_exists_lt`, `isClosed_of_isSeparatedBy`.
* Centered TW definitions and ascending construction (lines 491–525) — `twOpenBall`, `twComplBall`,
  `twNodeSet`, `IsCenteredTWSeq`, `IsMonotoneCenteredTWSeq`, `centeredTWFun`,
  `centeredTWPartialSum`, `centeredTWRemainder`, `IsCenteredTW`, `IsMonotoneCenteredTW`,
  `isEpsDense_twNodeSet`, `exists_isMonotoneCenteredTWSeq`, `exists_isMonotoneCenteredTW`,
  `exists_isCenteredTW`.
* `\label{prop:TWfunction_is_Lipschitz}` (Proposition 3.4, lines 526–577) —
  `summable_centeredTWTerm`, `centeredTWFun_eq_partialSum_add_remainder`,
  `continuous_centeredTWRemainder`, `centeredTWRemainder_nonneg`, `centeredTWRemainder_le`,
  `centeredTWRemainder_eq_zero_of_mem_twComplBall`, `continuous_of_isCenteredTW`,
  `nonneg_of_isCenteredTW`, `le_of_isCenteredTW`, `lipschitzWith_centeredTWPartialSum`,
  `abs_centeredTWPartialSum_sub_le`, `isCenteredTWSeq_continuous_bounds_and_lipschitz`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_06931

section EpsDenseAndMaxSeparated

variable {X : Type*} [MetricSpace X]

/-- A subset `S` of a metric space `X` is *`ε`-dense* if every point of `X` lies at distance
strictly less than `ε` from some element of `S`. -/
def IsEpsDense (ε : ℝ) (S : Set X) : Prop :=
  ∀ x : X, ∃ s ∈ S, dist x s < ε

lemma isEpsDense_def (ε : ℝ) (S : Set X) :
    IsEpsDense ε S = ∀ x : X, ∃ s ∈ S, dist x s < ε :=
  rfl

@[simp, grind =]
lemma isEpsDense_iff {ε : ℝ} {S : Set X} :
    IsEpsDense ε S ↔ ∀ x : X, ∃ s ∈ S, dist x s < ε :=
  Iff.rfl

/-- A subset `S` of a metric space `X` is *maximal `ε`-separated* if it is maximal with respect to
inclusion among `ε`-separated subsets of `X`. -/
def IsMaxEpsSeparated (ε : ℝ) (S : Set X) : Prop :=
  Maximal (Metric.IsSeparatedBy ε) S

lemma isMaxEpsSeparated_def (ε : ℝ) (S : Set X) :
    IsMaxEpsSeparated ε S = Maximal (Metric.IsSeparatedBy ε) S :=
  rfl

lemma isMaxEpsSeparated_iff {ε : ℝ} {S : Set X} :
    IsMaxEpsSeparated ε S ↔
      Metric.IsSeparatedBy ε S ∧ ∀ ⦃T : Set X⦄, Metric.IsSeparatedBy ε T → S ⊆ T → T = S := by
  rw [IsMaxEpsSeparated, maximal_subset_iff]
  simp only [eq_comm (a := S)]

lemma IsMaxEpsSeparated.isSeparatedBy {ε : ℝ} {S : Set X} (hS : IsMaxEpsSeparated ε S) :
    Metric.IsSeparatedBy ε S :=
  hS.prop

/-- A subset `S` is *maximal `ε`-separated in `G`* if it is maximal with respect to inclusion among
`ε`-separated subsets contained in `G`. -/
def IsMaxEpsSeparatedIn (ε : ℝ) (G S : Set X) : Prop :=
  Maximal (fun T : Set X ↦ T ⊆ G ∧ Metric.IsSeparatedBy ε T) S

lemma isMaxEpsSeparatedIn_def (ε : ℝ) (G S : Set X) :
    IsMaxEpsSeparatedIn ε G S =
      Maximal (fun T : Set X ↦ T ⊆ G ∧ Metric.IsSeparatedBy ε T) S :=
  rfl

lemma isMaxEpsSeparatedIn_iff {ε : ℝ} {G S : Set X} :
    IsMaxEpsSeparatedIn ε G S ↔
      S ⊆ G ∧ Metric.IsSeparatedBy ε S ∧
        ∀ ⦃T : Set X⦄, T ⊆ G → Metric.IsSeparatedBy ε T → S ⊆ T → T = S := by
  rw [IsMaxEpsSeparatedIn, maximal_subset_iff]
  exact ⟨fun ⟨⟨hSG, hS⟩, hmax⟩ ↦ ⟨hSG, hS, fun T hTG hT hST ↦ (hmax ⟨hTG, hT⟩ hST).symm⟩,
    fun ⟨hSG, hS, hmax⟩ ↦ ⟨⟨hSG, hS⟩, fun T ⟨hTG, hT⟩ hST ↦ (hmax hTG hT hST).symm⟩⟩

lemma IsMaxEpsSeparatedIn.subset {ε : ℝ} {G S : Set X} (hS : IsMaxEpsSeparatedIn ε G S) :
    S ⊆ G :=
  hS.prop.1

lemma IsMaxEpsSeparatedIn.isSeparatedBy {ε : ℝ} {G S : Set X} (hS : IsMaxEpsSeparatedIn ε G S) :
    Metric.IsSeparatedBy ε S :=
  hS.prop.2

/-- A subset `S` of `X` is maximal `ε`-separated inside `G` if and only if `S ⊆ G` and its preimage
in the metric subspace `G` is maximal `ε`-separated in `G`. -/
theorem isMaxEpsSeparatedIn_iff_subtype {ε : ℝ} {G S : Set X} :
    IsMaxEpsSeparatedIn ε G S ↔
      S ⊆ G ∧ IsMaxEpsSeparated ε ((Subtype.val : G → X) ⁻¹' S) := by
  rw [isMaxEpsSeparatedIn_iff, isMaxEpsSeparated_iff]
  constructor
  · rintro ⟨hSG, hS, hmax⟩
    refine ⟨hSG, fun x hx y hy hne ↦ hS hx hy (Subtype.coe_ne_coe.mpr hne), ?_⟩
    intro T' hT' hST'
    have hTG : Subtype.val '' T' ⊆ G := Subtype.coe_image_subset G T'
    have hTsep : Metric.IsSeparatedBy ε (Subtype.val '' T') := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact hT' hx hy fun hxy ↦ hne (congrArg Subtype.val hxy)
    have hsub : S ⊆ Subtype.val '' T' := fun s hs ↦
      ⟨⟨s, hSG hs⟩, hST' hs, rfl⟩
    have heq : Subtype.val '' T' = S := hmax hTG hTsep hsub
    refine Set.Subset.antisymm (fun x hx ↦ ?_) hST'
    change x.1 ∈ S
    rw [← heq]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨hSG, hS', hmax'⟩
    have hS : Metric.IsSeparatedBy ε S := fun x hx y hy hne ↦
      hS' (x := ⟨x, hSG hx⟩) hx (y := ⟨y, hSG hy⟩) hy fun h ↦ hne (congrArg Subtype.val h)
    refine ⟨hSG, hS, fun T hTG hT hST ↦ ?_⟩
    have hT' : Metric.IsSeparatedBy ε ((Subtype.val : G → X) ⁻¹' T) :=
      fun x hx y hy hne ↦ hT hx hy (Subtype.coe_ne_coe.mpr hne)
    have hpre : (Subtype.val : G → X) ⁻¹' T = (Subtype.val : G → X) ⁻¹' S :=
      hmax' hT' (Set.preimage_mono hST)
    refine Set.Subset.antisymm (fun t ht ↦ ?_) hST
    have ht' : (⟨t, hTG ht⟩ : G) ∈ (Subtype.val : G → X) ⁻¹' T := ht
    rwa [hpre] at ht'

/-- For every subset `S` of a metric space `X`, the infimum-distance function
`x ↦ Metric.infDist x S` is `1`-Lipschitz. -/
theorem lipschitzWith_one_infDist (S : Set X) :
    LipschitzWith 1 (fun x : X ↦ Metric.infDist x S) :=
  Metric.lipschitz_infDist_pt S

/-- A subset `S` of a metric space `X` is `ε`-dense if and only if
`Metric.infEDist x S < ENNReal.ofReal ε` for every `x : X`. -/
theorem isEpsDense_iff_forall_infEDist_lt {ε : ℝ} {S : Set X} :
    IsEpsDense ε S ↔ ∀ x : X, Metric.infEDist x S < ENNReal.ofReal ε := by
  refine forall_congr' fun x ↦ ?_
  rw [Metric.infEDist_lt_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rw [dist_edist, ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top x s)]

/-- A nonempty subset `S` of a metric space `X` is `ε`-dense if and only if
`Metric.infDist x S < ε` for every `x : X`. -/
theorem isEpsDense_iff_forall_infDist_lt {ε : ℝ} {S : Set X} (hS : S.Nonempty) :
    IsEpsDense ε S ↔ ∀ x : X, Metric.infDist x S < ε := by
  simp_rw [isEpsDense_iff, Metric.infDist_lt_iff hS]

/-- Every `ε`-separated subset `S₀ ⊆ G` of a metric space `X` is contained in a maximal
`ε`-separated subset `S` of `G`. -/
theorem exists_isMaxEpsSeparatedIn_superset {ε : ℝ} {G S₀ : Set X} (hsub : S₀ ⊆ G)
    (hS₀ : Metric.IsSeparatedBy ε S₀) :
    ∃ S : Set X, S₀ ⊆ S ∧ IsMaxEpsSeparatedIn ε G S := by
  let 𝒞 : Set (Set X) := {T : Set X | T ⊆ G ∧ Metric.IsSeparatedBy ε T}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝒞, ∀ T ∈ c, T ⊆ ub := by
    rintro c hc𝒞 hc -
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun T hT ↦ (hc𝒞 hT).1, ?_⟩,
      fun T hT ↦ Set.subset_sUnion_of_mem hT⟩
    rintro x ⟨T₁, hT₁, hx⟩ y ⟨T₂, hT₂, hy⟩ hne
    rcases hc.total hT₁ hT₂ with h12 | h21
    · exact (hc𝒞 hT₂).2 (h12 hx) hy hne
    · exact (hc𝒞 hT₁).2 hx (h21 hy) hne
  exact zorn_subset_nonempty 𝒞 hchain S₀ ⟨hsub, hS₀⟩

/-- Every `ε`-separated subset `S₀` of a metric space `X` is contained in a maximal `ε`-separated
subset `S` of `X`. -/
theorem exists_isMaxEpsSeparated_superset {ε : ℝ} {S₀ : Set X}
    (hS₀ : Metric.IsSeparatedBy ε S₀) :
    ∃ S : Set X, S₀ ⊆ S ∧ IsMaxEpsSeparated ε S := by
  obtain ⟨S, hS₀S, hmax⟩ := exists_isMaxEpsSeparatedIn_superset (Set.subset_univ S₀) hS₀
  refine ⟨S, hS₀S, hmax.isSeparatedBy, fun T hT hST ↦ ?_⟩
  exact hmax.le_of_ge ⟨Set.subset_univ T, hT⟩ hST

/-- For `0 < ε`, an `ε`-separated subset `S` of a metric space `X` is maximal `ε`-separated if and
only if `S` is `ε`-dense in `X`. -/
theorem isMaxEpsSeparated_iff_isEpsDense {ε : ℝ} (hε : 0 < ε) {S : Set X}
    (hS : Metric.IsSeparatedBy ε S) :
    IsMaxEpsSeparated ε S ↔ IsEpsDense ε S := by
  constructor
  · intro hmax x
    by_cases hx : x ∈ S
    · exact ⟨x, hx, by simpa using hε⟩
    · by_contra hnot
      push Not at hnot
      have hins : Metric.IsSeparatedBy ε (insert x S) :=
        (Metric.isSeparatedBy_insert_of_notMem hx).mpr ⟨hS, hnot⟩
      exact hx (hmax.mem_of_prop_insert hins)
  · intro hdense
    refine ⟨hS, fun T hT hST x hxT ↦ ?_⟩
    obtain ⟨s, hsS, hdist⟩ := hdense x
    by_contra hxs
    exact (hT hxT (hST hsS) (fun h ↦ hxs (h ▸ hsS))).not_gt hdist

/-- For `0 < ε`, an `ε`-separated subset `S ⊆ G` is maximal `ε`-separated in `G` if and only if
every point of `G` lies at distance strictly less than `ε` from some element of `S`. -/
theorem isMaxEpsSeparatedIn_iff_forall_exists_lt {ε : ℝ} (hε : 0 < ε) {G S : Set X}
    (hSG : S ⊆ G) (hS : Metric.IsSeparatedBy ε S) :
    IsMaxEpsSeparatedIn ε G S ↔ ∀ x ∈ G, ∃ s ∈ S, dist x s < ε := by
  have hS' : Metric.IsSeparatedBy ε ((Subtype.val : G → X) ⁻¹' S) :=
    fun x hx y hy hne ↦ hS hx hy (Subtype.coe_ne_coe.mpr hne)
  rw [isMaxEpsSeparatedIn_iff_subtype, and_iff_right hSG,
    isMaxEpsSeparated_iff_isEpsDense hε hS', isEpsDense_iff]
  constructor
  · intro h x hxG
    obtain ⟨⟨s, hsG⟩, hsS, hdist⟩ := h ⟨x, hxG⟩
    exact ⟨s, hsS, hdist⟩
  · intro h ⟨x, hxG⟩
    obtain ⟨s, hsS, hdist⟩ := h x hxG
    exact ⟨⟨s, hSG hsS⟩, hsS, hdist⟩

/-- Every `ε`-separated subset of a metric space with `0 < ε` is closed. -/
theorem isClosed_of_isSeparatedBy {ε : ℝ} (hε : 0 < ε) {S : Set X}
    (hS : Metric.IsSeparatedBy ε S) :
    IsClosed S := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  by_cases hxeq : x = s
  · exact hxeq ▸ hs
  · have hpos : 0 < min (dist x s) (ε / 2) := lt_min (dist_pos.mpr hxeq) (half_pos hε)
    obtain ⟨t, ht, hxt⟩ := Metric.mem_closure_iff.mp hx _ hpos
    have hts : t ≠ s := fun h ↦ (lt_min_iff.mp (h ▸ hxt)).1.false
    have hsep : ε ≤ dist s t := hS hs ht hts.symm
    have htri : dist s t ≤ dist x s + dist x t := by
      rw [dist_comm x s]
      exact dist_triangle s x t
    linarith [(lt_min_iff.mp hxt).2]

end EpsDenseAndMaxSeparated

section CenteredTWConstruction

variable {X : Type*} [MetricSpace X]

/-- The `n`-th open thickening `G_n = B(A, c / a^n)` around a subset `A ⊆ X`. -/
noncomputable def twOpenBall (c a : ℝ) (A : Set X) (n : ℕ) : Set X :=
  Metric.thickening (c / a ^ n) A

lemma twOpenBall_def (c a : ℝ) (A : Set X) (n : ℕ) :
    twOpenBall c a A n = Metric.thickening (c / a ^ n) A :=
  rfl

/-- The `n`-th exterior closed set `F_n = (B(A, c / a^n))ᶜ` associated with `A ⊆ X`. -/
noncomputable def twComplBall (c a : ℝ) (A : Set X) (n : ℕ) : Set X :=
  (twOpenBall c a A n)ᶜ

lemma twComplBall_def (c a : ℝ) (A : Set X) (n : ℕ) :
    twComplBall c a A n = (twOpenBall c a A n)ᶜ :=
  rfl

/-- The `n`-th node set `T_n = F_n ∪ S_n` of a centered Takagi–van der Waerden construction. -/
noncomputable def twNodeSet (c a : ℝ) (A : Set X) (S : ℕ → Set X) (n : ℕ) : Set X :=
  twComplBall c a A n ∪ S n

lemma twNodeSet_def (c a : ℝ) (A : Set X) (S : ℕ → Set X) (n : ℕ) :
    twNodeSet c a A S n = twComplBall c a A n ∪ S n :=
  rfl

@[simp, grind =]
lemma twOpenBall_empty (c a : ℝ) (n : ℕ) :
    twOpenBall c a (∅ : Set X) n = ∅ :=
  Metric.thickening_empty _

@[simp, grind =]
lemma twComplBall_empty (c a : ℝ) (n : ℕ) :
    twComplBall c a (∅ : Set X) n = Set.univ := by
  simp [twComplBall]

@[simp, grind =]
lemma compl_twComplBall (c a : ℝ) (A : Set X) (n : ℕ) :
    (twComplBall c a A n)ᶜ = twOpenBall c a A n :=
  compl_compl _

lemma mem_twOpenBall_iff {c a : ℝ} {A : Set X} {n : ℕ} {x : X} :
    x ∈ twOpenBall c a A n ↔ ∃ y ∈ A, dist x y < c / a ^ n :=
  Metric.mem_thickening_iff

lemma mem_twOpenBall_iff_infEDist_lt {c a : ℝ} {A : Set X} {n : ℕ} {x : X} :
    x ∈ twOpenBall c a A n ↔ Metric.infEDist x A < ENNReal.ofReal (c / a ^ n) :=
  Metric.mem_thickening_iff_infEDist_lt

lemma mem_twOpenBall_iff_infDist_lt {c a : ℝ} {A : Set X} {n : ℕ} {x : X} (hA : A.Nonempty) :
    x ∈ twOpenBall c a A n ↔ Metric.infDist x A < c / a ^ n :=
  Metric.mem_thickening_iff_infDist_lt hA

@[simp, grind =]
lemma mem_twComplBall_iff {c a : ℝ} {A : Set X} {n : ℕ} {x : X} :
    x ∈ twComplBall c a A n ↔ x ∉ twOpenBall c a A n :=
  Iff.rfl

lemma mem_twComplBall_iff_forall_le_dist {c a : ℝ} {A : Set X} {n : ℕ} {x : X} :
    x ∈ twComplBall c a A n ↔ ∀ y ∈ A, c / a ^ n ≤ dist x y := by
  rw [mem_twComplBall_iff, mem_twOpenBall_iff]
  push Not
  rfl

lemma le_dist_of_mem_twComplBall {c a : ℝ} {A : Set X} {n : ℕ} {x t : X} (hx : x ∈ A)
    (ht : t ∈ twComplBall c a A n) :
    c / a ^ n ≤ dist t x :=
  mem_twComplBall_iff_forall_le_dist.mp ht x hx

lemma mem_twNodeSet_iff {c a : ℝ} {A : Set X} {S : ℕ → Set X} {n : ℕ} {x : X} :
    x ∈ twNodeSet c a A S n ↔ x ∈ twComplBall c a A n ∨ x ∈ S n :=
  Iff.rfl

@[simp]
lemma subset_twNodeSet_left (c a : ℝ) (A : Set X) (S : ℕ → Set X) (n : ℕ) :
    twComplBall c a A n ⊆ twNodeSet c a A S n :=
  Set.subset_union_left

@[simp]
lemma subset_twNodeSet_right (c a : ℝ) (A : Set X) (S : ℕ → Set X) (n : ℕ) :
    S n ⊆ twNodeSet c a A S n :=
  Set.subset_union_right

/-- Every `n`-th generalized ball `twOpenBall c a A n` is an open subset of `X`. -/
theorem isOpen_twOpenBall (c a : ℝ) (A : Set X) (n : ℕ) :
    IsOpen (twOpenBall c a A n) :=
  Metric.isOpen_thickening

/-- Every `n`-th exterior complement `twComplBall c a A n` is a closed subset of `X`. -/
theorem isClosed_twComplBall (c a : ℝ) (A : Set X) (n : ℕ) :
    IsClosed (twComplBall c a A n) :=
  (isOpen_twOpenBall c a A n).isClosed_compl

/-- When `0 < c` and `0 < a`, the centering set `A` is contained in `twOpenBall c a A n` for all
`n : ℕ`. -/
theorem subset_twOpenBall {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (A : Set X) (n : ℕ) :
    A ⊆ twOpenBall c a A n := fun x hx ↦
  mem_twOpenBall_iff.mpr ⟨x, hx, by simpa using div_pos hc (pow_pos ha n)⟩

/-- When `1 ≤ a` and `0 ≤ c`, the sequence `n ↦ twOpenBall c a A n` is antitone. -/
theorem twOpenBall_antitone {c a : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (A : Set X) :
    Antitone (twOpenBall c a A) := by
  intro m n hmn
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  apply Metric.thickening_mono
  exact div_le_div_of_nonneg_left hc (pow_pos ha_pos m) (pow_le_pow_right₀ ha hmn)

/-- When `1 ≤ a` and `0 ≤ c`, the sequence `n ↦ twComplBall c a A n` is monotone. -/
theorem twComplBall_monotone {c a : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (A : Set X) :
    Monotone (twComplBall c a A) :=
  fun _ _ hmn ↦ compl_subset_compl.mpr (twOpenBall_antitone ha hc A hmn)

/-- Predicate asserting that `(S n)_{n ∈ ℕ}` is a sequence of maximal `(1 / a^n)`-separated subsets
in `G_n = twOpenBall c a A n`. -/
def IsCenteredTWSeq (a c : ℝ) (A : Set X) (S : ℕ → Set X) : Prop :=
  ∀ n : ℕ, IsMaxEpsSeparatedIn (1 / a ^ n) (twOpenBall c a A n) (S n)

lemma isCenteredTWSeq_def (a c : ℝ) (A : Set X) (S : ℕ → Set X) :
    IsCenteredTWSeq a c A S =
      ∀ n : ℕ, IsMaxEpsSeparatedIn (1 / a ^ n) (twOpenBall c a A n) (S n) :=
  rfl

@[grind =]
lemma isCenteredTWSeq_iff {a c : ℝ} {A : Set X} {S : ℕ → Set X} :
    IsCenteredTWSeq a c A S ↔
      ∀ n : ℕ, IsMaxEpsSeparatedIn (1 / a ^ n) (twOpenBall c a A n) (S n) :=
  Iff.rfl

/-- Predicate asserting that `(S n)_{n ∈ ℕ}` is a centered Takagi–van der Waerden separation
sequence whose associated node sets `T_n = F_n ∪ S_n` form an ascending chain. -/
def IsMonotoneCenteredTWSeq (a c : ℝ) (A : Set X) (S : ℕ → Set X) : Prop :=
  IsCenteredTWSeq a c A S ∧ Monotone (twNodeSet c a A S)

lemma isMonotoneCenteredTWSeq_def (a c : ℝ) (A : Set X) (S : ℕ → Set X) :
    IsMonotoneCenteredTWSeq a c A S =
      (IsCenteredTWSeq a c A S ∧ Monotone (twNodeSet c a A S)) :=
  rfl

@[grind =]
lemma isMonotoneCenteredTWSeq_iff {a c : ℝ} {A : Set X} {S : ℕ → Set X} :
    IsMonotoneCenteredTWSeq a c A S ↔
      IsCenteredTWSeq a c A S ∧ Monotone (twNodeSet c a A S) :=
  Iff.rfl

lemma IsMonotoneCenteredTWSeq.isCenteredTWSeq {a c : ℝ} {A : Set X} {S : ℕ → Set X}
    (hS : IsMonotoneCenteredTWSeq a c A S) :
    IsCenteredTWSeq a c A S :=
  hS.1

lemma IsMonotoneCenteredTWSeq.monotone {a c : ℝ} {A : Set X} {S : ℕ → Set X}
    (hS : IsMonotoneCenteredTWSeq a c A S) :
    Monotone (twNodeSet c a A S) :=
  hS.2

/-- The centered Takagi–van der Waerden series `f(x) = ∑' n, b^n * d(x, T_n)` associated with a
sequence of subsets `S : ℕ → Set X`. -/
noncomputable def centeredTWFun (a b c : ℝ) (A : Set X) (S : ℕ → Set X) (x : X) : ℝ :=
  ∑' n : ℕ, b ^ n * Metric.infDist x (twNodeSet c a A S n)

lemma centeredTWFun_def (a b c : ℝ) (A : Set X) (S : ℕ → Set X) (x : X) :
    centeredTWFun a b c A S x = ∑' n : ℕ, b ^ n * Metric.infDist x (twNodeSet c a A S n) :=
  rfl

/-- The `n`-th partial sum `s_n(x) = ∑ k ∈ Finset.range n, b^k * d(x, T_k)` of a centered
Takagi–van der Waerden series. -/
noncomputable def centeredTWPartialSum (a b c : ℝ) (A : Set X) (S : ℕ → Set X) (n : ℕ)
    (x : X) : ℝ :=
  ∑ k ∈ Finset.range n, b ^ k * Metric.infDist x (twNodeSet c a A S k)

lemma centeredTWPartialSum_def (a b c : ℝ) (A : Set X) (S : ℕ → Set X) (n : ℕ) (x : X) :
    centeredTWPartialSum a b c A S n x =
      ∑ k ∈ Finset.range n, b ^ k * Metric.infDist x (twNodeSet c a A S k) :=
  rfl

/-- The `n`-th remainder `r_n(x) = ∑' k, b^(n + k) * d(x, T_{n + k})` of a centered Takagi–van der
Waerden series. -/
noncomputable def centeredTWRemainder (a b c : ℝ) (A : Set X) (S : ℕ → Set X) (n : ℕ)
    (x : X) : ℝ :=
  ∑' k : ℕ, b ^ (n + k) * Metric.infDist x (twNodeSet c a A S (n + k))

lemma centeredTWRemainder_def (a b c : ℝ) (A : Set X) (S : ℕ → Set X) (n : ℕ) (x : X) :
    centeredTWRemainder a b c A S n x =
      ∑' k : ℕ, b ^ (n + k) * Metric.infDist x (twNodeSet c a A S (n + k)) :=
  rfl

/-- Predicate asserting that `f : X → ℝ` is a Takagi–van der Waerden function of type `(a, b, c)`
centered at `A`. -/
def IsCenteredTW (a b c : ℝ) (A : Set X) (f : X → ℝ) : Prop :=
  ∃ S : ℕ → Set X, IsCenteredTWSeq a c A S ∧ f = centeredTWFun a b c A S

lemma isCenteredTW_def (a b c : ℝ) (A : Set X) (f : X → ℝ) :
    IsCenteredTW a b c A f =
      ∃ S : ℕ → Set X, IsCenteredTWSeq a c A S ∧ f = centeredTWFun a b c A S :=
  rfl

@[grind =]
lemma isCenteredTW_iff {a b c : ℝ} {A : Set X} {f : X → ℝ} :
    IsCenteredTW a b c A f ↔
      ∃ S : ℕ → Set X, IsCenteredTWSeq a c A S ∧ f = centeredTWFun a b c A S :=
  Iff.rfl

/-- Predicate asserting that `f : X → ℝ` is a Takagi–van der Waerden function of monotone type
`(a, b, c)` centered at `A`. -/
def IsMonotoneCenteredTW (a b c : ℝ) (A : Set X) (f : X → ℝ) : Prop :=
  ∃ S : ℕ → Set X, IsMonotoneCenteredTWSeq a c A S ∧ f = centeredTWFun a b c A S

lemma isMonotoneCenteredTW_def (a b c : ℝ) (A : Set X) (f : X → ℝ) :
    IsMonotoneCenteredTW a b c A f =
      ∃ S : ℕ → Set X, IsMonotoneCenteredTWSeq a c A S ∧ f = centeredTWFun a b c A S :=
  rfl

@[grind =]
lemma isMonotoneCenteredTW_iff {a b c : ℝ} {A : Set X} {f : X → ℝ} :
    IsMonotoneCenteredTW a b c A f ↔
      ∃ S : ℕ → Set X, IsMonotoneCenteredTWSeq a c A S ∧ f = centeredTWFun a b c A S :=
  Iff.rfl

/-- Every centered Takagi–van der Waerden function of monotone type `(a, b, c)` is a centered
Takagi–van der Waerden function of type `(a, b, c)`. -/
theorem IsMonotoneCenteredTW.isCenteredTW {a b c : ℝ} {A : Set X} {f : X → ℝ}
    (hf : IsMonotoneCenteredTW a b c A f) :
    IsCenteredTW a b c A f := by
  rcases hf with ⟨S, hS, rfl⟩
  exact ⟨S, hS.isCenteredTWSeq, rfl⟩

@[simp, grind =]
lemma centeredTWPartialSum_zero (a b c : ℝ) (A : Set X) (S : ℕ → Set X) (x : X) :
    centeredTWPartialSum a b c A S 0 x = 0 := by
  simp [centeredTWPartialSum]

lemma centeredTWPartialSum_succ (a b c : ℝ) (A : Set X) (S : ℕ → Set X) (n : ℕ) (x : X) :
    centeredTWPartialSum a b c A S (n + 1) x =
      centeredTWPartialSum a b c A S n x + b ^ n * Metric.infDist x (twNodeSet c a A S n) :=
  Finset.sum_range_succ _ n

@[simp, grind =]
lemma centeredTWRemainder_zero (a b c : ℝ) (A : Set X) (S : ℕ → Set X) :
    centeredTWRemainder a b c A S 0 = centeredTWFun a b c A S := by
  ext x
  simp [centeredTWRemainder, centeredTWFun]

/-- For any centered Takagi–van der Waerden sequence `S`, the intersection `T_n ∩ G_n` recovers
`S_n`. -/
theorem twNodeSet_inter_twOpenBall {a c : ℝ} {A : Set X} {S : ℕ → Set X}
    (hS : IsCenteredTWSeq a c A S) (n : ℕ) :
    twNodeSet c a A S n ∩ twOpenBall c a A n = S n := by
  rw [twNodeSet, Set.union_inter_distrib_right, twComplBall, Set.compl_inter_self, Set.empty_union,
    Set.inter_eq_self_of_subset_left (hS n).subset]

/-- If `0 < a`, `S` is a centered Takagi–van der Waerden sequence, and `x ∈ G_n`, then there exists
`s ∈ S n` with `dist x s < 1 / a ^ n`. -/
theorem exists_dist_lt_of_mem_twOpenBall {a c : ℝ} (ha : 0 < a) {A : Set X} {S : ℕ → Set X}
    (hS : IsCenteredTWSeq a c A S) {n : ℕ} {x : X} (hx : x ∈ twOpenBall c a A n) :
    ∃ s ∈ S n, dist x s < 1 / a ^ n := by
  have hε : 0 < 1 / a ^ n := one_div_pos.mpr (pow_pos ha n)
  exact (isMaxEpsSeparatedIn_iff_forall_exists_lt hε (hS n).subset (hS n).isSeparatedBy).mp
    (hS n) x hx

/-- If `0 < a`, `S` is a centered Takagi–van der Waerden sequence, and `x ∈ G_n`, then
`Metric.infDist x (S n) < 1 / a ^ n`. -/
theorem infDist_lt_of_mem_twOpenBall {a c : ℝ} (ha : 0 < a) {A : Set X} {S : ℕ → Set X}
    (hS : IsCenteredTWSeq a c A S) {n : ℕ} {x : X} (hx : x ∈ twOpenBall c a A n) :
    Metric.infDist x (S n) < 1 / a ^ n := by
  obtain ⟨s, hs, hdist⟩ := exists_dist_lt_of_mem_twOpenBall ha hS hx
  exact (Metric.infDist_le_dist_of_mem hs).trans_lt hdist

/-- For `0 < a` and any centered Takagi–van der Waerden sequence `S`, every node set
`T_n = twNodeSet c a A S n` is `(1 / a ^ n)`-dense in `X`. -/
theorem isEpsDense_twNodeSet {a c : ℝ} (ha : 0 < a) {A : Set X} {S : ℕ → Set X}
    (hS : IsCenteredTWSeq a c A S) (n : ℕ) :
    IsEpsDense (1 / a ^ n) (twNodeSet c a A S n) := by
  intro x
  by_cases hx : x ∈ twOpenBall c a A n
  · obtain ⟨s, hs, hdist⟩ := exists_dist_lt_of_mem_twOpenBall ha hS hx
    exact ⟨s, subset_twNodeSet_right c a A S n hs, hdist⟩
  · refine ⟨x, subset_twNodeSet_left c a A S n hx, ?_⟩
    simpa using one_div_pos.mpr (pow_pos ha n)

/-- On a nonempty metric space `X` with `0 < a`, every node set `twNodeSet c a A S n` of a centered
Takagi–van der Waerden sequence is nonempty. -/
theorem twNodeSet_nonempty [Nonempty X] {a c : ℝ} (ha : 0 < a) {A : Set X} {S : ℕ → Set X}
    (hS : IsCenteredTWSeq a c A S) (n : ℕ) :
    (twNodeSet c a A S n).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨t, ht, -⟩ := isEpsDense_twNodeSet ha hS n x
  exact ⟨t, ht⟩

/-- For `0 < a` and any centered Takagi–van der Waerden sequence `S`, every point `x : X` satisfies
`Metric.infDist x (twNodeSet c a A S n) < 1 / a ^ n`. -/
theorem infDist_twNodeSet_lt {a c : ℝ} (ha : 0 < a) {A : Set X} {S : ℕ → Set X}
    (hS : IsCenteredTWSeq a c A S) (n : ℕ) (x : X) :
    Metric.infDist x (twNodeSet c a A S n) < 1 / a ^ n := by
  obtain ⟨t, ht, hdist⟩ := isEpsDense_twNodeSet ha hS n x
  exact (Metric.infDist_le_dist_of_mem ht).trans_lt hdist

/-- For `0 < a` and any centered Takagi–van der Waerden sequence `S`, every node set
`twNodeSet c a A S n` is closed in `X`. -/
theorem isClosed_twNodeSet {a c : ℝ} (ha : 0 < a) {A : Set X} {S : ℕ → Set X}
    (hS : IsCenteredTWSeq a c A S) (n : ℕ) :
    IsClosed (twNodeSet c a A S n) := by
  have hε : 0 < 1 / a ^ n := one_div_pos.mpr (pow_pos ha n)
  exact (isClosed_twComplBall c a A n).union (isClosed_of_isSeparatedBy hε (hS n).isSeparatedBy)

/-- Whenever `1 ≤ a` and `0 ≤ c`, every subset `A ⊆ X` admits a monotone centered Takagi–van der
Waerden sequence `S : ℕ → Set X` with ascending node sets `T_0 ⊆ T_1 ⊆ ⋯`. -/
theorem exists_isMonotoneCenteredTWSeq {a c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (A : Set X) :
    ∃ S : ℕ → Set X, IsMonotoneCenteredTWSeq a c A S := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  let StepType (n : ℕ) :=
    {T : Set X // IsMaxEpsSeparatedIn (1 / a ^ n) (twOpenBall c a A n) T}
  have h0 : ∃ T : Set X, ∅ ⊆ T ∧ IsMaxEpsSeparatedIn (1 / a ^ 0) (twOpenBall c a A 0) T :=
    exists_isMaxEpsSeparatedIn_superset (Set.empty_subset _) .empty
  let base : StepType 0 := ⟨Classical.choose h0, (Classical.choose_spec h0).2⟩
  have hstep : ∀ (n : ℕ) (Sn : StepType n),
      ∃ T : Set X, Sn.1 ∩ twOpenBall c a A (n + 1) ⊆ T ∧
        IsMaxEpsSeparatedIn (1 / a ^ (n + 1)) (twOpenBall c a A (n + 1)) T := by
    intro n Sn
    have hle : 1 / a ^ (n + 1) ≤ 1 / a ^ n :=
      one_div_le_one_div_of_le (pow_pos ha_pos n) (pow_le_pow_right₀ ha (Nat.le_succ n))
    have hsep : Metric.IsSeparatedBy (1 / a ^ (n + 1)) (Sn.1 ∩ twOpenBall c a A (n + 1)) :=
      (Sn.2.isSeparatedBy.subset Set.inter_subset_left).anti hle
    exact exists_isMaxEpsSeparatedIn_superset Set.inter_subset_right hsep
  let seq : ∀ n : ℕ, StepType n :=
    Nat.rec base fun n Sn ↦ ⟨Classical.choose (hstep n Sn), (Classical.choose_spec (hstep n Sn)).2⟩
  refine ⟨fun n ↦ (seq n).1, ⟨fun n ↦ (seq n).2, monotone_nat_of_le_succ fun n x hx ↦ ?_⟩⟩
  have hsub : (seq n).1 ∩ twOpenBall c a A (n + 1) ⊆ (seq (n + 1)).1 :=
    (Classical.choose_spec (hstep n (seq n))).1
  rcases hx with hxF | hxS
  · exact Or.inl (twComplBall_monotone ha hc A (Nat.le_succ n) hxF)
  · by_cases hxG : x ∈ twOpenBall c a A (n + 1)
    · exact Or.inr (hsub ⟨hxS, hxG⟩)
    · exact Or.inl hxG

/-- Whenever `1 ≤ a` and `0 ≤ c`, there exists a Takagi–van der Waerden function of monotone type
`(a, b, c)` centered at `A`. -/
theorem exists_isMonotoneCenteredTW {a b c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (A : Set X) :
    ∃ f : X → ℝ, IsMonotoneCenteredTW a b c A f := by
  obtain ⟨S, hS⟩ := exists_isMonotoneCenteredTWSeq ha hc A
  exact ⟨centeredTWFun a b c A S, S, hS, rfl⟩

/-- Whenever `1 ≤ a` and `0 ≤ c`, there exists a Takagi–van der Waerden function of type
`(a, b, c)` centered at `A`. -/
theorem exists_isCenteredTW {a b c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (A : Set X) :
    ∃ f : X → ℝ, IsCenteredTW a b c A f := by
  obtain ⟨f, hf⟩ := exists_isMonotoneCenteredTW (b := b) ha hc A
  exact ⟨f, hf.isCenteredTW⟩

end CenteredTWConstruction

section AnalyticProperties

variable {X : Type*} [MetricSpace X]

private lemma term_le_div_pow {a b c : ℝ} (hb : 0 ≤ b) (ha : 0 < a) {A : Set X} {S : ℕ → Set X}
    (hS : IsCenteredTWSeq a c A S) (k : ℕ) (x : X) :
    b ^ k * Metric.infDist x (twNodeSet c a A S k) ≤ (b / a) ^ k := by
  calc
    b ^ k * Metric.infDist x (twNodeSet c a A S k)
      ≤ b ^ k * (1 / a ^ k) :=
        mul_le_mul_of_nonneg_left (infDist_twNodeSet_lt ha hS k x).le (pow_nonneg hb k)
    _ = (b / a) ^ k := by rw [mul_one_div, div_pow]

/-- For `1 ≤ b < a` and a centered Takagi–van der Waerden sequence `S`, the series
`∑' k, b^k * d(x, T_k)` is summable at every point `x : X`. -/
theorem summable_centeredTWTerm {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a) {A : Set X}
    {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) (x : X) :
    Summable fun k : ℕ ↦ b ^ k * Metric.infDist x (twNodeSet c a A S k) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have ha : 0 < a := hb0.trans_lt hab
  have hgeom : Summable fun k : ℕ ↦ (b / a) ^ k :=
    summable_geometric_of_lt_one (div_nonneg hb0 ha.le) ((div_lt_one ha).mpr hab)
  exact Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hb0 k) Metric.infDist_nonneg)
    (fun k ↦ term_le_div_pow hb0 ha hS k x)
    hgeom

private lemma summable_centeredTWRemainderTerm {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a)
    {A : Set X} {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) (n : ℕ) (x : X) :
    Summable fun k : ℕ ↦ b ^ (n + k) * Metric.infDist x (twNodeSet c a A S (n + k)) := by
  have h := (summable_nat_add_iff n).mpr (summable_centeredTWTerm hb hab hS x)
  simpa only [add_comm] using h

/-- Decomposition of a centered Takagi–van der Waerden function into its `n`-th partial sum `s_n`
and `n`-th remainder `r_n`. -/
theorem centeredTWFun_eq_partialSum_add_remainder {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a)
    {A : Set X} {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) (n : ℕ) (x : X) :
    centeredTWFun a b c A S x =
      centeredTWPartialSum a b c A S n x + centeredTWRemainder a b c A S n x := by
  rw [centeredTWFun, centeredTWPartialSum, centeredTWRemainder,
    ← (summable_centeredTWTerm hb hab hS x).sum_add_tsum_nat_add n]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [add_comm k n]

/-- One-step peel identity `r_n(x) = b^n * d(x, T_n) + r_{n+1}(x)` for the `n`-th remainder. -/
theorem centeredTWRemainder_eq_term_add_succ {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a)
    {A : Set X} {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) (n : ℕ) (x : X) :
    centeredTWRemainder a b c A S n x =
      b ^ n * Metric.infDist x (twNodeSet c a A S n) +
        centeredTWRemainder a b c A S (n + 1) x := by
  rw [centeredTWRemainder, (summable_centeredTWRemainderTerm hb hab hS n x).tsum_eq_zero_add,
    Nat.add_zero]
  congr 1
  rw [centeredTWRemainder]
  refine tsum_congr fun k ↦ ?_
  have hk : n + (k + 1) = n + 1 + k := by omega
  rw [hk]

/-- Three-part decomposition `f(x) = s_n(x) + b^n * d(x, T_n) + r_{n+1}(x)`. -/
theorem centeredTWFun_eq_partialSum_add_term_add_remainder_succ {a b c : ℝ} (hb : 1 ≤ b)
    (hab : b < a) {A : Set X} {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) (n : ℕ) (x : X) :
    centeredTWFun a b c A S x =
      centeredTWPartialSum a b c A S n x + b ^ n * Metric.infDist x (twNodeSet c a A S n) +
        centeredTWRemainder a b c A S (n + 1) x := by
  rw [centeredTWFun_eq_partialSum_add_remainder hb hab hS n x,
    centeredTWRemainder_eq_term_add_succ hb hab hS n x, add_assoc]

/-- For `1 ≤ b`, the `n`-th remainder `r_n(x)` is nonnegative at every point `x : X`. -/
theorem centeredTWRemainder_nonneg {a b c : ℝ} (hb : 1 ≤ b) {A : Set X} {S : ℕ → Set X}
    (n : ℕ) (x : X) :
    0 ≤ centeredTWRemainder a b c A S n x :=
  tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (zero_le_one.trans hb) (n + k)) Metric.infDist_nonneg

/-- The `n`-th remainder `r_n(x)` bounds its leading term `b^n * d(x, T_n)` from above. -/
theorem centeredTWRemainder_ge_term {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a) {A : Set X}
    {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) (n : ℕ) (x : X) :
    b ^ n * Metric.infDist x (twNodeSet c a A S n) ≤ centeredTWRemainder a b c A S n x := by
  rw [centeredTWRemainder_eq_term_add_succ hb hab hS n x]
  exact le_add_of_nonneg_right (centeredTWRemainder_nonneg hb (n + 1) x)

/-- For `1 ≤ b < a` and any centered Takagi–van der Waerden sequence `S`, the `n`-th remainder
function `r_n` is continuous on `X`. -/
theorem continuous_centeredTWRemainder {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a) {A : Set X}
    {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) (n : ℕ) :
    Continuous (centeredTWRemainder a b c A S n) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have ha : 0 < a := hb0.trans_lt hab
  have hu : Summable fun k : ℕ ↦ (b / a) ^ (n + k) := by
    have hgeom := summable_geometric_of_lt_one (div_nonneg hb0 ha.le) ((div_lt_one ha).mpr hab)
    simpa only [add_comm] using (summable_nat_add_iff n).mpr hgeom
  refine continuous_tsum (fun k ↦ continuous_const.mul (Metric.continuous_infDist_pt _)) hu ?_
  intro k x
  have hnonneg : 0 ≤ b ^ (n + k) * Metric.infDist x (twNodeSet c a A S (n + k)) :=
    mul_nonneg (pow_nonneg hb0 (n + k)) Metric.infDist_nonneg
  rw [Real.norm_of_nonneg hnonneg]
  exact term_le_div_pow hb0 ha hS (n + k) x

/-- For `1 ≤ b < a` and any centered Takagi–van der Waerden sequence `S`, the `n`-th remainder
satisfies `r_n(x) ≤ b^n / ((a - b) * a^(n - 1))` (with integer exponent `(n : ℤ) - 1`). -/
theorem centeredTWRemainder_le {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a) {A : Set X}
    {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) (n : ℕ) (x : X) :
    centeredTWRemainder a b c A S n x ≤ b ^ n / ((a - b) * a ^ ((n : ℤ) - 1)) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have ha : 0 < a := hb0.trans_lt hab
  have hr0 : 0 ≤ b / a := div_nonneg hb0 ha.le
  have hr1 : b / a < 1 := (div_lt_one ha).mpr hab
  have hgeom : Summable fun k : ℕ ↦ (b / a) ^ n * (b / a) ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left ((b / a) ^ n)
  have htsum_le :
      centeredTWRemainder a b c A S n x ≤ ∑' k : ℕ, (b / a) ^ n * (b / a) ^ k := by
    refine (summable_centeredTWRemainderTerm hb hab hS n x).tsum_le_tsum (fun k ↦ ?_) hgeom
    rw [← pow_add]
    exact term_le_div_pow hb0 ha hS (n + k) x
  have hsum_eq :
      (∑' k : ℕ, (b / a) ^ n * (b / a) ^ k) = b ^ n / ((a - b) * a ^ ((n : ℤ) - 1)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, zpow_sub₀ ha.ne', zpow_natCast, zpow_one,
      div_pow]
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab.ne'
    have han : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
  exact htsum_le.trans_eq hsum_eq

/-- Natural-exponent specialization `r_{n+1}(x) ≤ b^(n + 1) / ((a - b) * a^n)`. -/
theorem centeredTWRemainder_succ_le {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a) {A : Set X}
    {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) (n : ℕ) (x : X) :
    centeredTWRemainder a b c A S (n + 1) x ≤ b ^ (n + 1) / ((a - b) * a ^ n) := by
  simpa using centeredTWRemainder_le hb hab hS (n + 1) x

/-- When `1 ≤ b < a` and `0 < c`, the `n`-th remainder `r_n(x)` vanishes at every point `x` in the
exterior set `F_n = twComplBall c a A n`. -/
theorem centeredTWRemainder_eq_zero_of_mem_twComplBall {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a)
    (hc : 0 < c) {A : Set X} {S : ℕ → Set X} {n : ℕ} {x : X} (hx : x ∈ twComplBall c a A n) :
    centeredTWRemainder a b c A S n x = 0 := by
  have ha : 1 ≤ a := hb.trans hab.le
  have hzero : ∀ k : ℕ, b ^ (n + k) * Metric.infDist x (twNodeSet c a A S (n + k)) = 0 := by
    intro k
    have hxk : x ∈ twComplBall c a A (n + k) :=
      twComplBall_monotone ha hc.le A (Nat.le_add_right n k) hx
    rw [Metric.infDist_zero_of_mem (subset_twNodeSet_left c a A S (n + k) hxk), mul_zero]
  simp only [centeredTWRemainder, hzero, tsum_zero]

/-- On the exterior set `F_n = twComplBall c a A n`, a centered Takagi–van der Waerden function
agrees with its `n`-th partial sum `s_n`. -/
theorem centeredTWFun_eq_partialSum_of_mem_twComplBall {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a)
    (hc : 0 < c) {A : Set X} {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) {n : ℕ} {x : X}
    (hx : x ∈ twComplBall c a A n) :
    centeredTWFun a b c A S x = centeredTWPartialSum a b c A S n x := by
  rw [centeredTWFun_eq_partialSum_add_remainder hb hab hS n x,
    centeredTWRemainder_eq_zero_of_mem_twComplBall hb hab hc hx, add_zero]

/-- If the node sequence `T` is monotone and `x ∈ T_n`, then `r_n(x) = 0`. -/
theorem centeredTWRemainder_eq_zero_of_mem_twNodeSet {a b c : ℝ} {A : Set X} {S : ℕ → Set X}
    (hmono : Monotone (twNodeSet c a A S)) {n : ℕ} {x : X} (hx : x ∈ twNodeSet c a A S n) :
    centeredTWRemainder a b c A S n x = 0 := by
  have hzero : ∀ k : ℕ, b ^ (n + k) * Metric.infDist x (twNodeSet c a A S (n + k)) = 0 := by
    intro k
    have hxk : x ∈ twNodeSet c a A S (n + k) := hmono (Nat.le_add_right n k) hx
    rw [Metric.infDist_zero_of_mem hxk, mul_zero]
  simp only [centeredTWRemainder, hzero, tsum_zero]

/-- Every centered Takagi–van der Waerden function `f` of type `(a, b, c)` with `1 ≤ b < a` is
continuous on `X`. -/
theorem continuous_of_isCenteredTW {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a) {A : Set X}
    {f : X → ℝ} (hf : IsCenteredTW a b c A f) :
    Continuous f := by
  rcases hf with ⟨S, hS, rfl⟩
  rw [← centeredTWRemainder_zero]
  exact continuous_centeredTWRemainder hb hab hS 0

/-- Every centered Takagi–van der Waerden function `f` of type `(a, b, c)` with `1 ≤ b` takes
nonnegative values on `X`. -/
theorem nonneg_of_isCenteredTW {a b c : ℝ} (hb : 1 ≤ b) {A : Set X} {f : X → ℝ}
    (hf : IsCenteredTW a b c A f) (x : X) :
    0 ≤ f x := by
  rcases hf with ⟨S, -, rfl⟩
  rw [← centeredTWRemainder_zero]
  exact centeredTWRemainder_nonneg hb 0 x

/-- Every centered Takagi–van der Waerden function `f` of type `(a, b, c)` with `1 ≤ b < a`
satisfies `f(x) ≤ a / (a - b)` for all `x : X`. -/
theorem le_of_isCenteredTW {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a) {A : Set X} {f : X → ℝ}
    (hf : IsCenteredTW a b c A f) (x : X) :
    f x ≤ a / (a - b) := by
  rcases hf with ⟨S, hS, rfl⟩
  have hle := centeredTWRemainder_le hb hab hS 0 x
  rw [centeredTWRemainder_zero] at hle
  have ha : 0 < a := (zero_le_one.trans hb).trans_lt hab
  have hrhs : b ^ 0 / ((a - b) * a ^ ((0 : ℤ) - 1)) = a / (a - b) := by
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab.ne'
    have ha_ne : a ≠ 0 := ha.ne'
    simp only [pow_zero, zero_sub, zpow_neg, zpow_one]
    field_simp
  exact hle.trans_eq hrhs

/-- For `1 < b`, the `n`-th partial sum `s_n` satisfies the global Lipschitz estimate
`|s_n(x) - s_n(y)| ≤ (b^n / (b - 1)) * dist x y`. -/
theorem abs_centeredTWPartialSum_sub_le {a b c : ℝ} (hb : 1 < b) {A : Set X} {S : ℕ → Set X}
    (n : ℕ) (x y : X) :
    |centeredTWPartialSum a b c A S n x - centeredTWPartialSum a b c A S n y| ≤
      (b ^ n / (b - 1)) * dist x y := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb.le
  have hb_sub_pos : 0 < b - 1 := sub_pos.mpr hb
  rw [centeredTWPartialSum, centeredTWPartialSum, ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.range n,
        (b ^ k * Metric.infDist x (twNodeSet c a A S k) -
          b ^ k * Metric.infDist y (twNodeSet c a A S k))|
      ≤ ∑ k ∈ Finset.range n,
          |b ^ k * Metric.infDist x (twNodeSet c a A S k) -
            b ^ k * Metric.infDist y (twNodeSet c a A S k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, b ^ k * dist x y := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hb0 k)]
        have hlip :
            |Metric.infDist x (twNodeSet c a A S k) -
              Metric.infDist y (twNodeSet c a A S k)| ≤ dist x y := by
          simpa [Real.dist_eq] using
            (lipschitzWith_one_infDist (twNodeSet c a A S k)).dist_le_mul x y
        exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hb0 k)
    _ = (∑ k ∈ Finset.range n, b ^ k) * dist x y :=
        (Finset.sum_mul (Finset.range n) (fun k ↦ b ^ k) (dist x y)).symm
    _ = ((b ^ n - 1) / (b - 1)) * dist x y := by
        rw [geom_sum_eq hb.ne']
    _ ≤ (b ^ n / (b - 1)) * dist x y := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        exact div_le_div_of_nonneg_right (sub_le_self (b ^ n) zero_le_one) hb_sub_pos.le

/-- For `1 < b`, the `n`-th partial sum `s_n` is Lipschitz continuous with constant
`b^n / (b - 1)`. -/
theorem lipschitzWith_centeredTWPartialSum {a b c : ℝ} (hb : 1 < b) {A : Set X} {S : ℕ → Set X}
    (n : ℕ) :
    LipschitzWith ⟨b ^ n / (b - 1), by
      exact div_nonneg (pow_nonneg (zero_le_one.trans hb.le) n) (sub_nonneg.mpr hb.le)⟩
      (centeredTWPartialSum a b c A S n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  exact abs_centeredTWPartialSum_sub_le hb n x y

/-- Combined summary of the continuity, uniform bounds, exterior vanishing, and partial-sum
Lipschitz properties of a centered Takagi–van der Waerden series, its remainders `r_n`, and its
partial sums `s_n`. -/
theorem isCenteredTWSeq_continuous_bounds_and_lipschitz {a b c : ℝ} (hb : 1 ≤ b) (hab : b < a)
    (hc : 0 < c) {A : Set X} {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) (n : ℕ) :
    (Continuous (centeredTWFun a b c A S) ∧
      ∀ x : X, 0 ≤ centeredTWFun a b c A S x ∧ centeredTWFun a b c A S x ≤ a / (a - b)) ∧
    (Continuous (centeredTWRemainder a b c A S n) ∧
      (∀ x : X, 0 ≤ centeredTWRemainder a b c A S n x ∧
        centeredTWRemainder a b c A S n x ≤ b ^ n / ((a - b) * a ^ ((n : ℤ) - 1))) ∧
      (∀ x ∈ twComplBall c a A n, centeredTWRemainder a b c A S n x = 0)) ∧
    (∀ hb' : 1 < b,
      LipschitzWith ⟨b ^ n / (b - 1), by
        exact div_nonneg (pow_nonneg (zero_le_one.trans hb'.le) n) (sub_nonneg.mpr hb'.le)⟩
        (centeredTWPartialSum a b c A S n)) := by
  have hf : IsCenteredTW a b c A (centeredTWFun a b c A S) := ⟨S, hS, rfl⟩
  refine ⟨⟨continuous_of_isCenteredTW hb hab hf,
      fun x ↦ ⟨nonneg_of_isCenteredTW hb hf x, le_of_isCenteredTW hb hab hf x⟩⟩,
    ⟨continuous_centeredTWRemainder hb hab hS n,
      fun x ↦ ⟨centeredTWRemainder_nonneg hb n x, centeredTWRemainder_le hb hab hS n x⟩,
      fun _ hx ↦ centeredTWRemainder_eq_zero_of_mem_twComplBall hb hab hc hx⟩,
    fun hb' ↦ lipschitzWith_centeredTWPartialSum hb' n⟩

end AnalyticProperties

section BenchmarkWitness

/-- Concrete intended-domain witness on `ℝ`: the unit interval `[0, 1]` admits a monotone centered
Takagi–van der Waerden function `f : ℝ → ℝ` of type `(4, 3, 1)` that is continuous, takes values in
`[0, 4]`, and vanishes outside `(-1, 2)`. -/
theorem exists_monotoneCenteredTW_unitInterval_real :
    ∃ f : ℝ → ℝ, IsMonotoneCenteredTW 4 3 1 (Set.Icc 0 1) f ∧
      Continuous f ∧ (∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 4) ∧
      ∀ x : ℝ, x ≤ -1 ∨ 2 ≤ x → f x = 0 := by
  obtain ⟨S, hS⟩ := exists_isMonotoneCenteredTWSeq (X := ℝ) (a := 4) (c := 1) (by norm_num)
    (by norm_num) (Set.Icc 0 1)
  have hf : IsCenteredTW 4 3 1 (Set.Icc 0 1) (centeredTWFun 4 3 1 (Set.Icc 0 1) S) :=
    ⟨S, hS.isCenteredTWSeq, rfl⟩
  refine ⟨centeredTWFun 4 3 1 (Set.Icc 0 1) S, ⟨S, hS, rfl⟩, ?_, ?_, ?_⟩
  · exact continuous_of_isCenteredTW (by norm_num) (by norm_num) hf
  · intro x
    refine ⟨nonneg_of_isCenteredTW (by norm_num) hf x, ?_⟩
    have hle := le_of_isCenteredTW (by norm_num) (by norm_num) hf x
    norm_num at hle
    exact hle
  · intro x hx
    have hxF : x ∈ twComplBall 1 4 (Set.Icc (0 : ℝ) 1) 0 := by
      rw [mem_twComplBall_iff_forall_le_dist]
      rintro y ⟨hy0, hy1⟩
      rw [pow_zero, div_one, Real.dist_eq]
      rcases hx with hx1 | hx2
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith)]
        linarith
    rw [centeredTWFun_eq_partialSum_of_mem_twComplBall (by norm_num) (by norm_num) (by norm_num)
      hS.isCenteredTWSeq hxF, centeredTWPartialSum_zero]

end BenchmarkWitness

end Papers.arxiv_2504_06931
