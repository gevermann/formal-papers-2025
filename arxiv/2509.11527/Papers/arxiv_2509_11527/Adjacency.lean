module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Johannes Jaerisch,
   "Equality of Hölder exponents for distribution functions of Gibbs measures",
   arXiv:2509.11527 (v1), https://arxiv.org/abs/2509.11527. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ConformalIFS.GibbsPushforward
public import PaperLib.Dynamics.ConformalIFS.IntervalDichotomy
public import PaperLib.Dynamics.ConformalIFS.OneDimCIFS
public import PaperLib.Dynamics.HyperbolicMarkovCoding.BirkhoffRatioDichotomy

/-!
# Cylinder Adjacency, Periodic-Suffix Separation, and Periodic-Ratio Cohomology

Formalizes the symbolic adjacency and cohomology lemmas for one-dimensional conformal iterated
function systems on an interval `Icc a b` (`arXiv:2509.11527v1`):

1. **Left-to-right cylinder endpoints and orientation calculus**: characterizations of common
   endpoints between equal-length cylinder intervals, orientation composition along word
   concatenation, and ordered subcylinder placement.
2. **Adjacency tail classification**: if two equal-length cylinder intervals of length `p ≥ 3`
   with first disagreement at `n ≤ p - 2` share an endpoint, then `|i_n - j_n| = 1` and the
   remaining suffix of `i` matches one of the four constant/single-switch words or the alternating
   `(1, N)^∞` / `(N, 1)^∞` boundary patterns; in the contrapositive, an intermediate cylinder of
   the same level separates the two words.
3. **Non-adjacency along periodic suffixes**: for any word `τ` of length `ℓ ≥ 3` with `τ_1 ≠ τ_2`
   and any infinite sequence `ω`, infinitely many `n` avoid common endpoints between `ω|_{n+3ℓ}`
   and `ω|_n τ^3` (and yield separating cylinders between `π(ω)` and `ω|_n τ^3`).
4. **Finite periodic Birkhoff-ratio collapse**: if `ψ` is Hölder with `P(ψ) = 0` and its set `A`
   of periodic Birkhoff ratios against the geometric potential `φ` is finite, then `ψ` is
   cohomologous to `(dim_H Λ) • φ` and `A = {dim_H Λ}`.

## Main declarations

- `Papers.«arxiv-2509.11527».HasCommonEndpoint`: endpoint-sharing predicate on subsets of `ℝ`.
- `Papers.«arxiv-2509.11527».AdjacencyTailCase`: the three tail patterns of adjacent cylinders.
- `Papers.«arxiv-2509.11527».adjacency_possibilities`: adjacency classification for cylinder
  intervals on `Icc a b` (with `adjacency_possibilities_limitSet` for limit-set cylinders).
- `Papers.«arxiv-2509.11527».exists_separating_word_of_not_adjacencyTailCase`: intermediate
  same-level cylinder separating two words outside `AdjacencyTailCase`.
- `Papers.«arxiv-2509.11527».infinite_not_hasCommonEndpoint_wordMap_Icc`,
  `Papers.«arxiv-2509.11527».infinite_exists_separating_cylinder_wordMap_Icc`:
  non-adjacency and separating cylinders along `ω|_n τ^3`.
- `Papers.«arxiv-2509.11527».isFullShiftCohomologous_dimH_of_finite_periodicBirkhoffRatios`:
  finite periodic Birkhoff-ratio collapse to `(dim_H Λ) • φ`.

## Source correspondence

Corresponds to `Equality-of-Holder-exponents-revised.tex`:
- Lemma 3.4: `Papers.«arxiv-2509.11527».adjacency_possibilities`.
- Lemma 3.6:
  `Papers.«arxiv-2509.11527».infinite_not_hasCommonEndpoint_wordMap_Icc`.
- Lemma 3.7:
  `Papers.«arxiv-2509.11527».isFullShiftCohomologous_dimH_of_finite_periodicBirkhoffRatios`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2509_11527

/-! ### Section 1: Cylinder Endpoints and Left-to-Right Subcylinder Ordering -/

section CylinderOrdering

/-- Two subsets `A, B ⊆ ℝ` share an endpoint (`sInf` or `sSup`). -/
def HasCommonEndpoint (A B : Set ℝ) : Prop :=
  sInf A = sInf B ∨ sInf A = sSup B ∨ sSup A = sInf B ∨ sSup A = sSup B

lemma hasCommonEndpoint_def (A B : Set ℝ) :
    HasCommonEndpoint A B =
      (sInf A = sInf B ∨ sInf A = sSup B ∨ sSup A = sInf B ∨ sSup A = sSup B) := rfl

@[simp, grind =] lemma hasCommonEndpoint_iff (A B : Set ℝ) :
    HasCommonEndpoint A B ↔
      sInf A = sInf B ∨ sInf A = sSup B ∨ sSup A = sInf B ∨ sSup A = sSup B := Iff.rfl

lemma hasCommonEndpoint_comm {A B : Set ℝ} :
    HasCommonEndpoint A B ↔ HasCommonEndpoint B A := by
  simp only [HasCommonEndpoint]; tauto

section BasicCylinderOrder

variable {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}

lemma sInf_wordMap_image_Icc (h : IsConformalIFS Φ (Icc a b) V) (w : Word ι) :
    sInf (wordMap Φ w '' Icc a b) = min (wordMap Φ w a) (wordMap Φ w b) := by
  rw [h.wordMap_image_Icc_eq_Icc w, csInf_Icc min_le_max]

lemma sSup_wordMap_image_Icc (h : IsConformalIFS Φ (Icc a b) V) (w : Word ι) :
    sSup (wordMap Φ w '' Icc a b) = max (wordMap Φ w a) (wordMap Φ w b) := by
  rw [h.wordMap_image_Icc_eq_Icc w, csSup_Icc min_le_max]

lemma sInf_lt_sSup_wordMap_image_Icc (h : IsConformalIFS Φ (Icc a b) V) (w : Word ι) :
    sInf (wordMap Φ w '' Icc a b) < sSup (wordMap Φ w '' Icc a b) := by
  rw [sInf_wordMap_image_Icc h w, sSup_wordMap_image_Icc h w]
  exact min_lt_max.mpr (h.wordMap_endpoints_ne w)

lemma wordMap_image_Icc_eq_Icc_sInf_sSup (h : IsConformalIFS Φ (Icc a b) V) (w : Word ι) :
    wordMap Φ w '' Icc a b =
      Icc (sInf (wordMap Φ w '' Icc a b)) (sSup (wordMap Φ w '' Icc a b)) := by
  rw [sInf_wordMap_image_Icc h w, sSup_wordMap_image_Icc h w, h.wordMap_image_Icc_eq_Icc w]

lemma wordMap_image_Ioo_eq_Ioo_sInf_sSup (h : IsConformalIFS Φ (Icc a b) V) (w : Word ι) :
    wordMap Φ w '' Ioo a b =
      Ioo (sInf (wordMap Φ w '' Icc a b)) (sSup (wordMap Φ w '' Icc a b)) := by
  rw [sInf_wordMap_image_Icc h w, sSup_wordMap_image_Icc h w, h.wordMap_image_Ioo_eq_Ioo w]

lemma sInf_le_sInf_wordMap_append (h : IsConformalIFS Φ (Icc a b) V) (u v : Word ι) :
    sInf (wordMap Φ u '' Icc a b) ≤ sInf (wordMap Φ (u ++ v) '' Icc a b) := by
  have hsub : wordMap Φ (u ++ v) '' Icc a b ⊆ wordMap Φ u '' Icc a b := by
    rw [wordMap_append, image_comp]
    exact image_mono (h.wordMap_mapsTo_X v).image_subset
  exact csInf_le_csInf (h.isCompact_wordMap_image_X u).bddBelow (h.nonempty_X.image _) hsub

lemma sSup_wordMap_append_le (h : IsConformalIFS Φ (Icc a b) V) (u v : Word ι) :
    sSup (wordMap Φ (u ++ v) '' Icc a b) ≤ sSup (wordMap Φ u '' Icc a b) := by
  have hsub : wordMap Φ (u ++ v) '' Icc a b ⊆ wordMap Φ u '' Icc a b := by
    rw [wordMap_append, image_comp]
    exact image_mono (h.wordMap_mapsTo_X v).image_subset
  exact csSup_le_csSup (h.isCompact_wordMap_image_X u).bddAbove (h.nonempty_X.image _) hsub

lemma sSup_le_sInf_or_sSup_le_sInf_of_ne (h : IsConformalIFS Φ (Icc a b) V)
    {u v : Word ι} (hlen : u.length = v.length) (hne : u ≠ v) :
    sSup (wordMap Φ u '' Icc a b) ≤ sInf (wordMap Φ v '' Icc a b) ∨
      sSup (wordMap Φ v '' Icc a b) ≤ sInf (wordMap Φ u '' Icc a b) := by
  have hinc : ¬ u <+: v ∧ ¬ v <+: u :=
    ⟨fun ⟨t, ht⟩ ↦ hne (by
      have ht0 : t = [] := List.length_eq_zero_iff.mp (by
        have h1 := congrArg List.length ht; rw [List.length_append, hlen] at h1; omega)
      simpa [ht0] using ht),
     fun ⟨t, ht⟩ ↦ hne (by
      have ht0 : t = [] := List.length_eq_zero_iff.mp (by
        have h1 := congrArg List.length ht; rw [List.length_append, hlen] at h1; omega)
      simpa [ht0] using ht.symm)⟩
  have hdisj := h.wordMap_osc_pairwise hinc
  rw [interior_Icc, wordMap_image_Ioo_eq_Ioo_sInf_sSup h u,
    wordMap_image_Ioo_eq_Ioo_sInf_sSup h v, Set.disjoint_left] at hdisj
  have hu_lt := sInf_lt_sSup_wordMap_image_Icc h u
  have hv_lt := sInf_lt_sSup_wordMap_image_Icc h v
  by_contra hnot
  push Not at hnot
  let lo := max (sInf (wordMap Φ u '' Icc a b)) (sInf (wordMap Φ v '' Icc a b))
  let hi := min (sSup (wordMap Φ u '' Icc a b)) (sSup (wordMap Φ v '' Icc a b))
  have hlohi : lo < hi := lt_min (max_lt hu_lt hnot.1) (max_lt hnot.2 hv_lt)
  let m := (lo + hi) / 2
  have hm_lo : lo < m := by dsimp [m]; linarith
  have hm_hi : m < hi := by dsimp [m]; linarith
  exact hdisj ⟨(le_max_left _ _).trans_lt hm_lo, hm_hi.trans_le (min_le_left _ _)⟩
    ⟨(le_max_right _ _).trans_lt hm_lo, hm_hi.trans_le (min_le_right _ _)⟩

/-- For distinct equal-length words, sharing an endpoint is equivalent to nonempty intersection of
the cylinder intervals on `Icc a b`. -/
theorem hasCommonEndpoint_wordMap_Icc_iff_nonempty_inter (h : IsConformalIFS Φ (Icc a b) V)
    {u v : Word ι} (hlen : u.length = v.length) (hne : u ≠ v) :
    HasCommonEndpoint (wordMap Φ u '' Icc a b) (wordMap Φ v '' Icc a b) ↔
      (wordMap Φ u '' Icc a b ∩ wordMap Φ v '' Icc a b).Nonempty := by
  have hu_lt := sInf_lt_sSup_wordMap_image_Icc h u
  have hv_lt := sInf_lt_sSup_wordMap_image_Icc h v
  have hu_eq := wordMap_image_Icc_eq_Icc_sInf_sSup h u
  have hv_eq := wordMap_image_Icc_eq_Icc_sInf_sSup h v
  rcases sSup_le_sInf_or_sSup_le_sInf_of_ne h hlen hne with hle | hle
  · constructor
    · intro hadj
      rcases hadj with h1 | h1 | h1 | h1
      · linarith
      · linarith
      · refine ⟨sSup (wordMap Φ u '' Icc a b), hu_eq.superset (right_mem_Icc.mpr hu_lt.le), ?_⟩
        exact hv_eq.superset (by rw [h1]; exact left_mem_Icc.mpr hv_lt.le)
      · linarith
    · rintro ⟨x, hx1, hx2⟩
      rw [hu_eq] at hx1; rw [hv_eq] at hx2
      exact Or.inr (Or.inr (Or.inl (le_antisymm hle (hx2.1.trans hx1.2))))
  · constructor
    · intro hadj
      rcases hadj with h1 | h1 | h1 | h1
      · linarith
      · refine ⟨sInf (wordMap Φ u '' Icc a b), hu_eq.superset (left_mem_Icc.mpr hu_lt.le), ?_⟩
        exact hv_eq.superset (by rw [h1]; exact right_mem_Icc.mpr hv_lt.le)
      · linarith
      · linarith
    · rintro ⟨x, hx1, hx2⟩
      rw [hu_eq] at hx1; rw [hv_eq] at hx2
      exact Or.inr (Or.inl (le_antisymm (hx1.1.trans hx2.2) hle))

theorem not_hasCommonEndpoint_wordMap_Icc_iff_disjoint (h : IsConformalIFS Φ (Icc a b) V)
    {u v : Word ι} (hlen : u.length = v.length) (hne : u ≠ v) :
    ¬ HasCommonEndpoint (wordMap Φ u '' Icc a b) (wordMap Φ v '' Icc a b) ↔
      Disjoint (wordMap Φ u '' Icc a b) (wordMap Φ v '' Icc a b) := by
  rw [hasCommonEndpoint_wordMap_Icc_iff_nonempty_inter h hlen hne, Set.not_nonempty_iff_eq_empty,
    Set.disjoint_iff_inter_eq_empty]

theorem hasCommonEndpoint_wordMap_Icc_of_limitSet [Nontrivial ι]
    (h : IsConformalIFS Φ (Icc a b) V) {u v : Word ι} (hlen : u.length = v.length) (hne : u ≠ v)
    (hadj : HasCommonEndpoint (wordMap Φ u '' h.limitSet) (wordMap Φ v '' h.limitSet)) :
    HasCommonEndpoint (wordMap Φ u '' Icc a b) (wordMap Φ v '' Icc a b) := by
  have hsub : ∀ w : Word ι, wordMap Φ w '' h.limitSet ⊆ wordMap Φ w '' Icc a b :=
    fun w ↦ h.image_wordMap_limitSet_subset_image_X w
  have hne_lim : ∀ w : Word ι, (wordMap Φ w '' h.limitSet).Nonempty :=
    fun w ↦ h.limitSet_nonempty.image _
  have hbdd_inf : ∀ w : Word ι, BddBelow (wordMap Φ w '' Icc a b) :=
    fun w ↦ (h.isCompact_wordMap_image_X w).bddBelow
  have hbdd_sup : ∀ w : Word ι, BddAbove (wordMap Φ w '' Icc a b) :=
    fun w ↦ (h.isCompact_wordMap_image_X w).bddAbove
  have hinf_le : ∀ w : Word ι, sInf (wordMap Φ w '' Icc a b) ≤ sInf (wordMap Φ w '' h.limitSet) :=
    fun w ↦ csInf_le_csInf (hbdd_inf w) (hne_lim w) (hsub w)
  have hsup_le : ∀ w : Word ι, sSup (wordMap Φ w '' h.limitSet) ≤ sSup (wordMap Φ w '' Icc a b) :=
    fun w ↦ csSup_le_csSup (hbdd_sup w) (hne_lim w) (hsub w)
  have hlim_lt :
      ∀ w : Word ι, sInf (wordMap Φ w '' h.limitSet) < sSup (wordMap Φ w '' h.limitSet) :=
    fun w ↦ by
      obtain ⟨x, hx, y, hy, hne_xy⟩ : ∃ x ∈ h.limitSet, ∃ y ∈ h.limitSet, x ≠ y := by
        by_contra hnot; push Not at hnot
        obtain ⟨x₀, hx₀⟩ := h.limitSet_nonempty
        have hdiam0 : diam h.limitSet = 0 :=
          le_antisymm (diam_le_of_forall_dist_le le_rfl fun x hx y hy ↦ by
            have : x = y := (hnot x hx x₀ hx₀).trans (hnot y hy x₀ hx₀).symm
            subst this; simp) diam_nonneg
        exact h.diam_limitSet_pos_of_nontrivial.ne' hdiam0
      have hne_im : wordMap Φ w x ≠ wordMap Φ w y := fun heq ↦ hne_xy
        (h.wordMap_injOn_V w (h.X_subset_V (h.limitSet_subset_X hx))
          (h.X_subset_V (h.limitSet_subset_X hy)) heq)
      have hb_lim : BddBelow (wordMap Φ w '' h.limitSet) := (hbdd_inf w).mono (hsub w)
      have ha_lim : BddAbove (wordMap Φ w '' h.limitSet) := (hbdd_sup w).mono (hsub w)
      have hx_mem : wordMap Φ w x ∈ wordMap Φ w '' h.limitSet := mem_image_of_mem _ hx
      have hy_mem : wordMap Φ w y ∈ wordMap Φ w '' h.limitSet := mem_image_of_mem _ hy
      rcases lt_or_gt_of_ne hne_im with hlt | hgt
      · exact (csInf_le hb_lim hx_mem).trans_lt (hlt.trans_le (le_csSup ha_lim hy_mem))
      · exact (csInf_le hb_lim hy_mem).trans_lt (hgt.trans_le (le_csSup ha_lim hx_mem))
  have hu_lim_lt := hlim_lt u
  have hv_lim_lt := hlim_lt v
  rcases sSup_le_sInf_or_sSup_le_sInf_of_ne h hlen hne with hle | hle
  · rcases hadj with h1 | h1 | h1 | h1
    · linarith [hinf_le u, hsup_le u, hinf_le v, hsup_le v]
    · linarith [hinf_le u, hsup_le u, hinf_le v, hsup_le v]
    · exact Or.inr (Or.inr (Or.inl (le_antisymm hle (by linarith [hsup_le u, hinf_le v]))))
    · linarith [hinf_le u, hsup_le u, hinf_le v, hsup_le v]
  · rcases hadj with h1 | h1 | h1 | h1
    · linarith [hinf_le u, hsup_le u, hinf_le v, hsup_le v]
    · exact Or.inr (Or.inl (le_antisymm (by linarith [hinf_le u, hsup_le v]) hle))
    · linarith [hinf_le u, hsup_le u, hinf_le v, hsup_le v]
    · linarith [hinf_le u, hsup_le u, hinf_le v, hsup_le v]

private lemma not_strictMonoOn_and_strictAntiOn_wordMap (h : IsConformalIFS Φ (Icc a b) V)
    (w : Word ι) :
    ¬ (StrictMonoOn (wordMap Φ w) (Icc a b) ∧ StrictAntiOn (wordMap Φ w) (Icc a b)) := by
  rintro ⟨hm, ha⟩
  have hab := h.lt_of_Icc
  exact (hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab).not_gt
    (ha (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab)

private lemma strictMonoOn_wordMap_append_iff (h : IsConformalIFS Φ (Icc a b) V)
    (u v : Word ι) :
    StrictMonoOn (wordMap Φ (u ++ v)) (Icc a b) ↔
      (StrictMonoOn (wordMap Φ u) (Icc a b) ↔ StrictMonoOn (wordMap Φ v) (Icc a b)) := by
  have hu := h.strictMonoOn_or_strictAntiOn_wordMap u
  have hv := h.strictMonoOn_or_strictAntiOn_wordMap v
  have hmaps := h.wordMap_mapsTo_X v
  have hnot_u := not_strictMonoOn_and_strictAntiOn_wordMap h u
  have hnot_v := not_strictMonoOn_and_strictAntiOn_wordMap h v
  have hnot_uv := not_strictMonoOn_and_strictAntiOn_wordMap h (u ++ v)
  rcases hu with ⟨_, hu_m⟩ | ⟨_, hu_a⟩ <;> rcases hv with ⟨_, hv_m⟩ | ⟨_, hv_a⟩
  · have hm : StrictMonoOn (wordMap Φ (u ++ v)) (Icc a b) := by
      rw [wordMap_append]
      exact fun x hx y hy hxy ↦ hu_m (hmaps hx) (hmaps hy) (hv_m hx hy hxy)
    exact iff_of_true hm (iff_of_true hu_m hv_m)
  · have ha : StrictAntiOn (wordMap Φ (u ++ v)) (Icc a b) := by
      rw [wordMap_append]
      exact fun x hx y hy hxy ↦ hu_m (hmaps hy) (hmaps hx) (hv_a hx hy hxy)
    have h1 : ¬ StrictMonoOn (wordMap Φ (u ++ v)) (Icc a b) := fun hm ↦ hnot_uv ⟨hm, ha⟩
    have h2 : ¬ StrictMonoOn (wordMap Φ v) (Icc a b) := fun hm ↦ hnot_v ⟨hm, hv_a⟩
    exact iff_of_false h1 fun hiff ↦ h2 (hiff.mp hu_m)
  · have ha : StrictAntiOn (wordMap Φ (u ++ v)) (Icc a b) := by
      rw [wordMap_append]
      exact fun x hx y hy hxy ↦ hu_a (hmaps hx) (hmaps hy) (hv_m hx hy hxy)
    have h1 : ¬ StrictMonoOn (wordMap Φ (u ++ v)) (Icc a b) := fun hm ↦ hnot_uv ⟨hm, ha⟩
    have h2 : ¬ StrictMonoOn (wordMap Φ u) (Icc a b) := fun hm ↦ hnot_u ⟨hm, hu_a⟩
    exact iff_of_false h1 fun hiff ↦ h2 (hiff.mpr hv_m)
  · have hm : StrictMonoOn (wordMap Φ (u ++ v)) (Icc a b) := by
      rw [wordMap_append]
      exact fun x hx y hy hxy ↦ hu_a (hmaps hy) (hmaps hx) (hv_a hx hy hxy)
    have h2 : ¬ StrictMonoOn (wordMap Φ u) (Icc a b) := fun hmu ↦ hnot_u ⟨hmu, hu_a⟩
    have h3 : ¬ StrictMonoOn (wordMap Φ v) (Icc a b) := fun hmv ↦ hnot_v ⟨hmv, hv_a⟩
    exact iff_of_true hm (iff_of_false h2 h3)

end BasicCylinderOrder

section OrderedFinN

variable {N : ℕ} {Φ : Fin N → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}

private lemma sSup_le_sInf_wordMap_fin_of_lt (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {i j : Fin N} (hij : i < j) :
    sSup (Φ i '' Icc a b) ≤ sInf (Φ j '' Icc a b) := by
  simpa [wordMap_singleton] using h.sSup_le_sInf_wordMap_of_ordered hord hij

private lemma sSup_lt_sInf_wordMap_fin_of_succ_lt (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {i j : Fin N} (hij : i.1 + 1 < j.1) :
    sSup (Φ i '' Icc a b) < sInf (Φ j '' Icc a b) := by
  simpa [wordMap_singleton] using h.sSup_lt_sInf_wordMap_of_ordered hord hij

private lemma sSup_le_sInf_wordMap_append_of_strictMonoOn (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {w : Word (Fin N)} (hw : StrictMonoOn (wordMap Φ w) (Icc a b))
    {i j : Fin N} (hij : i < j) :
    sSup (wordMap Φ (w ++ [i]) '' Icc a b) ≤ sInf (wordMap Φ (w ++ [j]) '' Icc a b) := by
  have hne : ∀ k : Fin N, (wordMap Φ (w ++ [k]) '' Icc a b).Nonempty :=
    fun k ↦ h.nonempty_X.image _
  refine csSup_le (hne i) fun _ ⟨x, hx, hfx⟩ ↦ le_csInf (hne j) fun _ ⟨y, hy, hgy⟩ ↦ ?_
  subst hfx; subst hgy
  rw [wordMap_append, Function.comp_apply, wordMap_singleton,
    wordMap_append, Function.comp_apply, wordMap_singleton]
  have h1 := le_csSup (h.isCompact_wordMap_image_X [i]).bddAbove
    (show Φ i x ∈ Φ i '' Icc a b from mem_image_of_mem _ hx)
  have h2 := csInf_le (h.isCompact_wordMap_image_X [j]).bddBelow
    (show Φ j y ∈ Φ j '' Icc a b from mem_image_of_mem _ hy)
  exact hw.monotoneOn (h.mapsTo_X i hx) (h.mapsTo_X j hy)
    (h1.trans ((sSup_le_sInf_wordMap_fin_of_lt h hord hij).trans h2))

private lemma sSup_le_sInf_wordMap_append_of_strictAntiOn (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {w : Word (Fin N)} (hw : StrictAntiOn (wordMap Φ w) (Icc a b))
    {i j : Fin N} (hij : i < j) :
    sSup (wordMap Φ (w ++ [j]) '' Icc a b) ≤ sInf (wordMap Φ (w ++ [i]) '' Icc a b) := by
  have hne : ∀ k : Fin N, (wordMap Φ (w ++ [k]) '' Icc a b).Nonempty :=
    fun k ↦ h.nonempty_X.image _
  refine csSup_le (hne j) fun _ ⟨x, hx, hfx⟩ ↦ le_csInf (hne i) fun _ ⟨y, hy, hgy⟩ ↦ ?_
  subst hfx; subst hgy
  rw [wordMap_append, Function.comp_apply, wordMap_singleton,
    wordMap_append, Function.comp_apply, wordMap_singleton]
  have h1 := le_csSup (h.isCompact_wordMap_image_X [i]).bddAbove
    (show Φ i y ∈ Φ i '' Icc a b from mem_image_of_mem _ hy)
  have h2 := csInf_le (h.isCompact_wordMap_image_X [j]).bddBelow
    (show Φ j x ∈ Φ j '' Icc a b from mem_image_of_mem _ hx)
  exact hw.antitoneOn (h.mapsTo_X i hy) (h.mapsTo_X j hx)
    (h1.trans ((sSup_le_sInf_wordMap_fin_of_lt h hord hij).trans h2))

private lemma sSup_lt_sInf_wordMap_append_of_strictMonoOn (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {w : Word (Fin N)} (hw : StrictMonoOn (wordMap Φ w) (Icc a b))
    {i j : Fin N} (hij : i.1 + 1 < j.1) :
    sSup (wordMap Φ (w ++ [i]) '' Icc a b) < sInf (wordMap Φ (w ++ [j]) '' Icc a b) := by
  have hcomp_i := h.isCompact_wordMap_image_X (w ++ [i])
  have hcomp_j := h.isCompact_wordMap_image_X (w ++ [j])
  obtain ⟨_, ⟨x, hx, rfl⟩, hsup⟩ :=
    hcomp_i.exists_isMaxOn (h.nonempty_X.image _) continuousOn_id
  obtain ⟨_, ⟨y, hy, rfl⟩, hinf⟩ :=
    hcomp_j.exists_isMinOn (h.nonempty_X.image _) continuousOn_id
  have hs : sSup (wordMap Φ (w ++ [i]) '' Icc a b) = wordMap Φ (w ++ [i]) x :=
    le_antisymm (csSup_le (h.nonempty_X.image _) fun _ hz ↦ hsup hz)
      (le_csSup hcomp_i.bddAbove (mem_image_of_mem _ hx))
  have hi_eq : sInf (wordMap Φ (w ++ [j]) '' Icc a b) = wordMap Φ (w ++ [j]) y :=
    le_antisymm (csInf_le hcomp_j.bddBelow (mem_image_of_mem _ hy))
      (le_csInf (h.nonempty_X.image _) fun _ hz ↦ hinf hz)
  rw [hs, hi_eq, wordMap_append, Function.comp_apply, wordMap_singleton,
    wordMap_append, Function.comp_apply, wordMap_singleton]
  have h1 := le_csSup (h.isCompact_wordMap_image_X [i]).bddAbove
    (show Φ i x ∈ Φ i '' Icc a b from mem_image_of_mem _ hx)
  have h2 := csInf_le (h.isCompact_wordMap_image_X [j]).bddBelow
    (show Φ j y ∈ Φ j '' Icc a b from mem_image_of_mem _ hy)
  exact hw (h.mapsTo_X i hx) (h.mapsTo_X j hy)
    (lt_of_le_of_lt h1 (lt_of_lt_of_le (sSup_lt_sInf_wordMap_fin_of_succ_lt h hord hij) h2))

private lemma sSup_lt_sInf_wordMap_append_of_strictAntiOn (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {w : Word (Fin N)} (hw : StrictAntiOn (wordMap Φ w) (Icc a b))
    {i j : Fin N} (hij : i.1 + 1 < j.1) :
    sSup (wordMap Φ (w ++ [j]) '' Icc a b) < sInf (wordMap Φ (w ++ [i]) '' Icc a b) := by
  have hcomp_j := h.isCompact_wordMap_image_X (w ++ [j])
  have hcomp_i := h.isCompact_wordMap_image_X (w ++ [i])
  obtain ⟨_, ⟨x, hx, rfl⟩, hsup⟩ :=
    hcomp_j.exists_isMaxOn (h.nonempty_X.image _) continuousOn_id
  obtain ⟨_, ⟨y, hy, rfl⟩, hinf⟩ :=
    hcomp_i.exists_isMinOn (h.nonempty_X.image _) continuousOn_id
  have hs : sSup (wordMap Φ (w ++ [j]) '' Icc a b) = wordMap Φ (w ++ [j]) x :=
    le_antisymm (csSup_le (h.nonempty_X.image _) fun _ hz ↦ hsup hz)
      (le_csSup hcomp_j.bddAbove (mem_image_of_mem _ hx))
  have hi_eq : sInf (wordMap Φ (w ++ [i]) '' Icc a b) = wordMap Φ (w ++ [i]) y :=
    le_antisymm (csInf_le hcomp_i.bddBelow (mem_image_of_mem _ hy))
      (le_csInf (h.nonempty_X.image _) fun _ hz ↦ hinf hz)
  rw [hs, hi_eq, wordMap_append, Function.comp_apply, wordMap_singleton,
    wordMap_append, Function.comp_apply, wordMap_singleton]
  have h1 := le_csSup (h.isCompact_wordMap_image_X [i]).bddAbove
    (show Φ i y ∈ Φ i '' Icc a b from mem_image_of_mem _ hy)
  have h2 := csInf_le (h.isCompact_wordMap_image_X [j]).bddBelow
    (show Φ j x ∈ Φ j '' Icc a b from mem_image_of_mem _ hx)
  exact hw (h.mapsTo_X i hy) (h.mapsTo_X j hx)
    (lt_of_le_of_lt h1 (lt_of_lt_of_le (sSup_lt_sInf_wordMap_fin_of_succ_lt h hord hij) h2))

end OrderedFinN

end CylinderOrdering

/-! ### Section 2: Adjacency Tail Classification and Separating Cylinders -/

section AdjacencyClassification

/-- The three adjacency tail patterns on a finite tail `tail : Word (Fin N)` following a first
disagreement coordinate `i_n` under left-to-right branch ordering (`2 ≤ N`):
1. `tail` is one of `0^m`, `(N-1)^m`, `0 :: (N-1)^{m-1}`, or `(N-1) :: 0^{m-1}`;
2. `tail` is a prefix of `(0, N-1)^∞` and `i_n ≠ N - 1`;
3. `tail` is a prefix of `(N-1, 0)^∞` and `i_n ≠ 0`. -/
def AdjacencyTailCase (N : ℕ) (hN : 2 ≤ N) (i_n : Fin N) (tail : Word (Fin N)) : Prop :=
  let zero : Fin N := ⟨0, by omega⟩
  let last : Fin N := ⟨N - 1, by omega⟩
  let m := tail.length
  (tail = List.replicate m zero ∨ tail = List.replicate m last ∨
    tail = zero :: List.replicate (m - 1) last ∨
    tail = last :: List.replicate (m - 1) zero) ∨
  ((∀ (t : ℕ) (ht : t < m), tail[t]'ht = if Even t then zero else last) ∧ i_n ≠ last) ∨
  ((∀ (t : ℕ) (ht : t < m), tail[t]'ht = if Even t then last else zero) ∧ i_n ≠ zero)

lemma adjacencyTailCase_def (N : ℕ) (hN : 2 ≤ N) (i_n : Fin N) (tail : Word (Fin N)) :
    AdjacencyTailCase N hN i_n tail =
      (let zero : Fin N := ⟨0, by omega⟩
       let last : Fin N := ⟨N - 1, by omega⟩
       let m := tail.length
       (tail = List.replicate m zero ∨ tail = List.replicate m last ∨
         tail = zero :: List.replicate (m - 1) last ∨
         tail = last :: List.replicate (m - 1) zero) ∨
       ((∀ (t : ℕ) (ht : t < m), tail[t]'ht = if Even t then zero else last) ∧ i_n ≠ last) ∨
       ((∀ (t : ℕ) (ht : t < m), tail[t]'ht = if Even t then last else zero) ∧ i_n ≠ zero)) := rfl

@[simp, grind =]
lemma adjacencyTailCase_iff (N : ℕ) (hN : 2 ≤ N) (i_n : Fin N) (tail : Word (Fin N)) :
    AdjacencyTailCase N hN i_n tail ↔
      let zero : Fin N := ⟨0, by omega⟩
      let last : Fin N := ⟨N - 1, by omega⟩
      let m := tail.length
      (tail = List.replicate m zero ∨ tail = List.replicate m last ∨
        tail = zero :: List.replicate (m - 1) last ∨
        tail = last :: List.replicate (m - 1) zero) ∨
      ((∀ (t : ℕ) (ht : t < m), tail[t]'ht = if Even t then zero else last) ∧ i_n ≠ last) ∨
      ((∀ (t : ℕ) (ht : t < m), tail[t]'ht = if Even t then last else zero) ∧ i_n ≠ zero) := Iff.rfl

section ExtremeSubwordHelpers

private noncomputable def extremeChar {N : ℕ} (hN : 2 ≤ N) (Φ : Fin N → ℝ → ℝ)
    (a b : ℝ) (rightSide : Bool) (u : Word (Fin N)) : Fin N := by
  classical
  exact if (StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true)
    then ⟨N - 1, by omega⟩ else ⟨0, by omega⟩

private noncomputable def extremeTail {N : ℕ} (hN : 2 ≤ N) (Φ : Fin N → ℝ → ℝ)
    (a b : ℝ) (rightSide : Bool) (u : Word (Fin N)) : ℕ → Word (Fin N)
  | 0 => []
  | m + 1 =>
    let c := extremeChar hN Φ a b rightSide u
    c :: extremeTail hN Φ a b rightSide (u ++ [c]) m

private lemma length_extremeTail {N : ℕ} (hN : 2 ≤ N) (Φ : Fin N → ℝ → ℝ)
    (a b : ℝ) (rightSide : Bool) (u : Word (Fin N)) (m : ℕ) :
    (extremeTail hN Φ a b rightSide u m).length = m := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih => simp [extremeTail, ih]

private lemma getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (heq : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst heq; rfl

private lemma extremeChar_eq_last {N : ℕ} (hN : 2 ≤ N) {Φ : Fin N → ℝ → ℝ} {a b : ℝ}
    {rightSide : Bool} {u : Word (Fin N)}
    (hu : StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true) :
    extremeChar hN Φ a b rightSide u = ⟨N - 1, by omega⟩ := by
  classical dsimp [extremeChar]; split_ifs; rfl

private lemma extremeChar_eq_zero {N : ℕ} (hN : 2 ≤ N) {Φ : Fin N → ℝ → ℝ} {a b : ℝ}
    {rightSide : Bool} {u : Word (Fin N)}
    (hu : ¬ (StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true)) :
    extremeChar hN Φ a b rightSide u = ⟨0, by omega⟩ := by
  classical dsimp [extremeChar]; split_ifs; rfl

variable {N : ℕ} {Φ : Fin N → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}

private lemma extreme_step_bool (hN : 2 ≤ N) (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    (rightSide : Bool) {u r : Word (Fin N)} {c : Fin N}
    (hextr : if rightSide then
      sSup (wordMap Φ (u ++ c :: r) '' Icc a b) = sSup (wordMap Φ u '' Icc a b)
    else sInf (wordMap Φ (u ++ c :: r) '' Icc a b) = sInf (wordMap Φ u '' Icc a b)) :
    c = extremeChar hN Φ a b rightSide u ∧
    (if rightSide then
      sSup (wordMap Φ ((u ++ [c]) ++ r) '' Icc a b) = sSup (wordMap Φ (u ++ [c]) '' Icc a b)
    else sInf (wordMap Φ ((u ++ [c]) ++ r) '' Icc a b) =
      sInf (wordMap Φ (u ++ [c]) '' Icc a b)) := by
  have hlt0 : ∀ {c : Fin N}, c ≠ ⟨0, by omega⟩ → ⟨0, by omega⟩ < c := fun {c} hne ↦
    Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))
  have hltL : ∀ {c : Fin N}, c ≠ ⟨N - 1, by omega⟩ → c < ⟨N - 1, by omega⟩ := fun {c} hne ↦
    Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.le_pred_of_lt c.isLt) fun hL ↦ hne (Fin.ext hL))
  cases rightSide
  · simp only [Bool.false_eq_true, ↓reduceIte] at hextr ⊢
    have hle1 := sInf_le_sInf_wordMap_append h u [c]
    have hle2 : sInf (wordMap Φ (u ++ [c]) '' Icc a b) ≤
        sInf (wordMap Φ ((u ++ [c]) ++ r) '' Icc a b) :=
      sInf_le_sInf_wordMap_append h (u ++ [c]) r
    have hstep : sInf (wordMap Φ ((u ++ [c]) ++ r) '' Icc a b) =
        sInf (wordMap Φ (u ++ [c]) '' Icc a b) := by
      rw [show (u ++ [c]) ++ r = u ++ c :: r by simp] at hle2 ⊢; linarith
    refine ⟨?_, hstep⟩
    have heqc : sInf (wordMap Φ (u ++ [c]) '' Icc a b) = sInf (wordMap Φ u '' Icc a b) := by
      rw [show (u ++ [c]) ++ r = u ++ c :: r by simp] at hle2; linarith
    rcases h.strictMonoOn_or_strictAntiOn_wordMap u with ⟨_, hu_m⟩ | ⟨_, hu_a⟩
    · rw [extremeChar_eq_zero hN (by simp [hu_m])]; by_contra hne
      have := sSup_le_sInf_wordMap_append_of_strictMonoOn h hord hu_m (hlt0 hne)
      have := sInf_lt_sSup_wordMap_image_Icc h (u ++ [⟨0, by omega⟩])
      have := sInf_le_sInf_wordMap_append h u [⟨0, by omega⟩]; linarith
    · have hnot : ¬ StrictMonoOn (wordMap Φ u) (Icc a b) :=
        fun hm ↦ not_strictMonoOn_and_strictAntiOn_wordMap h u ⟨hm, hu_a⟩
      rw [extremeChar_eq_last hN (by simp [hnot])]; by_contra hne
      have := sSup_le_sInf_wordMap_append_of_strictAntiOn h hord hu_a (hltL hne)
      have := sInf_lt_sSup_wordMap_image_Icc h (u ++ [⟨N - 1, by omega⟩])
      have := sInf_le_sInf_wordMap_append h u [⟨N - 1, by omega⟩]; linarith
  · simp only [↓reduceIte] at hextr ⊢
    have hle1 : sSup (wordMap Φ ((u ++ [c]) ++ r) '' Icc a b) ≤
        sSup (wordMap Φ (u ++ [c]) '' Icc a b) :=
      sSup_wordMap_append_le h (u ++ [c]) r
    have hle2 := sSup_wordMap_append_le h u [c]
    have hstep : sSup (wordMap Φ ((u ++ [c]) ++ r) '' Icc a b) =
        sSup (wordMap Φ (u ++ [c]) '' Icc a b) := by
      rw [show (u ++ [c]) ++ r = u ++ c :: r by simp] at hle1 ⊢; linarith
    refine ⟨?_, hstep⟩
    have heqc : sSup (wordMap Φ (u ++ [c]) '' Icc a b) = sSup (wordMap Φ u '' Icc a b) := by
      rw [show (u ++ [c]) ++ r = u ++ c :: r by simp] at hle1; linarith
    rcases h.strictMonoOn_or_strictAntiOn_wordMap u with ⟨_, hu_m⟩ | ⟨_, hu_a⟩
    · rw [extremeChar_eq_last hN (by simp [hu_m])]; by_contra hne
      have := sSup_le_sInf_wordMap_append_of_strictMonoOn h hord hu_m (hltL hne)
      have := sInf_lt_sSup_wordMap_image_Icc h (u ++ [⟨N - 1, by omega⟩])
      have := sSup_wordMap_append_le h u [⟨N - 1, by omega⟩]; linarith
    · have hnot : ¬ StrictMonoOn (wordMap Φ u) (Icc a b) :=
        fun hm ↦ not_strictMonoOn_and_strictAntiOn_wordMap h u ⟨hm, hu_a⟩
      rw [extremeChar_eq_zero hN (by simp [hnot])]; by_contra hne
      have := sSup_le_sInf_wordMap_append_of_strictAntiOn h hord hu_a (hlt0 hne)
      have := sInf_lt_sSup_wordMap_image_Icc h (u ++ [⟨0, by omega⟩])
      have := sSup_wordMap_append_le h u [⟨0, by omega⟩]; linarith

private lemma extremeTail_eq_of_extreme (hN : 2 ≤ N) (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    (rightSide : Bool) :
    ∀ (r u : Word (Fin N)),
      (if rightSide then
        sSup (wordMap Φ (u ++ r) '' Icc a b) = sSup (wordMap Φ u '' Icc a b)
      else
        sInf (wordMap Φ (u ++ r) '' Icc a b) = sInf (wordMap Φ u '' Icc a b)) →
      r = extremeTail hN Φ a b rightSide u r.length := by
  intro r
  induction r with
  | nil => intro u _; rfl
  | cons c r' ih =>
    intro u hex
    obtain ⟨hc, hex'⟩ := extreme_step_bool hN h hord rightSide hex
    have hc' : c = extremeChar hN Φ a b rightSide u := hc
    rw [List.length_cons, extremeTail, ← hc']
    exact congrArg (c :: ·) (ih (u ++ [c]) hex')

private lemma extremeTail_const_of_same (hN : 2 ≤ N) (h : IsConformalIFS Φ (Icc a b) V)
    (rightSide : Bool) {target : Fin N} (hm : StrictMonoOn (Φ target) (Icc a b)) :
    ∀ (m : ℕ) (u : Word (Fin N)),
      extremeChar hN Φ a b rightSide u = target →
      extremeTail hN Φ a b rightSide u m = List.replicate m target := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro u hchar
    have hext : extremeChar hN Φ a b rightSide (u ++ [target]) = target := by
      have hiff : (StrictMonoOn (wordMap Φ (u ++ [target])) (Icc a b) ↔ rightSide = true) ↔
          (StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true) := by
        rw [strictMonoOn_wordMap_append_iff h u [target], wordMap_singleton]; simp [hm]
      by_cases hu : StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true
      · rw [extremeChar_eq_last hN (hiff.mpr hu), ← extremeChar_eq_last hN hu, hchar]
      · rw [extremeChar_eq_zero hN (fun h1 ↦ hu (hiff.mp h1)), ← extremeChar_eq_zero hN hu, hchar]
    rw [extremeTail, hchar, ih (u ++ [target]) hext, List.replicate_succ]

private lemma extremeTail_getElem (hN : 2 ≤ N) (h : IsConformalIFS Φ (Icc a b) V)
    (rightSide : Bool) :
    ∀ (m : ℕ) (u : Word (Fin N)),
      let zero : Fin N := ⟨0, by omega⟩
      let last : Fin N := ⟨N - 1, by omega⟩
      let r := extremeTail hN Φ a b rightSide u m
      (r = List.replicate m zero ∨ r = List.replicate m last ∨
        r = zero :: List.replicate (m - 1) last ∨
        r = last :: List.replicate (m - 1) zero) ∨
      (¬ StrictMonoOn (Φ zero) (Icc a b) ∧ ¬ StrictMonoOn (Φ last) (Icc a b) ∧
        ((¬ (StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true) ∧
          ∀ (t : ℕ) (ht : t < m), r[t]'(by rw [length_extremeTail]; exact ht) =
            if Even t then zero else last) ∨
         ((StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true) ∧
          ∀ (t : ℕ) (ht : t < m), r[t]'(by rw [length_extremeTail]; exact ht) =
            if Even t then last else zero))) := by
  classical
  let zero : Fin N := ⟨0, by omega⟩
  let last : Fin N := ⟨N - 1, by omega⟩
  have hboth_neg : ∀ (ha0 : ¬ StrictMonoOn (Φ zero) (Icc a b))
      (haL : ¬ StrictMonoOn (Φ last) (Icc a b)) (m : ℕ) (u : Word (Fin N)) (t : ℕ) (ht : t < m),
      (extremeTail hN Φ a b rightSide u m)[t]'(by rw [length_extremeTail]; exact ht) =
        if (StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true)
          then (if Even t then last else zero)
          else (if Even t then zero else last) := by
    intro ha0 haL m
    induction m with
    | zero => intro _ t ht; exact absurd ht (Nat.not_lt_zero _)
    | succ m ih =>
      intro u t ht
      let c := extremeChar hN Φ a b rightSide u
      have hflip : (StrictMonoOn (wordMap Φ (u ++ [c])) (Icc a b) ↔ rightSide = true) ↔
          ¬ (StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true) := by
        rw [strictMonoOn_wordMap_append_iff h u [c], wordMap_singleton]
        have hnc : ¬ StrictMonoOn (Φ c) (Icc a b) := by
          dsimp only [c]
          by_cases hu : StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true
          · rw [extremeChar_eq_last hN hu]; exact haL
          · rw [extremeChar_eq_zero hN hu]; exact ha0
        by_cases hmu : StrictMonoOn (wordMap Φ u) (Icc a b) <;> cases rightSide <;> simp [hmu, hnc]
      cases t with
      | zero =>
        change c = _
        dsimp only [c]
        by_cases hu : StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true
        · rw [extremeChar_eq_last hN hu]; simp [hu, Even.zero]; rfl
        · rw [extremeChar_eq_zero hN hu]; simp [hu, Even.zero]; rfl
      | succ t' =>
        have hih := ih (u ++ [c]) t' (Nat.lt_of_succ_lt_succ ht)
        have hev : Even (t' + 1) ↔ ¬ Even t' := Nat.even_add_one
        change (extremeTail hN Φ a b rightSide (u ++ [c]) m)[t']'(by
          rw [length_extremeTail]; exact Nat.lt_of_succ_lt_succ ht) = _
        rw [hih]; simp only [hflip, hev]; split_ifs <;> rfl
  intro m u
  rcases em (StrictMonoOn (Φ zero) (Icc a b)) with hm0 | ha0 <;>
    rcases em (StrictMonoOn (Φ last) (Icc a b)) with hmL | haL
  · by_cases hu : StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true
    · exact Or.inl (Or.inr (Or.inl
        (extremeTail_const_of_same hN h rightSide hmL m u (extremeChar_eq_last hN hu))))
    · exact Or.inl (Or.inl
        (extremeTail_const_of_same hN h rightSide hm0 m u (extremeChar_eq_zero hN hu)))
  · cases m with
    | zero => exact Or.inl (Or.inl rfl)
    | succ m' =>
      by_cases hu : StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true
      · have hc : extremeChar hN Φ a b rightSide u = last := extremeChar_eq_last hN hu
        have huc : extremeChar hN Φ a b rightSide (u ++ [last]) = zero :=
          extremeChar_eq_zero hN (by
            rw [strictMonoOn_wordMap_append_iff h u [last], wordMap_singleton]
            by_cases hmu : StrictMonoOn (wordMap Φ u) (Icc a b) <;>
              cases rightSide <;> simp_all)
        exact Or.inl (Or.inr (Or.inr (Or.inr (by
          rw [extremeTail, hc, extremeTail_const_of_same hN h rightSide hm0 m' (u ++ [last]) huc]
          rfl))))
      · exact Or.inl (Or.inl (extremeTail_const_of_same hN h rightSide hm0 (m' + 1) u
          (extremeChar_eq_zero hN hu)))
  · cases m with
    | zero => exact Or.inl (Or.inl rfl)
    | succ m' =>
      by_cases hu : StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true
      · exact Or.inl (Or.inr (Or.inl (extremeTail_const_of_same hN h rightSide hmL (m' + 1) u
          (extremeChar_eq_last hN hu))))
      · have hc : extremeChar hN Φ a b rightSide u = zero := extremeChar_eq_zero hN hu
        have huc : extremeChar hN Φ a b rightSide (u ++ [zero]) = last :=
          extremeChar_eq_last hN (by
            rw [strictMonoOn_wordMap_append_iff h u [zero], wordMap_singleton]
            by_cases hmu : StrictMonoOn (wordMap Φ u) (Icc a b) <;>
              cases rightSide <;> simp_all)
        exact Or.inl (Or.inr (Or.inr (Or.inl (by
          rw [extremeTail, hc, extremeTail_const_of_same hN h rightSide hmL m' (u ++ [zero]) huc]
          rfl))))
  · have hget := hboth_neg ha0 haL m u
    refine Or.inr ⟨ha0, haL, ?_⟩
    by_cases hu : StrictMonoOn (wordMap Φ u) (Icc a b) ↔ rightSide = true
    · exact Or.inr ⟨hu, fun t ht ↦ by simpa [hu] using hget t ht⟩
    · exact Or.inl ⟨hu, fun t ht ↦ by simpa [hu] using hget t ht⟩

private lemma split_orientation_of_side (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {p : Word (Fin N)} {ik jk : Fin N} (rightSide : Bool)
    (hside : if rightSide then
      sSup (wordMap Φ (p ++ [ik]) '' Icc a b) ≤ sInf (wordMap Φ (p ++ [jk]) '' Icc a b)
    else
      sSup (wordMap Φ (p ++ [jk]) '' Icc a b) ≤ sInf (wordMap Φ (p ++ [ik]) '' Icc a b))
    (hlt : ik < jk) :
    StrictMonoOn (wordMap Φ p) (Icc a b) ↔ rightSide = true := by
  rcases h.strictMonoOn_or_strictAntiOn_wordMap p with ⟨_, hp_m⟩ | ⟨_, hp_a⟩
  · have hord_uv := sSup_le_sInf_wordMap_append_of_strictMonoOn h hord hp_m hlt
    cases rightSide
    · simp only [Bool.false_eq_true, ↓reduceIte] at hside
      have := sInf_lt_sSup_wordMap_image_Icc h (p ++ [ik])
      have := sInf_lt_sSup_wordMap_image_Icc h (p ++ [jk]); linarith
    · simp [hp_m]
  · have hord_vu := sSup_le_sInf_wordMap_append_of_strictAntiOn h hord hp_a hlt
    have hnp : ¬ StrictMonoOn (wordMap Φ p) (Icc a b) :=
      fun hm ↦ not_strictMonoOn_and_strictAntiOn_wordMap h p ⟨hm, hp_a⟩
    cases rightSide
    · simp [hnp]
    · simp only [↓reduceIte] at hside
      have := sInf_lt_sSup_wordMap_image_Icc h (p ++ [ik])
      have := sInf_lt_sSup_wordMap_image_Icc h (p ++ [jk]); linarith

private lemma adjacencyTailCase_of_eq_extremeTail (hN : 2 ≤ N) (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {u v : Word (Fin N)} (hlen : u.length = v.length)
    {k : ℕ} (hk_lt : k < u.length)
    (hpref : ∀ (t : ℕ) (ht : t < k), u[t]'(ht.trans hk_lt) = v[t]'(by omega))
    (hdiff : u[k]'hk_lt ≠ v[k]'(by omega))
    (rightSide : Bool)
    (hside : if rightSide then
      sSup (wordMap Φ (u.take (k + 1)) '' Icc a b) ≤ sInf (wordMap Φ (v.take (k + 1)) '' Icc a b)
    else
      sSup (wordMap Φ (v.take (k + 1)) '' Icc a b) ≤ sInf (wordMap Φ (u.take (k + 1)) '' Icc a b))
    (hext : u.drop (k + 1) =
      extremeTail hN Φ a b rightSide (u.take (k + 1)) (u.drop (k + 1)).length) :
    AdjacencyTailCase N hN (u[k]'hk_lt) (u.drop (k + 1)) := by
  let p := u.take k
  have hp_eq_v : v.take k = p := List.ext_getElem (by simp [p]; omega) fun t ht _ ↦ by
    have htk : t < k := by simp only [List.length_take, lt_min_iff] at ht; exact ht.1
    simpa [p] using (hpref t htk).symm
  have hu_split : u.take (k + 1) = p ++ [u[k]'hk_lt] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]; rfl
  have hv_split : v.take (k + 1) = p ++ [v[k]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k < v.length), hp_eq_v]; rfl
  let ik := u[k]'hk_lt
  let jk := v[k]'(by omega)
  rcases extremeTail_getElem hN h rightSide (u.drop (k + 1)).length (u.take (k + 1)) with
    hrep | ⟨ha0, haL, halt⟩
  · rw [← hext] at hrep; exact Or.inl hrep
  · have hside' : if rightSide then
        sSup (wordMap Φ (p ++ [ik]) '' Icc a b) ≤ sInf (wordMap Φ (p ++ [jk]) '' Icc a b)
      else
        sSup (wordMap Φ (p ++ [jk]) '' Icc a b) ≤ sInf (wordMap Φ (p ++ [ik]) '' Icc a b) := by
      simpa [hu_split, hv_split] using hside
    have hm_uk : StrictMonoOn (wordMap Φ (u.take (k + 1))) (Icc a b) ↔
        (StrictMonoOn (wordMap Φ p) (Icc a b) ↔ StrictMonoOn (Φ ik) (Icc a b)) := by
      rw [hu_split, strictMonoOn_wordMap_append_iff h p [ik], wordMap_singleton]
    rcases halt with ⟨hneg, hpat⟩ | ⟨hpos, hpat⟩
    · refine Or.inr (Or.inl ⟨fun t ht ↦ ?_, fun heqL ↦ ?_⟩)
      · exact (getElem_eq_of_eq hext ht (by rw [length_extremeTail]; exact ht)).trans (hpat t ht)
      · have hj_lt : jk < ik := Fin.lt_def.mpr (by
          have hne : jk ≠ ik := hdiff.symm
          have hle : jk.1 ≤ N - 1 := Nat.le_pred_of_lt jk.isLt
          have hik_val : ik.1 = N - 1 := congrArg Fin.val heqL; omega)
        have hside_opp : if (!rightSide) then
            sSup (wordMap Φ (p ++ [jk]) '' Icc a b) ≤ sInf (wordMap Φ (p ++ [ik]) '' Icc a b)
          else
            sSup (wordMap Φ (p ++ [ik]) '' Icc a b) ≤
              sInf (wordMap Φ (p ++ [jk]) '' Icc a b) := by
          cases rightSide <;> simpa using hside'
        have hdir := split_orientation_of_side h hord (!rightSide) hside_opp hj_lt
        have ha_ik : ¬ StrictMonoOn (Φ ik) (Icc a b) := by dsimp only [ik]; rw [heqL]; exact haL
        rw [hm_uk] at hneg
        cases rightSide
        · simp only [Bool.not_false, Bool.false_eq_true, iff_true, iff_false, not_not] at hdir hneg
          exact ha_ik (hneg.mp hdir)
        · simp only [Bool.not_true, Bool.false_eq_true, iff_false, iff_true] at hdir hneg
          exact hneg (iff_of_false hdir ha_ik)
    · refine Or.inr (Or.inr ⟨fun t ht ↦ ?_, fun heq0 ↦ ?_⟩)
      · exact (getElem_eq_of_eq hext ht (by rw [length_extremeTail]; exact ht)).trans (hpat t ht)
      · have hi_lt : ik < jk := Fin.lt_def.mpr (by
          have hne : ik ≠ jk := hdiff; have hik_val : ik.1 = 0 := congrArg Fin.val heq0; omega)
        have hdir := split_orientation_of_side h hord rightSide hside' hi_lt
        have ha_ik : ¬ StrictMonoOn (Φ ik) (Icc a b) := by dsimp only [ik]; rw [heq0]; exact ha0
        rw [hm_uk] at hpos
        cases rightSide
        · simp only [Bool.false_eq_true, iff_false] at hdir hpos
          exact hpos (iff_of_false hdir ha_ik)
        · simp only [iff_true] at hdir hpos
          exact ha_ik (hpos.mp hdir)

private lemma natAbs_eq_one_of_nogap (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {u v : Word (Fin N)} (hlen : u.length = v.length)
    {k : ℕ} (hk_lt : k < u.length)
    (hpref : ∀ (t : ℕ) (ht : t < k), u[t]'(ht.trans hk_lt) = v[t]'(by omega))
    (hdiff : u[k]'hk_lt ≠ v[k]'(by omega))
    (rightSide : Bool)
    (hnogap : if rightSide then
      sSup (wordMap Φ (u.take (k + 1)) '' Icc a b) = sInf (wordMap Φ (v.take (k + 1)) '' Icc a b)
    else
      sSup (wordMap Φ (v.take (k + 1)) '' Icc a b) = sInf (wordMap Φ (u.take (k + 1)) '' Icc a b)) :
    Int.natAbs ((u[k]'hk_lt).1 - (v[k]'(by omega)).1 : ℤ) = 1 := by
  let p := u.take k
  have hp_eq_v : v.take k = p := List.ext_getElem (by simp [p]; omega) fun t ht _ ↦ by
    have htk : t < k := by simp only [List.length_take, lt_min_iff] at ht; exact ht.1
    simpa [p] using (hpref t htk).symm
  have hu_split : u.take (k + 1) = p ++ [u[k]'hk_lt] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]; rfl
  have hv_split : v.take (k + 1) = p ++ [v[k]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k < v.length), hp_eq_v]; rfl
  let ik := u[k]'hk_lt; let jk := v[k]'(by omega)
  by_contra hne1
  have hlt_or : ik.1 + 1 < jk.1 ∨ jk.1 + 1 < ik.1 := by
    have : ik.1 ≠ jk.1 := fun heq ↦ hdiff (Fin.ext heq); omega
  have hu_lt := sInf_lt_sSup_wordMap_image_Icc h (u.take (k + 1))
  have hv_lt := sInf_lt_sSup_wordMap_image_Icc h (v.take (k + 1))
  rcases h.strictMonoOn_or_strictAntiOn_wordMap p with ⟨_, hp_m⟩ | ⟨_, hp_a⟩
  · rcases hlt_or with hij | hji
    · have hst := sSup_lt_sInf_wordMap_append_of_strictMonoOn h hord hp_m hij
      rw [← hu_split, ← hv_split] at hst; cases rightSide <;> simp at hnogap <;> linarith
    · have hst := sSup_lt_sInf_wordMap_append_of_strictMonoOn h hord hp_m hji
      rw [← hu_split, ← hv_split] at hst; cases rightSide <;> simp at hnogap <;> linarith
  · rcases hlt_or with hij | hji
    · have hst := sSup_lt_sInf_wordMap_append_of_strictAntiOn h hord hp_a hij
      rw [← hu_split, ← hv_split] at hst; cases rightSide <;> simp at hnogap <;> linarith
    · have hst := sSup_lt_sInf_wordMap_append_of_strictAntiOn h hord hp_a hji
      rw [← hu_split, ← hv_split] at hst; cases rightSide <;> simp at hnogap <;> linarith

private lemma first_diff_of_ne_len {α : Type*} {r s : List α} (hlen : r.length = s.length)
    (hne : r ≠ s) :
    ∃ t : ℕ, ∃ ht : t < r.length,
      (∀ (i : ℕ) (hi : i < t), r[i]'(hi.trans ht) = s[i]'(by omega)) ∧
        r[t]'ht ≠ s[t]'(by omega) := by
  classical
  have hex : ∃ t : ℕ, ∃ ht : t < r.length, r[t]'ht ≠ s[t]'(by omega) := by
    by_contra hnot; push Not at hnot
    exact hne (List.ext_getElem hlen fun t ht _ ↦ hnot t ht)
  let t := Nat.find hex
  have hspec := Nat.find_spec hex
  refine ⟨t, hspec.1, fun i hi ↦ ?_, hspec.2⟩
  by_contra hne_i
  exact Nat.find_min hex hi ⟨hi.trans hspec.1, hne_i⟩

private lemma extremeTail_getElem_eq (hN : 2 ≤ N) (Φ : Fin N → ℝ → ℝ) (a b : ℝ)
    (rightSide : Bool) :
    ∀ (m : ℕ) (q : Word (Fin N)) (j : ℕ) (hj : j < m),
      (extremeTail hN Φ a b rightSide q m)[j]'(by rw [length_extremeTail]; exact hj) =
        extremeChar hN Φ a b rightSide (q ++ (extremeTail hN Φ a b rightSide q m).take j) := by
  intro m
  induction m with
  | zero => intro _ j hj; omega
  | succ m ih =>
    intro q j hj
    let c := extremeChar hN Φ a b rightSide q
    cases j with
    | zero => simp [extremeTail]
    | succ j' =>
      have h1 := ih (q ++ [c]) j' (Nat.lt_of_succ_lt_succ hj)
      have htake : q ++ (extremeTail hN Φ a b rightSide q (m + 1)).take (j' + 1) =
          (q ++ [c]) ++ (extremeTail hN Φ a b rightSide (q ++ [c]) m).take j' := by
        simp [extremeTail, c]
      change (extremeTail hN Φ a b rightSide (q ++ [c]) m)[j']'(by
        rw [length_extremeTail]; exact Nat.lt_of_succ_lt_succ hj) = _
      rw [h1, htake]

private lemma sep_of_ne_extremeTail (hN : 2 ≤ N) (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    (rightSide : Bool) {p r : Word (Fin N)}
    (hne : r ≠ extremeTail hN Φ a b rightSide p r.length) :
    let w := p ++ extremeTail hN Φ a b rightSide p r.length
    if rightSide then
      sSup (wordMap Φ (p ++ r) '' Icc a b) ≤ sInf (wordMap Φ w '' Icc a b)
    else
      sSup (wordMap Φ w '' Icc a b) ≤ sInf (wordMap Φ (p ++ r) '' Icc a b) := by
  let e := extremeTail hN Φ a b rightSide p r.length
  have helen : r.length = e.length := (length_extremeTail hN Φ a b rightSide p r.length).symm
  obtain ⟨t, ht, hpref, hdiff⟩ := first_diff_of_ne_len helen hne
  have htake_eq : r.take t = e.take t :=
    List.ext_getElem (by simp [helen]) fun i hi _ ↦ by
      have hi_t : i < t := by
        have hi' := hi; simp only [List.length_take, helen, lt_min_iff] at hi'; exact hi'.1
      simpa using hpref i hi_t
  let pt := p ++ r.take t
  have hpt_e : p ++ e.take t = pt := by rw [← htake_eq]
  have het : e[t]'(by omega) = extremeChar hN Φ a b rightSide pt := by
    have h1 := extremeTail_getElem_eq hN Φ a b rightSide r.length p t ht
    simpa [e, pt, hpt_e] using h1
  have hr_split : p ++ r.take (t + 1) = pt ++ [r[t]'ht] := by
    rw [List.take_add_one, List.getElem?_eq_getElem ht]; simp [pt]
  have he_split : p ++ e.take (t + 1) = pt ++ [e[t]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega : t < e.length),
      ← List.append_assoc, hpt_e]; rfl
  have hsub_inf : ∀ {q : Word (Fin N)} {x : Fin N}, p ++ q.take (t + 1) = pt ++ [x] →
      sInf (wordMap Φ (pt ++ [x]) '' Icc a b) ≤ sInf (wordMap Φ (p ++ q) '' Icc a b) := by
    intro q x hsp
    rw [show p ++ q = (p ++ q.take (t + 1)) ++ q.drop (t + 1) by
        rw [List.append_assoc, List.take_append_drop], hsp]
    exact sInf_le_sInf_wordMap_append h (pt ++ [x]) _
  have hsub_sup : ∀ {q : Word (Fin N)} {x : Fin N}, p ++ q.take (t + 1) = pt ++ [x] →
      sSup (wordMap Φ (p ++ q) '' Icc a b) ≤ sSup (wordMap Φ (pt ++ [x]) '' Icc a b) := by
    intro q x hsp
    rw [show p ++ q = (p ++ q.take (t + 1)) ++ q.drop (t + 1) by
        rw [List.append_assoc, List.take_append_drop], hsp]
    exact sSup_wordMap_append_le h (pt ++ [x]) _
  have hr_inf := hsub_inf hr_split; have hr_sup := hsub_sup hr_split
  have he_inf := hsub_inf he_split; have he_sup := hsub_sup he_split
  have hlt_zero : ∀ {c : Fin N}, c = ⟨0, by omega⟩ → r[t]'ht ≠ c → c < r[t]'ht :=
    fun {c} hc hne0 ↦ Fin.lt_def.mpr (by
      have h0 : c.1 = 0 := congrArg Fin.val hc
      have hne' : (r[t]'ht).1 ≠ 0 := fun h1 ↦ hne0 (Fin.ext (h1.trans h0.symm)); omega)
  have hlt_last : ∀ {c : Fin N}, c = ⟨N - 1, by omega⟩ → r[t]'ht ≠ c → r[t]'ht < c :=
    fun {c} hc hneL ↦ Fin.lt_def.mpr (by
      have hL : c.1 = N - 1 := congrArg Fin.val hc
      have hne' : (r[t]'ht).1 ≠ N - 1 := fun h1 ↦ hneL (Fin.ext (h1.trans hL.symm))
      have hbound := (r[t]'ht).isLt; omega)
  cases rightSide
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h.strictMonoOn_or_strictAntiOn_wordMap pt with ⟨_, hpt_m⟩ | ⟨_, hpt_a⟩
    · have het0 := het.trans (extremeChar_eq_zero hN (by simp [hpt_m]))
      exact le_trans he_sup (le_trans
        (sSup_le_sInf_wordMap_append_of_strictMonoOn h hord hpt_m (hlt_zero het0 hdiff)) hr_inf)
    · have hnp : ¬ StrictMonoOn (wordMap Φ pt) (Icc a b) :=
        fun hm ↦ not_strictMonoOn_and_strictAntiOn_wordMap h pt ⟨hm, hpt_a⟩
      have hetL := het.trans (extremeChar_eq_last hN (by simp [hnp]))
      exact le_trans he_sup (le_trans
        (sSup_le_sInf_wordMap_append_of_strictAntiOn h hord hpt_a (hlt_last hetL hdiff)) hr_inf)
  · simp only [↓reduceIte]
    rcases h.strictMonoOn_or_strictAntiOn_wordMap pt with ⟨_, hpt_m⟩ | ⟨_, hpt_a⟩
    · have hetL := het.trans (extremeChar_eq_last hN (by simp [hpt_m]))
      exact le_trans hr_sup (le_trans
        (sSup_le_sInf_wordMap_append_of_strictMonoOn h hord hpt_m (hlt_last hetL hdiff)) he_inf)
    · have hnp : ¬ StrictMonoOn (wordMap Φ pt) (Icc a b) :=
        fun hm ↦ not_strictMonoOn_and_strictAntiOn_wordMap h pt ⟨hm, hpt_a⟩
      have het0 := het.trans (extremeChar_eq_zero hN (by simp [hnp]))
      exact le_trans hr_sup (le_trans
        (sSup_le_sInf_wordMap_append_of_strictAntiOn h hord hpt_a (hlt_zero het0 hdiff)) he_inf)

end ExtremeSubwordHelpers

/-- **Adjacency possibilities**: if equal-length cylinder intervals `wordMap Φ u '' Icc a b` and
`wordMap Φ v '' Icc a b` share an endpoint, with first disagreement at index `k` (`k + 2 < |u|`),
then `|u[k] - v[k]| = 1` and `u.drop (k + 1)` falls into one of the three boundary tail classes
`AdjacencyTailCase N hN u[k]`. -/
theorem adjacency_possibilities {N : ℕ} (hN : 2 ≤ N) {Φ : Fin N → ℝ → ℝ} {a b : ℝ}
    {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {u v : Word (Fin N)} (hlen : u.length = v.length)
    {k : ℕ} (hk_lt : k + 2 < u.length)
    (hpref : ∀ (t : ℕ) (ht : t < k), u[t]'(by omega) = v[t]'(by omega))
    (hdiff : u[k]'(by omega) ≠ v[k]'(by omega))
    (hadj : HasCommonEndpoint (wordMap Φ u '' Icc a b) (wordMap Φ v '' Icc a b)) :
    Int.natAbs ((u[k]'(by omega)).1 - (v[k]'(by omega)).1 : ℤ) = 1 ∧
      AdjacencyTailCase N hN (u[k]'(by omega)) (u.drop (k + 1)) := by
  have hk_u : k < u.length := by omega
  let p₁ := u.take (k + 1); let q₁ := v.take (k + 1)
  have hlen1 : p₁.length = q₁.length := by simp [p₁, q₁]; omega
  have hne1 : p₁ ≠ q₁ := fun heq ↦ hdiff (by
    have hpk : p₁[k]'(by simp [p₁]; omega) = u[k]'hk_u := List.getElem_take
    have hqk : q₁[k]'(by simp [q₁]; omega) = v[k]'(by omega) := List.getElem_take
    exact hpk.symm.trans
      ((getElem_eq_of_eq heq (by simp [p₁]; omega) (by simp [q₁]; omega)).trans hqk))
  have hu_app : p₁ ++ u.drop (k + 1) = u := List.take_append_drop (k + 1) u
  have hv_app : q₁ ++ v.drop (k + 1) = v := List.take_append_drop (k + 1) v
  have hu_sub_inf := hu_app ▸ sInf_le_sInf_wordMap_append h p₁ (u.drop (k + 1))
  have hu_sub_sup := hu_app ▸ sSup_wordMap_append_le h p₁ (u.drop (k + 1))
  have hv_sub_inf := hv_app ▸ sInf_le_sInf_wordMap_append h q₁ (v.drop (k + 1))
  have hv_sub_sup := hv_app ▸ sSup_wordMap_append_le h q₁ (v.drop (k + 1))
  have hu_lt := sInf_lt_sSup_wordMap_image_Icc h u
  have hv_lt := sInf_lt_sSup_wordMap_image_Icc h v
  have hp_lt := sInf_lt_sSup_wordMap_image_Icc h p₁
  have hq_lt := sInf_lt_sSup_wordMap_image_Icc h q₁
  rcases sSup_le_sInf_or_sSup_le_sInf_of_ne h hlen1 hne1 with hle | hle
  · have hsup_eq : sSup (wordMap Φ u '' Icc a b) = sInf (wordMap Φ v '' Icc a b) := by
      rcases hadj with h1 | h1 | h1 | h1 <;> linarith
    have hextr : sSup (wordMap Φ (p₁ ++ u.drop (k + 1)) '' Icc a b) =
        sSup (wordMap Φ p₁ '' Icc a b) := by rw [hu_app]; linarith
    have hnogap : sSup (wordMap Φ p₁ '' Icc a b) = sInf (wordMap Φ q₁ '' Icc a b) := by linarith
    have hext := extremeTail_eq_of_extreme hN h hord true (u.drop (k + 1)) p₁ hextr
    exact ⟨natAbs_eq_one_of_nogap h hord hlen hk_u hpref hdiff true hnogap,
      adjacencyTailCase_of_eq_extremeTail hN h hord hlen hk_u hpref hdiff true hle hext⟩
  · have hsup_eq : sSup (wordMap Φ v '' Icc a b) = sInf (wordMap Φ u '' Icc a b) := by
      rcases hadj with h1 | h1 | h1 | h1 <;> linarith
    have hextr : sInf (wordMap Φ (p₁ ++ u.drop (k + 1)) '' Icc a b) =
        sInf (wordMap Φ p₁ '' Icc a b) := by rw [hu_app]; linarith
    have hnogap : sSup (wordMap Φ q₁ '' Icc a b) = sInf (wordMap Φ p₁ '' Icc a b) := by linarith
    have hext := extremeTail_eq_of_extreme hN h hord false (u.drop (k + 1)) p₁ hextr
    exact ⟨natAbs_eq_one_of_nogap h hord hlen hk_u hpref hdiff false hnogap,
      adjacencyTailCase_of_eq_extremeTail hN h hord hlen hk_u hpref hdiff false hle hext⟩

/-- Limit-set variant of `adjacency_possibilities`: if `wordMap Φ u '' h.limitSet` and
`wordMap Φ v '' h.limitSet` share an endpoint, then the same adjacency constraints hold. -/
theorem adjacency_possibilities_limitSet {N : ℕ} (hN : 2 ≤ N) {Φ : Fin N → ℝ → ℝ} {a b : ℝ}
    {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {u v : Word (Fin N)} (hlen : u.length = v.length) (hne : u ≠ v)
    {k : ℕ} (hk_lt : k + 2 < u.length)
    (hpref : ∀ (t : ℕ) (ht : t < k), u[t]'(by omega) = v[t]'(by omega))
    (hdiff : u[k]'(by omega) ≠ v[k]'(by omega))
    (hadj : HasCommonEndpoint (wordMap Φ u '' h.limitSet) (wordMap Φ v '' h.limitSet)) :
    Int.natAbs ((u[k]'(by omega)).1 - (v[k]'(by omega)).1 : ℤ) = 1 ∧
      AdjacencyTailCase N hN (u[k]'(by omega)) (u.drop (k + 1)) := by
  let _ : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  exact adjacency_possibilities hN h hord hlen hk_lt hpref hdiff
    (hasCommonEndpoint_wordMap_Icc_of_limitSet h hlen hne hadj)

private lemma exists_separating_word_aux {N : ℕ} (hN : 2 ≤ N)
    {Φ : Fin N → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {u v : Word (Fin N)} (hlen : u.length = v.length)
    {k : ℕ} (hk_lt : k + 2 < u.length)
    (hpref : ∀ (t : ℕ) (ht : t < k), u[t]'(by omega) = v[t]'(by omega))
    (hdiff : u[k]'(by omega) ≠ v[k]'(by omega))
    (hnot : ¬ AdjacencyTailCase N hN (u[k]'(by omega)) (u.drop (k + 1)))
    (rightSide : Bool)
    (hle : if rightSide then
      sSup (wordMap Φ (u.take (k + 1)) '' Icc a b) ≤ sInf (wordMap Φ (v.take (k + 1)) '' Icc a b)
    else
      sSup (wordMap Φ (v.take (k + 1)) '' Icc a b) ≤
        sInf (wordMap Φ (u.take (k + 1)) '' Icc a b)) :
    ∃ w : Word (Fin N), w.length = u.length ∧ w ≠ u ∧ w ≠ v ∧
      u.take (k + 1) <+: w ∧
      ((sSup (wordMap Φ u '' Icc a b) ≤ sInf (wordMap Φ w '' Icc a b) ∧
        sSup (wordMap Φ w '' Icc a b) ≤ sInf (wordMap Φ v '' Icc a b)) ∨
       (sSup (wordMap Φ v '' Icc a b) ≤ sInf (wordMap Φ w '' Icc a b) ∧
        sSup (wordMap Φ w '' Icc a b) ≤ sInf (wordMap Φ u '' Icc a b))) := by
  have hk_u : k < u.length := by omega
  let p₁ := u.take (k + 1); let q₁ := v.take (k + 1)
  have hu_app : p₁ ++ u.drop (k + 1) = u := List.take_append_drop (k + 1) u
  have hv_app : q₁ ++ v.drop (k + 1) = v := List.take_append_drop (k + 1) v
  let e := extremeTail hN Φ a b rightSide p₁ (u.drop (k + 1)).length
  have hne_ext : u.drop (k + 1) ≠ e := fun heq ↦
    hnot (adjacencyTailCase_of_eq_extremeTail hN h hord hlen hk_u hpref hdiff rightSide hle heq)
  let w := p₁ ++ e
  have hw_len : w.length = u.length := by simp [w, p₁, e, length_extremeTail]; omega
  have hw_ne_u : w ≠ u := fun heq ↦ hne_ext (by
    have := congrArg (List.drop (k + 1)) heq
    have hp_len : p₁.length = k + 1 := by simp [p₁]; omega
    rw [show w.drop (k + 1) = e by simp [w, hp_len]] at this; exact this.symm)
  have hw_ne_v : w ≠ v := fun heq ↦ by
    have hwk : w[k]'(by omega) = u[k]'hk_u := by
      simp [w, p₁, List.getElem_append_left (by simp; omega : k < p₁.length)]
    exact hdiff (hwk.symm.trans (getElem_eq_of_eq heq (by omega) (by omega)))
  have hsep := sep_of_ne_extremeTail hN h hord rightSide hne_ext
  rw [hu_app] at hsep
  refine ⟨w, hw_len, hw_ne_u, hw_ne_v, List.prefix_append _ _, ?_⟩
  cases rightSide
  · simp only [Bool.false_eq_true, ↓reduceIte] at hle hsep
    have hv_sup := hv_app ▸ sSup_wordMap_append_le h q₁ (v.drop (k + 1))
    exact Or.inr ⟨hv_sup.trans (hle.trans (sInf_le_sInf_wordMap_append h p₁ e)), hsep⟩
  · simp only [↓reduceIte] at hle hsep
    have hv_inf := hv_app ▸ sInf_le_sInf_wordMap_append h q₁ (v.drop (k + 1))
    exact Or.inl ⟨hsep, (sSup_wordMap_append_le h p₁ e).trans (hle.trans hv_inf)⟩

/-- **Separating cylinder**: if `u, v : Word (Fin N)` of equal length first disagree at `k`
(`k + 2 < u.length`) and `u.drop (k + 1)` is not in `AdjacencyTailCase N hN u[k]`, then
there exists an equal-length word `w` sharing the prefix `u.take (k + 1)` such that
`wordMap Φ w '' Icc a b` lies strictly between `wordMap Φ u '' Icc a b` and
`wordMap Φ v '' Icc a b`. -/
theorem exists_separating_word_of_not_adjacencyTailCase {N : ℕ} (hN : 2 ≤ N)
    {Φ : Fin N → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {u v : Word (Fin N)} (hlen : u.length = v.length)
    {k : ℕ} (hk_lt : k + 2 < u.length)
    (hpref : ∀ (t : ℕ) (ht : t < k), u[t]'(by omega) = v[t]'(by omega))
    (hdiff : u[k]'(by omega) ≠ v[k]'(by omega))
    (hnot : ¬ AdjacencyTailCase N hN (u[k]'(by omega)) (u.drop (k + 1))) :
    ∃ w : Word (Fin N), w.length = u.length ∧ w ≠ u ∧ w ≠ v ∧
      u.take (k + 1) <+: w ∧
      ((sSup (wordMap Φ u '' Icc a b) ≤ sInf (wordMap Φ w '' Icc a b) ∧
        sSup (wordMap Φ w '' Icc a b) ≤ sInf (wordMap Φ v '' Icc a b)) ∨
       (sSup (wordMap Φ v '' Icc a b) ≤ sInf (wordMap Φ w '' Icc a b) ∧
        sSup (wordMap Φ w '' Icc a b) ≤ sInf (wordMap Φ u '' Icc a b))) := by
  let p₁ := u.take (k + 1); let q₁ := v.take (k + 1)
  have hlen1 : p₁.length = q₁.length := by simp [p₁, q₁]; omega
  have hne1 : p₁ ≠ q₁ := fun heq ↦ hdiff (by
    have hpk : p₁[k]'(by simp [p₁]; omega) = u[k]'(by omega) := List.getElem_take
    have hqk : q₁[k]'(by simp [q₁]; omega) = v[k]'(by omega) := List.getElem_take
    exact hpk.symm.trans
      ((getElem_eq_of_eq heq (by simp [p₁]; omega) (by simp [q₁]; omega)).trans hqk))
  rcases sSup_le_sInf_or_sSup_le_sInf_of_ne h hlen1 hne1 with hle | hle
  · exact exists_separating_word_aux hN h hord hlen hk_lt hpref hdiff hnot true hle
  · exact exists_separating_word_aux hN h hord hlen hk_lt hpref hdiff hnot false hle

end AdjacencyClassification

/-! ### Section 3: Non-Adjacency Along Periodic Suffixes -/

section NonAdjacency

private lemma eq_of_tail_const_step {α : Type*} {tail : List α} {a : ℕ}
    (ha1 : a + 1 < tail.length) (h0 : ∃ c, tail = List.replicate tail.length c) :
    tail[a]'(by omega) = tail[a + 1]'ha1 := by
  obtain ⟨c, hc⟩ := h0
  rw [getElem_eq_of_eq hc (by omega) (by simp; omega),
    getElem_eq_of_eq hc ha1 (by simp only [List.length_replicate]; exact ha1)]
  simp

private lemma eq_of_tail_cons_step {α : Type*} {tail : List α} {a : ℕ} (ha0 : 1 ≤ a)
    (ha1 : a + 1 < tail.length)
    (h0 : ∃ c₀ c₁, tail = c₀ :: List.replicate (tail.length - 1) c₁) :
    tail[a]'(by omega) = tail[a + 1]'ha1 := by
  obtain ⟨c₀, c₁, hc⟩ := h0
  rw [getElem_eq_of_eq hc (by omega) (by simp; omega),
    getElem_eq_of_eq hc ha1 (by simp; omega)]
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩; simp

private lemma not_adjacencyTailCase_of_periodic_tail {N : ℕ} (hN : 2 ≤ N) (i_n : Fin N)
    {tail : Word (Fin N)} (hlen : 4 ≤ tail.length)
    (hdiff_pair : ∃ a : ℕ, 1 ≤ a ∧ ∃ ha : a + 1 < tail.length,
      tail[a]'(by omega) ≠ tail[a + 1]'ha)
    (hwrap : tail[0]'(by omega) = tail[tail.length - 1]'(by omega))
    (hprev : i_n = tail[tail.length - 2]'(by omega)) :
    ¬ AdjacencyTailCase N hN i_n tail := by
  intro hadj
  let zero : Fin N := ⟨0, by omega⟩; let last : Fin N := ⟨N - 1, by omega⟩
  have hz_ne : zero ≠ last := Fin.ne_of_lt (by simp [zero, last, Fin.lt_def]; omega)
  have hpar : ¬ Even (tail.length - 2) ↔ Even (tail.length - 1) := by
    have hsucc : tail.length - 1 = (tail.length - 2) + 1 := by omega
    rw [hsucc, Nat.even_add_one]
  rcases hadj with (h0 | hL | h0L | hL0) | ⟨hpat, hneL⟩ | ⟨hpat, hne0⟩
  · obtain ⟨a, _, ha1, hne⟩ := hdiff_pair; exact hne (eq_of_tail_const_step ha1 ⟨zero, h0⟩)
  · obtain ⟨a, _, ha1, hne⟩ := hdiff_pair; exact hne (eq_of_tail_const_step ha1 ⟨last, hL⟩)
  · obtain ⟨a, ha0, ha1, hne⟩ := hdiff_pair
    exact hne (eq_of_tail_cons_step ha0 ha1 ⟨zero, last, h0L⟩)
  · obtain ⟨a, ha0, ha1, hne⟩ := hdiff_pair
    exact hne (eq_of_tail_cons_step ha0 ha1 ⟨last, zero, hL0⟩)
  · have h0 := hpat 0 (by omega); simp only [Even.zero, ↓reduceIte] at h0
    have ha := hpat (tail.length - 2) (by omega)
    have hb := hpat (tail.length - 1) (by omega); rw [← hwrap, h0] at hb
    by_cases hev : Even (tail.length - 1)
    · simp only [hpar.mpr hev, ↓reduceIte] at ha; exact hneL (hprev.trans ha)
    · simp only [hev, ↓reduceIte] at hb; exact hz_ne hb
  · have h0 := hpat 0 (by omega); simp only [Even.zero, ↓reduceIte] at h0
    have ha := hpat (tail.length - 2) (by omega)
    have hb := hpat (tail.length - 1) (by omega); rw [← hwrap, h0] at hb
    by_cases hev : Even (tail.length - 1)
    · simp only [hpar.mpr hev, ↓reduceIte] at ha; exact hne0 (hprev.trans ha)
    · simp only [hev, ↓reduceIte] at hb; exact hz_ne hb.symm

private lemma getElem_seqRestrict_lt {α : Type*} (ω : ℕ → α) {m j : ℕ} (hj : j < m) :
    (seqRestrict ω m)[j]'((length_seqRestrict ω m).symm ▸ hj) = ω j := by
  induction m generalizing ω j with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      simpa [seqRestrict_succ, seqShift_apply] using ih (seqShift ω) (Nat.lt_of_succ_lt_succ hj)

private lemma seqRestrict_add_eq {α : Type*} (ω : ℕ → α) (n m : ℕ) :
    seqRestrict ω (n + m) = seqRestrict ω n ++ seqRestrict (fun k ↦ ω (n + k)) m := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  have hj' : j < n + m := by simpa using hj
  rw [getElem_seqRestrict_lt ω hj']
  by_cases hjn : j < n
  · rw [List.getElem_append_left (by simp [hjn]), getElem_seqRestrict_lt ω hjn]
  · have hjn' : (seqRestrict ω n).length ≤ j := by simp; omega
    rw [List.getElem_append_right hjn', getElem_seqRestrict_lt _ (by simp; omega)]
    congr 1; simp [Nat.add_sub_cancel' (by simp at hjn; omega)]

private lemma take_add_of_len {α : Type*} (l₁ l₂ : List α) (m : ℕ) :
    (l₁ ++ l₂).take (l₁.length + m) = l₁ ++ l₂.take m := by
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private lemma nonAdjacency_step_data {N : ℕ} (hN : 2 ≤ N)
    {τ : Word (Fin N)} (hτ_len : 3 ≤ τ.length)
    (hτ_ne : τ[0]'(by omega) ≠ τ[1]'(by omega))
    (ω : ℕ → Fin N) (N₀ : ℕ) :
    ∃ n ≥ N₀, ∃ (p_len k : ℕ), ∃ (_ : n ≤ p_len) (_ : p_len ≤ n + 3 * τ.length),
      let u := (seqRestrict ω n ++ τ ++ τ ++ τ).take p_len
      let v := seqRestrict ω p_len
      ∃ (_ : k + 2 < u.length) (_ : u.length = v.length),
        (∀ (t : ℕ) (ht : t < k), u[t]'(by omega) = v[t]'(by omega)) ∧
        u[k]'(by omega) ≠ v[k]'(by omega) ∧
        ¬ AdjacencyTailCase N hN (u[k]'(by omega)) (u.drop (k + 1)) := by
  have ht0 : 0 < τ.length := by omega
  have ht1 : 1 < τ.length := by omega
  have ht2 : 2 < τ.length := by omega
  by_cases hinf : Set.Infinite {m : ℕ | ω m ≠ τ[0]'ht0}
  · obtain ⟨n, hn_mem, hn_ge⟩ := hinf.exists_gt N₀
    have hn_ne : ω n ≠ τ[0]'ht0 := hn_mem
    let p_len := n + τ.length + 2
    let u := (seqRestrict ω n ++ τ ++ τ ++ τ).take p_len
    let v := seqRestrict ω p_len
    have hu_len : u.length = p_len := by dsimp [u]; rw [List.length_take]; simp; omega
    have hv_len : v.length = p_len := length_seqRestrict ω p_len
    have hu_eq : u = seqRestrict ω n ++ (τ ++ [τ[0]'ht0, τ[1]'ht1]) := by
      dsimp [u]
      rw [List.append_assoc (seqRestrict ω n ++ τ),
        show p_len = (seqRestrict ω n ++ τ).length + 2 by simp [p_len], take_add_of_len,
        List.append_assoc]
      congr 1; congr 1
      refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
      have hj2 : j < 2 := by simp only [List.length_take, List.length_append] at hj; omega
      rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;>
        simp [List.getElem_append_left, ht0, ht1]
    have hdrop : u.drop (n + 1) = τ.drop 1 ++ [τ[0]'ht0, τ[1]'ht1] := by
      rw [hu_eq, List.drop_append]
      have h0 : (seqRestrict ω n).drop (n + 1) = [] := List.drop_of_length_le (by simp)
      rw [h0, List.nil_append, show n + 1 - (seqRestrict ω n).length = 1 by simp]
      simp [List.drop_append_of_le_length (by omega : 1 ≤ τ.length)]
    have hu_n : u[n]'(by rw [hu_len]; omega) = τ[0]'ht0 := by
      rw [getElem_eq_of_eq hu_eq (by rw [hu_len]; omega) (by simp),
        List.getElem_append_right (by simp)]
      simp [List.getElem_append_left ht0]
    have hnot : ¬ AdjacencyTailCase N hN (u[n]'(by rw [hu_len]; omega)) (u.drop (n + 1)) := by
      rw [hu_n, hdrop]
      refine not_adjacencyTailCase_of_periodic_tail hN _ (by simp; omega)
        ⟨τ.length - 1, by omega, by simp, ?_⟩ ?_ ?_
      · rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
        simpa [show τ.length - 1 - (τ.length - 1) = 0 by omega,
          show τ.length - (τ.length - 1) = 1 by omega] using hτ_ne
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]; simp
      · rw [List.getElem_append_right (by simp)]; simp
    have hpref : ∀ (t : ℕ) (ht : t < n),
        u[t]'(by rw [hu_len]; omega) = v[t]'(by rw [hv_len]; omega) := fun t ht ↦ by
      rw [getElem_eq_of_eq hu_eq (by rw [hu_len]; omega) (by simp; omega),
        List.getElem_append_left (by simp; omega),
        getElem_seqRestrict_lt ω ht, getElem_seqRestrict_lt ω (by omega)]
    have hdiff : u[n]'(by rw [hu_len]; omega) ≠ v[n]'(by rw [hv_len]; omega) := by
      rw [hu_n, getElem_seqRestrict_lt ω (by omega)]; exact hn_ne.symm
    exact ⟨n, hn_ge.le, p_len, n, by omega, by omega, by rw [hu_len]; omega,
      hu_len.trans hv_len.symm, hpref, hdiff, hnot⟩
  · rw [Set.not_infinite] at hinf
    have hfin_nat : ∃ M : ℕ, ∀ m ≥ M, ω m = τ[0]'ht0 := by
      by_cases hemp : hinf.toFinset.Nonempty
      · refine ⟨hinf.toFinset.max' hemp + 1, fun m hm ↦ ?_⟩
        by_contra hne
        have := Finset.le_max' hinf.toFinset m (hinf.mem_toFinset.mpr hne); omega
      · exact ⟨0, fun m _ ↦ by_contra fun hne ↦ hemp ⟨m, hinf.mem_toFinset.mpr hne⟩⟩
    obtain ⟨M, hM⟩ := hfin_nat
    let n := max N₀ M; let p_len := n + τ.length + 3
    let u := (seqRestrict ω n ++ τ ++ τ ++ τ).take p_len; let v := seqRestrict ω p_len
    have hu_len : u.length = p_len := by dsimp [u]; rw [List.length_take]; simp; omega
    have hv_len : v.length = p_len := length_seqRestrict ω p_len
    have hu_eq : u = seqRestrict ω n ++ (τ ++ [τ[0]'ht0, τ[1]'ht1, τ[2]'ht2]) := by
      dsimp [u]
      rw [List.append_assoc (seqRestrict ω n ++ τ),
        show p_len = (seqRestrict ω n ++ τ).length + 3 by simp [p_len], take_add_of_len,
        List.append_assoc]
      congr 1; congr 1
      refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
      have hj3 : j < 3 := by simp only [List.length_take, List.length_append] at hj; omega
      rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl <;>
        simp [List.getElem_append_left, ht0, ht1, ht2]
    have hdrop : u.drop (n + 2) = τ.drop 2 ++ [τ[0]'ht0, τ[1]'ht1, τ[2]'ht2] := by
      rw [hu_eq, List.drop_append]
      have h0 : (seqRestrict ω n).drop (n + 2) = [] := List.drop_of_length_le (by simp)
      rw [h0, List.nil_append, show n + 2 - (seqRestrict ω n).length = 2 by simp]
      simp [List.drop_append_of_le_length (by omega : 2 ≤ τ.length)]
    have hu_n1 : u[n + 1]'(by rw [hu_len]; omega) = τ[1]'ht1 := by
      rw [getElem_eq_of_eq hu_eq (by rw [hu_len]; omega) (by simp),
        List.getElem_append_right (by simp)]
      simp [List.getElem_append_left ht1]
    have hnot : ¬ AdjacencyTailCase N hN (u[n + 1]'(by rw [hu_len]; omega)) (u.drop (n + 2)) := by
      rw [hu_n1, hdrop]
      refine not_adjacencyTailCase_of_periodic_tail hN _ (by simp; omega)
        ⟨τ.length - 2, by omega, by simp, ?_⟩ ?_ ?_
      · rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
        simpa [show τ.length - 2 - (τ.length - 2) = 0 by omega,
          show τ.length - 1 - (τ.length - 2) = 1 by omega] using hτ_ne
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]; simp
      · rw [List.getElem_append_right (by simp)]; simp
    have hpref : ∀ (t : ℕ) (ht : t < n + 1),
        u[t]'(by rw [hu_len]; omega) = v[t]'(by rw [hv_len]; omega) := fun t ht ↦ by
      rw [getElem_eq_of_eq hu_eq (by rw [hu_len]; omega) (by simp; omega),
        getElem_seqRestrict_lt ω (by omega)]
      by_cases htn : t < n
      · rw [List.getElem_append_left (by simp; omega), getElem_seqRestrict_lt ω htn]
      · have hteq : t = n := by omega
        subst hteq
        rw [List.getElem_append_right (by simp)]
        simp [List.getElem_append_left ht0, hM n (le_max_right N₀ M)]
    have hdiff : u[n + 1]'(by rw [hu_len]; omega) ≠ v[n + 1]'(by rw [hv_len]; omega) := by
      rw [hu_n1, getElem_seqRestrict_lt ω (by omega), hM (n + 1) (by omega)]
      exact hτ_ne.symm
    exact ⟨n, le_max_left N₀ M, p_len, n + 1, by omega, by omega, by rw [hu_len]; omega,
      hu_len.trans hv_len.symm, hpref, hdiff, hnot⟩

/-- **Non-adjacency along periodic suffixes**: for any finite word `τ` of length `≥ 3` with
`τ[0] ≠ τ[1]` and any infinite coding sequence `ω : ℕ → Fin N`, there exist infinitely many `n`
for which the cylinder intervals `wordMap Φ (seqRestrict ω (n + 3 * τ.length)) '' Icc a b` and
`wordMap Φ (seqRestrict ω n ++ τ ++ τ ++ τ) '' Icc a b` do not share an endpoint (and are in fact
disjoint). -/
theorem infinite_not_hasCommonEndpoint_wordMap_Icc {N : ℕ} (hN : 2 ≤ N) {Φ : Fin N → ℝ → ℝ}
    {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {τ : Word (Fin N)} (hτ_len : 3 ≤ τ.length)
    (hτ_ne : τ[0]'(by omega) ≠ τ[1]'(by omega))
    (ω : ℕ → Fin N) :
    {n : ℕ | ¬ HasCommonEndpoint
      (wordMap Φ (seqRestrict ω (n + 3 * τ.length)) '' Icc a b)
      (wordMap Φ (seqRestrict ω n ++ τ ++ τ ++ τ) '' Icc a b)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro N₀
  obtain ⟨n, hn, p_len, k, hn_le_p, hp_le, hk_lt, hlen, hpref, hdiff, hnot⟩ :=
    nonAdjacency_step_data hN hτ_len hτ_ne ω (N₀ + 1)
  refine ⟨n, ?_, by omega⟩
  let u := (seqRestrict ω n ++ τ ++ τ ++ τ).take p_len; let v := seqRestrict ω p_len
  have hne : u ≠ v := fun heq ↦ hdiff (by simp only [u, v, heq])
  have hdisj_uv : Disjoint (wordMap Φ u '' Icc a b) (wordMap Φ v '' Icc a b) := by
    rw [← not_hasCommonEndpoint_wordMap_Icc_iff_disjoint h hlen hne]; intro hadj
    exact hnot (adjacency_possibilities hN h hord hlen hk_lt hpref hdiff hadj).2
  have hv_ext : v <+: seqRestrict ω (n + 3 * τ.length) := by
    dsimp [v]
    rw [show n + 3 * τ.length = p_len + (n + 3 * τ.length - p_len) by omega, seqRestrict_add_eq]
    exact List.prefix_append _ _
  have hsub_u : wordMap Φ (seqRestrict ω n ++ τ ++ τ ++ τ) '' Icc a b ⊆ wordMap Φ u '' Icc a b := by
    rcases List.take_prefix p_len (seqRestrict ω n ++ τ ++ τ ++ τ) with ⟨s, hs⟩
    rw [← hs, wordMap_append, image_comp]; exact image_mono (h.wordMap_mapsTo_X s).image_subset
  have hsub_v : wordMap Φ (seqRestrict ω (n + 3 * τ.length)) '' Icc a b ⊆
      wordMap Φ v '' Icc a b := by
    rcases hv_ext with ⟨s, hs⟩
    rw [← hs, wordMap_append, image_comp]; exact image_mono (h.wordMap_mapsTo_X s).image_subset
  have hdisj_big := hdisj_uv.symm.mono hsub_v hsub_u
  have hlen_big : (seqRestrict ω (n + 3 * τ.length)).length =
      (seqRestrict ω n ++ τ ++ τ ++ τ).length := by simp; ring
  have hne_big : seqRestrict ω (n + 3 * τ.length) ≠ seqRestrict ω n ++ τ ++ τ ++ τ := fun heq ↦ by
    have hne_emp := (h.nonempty_X.image (wordMap Φ (seqRestrict ω n ++ τ ++ τ ++ τ))).ne_empty
    exact hne_emp (disjoint_self.mp (heq ▸ hdisj_big))
  exact (not_hasCommonEndpoint_wordMap_Icc_iff_disjoint h hlen_big hne_big).mpr hdisj_big

/-- **Infinitely many separating cylinders**: under the hypotheses of
`infinite_not_hasCommonEndpoint_wordMap_Icc`, there exist infinitely many `n` admitting a
level-`(n + 3 * τ.length)` cylinder `wordMap Φ w '' Icc a b` extending `seqRestrict ω n` that
separates `h.codingMap ω` from `wordMap Φ (seqRestrict ω n ++ τ ++ τ ++ τ) '' Icc a b`. -/
theorem infinite_exists_separating_cylinder_wordMap_Icc {N : ℕ} (hN : 2 ≤ N)
    {Φ : Fin N → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {τ : Word (Fin N)} (hτ_len : 3 ≤ τ.length)
    (hτ_ne : τ[0]'(by omega) ≠ τ[1]'(by omega))
    (ω : ℕ → Fin N) :
    {n : ℕ | ∃ w : Word (Fin N), w.length = n + 3 * τ.length ∧
      seqRestrict ω n <+: w ∧
      ((sSup (wordMap Φ (seqRestrict ω n ++ τ ++ τ ++ τ) '' Icc a b) ≤
          sInf (wordMap Φ w '' Icc a b) ∧
        sSup (wordMap Φ w '' Icc a b) ≤ h.codingMap ω) ∨
       (h.codingMap ω ≤ sInf (wordMap Φ w '' Icc a b) ∧
        sSup (wordMap Φ w '' Icc a b) ≤
          sInf (wordMap Φ (seqRestrict ω n ++ τ ++ τ ++ τ) '' Icc a b)))}.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro N₀
  obtain ⟨n, hn, p_len, k, hn_le_p, hp_le, hk_lt, hlen, hpref, hdiff, hnot⟩ :=
    nonAdjacency_step_data hN hτ_len hτ_ne ω (N₀ + 1)
  let u := (seqRestrict ω n ++ τ ++ τ ++ τ).take p_len; let v := seqRestrict ω p_len
  have hu_len : u.length = p_len := by dsimp [u]; rw [List.length_take]; simp; omega
  obtain ⟨w₀, hw₀_len, _, _, hw₀_pref, hsep⟩ :=
    exists_separating_word_of_not_adjacencyTailCase hN h hord hlen hk_lt hpref hdiff hnot
  have hn_le_k1 : n ≤ k + 1 := by
    by_contra hgt
    have hu_t : u[k]'(by omega) = (seqRestrict ω n)[k]'(by simp; omega) := by
      have heq_ass : seqRestrict ω n ++ τ ++ τ ++ τ = seqRestrict ω n ++ (τ ++ τ ++ τ) := by
        simp [List.append_assoc]
      have htake_u : u[k]'(by omega) = (seqRestrict ω n ++ (τ ++ τ ++ τ))[k]'(by simp; omega) :=
        (List.getElem_take : u[k]'(by omega) = _).trans
          (getElem_eq_of_eq heq_ass (by simp; omega) (by simp; omega))
      rw [htake_u, List.getElem_append_left (by simp; omega)]
    have hv_t : v[k]'(by rw [length_seqRestrict]; omega) =
        (seqRestrict ω n)[k]'(by simp; omega) := by
      dsimp [v]; rw [getElem_seqRestrict_lt ω (by omega), getElem_seqRestrict_lt ω (by omega)]
    exact hdiff (hu_t.trans hv_t.symm)
  have hprefix_u : seqRestrict ω n <+: u := by
    have htake : (seqRestrict ω n ++ τ ++ τ ++ τ).take n = seqRestrict ω n := by
      rw [List.append_assoc, List.append_assoc, List.take_left' (by simp)]
    rw [← htake]; exact List.take_prefix_take_left hn_le_p
  have hpref_n_u : seqRestrict ω n <+: u.take (k + 1) := by
    have htake : u.take n = seqRestrict ω n := by
      rcases hprefix_u with ⟨s, hs⟩; rw [← hs, List.take_left' (by simp)]
    rw [← htake]; exact List.take_prefix_take_left hn_le_k1
  let w := w₀ ++ List.replicate (n + 3 * τ.length - p_len) ⟨0, by omega⟩
  have hw_len : w.length = n + 3 * τ.length := by simp [w, hw₀_len]; omega
  have hu_inf : sInf (wordMap Φ u '' Icc a b) ≤
      sInf (wordMap Φ (seqRestrict ω n ++ τ ++ τ ++ τ) '' Icc a b) := by
    rcases List.take_prefix p_len (seqRestrict ω n ++ τ ++ τ ++ τ) with ⟨s, hs⟩
    rw [← hs]; exact sInf_le_sInf_wordMap_append h u s
  have hu_sup : sSup (wordMap Φ (seqRestrict ω n ++ τ ++ τ ++ τ) '' Icc a b) ≤
      sSup (wordMap Φ u '' Icc a b) := by
    rcases List.take_prefix p_len (seqRestrict ω n ++ τ ++ τ ++ τ) with ⟨s, hs⟩
    rw [← hs]; exact sSup_wordMap_append_le h u s
  have hx_mem := h.codingMap_mem_wordMap_image ω p_len
  have hx_inf := csInf_le (h.isCompact_wordMap_image_X v).bddBelow hx_mem
  have hx_sup := le_csSup (h.isCompact_wordMap_image_X v).bddAbove hx_mem
  refine ⟨n, ⟨w, hw_len, hpref_n_u.trans (hw₀_pref.trans (List.prefix_append _ _)), ?_⟩, by omega⟩
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hu_sup.trans (h1.trans (sInf_le_sInf_wordMap_append h w₀ _)),
      (sSup_wordMap_append_le h w₀ _).trans (h2.trans hx_inf)⟩
  · exact Or.inr ⟨hx_sup.trans (h1.trans (sInf_le_sInf_wordMap_append h w₀ _)),
      (sSup_wordMap_append_le h w₀ _).trans (h2.trans hu_inf)⟩

end NonAdjacency

/-! ### Section 4: Finite Periodic Birkhoff-Ratio Collapse -/

section CohomologyCollapse

private lemma cifsPressure_zero_pos_of_nontrivial {ι : Type*} [Finite ι] [Nontrivial ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V) :
    0 < cifsPressure Φ V 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have he : ∀ n : ℕ, (Fin n → ι) ≃ {w : Word ι // w.length = n} := fun n ↦
    ⟨fun f ↦ ⟨List.ofFn f, by simp⟩, fun w j ↦ w.1[j.1]'(by rw [w.2]; exact j.2),
      fun f ↦ by ext j; simp,
      fun w ↦ Subtype.ext (List.ext_getElem (by simp [w.2]) fun j hj _ ↦ by simp)⟩
  have hsum_eq : ∀ n : ℕ, cifsPressureSum Φ V n 0 = ((Fintype.card ι : ℝ≥0∞) ^ n) := fun n ↦ by
    rw [cifsPressureSum_def, ← (he n).tsum_eq, tsum_fintype]; simp [Real.rpow_zero]
  have htend : Tendsto (fun n : ℕ ↦ ((Real.log ((Fintype.card ι : ℝ) ^ n) / (n : ℝ) : ℝ) : EReal))
      atTop (𝓝 (cifsPressure Φ V 0)) := by
    refine (h.tendsto_cifsPressure 0).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hfin : cifsPressureSum Φ V n 0 ≠ ⊤ := by
      rw [hsum_eq n]; exact (ENNReal.pow_lt_top (ENNReal.natCast_lt_top _)).ne
    simp only [hfin, (h.cifsPressureSum_pos n 0).ne', ↓reduceIte]
    rw [hsum_eq n, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  have hconst : (fun n : ℕ ↦ ((Real.log ((Fintype.card ι : ℝ) ^ n) / (n : ℝ) : ℝ) : EReal))
      =ᶠ[atTop] fun _ ↦ ((Real.log (Fintype.card ι) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.log_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have hP0 : cifsPressure Φ V 0 = ((Real.log (Fintype.card ι) : ℝ) : EReal) :=
    tendsto_nhds_unique htend (tendsto_const_nhds.congr' hconst.symm)
  rw [hP0, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact Real.log_pos (by exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)

/-- **Finite periodic Birkhoff-ratio collapse**: if `ψ` is `ρ`-Hölder (`0 < ρ < 1`) with
topological pressure `sftTopologicalPressure (FullRel ι) ψ = 0` and the set
`periodicBirkhoffRatios (oneDimGeometricPotential h) ψ l₀` is finite, then `ψ` is cohomologous
to `(dimH h.limitSet).toReal • oneDimGeometricPotential h` and
`periodicBirkhoffRatios (oneDimGeometricPotential h) ψ l₀ = {(dimH h.limitSet).toReal}`. -/
theorem isFullShiftCohomologous_dimH_of_finite_periodicBirkhoffRatios
    {ι : Type*} [Fintype ι] [Nontrivial ι] {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hP : sftTopologicalPressure (FullRel ι) ψ = 0) (l₀ : ℕ)
    (hfin : (periodicBirkhoffRatios (oneDimGeometricPotential h) ψ l₀).Finite) :
    IsFullShiftCohomologous ψ ((dimH h.limitSet).toReal • oneDimGeometricPotential h) ∧
      periodicBirkhoffRatios (oneDimGeometricPotential h) ψ l₀ = {(dimH h.limitSet).toReal} := by
  let φ := oneDimGeometricPotential h
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨_, _, hφ_neg⟩ := oneDimGeometricPotential_neg h
  let ρ' := max ρφ ρ
  have hρ'0 : 0 < ρ' := lt_of_lt_of_le hρφ.1 (le_max_left _ _)
  have hρ'1 : ρ' < 1 := max_lt hρφ.2 hρ.2
  have hφ' : IsOneSidedHolder ρ' φ := hφ_hol.mono (le_max_left _ _)
  have hψ' : IsOneSidedHolder ρ' ψ := hψ.mono (le_max_right _ _)
  obtain ⟨c, hcoh, hsing, _, _⟩ :=
    exists_isFullShiftCohomologous_smul_of_finite_periodicBirkhoffRatios
      hρ'0 hρ'1 hφ' hψ' (fun y ↦ (hφ_neg y).2) l₀ hfin
  have hPc_sft : sftTopologicalPressure (FullRel ι) (c • φ) = 0 := by
    rw [← sftTopologicalPressure_eq_of_isFullShiftCohomologous_of_isOneSidedHolder
      (hφ'.smul c) hcoh, hP]
  obtain ⟨hc_ne_top, hc_ne_bot, hPc_eq⟩ := sftTopologicalPressure_smul_oneDimGeometricPotential h c
  have hPc_zero : cifsPressure Φ V c = 0 := by
    rw [← EReal.coe_toReal hc_ne_top hc_ne_bot, ← hPc_eq, hPc_sft, EReal.coe_zero]
  have hcifs_lt_top : ∀ t : ℝ, cifsPressure Φ V t < ⊤ := fun t ↦
    (h.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top t).mpr (by
      rw [cifsPressureSum_one, tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)
  have hP0_lt : cifsPressure Φ V ((0 : NNReal) : ℝ) < ⊤ := hcifs_lt_top 0
  have hfin_param : cifsFinitenessParam Φ V = 0 :=
    nonpos_iff_eq_zero.mp (cifsFinitenessParam_le_of_pressure_lt_top Φ V hP0_lt)
  let s : ℝ := (dimH h.limitSet).toReal
  have hs_pos : 0 < s := by
    by_contra hle; push Not at hle
    exact absurd ((cifsPressure_zero_pos_of_nontrivial h).trans_le
      ((h.cifsPressure_antitone hle).trans h.cifsPressure_dimH_le_zero)) (lt_irrefl (0 : EReal))
  have hdim_pos : 0 < dimH h.limitSet := by
    rw [← ENNReal.ofReal_toReal (Real.dimH_ne_top h.limitSet)]
    exact ENNReal.ofReal_pos.mpr hs_pos
  have hPs_zero : cifsPressure Φ V s = 0 :=
    h.cifsPressure_eq_zero_of_lt_dimH (hfin_param ▸ hdim_pos)
  have hcs : c = s := by
    rcases lt_trichotomy c s with hlt | rfl | hgt
    · exact absurd (h.cifsPressure_strictAnti_of_lt_top hlt (hcifs_lt_top c))
        (by rw [hPc_zero, hPs_zero]; exact lt_irrefl (0 : EReal))
    · rfl
    · exact absurd (h.cifsPressure_strictAnti_of_lt_top hgt (hcifs_lt_top s))
        (by rw [hPc_zero, hPs_zero]; exact lt_irrefl (0 : EReal))
  subst hcs
  exact ⟨hcoh, hsing⟩

end CohomologyCollapse

end Papers.arxiv_2509_11527
