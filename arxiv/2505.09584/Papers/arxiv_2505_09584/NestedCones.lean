module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, John Sabol, Roan Talbut, Ruriko
   Yoshida, "Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics", arXiv:2505.09584v1,
   https://arxiv.org/abs/2505.09584v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Connectivity
public import PaperLib.Combinatorics.Matroid.Flat
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bergman Fans, Nested Sets, and Nested Set Cones

This module formalizes the Bergman fan $\widetilde{\mathcal{B}}(M)$ (the space of $M$-ultrametrics)
of a matroid $M$ on a finite ground set, proper nonempty connected flats of $M$,
Feichtner–Sturmfels nested sets of connected flats together with their laminarity and circuit
non-covering properties, and the polyhedral nested set cones $K_{\mathcal{S}}^0$ and
$K_{\mathcal{S}}$ together with linear independence of their indicator generators, convexity,
closedness, and relative interior (`intrinsicInterior ℝ`) characterizations.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_09584.circuitArgmax`: the subset $\mathrm{argmax}_{e \in C} w_e$ of elements
  of $C$ maximizing $w$.
- `Papers.arxiv_2505_09584.bergmanFan`: the Bergman fan $\widetilde{\mathcal{B}}(M)$ of
  $M$-ultrametrics in $\mathbb{R}^\iota$.
- `Papers.arxiv_2505_09584.indicatorVec`: the $0$–$1$ indicator vector $\mathbf{1}_F$ of a subset
  $F \subseteq \iota$.
- `Papers.arxiv_2505_09584.IsConnectedFlat`: proper nonempty connected flats of $M$.
- `Papers.arxiv_2505_09584.IsNestedSet`: Feichtner–Sturmfels nested sets of connected flats,
  together with laminarity (`IsNestedSet.disjoint_of_incomparable`) and circuit non-covering
  (`IsNestedSet.two_le_ncard_sdiff_biUnion_of_isCircuit`).
- `Papers.arxiv_2505_09584.nestedConeOrigin`, `Papers.arxiv_2505_09584.nestedCone`,
  `Papers.arxiv_2505_09584.nestedConeBoundary`: origin-pointed cones $K_{\mathcal{S}}^0$,
  lineality-invariant cones $K_{\mathcal{S}}$, cone relative boundaries, linear independence of
  generators, convexity, closedness, and `intrinsicInterior ℝ` characterizations
  (`IsNestedSet.intrinsicInterior_nestedConeOrigin`, `IsNestedSet.intrinsicInterior_nestedCone`).

## Source correspondence

In `prototype.tex`:
- Section 2.2, `defn: bergman fan` (lines 254–262, 273): `circuitArgmax`, `bergmanFan`.
- Section 2.2 (lines 263–271): `IsConnectedFlat`, `IsNestedSet`, `indicatorVec`,
  `nestedConeOrigin`, `nestedCone`, `nestedConeBoundary`,
  `IsNestedSet.intrinsicInterior_nestedConeOrigin`, `IsNestedSet.intrinsicInterior_nestedCone`.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

namespace Papers.arxiv_2505_09584

open Set Matroid
open scoped BigOperators

/-! ### 1. Circuit Argmax and the Bergman Fan -/

section BergmanFan

variable {ι : Type*}

/-- The subset $\mathrm{argmax}_{e \in C} w_e = \{e \in C \mid \forall f \in C,\, w_f \le w_e\}$
of elements of $C$ maximizing a weight vector $w : \iota \to \mathbb{R}$. -/
def circuitArgmax (C : Set ι) (w : ι → ℝ) : Set ι := {e ∈ C | ∀ f ∈ C, w f ≤ w e}

/-- Unfolded definition of `circuitArgmax`. -/
theorem circuitArgmax_def (C : Set ι) (w : ι → ℝ) :
    circuitArgmax C w = {e ∈ C | ∀ f ∈ C, w f ≤ w e} := rfl

/-- Membership characterization for `circuitArgmax`. -/
@[simp]
theorem mem_circuitArgmax {C : Set ι} {w : ι → ℝ} {e : ι} :
    e ∈ circuitArgmax C w ↔ e ∈ C ∧ ∀ f ∈ C, w f ≤ w e := Iff.rfl

/-- `circuitArgmax C w` is always contained in `C`. -/
theorem circuitArgmax_subset (C : Set ι) (w : ι → ℝ) : circuitArgmax C w ⊆ C := fun _ h ↦ h.1

/-- The argmax of the empty set is empty. -/
@[simp]
theorem circuitArgmax_empty (w : ι → ℝ) : circuitArgmax (∅ : Set ι) w = ∅ := by ext; simp

/-- On a finite ground type, `circuitArgmax C w` is nonempty whenever `C` is nonempty. -/
theorem circuitArgmax_nonempty [Finite ι] {C : Set ι} (hC : C.Nonempty) (w : ι → ℝ) :
    (circuitArgmax C w).Nonempty := by
  obtain ⟨e, he, hmax⟩ := (toFinite C).toFinset.exists_max_image w (by simpa using hC)
  exact ⟨e, by simpa using he, fun f hf ↦ hmax f (by simpa using hf)⟩

/-- On a constant vector, `circuitArgmax C` equals `C`. -/
@[simp]
theorem circuitArgmax_const (C : Set ι) (c : ℝ) : circuitArgmax C (fun _ ↦ c) = C := by ext; simp

/-- Adding a constant function `fun _ ↦ c` leaves `circuitArgmax` unchanged. -/
@[simp]
theorem circuitArgmax_add_const (C : Set ι) (w : ι → ℝ) (c : ℝ) :
    circuitArgmax C (fun e ↦ w e + c) = circuitArgmax C w := by ext; simp

/-- Translating `w` by `c • 1` leaves `circuitArgmax` unchanged. -/
@[simp]
theorem circuitArgmax_add_smul_one (C : Set ι) (w : ι → ℝ) (c : ℝ) :
    circuitArgmax C (w + c • (1 : ι → ℝ)) = circuitArgmax C w := by ext; simp

/-- Translating `w` on the left by `c • 1` leaves `circuitArgmax` unchanged. -/
@[simp]
theorem circuitArgmax_smul_one_add (C : Set ι) (c : ℝ) (w : ι → ℝ) :
    circuitArgmax C (c • (1 : ι → ℝ) + w) = circuitArgmax C w := by
  rw [add_comm, circuitArgmax_add_smul_one]

/-- Scaling `w` by a positive scalar `0 < c` leaves `circuitArgmax` unchanged. -/
theorem circuitArgmax_smul_of_pos (C : Set ι) (w : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    circuitArgmax C (c • w) = circuitArgmax C w := by
  ext e; simp [Pi.smul_apply, smul_eq_mul, mul_le_mul_iff_right₀ hc]

/-- The Bergman fan $\widetilde{\mathcal{B}}(M) \subseteq \mathbb{R}^\iota$ of a matroid $M$ (the
set of $M$-ultrametrics): vectors $w$ whose maximum on every circuit of $M$ is achieved at least
twice. -/
def bergmanFan (M : Matroid ι) : Set (ι → ℝ) :=
  {w : ι → ℝ | ∀ C, M.IsCircuit C → 2 ≤ (circuitArgmax C w).ncard}

/-- Unfolded definition of `bergmanFan`. -/
theorem bergmanFan_def (M : Matroid ι) :
    bergmanFan M = {w : ι → ℝ | ∀ C, M.IsCircuit C → 2 ≤ (circuitArgmax C w).ncard} := rfl

/-- Membership characterization for `bergmanFan`. -/
@[simp]
theorem mem_bergmanFan {M : Matroid ι} {w : ι → ℝ} :
    w ∈ bergmanFan M ↔ ∀ C, M.IsCircuit C → 2 ≤ (circuitArgmax C w).ncard := Iff.rfl

/-- In a loopless finite matroid, every circuit has cardinality at least `2`. -/
theorem two_le_ncard_of_isCircuit [Finite ι] {M : Matroid ι} [M.Loopless] {C : Set ι}
    (hC : M.IsCircuit C) : 2 ≤ C.ncard := by
  obtain ⟨a, ha, b, hb, hab⟩ := loopless_iff_forall_isCircuit.mp ‹M.Loopless› C hC
  exact (ncard_pair hab).symm.trans_le (ncard_le_ncard (pair_subset ha hb) (toFinite C))

/-- Every constant vector belongs to `bergmanFan M` when `M` is loopless on a finite type. -/
theorem const_mem_bergmanFan [Finite ι] (M : Matroid ι) [M.Loopless] (c : ℝ) :
    (fun _ ↦ c) ∈ bergmanFan M := fun C hC ↦ by
  rw [circuitArgmax_const]; exact two_le_ncard_of_isCircuit hC

/-- The zero vector belongs to `bergmanFan M` when `M` is loopless on a finite type. -/
theorem zero_mem_bergmanFan [Finite ι] (M : Matroid ι) [M.Loopless] : (0 : ι → ℝ) ∈ bergmanFan M :=
  const_mem_bergmanFan M 0

/-- Every scalar multiple `c • 1` belongs to `bergmanFan M` when `M` is loopless on a finite
type. -/
theorem smul_one_mem_bergmanFan [Finite ι] (M : Matroid ι) [M.Loopless] (c : ℝ) :
    c • (1 : ι → ℝ) ∈ bergmanFan M := by simpa [Pi.smul_def] using const_mem_bergmanFan M c

/-- Translation invariance of `bergmanFan M` along the lineality space $\mathbb{R}\mathbf{1}$. -/
theorem add_smul_one_mem_bergmanFan_iff {M : Matroid ι} {w : ι → ℝ} {c : ℝ} :
    w + c • (1 : ι → ℝ) ∈ bergmanFan M ↔ w ∈ bergmanFan M := by simp [bergmanFan]

/-- Nonnegative scaling preserves `bergmanFan M` when `M` is loopless on a finite type. -/
theorem smul_mem_bergmanFan [Finite ι] {M : Matroid ι} [M.Loopless] {w : ι → ℝ}
    (hw : w ∈ bergmanFan M) {c : ℝ} (hc : 0 ≤ c) : c • w ∈ bergmanFan M := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simpa using zero_mem_bergmanFan M
  · exact fun C hC ↦ by rw [circuitArgmax_smul_of_pos C w hpos]; exact hw C hC

/-- The `0`–`1` indicator vector $\mathbf{1}_F : \iota \to \mathbb{R}$ of $F \subseteq \iota$. -/
noncomputable def indicatorVec (F : Set ι) : ι → ℝ := F.indicator 1

/-- Unfolded definition of `indicatorVec`. -/
theorem indicatorVec_def (F : Set ι) : indicatorVec F = F.indicator 1 := rfl

/-- Coordinate evaluation of `indicatorVec` on a member of `F`. -/
@[simp]
theorem indicatorVec_apply_of_mem {F : Set ι} {e : ι} (he : e ∈ F) : indicatorVec F e = 1 :=
  indicator_of_mem he 1

/-- Coordinate evaluation of `indicatorVec` outside `F`. -/
@[simp]
theorem indicatorVec_apply_of_notMem {F : Set ι} {e : ι} (he : e ∉ F) : indicatorVec F e = 0 :=
  indicator_of_notMem he 1

/-- Indicator vector of the empty set is `0`. -/
@[simp]
theorem indicatorVec_empty : indicatorVec (∅ : Set ι) = 0 := by ext; simp [indicatorVec]

/-- Indicator vector of `Set.univ` is `1`. -/
@[simp]
theorem indicatorVec_univ : indicatorVec (Set.univ : Set ι) = 1 := by ext; simp [indicatorVec]

/-- Every coordinate of `indicatorVec F` is nonnegative. -/
theorem indicatorVec_nonneg (F : Set ι) (e : ι) : 0 ≤ indicatorVec F e := by
  by_cases he : e ∈ F <;> simp [he]

/-- Additivity of `indicatorVec` across disjoint sets. -/
theorem indicatorVec_union_of_disjoint {F₁ F₂ : Set ι} (hdj : Disjoint F₁ F₂) :
    indicatorVec (F₁ ∪ F₂) = indicatorVec F₁ + indicatorVec F₂ := indicator_union_of_disjoint hdj 1

end BergmanFan

/-! ### 2. Connected Flats, Nested Sets, Laminarity, and Circuit Non-Covering -/

section NestedSets

variable {ι : Type*}

/-- A proper nonempty connected flat of `M`: a flat `F` of `M` that is nonempty, strictly proper
(`F ≠ M.E`), and has connected restriction `M ↾ F`. -/
def IsConnectedFlat (M : Matroid ι) (F : Set ι) : Prop :=
  M.IsFlat F ∧ F.Nonempty ∧ F ≠ M.E ∧ (M ↾ F).Connected

/-- Unfolded definition of `IsConnectedFlat`. -/
theorem isConnectedFlat_def (M : Matroid ι) (F : Set ι) :
    IsConnectedFlat M F ↔ M.IsFlat F ∧ F.Nonempty ∧ F ≠ M.E ∧ (M ↾ F).Connected := Iff.rfl

theorem IsConnectedFlat.isFlat {M : Matroid ι} {F : Set ι} (h : IsConnectedFlat M F) :
    M.IsFlat F := h.1

theorem IsConnectedFlat.nonempty {M : Matroid ι} {F : Set ι} (h : IsConnectedFlat M F) :
    F.Nonempty := h.2.1

theorem IsConnectedFlat.ne_ground {M : Matroid ι} {F : Set ι} (h : IsConnectedFlat M F) :
    F ≠ M.E := h.2.2.1

theorem IsConnectedFlat.connected {M : Matroid ι} {F : Set ι} (h : IsConnectedFlat M F) :
    (M ↾ F).Connected := h.2.2.2

theorem IsConnectedFlat.subset_ground {M : Matroid ι} {F : Set ι} (h : IsConnectedFlat M F) :
    F ⊆ M.E := h.isFlat.subset_ground

theorem IsConnectedFlat.ssubset_ground {M : Matroid ι} {F : Set ι} (h : IsConnectedFlat M F) :
    F ⊂ M.E := ssubset_of_subset_of_ne h.subset_ground h.ne_ground

/-- A Feichtner–Sturmfels nested set of connected flats of `M`: a collection `S` of proper nonempty
connected flats of `M` such that for every subset `A ⊆ S` of cardinality at least `2` consisting of
pairwise incomparable flats, `M ↾ M.closure (⋃₀ A)` is not connected. -/
def IsNestedSet (M : Matroid ι) (S : Set (Set ι)) : Prop :=
  (∀ F ∈ S, IsConnectedFlat M F) ∧
    ∀ A ⊆ S, 2 ≤ A.ncard →
      (∀ F₁ ∈ A, ∀ F₂ ∈ A, F₁ ≠ F₂ → ¬ (F₁ ⊆ F₂ ∨ F₂ ⊆ F₁)) →
      ¬ (M ↾ M.closure (⋃₀ A)).Connected

/-- Unfolded definition of `IsNestedSet`. -/
theorem isNestedSet_def (M : Matroid ι) (S : Set (Set ι)) :
    IsNestedSet M S ↔
      (∀ F ∈ S, IsConnectedFlat M F) ∧
        ∀ A ⊆ S, 2 ≤ A.ncard →
          (∀ F₁ ∈ A, ∀ F₂ ∈ A, F₁ ≠ F₂ → ¬ (F₁ ⊆ F₂ ∨ F₂ ⊆ F₁)) →
          ¬ (M ↾ M.closure (⋃₀ A)).Connected := Iff.rfl

/-- The empty set of flats is always a nested set. -/
@[simp]
theorem isNestedSet_empty (M : Matroid ι) : IsNestedSet M ∅ :=
  ⟨by simp, fun A hA hcard _ ↦ by rw [subset_empty_iff.mp hA, ncard_empty] at hcard; omega⟩

/-- Every singleton `{F}` of a proper nonempty connected flat is a nested set. -/
theorem isNestedSet_singleton {M : Matroid ι} {F : Set ι} (hF : IsConnectedFlat M F) :
    IsNestedSet M {F} :=
  ⟨by simpa using hF, fun A hA hcard _ ↦ by
    have hle := ncard_le_ncard hA (finite_singleton F); rw [ncard_singleton] at hle; omega⟩

/-- Any subset of a nested set is a nested set (hereditary property). -/
theorem IsNestedSet.subset {M : Matroid ι} {S S' : Set (Set ι)} (hS : IsNestedSet M S)
    (hsub : S' ⊆ S) : IsNestedSet M S' :=
  ⟨fun F hF ↦ hS.1 F (hsub hF), fun A hA ↦ hS.2 A (hA.trans hsub)⟩

/-- Binary intersection of nested sets is a nested set. -/
theorem IsNestedSet.inter {M : Matroid ι} {S₁ S₂ : Set (Set ι)} (h₁ : IsNestedSet M S₁)
    (_ : IsNestedSet M S₂) : IsNestedSet M (S₁ ∩ S₂) := h₁.subset inter_subset_left

/-- Monotonicity of `Matroid.CircuitRel` under enlarging the restriction subset `R₁ ⊆ R₂ ⊆ M.E`. -/
theorem circuitRel_restrict_mono {M : Matroid ι} {R₁ R₂ : Set ι}
    (hR : R₁ ⊆ R₂) (hR₂ : R₂ ⊆ M.E) {x y : ι} (h : (M ↾ R₁).CircuitRel x y) :
    (M ↾ R₂).CircuitRel x y := by
  rcases h with ⟨rfl, hx⟩ | ⟨C, hC, hx, hy⟩
  · exact circuitRel_refl (hR hx)
  · obtain ⟨hCM, hCR₁⟩ := (restrict_isCircuit_iff (hR.trans hR₂)).mp hC
    exact (hCM.isCircuit_restrict_of_subset (hCR₁.trans hR)).circuitRel hx hy

/-- If every pair of elements in a nonempty subset `X ⊆ M.E` of a loopless finite matroid `M` is
circuit-related in `M ↾ M.closure X`, then `M ↾ M.closure X` is connected. -/
theorem connected_restrict_closure_of_forall_circuitRel [Finite ι] {M : Matroid ι}
    [M.Loopless] {X : Set ι} (hXE : X ⊆ M.E) (hne : X.Nonempty)
    (hrel : ∀ x ∈ X, ∀ y ∈ X, (M ↾ M.closure X).CircuitRel x y) :
    (M ↾ M.closure X).Connected := by
  obtain ⟨x₀, hx₀⟩ := hne
  suffices h : ∀ z ∈ M.closure X, (M ↾ M.closure X).CircuitRel x₀ z from
    connected_of_forall_circuitRel fun u hu v hv ↦ (h u hu).symm.trans (h v hv)
  intro z hz
  by_cases hzX : z ∈ X
  · exact hrel x₀ hx₀ z hzX
  · obtain ⟨C, hCsub, hC, hzC⟩ := exists_isCircuit_of_mem_closure hz hzX
    obtain ⟨y, hyC, hyz⟩ := (loopless_iff_forall_isCircuit.mp ‹M.Loopless› C hC).exists_ne z
    have hCR : C ⊆ M.closure X := hCsub.trans (insert_subset hz (M.subset_closure X hXE))
    exact (hrel x₀ hx₀ y ((hCsub hyC).resolve_left hyz)).trans
      ((hC.isCircuit_restrict_of_subset hCR).circuitRel hyC hzC)

/-- Laminarity of nested sets: in a loopless finite matroid, any two incomparable flats in a nested
set are disjoint. -/
theorem IsNestedSet.disjoint_of_incomparable [Finite ι] {M : Matroid ι} [M.Loopless]
    {S : Set (Set ι)} (hS : IsNestedSet M S) {F₁ F₂ : Set ι} (hF₁ : F₁ ∈ S) (hF₂ : F₂ ∈ S)
    (h₁₂ : ¬ F₁ ⊆ F₂) (h₂₁ : ¬ F₂ ⊆ F₁) : Disjoint F₁ F₂ := by
  by_contra hndj
  obtain ⟨x, hx₁, hx₂⟩ := not_disjoint_iff.mp hndj
  have hne : F₁ ≠ F₂ := fun h ↦ h₁₂ h.le
  have hcf₁ := hS.1 F₁ hF₁; have hcf₂ := hS.1 F₂ hF₂
  let A : Set (Set ι) := {F₁, F₂}
  have hinc : ∀ G₁ ∈ A, ∀ G₂ ∈ A, G₁ ≠ G₂ → ¬ (G₁ ⊆ G₂ ∨ G₂ ⊆ G₁) := by
    rintro G₁ (rfl | rfl) G₂ (rfl | rfl) hG
    · exact (hG rfl).elim
    · exact not_or.mpr ⟨h₁₂, h₂₁⟩
    · exact not_or.mpr ⟨h₂₁, h₁₂⟩
    · exact (hG rfl).elim
  have hUE : F₁ ∪ F₂ ⊆ M.E := union_subset hcf₁.subset_ground hcf₂.subset_ground
  have hclE : M.closure (F₁ ∪ F₂) ⊆ M.E := M.closure_subset_ground _
  have hto_x : ∀ y ∈ F₁ ∪ F₂, (M ↾ M.closure (F₁ ∪ F₂)).CircuitRel x y := by
    rintro y (hy₁ | hy₂)
    · exact circuitRel_restrict_mono (subset_union_left.trans (M.subset_closure _ hUE)) hclE
        ((connected_iff_forall_circuitRel.mp hcf₁.connected) x hx₁ y hy₁)
    · exact circuitRel_restrict_mono (subset_union_right.trans (M.subset_closure _ hUE)) hclE
        ((connected_iff_forall_circuitRel.mp hcf₂.connected) x hx₂ y hy₂)
  refine hS.2 A (pair_subset hF₁ hF₂) (by rw [ncard_pair hne]) hinc ?_
  rw [sUnion_pair]
  exact connected_restrict_closure_of_forall_circuitRel hUE ⟨x, Or.inl hx₁⟩
    fun u hu v hv ↦ (hto_x u hu).symm.trans (hto_x v hv)

/-- Any two intersecting flats in a nested set of a loopless finite matroid are comparable. -/
theorem IsNestedSet.subset_or_subset_of_not_disjoint [Finite ι] {M : Matroid ι} [M.Loopless]
    {S : Set (Set ι)} (hS : IsNestedSet M S) {F₁ F₂ : Set ι} (hF₁ : F₁ ∈ S) (hF₂ : F₂ ∈ S)
    (h : ¬ Disjoint F₁ F₂) : F₁ ⊆ F₂ ∨ F₂ ⊆ F₁ := by
  by_contra hnot; push Not at hnot; exact h (hS.disjoint_of_incomparable hF₁ hF₂ hnot.1 hnot.2)

private theorem exists_maximal_superset_of_mem [Finite ι] {T : Set (Set ι)} {F : Set ι}
    (hF : F ∈ T) : ∃ G, Maximal (· ∈ T) G ∧ F ⊆ G := by
  obtain ⟨G, hFG, hGmax⟩ := (toFinite T).exists_le_maximal hF; exact ⟨G, hGmax, hFG⟩

/-- Key circuit non-covering property of nested sets: for any nested set `S` of a loopless finite
matroid `M` and any circuit `C` of `M`, removing all flats `F ∈ S` that do not contain `C` from
`C` leaves at least `2` elements. -/
theorem IsNestedSet.two_le_ncard_sdiff_biUnion_of_isCircuit [Finite ι] {M : Matroid ι}
    [M.Loopless] {S : Set (Set ι)} (hS : IsNestedSet M S) {C : Set ι} (hC : M.IsCircuit C) :
    2 ≤ (C \ ⋃ F ∈ {F ∈ S | ¬ C ⊆ F}, F).ncard := by
  set U := ⋃ F ∈ {F ∈ S | ¬ C ⊆ F}, F
  by_contra hlt
  have hsubsing : (C \ U).Subsingleton :=
    (ncard_le_one_iff_eq (toFinite (C \ U))).mp (by omega)
      |>.elim (fun h ↦ h ▸ subsingleton_empty) fun ⟨e, h⟩ ↦ h ▸ subsingleton_singleton
  let T : Set (Set ι) := {F ∈ S | ¬ C ⊆ F ∧ (C ∩ F).Nonempty}
  let A : Set (Set ι) := {F | Maximal (· ∈ T) F}
  have hAS : A ⊆ S := fun F hF ↦ hF.prop.1
  have hCU : C \ (C \ U) ⊆ ⋃₀ A := fun x hx ↦ by
    have hxU : x ∈ U := by_contra fun hn ↦ hx.2 ⟨hx.1, hn⟩
    simp only [U, mem_iUnion, mem_ofPred_eq] at hxU
    obtain ⟨F, ⟨hFS, hCF⟩, hxF⟩ := hxU
    obtain ⟨G, hGmax, hFG⟩ := exists_maximal_superset_of_mem (T := T) ⟨hFS, hCF, ⟨x, hx.1, hxF⟩⟩
    exact mem_sUnion_of_mem (hFG hxF) hGmax
  have hC_sub_cl : C ⊆ M.closure (⋃₀ A) := by
    rcases hsubsing.eq_empty_or_singleton with hemp | ⟨e, heq⟩
    · exact ((by simpa [hemp] using hCU : C ⊆ ⋃₀ A)).trans
        (M.subset_closure _ (sUnion_subset fun F hF ↦ (hS.1 F (hAS hF)).subset_ground))
    · exact (hC.subset_closure_sdiff_singleton e).trans
        (M.closure_subset_closure (by simpa [heq] using hCU))
  have hAnonempty : A.Nonempty := by
    obtain ⟨x, hxC⟩ := hC.nonempty
    obtain ⟨y, hyC, hyx⟩ := (loopless_iff_forall_isCircuit.mp ‹M.Loopless› C hC).exists_ne x
    have hor : x ∉ C \ U ∨ y ∉ C \ U := by
      by_contra hboth; push Not at hboth; exact hyx (hsubsing hboth.2 hboth.1)
    rcases hor with hx | hy
    · obtain ⟨G, hGA, _⟩ := hCU ⟨hxC, hx⟩; exact ⟨G, hGA⟩
    · obtain ⟨G, hGA, _⟩ := hCU ⟨hyC, hy⟩; exact ⟨G, hGA⟩
  rcases lt_or_ge A.ncard 2 with hcard1 | hcard2
  · obtain ⟨F₀, hAeq⟩ : ∃ F₀, A = {F₀} :=
      ((ncard_le_one_iff_eq (toFinite A)).mp (by omega)).resolve_left hAnonempty.ne_empty
    have hF₀T : F₀ ∈ T := (hAeq ▸ mem_singleton F₀ : F₀ ∈ A).prop
    rw [hAeq, sUnion_singleton, (hS.1 F₀ hF₀T.1).isFlat.closure] at hC_sub_cl
    exact hF₀T.2.1 hC_sub_cl
  · have hinc : ∀ F₁ ∈ A, ∀ F₂ ∈ A, F₁ ≠ F₂ → ¬ (F₁ ⊆ F₂ ∨ F₂ ⊆ F₁) := by
      rintro F₁ hF₁ F₂ hF₂ hne (h₁₂ | h₂₁)
      · exact hne (le_antisymm h₁₂ (hF₁.le_of_ge hF₂.prop h₁₂))
      · exact hne (le_antisymm (hF₂.le_of_ge hF₁.prop h₂₁) h₂₁)
    have hsUE : ⋃₀ A ⊆ M.E := sUnion_subset fun F hF ↦ (hS.1 F (hAS hF)).subset_ground
    have hclE : M.closure (⋃₀ A) ⊆ M.E := M.closure_subset_ground _
    have hC_rest : (M ↾ M.closure (⋃₀ A)).IsCircuit C := hC.isCircuit_restrict_of_subset hC_sub_cl
    obtain ⟨F₁, hF₁A⟩ := hAnonempty
    obtain ⟨x₀, hx₀C, hx₀F₁⟩ := hF₁A.prop.2.2
    have hto_x₀ : ∀ z ∈ ⋃₀ A, (M ↾ M.closure (⋃₀ A)).CircuitRel x₀ z := by
      rintro z ⟨F, hFA, hzF⟩
      obtain ⟨y, hyC, hyF⟩ := hFA.prop.2.2
      exact (hC_rest.circuitRel hx₀C hyC).trans (circuitRel_restrict_mono
        ((subset_sUnion_of_mem hFA).trans (M.subset_closure _ hsUE)) hclE
        ((connected_iff_forall_circuitRel.mp (hS.1 F (hAS hFA)).connected) y hyF z hzF))
    exact hS.2 A hAS hcard2 hinc
      (connected_restrict_closure_of_forall_circuitRel hsUE ⟨x₀, mem_sUnion_of_mem hx₀F₁ hF₁A⟩
        fun u hu v hv ↦ (hto_x₀ u hu).symm.trans (hto_x₀ v hv))

/-- Nonemptiness form of `IsNestedSet.two_le_ncard_sdiff_biUnion_of_isCircuit`. -/
theorem IsNestedSet.sdiff_biUnion_nonempty_of_isCircuit [Finite ι] {M : Matroid ι} [M.Loopless]
    {S : Set (Set ι)} (hS : IsNestedSet M S) {C : Set ι} (hC : M.IsCircuit C) :
    (C \ ⋃ F ∈ {F ∈ S | ¬ C ⊆ F}, F).Nonempty :=
  (ncard_pos (toFinite _)).mp (by have := hS.two_le_ncard_sdiff_biUnion_of_isCircuit hC; omega)

end NestedSets

/-! ### 3. Nested Cones, Linear Independence, Closedness, and Relative Interior -/

section NestedCones

/-- The origin-pointed cone
$K_{\mathcal{S}}^0 = \{-\sum_{F \in \mathcal{S}} \mu_F \mathbf{1}_F \mid \mu_F \ge 0\}$
associated to a family `S` of subsets of a finite ground type `ι`. -/
noncomputable def nestedConeOrigin {ι : Type*} [Finite ι] (S : Set (Set ι)) : Set (ι → ℝ) :=
  {w | ∃ μ : Set ι → ℝ, (∀ F ∈ S, 0 ≤ μ F) ∧
    w = - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F}

/-- Unfolded definition of `nestedConeOrigin`. -/
theorem nestedConeOrigin_def {ι : Type*} [Finite ι] (S : Set (Set ι)) :
    nestedConeOrigin S =
      {w | ∃ μ : Set ι → ℝ, (∀ F ∈ S, 0 ≤ μ F) ∧
        w = - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F} := rfl

/-- Membership characterization for `nestedConeOrigin`. -/
@[simp]
theorem mem_nestedConeOrigin {ι : Type*} [Finite ι] {S : Set (Set ι)} {w : ι → ℝ} :
    w ∈ nestedConeOrigin S ↔
      ∃ μ : Set ι → ℝ, (∀ F ∈ S, 0 ≤ μ F) ∧
        w = - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F := Iff.rfl

/-- The cone $K_{\mathcal{S}} = \{c \mathbf{1} - \sum_{F \in \mathcal{S}} \mu_F \mathbf{1}_F
\mid c \in \mathbb{R},\, \mu_F \ge 0\}$ containing the lineality space $\mathbb{R}\mathbf{1}$. -/
noncomputable def nestedCone {ι : Type*} [Finite ι] (S : Set (Set ι)) : Set (ι → ℝ) :=
  {w | ∃ (c : ℝ) (μ : Set ι → ℝ), (∀ F ∈ S, 0 ≤ μ F) ∧
    w = c • (1 : ι → ℝ) - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F}

/-- Unfolded definition of `nestedCone`. -/
theorem nestedCone_def {ι : Type*} [Finite ι] (S : Set (Set ι)) :
    nestedCone S =
      {w | ∃ (c : ℝ) (μ : Set ι → ℝ), (∀ F ∈ S, 0 ≤ μ F) ∧
        w = c • (1 : ι → ℝ) - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F} := rfl

/-- Membership characterization for `nestedCone`. -/
@[simp]
theorem mem_nestedCone {ι : Type*} [Finite ι] {S : Set (Set ι)} {w : ι → ℝ} :
    w ∈ nestedCone S ↔
      ∃ (c : ℝ) (μ : Set ι → ℝ), (∀ F ∈ S, 0 ≤ μ F) ∧
        w = c • (1 : ι → ℝ) - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F := Iff.rfl

/-- Relative boundary $\partial K := K \setminus \mathrm{relint}\, K$ of a cone or convex set
$K \subseteq \mathbb{R}^\iota$. -/
def nestedConeBoundary {ι : Type*} (K : Set (ι → ℝ)) : Set (ι → ℝ) :=
  K \ intrinsicInterior ℝ K

/-- Unfolded definition of `nestedConeBoundary`. -/
theorem nestedConeBoundary_def {ι : Type*} (K : Set (ι → ℝ)) :
    nestedConeBoundary K = K \ intrinsicInterior ℝ K := rfl

/-- Membership characterization for `nestedConeBoundary`. -/
@[simp]
theorem mem_nestedConeBoundary {ι : Type*} {K : Set (ι → ℝ)} {w : ι → ℝ} :
    w ∈ nestedConeBoundary K ↔ w ∈ K ∧ w ∉ intrinsicInterior ℝ K := Iff.rfl

/-- `0` lies in `nestedConeOrigin S`. -/
theorem zero_mem_nestedConeOrigin {ι : Type*} [Finite ι] (S : Set (Set ι)) :
    (0 : ι → ℝ) ∈ nestedConeOrigin S := ⟨0, fun _ _ ↦ le_rfl, by simp⟩

/-- `0` lies in `nestedCone S`. -/
theorem zero_mem_nestedCone {ι : Type*} [Finite ι] (S : Set (Set ι)) :
    (0 : ι → ℝ) ∈ nestedCone S := ⟨0, 0, fun _ _ ↦ le_rfl, by simp⟩

/-- Every origin-pointed cone `nestedConeOrigin S` is contained in `nestedCone S`. -/
theorem nestedConeOrigin_subset_nestedCone {ι : Type*} [Finite ι] (S : Set (Set ι)) :
    nestedConeOrigin S ⊆ nestedCone S := fun _ ⟨μ, hμ, h⟩ ↦ ⟨0, μ, hμ, by simp [h]⟩

/-- Translation invariance of `nestedCone S` along $\mathbb{R}\mathbf{1}$. -/
theorem add_smul_one_mem_nestedCone_iff {ι : Type*} [Finite ι] {S : Set (Set ι)} {w : ι → ℝ}
    {c : ℝ} : w + c • (1 : ι → ℝ) ∈ nestedCone S ↔ w ∈ nestedCone S := by
  refine ⟨fun ⟨c', μ, hμ, heq⟩ ↦ ⟨c' - c, μ, hμ, ?_⟩, fun ⟨c', μ, hμ, h⟩ ↦ ⟨c' + c, μ, hμ, ?_⟩⟩
  · ext e; have h := congr_fun heq e
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h ⊢
    linarith
  · subst h; ext e
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith

/-- Monotonicity of `nestedConeOrigin` in `S`. -/
theorem nestedConeOrigin_mono {ι : Type*} [Finite ι] {S₁ S₂ : Set (Set ι)} (h : S₁ ⊆ S₂) :
    nestedConeOrigin S₁ ⊆ nestedConeOrigin S₂ := by
  classical
  rintro w ⟨μ, hμ, rfl⟩
  refine ⟨fun F ↦ if F ∈ S₁ then μ F else 0,
    fun F _ ↦ by by_cases hF₁ : F ∈ S₁ <;> simp [hF₁, hμ F], congr_arg Neg.neg ?_⟩
  have hsub : (toFinite S₁).toFinset ⊆ (toFinite S₂).toFinset := fun F hF ↦ by
    simpa using h (by simpa using hF)
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun F hF ↦ by simp [show F ∈ S₁ by simpa using hF]
  · exact fun F _ hFnot ↦ by simp [show F ∉ S₁ by simpa using hFnot]

/-- Monotonicity of `nestedCone` in `S`. -/
theorem nestedCone_mono {ι : Type*} [Finite ι] {S₁ S₂ : Set (Set ι)} (h : S₁ ⊆ S₂) :
    nestedCone S₁ ⊆ nestedCone S₂ := by
  rintro w ⟨c, μ, hμ, rfl⟩
  obtain ⟨μ', hμ', heq⟩ := nestedConeOrigin_mono h ⟨μ, hμ, rfl⟩
  exact ⟨c, μ', hμ', by rw [sub_eq_add_neg, heq, ← sub_eq_add_neg]⟩

/-- Unconnectedness of the union of maximal elements in any nested set prevents covering a connected
superset `R ⊆ M.E`. -/
private theorem sdiff_sUnion_nonempty_of_connected {ι : Type*} [Finite ι] {M : Matroid ι}
    {T : Set (Set ι)} (hT : IsNestedSet M T) {R : Set ι} (hRE : R ⊆ M.E) (hRne : R.Nonempty)
    (hRcl : M.closure R = R) (hRconn : (M ↾ R).Connected) (hssub : ∀ G ∈ T, G ⊂ R) :
    (R \ ⋃₀ T).Nonempty := by
  let A : Set (Set ι) := {G | Maximal (· ∈ T) G}
  have hsubA : ⋃₀ T ⊆ ⋃₀ A := fun x ⟨G, hGT, hxG⟩ ↦ by
    obtain ⟨H, hHmax, hGH⟩ := exists_maximal_superset_of_mem hGT
    exact mem_sUnion_of_mem (hGH hxG) hHmax
  suffices hne : (R \ ⋃₀ A).Nonempty from hne.mono (sdiff_subset_sdiff Subset.rfl hsubA)
  rcases A.eq_empty_or_nonempty with hemp | hAne
  · simpa [hemp] using hRne
  · rcases lt_or_ge A.ncard 2 with hcard1 | hcard2
    · obtain ⟨G₀, hAeq⟩ : ∃ G₀, A = {G₀} :=
        ((ncard_le_one_iff_eq (toFinite A)).mp (by omega)).resolve_left hAne.ne_empty
      rw [hAeq, sUnion_singleton]
      exact exists_of_ssubset (hssub G₀ (hAeq ▸ mem_singleton G₀ : G₀ ∈ A).prop)
    · have hinc : ∀ G₁ ∈ A, ∀ G₂ ∈ A, G₁ ≠ G₂ → ¬ (G₁ ⊆ G₂ ∨ G₂ ⊆ G₁) := by
        rintro G₁ hG₁ G₂ hG₂ hne (h₁₂ | h₂₁)
        · exact hne (le_antisymm h₁₂ (hG₁.le_of_ge hG₂.prop h₁₂))
        · exact hne (le_antisymm (hG₂.le_of_ge hG₁.prop h₂₁) h₂₁)
      have hsUR : ⋃₀ A ⊆ R := sUnion_subset fun G hG ↦ (hssub G hG.prop).subset
      have hclR : M.closure (⋃₀ A) ⊆ R := (M.closure_subset_closure hsUR).trans_eq hRcl
      have hcl_ne : M.closure (⋃₀ A) ≠ R := fun heq ↦
        hT.2 A (fun G hG ↦ hG.prop) hcard2 hinc (heq ▸ hRconn)
      obtain ⟨x, hxR, hxcl⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hclR hcl_ne)
      exact ⟨x, hxR, fun hxU ↦ hxcl (M.subset_closure _ (hsUR.trans hRE) hxU)⟩

/-- For any flat `F₀ ∈ S` in a nested set `S`, the union of all proper subflats `G ∈ S` (`G ⊂ F₀`)
is a strict subset of `F₀`. -/
theorem IsNestedSet.sdiff_proper_subflats_nonempty {ι : Type*} [Finite ι] {M : Matroid ι}
    {S : Set (Set ι)} (hS : IsNestedSet M S) {F₀ : Set ι} (hF₀ : F₀ ∈ S) :
    (F₀ \ ⋃ G ∈ {G ∈ S | G ⊂ F₀}, G).Nonempty := by
  have hcf := hS.1 F₀ hF₀
  have h1 := sdiff_sUnion_nonempty_of_connected
    (hS.subset fun (_ : Set ι) (h : _ ∈ {G ∈ S | G ⊂ F₀}) ↦ h.1)
    hcf.subset_ground hcf.nonempty hcf.isFlat.closure hcf.connected
    fun _ (h : _ ∈ {G ∈ S | G ⊂ F₀}) ↦ h.2
  simpa [sUnion_eq_biUnion] using h1

/-- In a connected matroid `M`, the union `⋃₀ S` of any nested set `S` is strictly contained in
`M.E` whenever `M.E` is nonempty. -/
theorem IsNestedSet.ground_sdiff_sUnion_nonempty {ι : Type*} [Finite ι] {M : Matroid ι}
    [M.Connected] {S : Set (Set ι)} (hS : IsNestedSet M S) (hEne : M.E.Nonempty) :
    (M.E \ ⋃₀ S).Nonempty :=
  sdiff_sUnion_nonempty_of_connected hS Subset.rfl hEne M.closure_ground
    (by rwa [M.restrict_ground_eq_self]) fun F hF ↦ (hS.1 F hF).ssubset_ground

/-- Linear independence of the indicator vectors $\{\mathbf{1}_F \mid F \in \mathcal{S}\}$ of any
nested set $\mathcal{S}$ in a loopless finite matroid. -/
theorem IsNestedSet.eq_zero_of_sum_smul_indicatorVec_eq_zero {ι : Type*} [Finite ι]
    {M : Matroid ι} [M.Loopless] {S : Set (Set ι)} (hS : IsNestedSet M S) {a : Set ι → ℝ}
    (hsum : ∑ F ∈ (toFinite S).toFinset, a F • indicatorVec F = 0) :
    ∀ F ∈ S, a F = 0 := by
  intro F hFS; by_contra haF
  obtain ⟨F₀, hF₀max, _⟩ := exists_maximal_superset_of_mem (T := {G ∈ S | a G ≠ 0}) ⟨hFS, haF⟩
  have hF₀S : F₀ ∈ S := hF₀max.prop.1
  obtain ⟨j, hjF₀, hjnot⟩ := hS.sdiff_proper_subflats_nonempty hF₀S
  simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hjnot
  have heval := congr_fun hsum j; rw [Finset.sum_apply, Pi.zero_apply] at heval
  have hsingle : ∑ G ∈ (toFinite S).toFinset, (a G • indicatorVec G) j = a F₀ := by
    rw [Finset.sum_eq_single F₀]
    · simp [hjF₀]
    · intro G hGfin hGne
      have hGS : G ∈ S := by simpa using hGfin
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hjG : j ∈ G
      · rcases hS.subset_or_subset_of_not_disjoint hGS hF₀S
          (not_disjoint_iff.mpr ⟨j, hjG, hjF₀⟩) with hGF₀ | hF₀G
        · exact False.elim (hjnot G ⟨hGS, ssubset_of_subset_of_ne hGF₀ hGne⟩ hjG)
        · simp [show a G = 0 from by_contra fun hnz ↦
            hGne (le_antisymm (hF₀max.le_of_ge ⟨hGS, hnz⟩ hF₀G) hF₀G)]
      · simp [hjG]
    · exact fun hnot ↦ False.elim (hnot (by simpa using hF₀S))
  exact hF₀max.prop.2 (hsingle ▸ heval)

/-- Linear independence of $\{\mathbf{1}\} \cup \{\mathbf{1}_F \mid F \in \mathcal{S}\}$ for any
nested set $\mathcal{S}$ of a loopless connected finite matroid on a nonempty ground type. -/
theorem IsNestedSet.eq_zero_of_smul_one_add_sum_indicatorVec_eq_zero {ι : Type*} [Finite ι]
    [Nonempty ι] {M : Matroid ι} [M.Loopless] [M.Connected] {S : Set (Set ι)}
    (hS : IsNestedSet M S) {c : ℝ} {a : Set ι → ℝ}
    (hsum : c • (1 : ι → ℝ) + ∑ F ∈ (toFinite S).toFinset, a F • indicatorVec F = 0) :
    c = 0 ∧ ∀ F ∈ S, a F = 0 := by
  have hex : ∃ x₀ : ι, x₀ ∉ ⋃₀ S := by
    rcases M.E.eq_empty_or_nonempty with hemp | hEne
    · exact ⟨Classical.arbitrary ι, fun ⟨F, hFS, hxF⟩ ↦
        notMem_empty _ (hemp ▸ (hS.1 F hFS).subset_ground hxF)⟩
    · obtain ⟨x₀, _, hx₀⟩ := hS.ground_sdiff_sUnion_nonempty hEne; exact ⟨x₀, hx₀⟩
  obtain ⟨x₀, hx₀⟩ := hex
  have hc : c = 0 := by
    have heval := congr_fun hsum x₀
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply,
      Pi.zero_apply] at heval
    have h0 : ∑ F ∈ (toFinite S).toFinset, a F * indicatorVec F x₀ = 0 :=
      Finset.sum_eq_zero fun F hFfin ↦ by
        simp [show x₀ ∉ F from fun h ↦ hx₀ (mem_sUnion_of_mem h (by simpa using hFfin))]
    linarith
  exact ⟨hc, hS.eq_zero_of_sum_smul_indicatorVec_eq_zero (by simpa [hc] using hsum)⟩

/-- Convexity of `nestedConeOrigin S`. -/
theorem convex_nestedConeOrigin {ι : Type*} [Finite ι] (S : Set (Set ι)) :
    Convex ℝ (nestedConeOrigin S) := by
  rintro w₁ ⟨μ₁, hμ₁, rfl⟩ w₂ ⟨μ₂, hμ₂, rfl⟩ t₁ t₂ ht₁ ht₂ _
  refine ⟨fun F ↦ t₁ * μ₁ F + t₂ * μ₂ F,
    fun F hF ↦ add_nonneg (mul_nonneg ht₁ (hμ₁ F hF)) (mul_nonneg ht₂ (hμ₂ F hF)), ?_⟩
  ext e; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul]
  have hlin : ∑ x ∈ (toFinite S).toFinset, (t₁ * μ₁ x + t₂ * μ₂ x) * indicatorVec x e =
      t₁ * ∑ x ∈ (toFinite S).toFinset, μ₁ x * indicatorVec x e +
        t₂ * ∑ x ∈ (toFinite S).toFinset, μ₂ x * indicatorVec x e := by
    simp_rw [right_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linarith

/-- Convexity of `nestedCone S`. -/
theorem convex_nestedCone {ι : Type*} [Finite ι] (S : Set (Set ι)) :
    Convex ℝ (nestedCone S) := by
  rintro w₁ ⟨c₁, μ₁, hμ₁, rfl⟩ w₂ ⟨c₂, μ₂, hμ₂, rfl⟩ t₁ t₂ ht₁ ht₂ ht
  obtain ⟨μ, hμ, heq⟩ := convex_nestedConeOrigin S ⟨μ₁, hμ₁, rfl⟩ ⟨μ₂, hμ₂, rfl⟩ ht₁ ht₂ ht
  refine ⟨t₁ * c₁ + t₂ * c₂, μ, hμ, ?_⟩
  ext e; have h := congr_fun heq e
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.one_apply,
    Finset.sum_apply, smul_eq_mul, mul_one] at h ⊢
  linarith

private theorem intrinsicInterior_eq_interior_of_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} (hU : Convex ℝ U)
    (hne : (interior U).Nonempty) : intrinsicInterior ℝ U = interior U := by
  have htop : affineSpan ℝ U = ⊤ := hU.interior_nonempty_iff_affineSpan_eq_top.mp hne
  let φ : (affineSpan ℝ U) ≃ₜ E :=
    (Homeomorph.setCongr (by rw [htop]; rfl)).trans (Homeomorph.Set.univ E)
  have hcoe : ((↑) : affineSpan ℝ U → E) = φ := by ext; rfl
  rw [intrinsicInterior, hcoe, ← φ.preimage_interior, image_preimage_eq _ φ.surjective]

private theorem image_closed_and_intrinsicInterior_of_injective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) (hinj : Function.Injective L)
    (U : Set E) :
    (IsClosed U → IsClosed (L '' U)) ∧
      intrinsicInterior ℝ (L '' U) = L '' intrinsicInterior ℝ U := by
  let W : Submodule ℝ F := LinearMap.range L
  let eL : E ≃ₗ[ℝ] W := LinearEquiv.ofInjective L hinj
  have hcomp : (L : E → F) = W.subtypeₗᵢ.toAffineIsometry ∘ eL.toAffineEquiv := by ext; rfl
  refine ⟨fun hU ↦ (W.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.comp
    eL.toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding).isClosedMap U hU, ?_⟩
  rw [hcomp, image_comp, AffineIsometry.intrinsicInterior_image,
    AffineEquiv.intrinsicInterior_image, image_comp]

private theorem interior_nonneg_orthant {α : Type*} [Finite α] :
    interior {x : α → ℝ | ∀ a, 0 ≤ x a} = {x : α → ℝ | ∀ a, 0 < x a} := by
  let _ : Fintype α := Fintype.ofFinite α
  ext x; constructor
  · intro hx a
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    classical
    let y : α → ℝ := Function.update x a (x a - ε / 2)
    have hy_mem : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro b
      by_cases hba : b = a
      · subst hba
        have hdist : dist (y b) (x b) = ε / 2 := by
          simp only [y, Function.update_self, Real.dist_eq]
          rw [show x b - ε / 2 - x b = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
        linarith
      · simp [y, hba, hε]
    have hnonneg : 0 ≤ y a := hball hy_mem a; simp only [y, Function.update_self] at hnonneg
    linarith
  · intro hx
    have hopen : IsOpen {z : α → ℝ | ∀ a, 0 < z a} := by
      rw [show {z : α → ℝ | ∀ a, 0 < z a} = ⋂ a : α, (fun z : α → ℝ ↦ z a) ⁻¹' Set.Ioi 0 by
        ext; simp]
      exact isOpen_iInter_of_finite fun a ↦ isOpen_Ioi.preimage (continuous_apply a)
    exact mem_interior.mpr ⟨{z | ∀ a, 0 < z a}, fun z hz a ↦ (hz a).le, hopen, hx⟩

private noncomputable def coneOriginLinearMap {ι : Type*} [Finite ι] (S : Set (Set ι)) :
    ({F // F ∈ (toFinite S).toFinset} → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x := - ∑ F ∈ (toFinite S).toFinset.attach, x F • indicatorVec F.1
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib, neg_add_rev, add_comm]
  map_smul' r x := by simp [mul_smul, ← Finset.smul_sum]

private theorem coneOriginLinearMap_injective {ι : Type*} [Finite ι] {M : Matroid ι} [M.Loopless]
    {S : Set (Set ι)} (hS : IsNestedSet M S) : Function.Injective (coneOriginLinearMap S) := by
  intro x y hxy
  have hdiff : coneOriginLinearMap S (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  classical
  let a : Set ι → ℝ := fun F ↦ if h : F ∈ (toFinite S).toFinset then (x - y) ⟨F, h⟩ else 0
  have hsum : ∑ F ∈ (toFinite S).toFinset, a F • indicatorVec F = 0 := by
    have heq : ∑ F ∈ (toFinite S).toFinset, a F • indicatorVec F =
        ∑ F ∈ (toFinite S).toFinset.attach, (x - y) F • indicatorVec F.1 := by
      rw [← Finset.sum_attach (toFinite S).toFinset (fun F ↦ a F • indicatorVec F)]
      exact Finset.sum_congr rfl fun F _ ↦ by
        dsimp only [a]; split_ifs with h <;> [rfl; exact False.elim (h F.2)]
    exact heq.trans (neg_eq_zero.mp hdiff)
  ext F
  have ha := hS.eq_zero_of_sum_smul_indicatorVec_eq_zero hsum F.1
    ((Set.Finite.mem_toFinset _).mp F.2)
  dsimp only [a] at ha; split_ifs at ha with h
  · simp only [Pi.sub_apply] at ha; linarith
  · exact False.elim (h F.2)

private theorem coneOriginLinearMap_image_orthant {ι : Type*} [Finite ι] (S : Set (Set ι))
    (P : ℝ → Prop) {d : ℝ} (hd : P d) :
    coneOriginLinearMap S '' {x | ∀ F, P (x F)} =
      {w | ∃ μ : Set ι → ℝ, (∀ F ∈ S, P (μ F)) ∧
        w = - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F} := by
  classical
  ext w; constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun F ↦ if h : F ∈ (toFinite S).toFinset then x ⟨F, h⟩ else d,
      fun F _ ↦ by dsimp only; split_ifs with hfin <;> [exact hx ⟨F, hfin⟩; exact hd], ?_⟩
    simp only [coneOriginLinearMap, LinearMap.coe_mk, AddHom.coe_mk, neg_inj]
    rw [← Finset.sum_attach (toFinite S).toFinset
      (fun F ↦ (if h : F ∈ (toFinite S).toFinset then x ⟨F, h⟩ else d) • indicatorVec F)]
    exact Finset.sum_congr rfl fun F _ ↦ by split_ifs with h <;> [rfl; exact False.elim (h F.2)]
  · rintro ⟨μ, hμ, rfl⟩
    refine ⟨fun F ↦ μ F.1, fun F ↦ hμ F.1 ((Set.Finite.mem_toFinset _).mp F.2), ?_⟩
    simp only [coneOriginLinearMap, LinearMap.coe_mk, AddHom.coe_mk, neg_inj]
    exact Finset.sum_attach (toFinite S).toFinset (fun F ↦ μ F • indicatorVec F)

/-- Closedness of `nestedConeOrigin S` for any nested set `S` of a loopless finite matroid. -/
theorem IsNestedSet.isClosed_nestedConeOrigin {ι : Type*} [Finite ι] {M : Matroid ι} [M.Loopless]
    {S : Set (Set ι)} (hS : IsNestedSet M S) : IsClosed (nestedConeOrigin S) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let α := {F // F ∈ (toFinite S).toFinset}
  let U : Set (α → ℝ) := {x | ∀ F, 0 ≤ x F}
  have hU : IsClosed U := by
    rw [show U = ⋂ F : α, (fun x : α → ℝ ↦ x F) ⁻¹' Set.Ici 0 by ext; simp [U]]
    exact isClosed_iInter fun F ↦ isClosed_Ici.preimage (continuous_apply F)
  rw [show nestedConeOrigin S = coneOriginLinearMap S '' U from
    (coneOriginLinearMap_image_orthant S (0 ≤ ·) le_rfl).symm]
  exact (image_closed_and_intrinsicInterior_of_injective (coneOriginLinearMap S)
    (coneOriginLinearMap_injective hS) U).1 hU

/-- Relative interior (`intrinsicInterior ℝ`) characterization of `nestedConeOrigin S` via strictly
positive weights $\mu_F > 0$. -/
theorem IsNestedSet.intrinsicInterior_nestedConeOrigin {ι : Type*} [Finite ι] {M : Matroid ι}
    [M.Loopless] {S : Set (Set ι)} (hS : IsNestedSet M S) :
    intrinsicInterior ℝ (nestedConeOrigin S) =
      {w | ∃ μ : Set ι → ℝ, (∀ F ∈ S, 0 < μ F) ∧
        w = - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let U : Set ({F // F ∈ (toFinite S).toFinset} → ℝ) := {x | ∀ F, 0 ≤ x F}
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb _ F ↦
    add_nonneg (mul_nonneg ha (hx F)) (mul_nonneg hb (hy F))
  have hU_ne : (interior U).Nonempty :=
    ⟨fun _ ↦ 1, by rw [interior_nonneg_orthant]; exact fun _ ↦ zero_lt_one⟩
  rw [show nestedConeOrigin S = coneOriginLinearMap S '' U from
      (coneOriginLinearMap_image_orthant S (0 ≤ ·) le_rfl).symm,
    (image_closed_and_intrinsicInterior_of_injective (coneOriginLinearMap S)
      (coneOriginLinearMap_injective hS) U).2,
    intrinsicInterior_eq_interior_of_nonempty hU_conv hU_ne, interior_nonneg_orthant,
    coneOriginLinearMap_image_orthant S (0 < ·) zero_lt_one]

private noncomputable def coneLinearMap {ι : Type*} [Finite ι] (S : Set (Set ι)) :
    (ℝ × ({F // F ∈ (toFinite S).toFinset} → ℝ)) →ₗ[ℝ] (ι → ℝ) where
  toFun p := p.1 • (1 : ι → ℝ) + coneOriginLinearMap S p.2
  map_add' p q := by simp [add_smul, add_add_add_comm]
  map_smul' r p := by simp [mul_smul, smul_add]

private theorem coneLinearMap_injective {ι : Type*} [Finite ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] {S : Set (Set ι)} (hS : IsNestedSet M S) :
    Function.Injective (coneLinearMap S) := by
  intro p q hpq
  have hdiff : coneLinearMap S (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  classical
  let a : Set ι → ℝ :=
    fun F ↦ if h : F ∈ (toFinite S).toFinset then -((p.2 - q.2) ⟨F, h⟩) else 0
  have hsum :
      (p.1 - q.1) • (1 : ι → ℝ) + ∑ F ∈ (toFinite S).toFinset, a F • indicatorVec F = 0 := by
    have heq : ∑ F ∈ (toFinite S).toFinset, a F • indicatorVec F =
        coneOriginLinearMap S (p.2 - q.2) := by
      rw [← Finset.sum_attach (toFinite S).toFinset (fun F ↦ a F • indicatorVec F)]
      simp only [coneOriginLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun F _ ↦ by
        dsimp only [a]; split_ifs with h <;> [exact neg_smul _ _; exact False.elim (h F.2)]
    exact heq ▸ hdiff
  obtain ⟨hc, ha⟩ := hS.eq_zero_of_smul_one_add_sum_indicatorVec_eq_zero hsum
  ext
  · linarith
  · rename_i F
    have hF := ha F.1 ((Set.Finite.mem_toFinset _).mp F.2)
    dsimp only [a] at hF; split_ifs at hF with h
    · simp only [Pi.sub_apply, neg_eq_zero] at hF; linarith
    · exact False.elim (h F.2)

private theorem coneLinearMap_image_orthant {ι : Type*} [Finite ι] (S : Set (Set ι))
    (P : ℝ → Prop) {d : ℝ} (hd : P d) :
    coneLinearMap S '' (Set.univ ×ˢ {x | ∀ F, P (x F)}) =
      {w | ∃ (c : ℝ) (μ : Set ι → ℝ), (∀ F ∈ S, P (μ F)) ∧
        w = c • (1 : ι → ℝ) - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F} := by
  ext w; constructor
  · rintro ⟨⟨c, x⟩, ⟨_, hx⟩, rfl⟩
    obtain ⟨μ, hμ, heq⟩ :=
      (Set.ext_iff.mp (coneOriginLinearMap_image_orthant S P hd) (coneOriginLinearMap S x)).mp
        ⟨x, hx, rfl⟩
    exact ⟨c, μ, hμ, by simp [coneLinearMap, heq, sub_eq_add_neg]⟩
  · rintro ⟨c, μ, hμ, rfl⟩
    obtain ⟨x, hx, heq⟩ :=
      (Set.ext_iff.mp (coneOriginLinearMap_image_orthant S P hd)
        (- ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F)).mpr ⟨μ, hμ, rfl⟩
    exact ⟨⟨c, x⟩, ⟨trivial, hx⟩, by simp [coneLinearMap, heq, sub_eq_add_neg]⟩

/-- Closedness of `nestedCone S` for any nested set `S` of a loopless connected finite matroid. -/
theorem IsNestedSet.isClosed_nestedCone {ι : Type*} [Finite ι] {M : Matroid ι} [M.Loopless]
    [M.Connected] {S : Set (Set ι)} (hS : IsNestedSet M S) : IsClosed (nestedCone S) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with _ | _
  · exact Set.Subsingleton.isClosed (fun x _ y _ ↦ Subsingleton.elim x y)
  · let α := {F // F ∈ (toFinite S).toFinset}
    let U : Set (ℝ × (α → ℝ)) := Set.univ ×ˢ {x | ∀ F, 0 ≤ x F}
    have hU : IsClosed U := isClosed_univ.prod (by
      rw [show {x : α → ℝ | ∀ F, 0 ≤ x F} = ⋂ F : α, (fun x : α → ℝ ↦ x F) ⁻¹' Set.Ici 0 by
        ext; simp]
      exact isClosed_iInter fun F ↦ isClosed_Ici.preimage (continuous_apply F))
    rw [show nestedCone S = coneLinearMap S '' U from
      (coneLinearMap_image_orthant S (0 ≤ ·) le_rfl).symm]
    exact (image_closed_and_intrinsicInterior_of_injective (coneLinearMap S)
      (coneLinearMap_injective hS) U).1 hU

/-- Relative interior (`intrinsicInterior ℝ`) characterization of `nestedCone S` via strictly
positive weights $\mu_F > 0$ along with the lineality parameter $c \in \mathbb{R}$. -/
theorem IsNestedSet.intrinsicInterior_nestedCone {ι : Type*} [Finite ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] {S : Set (Set ι)} (hS : IsNestedSet M S) :
    intrinsicInterior ℝ (nestedCone S) =
      {w | ∃ (c : ℝ) (μ : Set ι → ℝ), (∀ F ∈ S, 0 < μ F) ∧
        w = c • (1 : ι → ℝ) - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let U : Set (ℝ × ({F // F ∈ (toFinite S).toFinset} → ℝ)) := Set.univ ×ˢ {x | ∀ F, 0 ≤ x F}
  have hU_conv : Convex ℝ U :=
    convex_univ.prod fun x hx y hy a b ha hb _ F ↦
      add_nonneg (mul_nonneg ha (hx F)) (mul_nonneg hb (hy F))
  have hU_int : interior U = Set.univ ×ˢ {x | ∀ F, 0 < x F} := by
    rw [interior_prod_eq, interior_univ, interior_nonneg_orthant]
  have hU_ne : (interior U).Nonempty :=
    ⟨(0, fun _ ↦ 1), by rw [hU_int]; exact ⟨trivial, fun _ ↦ zero_lt_one⟩⟩
  rw [show nestedCone S = coneLinearMap S '' U from
      (coneLinearMap_image_orthant S (0 ≤ ·) le_rfl).symm,
    (image_closed_and_intrinsicInterior_of_injective (coneLinearMap S)
      (coneLinearMap_injective hS) U).2,
    intrinsicInterior_eq_interior_of_nonempty hU_conv hU_ne, hU_int,
    coneLinearMap_image_orthant S (0 < ·) zero_lt_one]

end NestedCones

end Papers.arxiv_2505_09584
