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

public import Papers.arxiv_2505_09584.NestedCones

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nested Set Fan Partition, Circuit-Argmax Inclusions, and Maximal Cones

This module formalizes the Feichtner–Sturmfels nested set fan $\mathcal{N}(M)$ of a loopless
connected finite matroid $M$, the canonical sublevel-component nested set associated to any
$M$-ultrametric $w \in \widetilde{\mathcal{B}}(M)$, the partition of $\widetilde{\mathcal{B}}(M)$
into relative interiors (`intrinsicInterior ℝ`) of nested set cones, the circuit-argmax
characterizations of cone inclusion, strict inclusion, cone equality, cone membership, and cone
relative boundary, and the non-constancy of points in relative interiors of maximal cones when
$2 \le \mathrm{rank}(M)$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_09584.IsNestedSet.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone`:
  explicit formula $\mathrm{argmax}_{e \in C} w_e = C \setminus \bigcup_{F \in \mathcal{S},\,
  C \not\subseteq F} F$ on the relative interior of $K_{\mathcal{S}}$.
- `Papers.arxiv_2505_09584.nestedSetOfUltrametric`: canonical nested set of connected sublevel
  components associated to an $M$-ultrametric $w$.
- `Papers.arxiv_2505_09584.nestedFan`, `Papers.arxiv_2505_09584.nestedFanOrigin`:
  the nested set fan $\mathcal{N}(M)$ and its origin-pointed counterpart $\mathcal{N}_0(M)$.
- `Papers.arxiv_2505_09584.existsUnique_nestedSet_mem_intrinsicInterior`,
  `Papers.arxiv_2505_09584.sUnion_nestedFan_eq_bergmanFan`,
  `Papers.arxiv_2505_09584.disjoint_intrinsicInterior_of_mem_nestedFan`:
  partition of `bergmanFan M` into disjoint relative interiors of nested set cones.
- `Papers.arxiv_2505_09584.nestedCone_subset_iff_forall_circuitArgmax_subset`,
  `Papers.arxiv_2505_09584.nestedCone_ssubset_iff_circuitArgmax`,
  `Papers.arxiv_2505_09584.nestedCone_eq_iff_forall_circuitArgmax_eq`,
  `Papers.arxiv_2505_09584.mem_nestedCone_iff_forall_circuitArgmax_subset`,
  `Papers.arxiv_2505_09584.mem_nestedConeBoundary_iff_exists_circuitArgmax_ssubset`:
  circuit-argmax characterizations of cone inclusion, strict inclusion, equality, membership, and
  relative boundary.
- `Papers.arxiv_2505_09584.IsMaximalNestedCone`,
  `Papers.arxiv_2505_09584.exists_maximalNestedCone_superset`,
  `Papers.arxiv_2505_09584.exists_circuit_nonconst_of_mem_intrinsicInterior_maximal`:
  maximal cones of $\mathcal{N}(M)$ and existence of a circuit on which $w$ is non-constant for
  every $w \in \mathrm{relint}\, K$ when $2 \le \mathrm{rank}(M)$.

## Source correspondence

In `prototype.tex`:
- Section 2.2, `lem: nested argmax` and `eqn: bergman inclusion` (lines 275–338, 517–520):
  `IsNestedSet.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone`,
  `existsUnique_nestedSet_mem_intrinsicInterior`, `sUnion_nestedFan_eq_bergmanFan`,
  `nestedCone_subset_iff_forall_circuitArgmax_subset`,
  `nestedCone_ssubset_iff_circuitArgmax`, `nestedCone_eq_iff_forall_circuitArgmax_eq`,
  `mem_nestedCone_iff_forall_circuitArgmax_subset`,
  `mem_nestedConeBoundary_iff_exists_circuitArgmax_ssubset`.
- Section 3.1 (line 475): `IsMaximalNestedCone`, `exists_maximalNestedCone_superset`,
  `exists_circuit_nonconst_of_mem_intrinsicInterior_maximal`.

## Formalization Notes

None in the scope of this module (note that non-constancy of points in relative interiors of
maximal cones on line 475 holds for matroids of rank at least $2$, formalized explicitly as
`2 ≤ M.rank` in `exists_circuit_nonconst_of_mem_intrinsicInterior_maximal`).
-/

@[expose] public section

namespace Papers.arxiv_2505_09584

open Set Matroid
open scoped BigOperators

/-! ### 1. Circuit Argmax Formula, Nested Set Fan Cover, and Cone Inclusions -/

section NestedFan

/-- Explicit circuit-argmax formula on the relative interior of a nested cone: for any nested set
`S` and any vector `w = c • 1 - ∑_{F ∈ S} μ F • indicatorVec F` with `μ F > 0` for all `F ∈ S`,
the argmax of `w` on any nonempty set `C` is `C \ ⋃_{F ∈ S, ¬ C ⊆ F} F` whenever the latter is
nonempty. -/
private theorem circuitArgmax_eq_sdiff_biUnion_of_pos_weights {ι : Type*} [Finite ι]
    {S : Set (Set ι)} {c : ℝ} {μ : Set ι → ℝ} (hμ : ∀ F ∈ S, 0 < μ F) {C : Set ι}
    (hCne : (C \ ⋃ F ∈ {F ∈ S | ¬ C ⊆ F}, F).Nonempty) :
    circuitArgmax C (c • (1 : ι → ℝ) - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F) =
      C \ ⋃ F ∈ {F ∈ S | ¬ C ⊆ F}, F := by
  classical
  set w := c • (1 : ι → ℝ) - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F
  set C' := C \ ⋃ F ∈ {F ∈ S | ¬ C ⊆ F}, F
  obtain ⟨e₀, he₀⟩ := hCne
  have hmem_iff : ∀ x ∈ C, x ∈ C' ↔ ∀ F ∈ S, x ∈ F → C ⊆ F := fun x hxC ↦ by
    simp only [C', mem_sdiff, hxC, true_and, mem_iUnion, mem_ofPred_eq, not_exists]
    exact ⟨fun h F hFS hxF ↦ by_contra fun hCF ↦ h F ⟨hFS, hCF⟩ hxF,
      fun h F ⟨hFS, hCF⟩ hxF ↦ hCF (h F hFS hxF)⟩
  have hval_eq : ∀ x ∈ C', w x = c - ∑ F ∈ (toFinite S).toFinset.filter (C ⊆ ·), μ F := by
    intro x hxC'
    have hx_imp := (hmem_iff x hxC'.1).mp hxC'
    simp only [w, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_apply, Finset.sum_filter]
    refine congr_arg (c - ·) (Finset.sum_congr rfl fun F hFfin ↦ ?_)
    have hFS : F ∈ S := (Set.Finite.mem_toFinset _).mp hFfin
    by_cases hCF : C ⊆ F
    · simp [hCF, hCF hxC'.1]
    · simp [hCF, show x ∉ F from fun h ↦ hCF (hx_imp F hFS h)]
  have hval_lt : ∀ y ∈ C, y ∉ C' → w y < w e₀ := by
    intro y hyC hyC'
    rw [hval_eq e₀ he₀]
    have hynot := mt (hmem_iff y hyC).mpr hyC'
    push Not at hynot
    obtain ⟨F₁, hF₁S, hyF₁, hCF₁⟩ := hynot
    simp only [w, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_apply, sub_lt_sub_iff_left, Finset.sum_filter]
    refine Finset.sum_lt_sum (fun F hFfin ↦ ?_)
      ⟨F₁, (Set.Finite.mem_toFinset _).mpr hF₁S, by
        rw [ite_eq_right_iff.mpr fun h ↦ (hCF₁ h).elim, indicatorVec_apply_of_mem hyF₁, mul_one]
        exact hμ F₁ hF₁S⟩
    split_ifs with hCF
    · simp [hCF hyC]
    · exact mul_nonneg (hμ F ((Set.Finite.mem_toFinset _).mp hFfin)).le (indicatorVec_nonneg F y)
  ext x; constructor
  · rintro ⟨hxC, hmax⟩
    exact by_contra fun hxnot ↦ (hval_lt x hxC hxnot).not_ge (hmax e₀ he₀.1)
  · intro hxC'
    refine ⟨hxC'.1, fun y hyC ↦ ?_⟩
    by_cases hyC' : y ∈ C'
    · rw [hval_eq x hxC', hval_eq y hyC']
    · exact ((hval_lt y hyC hyC').trans_eq (by rw [hval_eq x hxC', hval_eq e₀ he₀])).le

/-- For any `w ∈ intrinsicInterior ℝ (nestedConeOrigin S)` with `IsNestedSet M S` in a loopless
finite matroid, `circuitArgmax C w = C \ ⋃ F ∈ {F ∈ S | ¬ C ⊆ F}, F` for every circuit `C`. -/
theorem IsNestedSet.circuitArgmax_eq_of_mem_intrinsicInterior_nestedConeOrigin {ι : Type*}
    [Finite ι] {M : Matroid ι} [M.Loopless] {S : Set (Set ι)} (hS : IsNestedSet M S)
    {w : ι → ℝ} (hw : w ∈ intrinsicInterior ℝ (nestedConeOrigin S)) {C : Set ι}
    (hC : M.IsCircuit C) :
    circuitArgmax C w = C \ ⋃ F ∈ {F ∈ S | ¬ C ⊆ F}, F := by
  rw [hS.intrinsicInterior_nestedConeOrigin] at hw
  obtain ⟨μ, hμ, rfl⟩ := hw
  have h0 : (- ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F) =
      (0 : ℝ) • (1 : ι → ℝ) - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F := by simp
  rw [h0]
  exact circuitArgmax_eq_sdiff_biUnion_of_pos_weights hμ (hS.sdiff_biUnion_nonempty_of_isCircuit hC)

/-- For any `w ∈ intrinsicInterior ℝ (nestedCone S)` with `IsNestedSet M S` in a loopless connected
finite matroid, `circuitArgmax C w = C \ ⋃ F ∈ {F ∈ S | ¬ C ⊆ F}, F` for every circuit `C`. -/
theorem IsNestedSet.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone {ι : Type*} [Finite ι]
    [Nonempty ι] {M : Matroid ι} [M.Loopless] [M.Connected] {S : Set (Set ι)}
    (hS : IsNestedSet M S) {w : ι → ℝ} (hw : w ∈ intrinsicInterior ℝ (nestedCone S)) {C : Set ι}
    (hC : M.IsCircuit C) :
    circuitArgmax C w = C \ ⋃ F ∈ {F ∈ S | ¬ C ⊆ F}, F := by
  rw [hS.intrinsicInterior_nestedCone] at hw
  obtain ⟨c, μ, hμ, rfl⟩ := hw
  exact circuitArgmax_eq_sdiff_biUnion_of_pos_weights hμ (hS.sdiff_biUnion_nonempty_of_isCircuit hC)

/-- Every origin-pointed nested cone `nestedConeOrigin S` is contained in `bergmanFan M`. -/
theorem IsNestedSet.nestedConeOrigin_subset_bergmanFan {ι : Type*} [Finite ι] {M : Matroid ι}
    [M.Loopless] {S : Set (Set ι)} (hS : IsNestedSet M S) :
    nestedConeOrigin S ⊆ bergmanFan M := by
  rintro w ⟨μ, hμ, rfl⟩ C hC
  let S' : Set (Set ι) := {F ∈ S | 0 < μ F}
  have hS' : IsNestedSet M S' := hS.subset fun _ h ↦ h.1
  have heq : - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F =
      - ∑ F ∈ (toFinite S').toFinset, μ F • indicatorVec F := by
    congr 1
    have hsub : (toFinite S').toFinset ⊆ (toFinite S).toFinset := fun F hF ↦ by
      simpa using ((Set.Finite.mem_toFinset _).mp hF).1
    rw [← Finset.sum_subset hsub]
    intro F hFfin hFnot
    have hFS : F ∈ S := (Set.Finite.mem_toFinset _).mp hFfin
    have hnotpos : ¬ 0 < μ F := fun hpos ↦ hFnot ((Set.Finite.mem_toFinset _).mpr ⟨hFS, hpos⟩)
    simp [le_antisymm (not_lt.mp hnotpos) (hμ F hFS)]
  have hw' : - ∑ F ∈ (toFinite S').toFinset, μ F • indicatorVec F ∈
      intrinsicInterior ℝ (nestedConeOrigin S') := by
    rw [hS'.intrinsicInterior_nestedConeOrigin]; exact ⟨μ, fun _ h ↦ h.2, rfl⟩
  rw [heq, hS'.circuitArgmax_eq_of_mem_intrinsicInterior_nestedConeOrigin hw' hC]
  exact hS'.two_le_ncard_sdiff_biUnion_of_isCircuit hC

/-- Every nested cone `nestedCone S` is contained in `bergmanFan M`. -/
theorem IsNestedSet.nestedCone_subset_bergmanFan {ι : Type*} [Finite ι] {M : Matroid ι}
    [M.Loopless] {S : Set (Set ι)} (hS : IsNestedSet M S) :
    nestedCone S ⊆ bergmanFan M := by
  rintro w ⟨c, μ, hμ, rfl⟩
  have hw₀ := hS.nestedConeOrigin_subset_bergmanFan ⟨μ, hμ, rfl⟩
  have hshift : c • (1 : ι → ℝ) - ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F =
      (- ∑ F ∈ (toFinite S).toFinset, μ F • indicatorVec F) + c • (1 : ι → ℝ) := by
    ext e; simp [sub_eq_add_neg, add_comm]
  rwa [hshift, add_smul_one_mem_bergmanFan_iff]

/-- Strict sublevel sets `{e : ι | w e < t}` of any $M$-ultrametric `w ∈ bergmanFan M` are flats of
`M` when `M.E = Set.univ`. -/
theorem isFlat_sublevel_of_mem_bergmanFan {ι : Type*} {M : Matroid ι}
    (hE : M.E = Set.univ) {w : ι → ℝ} (hw : w ∈ bergmanFan M) (t : ℝ) :
    M.IsFlat {e : ι | w e < t} := by
  set L := {e : ι | w e < t}
  rw [isFlat_iff_closure_eq]
  refine Subset.antisymm (fun x hx ↦ ?_) (M.subset_closure L (hE.symm ▸ subset_univ L))
  by_contra hxnot
  obtain ⟨C, hCsub, hC, hxC⟩ := exists_isCircuit_of_mem_closure hx hxnot
  have harg : circuitArgmax C w = {x} := Subset.antisymm
    (fun y ⟨hyC, hmax⟩ ↦ by_contra fun hyx ↦ by
      have : w y < t := (hCsub hyC).resolve_left hyx
      have : t ≤ w x := not_lt.mp hxnot
      linarith [hmax x hxC])
    (singleton_subset_iff.mpr ⟨hxC, fun y hyC ↦ by
      rcases eq_or_ne y x with rfl | hyx
      · exact le_rfl
      · have : w y < t := (hCsub hyC).resolve_left hyx
        have : t ≤ w x := not_lt.mp hxnot
        linarith⟩)
  have h2 := hw C hC; rw [harg, ncard_singleton] at h2; omega

private theorem isConnectedFlat_circuitRel_component {ι : Type*} [Finite ι] {M : Matroid ι}
    [M.Loopless] {L : Set ι} (hLflat : M.IsFlat L) (hLne : L ≠ M.E) {x : ι} (hxL : x ∈ L) :
    IsConnectedFlat M {y ∈ L | (M ↾ L).CircuitRel x y} ∧
      (M ↾ L).IsSeparator {y ∈ L | (M ↾ L).CircuitRel x y} := by
  set F := {y ∈ L | (M ↾ L).CircuitRel x y}
  have hsep : (M ↾ L).IsSeparator F := by
    simpa [F, restrict_ground_eq] using (M ↾ L).isSeparator_setOf_circuitRel x
  have hFL : F ⊆ L := fun _ h ↦ h.1
  have hLE : L ⊆ M.E := hLflat.subset_ground
  have hFflat : M.IsFlat F := by
    rw [isFlat_iff_closure_eq]
    refine Subset.antisymm (fun z hz ↦ ?_) (M.subset_closure F (hFL.trans hLE))
    have hzL : z ∈ L := hLflat.closure ▸ M.closure_subset_closure hFL hz
    by_contra hznot
    obtain ⟨C, hCsub, hC, hzC⟩ := exists_isCircuit_of_mem_closure hz hznot
    obtain ⟨y, hyC, hyz⟩ := (loopless_iff_forall_isCircuit.mp ‹M.Loopless› C hC).exists_ne z
    have hyF : y ∈ F := (hCsub hyC).resolve_left hyz
    exact hznot (hsep.mem_of_circuitRel hyF
      ((hC.isCircuit_restrict_of_subset (hCsub.trans (insert_subset hzL hFL))).circuitRel hyC hzC))
  have hFconn : (M ↾ F).Connected := connected_of_forall_circuitRel fun u hu v hv ↦ by
    rcases hu.2.symm.trans hv.2 with ⟨rfl, _⟩ | ⟨C, hC, huC, hvC⟩
    · exact circuitRel_refl hu
    · rcases hsep.subset_or_disjoint_of_isCircuit hC with hCF | hdj
      · exact ((restrict_isCircuit_iff hLE).mp hC).1.isCircuit_restrict_of_subset hCF |>.circuitRel
          huC hvC
      · exact False.elim (hdj.notMem_of_mem_left huC hu)
  exact ⟨⟨hFflat, ⟨x, hxL, circuitRel_refl (by simpa using hxL)⟩,
    fun heq ↦ hLne (Subset.antisymm hLE (heq ▸ hFL)), hFconn⟩, hsep⟩

/-- Canonical nested set `nestedSetOfUltrametric M w` associated to an $M$-ultrametric `w`: the
collection of circuit-equivalence components of strict sublevel flats `{e | w e < t}` for
`t ≤ max_e w e` (i.e., proper sublevel sets `{e | w e < t} ≠ M.E`). -/
def nestedSetOfUltrametric {ι : Type*} (M : Matroid ι) (w : ι → ℝ) : Set (Set ι) :=
  {F | ∃ (t : ℝ) (x : ι), {e : ι | w e < t} ≠ M.E ∧ w x < t ∧
    F = {y : ι | w y < t ∧ (M ↾ {e : ι | w e < t}).CircuitRel x y}}

/-- For any `w ∈ bergmanFan M` (`M.E = Set.univ`, `[M.Loopless]`), `nestedSetOfUltrametric M w` is
a nested set of `M`. -/
theorem isNestedSet_nestedSetOfUltrametric {ι : Type*} [Finite ι] {M : Matroid ι} [M.Loopless]
    (hE : M.E = Set.univ) {w : ι → ℝ} (hw : w ∈ bergmanFan M) :
    IsNestedSet M (nestedSetOfUltrametric M w) := by
  let S := nestedSetOfUltrametric M w
  have hcf_sep : ∀ F ∈ S, IsConnectedFlat M F ∧
      ∃ t : ℝ, {e : ι | w e < t} ≠ M.E ∧ F ⊆ {e : ι | w e < t} ∧
        (M ↾ {e : ι | w e < t}).IsSeparator F := by
    rintro F ⟨t, x, hLne, hxt, rfl⟩
    obtain ⟨hcf, hsep⟩ :=
      isConnectedFlat_circuitRel_component (isFlat_sublevel_of_mem_bergmanFan hE hw t) hLne hxt
    exact ⟨hcf, t, hLne, fun _ h ↦ h.1, hsep⟩
  refine ⟨fun F hF ↦ (hcf_sep F hF).1, fun A hAS hAcard hinc hconn ↦ ?_⟩
  have hAne : A.Nonempty := (ncard_pos (toFinite A)).mp (by omega)
  classical
  choose t htne hFsub hFsep using fun F : {G // G ∈ A} ↦ (hcf_sep F.1 (hAS F.2)).2
  have _ : Nonempty {G // G ∈ A} := hAne.to_subtype
  let _ : Fintype {G // G ∈ A} := Fintype.ofFinite _
  obtain ⟨F₁, _, hmax_t⟩ := Finset.univ.exists_max_image t Finset.univ_nonempty
  set t₁ := t F₁; set L₁ := {e : ι | w e < t₁}
  have hL₁flat : M.IsFlat L₁ := isFlat_sublevel_of_mem_bergmanFan hE hw t₁
  have hsUL₁ : ⋃₀ A ⊆ L₁ := fun y ⟨G, hGA, hyG⟩ ↦
    lt_of_lt_of_le (hFsub ⟨G, hGA⟩ hyG) (hmax_t ⟨G, hGA⟩ (Finset.mem_univ _))
  let R := M.closure (⋃₀ A)
  have hRL₁ : R ⊆ L₁ := (M.closure_subset_closure hsUL₁).trans_eq hL₁flat.closure
  have hF₁R : F₁.1 ⊆ R :=
    (subset_sUnion_of_mem F₁.2).trans (M.subset_closure _ (hE.symm ▸ subset_univ _))
  have hsep_R : (M ↾ R).IsSeparator F₁.1 := by
    have h1 := (hFsep F₁).restrict (R := R) hRL₁
    rwa [M.restrict_restrict_eq hRL₁, inter_eq_self_of_subset_left hF₁R] at h1
  have _ : (M ↾ R).Connected := hconn
  rcases hsep_R.eq_empty_or_eq_ground with hemp | hgr
  · exact (hcf_sep F₁.1 (hAS F₁.2)).1.nonempty.ne_empty hemp
  · rw [restrict_ground_eq] at hgr
    obtain ⟨F₂, hF₂A, hF₂ne⟩ : ∃ F₂ ∈ A, F₂ ≠ F₁.1 := by
      by_contra hall; push Not at hall
      have hle := ncard_le_ncard
        (show A ⊆ {F₁.1} from fun G hGA ↦ mem_singleton_iff.mpr (hall G hGA))
        (finite_singleton _)
      rw [ncard_singleton] at hle; omega
    obtain ⟨y, hyF₂⟩ := (hcf_sep F₂ (hAS hF₂A)).1.nonempty
    have hdj : Disjoint F₂ F₁.1 := by
      by_contra hndj; obtain ⟨z, hzF₂, hzF₁⟩ := not_disjoint_iff.mp hndj
      exact hinc F₂ hF₂A F₁.1 F₁.2 hF₂ne (Or.inl fun u hu ↦ (hFsep F₁).mem_of_circuitRel hzF₁
        (circuitRel_restrict_mono ((subset_sUnion_of_mem hF₂A).trans hsUL₁) hL₁flat.subset_ground
          ((connected_iff_forall_circuitRel.mp (hcf_sep F₂ (hAS hF₂A)).1.connected) z hzF₂ u hu)))
    exact hdj.notMem_of_mem_left hyF₂
      (hgr ▸ M.subset_closure _ (hE.symm ▸ subset_univ _) (mem_sUnion_of_mem hyF₂ hF₂A))

private theorem indicatorVec_sublevel_eq_sum_components {ι : Type*} [Finite ι] {M : Matroid ι}
    {w : ι → ℝ} {t : ℝ} (htne : {e : ι | w e < t} ≠ M.E) :
    ∃ C_t : Finset (Set ι),
      (∀ F : Set ι, F ∈ C_t ↔
        ∃ x : ι, w x < t ∧ F = {y : ι | w y < t ∧ (M ↾ {e : ι | w e < t}).CircuitRel x y}) ∧
      (∀ F ∈ C_t, F ∈ nestedSetOfUltrametric M w) ∧
      indicatorVec {e : ι | w e < t} = ∑ F ∈ C_t, indicatorVec F := by
  classical
  set L := {e : ι | w e < t}
  let Comp : Set (Set ι) :=
    {F | ∃ x : ι, w x < t ∧ F = {y : ι | w y < t ∧ (M ↾ L).CircuitRel x y}}
  refine ⟨(toFinite Comp).toFinset, fun F ↦ Set.Finite.mem_toFinset _, fun F hF ↦ ?_, ?_⟩
  · obtain ⟨x, hxt, rfl⟩ := (Set.Finite.mem_toFinset _).mp hF; exact ⟨t, x, htne, hxt, rfl⟩
  · ext z; rw [Finset.sum_apply]
    by_cases hzt : w z < t
    · set Fz := {y : ι | w y < t ∧ (M ↾ L).CircuitRel z y}
      have hzFz : z ∈ Fz := ⟨hzt, circuitRel_refl (by simpa [L] using hzt)⟩
      rw [indicatorVec_apply_of_mem (show z ∈ L from hzt), Finset.sum_eq_single Fz]
      · exact (indicatorVec_apply_of_mem hzFz).symm
      · intro G hGfin hGne
        obtain ⟨x, _, rfl⟩ := (Set.Finite.mem_toFinset _).mp hGfin
        by_cases hzG : z ∈ {y : ι | w y < t ∧ (M ↾ L).CircuitRel x y}
        · exfalso; apply hGne; ext y
          exact ⟨fun hy ↦ ⟨hy.1, hzG.2.symm.trans hy.2⟩, fun hy ↦ ⟨hy.1, hzG.2.trans hy.2⟩⟩
        · exact indicatorVec_apply_of_notMem hzG
      · exact fun hnot ↦ False.elim (hnot ((Set.Finite.mem_toFinset _).mpr ⟨z, hzt, rfl⟩))
    · rw [indicatorVec_apply_of_notMem (show z ∉ L from hzt), eq_comm]
      exact Finset.sum_eq_zero fun G hGfin ↦ by
        obtain ⟨x, _, rfl⟩ := (Set.Finite.mem_toFinset _).mp hGfin
        exact indicatorVec_apply_of_notMem fun h ↦ hzt h.1

private theorem exists_sublevel_decomposition {ι : Type*} [Finite ι] [Nonempty ι] (w : ι → ℝ) :
    ∃ (c : ℝ) (T : Finset ℝ) (α : ℝ → ℝ),
      (∀ t ∈ T, 0 < α t ∧ {e : ι | w e < t} ≠ Set.univ ∧ {e : ι | w e < t}.Nonempty) ∧
      (∀ t : ℝ, {e : ι | w e < t} ≠ Set.univ → {e : ι | w e < t}.Nonempty →
        ∃ t' ∈ T, {e : ι | w e < t} = {e : ι | w e < t'}) ∧
      w = c • (1 : ι → ℝ) - ∑ t ∈ T, α t • indicatorVec {e : ι | w e < t} := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ n : ℕ, ∀ u : ι → ℝ, (Finset.univ.image u).card = n →
      ∃ (c : ℝ) (T : Finset ℝ) (α : ℝ → ℝ),
        (∀ t ∈ T, 0 < α t ∧ {e : ι | u e < t} ≠ Set.univ ∧ {e : ι | u e < t}.Nonempty) ∧
        (∀ t : ℝ, {e : ι | u e < t} ≠ Set.univ → {e : ι | u e < t}.Nonempty →
          ∃ t' ∈ T, {e : ι | u e < t} = {e : ι | u e < t'}) ∧
        u = c • (1 : ι → ℝ) - ∑ t ∈ T, α t • indicatorVec {e : ι | u e < t} from
    h (Finset.univ.image w).card w rfl
  intro n
  induction n with
  | zero =>
    intro u hcard
    exact False.elim ((Finset.card_ne_zero.mpr (Finset.univ_nonempty.image u)) hcard)
  | succ k ih =>
    intro u hcard
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard
      have hu_eq : ∀ e : ι, u e = v₀ := fun e ↦
        Finset.mem_singleton.mp (hv₀ ▸ Finset.mem_image_of_mem u (Finset.mem_univ e))
      refine ⟨v₀, ∅, fun _ ↦ 0, by simp, fun t hne ⟨e, he⟩ ↦ ?_, ?_⟩
      · exact False.elim (hne (eq_univ_iff_forall.mpr fun x ↦ by simpa [hu_eq x, hu_eq e] using he))
      · ext e; simp [hu_eq e]
    · set vals := Finset.univ.image u
      have hne_vals : vals.Nonempty := Finset.univ_nonempty.image u
      set m := vals.min' hne_vals
      have hm_mem : m ∈ vals := Finset.min'_mem vals hne_vals
      obtain ⟨e_min, _, hm_eq⟩ := Finset.mem_image.mp hm_mem
      have hm_le : ∀ e : ι, u e_min ≤ u e := fun e ↦
        hm_eq.trans_le (vals.min'_le (u e) (Finset.mem_image_of_mem u (Finset.mem_univ e)))
      set rest := vals.erase (u e_min)
      have hrest_card : rest.card = k := by
        rw [Finset.card_erase_of_mem (hm_eq.symm ▸ hm_mem), hcard, Nat.add_sub_cancel]
      have hrest_ne : rest.Nonempty := Finset.card_pos.mp (hrest_card ▸ hkpos)
      set m₂ := rest.min' hrest_ne
      have hm₂_mem : m₂ ∈ rest := Finset.min'_mem rest hrest_ne
      obtain ⟨h_ne_m₂, hm₂_vals⟩ := Finset.mem_erase.mp hm₂_mem
      obtain ⟨e₂, _, hm₂_eq⟩ := Finset.mem_image.mp hm₂_vals
      have hm_lt_m₂ : u e_min < m₂ := lt_of_le_of_ne (hm₂_eq ▸ hm_le e₂) (Ne.symm h_ne_m₂)
      have hgap : ∀ e : ι, u e = u e_min ∨ m₂ ≤ u e := fun e ↦
        (eq_or_ne (u e) (u e_min)).imp_right fun hne ↦ rest.min'_le (u e)
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem u (Finset.mem_univ e)⟩)
      let u' : ι → ℝ := fun e ↦ max (u e) m₂
      have himg_eq : Finset.univ.image u' = rest := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, u', rest, Finset.mem_erase, vals]
        exact ⟨fun ⟨e, h⟩ ↦ h ▸ (hgap e).elim
          (fun heq ↦ by rw [heq, max_eq_right hm_lt_m₂.le]; exact ⟨h_ne_m₂, e₂, hm₂_eq⟩)
          (fun hge ↦ by rw [max_eq_left hge]; exact ⟨ne_of_gt (hm_lt_m₂.trans_le hge), e, rfl⟩),
          fun ⟨hy_ne, e, hy⟩ ↦ ⟨e, hy ▸ max_eq_left ((hgap e).resolve_left (hy ▸ hy_ne))⟩⟩
      obtain ⟨c, T', α', hT'1, hT'2, hu'_eq⟩ := ih u' (himg_eq ▸ hrest_card)
      have hm₂_notMem_T' : m₂ ∉ T' := fun hm₂T' ↦ by
        obtain ⟨_, _, e, he⟩ := hT'1 m₂ hm₂T'
        exact not_lt_of_ge (le_max_right (u e) m₂) he
      have hsub_gt : ∀ t ∈ T', {e : ι | u' e < t} = {e : ι | u e < t} := fun t htT' ↦ by
        obtain ⟨_, _, e₀, he₀⟩ := hT'1 t htT'
        have hm₂_lt_t : m₂ < t := lt_of_le_of_lt (le_max_right (u e₀) m₂) he₀
        ext e; simp only [mem_ofPred_eq, u', max_lt_iff, and_iff_left hm₂_lt_t]
      let T : Finset ℝ := insert m₂ T'
      let α : ℝ → ℝ := Function.update α' m₂ (m₂ - u e_min)
      refine ⟨c, T, α, fun t htT ↦ ?_, fun t htuniv ⟨e₀, he₀⟩ ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp htT with rfl | htT'
        · simp only [α, Function.update_self]
          exact ⟨sub_pos.mpr hm_lt_m₂,
            fun huniv ↦ hm₂_eq.not_lt (eq_univ_iff_forall.mp huniv e₂), ⟨e_min, hm_lt_m₂⟩⟩
        · have hne : t ≠ m₂ := fun h ↦ hm₂_notMem_T' (h ▸ htT')
          simpa only [α, Function.update_of_ne hne, ← hsub_gt t htT'] using hT'1 t htT'
      · by_cases hle : t ≤ m₂
        · refine ⟨m₂, Finset.mem_insert_self m₂ T', ?_⟩
          ext e; simp only [mem_ofPred_eq]
          rcases hgap e with heq | hge
          · rw [heq]; exact ⟨fun _ ↦ hm_lt_m₂, fun _ ↦ (hm_le e₀).trans_lt he₀⟩
          · exact ⟨fun hlt ↦ (not_lt_of_ge (hle.trans hge) hlt).elim,
              fun hlt ↦ (not_lt_of_ge hge hlt).elim⟩
        · have hm₂_lt : m₂ < t := not_le.mp hle
          have heq_sub : {e : ι | u' e < t} = {e : ι | u e < t} := by
            ext e; simp only [mem_ofPred_eq, u', max_lt_iff, and_iff_left hm₂_lt]
          obtain ⟨t', ht'T', hsub_eq⟩ := hT'2 t (heq_sub.symm ▸ htuniv) (heq_sub.symm ▸ ⟨e₀, he₀⟩)
          exact ⟨t', Finset.mem_insert_of_mem ht'T', by rw [← heq_sub, hsub_eq, hsub_gt t' ht'T']⟩
      · ext e
        have hu'_eval := congr_fun hu'_eq e
        simp only [T, Finset.sum_insert hm₂_notMem_T', Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          Pi.one_apply, Finset.sum_apply, smul_eq_mul, mul_one, α,
          Function.update_self] at hu'_eval ⊢
        have hsum_eq :
            ∑ x ∈ T', Function.update α' m₂ (m₂ - u e_min) x * indicatorVec {y | u y < x} e =
              ∑ x ∈ T', α' x * indicatorVec {y | u' y < x} e :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hxne : x ≠ m₂ := fun h ↦ hm₂_notMem_T' (h ▸ hx)
            rw [Function.update_of_ne hxne, hsub_gt x hx]
        rw [hsum_eq]
        rcases hgap e with heq | hge
        · have hu'e : u' e = m₂ := by simp [u', heq, hm_lt_m₂.le]
          have he_mem : e ∈ {y : ι | u y < m₂} := by simp [heq, hm_lt_m₂]
          rw [indicatorVec_apply_of_mem he_mem, mul_one]; linarith
        · have hu'e : u' e = u e := max_eq_left hge
          have he_not : e ∉ {y : ι | u y < m₂} := not_lt_of_ge hge
          rw [indicatorVec_apply_of_notMem he_not, mul_zero]; linarith

/-- Every `w ∈ bergmanFan M` lies in `intrinsicInterior ℝ (nestedCone (nestedSetOfUltrametric M w))`
when `M` is loopless and connected with `M.E = Set.univ` on a finite nonempty ground type. -/
theorem mem_intrinsicInterior_nestedCone_nestedSetOfUltrametric {ι : Type*} [Finite ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {w : ι → ℝ}
    (hw : w ∈ bergmanFan M) :
    w ∈ intrinsicInterior ℝ (nestedCone (nestedSetOfUltrametric M w)) := by
  classical
  let S := nestedSetOfUltrametric M w
  have hS : IsNestedSet M S := isNestedSet_nestedSetOfUltrametric hE hw
  rw [hS.intrinsicInterior_nestedCone]
  obtain ⟨c, T, α, hT1, hT2, hw_eq⟩ := exists_sublevel_decomposition w
  have hLne : ∀ t ∈ T, {e : ι | w e < t} ≠ M.E := fun t ht ↦ hE ▸ (hT1 t ht).2.1
  choose C_t hC_iff hC_mem hC_sum using fun t : {t // t ∈ T} ↦
    indicatorVec_sublevel_eq_sum_components (M := M) (hLne t.1 t.2)
  let μ : Set ι → ℝ := fun F ↦ ∑ t ∈ T.attach, if F ∈ C_t t then α t.1 else 0
  refine ⟨c, μ, fun F hFS ↦ ?_, ?_⟩
  · obtain ⟨t, x, htneM, hxt, rfl⟩ := hFS
    obtain ⟨t', ht'T, hsub_eq⟩ := hT2 t (hE ▸ htneM) ⟨x, hxt⟩
    have hx' : w x < t' := by
      have hxmem : x ∈ {e : ι | w e < t} := hxt; rw [hsub_eq] at hxmem; exact hxmem
    set F₀ := {y : ι | w y < t ∧ (M ↾ {e : ι | w e < t}).CircuitRel x y}
    have hF₀_eq : F₀ = {y : ι | w y < t' ∧ (M ↾ {e : ι | w e < t'}).CircuitRel x y} := by
      change {y ∈ {e : ι | w e < t} | (M ↾ {e : ι | w e < t}).CircuitRel x y} =
        {y ∈ {e : ι | w e < t'} | (M ↾ {e : ι | w e < t'}).CircuitRel x y}
      rw [hsub_eq]
    have hF₀_in : F₀ ∈ C_t ⟨t', ht'T⟩ := (hC_iff ⟨t', ht'T⟩ F₀).mpr ⟨x, hx', hF₀_eq⟩
    exact Finset.sum_pos'
      (fun s _ ↦ by split_ifs <;> [exact (hT1 s.1 s.2).1.le; exact le_rfl])
      ⟨⟨t', ht'T⟩, Finset.mem_attach _ _,
        by rw [ite_eq_left_iff.mpr fun h ↦ (h hF₀_in).elim]; exact (hT1 t' ht'T).1⟩
  · rw [hw_eq]; congr 1; ext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, μ]
    have h1 : ∑ t ∈ T, α t * indicatorVec {y | w y < t} e =
        ∑ t ∈ T.attach, α t.1 * ∑ F ∈ C_t t, indicatorVec F e := by
      rw [← Finset.sum_attach T (fun t ↦ α t * indicatorVec {y | w y < t} e)]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hC_sum t, Finset.sum_apply]
    rw [h1]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; simp_rw [Finset.mul_sum]
    have hsub : C_t t ⊆ (toFinite S).toFinset := fun F hF ↦
      (Set.Finite.mem_toFinset _).mpr (hC_mem t F hF)
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun F hF ↦ by simp [hF]
    · exact fun F _ hFnot ↦ by simp [hFnot]

/-- Inclusion between origin-pointed cones corresponds to inclusion of nested sets. -/
theorem nestedConeOrigin_subset_nestedConeOrigin_iff {ι : Type*} [Finite ι] {M : Matroid ι}
    {S₁ S₂ : Set (Set ι)} (hS₁ : IsNestedSet M S₁) (hS₂ : IsNestedSet M S₂) :
    nestedConeOrigin S₁ ⊆ nestedConeOrigin S₂ ↔ S₁ ⊆ S₂ := by
  refine ⟨fun hsub F₀ hF₀S₁ ↦ ?_, nestedConeOrigin_mono⟩
  classical
  have hw : - indicatorVec F₀ ∈ nestedConeOrigin S₁ := by
    refine ⟨fun F ↦ if F = F₀ then 1 else 0, fun F _ ↦ by dsimp only; split_ifs <;> positivity, ?_⟩
    rw [Finset.sum_eq_single F₀] <;> simp_all
  obtain ⟨μ, hμ, heq⟩ := hsub hw
  have heq' : indicatorVec F₀ = ∑ F ∈ (toFinite S₂).toFinset, μ F • indicatorVec F := neg_inj.mp heq
  let Supp : Set (Set ι) := {F ∈ S₂ | 0 < μ F}
  have hSupp : IsNestedSet M Supp := hS₂.subset fun _ h ↦ h.1
  have hSupp_sub : ∀ G ∈ Supp, G ⊆ F₀ := fun G ⟨hGS₂, hμG⟩ x hxG ↦ by_contra fun hxF₀ ↦ by
    have heval := congr_fun heq' x
    simp only [indicatorVec_apply_of_notMem hxF₀, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at heval
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun H hH ↦ mul_nonneg
      (hμ H ((Set.Finite.mem_toFinset _).mp hH)) (indicatorVec_nonneg H x)).mp heval.symm
      G ((Set.Finite.mem_toFinset _).mpr hGS₂)
    rw [indicatorVec_apply_of_mem hxG, mul_one] at hzero; linarith
  have hF₀_sub : F₀ ⊆ ⋃₀ Supp := fun x hxF₀ ↦ by_contra fun hxnot ↦ by
    have heval := congr_fun heq' x
    simp only [indicatorVec_apply_of_mem hxF₀, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at heval
    have hsum0 : ∑ H ∈ (toFinite S₂).toFinset, μ H * indicatorVec H x = 0 :=
      Finset.sum_eq_zero fun H hH ↦ by
        have hHS₂ : H ∈ S₂ := (Set.Finite.mem_toFinset _).mp hH
        rcases eq_or_lt_of_le (hμ H hHS₂) with h0 | hpos
        · simp [← h0]
        · simp [show x ∉ H from fun hxH ↦ hxnot (mem_sUnion_of_mem hxH ⟨hHS₂, hpos⟩)]
    linarith
  let A : Set (Set ι) := {G | Maximal (· ∈ Supp) G}
  have hUnionEq : ⋃₀ A = F₀ := Subset.antisymm
    (sUnion_subset fun G hG ↦ hSupp_sub G hG.prop)
    (hF₀_sub.trans fun x ⟨G, hGSupp, hxG⟩ ↦ by
      obtain ⟨H, hGH, hHmax⟩ := (toFinite Supp).exists_le_maximal hGSupp
      exact mem_sUnion_of_mem (hGH hxG) hHmax)
  obtain ⟨x, hx⟩ := (hS₁.1 F₀ hF₀S₁).nonempty
  obtain ⟨G₁, hG₁A, _⟩ := hUnionEq ▸ hx
  have hAne : A.Nonempty := ⟨G₁, hG₁A⟩
  rcases lt_or_ge A.ncard 2 with hcard1 | hcard2
  · obtain ⟨G₀, hAeq⟩ : ∃ G₀, A = {G₀} :=
      ((ncard_le_one_iff_eq (toFinite A)).mp (by omega)).resolve_left hAne.ne_empty
    have hG₀S₂ : G₀ ∈ S₂ := ((hAeq ▸ mem_singleton G₀ : G₀ ∈ A).prop).1
    rw [hAeq, sUnion_singleton] at hUnionEq; exact hUnionEq ▸ hG₀S₂
  · have hinc : ∀ G₁ ∈ A, ∀ G₂ ∈ A, G₁ ≠ G₂ → ¬ (G₁ ⊆ G₂ ∨ G₂ ⊆ G₁) := by
      rintro G₁ hG₁ G₂ hG₂ hne (h₁₂ | h₂₁)
      · exact hne (le_antisymm h₁₂ (hG₁.le_of_ge hG₂.prop h₁₂))
      · exact hne (le_antisymm (hG₂.le_of_ge hG₁.prop h₂₁) h₂₁)
    have hcl : M.closure (⋃₀ A) = F₀ := by rw [hUnionEq, (hS₁.1 F₀ hF₀S₁).isFlat.closure]
    exact False.elim (hSupp.2 A (fun _ h ↦ h.prop) hcard2 hinc
      (hcl ▸ (hS₁.1 F₀ hF₀S₁).connected))

/-- Inclusion between lineality-invariant cones corresponds to inclusion of nested sets. -/
theorem nestedCone_subset_nestedCone_iff {ι : Type*} [Finite ι] [Nonempty ι] {M : Matroid ι}
    [M.Connected] (hE : M.E = Set.univ) {S₁ S₂ : Set (Set ι)}
    (hS₁ : IsNestedSet M S₁) (hS₂ : IsNestedSet M S₂) :
    nestedCone S₁ ⊆ nestedCone S₂ ↔ S₁ ⊆ S₂ := by
  refine ⟨fun hsub F₀ hF₀S₁ ↦ ?_, nestedCone_mono⟩
  classical
  have hw : - indicatorVec F₀ ∈ nestedCone S₁ :=
    nestedConeOrigin_subset_nestedCone S₁ ⟨fun F ↦ if F = F₀ then 1 else 0,
      fun F _ ↦ by dsimp only; split_ifs <;> positivity, by
        rw [Finset.sum_eq_single F₀] <;> simp_all⟩
  obtain ⟨c, μ, hμ, heq⟩ := hsub hw
  obtain ⟨x₀, _, hx₀not⟩ := hS₂.ground_sdiff_sUnion_nonempty (hE ▸ Set.univ_nonempty)
  have hc_le : c ≤ 0 := by
    have heval := congr_fun heq x₀
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_apply] at heval
    have h0 : ∑ F ∈ (toFinite S₂).toFinset, μ F * indicatorVec F x₀ = 0 :=
      Finset.sum_eq_zero fun F hF ↦ by
        simp [show x₀ ∉ F from
          fun h ↦ hx₀not (mem_sUnion_of_mem h ((Set.Finite.mem_toFinset _).mp hF))]
    have hnonneg : 0 ≤ indicatorVec F₀ x₀ := indicatorVec_nonneg F₀ x₀
    linarith
  obtain ⟨y₀, hy₀notF₀⟩ : (M.E \ F₀).Nonempty :=
    sdiff_nonempty.mpr fun h ↦ (hS₁.1 F₀ hF₀S₁).ne_ground
      (Subset.antisymm (hS₁.1 F₀ hF₀S₁).subset_ground h)
  have hc_ge : 0 ≤ c := by
    have heval := congr_fun heq y₀
    simp only [Pi.neg_apply, indicatorVec_apply_of_notMem hy₀notF₀.2, neg_zero, Pi.sub_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply] at heval
    have hnonneg : 0 ≤ ∑ F ∈ (toFinite S₂).toFinset, μ F * indicatorVec F y₀ :=
      Finset.sum_nonneg fun F hF ↦
        mul_nonneg (hμ F ((Set.Finite.mem_toFinset _).mp hF)) (indicatorVec_nonneg F y₀)
    linarith
  have hw₀ : - indicatorVec F₀ ∈ nestedConeOrigin S₂ :=
    ⟨μ, hμ, by simpa [le_antisymm hc_le hc_ge] using heq⟩
  exact (nestedConeOrigin_subset_nestedConeOrigin_iff (isNestedSet_singleton (hS₁.1 F₀ hF₀S₁))
    hS₂).mp (by
      rintro u ⟨ν, hν, rfl⟩
      rw [Finset.sum_eq_single F₀]
      · obtain ⟨μ₂, hμ₂, hμ₂eq⟩ := hw₀
        refine ⟨fun F ↦ ν F₀ * μ₂ F,
          fun F hF ↦ mul_nonneg (hν F₀ (mem_singleton F₀)) (hμ₂ F hF), ?_⟩
        ext e
        have h := neg_inj.mp (congr_fun hμ₂eq e)
        simp only [Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h ⊢
        rw [h]; simp_rw [mul_assoc, ← Finset.mul_sum]
      · intro G hGfin hGne
        exact False.elim (hGne (mem_singleton_iff.mp ((Set.Finite.mem_toFinset _).mp hGfin)))
      · intro hnot; exact False.elim (hnot ((Set.Finite.mem_toFinset _).mpr (mem_singleton F₀))))
    (mem_singleton F₀)

/-- Core combinatorial characterization of circuit argmaxes: for nested sets `S₁, S₂` of a loopless
connected finite matroid `M`, `S₁ ⊆ S₂` holds if and only if
`C \ ⋃_{G ∈ S₂, ¬ C ⊆ G} G ⊆ C \ ⋃_{G ∈ S₁, ¬ C ⊆ G} G` for every circuit `C` of `M`. -/
theorem IsNestedSet.subset_iff_forall_circuit_sdiff_subset {ι : Type*} [Finite ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] {S₁ S₂ : Set (Set ι)}
    (hS₁ : IsNestedSet M S₁) (hS₂ : IsNestedSet M S₂) :
    S₁ ⊆ S₂ ↔ ∀ C, M.IsCircuit C →
      C \ (⋃ G ∈ {G ∈ S₂ | ¬ C ⊆ G}, G) ⊆ C \ (⋃ G ∈ {G ∈ S₁ | ¬ C ⊆ G}, G) := by
  refine ⟨fun hsub C _ ↦ sdiff_subset_sdiff Subset.rfl
    (biUnion_mono (fun G ⟨hGS₁, hCG⟩ ↦ ⟨hsub hGS₁, hCG⟩) fun _ _ ↦ Subset.rfl),
    fun hcircuit F hFS₁ ↦ ?_⟩
  by_contra hFnotS₂
  have hFcf := hS₁.1 F hFS₁
  let SupF : Set (Set ι) := {H ∈ S₂ | F ⊂ H}
  let F' : Set ι := ⋂₀ (insert M.E SupF)
  have hFF' : F ⊆ F' := subset_sInter fun H hH ↦
    (mem_insert_iff.mp hH).elim (· ▸ hFcf.subset_ground) fun hSup ↦ hSup.2.subset
  have hF'E : F' ⊆ M.E := sInter_subset_of_mem (mem_insert M.E SupF)
  have hF'_or : F' = M.E ∨ ∃ H₀, Minimal (· ∈ SupF) H₀ ∧ F' = H₀ := by
    rcases SupF.eq_empty_or_nonempty with hemp | hSupNe
    · exact Or.inl (by simp [F', hemp])
    · obtain ⟨H₀, hH₀min⟩ := (toFinite SupF).exists_minimal hSupNe
      refine Or.inr ⟨H₀, hH₀min, Subset.antisymm
        (sInter_subset_of_mem (mem_insert_of_mem M.E hH₀min.prop)) (subset_sInter fun K hK ↦ ?_)⟩
      rcases mem_insert_iff.mp hK with rfl | hKSup
      · exact (hS₂.1 H₀ hH₀min.prop.1).subset_ground
      · obtain ⟨x, hxF⟩ := hFcf.nonempty
        rcases hS₂.subset_or_subset_of_not_disjoint hH₀min.prop.1 hKSup.1
          (not_disjoint_iff.mpr ⟨x, hH₀min.prop.2.subset hxF, hKSup.2.subset hxF⟩) with h1 | h2
        · exact h1
        · exact hH₀min.le_of_le hKSup h2
  have hF'_conn : (M ↾ F').Connected := by
    rcases hF'_or with hLM | ⟨H₀, hH₀min, hLH₀⟩
    · simpa [hLM] using ‹M.Connected›
    · simpa [hLH₀] using (hS₂.1 H₀ hH₀min.prop.1).connected
  have hF_ssub_F' : F ⊂ F' := ssubset_of_subset_of_ne hFF' fun heq ↦ by
    rcases hF'_or with hLM | ⟨H₀, hH₀min, hLH₀⟩
    · exact hFcf.ne_ground (heq.trans hLM)
    · exact hH₀min.prop.2.ne (heq.trans hLH₀)
  obtain ⟨i, hiF', hinotF⟩ := exists_of_ssubset hF_ssub_F'
  let B : Set (Set ι) := {K ∈ S₂ | (K ∩ F).Nonempty ∧ ¬ F ⊆ K}
  let A : Set (Set ι) := {K | Maximal (· ∈ B) K}
  have hAS₂ : A ⊆ S₂ := fun K hK ↦ hK.prop.1
  have hF_sdiff_A : (F \ ⋃₀ A).Nonempty := by
    by_contra hemp
    have hFA : F ⊆ ⋃₀ A := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hemp)
    obtain ⟨x_f, hx_f⟩ := hFcf.nonempty
    obtain ⟨K₁, hK₁A, _⟩ := hFA hx_f
    have hAne : A.Nonempty := ⟨K₁, hK₁A⟩
    rcases lt_or_ge A.ncard 2 with hcard1 | hcard2
    · obtain ⟨K₀, hAeq⟩ : ∃ K₀, A = {K₀} :=
        ((ncard_le_one_iff_eq (toFinite A)).mp (by omega)).resolve_left hAne.ne_empty
      have hK₀B : K₀ ∈ B := (hAeq ▸ mem_singleton K₀ : K₀ ∈ A).prop
      rw [hAeq, sUnion_singleton] at hFA; exact hK₀B.2.2 hFA
    · have hinc : ∀ G₁ ∈ A, ∀ G₂ ∈ A, G₁ ≠ G₂ → ¬ (G₁ ⊆ G₂ ∨ G₂ ⊆ G₁) := by
        rintro G₁ hG₁ G₂ hG₂ hne (h₁₂ | h₂₁)
        · exact hne (le_antisymm h₁₂ (hG₁.le_of_ge hG₂.prop h₁₂))
        · exact hne (le_antisymm (hG₂.le_of_ge hG₁.prop h₂₁) h₂₁)
      have hsUE : ⋃₀ A ⊆ M.E := sUnion_subset fun K hK ↦ (hS₂.1 K (hAS₂ hK)).subset_ground
      have hclE : M.closure (⋃₀ A) ⊆ M.E := M.closure_subset_ground _
      obtain ⟨x₀, hx₀K₁, hx₀F⟩ := hK₁A.prop.2.1
      have hto_x₀ : ∀ z ∈ ⋃₀ A, (M ↾ M.closure (⋃₀ A)).CircuitRel x₀ z := by
        rintro z ⟨K, hKA, hzK⟩
        obtain ⟨y, hyK, hyF⟩ := hKA.prop.2.1
        exact (circuitRel_restrict_mono (hFA.trans (M.subset_closure _ hsUE)) hclE
          ((connected_iff_forall_circuitRel.mp hFcf.connected) x₀ hx₀F y hyF)).trans
          (circuitRel_restrict_mono ((subset_sUnion_of_mem hKA).trans (M.subset_closure _ hsUE))
            hclE ((connected_iff_forall_circuitRel.mp (hS₂.1 K (hAS₂ hKA)).connected) y hyK z hzK))
      exact hS₂.2 A hAS₂ hcard2 hinc
        (connected_restrict_closure_of_forall_circuitRel hsUE ⟨x₀, mem_sUnion_of_mem hx₀K₁ hK₁A⟩
          fun u hu v hv ↦ (hto_x₀ u hu).symm.trans (hto_x₀ v hv))
  have hB_sub_A : ⋃₀ B ⊆ ⋃₀ A := fun x ⟨K, hKB, hxK⟩ ↦ by
    obtain ⟨M₀, hKM₀, hM₀max⟩ := (toFinite B).exists_le_maximal hKB
    exact mem_sUnion_of_mem (hKM₀ hxK) hM₀max
  obtain ⟨j, hjF, hjnotB⟩ := hF_sdiff_A.mono (sdiff_subset_sdiff Subset.rfl hB_sub_A)
  obtain ⟨rfl, _⟩ | ⟨C, hCrest, hiC, hjC⟩ :=
    (connected_iff_forall_circuitRel.mp hF'_conn) i hiF' j (hFF' hjF)
  · exact hinotF hjF
  · obtain ⟨hCM, hCF'⟩ := (restrict_isCircuit_iff hF'E).mp hCrest
    have hCF : ¬ C ⊆ F := fun h ↦ hinotF (h hiC)
    have hj_in_A₂ : j ∈ C \ ⋃ K ∈ {K ∈ S₂ | ¬ C ⊆ K}, K := by
      refine ⟨hjC, ?_⟩
      simp only [mem_iUnion, mem_ofPred_eq, not_exists]
      rintro K ⟨hKS₂, hCK⟩ hjK
      have hFK : F ⊆ K := by_contra fun hnotFK ↦
        hjnotB (mem_sUnion_of_mem hjK ⟨hKS₂, ⟨j, hjK, hjF⟩, hnotFK⟩)
      have hF_ssub_K : F ⊂ K := ssubset_of_subset_of_ne hFK fun heq ↦ hFnotS₂ (heq ▸ hKS₂)
      exact hCK (hCF'.trans (sInter_subset_of_mem (mem_insert_of_mem M.E ⟨hKS₂, hF_ssub_K⟩)))
    exact (hcircuit C hCM hj_in_A₂).2 (mem_biUnion (x := F) ⟨hFS₁, hCF⟩ hjF)

/-- Two nested sets of a loopless connected finite matroid are equal if and only if they determine
the same circuit-argmax sets on every circuit of `M`. -/
theorem IsNestedSet.eq_iff_forall_circuit_sdiff_eq {ι : Type*} [Finite ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] {S₁ S₂ : Set (Set ι)} (hS₁ : IsNestedSet M S₁)
    (hS₂ : IsNestedSet M S₂) :
    S₁ = S₂ ↔ ∀ C, M.IsCircuit C →
      C \ (⋃ G ∈ {G ∈ S₁ | ¬ C ⊆ G}, G) = C \ (⋃ G ∈ {G ∈ S₂ | ¬ C ⊆ G}, G) :=
  ⟨fun h C _ ↦ by rw [h], fun h ↦ Subset.antisymm
    ((hS₁.subset_iff_forall_circuit_sdiff_subset hS₂).mpr fun C hC ↦ (h C hC).symm.subset)
    ((hS₂.subset_iff_forall_circuit_sdiff_subset hS₁).mpr fun C hC ↦ (h C hC).subset)⟩

/-- Strict inclusion between nested sets holds if and only if all circuit-argmax sets satisfy
reverse inclusion and at least one circuit has strict inclusion. -/
theorem IsNestedSet.ssubset_iff_circuit_sdiff {ι : Type*} [Finite ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] {S₁ S₂ : Set (Set ι)} (hS₁ : IsNestedSet M S₁)
    (hS₂ : IsNestedSet M S₂) :
    S₁ ⊂ S₂ ↔
      (∀ C, M.IsCircuit C →
        C \ (⋃ G ∈ {G ∈ S₂ | ¬ C ⊆ G}, G) ⊆ C \ (⋃ G ∈ {G ∈ S₁ | ¬ C ⊆ G}, G)) ∧
      ∃ C, M.IsCircuit C ∧
        C \ (⋃ G ∈ {G ∈ S₂ | ¬ C ⊆ G}, G) ⊂ C \ (⋃ G ∈ {G ∈ S₁ | ¬ C ⊆ G}, G) := by
  rw [ssubset_iff_subset_ne, hS₁.subset_iff_forall_circuit_sdiff_subset hS₂, ne_eq,
    hS₁.eq_iff_forall_circuit_sdiff_eq hS₂]
  push Not
  exact and_congr_right fun hsub ↦ exists_congr fun C ↦ and_congr_right fun hC ↦
    ⟨fun hne ↦ ssubset_of_subset_of_ne (hsub C hC) hne.symm, fun hss ↦ hss.ne.symm⟩

/-- The nested set fan $\mathcal{N}(M) = \{K_{\mathcal{S}} \mid \mathcal{S} \text{ nested}\}$
consisting of the lineality-invariant polyhedral cones associated to nested sets of `M`. -/
noncomputable def nestedFan {ι : Type*} [Finite ι] (M : Matroid ι) : Set (Set (ι → ℝ)) :=
  {K | ∃ S, IsNestedSet M S ∧ K = nestedCone S}

/-- Unfolded definition of `nestedFan`. -/
theorem nestedFan_def {ι : Type*} [Finite ι] (M : Matroid ι) :
    nestedFan M = {K | ∃ S, IsNestedSet M S ∧ K = nestedCone S} := rfl

/-- Membership characterization for `nestedFan`. -/
@[simp]
theorem mem_nestedFan {ι : Type*} [Finite ι] {M : Matroid ι} {K : Set (ι → ℝ)} :
    K ∈ nestedFan M ↔ ∃ S, IsNestedSet M S ∧ K = nestedCone S := Iff.rfl

/-- Origin-pointed nested set fan $\mathcal{N}_0(M) = \{K_{\mathcal{S}}^0 \mid \mathcal{S}
\text{ nested}\}$. -/
noncomputable def nestedFanOrigin {ι : Type*} [Finite ι] (M : Matroid ι) : Set (Set (ι → ℝ)) :=
  {K | ∃ S, IsNestedSet M S ∧ K = nestedConeOrigin S}

/-- Unfolded definition of `nestedFanOrigin`. -/
theorem nestedFanOrigin_def {ι : Type*} [Finite ι] (M : Matroid ι) :
    nestedFanOrigin M = {K | ∃ S, IsNestedSet M S ∧ K = nestedConeOrigin S} := rfl

/-- Membership characterization for `nestedFanOrigin`. -/
@[simp]
theorem mem_nestedFanOrigin {ι : Type*} [Finite ι] {M : Matroid ι} {K : Set (ι → ℝ)} :
    K ∈ nestedFanOrigin M ↔ ∃ S, IsNestedSet M S ∧ K = nestedConeOrigin S := Iff.rfl

/-- Injectivity of `S ↦ nestedCone S` on nested sets of a connected finite matroid with
`M.E = Set.univ`. -/
theorem nestedCone_eq_nestedCone_iff {ι : Type*} [Finite ι] [Nonempty ι] {M : Matroid ι}
    [M.Connected] (hE : M.E = Set.univ) {S₁ S₂ : Set (Set ι)}
    (hS₁ : IsNestedSet M S₁) (hS₂ : IsNestedSet M S₂) :
    nestedCone S₁ = nestedCone S₂ ↔ S₁ = S₂ :=
  ⟨fun h ↦ Subset.antisymm ((nestedCone_subset_nestedCone_iff hE hS₁ hS₂).mp h.subset)
    ((nestedCone_subset_nestedCone_iff hE hS₂ hS₁).mp h.symm.subset), fun h ↦ by rw [h]⟩

/-- Every $M$-ultrametric `w ∈ bergmanFan M` belongs to the relative interior of the nested cone of
a unique nested set `S` of `M`. -/
theorem existsUnique_nestedSet_mem_intrinsicInterior {ι : Type*} [Finite ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {w : ι → ℝ}
    (hw : w ∈ bergmanFan M) :
    ∃! S, IsNestedSet M S ∧ w ∈ intrinsicInterior ℝ (nestedCone S) := by
  refine ⟨nestedSetOfUltrametric M w,
    ⟨isNestedSet_nestedSetOfUltrametric hE hw,
      mem_intrinsicInterior_nestedCone_nestedSetOfUltrametric hE hw⟩, ?_⟩
  rintro S ⟨hS, hwS⟩
  have hS₀ := isNestedSet_nestedSetOfUltrametric hE hw
  have hw₀ := mem_intrinsicInterior_nestedCone_nestedSetOfUltrametric hE hw
  refine (hS.eq_iff_forall_circuit_sdiff_eq hS₀).mpr fun C hC ↦ ?_
  rw [← hS.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone hwS hC,
    ← hS₀.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone hw₀ hC]

/-- The union of the cones in `nestedFan M` equals `bergmanFan M`. -/
theorem sUnion_nestedFan_eq_bergmanFan {ι : Type*} [Finite ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] (hE : M.E = Set.univ) :
    ⋃₀ nestedFan M = bergmanFan M := by
  refine Subset.antisymm ?_ fun w hw ↦ ?_
  · rintro w ⟨K, ⟨S, hS, rfl⟩, hwK⟩
    exact hS.nestedCone_subset_bergmanFan hwK
  · exact mem_sUnion_of_mem
      (intrinsicInterior_subset (mem_intrinsicInterior_nestedCone_nestedSetOfUltrametric hE hw))
      ⟨nestedSetOfUltrametric M w, isNestedSet_nestedSetOfUltrametric hE hw, rfl⟩

/-- Relative interiors of distinct cones in `nestedFan M` are disjoint. -/
theorem disjoint_intrinsicInterior_of_mem_nestedFan {ι : Type*} [Finite ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {K₁ K₂ : Set (ι → ℝ)}
    (hK₁ : K₁ ∈ nestedFan M) (hK₂ : K₂ ∈ nestedFan M) (hne : K₁ ≠ K₂) :
    Disjoint (intrinsicInterior ℝ K₁) (intrinsicInterior ℝ K₂) := by
  obtain ⟨S₁, hS₁, rfl⟩ := hK₁
  obtain ⟨S₂, hS₂, rfl⟩ := hK₂
  rw [disjoint_iff_forall_ne]
  rintro w hw₁ _ hw₂ rfl
  have hw_berg : w ∈ bergmanFan M := hS₁.nestedCone_subset_bergmanFan (intrinsicInterior_subset hw₁)
  obtain ⟨_, _, huniq⟩ := existsUnique_nestedSet_mem_intrinsicInterior hE hw_berg
  exact hne (congr_arg nestedCone ((huniq S₁ ⟨hS₁, hw₁⟩).trans (huniq S₂ ⟨hS₂, hw₂⟩).symm))

/-- Circuit-argmax cone inclusion characterization: for cones $K, K' \in \mathcal{N}(M)$ and points
$w \in \mathrm{relint}\, K$, $w' \in \mathrm{relint}\, K'$, $K \subseteq K'$ holds if and only if
$\mathrm{argmax}_{e \in C} w'_e \subseteq \mathrm{argmax}_{e \in C} w_e$ for all circuits $C$ of
$M$. -/
theorem nestedCone_subset_iff_forall_circuitArgmax_subset {ι : Type*} [Finite ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {K K' : Set (ι → ℝ)}
    (hK : K ∈ nestedFan M) (hK' : K' ∈ nestedFan M) {w w' : ι → ℝ}
    (hw : w ∈ intrinsicInterior ℝ K) (hw' : w' ∈ intrinsicInterior ℝ K') :
    K ⊆ K' ↔ ∀ C, M.IsCircuit C → circuitArgmax C w' ⊆ circuitArgmax C w := by
  obtain ⟨S, hS, rfl⟩ := hK
  obtain ⟨S', hS', rfl⟩ := hK'
  rw [nestedCone_subset_nestedCone_iff hE hS hS', hS.subset_iff_forall_circuit_sdiff_subset hS']
  refine forall_congr' fun C ↦ imp_congr_right fun hC ↦ ?_
  rw [hS.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone hw hC,
    hS'.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone hw' hC]

/-- Strict cone inclusion characterization: for cones $K, K' \in \mathcal{N}(M)$ and points
$w \in \mathrm{relint}\, K$, $w' \in \mathrm{relint}\, K'$, $K \subset K'$ holds if and only if
$\mathrm{argmax}_{e \in C} w'_e \subseteq \mathrm{argmax}_{e \in C} w_e$ for all circuits $C$ of
$M$, with strict inclusion for at least one circuit. -/
theorem nestedCone_ssubset_iff_circuitArgmax {ι : Type*} [Finite ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {K K' : Set (ι → ℝ)}
    (hK : K ∈ nestedFan M) (hK' : K' ∈ nestedFan M) {w w' : ι → ℝ}
    (hw : w ∈ intrinsicInterior ℝ K) (hw' : w' ∈ intrinsicInterior ℝ K') :
    K ⊂ K' ↔
      (∀ C, M.IsCircuit C → circuitArgmax C w' ⊆ circuitArgmax C w) ∧
      ∃ C, M.IsCircuit C ∧ circuitArgmax C w' ⊂ circuitArgmax C w := by
  obtain ⟨S, hS, rfl⟩ := hK
  obtain ⟨S', hS', rfl⟩ := hK'
  have hss : nestedCone S ⊂ nestedCone S' ↔ S ⊂ S' := by
    rw [ssubset_iff_subset_ne, ssubset_iff_subset_ne,
      nestedCone_subset_nestedCone_iff hE hS hS', ne_eq,
      nestedCone_eq_nestedCone_iff hE hS hS']
  rw [hss, hS.ssubset_iff_circuit_sdiff hS']
  refine and_congr
    (forall_congr' fun C ↦ imp_congr_right fun hC ↦ ?_)
    (exists_congr fun C ↦ and_congr_right fun hC ↦ ?_)
  · rw [hS.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone hw hC,
      hS'.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone hw' hC]
  · rw [hS.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone hw hC,
      hS'.circuitArgmax_eq_of_mem_intrinsicInterior_nestedCone hw' hC]

/-- Cone equality characterization: for cones $K, K' \in \mathcal{N}(M)$ and points
$u \in \mathrm{relint}\, K$, $w \in \mathrm{relint}\, K'$, $K = K'$ holds if and only if
$\mathrm{argmax}_{e \in C} u_e = \mathrm{argmax}_{e \in C} w_e$ for all circuits $C$ of $M$. -/
theorem nestedCone_eq_iff_forall_circuitArgmax_eq {ι : Type*} [Finite ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {K K' : Set (ι → ℝ)}
    (hK : K ∈ nestedFan M) (hK' : K' ∈ nestedFan M) {u w : ι → ℝ}
    (hu : u ∈ intrinsicInterior ℝ K) (hw : w ∈ intrinsicInterior ℝ K') :
    K = K' ↔ ∀ C, M.IsCircuit C → circuitArgmax C u = circuitArgmax C w := by
  rw [Subset.antisymm_iff,
    nestedCone_subset_iff_forall_circuitArgmax_subset hE hK hK' hu hw,
    nestedCone_subset_iff_forall_circuitArgmax_subset hE hK' hK hw hu]
  exact ⟨fun ⟨h1, h2⟩ C hC ↦ Subset.antisymm (h2 C hC) (h1 C hC),
    fun h ↦ ⟨fun C hC ↦ (h C hC).symm.subset, fun C hC ↦ (h C hC).subset⟩⟩

/-- Origin-pointed cone inclusion characterization: for cones $K, K' \in \mathcal{N}_0(M)$ and
points $w \in \mathrm{relint}\, K$, $w' \in \mathrm{relint}\, K'$, $K \subseteq K'$ holds if and
only if $\mathrm{argmax}_{e \in C} w'_e \subseteq \mathrm{argmax}_{e \in C} w_e$ for all circuits
$C$ of $M$. -/
theorem nestedConeOrigin_subset_iff_forall_circuitArgmax_subset {ι : Type*} [Finite ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] {K K' : Set (ι → ℝ)}
    (hK : K ∈ nestedFanOrigin M) (hK' : K' ∈ nestedFanOrigin M) {w w' : ι → ℝ}
    (hw : w ∈ intrinsicInterior ℝ K) (hw' : w' ∈ intrinsicInterior ℝ K') :
    K ⊆ K' ↔ ∀ C, M.IsCircuit C → circuitArgmax C w' ⊆ circuitArgmax C w := by
  obtain ⟨S, hS, rfl⟩ := hK
  obtain ⟨S', hS', rfl⟩ := hK'
  rw [nestedConeOrigin_subset_nestedConeOrigin_iff hS hS',
    hS.subset_iff_forall_circuit_sdiff_subset hS']
  refine forall_congr' fun C ↦ imp_congr_right fun hC ↦ ?_
  rw [hS.circuitArgmax_eq_of_mem_intrinsicInterior_nestedConeOrigin hw hC,
    hS'.circuitArgmax_eq_of_mem_intrinsicInterior_nestedConeOrigin hw' hC]

/-- Origin-pointed strict cone inclusion characterization: for cones $K, K' \in \mathcal{N}_0(M)$
and points $w \in \mathrm{relint}\, K$, $w' \in \mathrm{relint}\, K'$, $K \subset K'$ holds if and
only if $\mathrm{argmax}_{e \in C} w'_e \subseteq \mathrm{argmax}_{e \in C} w_e$ for all circuits
$C$ of $M$, with strict inclusion for at least one circuit. -/
theorem nestedConeOrigin_ssubset_iff_circuitArgmax {ι : Type*} [Finite ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] {K K' : Set (ι → ℝ)}
    (hK : K ∈ nestedFanOrigin M) (hK' : K' ∈ nestedFanOrigin M) {w w' : ι → ℝ}
    (hw : w ∈ intrinsicInterior ℝ K) (hw' : w' ∈ intrinsicInterior ℝ K') :
    K ⊂ K' ↔
      (∀ C, M.IsCircuit C → circuitArgmax C w' ⊆ circuitArgmax C w) ∧
      ∃ C, M.IsCircuit C ∧ circuitArgmax C w' ⊂ circuitArgmax C w := by
  obtain ⟨S, hS, rfl⟩ := hK
  obtain ⟨S', hS', rfl⟩ := hK'
  have hss : nestedConeOrigin S ⊂ nestedConeOrigin S' ↔ S ⊂ S' := by
    rw [ssubset_iff_subset_ne, ssubset_iff_subset_ne,
      nestedConeOrigin_subset_nestedConeOrigin_iff hS hS', ne_eq, Subset.antisymm_iff,
      nestedConeOrigin_subset_nestedConeOrigin_iff hS hS',
      nestedConeOrigin_subset_nestedConeOrigin_iff hS' hS, ← Subset.antisymm_iff]
  rw [hss, hS.ssubset_iff_circuit_sdiff hS']
  refine and_congr
    (forall_congr' fun C ↦ imp_congr_right fun hC ↦ ?_)
    (exists_congr fun C ↦ and_congr_right fun hC ↦ ?_)
  · rw [hS.circuitArgmax_eq_of_mem_intrinsicInterior_nestedConeOrigin hw hC,
      hS'.circuitArgmax_eq_of_mem_intrinsicInterior_nestedConeOrigin hw' hC]
  · rw [hS.circuitArgmax_eq_of_mem_intrinsicInterior_nestedConeOrigin hw hC,
      hS'.circuitArgmax_eq_of_mem_intrinsicInterior_nestedConeOrigin hw' hC]

/-- Origin-pointed cone equality characterization: for cones $K, K' \in \mathcal{N}_0(M)$ and
points $u \in \mathrm{relint}\, K$, $w \in \mathrm{relint}\, K'$, $K = K'$ holds if and only if
$\mathrm{argmax}_{e \in C} u_e = \mathrm{argmax}_{e \in C} w_e$ for all circuits $C$ of $M$. -/
theorem nestedConeOrigin_eq_iff_forall_circuitArgmax_eq {ι : Type*} [Finite ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] {K K' : Set (ι → ℝ)}
    (hK : K ∈ nestedFanOrigin M) (hK' : K' ∈ nestedFanOrigin M) {u w : ι → ℝ}
    (hu : u ∈ intrinsicInterior ℝ K) (hw : w ∈ intrinsicInterior ℝ K') :
    K = K' ↔ ∀ C, M.IsCircuit C → circuitArgmax C u = circuitArgmax C w := by
  rw [Subset.antisymm_iff,
    nestedConeOrigin_subset_iff_forall_circuitArgmax_subset hK hK' hu hw,
    nestedConeOrigin_subset_iff_forall_circuitArgmax_subset hK' hK hw hu]
  exact ⟨fun ⟨h1, h2⟩ C hC ↦ Subset.antisymm (h2 C hC) (h1 C hC),
    fun h ↦ ⟨fun C hC ↦ (h C hC).symm.subset, fun C hC ↦ (h C hC).subset⟩⟩

/-- Pointwise cone membership characterization in terms of a relative-interior witness
$w' \in \mathrm{relint}\, K'$: an $M$-ultrametric $w \in \widetilde{\mathcal{B}}(M)$ lies in $K'$ if
and only if $\mathrm{argmax}_{e \in C} w'_e \subseteq \mathrm{argmax}_{e \in C} w_e$ for all
circuits $C$ of $M$. -/
theorem mem_nestedCone_iff_forall_circuitArgmax_subset {ι : Type*} [Finite ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {K' : Set (ι → ℝ)}
    (hK' : K' ∈ nestedFan M) {w' : ι → ℝ} (hw' : w' ∈ intrinsicInterior ℝ K')
    {w : ι → ℝ} (hw : w ∈ bergmanFan M) :
    w ∈ K' ↔ ∀ C, M.IsCircuit C → circuitArgmax C w' ⊆ circuitArgmax C w := by
  let S := nestedSetOfUltrametric M w
  have hS : IsNestedSet M S := isNestedSet_nestedSetOfUltrametric hE hw
  have hw_int : w ∈ intrinsicInterior ℝ (nestedCone S) :=
    mem_intrinsicInterior_nestedCone_nestedSetOfUltrametric hE hw
  have hK : nestedCone S ∈ nestedFan M := ⟨S, hS, rfl⟩
  rw [← nestedCone_subset_iff_forall_circuitArgmax_subset hE hK hK' hw_int hw']
  refine ⟨fun hwK' ↦ ?_, fun hsub ↦ hsub (intrinsicInterior_subset hw_int)⟩
  obtain ⟨S', hS', rfl⟩ := hK'
  obtain ⟨c, μ, hμ, rfl⟩ := hwK'
  let Supp : Set (Set ι) := {F ∈ S' | 0 < μ F}
  have hSupp : IsNestedSet M Supp := hS'.subset fun _ h ↦ h.1
  have heq : c • (1 : ι → ℝ) - ∑ F ∈ (toFinite S').toFinset, μ F • indicatorVec F =
      c • (1 : ι → ℝ) - ∑ F ∈ (toFinite Supp).toFinset, μ F • indicatorVec F := by
    congr 1
    have hsub_fin : (toFinite Supp).toFinset ⊆ (toFinite S').toFinset := fun F hF ↦
      (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp hF).1
    rw [← Finset.sum_subset hsub_fin]
    intro F hFfin hFnot
    have hFS' : F ∈ S' := (Set.Finite.mem_toFinset _).mp hFfin
    have hnotpos : ¬ 0 < μ F := fun hp ↦ hFnot ((Set.Finite.mem_toFinset _).mpr ⟨hFS', hp⟩)
    simp [le_antisymm (not_lt.mp hnotpos) (hμ F hFS')]
  have hw_supp_int : c • (1 : ι → ℝ) - ∑ F ∈ (toFinite S').toFinset, μ F • indicatorVec F ∈
      intrinsicInterior ℝ (nestedCone Supp) := by
     rw [heq, hSupp.intrinsicInterior_nestedCone]
     exact ⟨c, μ, fun _ h ↦ h.2, rfl⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_nestedSet_mem_intrinsicInterior hE hw
  have hS_eq : S = Supp := (huniq S ⟨hS, hw_int⟩).trans (huniq Supp ⟨hSupp, hw_supp_int⟩).symm
  rw [hS_eq]
  exact nestedCone_mono fun _ h ↦ h.1

/-- Relative-interior membership characterization via circuit argmax equality. -/
theorem mem_intrinsicInterior_iff_forall_circuitArgmax_eq {ι : Type*} [Finite ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {K' : Set (ι → ℝ)}
    (hK' : K' ∈ nestedFan M) {w' : ι → ℝ} (hw' : w' ∈ intrinsicInterior ℝ K')
    {w : ι → ℝ} (hw : w ∈ bergmanFan M) :
    w ∈ intrinsicInterior ℝ K' ↔ ∀ C, M.IsCircuit C → circuitArgmax C w' = circuitArgmax C w := by
  let S := nestedSetOfUltrametric M w
  have hS : IsNestedSet M S := isNestedSet_nestedSetOfUltrametric hE hw
  have hw_int : w ∈ intrinsicInterior ℝ (nestedCone S) :=
    mem_intrinsicInterior_nestedCone_nestedSetOfUltrametric hE hw
  have hK : nestedCone S ∈ nestedFan M := ⟨S, hS, rfl⟩
  constructor
  · intro hwK'_int
    have heq : K' = nestedCone S := by
      by_contra hne
      exact (disjoint_intrinsicInterior_of_mem_nestedFan hE hK' hK hne).notMem_of_mem_left
        hwK'_int hw_int
    exact (nestedCone_eq_iff_forall_circuitArgmax_eq hE hK' hK hw' hw_int).mp heq
  · intro hall
    have heq : K' = nestedCone S :=
      (nestedCone_eq_iff_forall_circuitArgmax_eq hE hK' hK hw' hw_int).mpr hall
    rwa [heq]

/-- Cone relative-boundary characterization: for any cone $K' \in \mathcal{N}(M)$,
$w' \in \mathrm{relint}\, K'$, and $w \in K'$, we have $w \in \partial K'$ (`nestedConeBoundary K'`)
if and only if there exists a circuit $C$ of $M$ such that
$\mathrm{argmax}_{e \in C} w'_e \subsetneq \mathrm{argmax}_{e \in C} w_e$. -/
theorem mem_nestedConeBoundary_iff_exists_circuitArgmax_ssubset {ι : Type*} [Finite ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {K' : Set (ι → ℝ)}
    (hK' : K' ∈ nestedFan M) {w' : ι → ℝ} (hw' : w' ∈ intrinsicInterior ℝ K')
    {w : ι → ℝ} (hw : w ∈ K') :
    w ∈ nestedConeBoundary K' ↔
      ∃ C, M.IsCircuit C ∧ circuitArgmax C w' ⊂ circuitArgmax C w := by
  obtain ⟨S', hS', hK'_eq⟩ := hK'
  have hw_berg : w ∈ bergmanFan M := hS'.nestedCone_subset_bergmanFan (hK'_eq ▸ hw)
  have hsub_all : ∀ C, M.IsCircuit C → circuitArgmax C w' ⊆ circuitArgmax C w :=
     (mem_nestedCone_iff_forall_circuitArgmax_subset hE ⟨S', hS', hK'_eq⟩ hw' hw_berg).mp hw
  rw [mem_nestedConeBoundary, and_iff_right hw,
    mem_intrinsicInterior_iff_forall_circuitArgmax_eq hE ⟨S', hS', hK'_eq⟩ hw' hw_berg]
  push Not
  exact exists_congr fun C ↦ and_congr_right fun hC ↦
    ⟨fun hne ↦ ssubset_of_subset_of_ne (hsub_all C hC) hne, fun hss ↦ hss.ne⟩

end NestedFan

/-! ### 2. Maximal Cones of the Nested Set Fan and Non-Constancy -/

section MaximalCones

/-- A maximal cone of $\mathcal{N}(M)$: a cone `K ∈ nestedFan M` maximal under inclusion. -/
def IsMaximalNestedCone {ι : Type*} [Finite ι] (M : Matroid ι) (K : Set (ι → ℝ)) : Prop :=
  Maximal (· ∈ nestedFan M) K

/-- Unfolded definition of `IsMaximalNestedCone`. -/
theorem isMaximalNestedCone_def {ι : Type*} [Finite ι] (M : Matroid ι) (K : Set (ι → ℝ)) :
    IsMaximalNestedCone M K ↔ Maximal (· ∈ nestedFan M) K := Iff.rfl

/-- Every cone of `nestedFan M` is contained in a maximal cone of `nestedFan M`. -/
theorem exists_maximalNestedCone_superset {ι : Type*} [Finite ι] {M : Matroid ι}
    {K : Set (ι → ℝ)} (hK : K ∈ nestedFan M) :
    ∃ K_max, IsMaximalNestedCone M K_max ∧ K ⊆ K_max := by
  have hfin : (nestedFan M).Finite := by
    refine (Set.finite_univ.image nestedCone).subset ?_
    rintro _ ⟨S, _, rfl⟩
    exact mem_image_of_mem nestedCone (mem_univ S)
  obtain ⟨K_max, hsub, hmax⟩ := hfin.exists_le_maximal hK
  exact ⟨K_max, hmax, hsub⟩

/-- A nested cone `nestedCone S` is maximal in `nestedFan M` if and only if `S` is maximal among
nested sets of `M`. -/
theorem isMaximalNestedCone_iff_maximal_isNestedSet {ι : Type*} [Finite ι] [Nonempty ι]
    {M : Matroid ι} [M.Connected] (hE : M.E = Set.univ) {S : Set (Set ι)}
    (hS : IsNestedSet M S) :
    IsMaximalNestedCone M (nestedCone S) ↔ Maximal (IsNestedSet M) S := by
  constructor
  · intro hmax
    refine ⟨hS, fun S' hS' hSS' ↦ ?_⟩
    have hcone_le := hmax.le_of_ge ⟨S', hS', rfl⟩ (nestedCone_mono hSS')
    exact (nestedCone_subset_nestedCone_iff hE hS' hS).mp hcone_le
  · intro hmax
    refine ⟨⟨S, hS, rfl⟩, ?_⟩
    rintro K' ⟨S', hS', rfl⟩ hsub
    exact nestedCone_mono (hmax.le_of_ge hS' ((nestedCone_subset_nestedCone_iff hE hS hS').mp hsub))

/-- In a loopless finite matroid `M` of rank at least `2`, every maximal nested set is nonempty
(any rank-`1` flat `M.closure {e}` is a proper nonempty connected flat). -/
theorem nonempty_of_maximal_isNestedSet {ι : Type*} [Finite ι] {M : Matroid ι}
    [M.Loopless] (hrk : 2 ≤ M.rank) {S : Set (Set ι)}
    (hmax : Maximal (IsNestedSet M) S) : S.Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hEne : M.E.Nonempty := by
    by_contra hEemp
    rw [not_nonempty_iff_eq_empty] at hEemp
    have hrk0 : M.rank = 0 := by
      rw [M.rank_def, ← M.eRk_ground, hEemp, eRk_empty]
      rfl
    omega
  obtain ⟨e, heE⟩ := hEne
  set F := M.closure {e}
  have heF : e ∈ F := M.subset_closure {e} (singleton_subset_iff.mpr heE) (mem_singleton e)
  have hFflat : M.IsFlat F := M.isFlat_closure {e}
  have hFeRk : M.eRk F = 1 := by
    rw [M.eRk_closure_eq]
    exact (M.isNonloop_of_loopless heE).eRk_eq
  have hFneE : F ≠ M.E := by
    intro heq
    have hrk1 : M.rank = 1 := by
      rw [M.rank_def, ← M.eRk_ground, ← heq, hFeRk]
      rfl
    omega
  have hFconn : (M ↾ F).Connected := by
    refine connected_of_forall_circuitRel fun x hx y hy ↦ ?_
    rcases eq_or_ne x y with rfl | hxy
    · exact circuitRel_refl hx
    · have hpair_dep : ¬ M.Indep {x, y} := by
        intro hind
        have hle := Indep.encard_le_eRk_of_subset hind (pair_subset hx hy)
        rw [restrict_ground_eq, hFeRk, encard_pair hxy] at hle
        norm_num at hle
      have hpair_E : {x, y} ⊆ M.E := (pair_subset hx hy).trans hFflat.subset_ground
      obtain ⟨C, hCsub, hC⟩ := (dep_iff.mpr ⟨hpair_dep, hpair_E⟩).exists_isCircuit_subset
      have hCeq : C = {x, y} := by
        refine Subset.antisymm hCsub ?_
        have h2 := two_le_ncard_of_isCircuit hC
        have hfin : ({x, y} : Set ι).Finite := toFinite _
        exact eq_of_subset_of_ncard_le hCsub (by rwa [ncard_pair hxy]) hfin |>.symm.subset
      subst hCeq
      exact (hC.isCircuit_restrict_of_subset (pair_subset hx hy)).circuitRel
        (mem_insert x {y}) (mem_insert_of_mem x (mem_singleton y))
  have hFcf : IsConnectedFlat M F := ⟨hFflat, ⟨e, heF⟩, hFneE, hFconn⟩
  have hSing : IsNestedSet M {F} := isNestedSet_singleton hFcf
  have hle := hmax.le_of_ge hSing (hemp ▸ empty_subset {F})
  rw [hemp] at hle
  exact notMem_empty F (hle (mem_singleton F))

/-- Non-constancy of points in the relative interior of any maximal cone of $\mathcal{N}(M)$: in a
loopless connected finite matroid `M` (`M.E = Set.univ`) of rank at least `2`, for any maximal cone
`K` of `nestedFan M` and any `w ∈ intrinsicInterior ℝ K`, there exists a circuit `C` of `M` on which
`w` is non-constant (`circuitArgmax C w ⊂ C`). -/
theorem exists_circuit_nonconst_of_mem_intrinsicInterior_maximal {ι : Type*} [Finite ι]
    [Nonempty ι] {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ)
    (hrk : 2 ≤ M.rank) {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K) {w : ι → ℝ}
    (hw : w ∈ intrinsicInterior ℝ K) :
    ∃ C, M.IsCircuit C ∧ circuitArgmax C w ⊂ C ∧ ∃ e ∈ C, ∃ f ∈ C, w e ≠ w f := by
  obtain ⟨S, hS, rfl⟩ := hK.prop
  have hmaxS : Maximal (IsNestedSet M) S :=
    (isMaximalNestedCone_iff_maximal_isNestedSet hE hS).mp hK
  obtain ⟨F, hFS⟩ := nonempty_of_maximal_isNestedSet hrk hmaxS
  have hne : nestedCone (∅ : Set (Set ι)) ≠ nestedCone S := fun heq ↦
    notMem_empty F (((nestedCone_eq_nestedCone_iff hE (isNestedSet_empty M) hS).mp heq) ▸ hFS)
  have h0_int : (0 : ι → ℝ) ∈ intrinsicInterior ℝ (nestedCone (∅ : Set (Set ι))) := by
    rw [(isNestedSet_empty M).intrinsicInterior_nestedCone]
    exact ⟨0, fun _ ↦ 1, by simp, by simp⟩
  have hss : nestedCone (∅ : Set (Set ι)) ⊂ nestedCone S :=
    ssubset_of_subset_of_ne (nestedCone_mono (empty_subset S)) hne
  obtain ⟨_, C, hC, harg_ss⟩ :=
    (nestedCone_ssubset_iff_circuitArgmax hE ⟨∅, isNestedSet_empty M, rfl⟩ ⟨S, hS, rfl⟩
      h0_int hw).mp hss
  have h0_arg : circuitArgmax C (0 : ι → ℝ) = C := circuitArgmax_const C 0
  rw [h0_arg] at harg_ss
  obtain ⟨f, hfC, hfnot⟩ := exists_of_ssubset harg_ss
  obtain ⟨e, hearg⟩ := circuitArgmax_nonempty hC.nonempty w
  refine ⟨C, hC, harg_ss, e, hearg.1, f, hfC, fun heq ↦ hfnot ⟨hfC, fun g hgC ↦ ?_⟩⟩
  exact (hearg.2 g hgC).trans_eq heq

end MaximalCones

end Papers.arxiv_2505_09584
