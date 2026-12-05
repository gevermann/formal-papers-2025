module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Data.Set.Card

/-!
# Core Definitions for Balancing Games and $V$-Closed Sets (`arXiv:2512.03273`)

This module formalizes the foundational definitions and basic algebraic/topological APIs from
Sections 1 and 2 of Imre Bárány and Jeck Lim, *"Balancing games on unbounded sets"*
(`arXiv:2512.03273`):

- **$V$-closed sets** (`Papers.arxiv_2512_03273.IsVClosed`): closure under adding or
  subtracting every generator `v ∈ V`, translation invariance, topological closure preservation,
  union closure, subgroup intersections, and linear-image/preimage covariance.
- **Subset sums, center of gravity, and zonotope bridges**: `V`-closedness of `Convex.subsetSums`
  and its translates, the center of gravity `gravityCenter`, central symmetry of `P(V)` and `Z(V)`,
  the signed-sum characterization of `P(V) - g(V)`, and `conv P(V) = Z(V)`.
- **Balancing game `G(V, K)`**: `PusherStrategy`, `ChooserStrategy`, `gameStateFrom`, `gameState`,
  `PusherWins`, and `ChooserWins`.
- **Non-parallel generator sets**: `IsNonParallel` and its invariance under linear equivalences,
  nonzero scalar rescalings, sign flips, negation, subsets, and pairwise linearly independent
  families.

## Main declarations

- `Papers.arxiv_2512_03273.IsVClosed`, `isVClosed_def`, `isVClosed_iff`, `IsVClosed.mono`,
  `IsVClosed.vadd`, `IsVClosed.closure`, `isVClosed_sUnion`, `isVClosed_iUnion`,
  `IsVClosed.inter_addSubgroup`, `IsVClosed.linearMap_image`, `IsVClosed.preimage_linearMap`.
- `Papers.arxiv_2512_03273.isVClosed_subsetSums`, `isVClosed_vadd_subsetSums`,
  `zero_mem_vadd_subsetSums_iff`, `gravityCenter`, `gravityCenter_def`, `two_smul_gravityCenter`,
  `two_smul_gravityCenter_sub_mem_subsetSums_iff`, `two_smul_gravityCenter_sub_mem_zonotope_iff`,
  `mem_neg_gravityCenter_vadd_subsetSums_iff`, `gravityCenter_mem_subsetSums_iff`,
  `convexHull_subsetSums_eq_zonotope`.
- `Papers.arxiv_2512_03273.PusherStrategy`, `ChooserStrategy`, `gameStateFrom`, `gameState`,
  `PusherWins`, `ChooserWins`.
- `Papers.arxiv_2512_03273.IsNonParallel`, `isNonParallel_def`, `isNonParallel_iff`,
  `IsNonParallel.ne_zero_of_one_lt_ncard`, `IsNonParallel.image_linearEquiv`,
  `IsNonParallel.image_smul`, `IsNonParallel.signFlip`, `IsNonParallel.neg`, `IsNonParallel.mono`,
  `isNonParallel_image_of_linearIndependent_pair`.

## Source correspondence

Formalizes the core definitions and preliminary bridges of Sections 1 and 2 of
`main.tex`:

- Section 1, definition of `V`-closed sets and Section 2 remark on closures: `IsVClosed` and API.
- Section 1, `P(V)` and `g(V)`: `isVClosed_subsetSums`, `isVClosed_vadd_subsetSums`,
  `gravityCenter`, `two_smul_gravityCenter_sub_mem_subsetSums_iff`.
- Section 1, balancing game `G(V, K)`: `PusherStrategy`, `ChooserStrategy`, `gameState`,
  `PusherWins`, `ChooserWins`.
- Section 1, condition `\label{eq:nonpar}`: `IsNonParallel` and its API.
- Section 2, `conv P(V) = Z(V)` and `P(V) - g(V)`: `convexHull_subsetSums_eq_zonotope`,
  `two_smul_gravityCenter_sub_mem_zonotope_iff`, `mem_neg_gravityCenter_vadd_subsetSums_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset
open scoped Pointwise

/-! ### $V$-closed sets -/

section IsVClosed

variable {E : Type*} [AddCommGroup E]

/-- A subset `T` of an additive commutative group `E` is **`V`-closed** if for every `t ∈ T` and
every `v ∈ V`, either `t + v ∈ T` or `t - v ∈ T`. -/
def IsVClosed (V T : Set E) : Prop :=
  ∀ t ∈ T, ∀ v ∈ V, t + v ∈ T ∨ t - v ∈ T

/-- Definitional unfolding of `IsVClosed`. -/
theorem isVClosed_def (V T : Set E) :
    IsVClosed V T = (∀ t ∈ T, ∀ v ∈ V, t + v ∈ T ∨ t - v ∈ T) := by rfl

/-- Characterization of `IsVClosed` by membership of `t + v` or `t - v`. -/
@[simp, grind =]
theorem isVClosed_iff {V T : Set E} :
    IsVClosed V T ↔ ∀ t ∈ T, ∀ v ∈ V, t + v ∈ T ∨ t - v ∈ T := Iff.rfl

/-- Restriction of a `V`-closed set: if `T` is `V₂`-closed and `V₁ ⊆ V₂`, then `T` is `V₁`-closed.
-/
theorem IsVClosed.mono {V₁ V₂ T : Set E} (hT : IsVClosed V₂ T) (hV : V₁ ⊆ V₂) :
    IsVClosed V₁ T :=
  fun t ht v hv ↦ hT t ht v (hV hv)

/-- Every translate `a +ᵥ T` of a `V`-closed set `T` is `V`-closed. -/
theorem IsVClosed.vadd {V T : Set E} (hT : IsVClosed V T) (a : E) :
    IsVClosed V (a +ᵥ T) := by
  rintro _ ⟨t, ht, rfl⟩ v hv
  rcases hT t ht v hv with hplus | hminus
  · exact Or.inl ⟨t + v, hplus, by simp [add_assoc]⟩
  · exact Or.inr ⟨t - v, hminus, by simp [add_sub_assoc]⟩

/-- The `sUnion` of any family of `V`-closed sets is `V`-closed. -/
theorem isVClosed_sUnion {V : Set E} {𝒜 : Set (Set E)} (h𝒜 : ∀ T ∈ 𝒜, IsVClosed V T) :
    IsVClosed V (⋃₀ 𝒜) := by
  rintro t ⟨T, hT𝒜, htT⟩ v hv
  rcases h𝒜 T hT𝒜 t htT v hv with hplus | hminus
  · exact Or.inl ⟨T, hT𝒜, hplus⟩
  · exact Or.inr ⟨T, hT𝒜, hminus⟩

/-- The indexed union `⋃ i, T i` of `V`-closed sets is `V`-closed. -/
theorem isVClosed_iUnion {ι : Sort*} {V : Set E} {T : ι → Set E}
    (hT : ∀ i, IsVClosed V (T i)) : IsVClosed V (⋃ i, T i) := by
  rintro t ht v hv
  obtain ⟨i, hti⟩ := Set.mem_iUnion.mp ht
  rcases hT i t hti v hv with hplus | hminus
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hplus⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hminus⟩)

/-- Intersecting a `V`-closed set with an additive subgroup `H` containing `V` preserves
`V`-closedness. -/
theorem IsVClosed.inter_addSubgroup {V T : Set E} (hT : IsVClosed V T) {H : AddSubgroup E}
    (hV : V ⊆ (H : Set E)) : IsVClosed V (T ∩ (H : Set E)) := by
  rintro t ⟨htT, htH⟩ v hv
  have hvH : v ∈ H := hV hv
  rcases hT t htT v hv with hplus | hminus
  · exact Or.inl ⟨hplus, H.add_mem htH hvH⟩
  · exact Or.inr ⟨hminus, H.sub_mem htH hvH⟩

/-- The image `f '' T` of a `V`-closed set `T` under a linear map `f` is `(f '' V)`-closed. -/
theorem IsVClosed.linearMap_image {R F : Type*} [Semiring R] [AddCommGroup F]
    [Module R E] [Module R F] {V T : Set E} (hT : IsVClosed V T) (f : E →ₗ[R] F) :
    IsVClosed (f '' V) (f '' T) := by
  rintro _ ⟨t, ht, rfl⟩ _ ⟨v, hv, rfl⟩
  rcases hT t ht v hv with hplus | hminus
  · exact Or.inl ⟨t + v, hplus, map_add f t v⟩
  · exact Or.inr ⟨t - v, hminus, map_sub f t v⟩

/-- The preimage `f ⁻¹' T` of an `(f '' V)`-closed set `T` under a linear map `f` is
`V`-closed. -/
theorem IsVClosed.preimage_linearMap {R F : Type*} [Semiring R] [AddCommGroup F]
    [Module R E] [Module R F] {V : Set E} {T : Set F} (f : E →ₗ[R] F)
    (hT : IsVClosed (f '' V) T) : IsVClosed V (f ⁻¹' T) := by
  intro t ht v hv
  rcases hT (f t) ht (f v) ⟨v, hv, rfl⟩ with hplus | hminus
  · exact Or.inl (by simpa [Set.mem_preimage, map_add] using hplus)
  · exact Or.inr (by simpa [Set.mem_preimage, map_sub] using hminus)

end IsVClosed

section IsVClosedTopology

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- In a topological additive group, the closure of a `V`-closed set is `V`-closed. -/
theorem IsVClosed.closure {V T : Set E} (hT : IsVClosed V T) :
    IsVClosed V (_root_.closure T) := by
  intro t ht v hv
  by_contra hnot
  push Not at hnot
  obtain ⟨hnotPlus, hnotMinus⟩ := hnot
  have hUplus : IsOpen ((fun x : E ↦ x + v) ⁻¹' (_root_.closure T)ᶜ) :=
    isClosed_closure.isOpen_compl.preimage (continuous_id.add continuous_const)
  have hUminus : IsOpen ((fun x : E ↦ x - v) ⁻¹' (_root_.closure T)ᶜ) :=
    isClosed_closure.isOpen_compl.preimage (continuous_id.sub continuous_const)
  have htU : t ∈ ((fun x : E ↦ x + v) ⁻¹' (_root_.closure T)ᶜ) ∩
      ((fun x : E ↦ x - v) ⁻¹' (_root_.closure T)ᶜ) := ⟨hnotPlus, hnotMinus⟩
  obtain ⟨s, ⟨hsPlus, hsMinus⟩, hsT⟩ :=
    mem_closure_iff.mp ht _ (hUplus.inter hUminus) htU
  rcases hT s hsT v hv with hsP | hsM
  · exact hsPlus (subset_closure hsP)
  · exact hsMinus (subset_closure hsM)

end IsVClosedTopology

/-! ### Subset sums, center of gravity, and zonotope bridges -/

section SubsetSumsAndCenter

variable {E : Type*} [AddCommGroup E]

/-- The zero–one subset-sum set `Convex.subsetSums V id` of a finite set `V` is `V`-closed. -/
theorem isVClosed_subsetSums (V : Finset E) :
    IsVClosed (V : Set E) (Convex.subsetSums V id) := by
  classical
  intro t ht v hv
  obtain ⟨W, hWV, rfl⟩ := Convex.mem_subsetSums_iff.mp ht
  by_cases hvW : v ∈ W
  · refine Or.inr (Convex.mem_subsetSums_iff.mpr
      ⟨W.erase v, (Finset.erase_subset v W).trans hWV, ?_⟩)
    simp [Finset.sum_erase_eq_sub hvW]
  · refine Or.inl (Convex.mem_subsetSums_iff.mpr
      ⟨insert v W, Finset.insert_subset_iff.mpr ⟨hv, hWV⟩, ?_⟩)
    simp [Finset.sum_insert hvW, add_comm]

/-- Every translate `t +ᵥ Convex.subsetSums V id` of the subset-sum set of `V` is `V`-closed. -/
theorem isVClosed_vadd_subsetSums (V : Finset E) (t : E) :
    IsVClosed (V : Set E) (t +ᵥ Convex.subsetSums V id) :=
  (isVClosed_subsetSums V).vadd t

/-- The origin `0` belongs to `t +ᵥ Convex.subsetSums V id` if and only if `-t` is a subset sum
of `V`. -/
theorem zero_mem_vadd_subsetSums_iff {V : Finset E} {t : E} :
    (0 : E) ∈ t +ᵥ Convex.subsetSums V id ↔ -t ∈ Convex.subsetSums V id := by
  simp only [Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨x, hx, htx⟩
    rwa [← eq_neg_of_add_eq_zero_right htx]
  · intro h
    exact ⟨-t, h, add_neg_cancel t⟩

end SubsetSumsAndCenter

section GravityCenter

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **center of gravity** `g(V) = (1 / 2) • ∑ v ∈ V, v` of a finite vector set `V`. -/
noncomputable def gravityCenter (V : Finset E) : E :=
  (1 / 2 : ℝ) • ∑ v ∈ V, v

/-- Definitional unfolding of `gravityCenter`. -/
theorem gravityCenter_def (V : Finset E) :
    gravityCenter V = (1 / 2 : ℝ) • ∑ v ∈ V, v := by rfl

/-- Doubling the center of gravity recovers the full generator sum `∑ v ∈ V, v`. -/
@[simp]
theorem two_smul_gravityCenter (V : Finset E) :
    2 • gravityCenter V = ∑ v ∈ V, v := by
  rw [gravityCenter_def, two_smul, ← add_smul]
  norm_num

private lemma two_smul_gravityCenter_sub_mem_subsetSums_of_mem {V : Finset E} {x : E}
    (hx : x ∈ Convex.subsetSums V id) :
    2 • gravityCenter V - x ∈ Convex.subsetSums V id := by
  classical
  obtain ⟨W, hWV, rfl⟩ := Convex.mem_subsetSums_iff.mp hx
  refine Convex.mem_subsetSums_iff.mpr ⟨V \ W, Finset.sdiff_subset, ?_⟩
  have hsum : (∑ v ∈ W, v) + (∑ v ∈ V \ W, v) = ∑ v ∈ V, v := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hWV]
  rw [two_smul_gravityCenter]
  exact eq_sub_of_add_eq' hsum

/-- Central symmetry of `Convex.subsetSums V id` about `gravityCenter V`:
`2 • gravityCenter V - x ∈ Convex.subsetSums V id ↔ x ∈ Convex.subsetSums V id`. -/
theorem two_smul_gravityCenter_sub_mem_subsetSums_iff {V : Finset E} {x : E} :
    2 • gravityCenter V - x ∈ Convex.subsetSums V id ↔ x ∈ Convex.subsetSums V id :=
  ⟨fun h ↦ sub_sub_cancel (2 • gravityCenter V) x ▸
      two_smul_gravityCenter_sub_mem_subsetSums_of_mem h,
    two_smul_gravityCenter_sub_mem_subsetSums_of_mem⟩

/-- Central symmetry of `Convex.zonotope V id` about `gravityCenter V`:
`2 • gravityCenter V - x ∈ Convex.zonotope V id ↔ x ∈ Convex.zonotope V id`. -/
theorem two_smul_gravityCenter_sub_mem_zonotope_iff {V : Finset E} {x : E} :
    2 • gravityCenter V - x ∈ Convex.zonotope V id ↔ x ∈ Convex.zonotope V id := by
  rw [two_smul_gravityCenter]
  exact Convex.sub_mem_zonotope_iff

private lemma sum_half_smul_add_gravityCenter {V : Finset E} {ε : E → ℝ}
    (hε : ∀ v ∈ V, ε v = 1 ∨ ε v = -1) :
    (1 / 2 : ℝ) • ∑ v ∈ V, ε v • v + gravityCenter V =
      ∑ v ∈ V.filter (fun v ↦ ε v = 1), v := by
  classical
  have hsum : (∑ v ∈ V, ε v • v) + ∑ v ∈ V, v =
      (2 : ℝ) • ∑ v ∈ V.filter (fun v ↦ ε v = 1), v := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rcases hε v hv with h1 | hm1
    · rw [h1, one_smul, two_smul]
      simp
    · rw [hm1, neg_one_smul, neg_add_cancel]
      simp [show (-1 : ℝ) ≠ 1 by norm_num]
  calc
    (1 / 2 : ℝ) • ∑ v ∈ V, ε v • v + gravityCenter V
        = (1 / 2 : ℝ) • ((∑ v ∈ V, ε v • v) + ∑ v ∈ V, v) := by
            rw [gravityCenter_def, smul_add]
    _ = (1 / 2 : ℝ) • ((2 : ℝ) • ∑ v ∈ V.filter (fun v ↦ ε v = 1), v) := by rw [hsum]
    _ = ∑ v ∈ V.filter (fun v ↦ ε v = 1), v := by
          rw [smul_smul]; norm_num

/-- Signed-sum characterization of the centered subset-sum set
`(-gravityCenter V) +ᵥ subsetSums V id`: its elements are exactly `(1 / 2) • ∑ v ∈ V, ε v • v`
for `ε : E → ℝ` taking values in `{1, -1}` on `V`. -/
theorem mem_neg_gravityCenter_vadd_subsetSums_iff {V : Finset E} {y : E} :
    y ∈ (-gravityCenter V) +ᵥ Convex.subsetSums V id ↔
      ∃ ε : E → ℝ, (∀ v ∈ V, ε v = 1 ∨ ε v = -1) ∧ (1 / 2 : ℝ) • ∑ v ∈ V, ε v • v = y := by
  classical
  rw [Set.mem_vadd_set]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨W, hWV, rfl⟩ := Convex.mem_subsetSums_iff.mp hx
    let ε : E → ℝ := fun v ↦ if v ∈ W then 1 else -1
    have hε : ∀ v ∈ V, ε v = 1 ∨ ε v = -1 := fun v _ ↦ by
      dsimp only [ε]; split_ifs <;> simp
    refine ⟨ε, hε, ?_⟩
    have hfilt : V.filter (fun v ↦ ε v = 1) = W := by
      ext v
      simp only [Finset.mem_filter, ε]
      constructor
      · rintro ⟨_, hv⟩; split_ifs at hv <;> [assumption; norm_num at hv]
      · intro hvW; exact ⟨hWV hvW, by simp [hvW]⟩
    have h := sum_half_smul_add_gravityCenter hε
    rw [hfilt] at h
    rw [eq_sub_of_add_eq h, sub_eq_neg_add, vadd_eq_add]
    rfl
  · rintro ⟨ε, hε, rfl⟩
    refine ⟨∑ v ∈ V.filter (fun v ↦ ε v = 1), v,
      Convex.mem_subsetSums_iff.mpr ⟨_, Finset.filter_subset _ _, rfl⟩, ?_⟩
    rw [← sum_half_smul_add_gravityCenter hε, vadd_eq_add]
    abel

/-- The center of gravity `gravityCenter V` belongs to `Convex.subsetSums V id` if and only if
there exist signs `ε : E → ℝ` in `{1, -1}` on `V` such that `∑ v ∈ V, ε v • v = 0`. -/
theorem gravityCenter_mem_subsetSums_iff {V : Finset E} :
    gravityCenter V ∈ Convex.subsetSums V id ↔
      ∃ ε : E → ℝ, (∀ v ∈ V, ε v = 1 ∨ ε v = -1) ∧ ∑ v ∈ V, ε v • v = 0 := by
  have hneg : gravityCenter V ∈ Convex.subsetSums V id ↔
      (0 : E) ∈ (-gravityCenter V) +ᵥ Convex.subsetSums V id := by
    rw [zero_mem_vadd_subsetSums_iff, neg_neg]
  rw [hneg, mem_neg_gravityCenter_vadd_subsetSums_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h2 := congrArg ((2 : ℝ) • ·) h
    rw [smul_smul] at h2
    simpa using h2
  · intro h
    rw [h, smul_zero]

/-- The convex hull of the zero–one subset sums `Convex.subsetSums V id` equals the zonotope
`Convex.zonotope V id`. -/
theorem convexHull_subsetSums_eq_zonotope (V : Finset E) :
    convexHull ℝ (Convex.subsetSums V id) = Convex.zonotope V id :=
  (Convex.zonotope_eq_convexHull_subsetSums V id).symm

end GravityCenter

/-! ### Balancing game `G(V, K)` definitions -/

section Game

variable {E : Type*}

/-- A strategy for **Pusher** in the balancing game over `V`: given the finite move history,
either halt (`none`) or offer a vector `v ∈ V` (`some v`). -/
abbrev PusherStrategy (V : Set E) := List (V × Bool) → Option V

/-- A strategy for **Chooser** in the balancing game over `V`: given the move history and
Pusher's offered vector `v ∈ V`, choose `+1` (`true`) or `-1` (`false`). -/
abbrev ChooserStrategy (V : Set E) := List (V × Bool) → V → Bool

end Game

section GameState

variable {E : Type*} [AddCommGroup E]

/-- State `(z, hist)` of the balancing game starting from position `x` and history `hist₀` after
`k` rounds under strategies `P` and `C`. -/
def gameStateFrom {V : Set E} (P : PusherStrategy V) (C : ChooserStrategy V)
    (x : E) (hist₀ : List (V × Bool)) : ℕ → Option (E × List (V × Bool))
  | 0 => some (x, hist₀)
  | k + 1 =>
    match gameStateFrom P C x hist₀ k with
    | none => none
    | some (z, hist) =>
      match P hist with
      | none => none
      | some v =>
        let b := C hist v
        some (z + (if b then (1 : ℤ) else -1) • v.1, hist ++ [(v, b)])

/-- Evaluation of `gameStateFrom` at round `0`. -/
@[simp]
theorem gameStateFrom_zero {V : Set E} (P : PusherStrategy V) (C : ChooserStrategy V)
    (x : E) (hist₀ : List (V × Bool)) :
    gameStateFrom P C x hist₀ 0 = some (x, hist₀) := by rfl

/-- Step recurrence for `gameStateFrom` at round `k + 1`. -/
theorem gameStateFrom_succ {V : Set E} (P : PusherStrategy V) (C : ChooserStrategy V)
    (x : E) (hist₀ : List (V × Bool)) (k : ℕ) :
    gameStateFrom P C x hist₀ (k + 1) =
      match gameStateFrom P C x hist₀ k with
      | none => none
      | some (z, hist) =>
        match P hist with
        | none => none
        | some v =>
          let b := C hist v
          some (z + (if b then (1 : ℤ) else -1) • v.1, hist ++ [(v, b)]) := by rfl

/-- State `(z, hist)` of the balancing game `G(V, K)` after `k` rounds under strategies `P` and
`C`, starting from `some (0, [])` and transitioning by `z + (if b then 1 else -1) • v.1` when
`P hist = some v` (or `none` if `P` halts). -/
def gameState {V : Set E} (P : PusherStrategy V) (C : ChooserStrategy V) (k : ℕ) :
    Option (E × List (V × Bool)) :=
  gameStateFrom P C 0 [] k

/-- Definitional unfolding of `gameState`. -/
theorem gameState_def {V : Set E} (P : PusherStrategy V) (C : ChooserStrategy V) (k : ℕ) :
    gameState P C k = gameStateFrom P C 0 [] k := by rfl

/-- At round `0`, `gameState P C 0` is `some (0, [])`. -/
@[simp]
theorem gameState_zero {V : Set E} (P : PusherStrategy V) (C : ChooserStrategy V) :
    gameState P C 0 = some (0, []) := by rfl

/-- Step recurrence for `gameState` at round `k + 1`. -/
theorem gameState_succ {V : Set E} (P : PusherStrategy V) (C : ChooserStrategy V) (k : ℕ) :
    gameState P C (k + 1) =
      match gameState P C k with
      | none => none
      | some (z, hist) =>
        match P hist with
        | none => none
        | some v =>
          let b := C hist v
          some (z + (if b then (1 : ℤ) else -1) • v.1, hist ++ [(v, b)]) := by rfl

/-- `PusherWins V K P` means that against every Chooser strategy `C`, the game reaches a valid
state `(z, hist)` outside `K`. -/
def PusherWins (V K : Set E) (P : PusherStrategy V) : Prop :=
  ∀ C : ChooserStrategy V, ∃ k z hist, gameState P C k = some (z, hist) ∧ z ∉ K

/-- Definitional unfolding of `PusherWins`. -/
theorem pusherWins_def (V K : Set E) (P : PusherStrategy V) :
    PusherWins V K P =
      (∀ C : ChooserStrategy V, ∃ k z hist, gameState P C k = some (z, hist) ∧ z ∉ K) := by
  rfl

/-- Characterization of `PusherWins`. -/
@[simp, grind =]
theorem pusherWins_iff {V K : Set E} {P : PusherStrategy V} :
    PusherWins V K P ↔
      ∀ C : ChooserStrategy V, ∃ k z hist, gameState P C k = some (z, hist) ∧ z ∉ K := Iff.rfl

/-- `ChooserWins V K C` means that against every Pusher strategy `P`, every reachable state
`(z, hist)` satisfies `z ∈ K`. -/
def ChooserWins (V K : Set E) (C : ChooserStrategy V) : Prop :=
  ∀ P : PusherStrategy V, ∀ k z hist, gameState P C k = some (z, hist) → z ∈ K

/-- Definitional unfolding of `ChooserWins`. -/
theorem chooserWins_def (V K : Set E) (C : ChooserStrategy V) :
    ChooserWins V K C =
      (∀ P : PusherStrategy V, ∀ k z hist, gameState P C k = some (z, hist) → z ∈ K) := by rfl

/-- Characterization of `ChooserWins`. -/
@[simp, grind =]
theorem chooserWins_iff {V K : Set E} {C : ChooserStrategy V} :
    ChooserWins V K C ↔
      ∀ P : PusherStrategy V, ∀ k z hist, gameState P C k = some (z, hist) → z ∈ K := Iff.rfl

end GameState

/-! ### Non-parallel generator sets -/

section NonParallel

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A set `V` of vectors in a real vector space satisfies the **non-parallel condition** if `V` is
finite and any two distinct vectors `u, v ∈ V` are linearly independent over `ℝ`. -/
def IsNonParallel (V : Set E) : Prop :=
  V.Finite ∧ ∀ u ∈ V, ∀ v ∈ V, u ≠ v → LinearIndependent ℝ ![u, v]

/-- Definitional unfolding of `IsNonParallel`. -/
theorem isNonParallel_def (V : Set E) :
    IsNonParallel V = (V.Finite ∧ ∀ u ∈ V, ∀ v ∈ V, u ≠ v → LinearIndependent ℝ ![u, v]) := by
  rfl

/-- Characterization of `IsNonParallel`. -/
@[simp, grind =]
theorem isNonParallel_iff {V : Set E} :
    IsNonParallel V ↔ V.Finite ∧ ∀ u ∈ V, ∀ v ∈ V, u ≠ v → LinearIndependent ℝ ![u, v] :=
  Iff.rfl

/-- Any element of a non-parallel set of cardinality strictly greater than `1` is nonzero. -/
theorem IsNonParallel.ne_zero_of_one_lt_ncard {V : Set E} (hV : IsNonParallel V)
    (hcard : 1 < V.ncard) {v : E} (hv : v ∈ V) : v ≠ 0 := by
  intro hv0
  subst hv0
  have hex : ∃ u ∈ V, u ≠ (0 : E) := by
    by_contra hall
    push Not at hall
    have hsub : V ⊆ ({0} : Set E) := fun u hu ↦ Set.mem_singleton_iff.mpr (hall u hu)
    have hle : V.ncard ≤ ({0} : Set E).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton 0)
    rw [Set.ncard_singleton] at hle
    omega
  obtain ⟨u, hu, hu0⟩ := hex
  have hli : LinearIndependent ℝ ![u, (0 : E)] := hV.2 u hu 0 hv hu0
  exact hli.ne_zero (1 : Fin 2) rfl

/-- Non-parallelism is preserved under linear equivalences. -/
theorem IsNonParallel.image_linearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    {V : Set E} (hV : IsNonParallel V) (e : E ≃ₗ[ℝ] F) : IsNonParallel (e '' V) := by
  refine ⟨hV.1.image e, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
  have huv' : u ≠ v := fun h ↦ huv (congrArg e h)
  have hli : LinearIndependent ℝ (e ∘ ![u, v]) :=
    (e.toLinearMap.linearIndependent_iff_of_injOn
      e.injective.injOn).mpr (hV.2 u hu v hv huv')
  have hfun : e ∘ ![u, v] = ![e u, e v] := by
    ext i; fin_cases i <;> rfl
  rwa [hfun] at hli

/-- Non-parallelism is preserved when each vector in `V` is multiplied by a nonzero scalar. -/
theorem IsNonParallel.image_smul {V : Set E} (hV : IsNonParallel V) {c : E → ℝ}
    (hc : ∀ v ∈ V, c v ≠ 0) : IsNonParallel ((fun v ↦ c v • v) '' V) := by
  refine ⟨hV.1.image _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
  have huv' : u ≠ v := fun h ↦ huv (by rw [h])
  have hli := hV.2 u hu v hv huv'
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg i
  have hg' : ∑ j : Fin 2, (g j * c (![u, v] j)) • ![u, v] j = 0 := by
    convert hg using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    fin_cases j <;> simp [mul_smul]
  have hzero := hli (fun j ↦ g j * c (![u, v] j)) hg' i
  rcases mul_eq_zero.mp hzero with hgi | hci
  · exact hgi
  · fin_cases i
    · exact absurd hci (hc u hu)
    · exact absurd hci (hc v hv)

/-- Non-parallelism is preserved under arbitrary sign flips `v ↦ ε v • v` with `ε v ∈ {1, -1}`. -/
theorem IsNonParallel.signFlip {V : Set E} (hV : IsNonParallel V) {ε : E → ℝ}
    (hε : ∀ v ∈ V, ε v = 1 ∨ ε v = -1) : IsNonParallel ((fun v ↦ ε v • v) '' V) :=
  hV.image_smul fun v hv ↦ by rcases hε v hv with h | h <;> rw [h] <;> norm_num

/-- Non-parallelism is preserved under negation `V ↦ -V`. -/
theorem IsNonParallel.neg {V : Set E} (hV : IsNonParallel V) : IsNonParallel (-V) := by
  have himg : (fun v : E ↦ (-1 : ℝ) • v) '' V = -V := by
    ext x; simp [Set.mem_neg]
  rw [← himg]
  exact hV.signFlip fun _ _ ↦ Or.inr rfl

/-- Non-parallelism is downward closed with respect to subset inclusion. -/
theorem IsNonParallel.mono {V W : Set E} (hV : IsNonParallel V) (hWV : W ⊆ V) :
    IsNonParallel W :=
  ⟨hV.1.subset hWV, fun u hu v hv huv ↦ hV.2 u (hWV hu) v (hWV hv) huv⟩

/-- The image `f '' s` of a finite set `s` under a map `f` taking distinct indices to linearly
independent pairs is non-parallel. -/
theorem isNonParallel_image_of_linearIndependent_pair {ι : Type*} {s : Set ι} {f : ι → E}
    (hs : s.Finite) (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → LinearIndependent ℝ ![f i, f j]) :
    IsNonParallel (f '' s) := by
  refine ⟨hs.image f, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
  exact hpair i hi j hj (fun h ↦ hij (congrArg f h))

end NonParallel

end Papers.arxiv_2512_03273
