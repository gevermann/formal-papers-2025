module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seomgeun Shim, "Impartial Avoidance Games
   on Convex Geometries", arXiv:2512.06267, https://arxiv.org/abs/2512.06267v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.AvoidanceGame
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Preliminaries and Structure Theory for Convex-Geometry Avoidance Games

Formalizes Sections 2 and 3 of Seomgeun Shim, *"Impartial Avoidance Games on Convex Geometries"*
(`arXiv:2512.06267`), reusing `Set.avoidanceDigraph`, `Set.avoidanceNim`,
`Set.IsAccessibleConvexGeometry`, `Nat.mex`, and `Finset.mex`.
-/

public section

namespace Papers.arxiv_2512_06267

open Set

section Preliminaries
variable {α : Type*}
/-- Parity of `X : Set α`: `|X| mod 2`. -/
noncomputable def pty (X : Set α) : ℕ := X.ncard % 2
/-- Definitional equality for `pty`. -/
theorem pty_def (X : Set α) : pty X = X.ncard % 2 := by rfl
/-- `pty X` is strictly less than `2`. -/
theorem pty_lt_two (X : Set α) : pty X < 2 := Nat.mod_lt _ (by decide)
/-- Every parity value `pty X` is `0` or `1`. -/
theorem pty_eq_zero_or_one (X : Set α) : pty X = 0 ∨ pty X = 1 := by have := pty_lt_two X; omega
/-- Parity of `∅` is `0`. -/
@[simp, grind =] theorem pty_empty : pty (∅ : Set α) = 0 := by simp [pty_def]
/-- Inserting a fresh element into a finite set flips `pty`. -/
theorem pty_insert_of_notMem {X : Set α} (hX : X.Finite) {x : α} (hx : x ∉ X) :
    pty (insert x X) = 1 - pty X := by
  rw [pty_def, pty_def, Set.ncard_insert_of_notMem hx hX]; omega
/-- Removing a member from a finite set flips `pty`. -/
theorem pty_sdiff_singleton {X : Set α} (hX : X.Finite) {x : α} (hx : x ∈ X) :
    pty (X \ {x}) = 1 - pty X := by
  rw [pty_def, pty_def, Set.ncard_sdiff_singleton_of_mem hx]
  have := (Set.ncard_pos hX).mpr ⟨x, hx⟩; omega
/-- **Example 1.** Minimum excludants of `{0, 1, 4, 5}` and `{1, 2, 3}`. -/
theorem mex_example_one : ({0, 1, 4, 5} : Finset ℕ).mex = 2 ∧ ({1, 2, 3} : Finset ℕ).mex = 0 :=
  ⟨by decide, by decide⟩
/-- **Theorem 2 (Sprague–Grundy).** Equivalence to `nim (avoidanceNim C W)`. -/
theorem avoidance_sprague_grundy [Finite α] (C : Set (Set α)) (W : Set α) :
    ((Set.avoidanceDigraph C W).toPGame (Set.wellFounded_flip_avoidanceDigraph C W) ∅).Equiv
      (SetTheory.PGame.nim (Set.avoidanceNim C W : Ordinal)) :=
  Set.avoidanceDigraph_toPGame_equiv_nim C W
/-- **Bouton's XOR law.** Nim-number of the disjunctive sum of two avoidance games. -/
theorem avoidance_bouton_xor {β : Type*} [Finite α] [Finite β]
    (C₁ : Set (Set α)) (W₁ : Set α) (C₂ : Set (Set β)) (W₂ : Set β) :
    ((Set.avoidanceDigraph C₁ W₁).cartSum (Set.avoidanceDigraph C₂ W₂)).grundy
        (Digraph.cartSum_wellFounded_flip (Set.wellFounded_flip_avoidanceDigraph C₁ W₁)
          (Set.wellFounded_flip_avoidanceDigraph C₂ W₂))
        ((Set.isOutLocallyFinite_avoidanceDigraph C₁ W₁).cartSum
          (Set.isOutLocallyFinite_avoidanceDigraph C₂ W₂)) (∅, ∅) =
      Set.avoidanceNim C₁ W₁ ^^^ Set.avoidanceNim C₂ W₂ := Set.avoidanceNim_cartSum C₁ W₁ C₂ W₂
end Preliminaries

section Example6
/-- First convex geometry in Example 6 (`{{2,3,4}, {1,2,3,4}}` on `Fin 4`). -/
def example6FamilyA : Set (Set (Fin 4)) := Set.fin4NoEmptyConvexGeometry
/-- Definitional equality for `example6FamilyA`. -/
theorem example6FamilyA_def :
    example6FamilyA = {{1, 2, 3}, Set.univ} := Set.fin4NoEmptyConvexGeometry_def
/-- `example6FamilyA` is an accessible convex geometry. -/
theorem isAccessibleConvexGeometry_example6FamilyA :
    Set.IsAccessibleConvexGeometry example6FamilyA :=
  Set.isAccessibleConvexGeometry_fin4NoEmptyConvexGeometry
/-- Second convex geometry in Example 6 (`{{2,3}, {2,3,4}, {1,2,3}, {1,2,3,4}}` on `Fin 4`). -/
def example6FamilyB : Set (Set (Fin 4)) := {{1, 2}, {1, 2, 3}, {0, 1, 2}, Set.univ}
/-- Definitional equality for `example6FamilyB`. -/
theorem example6FamilyB_def :
    example6FamilyB = {{1, 2}, {1, 2, 3}, {0, 1, 2}, Set.univ} := by rfl
/-- Membership characterization for `example6FamilyB`. -/
@[simp, grind =] theorem mem_example6FamilyB_iff {S : Set (Fin 4)} :
    S ∈ example6FamilyB ↔ S = {1, 2} ∨ S = {1, 2, 3} ∨ S = {0, 1, 2} ∨ S = Set.univ := by rfl
/-- `example6FamilyB` is an accessible convex geometry. -/
theorem isAccessibleConvexGeometry_example6FamilyB :
    Set.IsAccessibleConvexGeometry example6FamilyB := by
  refine Set.isAccessibleConvexGeometry_of_finite (Or.inr (Or.inr (Or.inr rfl)))
    (fun S T hS hT ↦ ?_) (fun K hK hKne ↦ ?_)
  · rcases hS with rfl | rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl | rfl <;> first
      | exact Or.inl (ext (by decide)) | exact Or.inr (Or.inl (ext (by decide)))
      | exact Or.inr (Or.inr (Or.inl (ext (by decide))))
      | exact Or.inr (Or.inr (Or.inr (ext (by decide))))
  · rcases hK with rfl | rfl | rfl | rfl
    exacts [⟨3, by decide, Or.inr (Or.inl (ext (by decide)))⟩,
      ⟨0, by decide, Or.inr (Or.inr (Or.inr (ext (by decide))))⟩,
      ⟨3, by decide, Or.inr (Or.inr (Or.inr (ext (by decide))))⟩, absurd rfl hKne]
end Example6

section RealConvexTrace
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- **Example 7.** Trace of Euclidean convexity on `S : Set E`. -/
def realConvexTrace (S : Set E) : Set (Set ↥S) :=
  {K : Set ↥S | convexHull ℝ (Subtype.val '' K) ∩ S ⊆ Subtype.val '' K}
/-- Definitional equality for `realConvexTrace`. -/
theorem realConvexTrace_def (S : Set E) : realConvexTrace S =
    {K : Set ↥S | convexHull ℝ (Subtype.val '' K) ∩ S ⊆ Subtype.val '' K} := by rfl
/-- Membership characterization for `realConvexTrace`. -/
@[simp, grind =] theorem mem_realConvexTrace_iff {S : Set E} {K : Set ↥S} :
    K ∈ realConvexTrace S ↔ convexHull ℝ (Subtype.val '' K) ∩ S ⊆ Subtype.val '' K := by rfl
/-- `∅` belongs to `realConvexTrace S`. -/
theorem empty_mem_realConvexTrace (S : Set E) : ∅ ∈ realConvexTrace S := by simp
/-- `Set.univ` belongs to `realConvexTrace S`. -/
theorem univ_mem_realConvexTrace (S : Set E) : Set.univ ∈ realConvexTrace S := by
  rw [mem_realConvexTrace_iff, Subtype.coe_image_univ]; exact inter_subset_right
/-- `realConvexTrace S` is closed under arbitrary intersections. -/
theorem sInter_mem_realConvexTrace {S : Set E} {D : Set (Set ↥S)} (hD : D ⊆ realConvexTrace S) :
    ⋂₀ D ∈ realConvexTrace S := fun y ⟨hy, hyS⟩ ↦ ⟨⟨y, hyS⟩, fun K hKD ↦ by
  rcases hD hKD ⟨convexHull_mono (image_mono (sInter_subset_of_mem hKD)) hy, hyS⟩ with ⟨x, h, e⟩
  exact (Subtype.ext e : x = ⟨y, hyS⟩) ▸ h, rfl⟩
/-- In `realConvexTrace S`, `Set.convexityHull` equals the trace of `convexHull ℝ`. -/
theorem convexityHull_realConvexTrace (S : Set E) (P : Set ↥S) :
    Set.convexityHull (realConvexTrace S) P =
      {x : ↥S | x.1 ∈ convexHull ℝ (Subtype.val '' P)} := by
  have hH : {x : ↥S | x.1 ∈ convexHull ℝ (Subtype.val '' P)} ∈ realConvexTrace S := by
    intro _ ⟨hy, hyS⟩; refine ⟨⟨_, hyS⟩, convexHull_min ?_ (convex_convexHull ℝ _) hy, rfl⟩
    rintro _ ⟨_, hx, rfl⟩; exact hx
  refine Subset.antisymm (Set.convexityHull_min (fun x hx ↦ subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
    hH) fun x hx ↦ Set.mem_convexityHull_iff.mpr fun T hT hPT ↦ ?_
  rcases hT ⟨convexHull_mono (image_mono hPT) hx, x.2⟩ with ⟨y, hyT', hyx⟩
  exact (Subtype.ext hyx : y = x) ▸ hyT'
end RealConvexTrace

section Example8
/-- The ground set `{1, 2, 3} : Set ℝ` in Example 8. -/
def example8Set : Set ℝ := {1, 2, 3}
/-- Definitional equality for `example8Set`. -/
theorem example8Set_def : example8Set = {1, 2, 3} := by rfl
/-- Finiteness instance for `↥example8Set`. -/
scoped instance instFiniteExample8Set : Finite ↥example8Set :=
  ((Set.finite_singleton (3 : ℝ)).insert 2 |>.insert 1).to_subtype
/-- Proof that `2 ∈ example8Set`. -/
theorem two_mem_example8Set : (2 : ℝ) ∈ example8Set := by rw [example8Set_def]; simp
private noncomputable def e8_1 : ↥example8Set := ⟨1, by rw [example8Set_def]; simp⟩
private noncomputable def e8_2 : ↥example8Set := ⟨2, two_mem_example8Set⟩
private noncomputable def e8_3 : ↥example8Set := ⟨3, by rw [example8Set_def]; simp⟩
private lemma e8_cases (x : ↥example8Set) : x = e8_1 ∨ x = e8_2 ∨ x = e8_3 := by
  rcases (example8Set_def ▸ x.2 : x.1 ∈ ({1, 2, 3} : Set ℝ)) with h | h | h <;>
    simp_all [Subtype.ext_iff, e8_1, e8_2, e8_3]
private lemma e8_hull2 : (2 : ℝ) ∈ convexHull ℝ ({1, 3} : Set ℝ) :=
  segment_subset_convexHull (s := ({1, 3} : Set ℝ)) (x := 1) (y := 3) (by simp) (by simp)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private lemma mem_realConvexTrace_e8_iff {K : Set ↥example8Set} :
    K ∈ realConvexTrace example8Set ↔ ¬ (e8_1 ∈ K ∧ e8_2 ∉ K ∧ e8_3 ∈ K) := by
  refine ⟨fun hK ⟨h1, h2, h3⟩ ↦ ?_, fun h y ⟨hy, hyS⟩ ↦ by_contra fun hn ↦ ?_⟩
  · have hs : ({1, 3} : Set ℝ) ⊆ Subtype.val '' K := fun _ hz ↦
      hz.elim (· ▸ ⟨e8_1, h1, rfl⟩) (· ▸ ⟨e8_3, h3, rfl⟩)
    rcases hK ⟨convexHull_mono hs e8_hull2, two_mem_example8Set⟩ with ⟨_, k, e⟩
    exact h2 ((Subtype.ext e : _ = e8_2) ▸ k)
  · have sep : ∀ {S : Set ℝ}, Convex ℝ S → y ∉ S → (e8_1 ∈ K → (1 : ℝ) ∈ S) →
        (e8_2 ∈ K → (2 : ℝ) ∈ S) → (e8_3 ∈ K → (3 : ℝ) ∈ S) → False := by
      intro S hc hys f1 f2 f3; refine hys (convexHull_min ?_ hc hy)
      rintro _ ⟨x, hx, rfl⟩; rcases e8_cases x with rfl | rfl | rfl; exacts [f1 hx, f2 hx, f3 hx]
    have ha : ∀ a ∈ K, a.1 ≠ y := fun a ha e ↦ hn ⟨a, ha, e⟩
    rcases (example8Set_def ▸ hyS : y ∈ ({1, 2, 3} : Set ℝ)) with rfl | rfl | rfl
    · exact sep (convex_Ici 2) (by norm_num) (absurd rfl ∘ ha _) (by norm_num) (by norm_num)
    · rcases (by tauto : e8_1 ∉ K ∨ e8_3 ∉ K) with h1 | h3
      · exact sep (convex_Ici 3) (by norm_num) (absurd · h1) (absurd rfl ∘ ha _) (by norm_num)
      · exact sep (convex_Iic 1) (by norm_num) (by norm_num) (absurd rfl ∘ ha _) (absurd · h3)
    · exact sep (convex_Iic 2) (by norm_num) (by norm_num) (by norm_num) (absurd rfl ∘ ha _)
/-- `realConvexTrace example8Set` is an accessible convex geometry. -/
theorem isAccessibleConvexGeometry_realConvexTrace_example8Set :
    Set.IsAccessibleConvexGeometry (realConvexTrace example8Set) := by
  refine Set.isAccessibleConvexGeometry_of_finite (univ_mem_realConvexTrace _)
    (fun _ _ hS hT ↦ by rw [← sInter_pair]; exact sInter_mem_realConvexTrace (pair_subset hS hT))
    fun K _ hKne ↦ ?_
  by_cases h2 : e8_2 ∈ K
  · obtain ⟨a, _, ha⟩ := Set.sdiff_nonempty.mpr fun hs ↦ hKne (Subset.antisymm (subset_univ _) hs)
    exact ⟨a, ha, mem_realConvexTrace_e8_iff.mpr fun ⟨_, h2', _⟩ ↦ h2' (Or.inr h2)⟩
  · exact ⟨e8_2, h2, mem_realConvexTrace_e8_iff.mpr fun ⟨_, h2', _⟩ ↦ h2' (Or.inl rfl)⟩
private lemma e8_hull_sub_iff (P : Set ↥example8Set) :
    ({⟨2, two_mem_example8Set⟩} : Set ↥example8Set) ⊆ Set.convexityHull
      (realConvexTrace example8Set) P ↔ e8_2 ∈ P ∨ (e8_1 ∈ P ∧ e8_3 ∈ P) := by
  rw [convexityHull_realConvexTrace, singleton_subset_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun h ↦ h.elim (subset_convexHull ℝ _ ⟨e8_2, ·, rfl⟩)
    fun ⟨h1, h3⟩ ↦ convexHull_mono (fun _ hy ↦ by rcases hy with rfl | rfl; exacts
      [⟨e8_1, h1, rfl⟩, ⟨e8_3, h3, rfl⟩]) e8_hull2⟩
  rcases (mem_realConvexTrace_e8_iff.mpr fun ⟨h1, _, h3⟩ ↦ hnot (Or.inr ⟨h1, h3⟩))
    ⟨h, two_mem_example8Set⟩ with ⟨_, hxP, hx2⟩
  exact hnot (Or.inl ((Subtype.ext hx2 : _ = e8_2) ▸ hxP))
/-- **Example 8 (Nim-number).** Game on `{1, 2, 3} ⊂ ℝ` with `W = {2}` has Nim-number `1`. -/
theorem avoidanceNim_example8 :
    Set.avoidanceNim (realConvexTrace example8Set) {⟨2, two_mem_example8Set⟩} = 1 := by
  let C := realConvexTrace example8Set; let W : Set ↥example8Set := {⟨2, two_mem_example8Set⟩}
  have hsink : ∀ {R}, R = {e8_1} ∨ R = {e8_3} → (Set.avoidanceDigraph C W).IsSink R := by
    rintro R hR Q hQ; rcases Set.avoidanceDigraph_adj.mp hQ with ⟨_, hQng, x, _, rfl⟩
    apply hQng; rw [e8_hull_sub_iff]
    rcases hR with rfl | rfl <;> rcases e8_cases x with rfl | rfl | rfl <;> simp_all
  rw [Set.avoidanceNim_def, Digraph.grundy_eq_iff]; refine ⟨fun Q hQ ↦ ?_, fun k hk ↦ ?_⟩
  · rcases Set.avoidanceDigraph_adj.mp hQ with ⟨_, hQng, x, _, rfl⟩
    rw [e8_hull_sub_iff] at hQng; rcases e8_cases x with rfl | rfl | rfl
    · rw [insert_empty_eq, Digraph.grundy_eq_zero_of_isSink (hsink (Or.inl rfl))]; omega
    · exact absurd (Or.inl (mem_insert _ _)) hQng
    · rw [insert_empty_eq, Digraph.grundy_eq_zero_of_isSink (hsink (Or.inr rfl))]; omega
  · obtain rfl : k = 0 := by omega
    refine ⟨{e8_1}, ?_, Digraph.grundy_eq_zero_of_isSink (hsink (Or.inl rfl))⟩
    rw [← insert_empty_eq e8_1]; refine Set.avoidanceDigraph_adj_of_insert ?_ ?_ (by simp) <;>
      (rw [e8_hull_sub_iff]; norm_num [e8_1, e8_2, e8_3])
/-- **Example 8 (Winning position).** `∅` is an N-position in `{1, 2, 3} ⊂ ℝ` with `W = {2}`. -/
theorem isNPosition_example8 :
    (Set.avoidanceDigraph (realConvexTrace example8Set) {⟨2, two_mem_example8Set⟩}).IsNPosition
      (Set.wellFounded_flip_avoidanceDigraph _ _) ∅ := by
  rw [← Digraph.grundy_pos_iff_isNPosition (hfin := Set.isOutLocallyFinite_avoidanceDigraph _ _),
    ← Set.avoidanceNim_def, avoidanceNim_example8]; omega
end Example8

/-! ### Section 3: Structure Theory -/

section StructureTheory
variable {α : Type*}
/-- `P` is *generating* for `(C, W)` if `W ⊆ Set.convexityHull C P`. -/
def IsGenerating (C : Set (Set α)) (W P : Set α) : Prop := W ⊆ Set.convexityHull C P
/-- Definitional equality for `IsGenerating`. -/
theorem isGenerating_def (C : Set (Set α)) (W P : Set α) :
    IsGenerating C W P = (W ⊆ Set.convexityHull C P) := by rfl
/-- Logical characterization of `IsGenerating`. -/
@[simp, grind =] theorem isGenerating_iff {C : Set (Set α)} {W P : Set α} :
    IsGenerating C W P ↔ W ⊆ Set.convexityHull C P := by rfl
/-- `P` is *non-generating* if `¬ IsGenerating C W P`. -/
def IsNonGenerating (C : Set (Set α)) (W P : Set α) : Prop := ¬ IsGenerating C W P
/-- Definitional equality for `IsNonGenerating`. -/
theorem isNonGenerating_def (C : Set (Set α)) (W P : Set α) :
    IsNonGenerating C W P = (¬ IsGenerating C W P) := by rfl
/-- Logical characterization of `IsNonGenerating`. -/
@[simp, grind =] theorem isNonGenerating_iff {C : Set (Set α)} {W P : Set α} :
    IsNonGenerating C W P ↔ ¬ W ⊆ Set.convexityHull C P := by rfl
/-- Monotonicity of `IsGenerating`. -/
theorem IsGenerating.mono {C : Set (Set α)} {W P Q : Set α} (hP : IsGenerating C W P)
    (hPQ : P ⊆ Q) : IsGenerating C W Q := hP.trans (Set.convexityHull_mono hPQ)
/-- Antitonicity of `IsNonGenerating`. -/
theorem IsNonGenerating.subset {C : Set (Set α)} {W P Q : Set α} (hQ : IsNonGenerating C W Q)
    (hPQ : P ⊆ Q) : IsNonGenerating C W P := fun hP ↦ hQ (hP.mono hPQ)
/-- Collection `ℳ` of maximally non-generating subsets for `(C, W)`. -/
def maxNonGenSets (C : Set (Set α)) (W : Set α) : Set (Set α) :=
  {M : Set α | IsNonGenerating C W M ∧ ∀ N, M ⊂ N → IsGenerating C W N}
/-- Definitional equality for `maxNonGenSets`. -/
theorem maxNonGenSets_def (C : Set (Set α)) (W : Set α) : maxNonGenSets C W =
    {M : Set α | IsNonGenerating C W M ∧ ∀ N, M ⊂ N → IsGenerating C W N} := by rfl
/-- Membership characterization for `maxNonGenSets`. -/
@[simp, grind =] theorem mem_maxNonGenSets_iff {C : Set (Set α)} {W M : Set α} :
    M ∈ maxNonGenSets C W ↔ IsNonGenerating C W M ∧ ∀ N, M ⊂ N → IsGenerating C W N := by rfl
/-- On a finite type, every non-generating subset extends to a maximally non-generating set. -/
theorem exists_maxNonGenSet_superset [Finite α] {C : Set (Set α)} {W P : Set α}
    (hP : IsNonGenerating C W P) : ∃ M ∈ maxNonGenSets C W, P ⊆ M := by
  obtain ⟨M, ⟨hPM, hMng⟩, hMmax⟩ :=
    (Set.toFinite {N | P ⊆ N ∧ IsNonGenerating C W N}).exists_maximal ⟨P, Subset.rfl, hP⟩
  exact ⟨M, ⟨hMng, fun N hMN ↦ by_contra fun hN ↦
    hMN.not_subset (hMmax ⟨hPM.trans hMN.subset, hN⟩ hMN.subset)⟩, hPM⟩
/-- **Proposition 9.** Under `Set.univ ∈ C` and nonempty `sInter`, every `M ∈ maxNonGenSets C W`
belongs to `C`. -/
theorem prop9_convex_of_mem_maxNonGenSets {C : Set (Set α)} {W M : Set α}
    (huniv : Set.univ ∈ C) (hsInter : ∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → ⋂₀ D ∈ C)
    (hM : M ∈ maxNonGenSets C W) : M ∈ C := by
  have hhC : Set.convexityHull C M ∈ C := Set.convexityHull_mem_of_sInter (fun D hDC ↦
    D.eq_empty_or_nonempty.elim (fun h ↦ h ▸ by simpa using huniv) (hsInter · hDC)) M
  exact (by_contra fun hne ↦ hM.1 <| by
    have := hM.2 _ ((Set.subset_convexityHull C M).ssubset_of_ne (Ne.symm hne))
    rwa [isGenerating_iff, Set.convexityHull_eq_self hhC] at this :
    Set.convexityHull C M = M) ▸ hhC
/-- **Proposition 9** specialized to `Set.IsAccessibleConvexGeometry`. -/
theorem prop9_convex_of_isAccessible {C : Set (Set α)} {W M : Set α}
    (hC : Set.IsAccessibleConvexGeometry C) (hM : M ∈ maxNonGenSets C W) : M ∈ C :=
  prop9_convex_of_mem_maxNonGenSets hC.univ_mem (fun _ hD hDC ↦ hC.sInter_nonempty_mem hD hDC) hM
/-- **Definition 10.** Intersection subsets `ℐ` (nonempty intersections of `maxNonGenSets`). -/
def intersectionSubsets (C : Set (Set α)) (W : Set α) : Set (Set α) :=
  {I : Set α | ∃ 𝒩 : Set (Set α), 𝒩.Nonempty ∧ 𝒩 ⊆ maxNonGenSets C W ∧ I = ⋂₀ 𝒩}
/-- Definitional equality for `intersectionSubsets`. -/
theorem intersectionSubsets_def (C : Set (Set α)) (W : Set α) : intersectionSubsets C W =
    {I : Set α | ∃ 𝒩 : Set (Set α), 𝒩.Nonempty ∧ 𝒩 ⊆ maxNonGenSets C W ∧ I = ⋂₀ 𝒩} := by rfl
/-- Membership characterization for `intersectionSubsets`. -/
@[simp, grind =] theorem mem_intersectionSubsets_iff {C : Set (Set α)} {W I : Set α} :
    I ∈ intersectionSubsets C W ↔
      ∃ 𝒩 : Set (Set α), 𝒩.Nonempty ∧ 𝒩 ⊆ maxNonGenSets C W ∧ I = ⋂₀ 𝒩 := by rfl
/-- Every `I ∈ intersectionSubsets C W` is non-generating. -/
theorem IsNonGenerating.of_mem_intersectionSubsets {C : Set (Set α)} {W I : Set α}
    (hI : I ∈ intersectionSubsets C W) : IsNonGenerating C W I := by
  rcases hI with ⟨𝒩, ⟨M, hM𝒩⟩, h𝒩, rfl⟩; exact (h𝒩 hM𝒩).1.subset (Set.sInter_subset_of_mem hM𝒩)
/-- The Frattini subset `Φ := ⋂₀ maxNonGenSets C W`. -/
def frattiniSubset (C : Set (Set α)) (W : Set α) : Set α := ⋂₀ maxNonGenSets C W
/-- Definitional equality for `frattiniSubset`. -/
theorem frattiniSubset_def (C : Set (Set α)) (W : Set α) :
    frattiniSubset C W = ⋂₀ maxNonGenSets C W := by rfl
/-- When `maxNonGenSets C W` is nonempty, `frattiniSubset C W ∈ intersectionSubsets C W`. -/
theorem frattiniSubset_mem_intersectionSubsets {C : Set (Set α)} {W : Set α}
    (hne : (maxNonGenSets C W).Nonempty) : frattiniSubset C W ∈ intersectionSubsets C W :=
  ⟨maxNonGenSets C W, hne, Subset.rfl, rfl⟩
/-- **Definition 11.** The ceiling `⌈P⌉ := ⋂₀ {M ∈ maxNonGenSets C W | P ⊆ M}`. -/
def ceiling (C : Set (Set α)) (W P : Set α) : Set α := ⋂₀ {M ∈ maxNonGenSets C W | P ⊆ M}
/-- Definitional equality for `ceiling`. -/
theorem ceiling_def (C : Set (Set α)) (W P : Set α) :
    ceiling C W P = ⋂₀ {M ∈ maxNonGenSets C W | P ⊆ M} := by rfl
/-- Every `P` is contained in `ceiling C W P`. -/
theorem subset_ceiling (C : Set (Set α)) (W P : Set α) : P ⊆ ceiling C W P :=
  fun _ hx _ ⟨_, hPM⟩ ↦ hPM hx
private lemma ceiling_subset_of_mem {C : Set (Set α)} {W P M : Set α}
    (hM : M ∈ maxNonGenSets C W) (hPM : P ⊆ M) : ceiling C W P ⊆ M := fun _ hx ↦ hx M ⟨hM, hPM⟩
/-- **Definition 11.** The structure class `X_I` of non-generating positions with ceiling `I`. -/
def structureClass (C : Set (Set α)) (W I : Set α) : Set (Set α) :=
  {P : Set α | IsNonGenerating C W P ∧ ceiling C W P = I}
/-- Definitional equality for `structureClass`. -/
theorem structureClass_def (C : Set (Set α)) (W I : Set α) :
    structureClass C W I = {P : Set α | IsNonGenerating C W P ∧ ceiling C W P = I} := by rfl
/-- Membership characterization for `structureClass`. -/
@[simp, grind =] theorem mem_structureClass_iff {C : Set (Set α)} {W I P : Set α} :
    P ∈ structureClass C W I ↔ IsNonGenerating C W P ∧ ceiling C W P = I := by rfl
/-- On a finite type, `ceiling C W P ∈ intersectionSubsets C W` for non-generating `P`. -/
theorem ceiling_mem_intersectionSubsets [Finite α] {C : Set (Set α)} {W P : Set α}
    (hP : IsNonGenerating C W P) : ceiling C W P ∈ intersectionSubsets C W :=
  let ⟨M, hM, hPM⟩ := exists_maxNonGenSet_superset hP
  ⟨{M ∈ maxNonGenSets C W | P ⊆ M}, ⟨M, hM, hPM⟩, fun _ h ↦ h.1, rfl⟩
/-- Every `I ∈ intersectionSubsets C W` is fixed by `ceiling C W`. -/
theorem ceiling_idem_of_mem {C : Set (Set α)} {W I : Set α}
    (hI : I ∈ intersectionSubsets C W) : ceiling C W I = I := by
  rcases hI with ⟨𝒩, _, h𝒩, rfl⟩
  exact Subset.antisymm (fun _ hx M hM ↦ hx M ⟨h𝒩 hM, Set.sInter_subset_of_mem hM⟩)
    (subset_ceiling C W _)
/-- Every `I ∈ intersectionSubsets C W` belongs to `structureClass C W I`. -/
theorem mem_structureClass_self {C : Set (Set α)} {W I : Set α}
    (hI : I ∈ intersectionSubsets C W) : I ∈ structureClass C W I :=
  ⟨IsNonGenerating.of_mem_intersectionSubsets hI, ceiling_idem_of_mem hI⟩
/-- Every non-generating `P` belongs to `structureClass C W (ceiling C W P)`. -/
theorem IsNonGenerating.mem_structureClass_ceiling {C : Set (Set α)} {W P : Set α}
    (hP : IsNonGenerating C W P) : P ∈ structureClass C W (ceiling C W P) := ⟨hP, rfl⟩
/-- Inserting `x ∈ I \ P` preserves membership in `structureClass C W I`. -/
theorem ceiling_insert_mem_of_mem_ceiling [Finite α] {C : Set (Set α)} {W I P : Set α}
    (hP : P ∈ structureClass C W I) {x : α} (hx : x ∈ I \ P) :
    insert x P ∈ structureClass C W I := by
  obtain ⟨M, hM, hPM⟩ := exists_maxNonGenSet_superset hP.1
  refine ⟨hM.1.subset (insert_subset (ceiling_subset_of_mem hM hPM (hP.2.symm ▸ hx.1)) hPM), ?_⟩
  rw [← hP.2, ceiling_def, ceiling_def]; congr 1; ext N
  exact ⟨fun ⟨hN, h⟩ ↦ ⟨hN, (subset_insert x P).trans h⟩,
    fun ⟨hN, h⟩ ↦ ⟨hN, insert_subset (ceiling_subset_of_mem hN h (hP.2.symm ▸ hx.1)) h⟩⟩
private lemma subset_insert_iff_of_mem_structureClass {C : Set (Set α)} {W I P M : Set α}
    (hP : P ∈ structureClass C W I) (hM : M ∈ maxNonGenSets C W) {x : α} :
    insert x P ⊆ M ↔ insert x I ⊆ M :=
  ⟨fun h ↦ insert_subset (h (mem_insert x P)) (hP.2 ▸ ceiling_subset_of_mem hM
    ((subset_insert x P).trans h)), fun h ↦ insert_subset (h (mem_insert x I))
    ((hP.2 ▸ subset_ceiling C W P).trans ((subset_insert x I).trans h))⟩
/-- When `P ∈ structureClass C W I` and `x ∉ I`, `ceiling (insert x P) = ceiling (insert x I)`. -/
theorem ceiling_insert_of_notMem {C : Set (Set α)} {W I P : Set α}
    (hP : P ∈ structureClass C W I) {x : α} (_hx : x ∉ I) :
    ceiling C W (insert x P) = ceiling C W (insert x I) := by
  rw [ceiling_def, ceiling_def]; congr 1; ext M
  exact and_congr_right fun hM ↦ subset_insert_iff_of_mem_structureClass hP hM
private lemma isNonGenerating_insert_iff_of_mem_structureClass [Finite α]
    {C : Set (Set α)} {W I P : Set α} (hP : P ∈ structureClass C W I) {x : α} :
    IsNonGenerating C W (insert x P) ↔ IsNonGenerating C W (insert x I) :=
  ⟨fun hng ↦ let ⟨_, hM, hsub⟩ := exists_maxNonGenSet_superset hng
    hM.1.subset ((subset_insert_iff_of_mem_structureClass hP hM).mp hsub),
   (·.subset (insert_subset_insert (hP.2 ▸ subset_ceiling C W P)))⟩
/-- Sprague–Grundy Nim-number of `Set.avoidanceDigraph C W` at position `P`. -/
noncomputable def avoidanceNimAt [Finite α] (C : Set (Set α)) (W P : Set α) : ℕ :=
  (Set.avoidanceDigraph C W).grundy (Set.wellFounded_flip_avoidanceDigraph C W)
    (Set.isOutLocallyFinite_avoidanceDigraph C W) P
/-- Definitional equality for `avoidanceNimAt`. -/
theorem avoidanceNimAt_def [Finite α] (C : Set (Set α)) (W P : Set α) : avoidanceNimAt C W P =
    (Set.avoidanceDigraph C W).grundy (Set.wellFounded_flip_avoidanceDigraph C W)
      (Set.isOutLocallyFinite_avoidanceDigraph C W) P := by rfl
/-- `Set.avoidanceNim C W` agrees with `avoidanceNimAt C W ∅`. -/
theorem avoidanceNim_eq_avoidanceNimAt_empty [Finite α] (C : Set (Set α)) (W : Set α) :
    Set.avoidanceNim C W = avoidanceNimAt C W ∅ := by
  rw [Set.avoidanceNim_def, avoidanceNimAt_def]
/-- **Definition 14.** Target structure classes reachable in one step from `X_I` (`Opt(X_I)`). -/
def classOptions (C : Set (Set α)) (W I : Set α) : Set (Set α) :=
  {J : Set α | J ∈ intersectionSubsets C W ∧ J ≠ I ∧
    ∃ x ∉ I, IsNonGenerating C W (insert x I) ∧ J = ceiling C W (insert x I)}
/-- Definitional equality for `classOptions`. -/
theorem classOptions_def (C : Set (Set α)) (W I : Set α) :
    classOptions C W I = {J : Set α | J ∈ intersectionSubsets C W ∧ J ≠ I ∧
      ∃ x ∉ I, IsNonGenerating C W (insert x I) ∧ J = ceiling C W (insert x I)} := by rfl
/-- Membership characterization for `classOptions`. -/
@[simp, grind =] theorem mem_classOptions_iff {C : Set (Set α)} {W I J : Set α} :
    J ∈ classOptions C W I ↔ J ∈ intersectionSubsets C W ∧ J ≠ I ∧
      ∃ x ∉ I, IsNonGenerating C W (insert x I) ∧ J = ceiling C W (insert x I) := by rfl
private lemma classOptions_eq_image [Finite α] {C : Set (Set α)} {W I : Set α} :
    classOptions C W I = (fun x ↦ ceiling C W (insert x I)) ''
      {x | x ∉ I ∧ IsNonGenerating C W (insert x I)} := by
  ext J; simp only [mem_classOptions_iff, mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, _, x, hx, hng, hJ⟩ ↦ ⟨x, ⟨hx, hng⟩, hJ.symm⟩,
    fun ⟨x, ⟨hx, hng⟩, hJ⟩ ↦ ⟨hJ ▸ ceiling_mem_intersectionSubsets hng,
      (hx <| · ▸ hJ ▸ subset_ceiling C W _ (mem_insert x I)), x, hx, hng, hJ.symm⟩⟩
/-- `classOptions C W I` equals the classes `J ≠ I` reachable by a legal move from `X_I`. -/
theorem mem_classOptions_iff_exists_adj [Finite α] {C : Set (Set α)} {W I J : Set α}
    (hI : I ∈ intersectionSubsets C W) :
    J ∈ classOptions C W I ↔ J ≠ I ∧ ∃ P ∈ structureClass C W I,
      ∃ Q, (Set.avoidanceDigraph C W).Adj P Q ∧ Q ∈ structureClass C W J := by
  refine ⟨fun ⟨_, hJI, x, hx, hxng, hJ⟩ ↦ ⟨hJI, I, mem_structureClass_self hI, insert x I,
      Set.avoidanceDigraph_adj_of_insert (IsNonGenerating.of_mem_intersectionSubsets hI) hxng hx,
      hxng, hJ.symm⟩, fun ⟨hJI, P, hP, Q, hPQ, hQ⟩ ↦ ?_⟩
  rcases Set.avoidanceDigraph_adj.mp hPQ with ⟨_, _, x, hxP, rfl⟩
  have hxI : x ∉ I :=
    fun hxI ↦ hJI (hQ.2.symm.trans (ceiling_insert_mem_of_mem_ceiling hP ⟨hxI, hxP⟩).2)
  exact ⟨hQ.2 ▸ ceiling_mem_intersectionSubsets hQ.1, hJI, x, hxI,
    (isNonGenerating_insert_iff_of_mem_structureClass hP).mp hQ.1,
    hQ.2.symm.trans (ceiling_insert_of_notMem hP hxI)⟩
/-- Maximally non-generating sets have no class options. -/
theorem classOptions_eq_empty_of_mem_maxNonGenSets {C : Set (Set α)} {W M : Set α}
    (hM : M ∈ maxNonGenSets C W) : classOptions C W M = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, _, hx, hxng, _⟩ ↦ hxng (hM.2 _ (ssubset_insert hx))
private lemma ncard_sdiff_lt_of_mem_classOptions [Finite α] {C : Set (Set α)} {W I J : Set α}
    (hJ : J ∈ classOptions C W I) : (Set.univ \ J).ncard < (Set.univ \ I).ncard := by
  rcases hJ with ⟨_, _, x, hxI, _, rfl⟩
  exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset_sdiff_right
    ((subset_insert x I).trans (subset_ceiling C W _)), fun hEq ↦ (hEq ▸ ⟨mem_univ x, hxI⟩ :
      x ∈ Set.univ \ ceiling C W (insert x I)).2 (subset_ceiling C W _ (mem_insert x I))⟩)
    (Set.toFinite _)
private noncomputable def classNimStep (p : ℕ) (S : Set (ℕ × ℕ)) (hS : S.Finite) : ℕ × ℕ :=
  let a := Nat.mex ((fun x : ℕ × ℕ ↦ if p = 0 then x.2 else x.1) '' S) (hS.image _)
  let b := Nat.mex ((fun x : ℕ × ℕ ↦ if p = 0 then x.1 else x.2) '' S ∪ {a})
    ((hS.image _).union (Set.finite_singleton a))
  if p = 0 then (a, b) else (b, a)
private noncomputable def classNimPair [Finite α] (C : Set (Set α)) (W : Set α) : Set α → ℕ × ℕ :=
  (measure fun I : Set α ↦ (Set.univ \ I).ncard).wf.fix fun I f ↦ classNimStep (pty I)
    (Set.range fun J : {J // J ∈ classOptions C W I} ↦
      f J.1 (ncard_sdiff_lt_of_mem_classOptions J.2))
    (Set.finite_range _)
/-- Even-parity Nim-number `nim₀(X_I)` by recursion on `(Set.univ \ I).ncard`. -/
noncomputable def classNimZero [Finite α] (C : Set (Set α)) (W I : Set α) : ℕ :=
  (classNimPair C W I).1
/-- Odd-parity Nim-number `nim₁(X_I)` by recursion on `(Set.univ \ I).ncard`. -/
noncomputable def classNimOne [Finite α] (C : Set (Set α)) (W I : Set α) : ℕ :=
  (classNimPair C W I).2
/-- **Definition 13.** The type `(pty I, classNimZero C W I, classNimOne C W I)` of `X_I`. -/
noncomputable def classType [Finite α] (C : Set (Set α)) (W I : Set α) : ℕ × ℕ × ℕ :=
  (pty I, classNimZero C W I, classNimOne C W I)
/-- Definitional equality for `classType`. -/
theorem classType_def [Finite α] (C : Set (Set α)) (W I : Set α) :
    classType C W I = (pty I, classNimZero C W I, classNimOne C W I) := by rfl
private noncomputable def parityNim [Finite α] (C : Set (Set α)) (W I : Set α) (b : ℕ) : ℕ :=
  if b = 0 then classNimZero C W I else classNimOne C W I
private lemma classNimStep_congr {p : ℕ} {S T : Set (ℕ × ℕ)} (hS : S.Finite) (hT : T.Finite)
    (h : S = T) : classNimStep p S hS = classNimStep p T hT := by subst h; rfl
private lemma parityNim_pty_eq [Finite α] (C : Set (Set α)) (W I : Set α) :
    parityNim C W I (pty I) =
      Nat.mex ((fun J ↦ parityNim C W J (1 - pty I)) '' classOptions C W I)
        ((Set.toFinite (classOptions C W I)).image _) ∧
    parityNim C W I (1 - pty I) =
      Nat.mex ((fun J ↦ parityNim C W J (pty I)) '' classOptions C W I ∪
          {parityNim C W I (pty I)})
        (((Set.toFinite (classOptions C W I)).image _).union (Set.finite_singleton _)) := by
  have hpair : classNimPair C W I =
      classNimStep (pty I) (classNimPair C W '' classOptions C W I)
        ((Set.toFinite (classOptions C W I)).image _) := by
    conv_lhs => rw [classNimPair, WellFounded.fix_eq]
    exact classNimStep_congr _ _ (Set.image_eq_range _ _).symm
  rcases pty_eq_zero_or_one I with h | h <;> simp only [parityNim, classNimZero, classNimOne, h,
    hpair, classNimStep, Set.image_image, ite_true, ite_false, one_ne_zero, Nat.sub_zero,
    Nat.sub_self, and_self]
/-- **Theorem 15 (Type Recursion).** Ernst–Sieben recursion relations. -/
theorem thm15_type_recursion [Finite α] (C : Set (Set α)) (W I : Set α) :
    (pty I = 0 →
      classNimZero C W I =
        Nat.mex (classNimOne C W '' classOptions C W I)
          ((Set.toFinite (classOptions C W I)).image _) ∧
      classNimOne C W I =
        Nat.mex (classNimZero C W '' classOptions C W I ∪ {classNimZero C W I})
          (((Set.toFinite (classOptions C W I)).image _).union (Set.finite_singleton _))) ∧
    (pty I = 1 →
      classNimOne C W I =
        Nat.mex (classNimZero C W '' classOptions C W I)
          ((Set.toFinite (classOptions C W I)).image _) ∧
      classNimZero C W I =
        Nat.mex (classNimOne C W '' classOptions C W I ∪ {classNimOne C W I})
          (((Set.toFinite (classOptions C W I)).image _).union (Set.finite_singleton _))) :=
  let ⟨hA, hB⟩ := parityNim_pty_eq C W I
  ⟨fun h0 ↦ by simpa [parityNim, h0] using And.intro hA hB,
    fun h1 ↦ by simpa [parityNim, h1] using And.intro hA hB⟩
/-- **Lemma 17.** Terminal `classOptions C W I = ∅` has type `(0,0,1)` or `(1,1,0)`. -/
theorem lem17_terminal_classType [Finite α] {C : Set (Set α)} {W I : Set α}
    (hopt : classOptions C W I = ∅) :
    classType C W I = if pty I = 0 then (0, 0, 1) else (1, 1, 0) := by
  obtain ⟨hz, ho⟩ := parityNim_pty_eq C W I
  have hz' : parityNim C W I (pty I) = 0 := by
    rw [hz, Nat.mex_congr (by rw [hopt, image_empty]) (ht := Set.finite_empty), Nat.mex_empty]
  have ho' : parityNim C W I (1 - pty I) = 1 := by
    rw [ho, Nat.mex_congr (by rw [hopt, image_empty, empty_union, hz'])
      (ht := Set.finite_singleton 0)]
    exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ by simp [Nat.lt_one_iff.mp hk]⟩
  rcases pty_eq_zero_or_one I with h | h <;> simp_all [classType_def, parityNim]
private lemma mex_insert_ne {S : Set ℕ} (hS : S.Finite) {m : ℕ} (hm : m ≠ Nat.mex S hS) :
    Nat.mex (S ∪ {m}) (hS.union (Set.finite_singleton m)) = Nat.mex S hS :=
  Nat.mex_eq_iff.mpr
    ⟨fun h ↦ h.elim (Nat.mex_notMem S hS) (hm ·.symm),
      fun _ hk ↦ Or.inl (Nat.of_lt_mex hk)⟩
private lemma ncard_sdiff_insert_lt [Finite α] {I P : Set α} {x : α} (hx : x ∈ I \ P) :
    (I \ insert x P).ncard < (I \ P).ncard :=
  Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset_sdiff_right
    (subset_insert x P), fun hEq ↦ (hEq ▸ hx : x ∈ I \ insert x P).2 (mem_insert x P)⟩)
    (Set.toFinite _)
/-- **Ernst–Sieben Structure Theorem.** `P ∈ structureClass C W I` has Nim-number
`classNimZero`/`classNimOne` according to `pty P`. -/
theorem avoidanceNimAt_eq_classNim [Finite α] {C : Set (Set α)} {W I P : Set α}
    (hI : I ∈ intersectionSubsets C W) (hP : P ∈ structureClass C W I) :
    avoidanceNimAt C W P = if pty P = 0 then classNimZero C W I else classNimOne C W I := by
  change avoidanceNimAt C W P = parityNim C W I (pty P)
  refine (measure fun I : Set α ↦ (Set.univ \ I).ncard).wf.induction
    (C := fun I ↦ I ∈ intersectionSubsets C W → ∀ P ∈ structureClass C W I,
      avoidanceNimAt C W P = parityNim C W I (pty P)) I (fun I IH_out _ P hP ↦
    (measure fun P : Set α ↦ (I \ P).ncard).wf.induction (C := fun P ↦
      P ∈ structureClass C W I → avoidanceNimAt C W P = parityNim C W I (pty P))
      P (fun P IH_in hP ↦ ?_) hP) hI P hP
  have hPI : P ⊆ I := hP.2 ▸ subset_ceiling C W P
  have hsub : ∀ {n}, n ∈ avoidanceNimAt C W '' (Set.avoidanceDigraph C W).outNeighborSet P →
      (P ≠ I ∧ n = parityNim C W I (1 - pty P)) ∨
        n ∈ (fun J ↦ parityNim C W J (1 - pty P)) '' classOptions C W I := by
    rintro n ⟨Q, hPQ, rfl⟩; rcases Set.avoidanceDigraph_adj.mp hPQ with ⟨_, hQng, x, hxP, rfl⟩
    have hpQ := pty_insert_of_notMem (Set.toFinite P) hxP; by_cases hxI : x ∈ I
    · exact Or.inl ⟨(hxP <| · ▸ hxI), hpQ ▸ IH_in _ (ncard_sdiff_insert_lt ⟨hxI, hxP⟩)
        (ceiling_insert_mem_of_mem_ceiling hP ⟨hxI, hxP⟩)⟩
    · have hJ : ceiling C W (insert x P) ∈ classOptions C W I := ⟨ceiling_mem_intersectionSubsets
        hQng, (hxI <| · ▸ subset_ceiling C W _ (mem_insert x P)), x, hxI,
        (isNonGenerating_insert_iff_of_mem_structureClass hP).mp hQng,
        ceiling_insert_of_notMem hP hxI⟩
      exact Or.inr ⟨_, hJ, (hpQ ▸ IH_out _ (ncard_sdiff_lt_of_mem_classOptions hJ) hJ.1 _
        ⟨hQng, rfl⟩).symm⟩
  have hatt : ∀ {J}, J ∈ classOptions C W I → parityNim C W J (1 - pty P) ∈
      avoidanceNimAt C W '' (Set.avoidanceDigraph C W).outNeighborSet P := by
    rintro J ⟨hJi, hJI, x, hxI, hxng, rfl⟩
    have hQng := (isNonGenerating_insert_iff_of_mem_structureClass hP).mpr hxng
    exact ⟨insert x P, Set.avoidanceDigraph_adj_of_insert hP.1 hQng (hxI <| hPI ·), by
      rw [IH_out _ (ncard_sdiff_lt_of_mem_classOptions ⟨hJi, hJI, x, hxI, hxng, rfl⟩) hJi _
        ⟨hQng, ceiling_insert_of_notMem hP hxI⟩,
        pty_insert_of_notMem (Set.toFinite P) (hxI <| hPI ·)]⟩
  rw [avoidanceNimAt_def, Digraph.grundy_def]
  change Nat.mex (avoidanceNimAt C W '' (Set.avoidanceDigraph C W).outNeighborSet P)
    ((Set.isOutLocallyFinite_avoidanceDigraph C W P).image _) = _
  obtain ⟨hpA, hpB⟩ := parityNim_pty_eq C W I; by_cases hPI_eq : P = I
  · have heq : avoidanceNimAt C W '' (Set.avoidanceDigraph C W).outNeighborSet P =
        (fun J ↦ parityNim C W J (1 - pty I)) '' classOptions C W I := by
      ext n
      exact ⟨fun h ↦ (hsub h).elim (fun ⟨h', _⟩ ↦ absurd hPI_eq h') (fun ⟨J, hJ, h'⟩ ↦
        ⟨J, hJ, hPI_eq ▸ h'⟩), fun ⟨_, hJ, hn⟩ ↦ hn ▸ hPI_eq ▸ hatt hJ⟩
    rw [Nat.mex_congr heq (ht := (Set.toFinite _).image _), hPI_eq, hpA]
  · have hne_eq : avoidanceNimAt C W '' (Set.avoidanceDigraph C W).outNeighborSet P =
        (fun J ↦ parityNim C W J (1 - pty P)) '' classOptions C W I ∪
          {parityNim C W I (1 - pty P)} := by
      ext n; refine ⟨fun h ↦ (hsub h).elim (fun ⟨_, h'⟩ ↦ Or.inr h')
        (fun ⟨J, hJ, h'⟩ ↦ Or.inl ⟨J, hJ, h'⟩),
        fun h ↦ h.elim (fun ⟨_, hJ, hn⟩ ↦ hn ▸ hatt hJ) fun h' ↦ ?_⟩
      obtain ⟨x0, hx0⟩ := Set.sdiff_nonempty.mpr (hPI_eq <| Subset.antisymm hPI ·)
      exact ⟨insert x0 P, Set.avoidanceDigraph_adj_of_insert hP.1
        (ceiling_insert_mem_of_mem_ceiling hP hx0).1 hx0.2, h'.symm ▸ by rw [IH_in _
          (ncard_sdiff_insert_lt hx0) (ceiling_insert_mem_of_mem_ceiling hP hx0),
          pty_insert_of_notMem (Set.toFinite P) hx0.2]⟩
    by_cases hpI : pty P = pty I
    · have heq' : avoidanceNimAt C W '' (Set.avoidanceDigraph C W).outNeighborSet P =
          (fun J ↦ parityNim C W J (1 - pty I)) '' classOptions C W I ∪
            {parityNim C W I (1 - pty I)} := hne_eq.trans (by rw [hpI])
      have hfinS : ((fun J ↦ parityNim C W J (1 - pty I)) '' classOptions C W I).Finite :=
        (Set.toFinite _).image _
      rw [Nat.mex_congr heq' (ht := hfinS.union (Set.finite_singleton _))]
      rw [mex_insert_ne hfinS fun h ↦
        Nat.mex_notMem _ (((Set.toFinite (classOptions C W I)).image _).union
          (Set.finite_singleton _)) (Or.inr (hpB ▸ hpA ▸ h)), ← hpA, hpI]
    · have := pty_lt_two I; have := pty_lt_two P
      have h1 : 1 - pty P = pty I := by omega
      have h2 : pty P = 1 - pty I := by omega
      have heq' : avoidanceNimAt C W '' (Set.avoidanceDigraph C W).outNeighborSet P =
          (fun J ↦ parityNim C W J (pty I)) '' classOptions C W I ∪
            {parityNim C W I (pty I)} := hne_eq.trans (by rw [h1])
      rw [Nat.mex_congr heq' (ht := ((Set.toFinite _).image _).union (Set.finite_singleton _)),
        h2, ← hpB]
/-- **Theorem 12 (Parity Invariance).** Equal-parity positions in `X_I` have equal Nim-numbers. -/
theorem thm12_parity_invariance [Finite α] {C : Set (Set α)} {W I P Q : Set α}
    (hP : P ∈ structureClass C W I) (hQ : Q ∈ structureClass C W I)
    (hpty : pty P = pty Q) : avoidanceNimAt C W P = avoidanceNimAt C W Q := by
  have hI := hP.2 ▸ ceiling_mem_intersectionSubsets hP.1
  rw [avoidanceNimAt_eq_classNim hI hP, avoidanceNimAt_eq_classNim hI hQ, hpty]
/-- When `∅` is non-generating, `Set.avoidanceNim C W = classNimZero C W (frattiniSubset C W)`. -/
theorem avoidanceNim_eq_classNimZero_frattini [Finite α] {C : Set (Set α)} {W : Set α}
    (h0 : IsNonGenerating C W ∅) :
    Set.avoidanceNim C W = classNimZero C W (frattiniSubset C W) := by
  have hceil : ceiling C W ∅ = frattiniSubset C W := by
    rw [ceiling_def, frattiniSubset_def]; congr 1; ext M; simp
  rw [avoidanceNim_eq_avoidanceNimAt_empty, avoidanceNimAt_eq_classNim
    (hceil ▸ ceiling_mem_intersectionSubsets h0) ⟨h0, hceil⟩, pty_empty]; rfl
end StructureTheory

section Example16
private noncomputable def q16Vec : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 3]
  | 1 => WithLp.toLp 2 ![-2, 0]
  | 2 => WithLp.toLp 2 ![2, 0]
  | 3 => WithLp.toLp 2 ![0, 1]
/-- The 4-point configuration `{(0,3), (-2,0), (2,0), (0,1)} ⊂ ℝ²` in Example 16. -/
noncomputable def example16Points : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q16Vec 0, q16Vec 1, q16Vec 2, q16Vec 3}
/-- Definitional equality for `example16Points`. -/
theorem example16Points_def : example16Points = {WithLp.toLp 2 ![0, 3],
    WithLp.toLp 2 ![-2, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1]} := by rfl
/-- Finiteness instance for `↥example16Points`. -/
scoped instance instFiniteExample16Points : Finite ↥example16Points :=
  ((Set.finite_singleton (q16Vec 3)).insert (q16Vec 2) |>.insert (q16Vec 1)
    |>.insert (q16Vec 0)).to_subtype
/-- Point `1 = (0, 3)` in `↥example16Points`. -/
noncomputable def ex16Pt1 : ↥example16Points := ⟨q16Vec 0, by simp [example16Points]⟩
/-- Point `2 = (-2, 0)` in `↥example16Points`. -/
noncomputable def ex16Pt2 : ↥example16Points := ⟨q16Vec 1, by simp [example16Points]⟩
/-- Point `3 = (2, 0)` in `↥example16Points`. -/
noncomputable def ex16Pt3 : ↥example16Points := ⟨q16Vec 2, by simp [example16Points]⟩
/-- Point `4 = (0, 1)` in `↥example16Points`. -/
noncomputable def ex16Pt4 : ↥example16Points := ⟨q16Vec 3, by simp [example16Points]⟩
/-- The winning subset `W = {2, 3, 4}` in Example 16. -/
noncomputable def example16Winning : Set ↥example16Points := {ex16Pt2, ex16Pt3, ex16Pt4}
/-- Definitional equality for `example16Winning`. -/
theorem example16Winning_def : example16Winning = {ex16Pt2, ex16Pt3, ex16Pt4} := by rfl

private noncomputable def q16Pt (k : Fin 4) : ↥example16Points :=
  ⟨q16Vec k, by fin_cases k <;> simp [example16Points]⟩
private lemma q16Pt_inj : Function.Injective q16Pt := fun i j h ↦ by
  have hv := congrArg (fun x : ↥example16Points ↦ (x.1 0, x.1 1)) h
  fin_cases i <;> fin_cases j <;> simp only [q16Pt, q16Vec, Prod.mk.injEq] at hv <;>
    first | rfl | exact absurd hv (by norm_num)
private lemma q16Pt_surj : Function.Surjective q16Pt := fun ⟨x, hx⟩ ↦ by
  rcases (example16Points_def ▸ hx : x ∈ ({q16Vec 0, q16Vec 1, q16Vec 2, q16Vec 3} : Set _))
    with rfl | rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
private noncomputable def q16Of (s : Finset (Fin 4)) : Set ↥example16Points := q16Pt '' s
private lemma q16Of_inj : Function.Injective q16Of :=
  fun _ _ h ↦ Finset.coe_inj.mp (Set.image_injective.mpr q16Pt_inj h)
private lemma q16Of_subset {s t : Finset (Fin 4)} : q16Of s ⊆ q16Of t ↔ s ⊆ t :=
  (Set.image_subset_image_iff q16Pt_inj).trans Finset.coe_subset
private lemma q16Of_surj (P : Set ↥example16Points) : ∃ s : Finset (Fin 4), P = q16Of s := by
  classical
  refine ⟨Finset.univ.filter (q16Pt · ∈ P), ?_⟩
  ext x; obtain ⟨k, rfl⟩ := q16Pt_surj x; simp [q16Of, q16Pt_inj.eq_iff]
private lemma q16Of_insert (k : Fin 4) (s : Finset (Fin 4)) :
    insert (q16Pt k) (q16Of s) = q16Of (insert k s) := by simp [q16Of, Set.image_insert_eq]
private lemma ex16_4_hull :
    q16Vec 3 ∈
      convexHull ℝ ({q16Vec 0, q16Vec 1, q16Vec 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hm := segment_subset_convexHull (s := ({q16Vec 0, q16Vec 1, q16Vec 2} : Set _))
    (x := q16Vec 1) (y := q16Vec 2) (by simp) (by simp)
    ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, rfl⟩
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp : q16Vec 0 ∈ _)) hm
    ⟨(1 / 3 : ℝ), (2 / 3 : ℝ), by norm_num, by norm_num, by norm_num, by
      ext i; fin_cases i <;> simp [q16Vec]⟩
private lemma mem_realConvexTrace_q16 {s : Finset (Fin 4)} :
    q16Of s ∈ realConvexTrace example16Points ↔ ¬ (0 ∈ s ∧ 1 ∈ s ∧ 2 ∈ s ∧ 3 ∉ s) := by
  have hm_iff : ∀ k, q16Pt k ∈ q16Of s ↔ k ∈ s := fun k ↦ q16Pt_inj.mem_set_image
  refine ⟨fun hK ⟨h0, h1, h2, h3⟩ ↦ ?_, fun h y ⟨hy, hyS⟩ ↦ by_contra fun hnot ↦ ?_⟩
  · have hs : ({q16Vec 0, q16Vec 1, q16Vec 2} : Set _) ⊆ Subtype.val '' q16Of s := fun _ hz ↦ by
      rcases hz with rfl | rfl | rfl; exacts [⟨q16Pt 0, (hm_iff 0).mpr h0, rfl⟩,
        ⟨q16Pt 1, (hm_iff 1).mpr h1, rfl⟩, ⟨q16Pt 2, (hm_iff 2).mpr h2, rfl⟩]
    rcases hK ⟨convexHull_mono hs ex16_4_hull, (q16Pt 3).2⟩ with ⟨_, hxK, hx3⟩
    exact h3 ((hm_iff 3).mp ((Subtype.ext hx3 : _ = q16Pt 3) ▸ hxK))
  · obtain ⟨j, hj⟩ := q16Pt_surj ⟨y, hyS⟩
    have hj_not : j ∉ s := fun hjs ↦ hnot ⟨q16Pt j, (hm_iff j).mpr hjs, congrArg Subtype.val hj⟩
    obtain rfl : y = q16Vec j := congrArg Subtype.val hj.symm
    have sep : ∀ a b c : ℝ, c < a * q16Vec j 0 + b * q16Vec j 1 →
        (∀ k ∈ s, a * q16Vec k 0 + b * q16Vec k 1 ≤ c) → False := fun a b c hgt f ↦ by
      have hc := convex_halfSpace_le (⟨fun _ _ ↦ by simp only [PiLp.add_apply]; ring,
        fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩ : IsLinearMap ℝ
        fun x : EuclideanSpace ℝ (Fin 2) ↦ a * x 0 + b * x 1) c
      have hm := convexHull_min (fun _ hm ↦ by
        rcases hm with ⟨x, hx, rfl⟩; obtain ⟨k, rfl⟩ := q16Pt_surj x
        rw [mem_ofPred_eq]; exact f k ((hm_iff k).mp hx)) hc hy
      rw [mem_ofPred_eq] at hm; linarith
    fin_cases j
    · exact sep 0 1 1 (by simp [q16Vec]) fun k hk ↦ by fin_cases k <;> simp_all [q16Vec]
    · exact sep (-1) 0 0 (by simp [q16Vec]) fun k hk ↦ by fin_cases k <;> simp_all [q16Vec]
    · exact sep 1 0 0 (by simp [q16Vec]) fun k hk ↦ by fin_cases k <;> simp_all [q16Vec]
    · rcases (by tauto : (0 : Fin 4) ∉ s ∨ (1 : Fin 4) ∉ s ∨ (2 : Fin 4) ∉ s) with c | c | c
      · exact sep 0 1 0 (by simp [q16Vec]) fun k hk ↦ by fin_cases k <;> simp_all [q16Vec]
      · exact sep (-3) (-2) (-6) (by norm_num [q16Vec]) fun k hk ↦ by
          fin_cases k <;> simp_all [q16Vec] <;> norm_num
      · exact sep 3 (-2) (-6) (by norm_num [q16Vec]) fun k hk ↦ by
          fin_cases k <;> simp_all [q16Vec] <;> norm_num
/-- `realConvexTrace example16Points` is an accessible convex geometry. -/
theorem isAccessibleConvexGeometry_realConvexTrace_example16Points :
    Set.IsAccessibleConvexGeometry (realConvexTrace example16Points) := by
  refine Set.isAccessibleConvexGeometry_of_finite (univ_mem_realConvexTrace _)
    (fun _ _ hS hT ↦ by rw [← sInter_pair]; exact sInter_mem_realConvexTrace (pair_subset hS hT))
    fun K _ hKne ↦ ?_
  obtain ⟨s, rfl⟩ := q16Of_surj K; by_cases h3 : (3 : Fin 4) ∈ s
  · obtain ⟨a, _, ha⟩ := Set.sdiff_nonempty.mpr fun hs ↦ hKne (Subset.antisymm (subset_univ _) hs)
    obtain ⟨k, rfl⟩ := q16Pt_surj a
    exact ⟨q16Pt k, ha, by rw [q16Of_insert, mem_realConvexTrace_q16]; simp [h3]⟩
  · exact ⟨q16Pt 3, (h3 <| q16Pt_inj.mem_set_image.mp ·), by
      rw [q16Of_insert, mem_realConvexTrace_q16]; simp⟩
private lemma q16Of_isNonGenerating (s : Finset (Fin 4)) :
    IsNonGenerating (realConvexTrace example16Points) example16Winning (q16Of s) ↔
      ¬ ((1 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s ∧ ((3 : Fin 4) ∈ s ∨ (0 : Fin 4) ∈ s)) := by
  rw [isNonGenerating_iff, convexityHull_realConvexTrace, example16Winning_def]
  have hm : ∀ k, q16Pt k ∈ q16Of s ↔ k ∈ s := fun _ ↦ q16Pt_inj.mem_set_image
  refine ⟨fun h ⟨m1, m2, m30⟩ ↦ h fun x hx ↦ ?_, fun h hsub ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl; exacts
      [subset_convexHull ℝ _ ⟨q16Pt 1, (hm 1).mpr m1, rfl⟩,
       subset_convexHull ℝ _ ⟨q16Pt 2, (hm 2).mpr m2, rfl⟩,
       m30.elim (subset_convexHull ℝ _ ⟨q16Pt 3, (hm 3).mpr ·, rfl⟩)
         (fun m0 ↦ convexHull_mono (fun _ hy ↦ by rcases hy with rfl | rfl | rfl; exacts
           [⟨q16Pt 0, (hm 0).mpr m0, rfl⟩, ⟨q16Pt 1, (hm 1).mpr m1, rfl⟩,
             ⟨q16Pt 2, (hm 2).mpr m2, rfl⟩]) ex16_4_hull)]
  · have hP := mem_realConvexTrace_q16.mpr fun ⟨m0, m1, m2, _⟩ ↦ h ⟨m1, m2, Or.inr m0⟩
    have mP : ∀ k : Fin 4, q16Pt k ∈ ({ex16Pt2, ex16Pt3, ex16Pt4} : Set _) → k ∈ s := fun k hk ↦
      (hm k).mp (by rcases hP ⟨hsub hk, (q16Pt k).2⟩ with ⟨_, hy, e⟩; exact (Subtype.ext e) ▸ hy)
    exact h ⟨mP 1 (by simp [q16Pt, ex16Pt2]), mP 2 (by simp [q16Pt, ex16Pt3]),
      Or.inl (mP 3 (by simp [q16Pt, ex16Pt4]))⟩
private lemma q16_sets_eq : ({ex16Pt2, ex16Pt3} : Set _) = q16Of {1, 2} ∧
    ({ex16Pt1, ex16Pt2, ex16Pt4} : Set _) = q16Of {0, 1, 3} ∧
    ({ex16Pt1, ex16Pt3, ex16Pt4} : Set _) = q16Of {0, 2, 3} ∧
    (∅ : Set ↥example16Points) = q16Of ∅ := by
  simp [q16Of, q16Pt, ex16Pt1, ex16Pt2, ex16Pt3, ex16Pt4]
/-- **Example 16 (Maximally non-generating sets).** `maxNonGenSets` equals
`{{2, 3}, {1, 2, 4}, {1, 3, 4}}`. -/
theorem maxNonGenSets_example16 :
    maxNonGenSets (realConvexTrace example16Points) example16Winning =
      {{ex16Pt2, ex16Pt3}, {ex16Pt1, ex16Pt2, ex16Pt4}, {ex16Pt1, ex16Pt3, ex16Pt4}} := by
  obtain ⟨e1, e2, e3, _⟩ := q16_sets_eq; rw [e1, e2, e3]
  ext S; obtain ⟨s, rfl⟩ := q16Of_surj S
  simp only [mem_maxNonGenSets_iff, mem_insert_iff, mem_singleton_iff, q16Of_inj.eq_iff]
  have h1 : (∀ N, q16Of s ⊂ N →
        IsGenerating (realConvexTrace example16Points) example16Winning N) ↔
      ∀ t : Finset (Fin 4), s ⊂ t → 1 ∈ t ∧ 2 ∈ t ∧ (3 ∈ t ∨ 0 ∈ t) :=
    ⟨fun h t hst ↦ by_contra fun hn ↦ ((q16Of_isNonGenerating t).mpr hn)
        (h (q16Of t) ((q16Of_subset.mpr hst.subset).ssubset_of_ne (hst.ne <| q16Of_inj ·))),
      fun h N hN ↦ let ⟨t, ht⟩ := q16Of_surj N; ht ▸ by_contra fun hn ↦
        ((q16Of_isNonGenerating t).mp hn) (h t ((q16Of_subset.mp (ht ▸ hN.subset)).ssubset_of_ne
          fun e ↦ hN.ne (ht ▸ congrArg q16Of e)))⟩
  rw [q16Of_isNonGenerating, h1]; exact (by decide : ∀ u : Finset (Fin 4), ((¬ (1 ∈ u ∧ 2 ∈ u ∧
    (3 ∈ u ∨ 0 ∈ u)) ∧ ∀ t : Finset (Fin 4), u ⊂ t → 1 ∈ t ∧ 2 ∈ t ∧ (3 ∈ t ∨ 0 ∈ t)) ↔
    (u = {1, 2} ∨ u = {0, 1, 3} ∨ u = {0, 2, 3}))) s
/-- **Example 16 (Intersection subsets).** `intersectionSubsets` equals
`{{2, 3}, {1, 2, 4}, {1, 3, 4}, {2}, {1, 4}, {3}, ∅}`. -/
theorem intersectionSubsets_example16 :
    intersectionSubsets (realConvexTrace example16Points) example16Winning =
      {{ex16Pt2, ex16Pt3}, {ex16Pt1, ex16Pt2, ex16Pt4}, {ex16Pt1, ex16Pt3, ex16Pt4},
        {ex16Pt2}, {ex16Pt1, ex16Pt4}, {ex16Pt3}, ∅} := by
  obtain ⟨e1, e2, e3, e0⟩ := q16_sets_eq
  have e2s : ({ex16Pt2} : Set _) = q16Of {1} := by
    change ({q16Pt 1} : Set _) = q16Of {1}; simp [q16Of]
  have e14 : ({ex16Pt1, ex16Pt4} : Set _) = q16Of {0, 3} := by
    change ({q16Pt 0, q16Pt 3} : Set _) = q16Of {0, 3}; simp [q16Of]
  have e3s : ({ex16Pt3} : Set _) = q16Of {2} := by
    change ({q16Pt 2} : Set _) = q16Of {2}; simp [q16Of]
  rw [e1, e2, e3, e2s, e14, e3s, e0]
  ext I; obtain ⟨u, rfl⟩ := q16Of_surj I
  rw [mem_intersectionSubsets_iff, maxNonGenSets_example16, e1, e2, e3]
  simp only [mem_insert_iff, mem_singleton_iff, q16Of_inj.eq_iff]
  have hInter : ∀ s t : Finset (Fin 4), q16Of s ∩ q16Of t = q16Of (s ∩ t) := fun s t ↦ by
    rw [q16Of, q16Of, q16Of, ← Set.image_inter q16Pt_inj, Finset.coe_inter]
  refine ⟨?_, ?_⟩
  · rintro ⟨𝒩, ⟨M₀, hM₀⟩, h𝒩, hI⟩
    have hmem : ∀ s : Finset (Fin 4), q16Of s ∈ 𝒩 → s = {1, 2} ∨ s = {0, 1, 3} ∨ s = {0, 2, 3} :=
      fun s hs ↦ by simpa [q16Of_inj.eq_iff] using h𝒩 hs
    have hA : ({1, 2} : Finset (Fin 4)) ∩ {0, 1, 3} = {1} := by decide
    have hB : ({1, 2} : Finset (Fin 4)) ∩ {0, 2, 3} = {2} := by decide
    have hC : ({0, 1, 3} : Finset (Fin 4)) ∩ {0, 2, 3} = {0, 3} := by decide
    have hD : ({1, 2} : Finset (Fin 4)) ∩ ({0, 1, 3} ∩ {0, 2, 3}) = ∅ := by decide
    have mkEq1 : ∀ a (ha : q16Of a ∈ 𝒩) (honly : ∀ s, q16Of s ∈ 𝒩 → s = a),
        𝒩 = {q16Of a} := fun a ha honly ↦ by
      ext M; obtain ⟨s, rfl⟩ := q16Of_surj M
      exact ⟨fun h ↦ by rw [honly s h]; rfl, fun h ↦ (mem_singleton_iff.mp h) ▸ ha⟩
    have mkEq2 : ∀ a b (ha : q16Of a ∈ 𝒩) (hb : q16Of b ∈ 𝒩)
        (honly : ∀ s, q16Of s ∈ 𝒩 → s = a ∨ s = b), 𝒩 = {q16Of a, q16Of b} :=
      fun a b ha hb honly ↦ by
      ext M; obtain ⟨s, rfl⟩ := q16Of_surj M
      exact ⟨fun h ↦ (honly s h).elim (fun e ↦ Or.inl (congrArg q16Of e))
          (fun e ↦ Or.inr (congrArg q16Of e)),
        fun h ↦ h.elim (fun e ↦ e ▸ ha) (fun e ↦ e ▸ hb)⟩
    have mkEq3 : q16Of {1, 2} ∈ 𝒩 → q16Of {0, 1, 3} ∈ 𝒩 → q16Of {0, 2, 3} ∈ 𝒩 →
        𝒩 = {q16Of {1, 2}, q16Of {0, 1, 3}, q16Of {0, 2, 3}} := fun ha hb hc ↦ by
      ext M; obtain ⟨s, rfl⟩ := q16Of_surj M
      exact ⟨fun h ↦ (hmem s h).elim (fun e ↦ Or.inl (congrArg q16Of e))
          (fun h' ↦ h'.elim (fun e ↦ Or.inr (Or.inl (congrArg q16Of e)))
            (fun e ↦ Or.inr (Or.inr (congrArg q16Of e)))),
        fun h ↦ by rcases h with e | e | e <;> [exact e ▸ ha; exact e ▸ hb; exact e ▸ hc]⟩
    by_cases h1 : q16Of {1, 2} ∈ 𝒩 <;> by_cases h2 : q16Of {0, 1, 3} ∈ 𝒩 <;>
      by_cases h3 : q16Of {0, 2, 3} ∈ 𝒩
    · have hEq := mkEq3 h1 h2 h3
      rw [hEq, Set.sInter_insert, Set.sInter_pair, hInter, hInter, hD] at hI
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| q16Of_inj hI
    · have hEq := mkEq2 _ _ h1 h2 fun s hs ↦
        (hmem s hs).elim Or.inl fun h' ↦ Or.inr (h'.resolve_right fun e ↦ absurd (e ▸ hs) h3)
      rw [hEq, Set.sInter_pair, hInter, hA] at hI
      exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| q16Of_inj hI
    · have hEq := mkEq2 _ _ h1 h3 fun s hs ↦
        (hmem s hs).elim Or.inl fun h' ↦ h'.elim (fun e ↦ absurd (e ▸ hs) h2) Or.inr
      rw [hEq, Set.sInter_pair, hInter, hB] at hI
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| q16Of_inj hI
    · have hEq := mkEq1 _ h1 fun s hs ↦
        (hmem s hs).resolve_right fun h' ↦ h'.elim (fun e ↦ absurd (e ▸ hs) h2)
          (fun e ↦ absurd (e ▸ hs) h3)
      rw [hEq, Set.sInter_singleton] at hI
      exact Or.inl <| q16Of_inj hI
    · have hEq := mkEq2 _ _ h2 h3 fun s hs ↦ (hmem s hs).resolve_left fun e ↦ absurd (e ▸ hs) h1
      rw [hEq, Set.sInter_pair, hInter, hC] at hI
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| q16Of_inj hI
    · have hEq := mkEq1 _ h2 fun s hs ↦
        (hmem s hs).elim (fun e ↦ absurd (e ▸ hs) h1)
          (fun h' ↦ h'.resolve_right fun e ↦ absurd (e ▸ hs) h3)
      rw [hEq, Set.sInter_singleton] at hI
      exact Or.inr <| Or.inl <| q16Of_inj hI
    · have hEq := mkEq1 _ h3 fun s hs ↦
        (hmem s hs).elim (fun e ↦ absurd (e ▸ hs) h1)
          (fun h' ↦ h'.resolve_left fun e ↦ absurd (e ▸ hs) h2)
      rw [hEq, Set.sInter_singleton] at hI
      exact Or.inr <| Or.inr <| Or.inl <| q16Of_inj hI
    · exfalso; obtain ⟨s, hs⟩ := q16Of_surj M₀
      rcases hmem s (hs ▸ hM₀) with rfl | rfl | rfl
      · exact h1 (hs ▸ hM₀)
      · exact h2 (hs ▸ hM₀)
      · exact h3 (hs ▸ hM₀)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨{q16Of {1, 2}}, Set.singleton_nonempty _, by simp, by simp⟩
    · refine ⟨{q16Of {0, 1, 3}}, Set.singleton_nonempty _, by simp, by simp⟩
    · refine ⟨{q16Of {0, 2, 3}}, Set.singleton_nonempty _, by simp, by simp⟩
    · refine ⟨{q16Of {1, 2}, q16Of {0, 1, 3}}, ⟨_, Or.inl rfl⟩,
        fun _ h ↦ h.elim (fun e ↦ Or.inl e) (fun e ↦ Or.inr (Or.inl e)), ?_⟩
      rw [Set.sInter_pair, hInter]; exact congrArg q16Of (by decide)
    · refine ⟨{q16Of {0, 1, 3}, q16Of {0, 2, 3}}, ⟨_, Or.inl rfl⟩,
        fun _ h ↦ h.elim (fun e ↦ Or.inr (Or.inl e)) (fun e ↦ Or.inr (Or.inr e)), ?_⟩
      rw [Set.sInter_pair, hInter]; exact congrArg q16Of (by decide)
    · refine ⟨{q16Of {1, 2}, q16Of {0, 2, 3}}, ⟨_, Or.inl rfl⟩,
        fun _ h ↦ h.elim (fun e ↦ Or.inl e) (fun e ↦ Or.inr (Or.inr e)), ?_⟩
      rw [Set.sInter_pair, hInter]; exact congrArg q16Of (by decide)
    · refine ⟨{q16Of {1, 2}, q16Of {0, 1, 3}, q16Of {0, 2, 3}}, ⟨_, Or.inl rfl⟩,
        fun _ h ↦ h.elim (fun e ↦ Or.inl e)
          (fun h' ↦ h'.elim (fun e ↦ Or.inr (Or.inl e)) (fun e ↦ Or.inr (Or.inr e))), ?_⟩
      rw [Set.sInter_insert, Set.sInter_pair, hInter, hInter]; exact congrArg q16Of (by decide)
/-- **Example 16 (Frattini subset).** The Frattini subset `Φ` is `∅`. -/
theorem frattiniSubset_example16 :
    frattiniSubset (realConvexTrace example16Points) example16Winning = ∅ := by
  obtain ⟨e1, e2, e3, _⟩ := q16_sets_eq
  rw [frattiniSubset_def, maxNonGenSets_example16, e1, e2, e3]; ext x
  obtain ⟨k, rfl⟩ := q16Pt_surj x; simp only [mem_sInter, mem_insert_iff, mem_singleton_iff,
    forall_eq_or_imp, forall_eq, mem_empty_iff_false, iff_false, q16Of, q16Pt_inj.mem_set_image]
  fin_cases k <;> decide
private def q16CeilFin (s : Finset (Fin 4)) : Finset (Fin 4) := Finset.univ.filter fun q ↦
  (s ⊆ {1, 2} → q ∈ ({1, 2} : Finset (Fin 4))) ∧
  (s ⊆ {0, 1, 3} → q ∈ ({0, 1, 3} : Finset (Fin 4))) ∧
  (s ⊆ {0, 2, 3} → q ∈ ({0, 2, 3} : Finset (Fin 4)))
private lemma q16Of_ceil (s : Finset (Fin 4)) :
    ceiling (realConvexTrace example16Points) example16Winning (q16Of s) =
      q16Of (q16CeilFin s) := by
  obtain ⟨e1, e2, e3, _⟩ := q16_sets_eq; ext x; obtain ⟨k, rfl⟩ := q16Pt_surj x
  rw [ceiling_def, maxNonGenSets_example16, e1, e2, e3]
  simp only [mem_sInter, Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, and_imp,
    forall_eq_or_imp, forall_eq, q16Of_subset]
  simp [q16Of, q16CeilFin, q16Pt_inj.eq_iff]
private lemma q16Of_pty (s : Finset (Fin 4)) : pty (q16Of s) = s.card % 2 := by
  rw [pty_def, q16Of, Set.ncard_image_of_injective _ q16Pt_inj, Set.ncard_coe_finset]
/-- **Example 16 (Nim-number).** Avoidance game on `example16Points` with `W = {2, 3, 4}`
has Nim-number `1`. -/
theorem avoidanceNim_example16 :
    Set.avoidanceNim (realConvexTrace example16Points) example16Winning = 1 := by
  let C := realConvexTrace example16Points; let W := example16Winning
  obtain ⟨e1, e2, e3, e0⟩ := q16_sets_eq
  rw [avoidanceNim_eq_classNimZero_frattini (e0 ▸ (q16Of_isNonGenerating ∅).mpr (by decide)),
    frattiniSubset_example16, e0]
  have ht : ∀ s p z o, q16Of s ∈ maxNonGenSets C W →
      (if s.card % 2 = 0 then (0, 0, 1) else (1, 1, 0)) = (p, z, o) →
      classNimZero C W (q16Of s) = z ∧ classNimOne C W (q16Of s) = o := fun s p z o hs he ↦ by
    have h := lem17_terminal_classType (classOptions_eq_empty_of_mem_maxNonGenSets hs)
    rw [q16Of_pty, he, classType_def, Prod.mk.injEq, Prod.mk.injEq] at h; exact h.2
  have hM₁ := ht {1, 2} 0 0 1 (by rw [maxNonGenSets_example16]; simp [e1]) (by decide)
  have hM₂ := ht {0, 1, 3} 1 1 0 (by rw [maxNonGenSets_example16]; simp [e2]) (by decide)
  have hM₃ := ht {0, 2, 3} 1 1 0 (by rw [maxNonGenSets_example16]; simp [e3]) (by decide)
  have hopt : ∀ s (ts : Finset (Finset (Fin 4))), (∀ t, (∃ k ∉ s, ¬ (1 ∈ insert k s ∧
      2 ∈ insert k s ∧ (3 ∈ insert k s ∨ 0 ∈ insert k s)) ∧ q16CeilFin (insert k s) = t) ↔
      t ∈ ts) → classOptions C W (q16Of s) = q16Of '' (ts : Set (Finset (Fin 4))) := by
    intro s ts hts; rw [classOptions_eq_image]; ext J
    simp only [mem_image, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨fun ⟨x, ⟨hx, hng⟩, e⟩ ↦ ?_, fun ⟨t, ht', e⟩ ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := q16Pt_surj x; rw [q16Of_insert, q16Of_isNonGenerating] at hng
      exact ⟨q16CeilFin (insert k s), (hts _).mp ⟨k, (hx <| q16Pt_inj.mem_set_image.mpr ·),
        hng, rfl⟩, e ▸ (q16Of_insert k s).symm ▸ (q16Of_ceil _).symm⟩
    · obtain ⟨k, hk, hng, hk_eq⟩ := (hts t).mpr ht'
      exact ⟨q16Pt k, ⟨(hk <| q16Pt_inj.mem_set_image.mp ·),
        (q16Of_insert k s ▸ q16Of_isNonGenerating _).mpr hng⟩,
        e ▸ hk_eq ▸ (q16Of_insert k s).symm ▸ q16Of_ceil _⟩
  have h1 := hopt {1} {{1, 2}, {0, 1, 3}} (by decide)
  have h2 := hopt {2} {{1, 2}, {0, 2, 3}} (by decide)
  have ho := hopt {0, 3} {{0, 1, 3}, {0, 2, 3}} (by decide)
  have ho0 := hopt ∅ {{0, 3}, {1}, {2}} (by decide)
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton] at h1 h2 ho ho0
  have r1 := (thm15_type_recursion C W (q16Of {1})).2 (by rw [q16Of_pty]; decide)
  have r2 := (thm15_type_recursion C W (q16Of {2})).2 (by rw [q16Of_pty]; decide)
  obtain ⟨hr1, hr2⟩ := (thm15_type_recursion C W (q16Of {0, 3})).1 (by rw [q16Of_pty]; decide)
  have r0 := ((thm15_type_recursion C W (q16Of ∅)).1 (by rw [q16Of_pty]; decide)).1
  have hr1_eq : classNimOne C W (q16Of {1}) = 2 := by
    rw [r1.1, Nat.mex_congr (by rw [h1, Set.image_pair, hM₁.1, hM₂.1])
      (ht := (Set.finite_singleton 1).insert 0)]
    exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ by rcases (by omega : k = 0 ∨
      k = 1) with rfl | rfl <;> simp⟩
  have hr2_eq : classNimOne C W (q16Of {2}) = 2 := by
    rw [r2.1, Nat.mex_congr (by rw [h2, Set.image_pair, hM₁.1, hM₃.1])
      (ht := (Set.finite_singleton 1).insert 0)]
    exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ by rcases (by omega : k = 0 ∨
      k = 1) with rfl | rfl <;> simp⟩
  have hro_z : classNimZero C W (q16Of {0, 3}) = 1 := by
    rw [hr1, Nat.mex_congr (by rw [ho, Set.image_pair, hM₂.2, hM₃.2, Set.pair_eq_singleton])
      (ht := Set.finite_singleton 0)]
    exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ by simp [Nat.lt_one_iff.mp hk]⟩
  have hro_o : classNimOne C W (q16Of {0, 3}) = 0 := by
    rw [hr2, Nat.mex_congr (by rw [ho, hro_z, Set.image_pair, hM₂.1, hM₃.1,
        Set.pair_eq_singleton, Set.union_self]) (ht := Set.finite_singleton 1)]
    exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  rw [r0, Nat.mex_congr (by
    rw [ho0]
    ext n; simp [hro_o, hr1_eq, hr2_eq]) (ht := (Set.finite_singleton 2).insert 0)]
  exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact Or.inl rfl⟩
end Example16

end Papers.arxiv_2512_06267
