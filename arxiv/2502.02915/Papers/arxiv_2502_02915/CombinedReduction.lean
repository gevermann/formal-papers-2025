module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Papers.arxiv_2502_02915.AutomorphismReduction
public import Papers.arxiv_2502_02915.GraphExamples
public import Papers.arxiv_2502_02915.SpectralAntisymmetry

import Mathlib.Tactic.FinCases

/-!
# Combined Spectral Antisymmetry and Automorphism Reduction (`T:red_counting_eulerian_combined`)

Formalizes Theorem `T:red_counting_eulerian_combined` (combining spectral antisymmetry under `γ_T`
with graph automorphism subgroups `H ≤ Γ.Aut`), a bowtie counterexample to the literal one-way
partition condition (`counterexample_red_counting_eulerian_combined_oneWay`), and Section 6.1
Example `E:red_anti` on `G₂` (`exampleG2_red_anti_table_and_half_sums`).

## Main declarations

* `canonicalElemPerm`, `combinedPermSubgroup`, `coTreeSubset`, `invariant_of_mem_autPermSubgroup`,
  `invariant_of_mem_combinedPermSubgroup`, `liftCombinedOrbitChain`: combined permutation group
  `⟨H, γ_T⟩ ≤ Equiv.Perm (Chain₁ Γ (ZMod 2))` and invariant orbit quotient lifting.
* `ec_eq_combined_full_orbit_trace`, `ec_eq_combined_orbit_reduction`: Theorem
  `T:red_counting_eulerian_combined` (all 6 identities for `i = 1, 2`).
* `counterexample_red_counting_eulerian_combined_oneWay`: `bowtieGraph` (`H = ⊥`) counterexample
  to the one-way partition condition on lines 905–906 and 909–910.
* `exampleG2BitChain`, `canonicalElem_exampleG2_eq`, `exampleG2_not_isBipartite`,
  `coTreeSupport_canonicalElem_exampleG2`, `exampleG2S1`, `exampleG2S2`,
  `exampleG2_red_anti_table_and_half_sums`: full verification of Example `E:red_anti` on `G₂`.

## Source correspondence

Source file: `CountingEuerian.tex`:
* Section 6.1 (`\label{E:red_anti}`, lines 721–746): `canonicalElem_exampleG2_eq`,
  `coTreeSupport_canonicalElem_exampleG2`, `exampleG2_red_anti_table_and_half_sums`.
* Section 6.2 (`\label{T:red_counting_eulerian_combined}`, lines 895–917):
  `combinedPermSubgroup`, `ec_eq_combined_orbit_reduction`,
  `counterexample_red_counting_eulerian_combined_oneWay`.

## Formalization Notes

* Lines 903–912 (`T:red_counting_eulerian_combined`): repeats the one-way partition condition from
  `T:red_anti`; `bowtieGraph` with `H = ⊥` falsifies lines 905–906 and 909–910
  (`counterexample_red_counting_eulerian_combined_oneWay`).
-/

public section

open scoped BigOperators Nat Papers.arxiv_2502_02915

namespace Papers.arxiv_2502_02915

open Complex Finset Matrix TauCeti TauCeti.SerreGraph

/-! ### Combined Permutations `⟨H, γ_T⟩` and Theorem `T:red_counting_eulerian_combined` -/

section CombinedTheorem

/-- Translation permutation `γ ↦ γ + γ_T` on `Chain₁ Γ (ZMod 2)`. -/
noncomputable def canonicalElemPerm (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (T : Γ.SpanningTree) : Equiv.Perm (Chain₁ Γ (ZMod 2)) :=
  Equiv.addRight (canonicalElem Γ T).1

@[simp] theorem canonicalElemPerm_apply (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (T : Γ.SpanningTree) (γ : Chain₁ Γ (ZMod 2)) :
    canonicalElemPerm Γ T γ = γ + (canonicalElem Γ T).1 := (rfl)

@[simp] theorem canonicalElemPerm_symm (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (T : Γ.SpanningTree) :
    (canonicalElemPerm Γ T).symm = canonicalElemPerm Γ T := by
  ext γ; dsimp [canonicalElemPerm]; rw [neg_chain₁_zmodTwo]

/-- Combined permutation group `⟨H, γ_T⟩ ≤ Equiv.Perm (Chain₁ Γ (ZMod 2))`. -/
noncomputable def combinedPermSubgroup (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (T : Γ.SpanningTree) (H : Subgroup Γ.Aut) :
    Subgroup (Equiv.Perm (Chain₁ Γ (ZMod 2))) :=
  autPermSubgroup Γ (ZMod 2) H ⊔ Subgroup.closure {canonicalElemPerm Γ T}

theorem combinedPermSubgroup_def (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (T : Γ.SpanningTree) (H : Subgroup Γ.Aut) :
    combinedPermSubgroup Γ T H =
      autPermSubgroup Γ (ZMod 2) H ⊔ Subgroup.closure {canonicalElemPerm Γ T} := (rfl)

/-- Co-tree subset `S ⊆ edgeSubmodChain Γ (coTreeEdges Γ T)` embedded into `Chain₁ Γ (ZMod 2)`. -/
abbrev coTreeSubset (Γ : SerreGraph) [DecidableEq Γ.E] (T : Γ.SpanningTree)
    (S : Finset (edgeSubmodChain Γ (coTreeEdges Γ T))) : Finset (Chain₁ Γ (ZMod 2)) :=
  S.map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_coTreeSubset_iff (Γ : SerreGraph) [DecidableEq Γ.E] (T : Γ.SpanningTree)
    (S : Finset (edgeSubmodChain Γ (coTreeEdges Γ T))) (γ : Chain₁ Γ (ZMod 2)) :
    γ ∈ coTreeSubset Γ T S ↔ ∃ x ∈ S, x.1 = γ := Finset.mem_map

/-- Invariance of `f` under `autPermSubgroup Γ (ZMod 2) H`. -/
theorem invariant_of_mem_autPermSubgroup {Γ : SerreGraph} {α : Type*} [DecidableEq Γ.E]
    (H : Subgroup Γ.Aut) (f : Chain₁ Γ (ZMod 2) → α)
    (hfAut : ∀ τ ∈ H, ∀ γ, f (autChainEquiv Γ (ZMod 2) τ γ) = f γ)
    {π : Equiv.Perm (Chain₁ Γ (ZMod 2))} (hπ : π ∈ autPermSubgroup Γ (ZMod 2) H)
    (γ : Chain₁ Γ (ZMod 2)) : f (π γ) = f γ := by
  obtain ⟨τ, hτ, rfl⟩ := (mem_autPermSubgroup_iff Γ (ZMod 2) H π).mp hπ
  exact hfAut τ hτ γ

/-- Invariance of `f` under `combinedPermSubgroup Γ T H`. -/
theorem invariant_of_mem_combinedPermSubgroup {Γ : SerreGraph} {α : Type*} (T : Γ.SpanningTree)
    [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge] (H : Subgroup Γ.Aut)
    (f : Chain₁ Γ (ZMod 2) → α)
    (hfAut : ∀ τ ∈ H, ∀ γ, f (autChainEquiv Γ (ZMod 2) τ γ) = f γ)
    (hfShift : ∀ γ, f (γ + (canonicalElem Γ T).1) = f γ)
    {π : Equiv.Perm (Chain₁ Γ (ZMod 2))} (hπ : π ∈ combinedPermSubgroup Γ T H)
    (γ : Chain₁ Γ (ZMod 2)) : f (π γ) = f γ := by
  revert γ; rw [combinedPermSubgroup_def, Subgroup.sup_eq_closure] at hπ
  induction hπ using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with hg | hg
    · exact invariant_of_mem_autPermSubgroup H f hfAut hg
    · rw [SetLike.mem_coe, Subgroup.mem_closure_singleton] at hg; obtain ⟨k, rfl⟩ := hg
      induction k using Int.induction_on with
      | zero => intro γ; simp
      | succ n ih =>
        intro γ; rw [_root_.zpow_add_one, Equiv.Perm.mul_apply, ih, canonicalElemPerm_apply,
          hfShift]
      | pred n ih =>
        intro γ
        rw [sub_eq_add_neg, add_comm (-(n : ℤ)), _root_.zpow_add, _root_.zpow_neg_one,
          Equiv.Perm.mul_apply]
        change f ((canonicalElemPerm Γ T).symm ((canonicalElemPerm Γ T ^ (-n : ℤ)) γ)) = f γ
        rw [canonicalElemPerm_symm, canonicalElemPerm_apply, hfShift, ih]
  | one => intro γ; rfl
  | mul g₁ g₂ _ _ ih₁ ih₂ => intro γ; rw [Equiv.Perm.mul_apply, ih₁, ih₂]
  | inv g _ ih =>
    intro γ; rw [← ih (g⁻¹ γ), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- Lifts a function invariant under `H` and `+ γ_T` to `RestrictedOrbitQuotient`. -/
noncomputable def liftCombinedOrbitChain {Γ : SerreGraph} (T : Γ.SpanningTree) [Fintype Γ.E]
    [DecidableEq Γ.E] [Fintype Γ.Edge] (H : Subgroup Γ.Aut) (S : Set (Chain₁ Γ (ZMod 2)))
    (f : Chain₁ Γ (ZMod 2) → ℂ)
    (hfAut : ∀ τ ∈ H, ∀ γ, f (autChainEquiv Γ (ZMod 2) τ γ) = f γ)
    (hfShift : ∀ γ, f (γ + (canonicalElem Γ T).1) = f γ) :
    RestrictedOrbitQuotient (combinedPermSubgroup Γ T H) S → ℂ :=
  Quotient.lift (fun γ : S => f γ.1) fun x y hxy => by
    obtain ⟨π, hπ, hy⟩ := (restrictedOrbitSetoid_rel_iff _ _ x y).mp hxy
    rw [← hy, invariant_of_mem_combinedPermSubgroup T H f hfAut hfShift hπ x.1]

@[simp] theorem liftCombinedOrbitChain_mk {Γ : SerreGraph} (T : Γ.SpanningTree) [Fintype Γ.E]
    [DecidableEq Γ.E] [Fintype Γ.Edge] (H : Subgroup Γ.Aut) (S : Set (Chain₁ Γ (ZMod 2)))
    (f : Chain₁ Γ (ZMod 2) → ℂ)
    (hfAut : ∀ τ ∈ H, ∀ γ, f (autChainEquiv Γ (ZMod 2) τ γ) = f γ)
    (hfShift : ∀ γ, f (γ + (canonicalElem Γ T).1) = f γ) (γ : S) :
    liftCombinedOrbitChain T H S f hfAut hfShift (Quotient.mk _ γ) = f γ.1 := (rfl)

theorem sum_coTreeSubset_eq (Γ : SerreGraph) [DecidableEq Γ.E] (T : Γ.SpanningTree)
    (S : Finset (edgeSubmodChain Γ (coTreeEdges Γ T))) (f : Chain₁ Γ (ZMod 2) → ℂ) :
    (∑ γ ∈ S, f γ.1) = ∑ γ : (coTreeSubset Γ T S : Set (Chain₁ Γ (ZMod 2))), f γ.1 := by
  erw [Finset.sum_coe_sort (coTreeSubset Γ T S) f]
  rw [coTreeSubset, Finset.sum_map]; rfl

theorem signed_edgeTrace_aut (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] [Fintype Γ.Edge] (τ : Γ.Aut) (γ : Chain₁ Γ (ZMod 2)) :
    (-1 : ℂ) ^ (sigmaZModTwo Γ (autChainEquiv Γ (ZMod 2) τ γ)).val *
        ((twistedEdgeAdjZModTwo Γ (autChainEquiv Γ (ZMod 2) τ γ)) ^ Fintype.card Γ.Edge).trace =
      (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
        ((twistedEdgeAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace := by
  rw [sigmaZModTwo_autChainEquiv, trace_twistedEdgeAdjZModTwo_aut_pow]

theorem signed_vertexTrace_aut (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] [Fintype Γ.Edge] (τ : Γ.Aut) (γ : Chain₁ Γ (ZMod 2)) :
    (-1 : ℂ) ^ (sigmaZModTwo Γ (autChainEquiv Γ (ZMod 2) τ γ)).val *
        ((twistedVertexAdjZModTwo Γ (autChainEquiv Γ (ZMod 2) τ γ)) ^
          Fintype.card Γ.Edge).trace =
      (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
        ((twistedVertexAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace := by
  rw [sigmaZModTwo_autChainEquiv, trace_twistedVertexAdjZModTwo_aut_pow]

/-- Full-co-tree `⟨H, γ_T⟩`-orbit trace formula (`T:red_counting_eulerian_combined`,
lines 907–908). -/
theorem ec_eq_combined_full_orbit_trace (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] (heul : Nonempty (EulerianCircuit Γ))
    (hm : 1 ≤ Fintype.card Γ.Edge) (T : Γ.SpanningTree) (H : Subgroup Γ.Aut) :
    let P := combinedPermSubgroup Γ T H
    let S : Set (Chain₁ Γ (ZMod 2)) := edgeSubmodChain Γ (coTreeEdges Γ T)
    (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
        ∑ q : RestrictedOrbitQuotient P S, ((orbitClassFinset P S q).card : ℂ) *
          liftCombinedOrbitChain T H S (fun γ => (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
              ((twistedEdgeAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace)
            (fun τ _ => signed_edgeTrace_aut Γ τ)
            (signed_trace_add_canonicalElem_edge Γ heul T) q ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
        ∑ q : RestrictedOrbitQuotient P S, ((orbitClassFinset P S q).card : ℂ) *
          liftCombinedOrbitChain T H S (fun γ => (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
              ((twistedVertexAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace)
            (fun τ _ => signed_vertexTrace_aut Γ τ)
            (signed_trace_add_canonicalElem_vertex Γ heul T) q := by
  refine ⟨(ec_eq_trace_twistedEdgeAdjZModTwo Γ heul hm T).trans (congrArg _ ?_),
    (ec_eq_trace_twistedVertexAdjZModTwo Γ heul hm T).trans (congrArg _ ?_)⟩
  · exact sum_restrictedOrbitQuotient_const (combinedPermSubgroup Γ T H)
      (edgeSubmodChain Γ (coTreeEdges Γ T)) _ fun x y hxy => by
        obtain ⟨π, hπ, hy⟩ := (restrictedOrbitSetoid_rel_iff _ _ x y).mp hxy
        rw [← hy]
        exact (invariant_of_mem_combinedPermSubgroup T H
          (fun γ => (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
            ((twistedEdgeAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace)
          (fun τ _ => signed_edgeTrace_aut Γ τ)
          (signed_trace_add_canonicalElem_edge Γ heul T) hπ x.1).symm
  · exact sum_restrictedOrbitQuotient_const (combinedPermSubgroup Γ T H)
      (edgeSubmodChain Γ (coTreeEdges Γ T)) _ fun x y hxy => by
        obtain ⟨π, hπ, hy⟩ := (restrictedOrbitSetoid_rel_iff _ _ x y).mp hxy
        rw [← hy]
        exact (invariant_of_mem_combinedPermSubgroup T H
          (fun γ => (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
            ((twistedVertexAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace)
          (fun τ _ => signed_vertexTrace_aut Γ τ)
          (signed_trace_add_canonicalElem_vertex Γ heul T) hπ x.1).symm

/-- **Theorem `T:red_counting_eulerian_combined`** (all 6 identities for `i = 1, 2`):
combined spectral antisymmetry and automorphism orbit reductions for `ec(Γ)`. -/
theorem ec_eq_combined_orbit_reduction (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] (hnbip : ¬Γ.toGraph.IsBipartite)
    (heul : Nonempty (EulerianCircuit Γ)) (hm : 1 ≤ Fintype.card Γ.Edge) (T : Γ.SpanningTree)
    (H : Subgroup Γ.Aut) {S₁ S₂ : Finset (edgeSubmodChain Γ (coTreeEdges Γ T))}
    (hdisj : Disjoint S₁ S₂) (huniv : S₁ ∪ S₂ = Finset.univ)
    (hpart : ∀ γ : edgeSubmodChain Γ (coTreeEdges Γ T), γ ∈ S₁ ↔ γ + canonicalElem Γ T ∈ S₂) :
    let PH := autPermSubgroup Γ (ZMod 2) H
    let PC := combinedPermSubgroup Γ T H
    let M₂ : Set (Chain₁ Γ (ZMod 2)) := edgeSubmodChain Γ (coTreeEdges Γ T)
    let U₁ : Set (Chain₁ Γ (ZMod 2)) := coTreeSubset Γ T S₁
    let U₂ : Set (Chain₁ Γ (ZMod 2)) := coTreeSubset Γ T S₂
    let fW : Chain₁ Γ (ZMod 2) → ℂ := fun γ => (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
      ((twistedEdgeAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace
    let fA : Chain₁ Γ (ZMod 2) → ℂ := fun γ => (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
      ((twistedVertexAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace
    (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ q : RestrictedOrbitQuotient PH U₁, ((orbitClassFinset PH U₁ q).card : ℂ) *
          liftOrbitChain H U₁ fW (fun τ _ => signed_edgeTrace_aut Γ τ) q ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ q : RestrictedOrbitQuotient PH U₁, ((orbitClassFinset PH U₁ q).card : ℂ) *
          liftOrbitChain H U₁ fA (fun τ _ => signed_vertexTrace_aut Γ τ) q ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ q : RestrictedOrbitQuotient PH U₂, ((orbitClassFinset PH U₂ q).card : ℂ) *
          liftOrbitChain H U₂ fW (fun τ _ => signed_edgeTrace_aut Γ τ) q ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ q : RestrictedOrbitQuotient PH U₂, ((orbitClassFinset PH U₂ q).card : ℂ) *
          liftOrbitChain H U₂ fA (fun τ _ => signed_vertexTrace_aut Γ τ) q ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
        ∑ q : RestrictedOrbitQuotient PC M₂, ((orbitClassFinset PC M₂ q).card : ℂ) *
          liftCombinedOrbitChain T H M₂ fW (fun τ _ => signed_edgeTrace_aut Γ τ)
            (signed_trace_add_canonicalElem_edge Γ heul T) q ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
        ∑ q : RestrictedOrbitQuotient PC M₂, ((orbitClassFinset PC M₂ q).card : ℂ) *
          liftCombinedOrbitChain T H M₂ fA (fun τ _ => signed_vertexTrace_aut Γ τ)
            (signed_trace_add_canonicalElem_vertex Γ heul T) q ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ q : RestrictedOrbitQuotient PC U₁, ((orbitClassFinset PC U₁ q).card : ℂ) *
          liftCombinedOrbitChain T H U₁ fW (fun τ _ => signed_edgeTrace_aut Γ τ)
            (signed_trace_add_canonicalElem_edge Γ heul T) q ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ q : RestrictedOrbitQuotient PC U₁, ((orbitClassFinset PC U₁ q).card : ℂ) *
          liftCombinedOrbitChain T H U₁ fA (fun τ _ => signed_vertexTrace_aut Γ τ)
            (signed_trace_add_canonicalElem_vertex Γ heul T) q ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ q : RestrictedOrbitQuotient PC U₂, ((orbitClassFinset PC U₂ q).card : ℂ) *
          liftCombinedOrbitChain T H U₂ fW (fun τ _ => signed_edgeTrace_aut Γ τ)
            (signed_trace_add_canonicalElem_edge Γ heul T) q ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ q : RestrictedOrbitQuotient PC U₂, ((orbitClassFinset PC U₂ q).card : ℂ) *
          liftCombinedOrbitChain T H U₂ fA (fun τ _ => signed_vertexTrace_aut Γ τ)
            (signed_trace_add_canonicalElem_vertex Γ heul T) q := by
  intro PH PC M₂ U₁ U₂ fW fA
  obtain ⟨hW₁, hW₂⟩ := ec_eq_trace_half_sum_edge Γ hnbip heul hm T hdisj huniv hpart
  obtain ⟨hA₁, hA₂⟩ := ec_eq_trace_half_sum_vertex Γ hnbip heul hm T hdisj huniv hpart
  obtain ⟨hFC₁, hFC₂⟩ := ec_eq_combined_full_orbit_trace Γ heul hm T H
  have grpH (S : Finset (edgeSubmodChain Γ (coTreeEdges Γ T)))
      (f : Chain₁ Γ (ZMod 2) → ℂ) (hf : ∀ τ ∈ H, ∀ γ, f (autChainEquiv Γ (ZMod 2) τ γ) = f γ) :
      (∑ γ ∈ S, f γ.1) = ∑ q : RestrictedOrbitQuotient PH (coTreeSubset Γ T S),
        ((orbitClassFinset PH (coTreeSubset Γ T S) q).card : ℂ) *
          liftOrbitChain H (coTreeSubset Γ T S) f hf q := by
    rw [sum_coTreeSubset_eq Γ T S f,
      sum_restrictedOrbitQuotient_const PH (coTreeSubset Γ T S) (fun x => f x.1) fun x y hxy => by
        obtain ⟨τ, hτ, hy⟩ := (restrictedOrbitSetoid_autPermSubgroup_iff Γ (ZMod 2) H _ x y).mp hxy
        rw [← hy, hf τ hτ x.1]]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1; induction q using Quotient.ind with | _ x => exact (liftOrbitChain_mk _ _ f hf x).symm
  have grpC (S : Finset (edgeSubmodChain Γ (coTreeEdges Γ T)))
      (f : Chain₁ Γ (ZMod 2) → ℂ)
      (hfAut : ∀ τ ∈ H, ∀ γ, f (autChainEquiv Γ (ZMod 2) τ γ) = f γ)
      (hfShift : ∀ γ, f (γ + (canonicalElem Γ T).1) = f γ) :
      (∑ γ ∈ S, f γ.1) = ∑ q : RestrictedOrbitQuotient PC (coTreeSubset Γ T S),
        ((orbitClassFinset PC (coTreeSubset Γ T S) q).card : ℂ) *
          liftCombinedOrbitChain T H (coTreeSubset Γ T S) f hfAut hfShift q := by
    rw [sum_coTreeSubset_eq Γ T S f]
    exact sum_restrictedOrbitQuotient_const PC (coTreeSubset Γ T S) (fun x => f x.1)
      fun x y hxy => by
        obtain ⟨π, hπ, hy⟩ := (restrictedOrbitSetoid_rel_iff _ _ x y).mp hxy
        rw [← hy, invariant_of_mem_combinedPermSubgroup T H f hfAut hfShift hπ x.1]
  refine ⟨hW₁.trans (congrArg _ (grpH S₁ fW fun τ _ => signed_edgeTrace_aut Γ τ)),
    hA₁.trans (congrArg _ (grpH S₁ fA fun τ _ => signed_vertexTrace_aut Γ τ)),
    hW₂.trans (congrArg _ (grpH S₂ fW fun τ _ => signed_edgeTrace_aut Γ τ)),
    hA₂.trans (congrArg _ (grpH S₂ fA fun τ _ => signed_vertexTrace_aut Γ τ)),
    hFC₁, hFC₂,
    hW₁.trans (congrArg _ (grpC S₁ fW (fun τ _ => signed_edgeTrace_aut Γ τ)
      (signed_trace_add_canonicalElem_edge Γ heul T))),
    hA₁.trans (congrArg _ (grpC S₁ fA (fun τ _ => signed_vertexTrace_aut Γ τ)
      (signed_trace_add_canonicalElem_vertex Γ heul T))),
    hW₂.trans (congrArg _ (grpC S₂ fW (fun τ _ => signed_edgeTrace_aut Γ τ)
      (signed_trace_add_canonicalElem_edge Γ heul T))),
    hA₂.trans (congrArg _ (grpC S₂ fA (fun τ _ => signed_vertexTrace_aut Γ τ)
      (signed_trace_add_canonicalElem_vertex Γ heul T)))⟩

/-- Bowtie counterexample (`H = ⊥`) showing all half-sum formulas in
`T:red_counting_eulerian_combined` (lines 905–906 and 909–910) fail under the literal one-way
partition condition (`if γ ∈ S₁, then γ + γ_T ∈ S₂`). -/
theorem counterexample_red_counting_eulerian_combined_oneWay :
    let d4 : bowtieGraph.E := (4 : Fin 12)
    let e12 : edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph bowtieSpanningTree) :=
      ⟨edgeDartChain bowtieGraph (bowtieGraph.edge d4), by
        have ⟨w, hw⟩ := counterexample_red_anti_oneWay_partition.2.2.2.2.2.2.2.2.1
        have hval : w.1 = edgeDartChain bowtieGraph (bowtieGraph.edge d4) :=
          congrArg Subtype.val (Finset.mem_singleton.mp hw)
        rw [← hval]; exact w.2⟩
    let S₁ : Finset (edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph bowtieSpanningTree)) :=
      {e12}
    let S₂ : Finset (edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph bowtieSpanningTree)) :=
      Finset.univ \ S₁
    let PH := autPermSubgroup bowtieGraph (ZMod 2) (⊥ : Subgroup bowtieGraph.Aut)
    let PC := combinedPermSubgroup bowtieGraph bowtieSpanningTree (⊥ : Subgroup bowtieGraph.Aut)
    let U₁ : Set (Chain₁ bowtieGraph (ZMod 2)) := coTreeSubset bowtieGraph bowtieSpanningTree S₁
    let U₂ : Set (Chain₁ bowtieGraph (ZMod 2)) := coTreeSubset bowtieGraph bowtieSpanningTree S₂
    let fW : Chain₁ bowtieGraph (ZMod 2) → ℂ := fun γ =>
      (-1 : ℂ) ^ (sigmaZModTwo bowtieGraph γ).val *
        ((twistedEdgeAdjZModTwo bowtieGraph γ) ^ Fintype.card bowtieGraph.Edge).trace
    let fA : Chain₁ bowtieGraph (ZMod 2) → ℂ := fun γ =>
      (-1 : ℂ) ^ (sigmaZModTwo bowtieGraph γ).val *
        ((twistedVertexAdjZModTwo bowtieGraph γ) ^ Fintype.card bowtieGraph.Edge).trace
    bowtieGraph.Connected ∧ bowtieGraph.toGraph.Simple ∧ ¬bowtieGraph.toGraph.IsBipartite ∧
      Nonempty (EulerianCircuit bowtieGraph) ∧
      Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.univ ∧ S₁.Nonempty ∧ S₂.Nonempty ∧
      (∀ γ, γ ≠ γ + canonicalElem bowtieGraph bowtieSpanningTree) ∧
      (∀ γ ∈ S₁, γ + canonicalElem bowtieGraph bowtieSpanningTree ∈ S₂) ∧
      (ec bowtieGraph : ℂ) ≠ 1 / ((Fintype.card bowtieGraph.Edge : ℂ) *
        (2 : ℂ) ^ (genus bowtieGraph - 1)) * ∑ q : RestrictedOrbitQuotient PH U₁,
          ((orbitClassFinset PH U₁ q).card : ℂ) *
            liftOrbitChain ⊥ U₁ fW (fun τ _ => signed_edgeTrace_aut bowtieGraph τ) q ∧
      (ec bowtieGraph : ℂ) ≠ 1 / ((Fintype.card bowtieGraph.Edge : ℂ) *
        (2 : ℂ) ^ (genus bowtieGraph - 1)) * ∑ q : RestrictedOrbitQuotient PH U₂,
          ((orbitClassFinset PH U₂ q).card : ℂ) *
            liftOrbitChain ⊥ U₂ fW (fun τ _ => signed_edgeTrace_aut bowtieGraph τ) q ∧
      (ec bowtieGraph : ℂ) ≠ 1 / ((Fintype.card bowtieGraph.Edge : ℂ) *
        (2 : ℂ) ^ (genus bowtieGraph - 1)) * ∑ q : RestrictedOrbitQuotient PH U₁,
          ((orbitClassFinset PH U₁ q).card : ℂ) *
            liftOrbitChain ⊥ U₁ fA (fun τ _ => signed_vertexTrace_aut bowtieGraph τ) q ∧
      (ec bowtieGraph : ℂ) ≠ 1 / ((Fintype.card bowtieGraph.Edge : ℂ) *
        (2 : ℂ) ^ (genus bowtieGraph - 1)) * ∑ q : RestrictedOrbitQuotient PH U₂,
          ((orbitClassFinset PH U₂ q).card : ℂ) *
            liftOrbitChain ⊥ U₂ fA (fun τ _ => signed_vertexTrace_aut bowtieGraph τ) q ∧
      (∀ (heul : Nonempty (EulerianCircuit bowtieGraph)),
        (ec bowtieGraph : ℂ) ≠ 1 / ((Fintype.card bowtieGraph.Edge : ℂ) *
          (2 : ℂ) ^ (genus bowtieGraph - 1)) * ∑ q : RestrictedOrbitQuotient PC U₁,
            ((orbitClassFinset PC U₁ q).card : ℂ) *
              liftCombinedOrbitChain bowtieSpanningTree ⊥ U₁ fW
                (fun τ _ => signed_edgeTrace_aut bowtieGraph τ)
                (signed_trace_add_canonicalElem_edge bowtieGraph heul bowtieSpanningTree) q ∧
        (ec bowtieGraph : ℂ) ≠ 1 / ((Fintype.card bowtieGraph.Edge : ℂ) *
          (2 : ℂ) ^ (genus bowtieGraph - 1)) * ∑ q : RestrictedOrbitQuotient PC U₂,
            ((orbitClassFinset PC U₂ q).card : ℂ) *
              liftCombinedOrbitChain bowtieSpanningTree ⊥ U₂ fW
                (fun τ _ => signed_edgeTrace_aut bowtieGraph τ)
                (signed_trace_add_canonicalElem_edge bowtieGraph heul bowtieSpanningTree) q ∧
        (ec bowtieGraph : ℂ) ≠ 1 / ((Fintype.card bowtieGraph.Edge : ℂ) *
          (2 : ℂ) ^ (genus bowtieGraph - 1)) * ∑ q : RestrictedOrbitQuotient PC U₁,
            ((orbitClassFinset PC U₁ q).card : ℂ) *
              liftCombinedOrbitChain bowtieSpanningTree ⊥ U₁ fA
                (fun τ _ => signed_vertexTrace_aut bowtieGraph τ)
                (signed_trace_add_canonicalElem_vertex bowtieGraph heul bowtieSpanningTree) q ∧
        (ec bowtieGraph : ℂ) ≠ 1 / ((Fintype.card bowtieGraph.Edge : ℂ) *
          (2 : ℂ) ^ (genus bowtieGraph - 1)) * ∑ q : RestrictedOrbitQuotient PC U₂,
            ((orbitClassFinset PC U₂ q).card : ℂ) *
              liftCombinedOrbitChain bowtieSpanningTree ⊥ U₂ fA
                (fun τ _ => signed_vertexTrace_aut bowtieGraph τ)
                (signed_trace_add_canonicalElem_vertex bowtieGraph heul bowtieSpanningTree) q) := by
  intro d4 e12 S₁ S₂ PH PC U₁ U₂ fW fA
  obtain ⟨hc, hs, hnb, heul, _, _, hdisj, huniv, hs1, hs2, hneq, hone, hn1, hn2, hn3, hn4⟩ :=
    counterexample_red_anti_oneWay_partition
  have redH (S : Finset (edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph bowtieSpanningTree)))
      (f : Chain₁ bowtieGraph (ZMod 2) → ℂ)
      (hf : ∀ τ ∈ (⊥ : Subgroup bowtieGraph.Aut), ∀ γ,
        f (autChainEquiv bowtieGraph (ZMod 2) τ γ) = f γ) :
      (∑ q : RestrictedOrbitQuotient PH (coTreeSubset bowtieGraph bowtieSpanningTree S),
        ((orbitClassFinset PH (coTreeSubset bowtieGraph bowtieSpanningTree S) q).card : ℂ) *
          liftOrbitChain ⊥ (coTreeSubset bowtieGraph bowtieSpanningTree S) f hf q) =
      ∑ γ ∈ S, f γ.1 := by
    symm
    rw [sum_coTreeSubset_eq, sum_restrictedOrbitQuotient_const PH
      (coTreeSubset bowtieGraph bowtieSpanningTree S) (fun x => f x.1) fun x y hxy => by
        obtain ⟨τ, hτ, hy⟩ :=
          (restrictedOrbitSetoid_autPermSubgroup_iff bowtieGraph (ZMod 2) ⊥ _ x y).mp hxy
        rw [← hy, hf τ hτ x.1]]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1; induction q using Quotient.ind with | _ x => exact (liftOrbitChain_mk _ _ f hf x).symm
  have redC (S : Finset (edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph bowtieSpanningTree)))
      (f : Chain₁ bowtieGraph (ZMod 2) → ℂ)
      (hfAut : ∀ τ ∈ (⊥ : Subgroup bowtieGraph.Aut), ∀ γ,
        f (autChainEquiv bowtieGraph (ZMod 2) τ γ) = f γ)
      (hfShift : ∀ γ, f (γ + (canonicalElem bowtieGraph bowtieSpanningTree).1) = f γ) :
      (∑ q : RestrictedOrbitQuotient PC (coTreeSubset bowtieGraph bowtieSpanningTree S),
        ((orbitClassFinset PC (coTreeSubset bowtieGraph bowtieSpanningTree S) q).card : ℂ) *
          liftCombinedOrbitChain bowtieSpanningTree ⊥
            (coTreeSubset bowtieGraph bowtieSpanningTree S) f hfAut hfShift q) =
      ∑ γ ∈ S, f γ.1 := by
    rw [sum_coTreeSubset_eq]
    exact (sum_restrictedOrbitQuotient_const PC (coTreeSubset bowtieGraph bowtieSpanningTree S)
      (fun x => f x.1) fun x y hxy => by
        obtain ⟨π, hπ, hy⟩ := (restrictedOrbitSetoid_rel_iff _ _ x y).mp hxy
        rw [← hy, invariant_of_mem_combinedPermSubgroup bowtieSpanningTree ⊥ f hfAut hfShift hπ x.1]
        ).symm
  refine ⟨hc, hs, hnb, heul, hdisj, huniv, hs1, hs2, hneq, hone,
    by rw [redH S₁ fW]; exact hn1, by rw [redH S₂ fW]; exact hn2,
    by rw [redH S₁ fA]; exact hn3, by rw [redH S₂ fA]; exact hn4,
    fun heul' => ⟨by rw [redC S₁ fW]; exact hn1, by rw [redC S₂ fW]; exact hn2,
      by rw [redC S₁ fA]; exact hn3, by rw [redC S₂ fA]; exact hn4⟩⟩

end CombinedTheorem

/-! ### Section 6.1, Example `E:red_anti`: Spectral Antisymmetry on `G₂` -/

section RedAntiExample

/-- Bitmask equivalence `Fin 32 ≃ M_2(E^c(T))` on `exampleG2`. -/
noncomputable abbrev exampleG2BitChain :
    Fin 32 ≃ edgeSubmodChain exampleG2 (coTreeEdges exampleG2 exampleG2Tree) :=
  coTreeBitChain hExampleG2Orientation exampleG2Tree exampleG2CoEquiv exampleG2BitEquiv

theorem exampleG2BitChain_coord (x : Fin 32) (j : Fin 5) :
    chain₁ZModTwoEquivEdge exampleG2 (exampleG2BitChain x).1
        (exampleG2.edge (exampleG2CoEquiv j).1) =
      exampleG2BitEquiv x j :=
  coTreeBitChain_coord hExampleG2Orientation exampleG2Tree exampleG2CoEquiv exampleG2BitEquiv x j

private theorem g2Tree_path_len1 (d : exampleG2.E) (hd : d ∈ exampleG2Tree.darts) :
    (@Quiver.Path.length _ exampleG2.toQuiver _ _
      (exampleG2Tree.path (exampleG2.src d) (exampleG2.tgt d))) = 1 := by
  let _ : Quiver exampleG2.V := exampleG2.toQuiver
  rw [exampleG2Tree.path_src_tgt hd]; simp [Quiver.Hom.toPath]

private theorem g2Tree_path_len2 (d₁ d₂ : exampleG2.E) (h1 : d₁ ∈ exampleG2Tree.darts)
    (h2 : d₂ ∈ exampleG2Tree.darts) (hm : exampleG2.tgt d₁ = exampleG2.src d₂)
    (hnr : d₂ ≠ exampleG2.rev d₁) :
    (@Quiver.Path.length _ exampleG2.toQuiver _ _
      (exampleG2Tree.path (exampleG2.src d₁) (exampleG2.tgt d₂))) = 2 := by
  let _ : Quiver exampleG2.V := exampleG2.toQuiver
  let f₁ : @Quiver.Hom _ exampleG2.toQuiver (exampleG2.src d₁) (exampleG2.tgt d₁) := ⟨d₁, rfl, rfl⟩
  let f₂ : @Quiver.Hom _ exampleG2.toQuiver (exampleG2.tgt d₁) (exampleG2.tgt d₂) :=
    ⟨d₂, hm.symm, rfl⟩
  have hp : f₁.toPath.cons f₂ = exampleG2Tree.path (exampleG2.src d₁) (exampleG2.tgt d₂) :=
    exampleG2Tree.eq_path ((Path.isReduced_cons_cons _ .nil _ _).mpr
      ⟨Path.isReduced_toPath _ _, hnr⟩) fun d hd => by
        rw [Path.darts_cons, Path.darts_toPath] at hd
        exact (List.mem_append.mp hd).elim (fun h => List.mem_singleton.mp h ▸ h1)
          (fun h => List.mem_singleton.mp h ▸ h2)
  rw [← hp]; rfl

private theorem g2Tree_mem_darts_iff (d : Fin 16) :
    (d : exampleG2.E) ∈ exampleG2Tree.darts ↔ d.1 % 8 = 0 ∨ d.1 % 8 = 1 ∨ d.1 % 8 = 3 :=
  mem_exampleG2Tree_darts_iff d

/-- On `G₂`, the canonical element `γ_T ∈ M_2(E^c(T))` is `e₄ + e₅ + e₆ + e₇` (mask `30`). -/
theorem canonicalElem_exampleG2_eq :
    canonicalElem exampleG2 exampleG2Tree = exampleG2BitChain 30 := by
  apply Subtype.ext; apply (chain₁ZModTwoEquivEdge exampleG2).injective; ext q
  obtain ⟨e, rfl⟩ := (orientationEdgeEquiv exampleG2 hExampleG2Orientation).surjective q
  have htree (d : exampleG2.E) (hd : d ∈ exampleG2Tree.darts) :
      chain₁ZModTwoEquivEdge exampleG2 (canonicalElem exampleG2 exampleG2Tree).1
          (exampleG2.edge d) =
        chain₁ZModTwoEquivEdge exampleG2 (exampleG2BitChain 30).1 (exampleG2.edge d) := by
    rw [chain₁ZModTwoEquivEdge_canonicalElem_of_mem exampleG2 exampleG2Tree hd]
    exact ((mem_edgeSubmodChain_iff exampleG2 (coTreeEdges exampleG2 exampleG2Tree)
      (exampleG2BitChain 30).1).mp (exampleG2BitChain 30).2 (exampleG2.edge d)
      (by simp [hd])).symm
  have hco (j : Fin 5) (d : Fin 16) (hd : (exampleG2CoEquiv j).1 = d) :
      chain₁ZModTwoEquivEdge exampleG2 (exampleG2BitChain 30).1 (exampleG2.edge d) =
        exampleG2BitEquiv 30 j :=
    hd ▸ exampleG2BitChain_coord 30 j
  have hlen1 (d d' : exampleG2.E) (hd' : d' ∈ exampleG2Tree.darts)
      (hs : exampleG2.src d = exampleG2.src d') (ht : exampleG2.tgt d = exampleG2.tgt d') :
      @Quiver.Path.length _ exampleG2.toQuiver _ _
        (exampleG2Tree.path (exampleG2.src d) (exampleG2.tgt d)) = 1 := by
    rw [hs, ht]; exact g2Tree_path_len1 d' hd'
  have hlen2 (d d₁ d₂ : exampleG2.E) (h1 : d₁ ∈ exampleG2Tree.darts)
      (h2 : d₂ ∈ exampleG2Tree.darts) (hm : exampleG2.tgt d₁ = exampleG2.src d₂)
      (hnr : d₂ ≠ exampleG2.rev d₁) (hs : exampleG2.src d = exampleG2.src d₁)
      (ht : exampleG2.tgt d = exampleG2.tgt d₂) :
      @Quiver.Path.length _ exampleG2.toQuiver _ _
        (exampleG2Tree.path (exampleG2.src d) (exampleG2.tgt d)) = 2 := by
    rw [hs, ht]; exact g2Tree_path_len2 d₁ d₂ h1 h2 hm hnr
  have hm0 : (0 : Fin 16) ∈ exampleG2Tree.darts := (g2Tree_mem_darts_iff 0).mpr (by decide)
  have hm1 : (1 : Fin 16) ∈ exampleG2Tree.darts := (g2Tree_mem_darts_iff 1).mpr (by decide)
  have hm3 : (3 : Fin 16) ∈ exampleG2Tree.darts := (g2Tree_mem_darts_iff 3).mpr (by decide)
  have hm8 : (8 : Fin 16) ∈ exampleG2Tree.darts := (g2Tree_mem_darts_iff 8).mpr (by decide)
  have hm9 : (9 : Fin 16) ∈ exampleG2Tree.darts := (g2Tree_mem_darts_iff 9).mpr (by decide)
  have hm11 : (11 : Fin 16) ∈ exampleG2Tree.darts := (g2Tree_mem_darts_iff 11).mpr (by decide)
  rw [orientationEdgeEquiv_apply]
  rcases e with ⟨(d : Fin 16), hd⟩
  rw [mem_exampleG2Orientation_iff] at hd
  have hlt : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by
    fin_cases d <;> simp at hd ⊢
  rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact htree 0 hm0
  · exact htree 1 hm1
  · rw [chain₁ZModTwoEquivEdge_canonicalElem_edge,
      hlen1 _ 9 hm9 (by dsimp; decide) (by dsimp; decide),
      hco 0 2 (exampleG2CoEquiv_val 0)]
    decide
  · exact htree 3 hm3
  · rw [chain₁ZModTwoEquivEdge_canonicalElem_edge,
      hlen2 _ 0 9 hm0 hm9 (by decide) (by decide) (by dsimp; decide) (by dsimp; decide),
      hco 1 4 (exampleG2CoEquiv_val 1)]
    decide
  · rw [chain₁ZModTwoEquivEdge_canonicalElem_edge,
      hlen2 _ 11 8 hm11 hm8 (by decide) (by decide) (by dsimp; decide) (by dsimp; decide),
      hco 2 5 (exampleG2CoEquiv_val 2)]
    decide
  · rw [chain₁ZModTwoEquivEdge_canonicalElem_edge,
      hlen2 _ 11 8 hm11 hm8 (by decide) (by decide) (by dsimp; decide) (by dsimp; decide),
      hco 3 6 (exampleG2CoEquiv_val 3)]
    decide
  · rw [chain₁ZModTwoEquivEdge_canonicalElem_edge,
      hlen2 _ 1 3 hm1 hm3 (by decide) (by decide) (by dsimp; decide) (by dsimp; decide),
      hco 4 7 (exampleG2CoEquiv_val 4)]
    decide

/-- `G₂` is non-bipartite (`L:bipartite`). -/
theorem exampleG2_not_isBipartite : ¬ exampleG2.toGraph.IsBipartite := by
  intro hbip
  have hc := ((tfae_canonicalElem_bipartite exampleG2 exampleG2Tree).out 3 1).mp hbip
  rw [canonicalElem_exampleG2_eq] at hc
  have h0 : exampleG2BitChain 0 = 0 := by
    apply Subtype.ext; apply (chain₁ZModTwoEquivEdge exampleG2).injective; ext q
    obtain ⟨e, rfl⟩ := (orientationEdgeEquiv exampleG2 hExampleG2Orientation).surjective q
    rw [orientationEdgeEquiv_apply, Submodule.coe_zero, LinearEquiv.map_zero, Pi.zero_apply]
    by_cases hmem : e.1 ∈ exampleG2Tree.darts
    · exact (mem_edgeSubmodChain_iff exampleG2 (coTreeEdges exampleG2 exampleG2Tree)
        (exampleG2BitChain 0).1).mp (exampleG2BitChain 0).2 (exampleG2.edge e.1) (by simp [hmem])
    · let j := exampleG2CoEquiv.symm ⟨e.1, Set.mem_sdiff_of_mem e.2 hmem⟩
      have heq : e.1 = (exampleG2CoEquiv j).1 :=
        congrArg Subtype.val
          (exampleG2CoEquiv.apply_symm_apply ⟨e.1, Set.mem_sdiff_of_mem e.2 hmem⟩).symm
      rw [heq, exampleG2BitChain_coord 0 j]
      exact (by decide : ∀ k : Fin 5, exampleG2BitEquiv 0 k = 0) j
  exact (by decide : (30 : Fin 32) ≠ 0) (exampleG2BitChain.injective (hc.trans h0.symm))

private theorem exampleG2BitChain_add (x y : Fin 32) :
    exampleG2BitChain x + exampleG2BitChain y =
      exampleG2BitChain ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow (n := 5) x.2 y.2⟩ := by
  apply Subtype.ext; apply (chain₁ZModTwoEquivEdge exampleG2).injective; ext q
  obtain ⟨e, rfl⟩ := (orientationEdgeEquiv exampleG2 hExampleG2Orientation).surjective q
  rw [orientationEdgeEquiv_apply, Submodule.coe_add, map_add, Pi.add_apply]
  by_cases hmem : e.1 ∈ exampleG2Tree.darts
  · have h0 := fun z : Fin 32 =>
      (mem_edgeSubmodChain_iff exampleG2 (coTreeEdges exampleG2 exampleG2Tree)
        (exampleG2BitChain z).1).mp (exampleG2BitChain z).2 (exampleG2.edge e.1) (by simp [hmem])
    rw [h0 x, h0 y, h0, add_zero]
  · let j := exampleG2CoEquiv.symm ⟨e.1, Set.mem_sdiff_of_mem e.2 hmem⟩
    have heq : e.1 = (exampleG2CoEquiv j).1 :=
      congrArg Subtype.val
        (exampleG2CoEquiv.apply_symm_apply ⟨e.1, Set.mem_sdiff_of_mem e.2 hmem⟩).symm
    rw [heq, exampleG2BitChain_coord x j, exampleG2BitChain_coord y j,
      exampleG2BitChain_coord _ j]
    exact (by decide : ∀ (a b : Fin 32) (k : Fin 5),
      exampleG2BitEquiv a k + exampleG2BitEquiv b k =
        exampleG2BitEquiv ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 5) a.2 b.2⟩ k) x y j

/-- Support of `γ_T` on `G₂` is `{e₄, e₅, e₆, e₇}` with cardinality `4` (even, matching `|E|=8`). -/
theorem coTreeSupport_canonicalElem_exampleG2 :
    coTreeSupport exampleG2 exampleG2Tree (canonicalElem exampleG2 exampleG2Tree) =
      {exampleG2.edge 4, exampleG2.edge 5, exampleG2.edge 6, exampleG2.edge 7} ∧
    Nat.card ↥(coTreeSupport exampleG2 exampleG2Tree
      (canonicalElem exampleG2 exampleG2Tree)) = 4 := by
  have hco (j : Fin 5) (d : Fin 16) (hd : (exampleG2CoEquiv j).1 = d) :
      chain₁ZModTwoEquivEdge exampleG2 (exampleG2BitChain 30).1 (exampleG2.edge d) =
        exampleG2BitEquiv 30 j :=
    hd ▸ exampleG2BitChain_coord 30 j
  have hm0 : (0 : Fin 16) ∈ exampleG2Tree.darts := (g2Tree_mem_darts_iff 0).mpr (by decide)
  have hm1 : (1 : Fin 16) ∈ exampleG2Tree.darts := (g2Tree_mem_darts_iff 1).mpr (by decide)
  have hm3 : (3 : Fin 16) ∈ exampleG2Tree.darts := (g2Tree_mem_darts_iff 3).mpr (by decide)
  have hn2 : (2 : Fin 16) ∉ exampleG2Tree.darts := by rw [g2Tree_mem_darts_iff]; decide
  have hn4 : (4 : Fin 16) ∉ exampleG2Tree.darts := by rw [g2Tree_mem_darts_iff]; decide
  have hn5 : (5 : Fin 16) ∉ exampleG2Tree.darts := by rw [g2Tree_mem_darts_iff]; decide
  have hn6 : (6 : Fin 16) ∉ exampleG2Tree.darts := by rw [g2Tree_mem_darts_iff]; decide
  have hn7 : (7 : Fin 16) ∉ exampleG2Tree.darts := by rw [g2Tree_mem_darts_iff]; decide
  have hset : coTreeSupport exampleG2 exampleG2Tree (canonicalElem exampleG2 exampleG2Tree) =
      {exampleG2.edge 4, exampleG2.edge 5, exampleG2.edge 6, exampleG2.edge 7} := by
    ext q; obtain ⟨e, rfl⟩ := (orientationEdgeEquiv exampleG2 hExampleG2Orientation).surjective q
    rw [orientationEdgeEquiv_apply, canonicalElem_exampleG2_eq, mem_coTreeSupport_iff]
    rcases e with ⟨(d : Fin 16), hd⟩; rw [mem_exampleG2Orientation_iff] at hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exampleG2.edge_eq_iff,
      mem_coTreeEdges_edge_iff]
    have hlt : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by
      fin_cases d <;> simp at hd ⊢
    rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd hm0 h.1, by decide⟩
    · exact ⟨fun h => absurd hm1 h.1, by decide⟩
    · rw [hco 0 2 (exampleG2CoEquiv_val 0)]
      exact ⟨fun h => absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h => absurd hm3 h.1, by decide⟩
    · rw [hco 1 4 (exampleG2CoEquiv_val 1)]
      exact ⟨fun _ => Or.inl (Or.inl rfl), fun _ => ⟨hn4, by decide⟩⟩
    · rw [hco 2 5 (exampleG2CoEquiv_val 2)]
      exact ⟨fun _ => Or.inr (Or.inl (Or.inl rfl)), fun _ => ⟨hn5, by decide⟩⟩
    · rw [hco 3 6 (exampleG2CoEquiv_val 3)]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inl (Or.inl rfl))), fun _ => ⟨hn6, by decide⟩⟩
    · rw [hco 4 7 (exampleG2CoEquiv_val 4)]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun _ => ⟨hn7, by decide⟩⟩
  refine ⟨hset, ?_⟩
  have h45 : exampleG2.edge 4 ≠ exampleG2.edge 5 := by rw [ne_eq, exampleG2.edge_eq_iff]; decide
  have h46 : exampleG2.edge 4 ≠ exampleG2.edge 6 := by rw [ne_eq, exampleG2.edge_eq_iff]; decide
  have h47 : exampleG2.edge 4 ≠ exampleG2.edge 7 := by rw [ne_eq, exampleG2.edge_eq_iff]; decide
  have h56 : exampleG2.edge 5 ≠ exampleG2.edge 6 := by rw [ne_eq, exampleG2.edge_eq_iff]; decide
  have h57 : exampleG2.edge 5 ≠ exampleG2.edge 7 := by rw [ne_eq, exampleG2.edge_eq_iff]; decide
  have h67 : exampleG2.edge 6 ≠ exampleG2.edge 7 := by rw [ne_eq, exampleG2.edge_eq_iff]; decide
  rw [hset, Nat.card_coe_set_eq]
  simp [Set.ncard_insert_of_notMem, h45, h46, h47, h56, h57, h67]

/-- Half-space `S₁ = M_2({e₂, e₄, e₅, e₆})` in `E:red_anti` (bitmasks `0..15`). -/
noncomputable def exampleG2S1 :
    Finset (edgeSubmodChain exampleG2 (coTreeEdges exampleG2 exampleG2Tree)) :=
  Finset.univ.filter fun γ => chain₁ZModTwoEquivEdge exampleG2 γ.1 (exampleG2.edge 7) = 0

/-- Complement half-space `S₂ = M_2(E^c(T)) \ S₁` in `E:red_anti` (bitmasks `16..31`). -/
noncomputable def exampleG2S2 :
    Finset (edgeSubmodChain exampleG2 (coTreeEdges exampleG2 exampleG2Tree)) :=
  Finset.univ \ exampleG2S1

theorem mem_exampleG2S1_bit_iff (x : Fin 32) :
    exampleG2BitChain x ∈ exampleG2S1 ↔ x.1 < 16 := by
  simp only [exampleG2S1, Finset.mem_filter, Finset.mem_univ, true_and]
  have h4 := exampleG2BitChain_coord x 4; rw [exampleG2CoEquiv_val 4] at h4
  change chain₁ZModTwoEquivEdge exampleG2 (exampleG2BitChain x).1 (exampleG2.edge 7) =
    exampleG2BitEquiv x 4 at h4
  rw [h4]; clear h4; revert x; decide

theorem mem_exampleG2S2_bit_iff (x : Fin 32) :
    exampleG2BitChain x ∈ exampleG2S2 ↔ 16 ≤ x.1 := by
  rw [exampleG2S2, Finset.mem_sdiff, mem_exampleG2S1_bit_iff]; simp only [Finset.mem_univ, true_and]
  omega

/-- Partition properties of `exampleG2S1` and `exampleG2S2` on `G₂`. -/
theorem partition_exampleG2S1_S2 :
    Disjoint exampleG2S1 exampleG2S2 ∧
    exampleG2S1 ∪ exampleG2S2 = Finset.univ ∧
    ∀ γ : edgeSubmodChain exampleG2 (coTreeEdges exampleG2 exampleG2Tree),
      γ ∈ exampleG2S1 ↔ γ + canonicalElem exampleG2 exampleG2Tree ∈ exampleG2S2 := by
  have hq7 : exampleG2.edge 7 ∈
      coTreeSupport exampleG2 exampleG2Tree (canonicalElem exampleG2 exampleG2Tree) := by
    rw [coTreeSupport_canonicalElem_exampleG2.1]; simp
  obtain ⟨hdisj, huniv, _, _, hpart⟩ :=
    partition_coTree_of_mem_support exampleG2 exampleG2Tree hq7
  exact ⟨hdisj, huniv, hpart⟩

/-- Full verification of every row `x : Fin 16` of the `E:red_anti` table (lines 728–745) and
both half-sums evaluating to `ec(G₂) = 88`. -/
theorem exampleG2_red_anti_table_and_half_sums :
    (∀ x : Fin 16,
      let g1 := exampleG2BitChain ⟨x.1, by omega⟩
      let g2 := exampleG2BitChain ⟨x.1 ^^^ 30, Nat.xor_lt_two_pow (n := 5) (by omega) (by decide)⟩
      g1 ∈ exampleG2S1 ∧ g2 ∈ exampleG2S2 ∧
      g1 + canonicalElem exampleG2 exampleG2Tree = g2 ∧
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 g1.1).val = (maskPopSign 32 5 ⟨x.1, by omega⟩ : ℂ) ∧
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 g2.1).val = (maskPopSign 32 5 ⟨x.1, by omega⟩ : ℂ) ∧
      ((twistedEdgeAdjZModTwo exampleG2 g1.1) ^ 8).trace =
        (exampleG2CoTreeEdgeTraceTable x : ℂ) ∧
      ((twistedEdgeAdjZModTwo exampleG2 g2.1) ^ 8).trace =
        (exampleG2CoTreeEdgeTraceTable x : ℂ) ∧
      ((twistedVertexAdjZModTwo exampleG2 g1.1) ^ 8).trace =
        (exampleG2CoTreeVertTraceTable x : ℂ) ∧
      ((twistedVertexAdjZModTwo exampleG2 g2.1) ^ 8).trace =
        (exampleG2CoTreeVertTraceTable x : ℂ)) ∧
    (1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ γ ∈ exampleG2S1,
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ.1).val *
        ((twistedEdgeAdjZModTwo exampleG2 γ.1) ^ 8).trace = 88) ∧
    (1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ γ ∈ exampleG2S2,
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ.1).val *
        ((twistedEdgeAdjZModTwo exampleG2 γ.1) ^ 8).trace = 88) ∧
    (1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ γ ∈ exampleG2S1,
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ.1).val *
        ((twistedVertexAdjZModTwo exampleG2 γ.1) ^ 8).trace = 88) ∧
    (1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ γ ∈ exampleG2S2,
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ.1).val *
        ((twistedVertexAdjZModTwo exampleG2 γ.1) ^ 8).trace = 88) := by
  have hxlt : ∀ x : Fin 16, x.1 ^^^ 30 < 32 :=
    fun x => Nat.xor_lt_two_pow (n := 5) (by omega) (by decide)
  have hrow : ∀ x : Fin 16,
      let g1 := exampleG2BitChain ⟨x.1, by omega⟩
      let g2 := exampleG2BitChain ⟨x.1 ^^^ 30, Nat.xor_lt_two_pow (n := 5) (by omega) (by decide)⟩
      g1 ∈ exampleG2S1 ∧ g2 ∈ exampleG2S2 ∧
      g1 + canonicalElem exampleG2 exampleG2Tree = g2 ∧
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 g1.1).val = (maskPopSign 32 5 ⟨x.1, by omega⟩ : ℂ) ∧
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 g2.1).val = (maskPopSign 32 5 ⟨x.1, by omega⟩ : ℂ) ∧
      ((twistedEdgeAdjZModTwo exampleG2 g1.1) ^ 8).trace =
        (exampleG2CoTreeEdgeTraceTable x : ℂ) ∧
      ((twistedEdgeAdjZModTwo exampleG2 g2.1) ^ 8).trace =
        (exampleG2CoTreeEdgeTraceTable x : ℂ) ∧
      ((twistedVertexAdjZModTwo exampleG2 g1.1) ^ 8).trace =
        (exampleG2CoTreeVertTraceTable x : ℂ) ∧
      ((twistedVertexAdjZModTwo exampleG2 g2.1) ^ 8).trace =
        (exampleG2CoTreeVertTraceTable x : ℂ) := fun x => by
    intro g1 g2
    have h1 : g1 ∈ exampleG2S1 := (mem_exampleG2S1_bit_iff ⟨x.1, by omega⟩).mpr x.2
    have h2 : g2 ∈ exampleG2S2 := (mem_exampleG2S2_bit_iff ⟨x.1 ^^^ 30, hxlt x⟩).mpr
      ((by decide : ∀ a : Fin 16, 16 ≤ a.1 ^^^ 30) x)
    have hsum : g1 + canonicalElem exampleG2 exampleG2Tree = g2 := by
      rw [canonicalElem_exampleG2_eq]; exact exampleG2BitChain_add ⟨x.1, by omega⟩ 30
    have hpt1 := exampleG2_coTree_trace_pointwise 8 ⟨x.1, by omega⟩
    have hpt2 := exampleG2_coTree_trace_pointwise 8 ⟨x.1 ^^^ 30, hxlt x⟩
    have hsign : maskPopSign 32 5 ⟨x.1 ^^^ 30, hxlt x⟩ = maskPopSign 32 5 ⟨x.1, by omega⟩ :=
      (by decide : ∀ a : Fin 16,
        maskPopSign 32 5 ⟨a.1 ^^^ 30, Nat.xor_lt_two_pow (n := 5) (by omega) (by decide)⟩ =
          maskPopSign 32 5 ⟨a.1, by omega⟩) x
    have hW2 : ((twistedEdgeAdjZModTwo exampleG2 g2.1) ^ 8).trace =
        ((twistedEdgeAdjZModTwo exampleG2 g1.1) ^ 8).trace := by
      have htr := trace_pow_twistedEdgeAdjZModTwo_add_canonicalElem exampleG2 exampleG2Tree g1.1 8
      norm_num at htr; rw [← hsum, Submodule.coe_add, htr]
    have hA2 : ((twistedVertexAdjZModTwo exampleG2 g2.1) ^ 8).trace =
        ((twistedVertexAdjZModTwo exampleG2 g1.1) ^ 8).trace := by
      have htr := trace_pow_twistedVertexAdjZModTwo_add_canonicalElem exampleG2 exampleG2Tree g1.1 8
      norm_num at htr; rw [← hsum, Submodule.coe_add, htr]
    have hW1 : ((twistedEdgeAdjZModTwo exampleG2 g1.1) ^ 8).trace =
        (exampleG2CoTreeEdgeTraceTable x : ℂ) := by
      rw [hpt1.2.1, exampleG2CoTreeEdgeTrace_eq]
    have hA1 : ((twistedVertexAdjZModTwo exampleG2 g1.1) ^ 8).trace =
        (exampleG2CoTreeVertTraceTable x : ℂ) := by
      rw [hpt1.2.2, exampleG2CoTreeVertTrace_eq]
    refine ⟨h1, h2, hsum, hpt1.1, by rw [hpt2.1, hsign], hW1, hW2.trans hW1, hA1, hA2.trans hA1⟩
  have hq7 : exampleG2.edge 7 ∈
      coTreeSupport exampleG2 exampleG2Tree (canonicalElem exampleG2 exampleG2Tree) := by
    rw [coTreeSupport_canonicalElem_exampleG2.1]; simp
  obtain ⟨hdisj, huniv, _, _, hpart⟩ :=
    partition_coTree_of_mem_support exampleG2 exampleG2Tree hq7
  change Disjoint exampleG2S1 exampleG2S2 at hdisj
  change exampleG2S1 ∪ exampleG2S2 = Finset.univ at huniv
  change ∀ γ, γ ∈ exampleG2S1 ↔ γ + canonicalElem exampleG2 exampleG2Tree ∈ exampleG2S2 at hpart
  have hm : 1 ≤ Fintype.card exampleG2.Edge := by simp
  obtain ⟨hE1, hE2⟩ := ec_eq_trace_half_sum_edge exampleG2 exampleG2_not_isBipartite
    nonempty_eulerianCircuit_exampleG2 hm exampleG2Tree hdisj huniv hpart
  obtain ⟨hV1, hV2⟩ := ec_eq_trace_half_sum_vertex exampleG2 exampleG2_not_isBipartite
    nonempty_eulerianCircuit_exampleG2 hm exampleG2Tree hdisj huniv hpart
  rw [ec_exampleG2, card_exampleG2_edge, genus_exampleG2] at hE1 hE2 hV1 hV2
  exact ⟨hrow, by simpa using hE1.symm, by simpa using hE2.symm,
    by simpa using hV1.symm, by simpa using hV2.symm⟩

end RedAntiExample

end Papers.arxiv_2502_02915
