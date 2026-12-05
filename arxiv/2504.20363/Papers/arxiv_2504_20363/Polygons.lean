module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Langmead, "Discrete differential
   geometry in homotopy type theory", arXiv:2504.20363, https://arxiv.org/abs/2504.20363.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20363.Torsors
public import Papers.arxiv_2504_20363.SimplicialRealization
public import PaperLib.Topology.Homotopy.HomotopyPushoutSquare
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Loop

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Compactness.Compact
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv

/-!
# Polygons and Shrinking Homotopy Equivalences to the Circle

This module formalizes simplicial polygons, their uniform homotopy-pushout realizations, and the
edge-shrinking homotopy equivalences `ℂ(2) ≃ ℂ(1)` and `ℂ(n) ≃ ℂ(n - 1) ≃ S¹`, using standard Lean
axioms.

## Source correspondence (`arXiv:2504.20363`)
- Section 3.3 (Definitions 3.12–3.14): `finNext`, `finPrev`, `polygonComplex`,
  `polygonComplex_hasDimLe_one`, `polygonComplex_edge_equiv`, `polyAttach0`,
  `PolygonRealization`, `polygonRealizationHomeomorphRealization1`, `Polygon`,
  `polygonOneHomeomorphCircle`, `polygonGeTwoHomeomorph`.
- Section 3.3 (Lemma 3.15): `polygonTwoHomotopyEquivCircle`, `polygonStepHomotopyEquiv`.
- Section 3.3 (Corollary 3.16): `polygonHomotopyEquivCircle`.
-/

namespace Papers.arxiv_2504_20363

public section

open scoped ContinuousMap Real

/-! ### Cyclic Arithmetic and Simplicial Polygons -/

section CyclicAndComplex

/-- Cyclic successor on `Fin n`. -/
def finNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Cyclic predecessor on `Fin n`. -/
def finPrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Value formula for `finNext`. -/
@[simp] theorem finNext_val {n : ℕ} (i : Fin n) : (finNext i).1 = (i.1 + 1) % n := by rfl

/-- Value formula for `finPrev`. -/
@[simp] theorem finPrev_val {n : ℕ} (i : Fin n) : (finPrev i).1 = (i.1 + n - 1) % n := by rfl

/-- `finPrev` is left inverse to `finNext`. -/
@[simp] theorem finPrev_finNext {n : ℕ} (i : Fin n) : finPrev (finNext i) = i := by
  ext; simp only [finPrev_val, finNext_val]; have hi := i.2
  by_cases h : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + n - 1 = i.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · rw [show i.1 + 1 = n by omega, Nat.mod_self, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)]; omega

/-- `finNext` is left inverse to `finPrev`. -/
@[simp] theorem finNext_finPrev {n : ℕ} (i : Fin n) : finNext (finPrev i) = i := by
  ext; simp only [finNext_val, finPrev_val]; have hi := i.2
  by_cases h : i.1 = 0
  · rw [show (i.1 + n - 1) % n = n - 1 by rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)],
      show n - 1 + 1 = n by omega, Nat.mod_self, h]
  · rw [show (i.1 + n - 1) % n = i.1 - 1 by
        rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)],
      show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

/-- `finNext` is injective on `Fin n`. -/
theorem finNext_injective {n : ℕ} : Function.Injective (@finNext n) :=
  Function.LeftInverse.injective finPrev_finNext

/-- For `n ≥ 2`, `finNext i` is distinct from `i`. -/
theorem finNext_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finNext i ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [finNext_val] at hv; have hi := i.2
  by_cases h1 : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hv; omega

/-- For `n ≥ 3`, `finNext i` is distinct from `finPrev i`. -/
theorem finNext_ne_finPrev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finNext i ≠ finPrev i := by
  intro h; have hv := congrArg Fin.val h; simp only [finNext_val, finPrev_val] at hv; have hi := i.2
  by_cases h0 : i.1 = 0
  · rw [h0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hp : (i.1 + n - 1) % n = i.1 - 1 := by
      rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hp] at hv
    by_cases h1 : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hv; omega

/-- Cyclic shift equivalence `i ↦ finNext i` on `Fin n`. -/
def finNextEquiv (n : ℕ) : Fin n ≃ Fin n := ⟨finNext, finPrev, finPrev_finNext, finNext_finPrev⟩

/-- Evaluation of `finNextEquiv`. -/
@[simp] theorem finNextEquiv_apply (n : ℕ) (i : Fin n) : finNextEquiv n i = finNext i := by rfl

/-- Evaluation of `(finNextEquiv n).symm`. -/
@[simp] theorem finNextEquiv_symm_apply (n : ℕ) (i : Fin n) :
    (finNextEquiv n).symm i = finPrev i := by rfl

/-- The abstract simplicial `n`-gon complex `C(n)` for `n ≥ 3`, with singletons `{i}` and
cyclic edges `{i, finNext i}`. -/
def polygonComplex (n : ℕ) (_hn : 3 ≤ n) : AbstractSimplicialComplex (Fin n) where
  faces := {σ | (∃ i : Fin n, σ = {i}) ∨ (∃ i : Fin n, σ = {i, finNext i})}
  isRelLowerSet_faces := by
    intro τ hτ
    refine ⟨by rcases hτ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact ⟨i, by simp⟩, fun σ hστ hσne ↦ ?_⟩
    rcases hτ with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨i, (Finset.subset_singleton_iff.mp hστ).resolve_left hσne.ne_empty⟩
    · by_cases hi : i ∈ σ <;> by_cases hj : finNext i ∈ σ
      · exact Or.inr ⟨i, Finset.Subset.antisymm hστ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hi
          · rw [Finset.mem_singleton.mp hx]; exact hj⟩
      · refine Or.inl ⟨i, Finset.Subset.antisymm (fun x hx ↦ ?_) (by simp [hi])⟩
        rcases Finset.mem_insert.mp (hστ hx) with rfl | h
        · simp
        · exact absurd (Finset.mem_singleton.mp h ▸ hx) hj
      · refine Or.inl ⟨finNext i, Finset.Subset.antisymm (fun x hx ↦ ?_) (by simp [hj])⟩
        rcases Finset.mem_insert.mp (hστ hx) with rfl | h
        · exact absurd hx hi
        · simp [Finset.mem_singleton.mp h]
      · obtain ⟨x, hx⟩ := hσne
        rcases Finset.mem_insert.mp (hστ hx) with rfl | h
        · exact absurd hx hi
        · exact absurd (Finset.mem_singleton.mp h ▸ hx) hj
  singleton_mem v := Or.inl ⟨v, rfl⟩

/-- Membership characterization for `polygonComplex`. -/
@[simp] theorem mem_polygonComplex (n : ℕ) (hn : 3 ≤ n) {σ : Finset (Fin n)} :
    σ ∈ polygonComplex n hn ↔
      (∃ i : Fin n, σ = {i}) ∨ (∃ i : Fin n, σ = {i, finNext i}) := by rfl

/-- The simplicial `n`-gon has dimension at most `1`. -/
theorem polygonComplex_hasDimLe_one (n : ℕ) (hn : 3 ≤ n) : HasDimLe (polygonComplex n hn) 1 := by
  rw [hasDimLe_def]; intro σ hσ; rw [mem_polygonComplex] at hσ
  rcases hσ with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp
  · rw [Finset.card_pair (finNext_ne (by omega) i).symm]

/-- The `i`-th cyclic edge `{i, finNext i}` as a 1-face of `polygonComplex n hn`. -/
def polygonEdge (n : ℕ) (hn : 3 ≤ n) (i : Fin n) : SimplexFaces (polygonComplex n hn) 1 :=
  ⟨{i, finNext i}, (mem_polygonComplex n hn).mpr (Or.inr ⟨i, rfl⟩),
    Finset.card_pair (finNext_ne (by omega) i).symm⟩

/-- Underlying vertex set of `polygonEdge`. -/
@[simp] theorem polygonEdge_val (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (polygonEdge n hn i).1 = {i, finNext i} := by rfl

private theorem pair_finNext_eq_iff {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} :
    ({i, finNext i} : Finset (Fin n)) = {j, finNext j} ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hi : i ∈ ({j, finNext j} : Finset (Fin n)) := by rw [← h]; simp
  have hni : finNext i ∈ ({j, finNext j} : Finset (Fin n)) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hni
  rcases hi with rfl | rfl
  · rfl
  · rcases hni with h1 | h2
    · exact absurd (by simpa using congrArg finPrev h1) (finNext_ne_finPrev hn j)
    · exact absurd h2 (finNext_ne (by omega) (finNext j))

private theorem polygonEdge_bijective (n : ℕ) (hn : 3 ≤ n) :
    Function.Bijective (polygonEdge n hn) := by
  refine ⟨fun i j hij ↦ (pair_finNext_eq_iff hn).mp (congrArg Subtype.val hij), fun e ↦ ?_⟩
  rcases (mem_polygonComplex n hn).mp e.2.1 with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hc := e.2.2; rw [hi, Finset.card_singleton] at hc; omega
  · exact ⟨i, Subtype.ext hi.symm⟩

/-- Bijection between the 1-faces of `polygonComplex n hn` and `Fin n`. -/
noncomputable def polygonComplex_edge_equiv (n : ℕ) (hn : 3 ≤ n) :
    SimplexFaces (polygonComplex n hn) 1 ≃ Fin n :=
  (Equiv.ofBijective (polygonEdge n hn) (polygonEdge_bijective n hn)).symm

/-- Inverse evaluation of `polygonComplex_edge_equiv`. -/
@[simp] theorem polygonComplex_edge_equiv_symm (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (polygonComplex_edge_equiv n hn).symm i = polygonEdge n hn i := by rfl

/-- Evaluation of `polygonComplex_edge_equiv` on `polygonEdge`. -/
@[simp] theorem polygonComplex_edge_equiv_polygonEdge (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    polygonComplex_edge_equiv n hn (polygonEdge n hn i) = i :=
  (polygonComplex_edge_equiv n hn).apply_symm_apply i

end CyclicAndComplex

/-! ### Uniform Pushout Realization of Polygons -/

section PolygonRealizationDef

/-- The 0-dimensional attaching map for the uniform `n`-gon homotopy pushout (`n ≥ 2`), sending
edge `i` endpoint `0` to `i` and endpoint `1` to `finNext i`. -/
def polyAttach0 (n : ℕ) (_hn : 2 ≤ n) :
    C(DiscreteTag (Fin n) × SimplicialSphere0, DiscreteTag (Fin n)) :=
  ⟨fun p ↦ Fin.cases ⟨p.1.of⟩ (fun _ ↦ ⟨finNext p.1.of⟩) p.2.of, continuous_of_discreteTopology⟩

/-- Evaluation of `polyAttach0` at endpoint `0`. -/
@[simp] theorem polyAttach0_zero (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    polyAttach0 n hn (⟨i⟩, ⟨0⟩) = ⟨i⟩ := by rfl

/-- Evaluation of `polyAttach0` at endpoint `1`. -/
@[simp] theorem polyAttach0_one (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    polyAttach0 n hn (⟨i⟩, ⟨1⟩) = ⟨finNext i⟩ := by rfl

/-- Uniform homotopy-pushout realization `ℂ(n)` of an `n`-gon for `n ≥ 2`. -/
abbrev PolygonRealization (n : ℕ) (hn : 2 ≤ n) : Type :=
  HomotopyPushout (polyAttach0 n hn)
    (ContinuousMap.fst : C(DiscreteTag (Fin n) × SimplicialSphere0, DiscreteTag (Fin n)))

namespace PolygonRealization

/-- Inclusion of vertex `i` into `PolygonRealization n hn`. -/
noncomputable def vertex {n : ℕ} {hn : 2 ≤ n} (i : Fin n) : PolygonRealization n hn :=
  HomotopyPushout.inl _ _ ⟨i⟩

/-- Inclusion of edge hub `i` into `PolygonRealization n hn`. -/
noncomputable def hub {n : ℕ} {hn : 2 ≤ n} (i : Fin n) : PolygonRealization n hn :=
  HomotopyPushout.inr _ _ ⟨i⟩

/-- Definitional characterization of `PolygonRealization.vertex`. -/
theorem vertex_def {n : ℕ} {hn : 2 ≤ n} (i : Fin n) :
    (vertex i : PolygonRealization n hn) = HomotopyPushout.inl _ _ ⟨i⟩ := by rfl

/-- Definitional characterization of `PolygonRealization.hub`. -/
theorem hub_def {n : ℕ} {hn : 2 ≤ n} (i : Fin n) :
    (hub i : PolygonRealization n hn) = HomotopyPushout.inr _ _ ⟨i⟩ := by rfl

/-- The spoke path from `vertex i` to `hub i`. -/
noncomputable def spoke0 {n : ℕ} {hn : 2 ≤ n} (i : Fin n) :
    Path (vertex i : PolygonRealization n hn) (hub i) :=
  HomotopyPushout.glue (polyAttach0 n hn) ContinuousMap.fst (⟨i⟩, ⟨0⟩)

/-- The spoke path from `vertex (finNext i)` to `hub i`. -/
noncomputable def spoke1 {n : ℕ} {hn : 2 ≤ n} (i : Fin n) :
    Path (vertex (finNext i) : PolygonRealization n hn) (hub i) :=
  HomotopyPushout.glue (polyAttach0 n hn) ContinuousMap.fst (⟨i⟩, ⟨1⟩)

/-- Evaluation of `spoke0 i` at `t : unitInterval`. -/
@[simp] theorem spoke0_apply {n : ℕ} {hn : 2 ≤ n} (i : Fin n) (t : unitInterval) :
    (spoke0 i : Path (vertex i : PolygonRealization n hn) (hub i)) t =
      HomotopyPushout.mkCyl (polyAttach0 n hn) ContinuousMap.fst (t, (⟨i⟩, ⟨0⟩)) :=
  HomotopyPushout.glue_apply (polyAttach0 n hn) ContinuousMap.fst (⟨i⟩, ⟨0⟩) t

/-- Evaluation of `spoke1 i` at `t : unitInterval`. -/
@[simp] theorem spoke1_apply {n : ℕ} {hn : 2 ≤ n} (i : Fin n) (t : unitInterval) :
    (spoke1 i : Path (vertex (finNext i) : PolygonRealization n hn) (hub i)) t =
      HomotopyPushout.mkCyl (polyAttach0 n hn) ContinuousMap.fst (t, (⟨i⟩, ⟨1⟩)) :=
  HomotopyPushout.glue_apply (polyAttach0 n hn) ContinuousMap.fst (⟨i⟩, ⟨1⟩) t

/-- The directed edge path from `vertex i` to `vertex (finNext i)` via `hub i`. -/
noncomputable def edgePath {n : ℕ} {hn : 2 ≤ n} (i : Fin n) :
    Path (vertex i : PolygonRealization n hn) (vertex (finNext i)) :=
  (spoke0 i).trans (spoke1 i).symm

/-- Definitional characterization of `PolygonRealization.edgePath`. -/
theorem edgePath_def {n : ℕ} {hn : 2 ≤ n} (i : Fin n) :
    (edgePath i : Path (vertex i : PolygonRealization n hn) (vertex (finNext i))) =
      (spoke0 i).trans (spoke1 i).symm := by rfl

/-- Every polygon realization `PolygonRealization n hn` is compact. -/
theorem compactSpace (n : ℕ) (hn : 2 ≤ n) : CompactSpace (PolygonRealization n hn) :=
  HomotopyPushout.compactSpace _ _

end PolygonRealization

private theorem continuous_prod_discrete_right {Y D Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace Z]
    {f : Y × D → Z} (hf : ∀ d : D, Continuous fun y ↦ f (y, d)) : Continuous f :=
  ((continuous_prod_of_discrete_left (f := fun q : D × Y ↦ f (q.2, q.1))).mpr hf).comp
    continuous_swap

/-- Universal eliminator for continuous maps out of `PolygonRealization n hn`. -/
noncomputable def polyDesc {n : ℕ} {hn : 2 ≤ n} {Z : Type*} [TopologicalSpace Z]
    (u v : Fin n → Z) (s0 : ∀ i : Fin n, Path (u i) (v i))
    (s1 : ∀ i : Fin n, Path (u (finNext i)) (v i)) : C(PolygonRealization n hn, Z) :=
  HomotopyPushout.desc
    ⟨fun x ↦ u x.of, continuous_of_discreteTopology⟩
    ⟨fun y ↦ v y.of, continuous_of_discreteTopology⟩
    { toFun := fun p ↦ Fin.cases (s0 p.2.1.of p.1) (fun _ ↦ s1 p.2.1.of p.1) p.2.2.of
      continuous_toFun := continuous_prod_discrete_right fun ⟨⟨i⟩, ⟨b⟩⟩ ↦ by
        fin_cases b
        · exact (s0 i).continuous
        · exact (s1 i).continuous
      map_zero_left := fun ⟨⟨i⟩, ⟨b⟩⟩ ↦ by
        fin_cases b
        · exact (s0 i).source
        · exact (s1 i).source
      map_one_left := fun ⟨⟨i⟩, ⟨b⟩⟩ ↦ by
        fin_cases b
        · exact (s0 i).target
        · exact (s1 i).target }

/-- Evaluation of `polyDesc` on a polygon vertex. -/
theorem polyDesc_vertex {n : ℕ} {hn : 2 ≤ n} {Z : Type*} [TopologicalSpace Z]
    (u v : Fin n → Z) (s0 : ∀ i, Path (u i) (v i)) (s1 : ∀ i, Path (u (finNext i)) (v i))
    (i : Fin n) : polyDesc (hn := hn) u v s0 s1 (PolygonRealization.vertex i) = u i := by
  rw [PolygonRealization.vertex_def, polyDesc, HomotopyPushout.desc_inl]; rfl

/-- Evaluation of `polyDesc` on an edge hub. -/
theorem polyDesc_hub {n : ℕ} {hn : 2 ≤ n} {Z : Type*} [TopologicalSpace Z]
    (u v : Fin n → Z) (s0 : ∀ i, Path (u i) (v i)) (s1 : ∀ i, Path (u (finNext i)) (v i))
    (i : Fin n) : polyDesc (hn := hn) u v s0 s1 (PolygonRealization.hub i) = v i := by
  rw [PolygonRealization.hub_def, polyDesc, HomotopyPushout.desc_inr]; rfl

/-- Evaluation of `polyDesc` along the first spoke `spoke0 i`. -/
theorem polyDesc_spoke0_apply {n : ℕ} {hn : 2 ≤ n} {Z : Type*} [TopologicalSpace Z]
    (u v : Fin n → Z) (s0 : ∀ i, Path (u i) (v i)) (s1 : ∀ i, Path (u (finNext i)) (v i))
    (i : Fin n) (t : unitInterval) :
    polyDesc (hn := hn) u v s0 s1 (PolygonRealization.spoke0 i t) = s0 i t := by
  rw [PolygonRealization.spoke0_apply, polyDesc, HomotopyPushout.desc_mkCyl]; rfl

/-- Evaluation of `polyDesc` along the second spoke `spoke1 i`. -/
theorem polyDesc_spoke1_apply {n : ℕ} {hn : 2 ≤ n} {Z : Type*} [TopologicalSpace Z]
    (u v : Fin n → Z) (s0 : ∀ i, Path (u i) (v i)) (s1 : ∀ i, Path (u (finNext i)) (v i))
    (i : Fin n) (t : unitInterval) :
    polyDesc (hn := hn) u v s0 s1 (PolygonRealization.spoke1 i t) = s1 i t := by
  rw [PolygonRealization.spoke1_apply, polyDesc, HomotopyPushout.desc_mkCyl]; rfl

private theorem poly_homotopic_id {n : ℕ} {hn : 2 ≤ n}
    (Φ : C(PolygonRealization n hn, PolygonRealization n hn))
    (pV : ∀ i : Fin n, Path (Φ (PolygonRealization.vertex i)) (PolygonRealization.vertex i))
    (pH : ∀ i : Fin n, Path (Φ (PolygonRealization.hub i)) (PolygonRealization.hub i))
    (h0 : ∀ i : Fin n, (((PolygonRealization.spoke0 i).map Φ.continuous).symm.trans
      ((pV i).trans (PolygonRealization.spoke0 i))).Homotopic (pH i))
    (h1 : ∀ i : Fin n, (((PolygonRealization.spoke1 i).map Φ.continuous).symm.trans
      ((pV (finNext i)).trans (PolygonRealization.spoke1 i))).Homotopic (pH i)) :
    Φ.Homotopic (ContinuousMap.id _) := by
  let HX : (Φ.comp (HomotopyPushout.inl _ _)).Homotopy
      ((ContinuousMap.id _).comp (HomotopyPushout.inl _ _)) :=
    { toFun := fun p ↦ pV p.2.of p.1
      continuous_toFun := continuous_prod_discrete_right fun ⟨i⟩ ↦ (pV i).continuous
      map_zero_left := fun ⟨i⟩ ↦ (pV i).source
      map_one_left := fun ⟨i⟩ ↦ (pV i).target }
  let HY : (Φ.comp (HomotopyPushout.inr _ _)).Homotopy
      ((ContinuousMap.id _).comp (HomotopyPushout.inr _ _)) :=
    { toFun := fun p ↦ pH p.2.of p.1
      continuous_toFun := continuous_prod_discrete_right fun ⟨i⟩ ↦ (pH i).continuous
      map_zero_left := fun ⟨i⟩ ↦ (pH i).source
      map_one_left := fun ⟨i⟩ ↦ (pH i).target }
  refine HomotopyPushout.homotopic_of_symm_trans_pathHomotopic HX HY fun ⟨⟨i⟩, ⟨b⟩⟩ ↦ ?_
  fin_cases b
  · exact h0 i
  · exact h1 i

private theorem mem_polygonEdge_left {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    i ∈ (polygonEdge n hn i).1 := by simp

private theorem mem_polygonEdge_right {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finNext i ∈ (polygonEdge n hn i).1 := by simp

private noncomputable def polyRealToReal1Map (n : ℕ) (hn : 3 ≤ n) :
    C(PolygonRealization n (by omega), Realization1 (polygonComplex n hn)) :=
  let K := polygonComplex n hn
  let eOf := polygonEdge n hn
  let j0 : Fin n → Fin 2 := fun i ↦
    Classical.choose (exists_edgeEndpoint_eq (eOf i) (mem_polygonEdge_left hn i))
  let hj0 : ∀ i, edgeEndpoint (eOf i) (j0 i) = i := fun i ↦
    Classical.choose_spec (exists_edgeEndpoint_eq (eOf i) (mem_polygonEdge_left hn i))
  let j1 : Fin n → Fin 2 := fun i ↦
    Classical.choose (exists_edgeEndpoint_eq (eOf i) (mem_polygonEdge_right hn i))
  let hj1 : ∀ i, edgeEndpoint (eOf i) (j1 i) = finNext i := fun i ↦
    Classical.choose_spec (exists_edgeEndpoint_eq (eOf i) (mem_polygonEdge_right hn i))
  let spokeΦ : ∀ (i : Fin n) (j : Fin 2) (v : Fin n), edgeEndpoint (eOf i) j = v →
      Path (realization1Vertex K v) (realization1Hub K (eOf i)) := fun i j v hv ↦
    (HomotopyPushout.glue (edgeAttach0 K) ContinuousMap.fst (⟨eOf i⟩, ⟨j⟩)).cast
      (by rw [realization1Vertex_def, ← hv, ← edgeAttach0_apply]) (realization1Hub_def K (eOf i))
  polyDesc (hn := by omega) (realization1Vertex K) (fun i ↦ realization1Hub K (eOf i))
    (fun i ↦ spokeΦ i (j0 i) i (hj0 i))
    (fun i ↦ spokeΦ i (j1 i) (finNext i) (hj1 i))

/-- Canonical homeomorphism `PolygonRealization n _ ≃ₜ Realization1 (polygonComplex n hn)`
for all `n ≥ 3`. -/
noncomputable def polygonRealizationHomeomorphRealization1 (n : ℕ) (hn : 3 ≤ n) :
    PolygonRealization n (by omega) ≃ₜ Realization1 (polygonComplex n hn) := by
  let K := polygonComplex n hn
  let h2 : 2 ≤ n := by omega
  let eOf : Fin n → SimplexFaces K 1 := polygonEdge n hn
  let iOf : SimplexFaces K 1 → Fin n := polygonComplex_edge_equiv n hn
  have hiof_eof : ∀ i, iOf (eOf i) = i := polygonComplex_edge_equiv_polygonEdge n hn
  have heof_iof : ∀ e, eOf (iOf e) = e := (polygonComplex_edge_equiv n hn).symm_apply_apply
  let j0 : Fin n → Fin 2 := fun i ↦
    Classical.choose (exists_edgeEndpoint_eq (eOf i) (mem_polygonEdge_left hn i))
  have hj0 : ∀ i, edgeEndpoint (eOf i) (j0 i) = i := fun i ↦
    Classical.choose_spec (exists_edgeEndpoint_eq (eOf i) (mem_polygonEdge_left hn i))
  let j1 : Fin n → Fin 2 := fun i ↦
    Classical.choose (exists_edgeEndpoint_eq (eOf i) (mem_polygonEdge_right hn i))
  have hj1 : ∀ i, edgeEndpoint (eOf i) (j1 i) = finNext i := fun i ↦
    Classical.choose_spec (exists_edgeEndpoint_eq (eOf i) (mem_polygonEdge_right hn i))
  let Φ : C(PolygonRealization n h2, Realization1 K) := polyRealToReal1Map n hn
  let edgeSpoke : ∀ (e : SimplexFaces K 1) (b : Fin 2),
      Path (PolygonRealization.vertex (hn := h2) (edgeEndpoint e b))
        (PolygonRealization.hub (iOf e)) := fun e b ↦
    if h : edgeEndpoint e b = iOf e then
      (PolygonRealization.spoke0 (iOf e)).cast (congrArg PolygonRealization.vertex h) rfl
    else
      have hmem : edgeEndpoint e b ∈ (eOf (iOf e)).1 := by
        rw [heof_iof e]; exact edgeEndpoint_mem e b
      have hne : edgeEndpoint e b = finNext (iOf e) := by
        simp only [eOf, polygonEdge_val, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left h
      (PolygonRealization.spoke1 (iOf e)).cast (congrArg PolygonRealization.vertex hne) rfl
  let Ψ : C(Realization1 K, PolygonRealization n h2) :=
    HomotopyPushout.desc
      ⟨fun v ↦ PolygonRealization.vertex v.of, continuous_of_discreteTopology⟩
      ⟨fun e ↦ PolygonRealization.hub (iOf e.of), continuous_of_discreteTopology⟩
      { toFun := fun p ↦ edgeSpoke p.2.1.of p.2.2.of p.1
        continuous_toFun := continuous_prod_discrete_right fun ⟨⟨e⟩, ⟨b⟩⟩ ↦
          (edgeSpoke e b).continuous
        map_zero_left := fun ⟨⟨e⟩, ⟨b⟩⟩ ↦ by
          change edgeSpoke e b 0 = PolygonRealization.vertex (edgeAttach0 K (⟨e⟩, ⟨b⟩)).of
          rw [edgeAttach0_apply]; exact (edgeSpoke e b).source
        map_one_left := fun ⟨⟨e⟩, ⟨b⟩⟩ ↦ (edgeSpoke e b).target }
  have hΨΦ : Ψ.comp Φ = ContinuousMap.id _ := by
    apply HomotopyPushout.hom_ext
    · rintro ⟨t, ⟨i⟩, ⟨b⟩⟩
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
      · rw [← PolygonRealization.spoke0_apply i t]; dsimp only [Φ, polyRealToReal1Map]
        rw [polyDesc_spoke0_apply]
        change Ψ (HomotopyPushout.glue (edgeAttach0 K) ContinuousMap.fst (⟨eOf i⟩, ⟨j0 i⟩) t) = _
        rw [HomotopyPushout.glue_apply]; simp only [Ψ, HomotopyPushout.desc_mkCyl]
        change edgeSpoke (eOf i) (j0 i) t = _
        simp only [edgeSpoke, hj0 i, hiof_eof i, ↓reduceDIte, Path.cast_coe]
        rw [hiof_eof i]
      · rw [← PolygonRealization.spoke1_apply i t]; dsimp only [Φ, polyRealToReal1Map]
        rw [polyDesc_spoke1_apply]
        change Ψ (HomotopyPushout.glue (edgeAttach0 K) ContinuousMap.fst (⟨eOf i⟩, ⟨j1 i⟩) t) = _
        rw [HomotopyPushout.glue_apply]; simp only [Ψ, HomotopyPushout.desc_mkCyl]
        change edgeSpoke (eOf i) (j1 i) t = _
        simp only [edgeSpoke, hj1 i, hiof_eof i, finNext_ne h2 i, ↓reduceDIte, Path.cast_coe]
        rw [hiof_eof i]
    · rintro ⟨v⟩
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, ← PolygonRealization.vertex_def]
      dsimp only [Φ, polyRealToReal1Map]
      rw [polyDesc_vertex, realization1Vertex_def, HomotopyPushout.desc_inl]; rfl
    · rintro ⟨i⟩
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, ← PolygonRealization.hub_def]
      dsimp only [Φ, polyRealToReal1Map]
      rw [polyDesc_hub, realization1Hub_def, HomotopyPushout.desc_inr]
      change PolygonRealization.hub (iOf (eOf i)) = _; rw [hiof_eof i]
  have hΦΨ : Φ.comp Ψ = ContinuousMap.id _ := by
    apply HomotopyPushout.hom_ext
    · rintro ⟨t, ⟨e⟩, ⟨b⟩⟩
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, Ψ, HomotopyPushout.desc_mkCyl]
      change Φ (edgeSpoke e b t) = _
      have he : eOf (iOf e) = e := heof_iof e
      have hmk : ∀ (e' : SimplexFaces K 1) (j : Fin 2), e' = e →
          edgeEndpoint e' j = edgeEndpoint e b →
          HomotopyPushout.mkCyl (edgeAttach0 K) ContinuousMap.fst (t, (⟨e'⟩, ⟨j⟩)) =
            HomotopyPushout.mkCyl (edgeAttach0 K) ContinuousMap.fst (t, (⟨e⟩, ⟨b⟩)) := by
        rintro e' j he' hj; subst he'; rw [edgeEndpoint_injective e' hj]
      by_cases h : edgeEndpoint e b = iOf e
      · simp only [edgeSpoke, h, ↓reduceDIte, Path.cast_coe]
        dsimp only [Φ, polyRealToReal1Map]; rw [polyDesc_spoke0_apply]
        change HomotopyPushout.glue (edgeAttach0 K) ContinuousMap.fst
          (⟨eOf (iOf e)⟩, ⟨j0 (iOf e)⟩) t = _
        rw [HomotopyPushout.glue_apply]
        exact hmk (eOf (iOf e)) (j0 (iOf e)) he (by rw [hj0, h])
      · have hmem : edgeEndpoint e b ∈ (eOf (iOf e)).1 := by rw [he]; exact edgeEndpoint_mem e b
        have hne : edgeEndpoint e b = finNext (iOf e) := by
          simp only [eOf, polygonEdge_val, Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.resolve_left h
        simp only [edgeSpoke, h, ↓reduceDIte, Path.cast_coe]
        dsimp only [Φ, polyRealToReal1Map]; rw [polyDesc_spoke1_apply]
        change HomotopyPushout.glue (edgeAttach0 K) ContinuousMap.fst
          (⟨eOf (iOf e)⟩, ⟨j1 (iOf e)⟩) t = _
        rw [HomotopyPushout.glue_apply]
        exact hmk (eOf (iOf e)) (j1 (iOf e)) he (by rw [hj1, hne])
    · rintro ⟨v⟩
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, Ψ, HomotopyPushout.desc_inl,
        ContinuousMap.coe_mk]
      dsimp only [Φ, polyRealToReal1Map]; rw [polyDesc_vertex, realization1Vertex_def]
    · rintro ⟨e⟩
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, Ψ, HomotopyPushout.desc_inr,
        ContinuousMap.coe_mk]
      dsimp only [Φ, polyRealToReal1Map]; rw [polyDesc_hub]
      change realization1Hub K (eOf (iOf e)) = _; rw [heof_iof e, realization1Hub_def]
  exact ⟨⟨Φ, Ψ, fun x ↦ DFunLike.congr_fun hΨΦ x, fun y ↦ DFunLike.congr_fun hΦΨ y⟩,
    Φ.continuous, Ψ.continuous⟩

/-- Action of `polygonRealizationHomeomorphRealization1` on vertices. -/
@[simp] theorem polygonRealizationHomeomorphRealization1_vertex (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    polygonRealizationHomeomorphRealization1 n hn (PolygonRealization.vertex i) =
      realization1Vertex (polygonComplex n hn) i := by
  change polyRealToReal1Map n hn (PolygonRealization.vertex i) = _
  rw [polyRealToReal1Map, polyDesc_vertex]

/-- Action of `polygonRealizationHomeomorphRealization1` on hubs. -/
@[simp] theorem polygonRealizationHomeomorphRealization1_hub (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    polygonRealizationHomeomorphRealization1 n hn (PolygonRealization.hub i) =
      realization1Hub (polygonComplex n hn) (polygonEdge n hn i) := by
  change polyRealToReal1Map n hn (PolygonRealization.hub i) = _
  rw [polyRealToReal1Map, polyDesc_hub]


/-- The unified `n`-gon realization `ℂ(n)` for all `n ≥ 1`: the circle `Circle` for `n = 1`
and `PolygonRealization n _` for `n ≥ 2`. -/
abbrev Polygon : (n : ℕ) → (1 ≤ n) → Type
  | 0, hn => absurd hn (by omega)
  | 1, _ => Circle
  | n + 2, _ => PolygonRealization (n + 2) (by omega)

/-- Canonical topological space structure on `Polygon n hn`. -/
noncomputable instance instTopologicalSpacePolygon :
    (n : ℕ) → (hn : 1 ≤ n) → TopologicalSpace (Polygon n hn)
  | 0, hn => absurd hn (by omega)
  | 1, _ => inferInstanceAs (TopologicalSpace Circle)
  | n + 2, _ => inferInstanceAs (TopologicalSpace (PolygonRealization (n + 2) (by omega)))

/-- Canonical homeomorphism identifying `Polygon 1 _` with `Circle`. -/
noncomputable def polygonOneHomeomorphCircle : Polygon 1 (le_refl 1) ≃ₜ Circle :=
  Homeomorph.refl Circle

/-- Canonical homeomorphism identifying `Polygon n _` with `PolygonRealization n hn`
for `n ≥ 2`. -/
noncomputable def polygonGeTwoHomeomorph :
    (n : ℕ) → (hn : 2 ≤ n) → Polygon n (by omega) ≃ₜ PolygonRealization n hn
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | n + 2, _ => Homeomorph.refl _

end PolygonRealizationDef

/-! ### Shrinking Homotopy Equivalences -/

section ShrinkingEquivalences

private theorem pathHomotopic_cancel_edge {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path a c) (q : Path b c) : ((p.trans q.symm).symm.trans p).Homotopic q := by
  have h1 : (p.trans q.symm).symm = q.trans p.symm := by rw [Path.trans_symm, Path.symm_symm]
  rw [h1]
  exact (Path.Homotopic.trans_assoc q p.symm p).trans
    (((Path.Homotopic.refl q).hcomp (Path.Homotopic.symm_trans p)).trans
      (Path.Homotopic.trans_refl q))

private theorem pathHomotopic_cancel_edge_right {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p : Path a c) (q : Path b c) (r : Path b d) :
    (((p.trans q.symm).trans r).symm.trans ((Path.refl a).trans p)).Homotopic (r.symm.trans q) := by
  rw [Path.trans_symm]
  exact ((Path.Homotopic.refl _).hcomp (Path.Homotopic.refl_trans p)).trans
    ((Path.Homotopic.trans_assoc r.symm (p.trans q.symm).symm p).trans
      ((Path.Homotopic.refl r.symm).hcomp (pathHomotopic_cancel_edge p q)))

private theorem pathHomotopic_refl_symm_trans {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path a b) : ((Path.refl a).symm.trans p).Homotopic p := by
  rw [Path.refl_symm]; exact Path.Homotopic.refl_trans p

private theorem cast_symm_refl_trans {X : Type*} [TopologicalSpace X] {a b a' b' : X}
    (p : Path a b) (ha : a' = a) (hb : b' = b) :
    ((p.cast ha hb).symm.trans (((Path.refl a).cast ha rfl).trans p)).Homotopic
      ((Path.refl b).cast hb rfl) := by
  subst ha hb
  exact ((Path.Homotopic.refl p.symm).hcomp (Path.Homotopic.refl_trans p)).trans
    (Path.Homotopic.symm_trans p)

private theorem cast_cancel_edge_right {X : Type*} [TopologicalSpace X] {a b c d a' d' : X}
    (p : Path a c) (q : Path b c) (r : Path b d) (ha : a' = a) (hd : d' = d) :
    ((((p.trans q.symm).trans r).cast ha hd).symm.trans
      (((Path.refl a).cast ha rfl).trans p)).Homotopic ((r.symm.trans q).cast hd rfl) := by
  subst ha hd; exact pathHomotopic_cancel_edge_right p q r

private theorem cast_refl_symm_cancel_edge {X : Type*} [TopologicalSpace X] {a b c a' d' : X}
    (p : Path a c) (q : Path b c) (ha : a' = b) (hd : d' = b) :
    (((Path.refl b).cast ha hd).symm.trans
      (((p.trans q.symm).symm.cast ha rfl).trans p)).Homotopic (q.cast hd rfl) := by
  subst ha hd
  exact (pathHomotopic_refl_symm_trans _).trans (pathHomotopic_cancel_edge p q)

private theorem cast_refl_symm_trans {X : Type*} [TopologicalSpace X] {a b c a' b' c' : X}
    (r : Path a b) (q : Path b c) (ha : a' = a) (ha' : b' = a) (hb : c' = b) :
    (((Path.refl a).cast ha ha').symm.trans
      ((r.cast ha hb).trans (q.cast hb rfl))).Homotopic ((r.trans q).cast ha' rfl) := by
  subst ha ha' hb; exact pathHomotopic_refl_symm_trans _

private theorem cast_refl_symm_refl_trans {X : Type*} [TopologicalSpace X] {a b a' b' c' : X}
    (q : Path a b) (ha : a' = a) (ha' : b' = a) (hc : c' = a) :
    (((Path.refl a).cast ha ha').symm.trans
      (((Path.refl a).cast ha hc).trans (q.cast hc rfl))).Homotopic (q.cast ha' rfl) := by
  subst ha ha' hc
  exact (pathHomotopic_refl_symm_trans _).trans (Path.Homotopic.refl_trans q)

private theorem toCircle_homotopic_of_homotopic {X : Type*} [TopologicalSpace X] {x : X}
    {γ₁ γ₂ : Path x x} (h : γ₁.Homotopic γ₂) : γ₁.toCircle.Homotopic γ₂.toCircle := by
  obtain ⟨H⟩ := h
  let slice : unitInterval → Path x x := fun s ↦
    { toFun := fun t ↦ H (s, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := (H.prop' s 0 (Or.inl rfl)).trans γ₁.source
      target' := (H.prop' s 1 (Or.inr rfl)).trans γ₁.target }
  let q : unitInterval × unitInterval → unitInterval × Circle :=
    Prod.map id TauCeti.unitToCircle
  have hq_cont : Continuous q := continuous_id.prodMap TauCeti.unitToCircle.continuous
  have hq_quot : Topology.IsQuotientMap q :=
    hq_cont.isClosedMap.isQuotientMap hq_cont
      (Function.Surjective.prodMap Function.surjective_id TauCeti.unitToCircle_surjective)
  let F : unitInterval × Circle → X := fun p ↦ (slice p.1).toCircle p.2
  have hF_cont : Continuous F := hq_quot.continuous_iff.mpr <| by
    have hFq : F ∘ q = H := by funext ⟨s, t⟩; exact Path.toCircle_unitToCircle (slice s) t
    exact hFq ▸ H.continuous
  refine ⟨⟨⟨F, hF_cont⟩, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    change (slice 0).toCircle (TauCeti.unitToCircle t) = γ₁.toCircle (TauCeti.unitToCircle t)
    rw [Path.toCircle_unitToCircle, Path.toCircle_unitToCircle]; exact H.apply_zero t
  · obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    change (slice 1).toCircle (TauCeti.unitToCircle t) = γ₂.toCircle (TauCeti.unitToCircle t)
    rw [Path.toCircle_unitToCircle, Path.toCircle_unitToCircle]; exact H.apply_one t

/-- Homotopy equivalence `ℂ(2) ≃ₕ S¹` obtained by shrinking the second edge `edgePath 1` to the
basepoint `1 : Circle` and mapping `edgePath 0` to `Circle.expLoop`. -/
noncomputable def polygonTwoHomotopyEquivCircle :
    PolygonRealization 2 (by omega) ≃ₕ Circle := by
  let h2 : 2 ≤ 2 := le_refl 2
  let f : C(PolygonRealization 2 h2, Circle) :=
    polyDesc (fun _ ↦ (1 : Circle)) (fun _ ↦ 1)
      (fun i ↦ Fin.cases Circle.expLoop (fun _ ↦ Path.refl 1) i) (fun _ ↦ Path.refl 1)
  have hf_v : ∀ i : Fin 2, f (PolygonRealization.vertex i) = 1 := polyDesc_vertex _ _ _ _
  have hf_h : ∀ i : Fin 2, f (PolygonRealization.hub i) = 1 := polyDesc_hub _ _ _ _
  let hfn0 : PolygonRealization.vertex (hn := h2) (finNext (0 : Fin 2)) =
      PolygonRealization.vertex (hn := h2) 1 := congrArg _ (by decide)
  let hfn1 : PolygonRealization.vertex (hn := h2) (finNext (1 : Fin 2)) =
      PolygonRealization.vertex (hn := h2) 0 := congrArg _ (by decide)
  let s1_0 : Path (PolygonRealization.vertex (hn := h2) 1) (PolygonRealization.hub 0) :=
    (PolygonRealization.spoke1 (hn := h2) 0).cast hfn0.symm rfl
  let s1_1 : Path (PolygonRealization.vertex (hn := h2) 0) (PolygonRealization.hub 1) :=
    (PolygonRealization.spoke1 (hn := h2) 1).cast hfn1.symm rfl
  let e0 : Path (PolygonRealization.vertex (hn := h2) 0) (PolygonRealization.vertex 1) :=
    (PolygonRealization.spoke0 (hn := h2) 0).trans s1_0.symm
  let e1 : Path (PolygonRealization.vertex (hn := h2) 1) (PolygonRealization.vertex 0) :=
    (PolygonRealization.spoke0 (hn := h2) 1).trans s1_1.symm
  let loop2 : Path (PolygonRealization.vertex (hn := h2) 0) (PolygonRealization.vertex 0) :=
    e0.trans e1
  let g : C(Circle, PolygonRealization 2 h2) := loop2.toCircle
  have hfg : (f.comp g).Homotopic (ContinuousMap.id Circle) := by
    let loopF : Path (1 : Circle) 1 := (loop2.map f.continuous).cast (hf_v 0).symm (hf_v 0).symm
    have hcomp_eq : f.comp g = loopF.toCircle := by
      apply ContinuousMap.ext; intro z
      obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
      simp only [ContinuousMap.comp_apply, g, Path.toCircle_unitToCircle, loopF, Path.cast_coe]
      rfl
    have hid_eq : ContinuousMap.id Circle = Circle.expLoop.toCircle := by
      apply ContinuousMap.ext; intro z
      obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
      rw [Path.toCircle_unitToCircle]; simp [TauCeti.unitToCircle_apply, Circle.expLoop_apply]
    rw [hcomp_eq, hid_eq]
    refine toCircle_homotopic_of_homotopic ?_
    have hloop : loopF = (Circle.expLoop.trans (Path.refl 1).symm).trans
        ((Path.refl 1).trans (Path.refl 1).symm) := by
      apply Path.ext; funext t
      change f (loop2 t) = _
      dsimp only [loop2]
      rw [Path.trans_apply, Path.trans_apply]
      by_cases ht1 : (t : ℝ) ≤ 1 / 2
      · simp only [ht1, ↓reduceDIte]
        dsimp only [e0]
        rw [Path.trans_apply, Path.trans_apply]
        by_cases ht2 : 2 * (t : ℝ) ≤ 1 / 2
        · simp only [ht2, ↓reduceDIte]; exact polyDesc_spoke0_apply _ _ _ _ (0 : Fin 2) _
        · simp only [ht2, ↓reduceDIte, Path.symm_apply, Function.comp_apply, s1_0, Path.cast_coe]
          exact polyDesc_spoke1_apply _ _ _ _ (0 : Fin 2) _
      · simp only [ht1, ↓reduceDIte]
        dsimp only [e1]
        rw [Path.trans_apply, Path.trans_apply]
        by_cases ht2 : 2 * (t : ℝ) - 1 ≤ 1 / 2
        · simp only [ht2, ↓reduceDIte]; exact polyDesc_spoke0_apply _ _ _ _ (1 : Fin 2) _
        · simp only [ht2, ↓reduceDIte, Path.symm_apply, Function.comp_apply, s1_1, Path.cast_coe]
          exact polyDesc_spoke1_apply _ _ _ _ (1 : Fin 2) _
    rw [hloop, Path.refl_symm]
    exact ((Path.Homotopic.trans_refl Circle.expLoop).hcomp
      (Path.Homotopic.refl_trans (Path.refl 1))).trans (Path.Homotopic.trans_refl Circle.expLoop)
  have hgf : (g.comp f).Homotopic (ContinuousMap.id (PolygonRealization 2 h2)) := by
    have hg1 : g 1 = PolygonRealization.vertex (hn := h2) 0 := Path.toCircle_one loop2
    have hgf_v : ∀ i : Fin 2, (g.comp f) (PolygonRealization.vertex i) =
        PolygonRealization.vertex 0 := fun i ↦ by rw [ContinuousMap.comp_apply, hf_v i]; exact hg1
    have hgf_h : ∀ i : Fin 2, (g.comp f) (PolygonRealization.hub i) =
        PolygonRealization.vertex 0 := fun i ↦ by rw [ContinuousMap.comp_apply, hf_h i]; exact hg1
    let pV : ∀ i : Fin 2, Path ((g.comp f) (PolygonRealization.vertex i))
        (PolygonRealization.vertex i) := fun i ↦ match i with
      | ⟨0, _⟩ => (Path.refl _).cast (hgf_v 0) rfl
      | ⟨1, _⟩ => e1.symm.cast (hgf_v 1) rfl
    let pH : ∀ i : Fin 2, Path ((g.comp f) (PolygonRealization.hub i))
        (PolygonRealization.hub i) := fun i ↦ match i with
      | ⟨0, _⟩ => (e1.symm.trans s1_0).cast (hgf_h 0) rfl
      | ⟨1, _⟩ => s1_1.cast (hgf_h 1) rfl
    refine poly_homotopic_id (g.comp f) pV pH (fun i ↦ ?_) (fun i ↦ ?_)
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · have hs : (PolygonRealization.spoke0 (hn := h2) 0).map (g.comp f).continuous =
            (((PolygonRealization.spoke0 0).trans s1_0.symm).trans e1).cast
              (hgf_v 0) (hgf_h 0) := by
          ext t
          simp only [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply, Path.cast_coe]
          rw [polyDesc_spoke0_apply]
          change g (Circle.expLoop t) = _
          rw [Circle.expLoop_apply, Path.toCircle_exp loop2 t]
        rw [hs]
        exact cast_cancel_edge_right (PolygonRealization.spoke0 0) s1_0 e1 (hgf_v 0) (hgf_h 0)
      · have hs : (PolygonRealization.spoke0 (hn := h2) 1).map (g.comp f).continuous =
            (Path.refl (PolygonRealization.vertex 0)).cast (hgf_v 1) (hgf_h 1) := by
          ext t
          simp only [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply, Path.cast_coe,
            Path.refl_apply]
          rw [polyDesc_spoke0_apply]; exact hg1
        rw [hs]
        exact cast_refl_symm_cancel_edge (PolygonRealization.spoke0 1) s1_1 (hgf_v 1) (hgf_h 1)
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · have hs : (PolygonRealization.spoke1 (hn := h2) 0).map (g.comp f).continuous =
            (Path.refl (PolygonRealization.vertex 0)).cast (hgf_v (finNext 0)) (hgf_h 0) := by
          apply Path.ext; funext t
          change g (f (PolygonRealization.spoke1 0 t)) = _
          rw [polyDesc_spoke1_apply]; exact hg1
        have hfn0' : finNext (0 : Fin 2) = 1 := by decide
        have hsp : (PolygonRealization.spoke1 (hn := h2) 0) = s1_0.cast hfn0 rfl := by
          ext t; rfl
        have hpV : pV (finNext (0 : Fin 2)) = e1.symm.cast (hgf_v (finNext 0)) hfn0 := by
          ext t; rw [Path.cast_coe, hfn0']; rfl
        rw [hs, hsp, hpV]
        exact cast_refl_symm_trans e1.symm s1_0 (hgf_v (finNext 0)) (hgf_h 0) hfn0
      · have hs : (PolygonRealization.spoke1 (hn := h2) 1).map (g.comp f).continuous =
            (Path.refl (PolygonRealization.vertex 0)).cast (hgf_v (finNext 1)) (hgf_h 1) := by
          apply Path.ext; funext t
          change g (f (PolygonRealization.spoke1 1 t)) = _
          rw [polyDesc_spoke1_apply]; exact hg1
        have hfn1' : finNext (1 : Fin 2) = 0 := by decide
        have hsp : (PolygonRealization.spoke1 (hn := h2) 1) = s1_1.cast hfn1 rfl := by
          ext t; rfl
        have hpV : pV (finNext (1 : Fin 2)) =
            (Path.refl (PolygonRealization.vertex 0)).cast (hgf_v (finNext 1)) hfn1 := by
          ext t; rw [Path.cast_coe, hfn1']; rfl
        rw [hs, hsp, hpV]
        exact cast_refl_symm_refl_trans s1_1 (hgf_v (finNext 1)) (hgf_h 1) hfn1
  exact ⟨f, g, hgf, hfg⟩

/-- Inductive shrinking homotopy equivalence `ℂ(n) ≃ₕ ℂ(n - 1)` for `n ≥ 3`, collapsing the
last edge `edgePath (n - 1)` onto the initial vertex. -/
noncomputable def polygonStepHomotopyEquiv (n : ℕ) (hn : 3 ≤ n) :
    PolygonRealization n (by omega) ≃ₕ PolygonRealization (n - 1) (by omega) := by
  let h2 : 2 ≤ n := by omega
  let hm : 2 ≤ n - 1 := by omega
  let v0n : Fin n := ⟨0, by omega⟩
  let vPrevn : Fin n := ⟨n - 2, by omega⟩
  let vLastn : Fin n := ⟨n - 1, by omega⟩
  let v0m : Fin (n - 1) := ⟨0, by omega⟩
  let vLastm : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hnext_prev : finNext vPrevn = vLastn := by
    ext; simp only [finNext_val, vPrevn, vLastn]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hnext_last : finNext vLastn = v0n := by
    ext; simp only [finNext_val, vLastn, v0n, show n - 1 + 1 = n by omega, Nat.mod_self]
  have hnext_lastm : finNext vLastm = v0m := by
    ext; simp only [finNext_val, vLastm, v0m, show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
  let emb : Fin (n - 1) → Fin n := fun j ↦ ⟨j.1, by omega⟩
  let shrinkV : Fin n → Fin (n - 1) := fun i ↦ if hi : i.1 < n - 1 then ⟨i.1, hi⟩ else v0m
  have hshrink_emb : ∀ j : Fin (n - 1), shrinkV (emb j) = j := fun j ↦ by
    ext; simp [shrinkV, emb, j.2]
  have hshrink_next : ∀ (i : Fin n) (hi : i.1 < n - 1),
      shrinkV (finNext i) = finNext ⟨i.1, hi⟩ := by
    intro i hi
    have hfn : (finNext i).1 = i.1 + 1 := by
      simp only [finNext_val]; exact Nat.mod_eq_of_lt (by omega)
    ext; simp only [shrinkV, hfn, finNext_val]
    by_cases h : i.1 + 1 < n - 1
    · simp only [h, ↓reduceDIte, Nat.mod_eq_of_lt h]
    · simp only [show i.1 + 1 = n - 1 by omega, lt_self_iff_false, ↓reduceDIte, Nat.mod_self]; rfl
  have hemb_next : ∀ (j : Fin (n - 1)), j.1 < n - 2 → emb (finNext j) = finNext (emb j) := by
    intro j hj; ext; simp only [emb, finNext_val]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  let uF : Fin n → PolygonRealization (n - 1) hm := fun i ↦ PolygonRealization.vertex (shrinkV i)
  let vF : Fin n → PolygonRealization (n - 1) hm := fun i ↦
    if hi : i.1 < n - 1 then PolygonRealization.hub ⟨i.1, hi⟩ else PolygonRealization.vertex v0m
  let s0F : ∀ i : Fin n, Path (uF i) (vF i) := fun i ↦
    if hi : i.1 < n - 1 then
      (PolygonRealization.spoke0 ⟨i.1, hi⟩).cast (by simp [uF, shrinkV, hi]) (by simp [vF, hi])
    else
      (Path.refl (PolygonRealization.vertex v0m)).cast
        (by simp [uF, shrinkV, hi]) (by simp [vF, hi])
  let s1F : ∀ i : Fin n, Path (uF (finNext i)) (vF i) := fun i ↦
    if hi : i.1 < n - 1 then
      (PolygonRealization.spoke1 ⟨i.1, hi⟩).cast
        (by simp [uF, hshrink_next i hi]) (by simp [vF, hi])
    else
      have hilast : i = vLastn := by ext; have := i.2; simp [vLastn]; omega
      (Path.refl (PolygonRealization.vertex v0m)).cast
        (by simp [uF, hilast, hnext_last, shrinkV, v0n, v0m]; split_ifs <;> rfl) (by simp [vF, hi])
  let f : C(PolygonRealization n h2, PolygonRealization (n - 1) hm) := polyDesc uF vF s0F s1F
  let s1Prev : Path (PolygonRealization.vertex (hn := h2) vLastn) (PolygonRealization.hub vPrevn) :=
    (PolygonRealization.spoke1 vPrevn).cast (congrArg PolygonRealization.vertex hnext_prev.symm) rfl
  let s1Last : Path (PolygonRealization.vertex (hn := h2) v0n) (PolygonRealization.hub vLastn) :=
    (PolygonRealization.spoke1 vLastn).cast (congrArg PolygonRealization.vertex hnext_last.symm) rfl
  let ePrev : Path (PolygonRealization.vertex (hn := h2) vPrevn)
      (PolygonRealization.vertex vLastn) := (PolygonRealization.spoke0 vPrevn).trans s1Prev.symm
  let eLast : Path (PolygonRealization.vertex (hn := h2) vLastn)
      (PolygonRealization.vertex v0n) := (PolygonRealization.spoke0 vLastn).trans s1Last.symm
  let eMerge : Path (PolygonRealization.vertex (hn := h2) vPrevn)
      (PolygonRealization.vertex v0n) := ePrev.trans eLast
  let uG : Fin (n - 1) → PolygonRealization n h2 := fun j ↦ PolygonRealization.vertex (emb j)
  let vG : Fin (n - 1) → PolygonRealization n h2 := fun j ↦
    if j.1 < n - 2 then PolygonRealization.hub (emb j) else PolygonRealization.vertex v0n
  let s0G : ∀ j : Fin (n - 1), Path (uG j) (vG j) := fun j ↦
    if hj : j.1 < n - 2 then
      (PolygonRealization.spoke0 (emb j)).cast rfl (by simp [vG, hj])
    else
      have hjlast : emb j = vPrevn := by ext; have := j.2; simp [emb, vPrevn]; omega
      eMerge.cast (by simp [uG, hjlast]) (by simp [vG, hj])
  let s1G : ∀ j : Fin (n - 1), Path (uG (finNext j)) (vG j) := fun j ↦
    if hj : j.1 < n - 2 then
      (PolygonRealization.spoke1 (emb j)).cast (by simp [uG, hemb_next j hj]) (by simp [vG, hj])
    else
      have hjlast : j = vLastm := by ext; have := j.2; simp [vLastm]; omega
      (Path.refl (PolygonRealization.vertex v0n)).cast
        (by simp [uG, hjlast, hnext_lastm, emb, v0n, v0m]) (by simp [vG, hj])
  let g : C(PolygonRealization (n - 1) hm, PolygonRealization n h2) := polyDesc uG vG s0G s1G
  have hfg : (f.comp g).Homotopic (ContinuousMap.id (PolygonRealization (n - 1) hm)) := by
    have hfg_v : ∀ j : Fin (n - 1), (f.comp g) (PolygonRealization.vertex j) =
        PolygonRealization.vertex j := fun j ↦ by
      rw [ContinuousMap.comp_apply, polyDesc_vertex, polyDesc_vertex]
      simp [uF, hshrink_emb]
    have hfg_h_lt : ∀ j : Fin (n - 1), j.1 < n - 2 →
        (f.comp g) (PolygonRealization.hub j) = PolygonRealization.hub j := fun j hj ↦ by
      rw [ContinuousMap.comp_apply, polyDesc_hub]; simp only [vG, hj, ↓reduceIte]
      rw [polyDesc_hub]; simp [vF, j.2, emb]
    have hfg_h_last : (f.comp g) (PolygonRealization.hub vLastm) =
        PolygonRealization.vertex (finNext vLastm) := by
      rw [ContinuousMap.comp_apply, polyDesc_hub]
      simp only [vG, vLastm, lt_self_iff_false, ↓reduceIte]
      rw [polyDesc_vertex, hnext_lastm]; simp [uF, shrinkV, v0n, v0m]; split_ifs <;> rfl
    let pV : ∀ j : Fin (n - 1), Path ((f.comp g) (PolygonRealization.vertex j))
        (PolygonRealization.vertex j) := fun j ↦ (Path.refl _).cast (hfg_v j) rfl
    let pH : ∀ j : Fin (n - 1), Path ((f.comp g) (PolygonRealization.hub j))
        (PolygonRealization.hub j) := fun j ↦
      if hj : j.1 < n - 2 then (Path.refl _).cast (hfg_h_lt j hj) rfl
      else
        have hjlast : j = vLastm := by ext; have := j.2; simp [vLastm]; omega
        (PolygonRealization.spoke1 j).cast (by subst hjlast; exact hfg_h_last) rfl
    refine poly_homotopic_id (f.comp g) pV pH (fun j ↦ ?_) (fun j ↦ ?_)
    · by_cases hj : j.1 < n - 2
      · have hs : (PolygonRealization.spoke0 j).map (f.comp g).continuous =
            (PolygonRealization.spoke0 j).cast (hfg_v j) (hfg_h_lt j hj) := by
          ext t; simp only [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply,
            Path.cast_coe]
          rw [polyDesc_spoke0_apply]; simp only [s0G, hj, ↓reduceDIte, Path.cast_coe]
          rw [polyDesc_spoke0_apply]; simp [s0F, j.2, emb]
        rw [hs, show pH j = (Path.refl _).cast (hfg_h_lt j hj) rfl by
          simp only [pH, hj, ↓reduceDIte]]
        exact cast_symm_refl_trans (PolygonRealization.spoke0 j) (hfg_v j) (hfg_h_lt j hj)
      · have hjlast : j = vLastm := by ext; have := j.2; simp [vLastm]; omega
        subst hjlast
        have hs : (PolygonRealization.spoke0 vLastm).map (f.comp g).continuous =
            ((PolygonRealization.edgePath vLastm).trans (Path.refl _)).cast
              (hfg_v vLastm) hfg_h_last := by
          apply Path.ext; funext t
          change f (g (PolygonRealization.spoke0 vLastm t)) = _
          rw [polyDesc_spoke0_apply]
          simp only [s0G, show ¬vLastm.1 < n - 2 by simp [vLastm], ↓reduceDIte, Path.cast_coe,
            eMerge, Path.trans_apply, PolygonRealization.edgePath_def]
          by_cases ht1 : (t : ℝ) ≤ 1 / 2
          · simp only [ht1, ↓reduceDIte, ePrev, Path.trans_apply, Path.symm_apply,
              Function.comp_apply, s1Prev, Path.cast_coe]
            by_cases ht2 : 2 * (t : ℝ) ≤ 1 / 2
            · simp only [ht2, ↓reduceDIte]
              rw [polyDesc_spoke0_apply]; simp [s0F, vPrevn, vLastm, (by omega : n - 2 < n - 1)]
            · simp only [ht2, ↓reduceDIte]
              rw [polyDesc_spoke1_apply]; simp [s1F, vPrevn, vLastm, (by omega : n - 2 < n - 1)]
          · simp only [ht1, ↓reduceDIte, eLast, Path.trans_apply, Path.symm_apply,
              Function.comp_apply, s1Last, Path.cast_coe, Path.refl_apply, hnext_lastm]
            by_cases ht2 : 2 * (t : ℝ) - 1 ≤ 1 / 2
            · simp only [ht2, ↓reduceDIte]; rw [polyDesc_spoke0_apply]; simp [s0F, vLastn]
            · simp only [ht2, ↓reduceDIte]; rw [polyDesc_spoke1_apply]; simp [s1F, vLastn]
        rw [hs, show pH vLastm = (PolygonRealization.spoke1 vLastm).cast hfg_h_last rfl by
          simp [pH, vLastm]]
        have h1 := cast_cancel_edge_right (PolygonRealization.spoke0 vLastm)
          (PolygonRealization.spoke1 vLastm) (Path.refl _) (hfg_v vLastm) hfg_h_last
        refine h1.trans ?_
        have h2 : ∀ {a : PolygonRealization (n - 1) hm}
            (ha : a = PolygonRealization.vertex (finNext vLastm)),
            (((Path.refl _).symm.trans (PolygonRealization.spoke1 vLastm)).cast ha rfl).Homotopic
              ((PolygonRealization.spoke1 vLastm).cast ha rfl) := by
          rintro _ rfl; exact pathHomotopic_refl_symm_trans _
        exact h2 hfg_h_last
    · by_cases hj : j.1 < n - 2
      · have hs : (PolygonRealization.spoke1 j).map (f.comp g).continuous =
            (PolygonRealization.spoke1 j).cast (hfg_v (finNext j)) (hfg_h_lt j hj) := by
          ext t; simp only [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply,
            Path.cast_coe]
          rw [polyDesc_spoke1_apply]; simp only [s1G, hj, ↓reduceDIte, Path.cast_coe]
          rw [polyDesc_spoke1_apply]; simp [s1F, j.2, emb]
        rw [hs, show pH j = (Path.refl _).cast (hfg_h_lt j hj) rfl by
          simp only [pH, hj, ↓reduceDIte]]
        exact cast_symm_refl_trans (PolygonRealization.spoke1 j) (hfg_v (finNext j))
          (hfg_h_lt j hj)
      · have hjlast : j = vLastm := by ext; have := j.2; simp [vLastm]; omega
        subst hjlast
        have hs : (PolygonRealization.spoke1 vLastm).map (f.comp g).continuous =
            (Path.refl (PolygonRealization.vertex (finNext vLastm))).cast
              (hfg_v (finNext vLastm)) hfg_h_last := by
          ext t; simp only [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply,
            Path.cast_coe, Path.refl_apply]
          rw [polyDesc_spoke1_apply]
          simp only [s1G, vLastm, lt_self_iff_false, ↓reduceDIte, Path.cast_coe, Path.refl_apply]
          rw [polyDesc_vertex, hnext_lastm]; simp [uF, shrinkV, v0n, v0m]; split_ifs <;> rfl
        rw [hs, show pH vLastm = (PolygonRealization.spoke1 vLastm).cast hfg_h_last rfl by
          simp [pH, vLastm]]
        exact cast_refl_symm_refl_trans (PolygonRealization.spoke1 vLastm)
          (hfg_v (finNext vLastm)) hfg_h_last rfl
  have hgf : (g.comp f).Homotopic (ContinuousMap.id (PolygonRealization n h2)) := by
    have hgf_v_lt : ∀ i : Fin n, i.1 < n - 1 →
        (g.comp f) (PolygonRealization.vertex i) = PolygonRealization.vertex i := fun i hi ↦ by
      rw [ContinuousMap.comp_apply, polyDesc_vertex, polyDesc_vertex]
      simp only [uG, shrinkV, hi, ↓reduceDIte]; rfl
    have hgf_v_last : (g.comp f) (PolygonRealization.vertex vLastn) =
        PolygonRealization.vertex v0n := by
      rw [ContinuousMap.comp_apply, polyDesc_vertex, polyDesc_vertex]
      simp [uG, shrinkV, vLastn, emb, v0n, v0m]
    have hgf_h_lt : ∀ i : Fin n, i.1 < n - 2 →
        (g.comp f) (PolygonRealization.hub i) = PolygonRealization.hub i := fun i hi ↦ by
      have hi' : i.1 < n - 1 := by omega
      rw [ContinuousMap.comp_apply, polyDesc_hub]; simp only [vF, hi', ↓reduceDIte]
      rw [polyDesc_hub]; simp [vG, hi, emb]
    have hgf_h_prev : (g.comp f) (PolygonRealization.hub vPrevn) =
        PolygonRealization.vertex v0n := by
      have hi' : vPrevn.1 < n - 1 := by simp [vPrevn]; omega
      rw [ContinuousMap.comp_apply, polyDesc_hub]; simp only [vF, hi', ↓reduceDIte]
      rw [polyDesc_hub]; simp [vG, vPrevn]
    have hgf_h_last : (g.comp f) (PolygonRealization.hub vLastn) =
        PolygonRealization.vertex v0n := by
      rw [ContinuousMap.comp_apply, polyDesc_hub]
      simp only [vF, vLastn, lt_self_iff_false, ↓reduceDIte]
      rw [polyDesc_vertex]
    let pV : ∀ i : Fin n, Path ((g.comp f) (PolygonRealization.vertex i))
        (PolygonRealization.vertex i) := fun i ↦
      if hi : i.1 < n - 1 then (Path.refl _).cast (hgf_v_lt i hi) rfl
      else
        have hilast : i = vLastn := by ext; have := i.2; simp [vLastn]; omega
        eLast.symm.cast (by subst hilast; exact hgf_v_last)
          (congrArg PolygonRealization.vertex hilast)
    let pH : ∀ i : Fin n, Path ((g.comp f) (PolygonRealization.hub i))
        (PolygonRealization.hub i) := fun i ↦
      if h1 : i.1 < n - 2 then (Path.refl _).cast (hgf_h_lt i h1) rfl
      else if hi : i.1 < n - 1 then
        have hiprev : i = vPrevn := by ext; simp [vPrevn]; omega
        (eLast.symm.trans s1Prev).cast (by subst hiprev; exact hgf_h_prev)
          (congrArg PolygonRealization.hub hiprev)
      else
        have hilast : i = vLastn := by ext; have := i.2; simp [vLastn]; omega
        s1Last.cast (by subst hilast; exact hgf_h_last) (congrArg PolygonRealization.hub hilast)
    refine poly_homotopic_id (g.comp f) pV pH (fun i ↦ ?_) (fun i ↦ ?_)
    · by_cases h1 : i.1 < n - 2
      · have hi : i.1 < n - 1 := by omega
        have hs : (PolygonRealization.spoke0 i).map (g.comp f).continuous =
            (PolygonRealization.spoke0 i).cast (hgf_v_lt i hi) (hgf_h_lt i h1) := by
          ext t; simp only [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply,
            Path.cast_coe]
          rw [polyDesc_spoke0_apply]; simp only [s0F, hi, ↓reduceDIte, Path.cast_coe]
          rw [polyDesc_spoke0_apply]; simp [s0G, h1, emb]
        rw [hs,
          show pV i = (Path.refl _).cast (hgf_v_lt i hi) rfl by simp only [pV, hi, ↓reduceDIte],
          show pH i = (Path.refl _).cast (hgf_h_lt i h1) rfl by simp only [pH, h1, ↓reduceDIte]]
        exact cast_symm_refl_trans (PolygonRealization.spoke0 i) (hgf_v_lt i hi) (hgf_h_lt i h1)
      · by_cases hi : i.1 < n - 1
        · have hiprev : i = vPrevn := by ext; simp [vPrevn]; omega
          subst hiprev
          have hs : (PolygonRealization.spoke0 vPrevn).map (g.comp f).continuous =
              eMerge.cast (hgf_v_lt vPrevn hi) hgf_h_prev := by
            ext t; simp only [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply,
              Path.cast_coe]
            rw [polyDesc_spoke0_apply]; simp only [s0F, hi, ↓reduceDIte, Path.cast_coe]
            rw [polyDesc_spoke0_apply]; simp [s0G, vPrevn]
          rw [hs, show pV vPrevn = (Path.refl _).cast (hgf_v_lt vPrevn hi) rfl by
              simp only [pV, hi, ↓reduceDIte],
            show pH vPrevn = (eLast.symm.trans s1Prev).cast hgf_h_prev rfl by simp [pH, vPrevn, hi]]
          exact cast_cancel_edge_right (PolygonRealization.spoke0 vPrevn) s1Prev eLast
            (hgf_v_lt vPrevn hi) hgf_h_prev
        · have hilast : i = vLastn := by ext; have := i.2; simp [vLastn]; omega
          subst hilast
          have hs : (PolygonRealization.spoke0 vLastn).map (g.comp f).continuous =
              (Path.refl (PolygonRealization.vertex v0n)).cast hgf_v_last hgf_h_last := by
            ext t; simp only [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply,
              Path.cast_coe, Path.refl_apply]
            rw [polyDesc_spoke0_apply]
            simp only [s0F, vLastn, lt_self_iff_false, ↓reduceDIte, Path.cast_coe, Path.refl_apply]
            rw [polyDesc_vertex]
          have hpH : pH vLastn = s1Last.cast hgf_h_last rfl := by
            simp only [pH, h1, ↓reduceDIte, hi]
          rw [hs, show pV vLastn = eLast.symm.cast hgf_v_last rfl by simp [pV, vLastn], hpH]
          exact cast_refl_symm_cancel_edge (PolygonRealization.spoke0 vLastn) s1Last
            hgf_v_last hgf_h_last
    · by_cases h1 : i.1 < n - 2
      · have hi : i.1 < n - 1 := by omega
        have hni : (finNext i).1 < n - 1 := by
          simp only [finNext_val]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hs : (PolygonRealization.spoke1 i).map (g.comp f).continuous =
            (PolygonRealization.spoke1 i).cast (hgf_v_lt (finNext i) hni) (hgf_h_lt i h1) := by
          ext t; simp only [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply,
            Path.cast_coe]
          rw [polyDesc_spoke1_apply]; simp only [s1F, hi, ↓reduceDIte, Path.cast_coe]
          rw [polyDesc_spoke1_apply]; simp [s1G, h1, emb]
        rw [hs, show pV (finNext i) = (Path.refl _).cast (hgf_v_lt (finNext i) hni) rfl by
            simp only [pV, hni, ↓reduceDIte],
          show pH i = (Path.refl _).cast (hgf_h_lt i h1) rfl by simp only [pH, h1, ↓reduceDIte]]
        exact cast_symm_refl_trans (PolygonRealization.spoke1 i) (hgf_v_lt (finNext i) hni)
          (hgf_h_lt i h1)
      · by_cases hi : i.1 < n - 1
        · have hiprev : i = vPrevn := by ext; simp [vPrevn]; omega
          subst hiprev
          have hgf_vn : (g.comp f) (PolygonRealization.vertex (finNext vPrevn)) =
              PolygonRealization.vertex v0n := by rw [hnext_prev]; exact hgf_v_last
          have hs : (PolygonRealization.spoke1 vPrevn).map (g.comp f).continuous =
              (Path.refl (PolygonRealization.vertex v0n)).cast hgf_vn hgf_h_prev := by
            ext t; simp only [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply,
              Path.cast_coe, Path.refl_apply]
            rw [polyDesc_spoke1_apply]; simp only [s1F, hi, ↓reduceDIte, Path.cast_coe]
            rw [polyDesc_spoke1_apply]; simp [s1G, vPrevn]
          have hpV : pV (finNext vPrevn) = eLast.symm.cast hgf_vn
              (congrArg PolygonRealization.vertex hnext_prev) := by
            ext t; simp [pV, hnext_prev, vLastn]
          have hsp1 : PolygonRealization.spoke1 (hn := h2) vPrevn =
              s1Prev.cast (congrArg PolygonRealization.vertex hnext_prev) rfl := by ext t; rfl
          rw [hs, hpV, show pH vPrevn = (eLast.symm.trans s1Prev).cast hgf_h_prev rfl by
            simp [pH, vPrevn, hi], hsp1]
          exact cast_refl_symm_trans eLast.symm s1Prev hgf_vn hgf_h_prev
            (congrArg PolygonRealization.vertex hnext_prev)
        · have hilast : i = vLastn := by ext; have := i.2; simp [vLastn]; omega
          subst hilast
          have h0lt : v0n.1 < n - 1 := by simp [v0n]; omega
          have hgf_vn : (g.comp f) (PolygonRealization.vertex (finNext vLastn)) =
              PolygonRealization.vertex v0n := by rw [hnext_last]; exact hgf_v_lt v0n h0lt
          have hs : (PolygonRealization.spoke1 vLastn).map (g.comp f).continuous =
              (Path.refl (PolygonRealization.vertex v0n)).cast hgf_vn hgf_h_last := by
            ext t; simp only [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply,
              Path.cast_coe, Path.refl_apply]
            rw [polyDesc_spoke1_apply]
            simp only [s1F, vLastn, lt_self_iff_false, ↓reduceDIte, Path.cast_coe, Path.refl_apply]
            rw [polyDesc_vertex]
          have hpV : pV (finNext vLastn) = (Path.refl (PolygonRealization.vertex v0n)).cast hgf_vn
              (congrArg PolygonRealization.vertex hnext_last) := by
            ext t; simp [pV, hnext_last, h0lt]
          have hpH : pH vLastn = s1Last.cast hgf_h_last rfl := by
            simp only [pH, h1, ↓reduceDIte, hi]
          have hsp1 : PolygonRealization.spoke1 (hn := h2) vLastn =
              s1Last.cast (congrArg PolygonRealization.vertex hnext_last) rfl := by ext t; rfl
          rw [hs, hpV, hpH, hsp1]
          exact cast_refl_symm_refl_trans s1Last hgf_vn hgf_h_last
            (congrArg PolygonRealization.vertex hnext_last)
  exact ⟨f, g, hgf, hfg⟩

/-- Iterated shrinking homotopy equivalence `ℂ(n) ≃ₕ S¹` for every `n ≥ 2`. -/
noncomputable def polygonHomotopyEquivCircle :
    (n : ℕ) → (hn : 2 ≤ n) → PolygonRealization n hn ≃ₕ Circle
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | 2, _ => polygonTwoHomotopyEquivCircle
  | n + 3, _ =>
    (polygonStepHomotopyEquiv (n + 3) (by omega)).trans
      (polygonHomotopyEquivCircle (n + 2) (by omega))

end ShrinkingEquivalences


end

end Papers.arxiv_2504_20363
