module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24866.TreeGraphs
public import Papers.arxiv_2510_24866.ConcreteDiagrams
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Tree Diagram Relabeling Symmetry and Orbit-Stabilizer (Section 3.3)

Formalization of internal/external relabeling symmetry, tree automorphism rigidity, leaf-labeled
diagrams, and the Orbit-Stabilizer channel count formula (`counting.tex:239, 914, 942, 944`) of
Mohammad Alminawi, *Covariance of Scattering Amplitudes from Counting Carefully*,
`arXiv:2510.24866v3` (`CC BY 4.0`, `counting.tex`).

## Main declarations

- `relabelInternal`, `eq_id_of_aut_fix_leaves`, `relabelInternal_eq_self_iff`,
  `LeafLabeledDiagram`, `card_treeFeynmanGraph_eq_factorial_mul_card_leafLabeledDiagram`: free
  internal-vertex relabeling action of `Equiv.Perm (Fin k)` on `TreeFeynmanGraph n k`, tree
  automorphism rigidity under leaf fixation, and quotient cardinality
  `k! * |LeafLabeledDiagram n k|`.
- `relabelExternal`, `diagramAutStabilizerEquiv`, `card_orbit_mul_card_diagramAut`,
  `card_diagramAut_dvd_factorial`, `card_orbit_leafLabeledDiagram`, `card_orbit_star4`,
  `card_orbit_cubicPair4`, `card_orbit_snowflake6`, `card_orbit_caterpillar6`: external-leg
  permutation action on `LeafLabeledDiagram n k`, stabilizer identification with
  `diagramAutGroup T`, Orbit-Stabilizer formula `n! / |Aut(T)|`, and concrete channel counts.
-/

public section

namespace Papers.arxiv_2510_24866

open SimpleGraph
open scoped Papers.arxiv_2510_24866

/-! ### 1. Free Internal Relabeling and Tree Rigidity -/

section InternalRelabeling

private lemma ncard_neighborSet_iso' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (φ v)).ncard := by
  rw [← φ.image_neighborSet (v := v), Set.ncard_image_of_injective _ φ.injective]

private lemma isSeriesReduced_comap_sumCongr {n k : ℕ} (T : TreeFeynmanGraph n k)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k)) :
    IsSeriesReduced n k (T.1.comap (Equiv.sumCongr σ τ)) := by
  classical
  let hiso := SimpleGraph.Iso.comap (Equiv.sumCongr σ τ) T.1
  rw [isSeriesReduced_def]
  refine ⟨hiso.isTree_iff.mpr T.isTree, fun i ↦ ?_, fun u ↦ ?_⟩
  · rw [ncard_neighborSet_iso' hiso (.inl i), SimpleGraph.ncard_neighborSet]
    exact T.degree_inl (σ i)
  · rw [ncard_neighborSet_iso' hiso (.inr u), SimpleGraph.ncard_neighborSet]
    exact T.three_le_degree_inr (τ u)

/-- Relabel the `k` internal vertices of a tree Feynman diagram `T` by `τ : Equiv.Perm (Fin k)`,
defined via `comap` by `Sum.map id τ.symm` so that `Equiv.Perm (Fin k)` acts on the left. -/
def relabelInternal {n k : ℕ} (τ : Equiv.Perm (Fin k)) (T : TreeFeynmanGraph n k) :
    TreeFeynmanGraph n k :=
  ⟨T.1.comap (Equiv.sumCongr (Equiv.refl (Fin n)) τ.symm),
    isSeriesReduced_comap_sumCongr T 1 τ.symm⟩

theorem relabelInternal_def {n k : ℕ} (τ : Equiv.Perm (Fin k)) (T : TreeFeynmanGraph n k) :
    (relabelInternal τ T).1 = T.1.comap (Equiv.sumCongr (Equiv.refl (Fin n)) τ.symm) := by rfl

@[simp, grind =]
theorem relabelInternal_adj_iff {n k : ℕ} (τ : Equiv.Perm (Fin k)) (T : TreeFeynmanGraph n k)
    (x y : Fin n ⊕ Fin k) :
    (relabelInternal τ T).1.Adj x y ↔ T.1.Adj (Sum.map id τ.symm x) (Sum.map id τ.symm y) := by
  rfl

@[simp]
theorem relabelInternal_one {n k : ℕ} (T : TreeFeynmanGraph n k) :
    relabelInternal (1 : Equiv.Perm (Fin k)) T = T := by
  ext x y; rw [relabelInternal_adj_iff, show (1 : Equiv.Perm (Fin k)).symm = 1 from rfl]; simp

@[simp]
theorem relabelInternal_mul {n k : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin k)) (T : TreeFeynmanGraph n k) :
    relabelInternal (τ₁ * τ₂) T = relabelInternal τ₁ (relabelInternal τ₂ T) := by
  ext x y; rcases x with i | u <;> rcases y with j | v <;>
    simp [relabelInternal_adj_iff, show ∀ w : Fin k, (τ₁ * τ₂).symm w = τ₂.symm (τ₁.symm w)
      from fun _ ↦ rfl]

/-- Left action of `Equiv.Perm (Fin k)` on `TreeFeynmanGraph n k` by internal relabeling. -/
instance instMulActionPermTreeFeynmanGraph (n k : ℕ) :
    MulAction (Equiv.Perm (Fin k)) (TreeFeynmanGraph n k) where
  smul := relabelInternal; one_smul := relabelInternal_one; mul_smul := relabelInternal_mul

theorem smul_treeFeynmanGraph_def {n k : ℕ} (τ : Equiv.Perm (Fin k)) (T : TreeFeynmanGraph n k) :
    τ • T = relabelInternal τ T := by rfl

private lemma exists_leaf_path_avoiding {n k : ℕ} (T : TreeFeynmanGraph n k)
    (u : Fin k) {a : Fin n ⊕ Fin k} (ha : T.1.Adj (.inr u) a) :
    ∃ (i : Fin n) (p : T.1.Walk a (.inl i)), p.IsPath ∧ .inr u ∉ p.support := by
  classical
  let s : Set ℕ := {m | ∃ (x : Fin n ⊕ Fin k) (p : T.1.Walk a x),
    p.IsPath ∧ .inr u ∉ p.support ∧ p.length = m}
  have hs_fin : s.Finite := (Set.finite_le_nat T.1.edgeFinset.card).subset
    fun _ ⟨_, p, hp, _, hm⟩ ↦ hm ▸ hp.isTrail.length_le_card_edgeFinset
  obtain ⟨m, ⟨x, p, hp, hu, rfl⟩, hmax⟩ := hs_fin.exists_maximal
    ⟨0, ⟨a, .nil, .nil, by simp [ha.ne], rfl⟩⟩
  have hq : (Walk.cons ha p).IsPath := hp.cons hu
  have hx_leaf : T.1.IsLeaf x := by
    by_contra hnl
    have hadj_pen : T.1.Adj x (Walk.cons ha p).penultimate :=
      ((Walk.cons ha p).adj_penultimate Walk.not_nil_cons).symm
    obtain ⟨y, hadj, hy_ne⟩ : ∃ y, T.1.Adj x y ∧ y ≠ (Walk.cons ha p).penultimate := by
      by_contra! hall; exact hnl ⟨_, hadj_pen, hall⟩
    have hy_not_q : y ∉ (Walk.cons ha p).support := fun hyq ↦
      hy_ne (T.isTree.isAcyclic.eq_penultimate_of_adj_end hq hadj hyq)
    have hu' : .inr u ∉ (p.concat hadj).support := by
      rw [Walk.support_concat, List.mem_append, List.mem_singleton]
      rintro (h | rfl)
      · exact hu h
      · exact hy_not_q (Walk.start_mem_support _)
    have hle := hmax ⟨y, p.concat hadj,
      hp.concat (fun h ↦ hy_not_q (List.mem_cons_of_mem _ h)) hadj, hu',
      Walk.length_concat p hadj⟩ (Nat.le_succ p.length)
    omega
  rcases x with i | v
  · exact ⟨i, p, hp, hu⟩
  · exact absurd hx_leaf (T.not_isLeaf_inr v)

/-- Tree rigidity: any graph automorphism of a `TreeFeynmanGraph` fixing every external leaf
`.inl i` is the identity automorphism. -/
theorem eq_id_of_aut_fix_leaves {n k : ℕ} (T : TreeFeynmanGraph n k) (φ : T.1 ≃g T.1)
    (hfix : ∀ i : Fin n, φ (.inl i) = .inl i) : φ = SimpleGraph.Iso.refl := by
  ext x; rcases x with i | u
  · exact hfix i
  obtain ⟨a, ha, b, hb, hab⟩ := T.isNonLeaf_inr u
  rw [SimpleGraph.mem_neighborSet] at ha hb
  obtain ⟨i₁, p₁, hp₁, hu₁⟩ := exists_leaf_path_avoiding T u ha
  obtain ⟨i₂, p₂, hp₂, hu₂⟩ := exists_leaf_path_avoiding T u hb
  let q₁ : T.1.Walk (.inr u) (.inl i₁) := .cons ha p₁
  let q₂ : T.1.Walk (.inr u) (.inl i₂) := .cons hb p₂
  have hq₁ : q₁.IsPath := hp₁.cons hu₁
  have hq₂ : q₂.IsPath := hp₂.cons hu₂
  have hdisj : q₁.reverse.support.Disjoint q₂.support.tail := by
    rw [show q₂.support.tail = p₂.support from rfl, List.disjoint_left]
    intro z hz1 hz2; rw [Walk.support_reverse, List.mem_reverse] at hz1
    have hzu : z ≠ .inr u := fun h ↦ hu₂ (h ▸ hz2)
    have hz2' : z ∈ q₂.support := List.mem_cons_of_mem _ hz2
    have hpath_eq : q₁.takeUntil z hz1 = q₂.takeUntil z hz2' :=
      Subtype.ext_iff.mp <| T.isTree.isAcyclic.subsingleton_path (.inr u) z |>.elim
        ⟨_, hq₁.takeUntil hz1⟩ ⟨_, hq₂.takeUntil hz2'⟩
    have hsnd := congrArg Walk.snd hpath_eq
    rw [Walk.snd_takeUntil hzu, Walk.snd_takeUntil hzu] at hsnd
    exact hab (by simpa [q₁, q₂] using hsnd)
  let Q : T.1.Walk (.inl i₁) (.inl i₂) := q₁.reverse.append q₂
  have hQ : Q.IsPath := by rw [Walk.isPath_append]; exact ⟨hq₁.reverse, hq₂.tail, hdisj⟩
  have hQ_map : ((Q.map φ.toHom).copy (hfix i₁) (hfix i₂)).IsPath := by
    rw [Walk.isPath_copy]; exact hQ.map φ.injective
  have hQ_eq := Subtype.ext_iff.mp <|
    T.isTree.isAcyclic.subsingleton_path (.inl i₁) (.inl i₂) |>.elim ⟨_, hQ_map⟩ ⟨Q, hQ⟩
  have hsupp : Q.support.map φ = Q.support := by
    simpa [Walk.support_copy, Walk.support_map] using congrArg Walk.support hQ_eq
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (show (.inr u : Fin n ⊕ Fin k) ∈ Q.support by
    rw [Walk.support_append]; exact List.mem_append_left _ q₁.reverse.end_mem_support)
  have hidx_map := congrArg (fun l : List (Fin n ⊕ Fin k) ↦ l[idx]?) hsupp
  rw [List.getElem?_map, List.getElem?_eq_getElem hidx] at hidx_map
  simpa [heq] using hidx_map

/-- The internal-relabeling action of `Equiv.Perm (Fin k)` on `TreeFeynmanGraph n k` is free. -/
theorem relabelInternal_eq_self_iff {n k : ℕ} (τ : Equiv.Perm (Fin k))
    (T : TreeFeynmanGraph n k) : relabelInternal τ T = T ↔ τ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, relabelInternal_one]⟩
  let φ : T.1 ≃g T.1 :=
    { toEquiv := Equiv.sumCongr (Equiv.refl (Fin n)) τ.symm
      map_rel_iff' := fun {x y} ↦ by
        simpa [relabelInternal_adj_iff] using
          congrArg (fun S : TreeFeynmanGraph n k ↦ S.1.Adj x y) h }
  have hsymm : τ.symm = 1 := Equiv.ext fun u ↦ Sum.inr.inj
    (congrArg (fun ψ : T.1 ≃g T.1 ↦ ψ (.inr u)) (eq_id_of_aut_fix_leaves T φ fun _ ↦ rfl))
  exact Equiv.ext fun u ↦ by
    simpa using (congrArg (fun e : Equiv.Perm (Fin k) ↦ e (τ u)) hsymm).symm

instance instIsCancelSMulPermTreeFeynmanGraph (n k : ℕ) :
    IsCancelSMul (Equiv.Perm (Fin k)) (TreeFeynmanGraph n k) :=
  (isCancelSMul_iff_eq_one_of_smul_eq).mpr fun τ T h ↦ (relabelInternal_eq_self_iff τ T).mp h

/-- Leaf-labeled tree Feynman diagrams (`n` external leaves, `k` unlabeled internal vertices),
defined as the quotient of `TreeFeynmanGraph n k` by internal-vertex relabelings. -/
abbrev LeafLabeledDiagram (n k : ℕ) : Type :=
  Quotient (MulAction.orbitRel (Equiv.Perm (Fin k)) (TreeFeynmanGraph n k))

/-- Scoped `Fintype` instance on `LeafLabeledDiagram n k`. -/
noncomputable scoped instance instFintypeLeafLabeledDiagram (n k : ℕ) :
    Fintype (LeafLabeledDiagram n k) := by classical exact Quotient.fintype _

/-- Canonical quotient map from `TreeFeynmanGraph n k` to `LeafLabeledDiagram n k`. -/
def LeafLabeledDiagram.mk {n k : ℕ} (T : TreeFeynmanGraph n k) : LeafLabeledDiagram n k := ⟦T⟧

theorem LeafLabeledDiagram.mk_def {n k : ℕ} (T : TreeFeynmanGraph n k) :
    LeafLabeledDiagram.mk T = ⟦T⟧ := by rfl

theorem LeafLabeledDiagram.mk_eq_iff {n k : ℕ} {T₁ T₂ : TreeFeynmanGraph n k} :
    (⟦T₁⟧ : LeafLabeledDiagram n k) = ⟦T₂⟧ ↔
      ∃ τ : Equiv.Perm (Fin k), relabelInternal τ T₂ = T₁ := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]; rfl

@[simp]
theorem LeafLabeledDiagram.mk_relabelInternal {n k : ℕ} (τ : Equiv.Perm (Fin k))
    (T : TreeFeynmanGraph n k) : (⟦relabelInternal τ T⟧ : LeafLabeledDiagram n k) = ⟦T⟧ := by
  rw [LeafLabeledDiagram.mk_eq_iff]; exact ⟨τ, rfl⟩

/-- Since `Equiv.Perm (Fin k)` acts freely on `TreeFeynmanGraph n k`, every leaf-labeled diagram
represents exactly `k!` internal-labeled trees (`counting.tex:914, 942`). -/
theorem card_treeFeynmanGraph_eq_factorial_mul_card_leafLabeledDiagram (n k : ℕ) :
    Fintype.card (TreeFeynmanGraph n k) =
      k.factorial * Fintype.card (LeafLabeledDiagram n k) := by
  have heq := MulAction.selfEquivOrbitsQuotientProd (G := Equiv.Perm (Fin k))
    (X := TreeFeynmanGraph n k) fun T ↦ IsCancelSMul.stabilizer_eq_bot T
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, mul_comm]

end InternalRelabeling

/-! ### 2. External Relabeling and Orbit-Stabilizer (`n! / |Aut|`) -/

section ExternalRelabeling

/-- Relabel the `n` external leaves of a tree Feynman diagram `T` by `σ : Equiv.Perm (Fin n)`. -/
def relabelExternal {n k : ℕ} (σ : Equiv.Perm (Fin n)) (T : TreeFeynmanGraph n k) :
    TreeFeynmanGraph n k :=
  ⟨T.1.comap (Equiv.sumCongr σ.symm (Equiv.refl (Fin k))),
    isSeriesReduced_comap_sumCongr T σ.symm 1⟩

theorem relabelExternal_def {n k : ℕ} (σ : Equiv.Perm (Fin n)) (T : TreeFeynmanGraph n k) :
    (relabelExternal σ T).1 = T.1.comap (Equiv.sumCongr σ.symm (Equiv.refl (Fin k))) := by rfl

@[simp, grind =]
theorem relabelExternal_adj_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) (T : TreeFeynmanGraph n k)
    (x y : Fin n ⊕ Fin k) :
    (relabelExternal σ T).1.Adj x y ↔ T.1.Adj (Sum.map σ.symm id x) (Sum.map σ.symm id y) := by
  rfl

@[simp]
theorem relabelExternal_one {n k : ℕ} (T : TreeFeynmanGraph n k) :
    relabelExternal (1 : Equiv.Perm (Fin n)) T = T := by
  ext x y; rw [relabelExternal_adj_iff, show (1 : Equiv.Perm (Fin n)).symm = 1 from rfl]; simp

@[simp]
theorem relabelExternal_mul {n k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (T : TreeFeynmanGraph n k) :
    relabelExternal (σ₁ * σ₂) T = relabelExternal σ₁ (relabelExternal σ₂ T) := by
  ext x y; rcases x with i | u <;> rcases y with j | v <;>
    simp [relabelExternal_adj_iff, show ∀ i : Fin n, (σ₁ * σ₂).symm i = σ₂.symm (σ₁.symm i)
      from fun _ ↦ rfl]

theorem relabelExternal_comm_relabelInternal {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin k)) (T : TreeFeynmanGraph n k) :
    relabelExternal σ (relabelInternal τ T) = relabelInternal τ (relabelExternal σ T) := by
  ext x y; rcases x with i | u <;> rcases y with j | v <;> simp

/-- Scalar multiplication of external-leg permutations on `LeafLabeledDiagram n k`. -/
instance instSMulPermLeafLabeledDiagram (n k : ℕ) :
    SMul (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k) where
  smul σ d := Quotient.liftOn d (fun T ↦ (⟦relabelExternal σ T⟧ : LeafLabeledDiagram n k))
    fun _ _ h ↦ by
      obtain ⟨τ, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      rw [smul_treeFeynmanGraph_def, relabelExternal_comm_relabelInternal,
        LeafLabeledDiagram.mk_relabelInternal]

@[simp]
theorem smul_leafLabeledDiagram_mk {n k : ℕ} (σ : Equiv.Perm (Fin n)) (T : TreeFeynmanGraph n k) :
    σ • (⟦T⟧ : LeafLabeledDiagram n k) = ⟦relabelExternal σ T⟧ := by
  change Quotient.liftOn ⟦T⟧ _ _ = _; rfl

/-- Left action of external-leg permutations `Equiv.Perm (Fin n)` on `LeafLabeledDiagram n k`. -/
instance instMulActionPermLeafLabeledDiagram (n k : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k) where
  one_smul d := Quotient.inductionOn d fun _ ↦ by simp
  mul_smul σ₁ σ₂ d := Quotient.inductionOn d fun _ ↦ by simp

/-- Scoped `Fintype` instance on orbits of `Equiv.Perm (Fin n)` acting on
`LeafLabeledDiagram n k`. -/
noncomputable scoped instance instFintypeOrbitLeafLabeledDiagram (n k : ℕ)
    (d : LeafLabeledDiagram n k) :
    Fintype (MulAction.orbit (Equiv.Perm (Fin n)) d) :=
  (Finite.finite_mulAction_orbit d).fintype

private noncomputable def permOfMaps {α V : Type*} {G : SimpleGraph V}
    (f : α → V) (hf : ∀ φ : G ≃g G, ∀ a, ∃ b, φ (f a) = f b)
    (hinj : Function.Injective f) (φ : G ≃g G) : Equiv.Perm α where
  toFun a := (hf φ a).choose
  invFun a := (hf φ.symm a).choose
  left_inv a := hinj <| (hf φ.symm _).choose_spec.symm.trans
    (by rw [← (hf φ a).choose_spec, φ.symm_apply_apply])
  right_inv a := hinj <| (hf φ _).choose_spec.symm.trans
    (by rw [← (hf φ.symm a).choose_spec, φ.apply_symm_apply])

private noncomputable def isoLeafPerm {n k : ℕ} (T : TreeFeynmanGraph n k)
    (φ : diagramAutGroup T) : Equiv.Perm (Fin n) :=
  permOfMaps Sum.inl (fun ψ i ↦ T.iso_maps_inl T ψ i) Sum.inl_injective φ

private noncomputable def isoInternalPerm {n k : ℕ} (T : TreeFeynmanGraph n k)
    (φ : diagramAutGroup T) : Equiv.Perm (Fin k) :=
  permOfMaps Sum.inr (fun ψ u ↦ T.iso_maps_inr T ψ u) Sum.inr_injective φ

private lemma iso_apply_inl_eq {n k : ℕ} (T : TreeFeynmanGraph n k) (φ : diagramAutGroup T)
    (i : Fin n) : φ (.inl i) = .inl (isoLeafPerm T φ i) := (T.iso_maps_inl T φ i).choose_spec

private lemma iso_apply_inr_eq {n k : ℕ} (T : TreeFeynmanGraph n k) (φ : diagramAutGroup T)
    (u : Fin k) : φ (.inr u) = .inr (isoInternalPerm T φ u) := (T.iso_maps_inr T φ u).choose_spec

private lemma isoLeafPerm_mem_stabilizer {n k : ℕ} (T : TreeFeynmanGraph n k)
    (φ : diagramAutGroup T) :
    isoLeafPerm T φ ∈
      MulAction.stabilizer (Equiv.Perm (Fin n)) (⟦T⟧ : LeafLabeledDiagram n k) := by
  rw [MulAction.mem_stabilizer_iff, smul_leafLabeledDiagram_mk, LeafLabeledDiagram.mk_eq_iff]
  refine ⟨(isoInternalPerm T φ).symm, ?_⟩; ext x y
  rw [relabelInternal_adj_iff, relabelExternal_adj_iff]
  have hmap : ∀ z : Fin n ⊕ Fin k,
      φ (Sum.map (isoLeafPerm T φ).symm id z) = Sum.map id (isoInternalPerm T φ).symm.symm z := by
    rintro (i | u) <;> simp [iso_apply_inl_eq, iso_apply_inr_eq]
  have hφ := φ.map_rel_iff (a := Sum.map (isoLeafPerm T φ).symm id x)
    (b := Sum.map (isoLeafPerm T φ).symm id y)
  rwa [hmap x, hmap y] at hφ

private lemma iso_of_mem_stabilizer {n k : ℕ} (T : TreeFeynmanGraph n k)
    {σ : Equiv.Perm (Fin n)} {τ : Equiv.Perm (Fin k)}
    (h : relabelInternal τ T = relabelExternal σ T) :
    ∃ φ : diagramAutGroup T, isoLeafPerm T φ = σ := by
  let φ : T.1 ≃g T.1 :=
    { toEquiv := Equiv.sumCongr σ τ.symm
      map_rel_iff' := fun {x y} ↦ by
        have hx := congrArg (fun S : TreeFeynmanGraph n k ↦
          S.1.Adj (Sum.map σ id x) (Sum.map σ id y)) h
        simp only [relabelInternal_adj_iff, relabelExternal_adj_iff] at hx
        have hl : ∀ z : Fin n ⊕ Fin k,
            Sum.map id τ.symm (Sum.map σ id z) = Equiv.sumCongr σ τ.symm z :=
          fun z ↦ by rcases z with i | u <;> rfl
        have hr : ∀ z : Fin n ⊕ Fin k,
            Sum.map (⇑σ.symm) (id : Fin k → Fin k) (Sum.map σ id z) = z :=
          fun z ↦ by rcases z with i | u <;> simp
        rw [hl x, hl y, hr x, hr y] at hx; exact eq_iff_iff.mp hx }
  exact ⟨φ, Equiv.ext fun i ↦ Sum.inl.inj ((iso_apply_inl_eq T φ i).symm.trans rfl)⟩

/-- Bijection between the automorphism group `diagramAutGroup T` and the stabilizer of `⟦T⟧` in
`Equiv.Perm (Fin n)` (`counting.tex:239, 944`). -/
noncomputable def diagramAutStabilizerEquiv {n k : ℕ} (T : TreeFeynmanGraph n k) :
    diagramAutGroup T ≃
      MulAction.stabilizer (Equiv.Perm (Fin n)) (⟦T⟧ : LeafLabeledDiagram n k) :=
  Equiv.ofBijective (fun φ ↦ ⟨isoLeafPerm T φ, isoLeafPerm_mem_stabilizer T φ⟩)
    ⟨fun φ₁ φ₂ h ↦ by
        have hperm : isoLeafPerm T φ₁ = isoLeafPerm T φ₂ := congrArg Subtype.val h
        let ψ : T.1 ≃g T.1 := φ₂.trans φ₁.symm
        have hfix : ∀ i : Fin n, ψ (.inl i) = .inl i := fun i ↦ by
          change φ₁.symm (φ₂ (.inl i)) = .inl i
          rw [iso_apply_inl_eq, ← hperm, ← iso_apply_inl_eq, φ₁.symm_apply_apply]
        ext x; simpa [ψ] using (congrArg (fun θ : T.1 ≃g T.1 ↦ φ₁ (θ x))
          (eq_id_of_aut_fix_leaves T ψ hfix)).symm,
      fun ⟨σ, hσ⟩ ↦ by
        rw [MulAction.mem_stabilizer_iff, smul_leafLabeledDiagram_mk,
          LeafLabeledDiagram.mk_eq_iff] at hσ
        obtain ⟨τ, hτ⟩ := hσ; obtain ⟨φ, hφ⟩ := iso_of_mem_stabilizer T hτ
        exact ⟨φ, Subtype.ext hφ⟩⟩

/-- Orbit-Stabilizer theorem for tree Feynman diagrams (`counting.tex:239, 944`):
`|[T]| * |Aut(T)| = n!`. -/
theorem card_orbit_mul_card_diagramAut {n k : ℕ} (T : TreeFeynmanGraph n k) :
    Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) (⟦T⟧ : LeafLabeledDiagram n k)) *
        Fintype.card (diagramAutGroup T) = n.factorial := by
  classical
  rw [Fintype.card_congr (diagramAutStabilizerEquiv T)]
  simpa [Fintype.card_perm, Fintype.card_fin] using
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin n))
      (⟦T⟧ : LeafLabeledDiagram n k)

/-- The automorphism group order `|Aut(T)|` divides `n!`. -/
theorem card_diagramAut_dvd_factorial {n k : ℕ} (T : TreeFeynmanGraph n k) :
    Fintype.card (diagramAutGroup T) ∣ n.factorial :=
  ⟨Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) (⟦T⟧ : LeafLabeledDiagram n k)),
    ((mul_comm _ _).trans (card_orbit_mul_card_diagramAut T)).symm⟩

/-- Channel count formula `|[T]| = n! / |Aut(T)|` (`counting.tex:239, 944`). -/
theorem card_orbit_leafLabeledDiagram {n k : ℕ} (T : TreeFeynmanGraph n k) :
    Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) (⟦T⟧ : LeafLabeledDiagram n k)) =
      n.factorial / Fintype.card (diagramAutGroup T) :=
  Nat.eq_div_of_mul_eq_left (Fintype.card_pos_iff.mpr ⟨SimpleGraph.Iso.refl⟩).ne'
    (card_orbit_mul_card_diagramAut T)

/-- 4-point contact diagram `star4` has `1` channel (`4! / 24 = 1`, `counting.tex:239`). -/
theorem card_orbit_star4 :
    Fintype.card (MulAction.orbit (Equiv.Perm (Fin 4)) (⟦star4⟧ : LeafLabeledDiagram 4 1)) = 1 :=
  by rw [card_orbit_leafLabeledDiagram star4, card_aut_star4.1]; decide

/-- 4-point s-channel diagram `cubicPair4` has `3` channels (`4! / 8 = 3`, `counting.tex:239`). -/
theorem card_orbit_cubicPair4 :
    Fintype.card
      (MulAction.orbit (Equiv.Perm (Fin 4)) (⟦cubicPair4⟧ : LeafLabeledDiagram 4 2)) = 3 := by
  rw [card_orbit_leafLabeledDiagram cubicPair4, card_aut_cubicPair4.1]; decide

/-- 6-point snowflake diagram `snowflake6` has `15` channels (`6! / 48 = 15`,
`counting.tex:944`). -/
theorem card_orbit_snowflake6 :
    Fintype.card
      (MulAction.orbit (Equiv.Perm (Fin 6)) (⟦snowflake6⟧ : LeafLabeledDiagram 6 4)) = 15 := by
  rw [card_orbit_leafLabeledDiagram snowflake6, card_aut_snowflake6.1]; decide

/-- 6-point caterpillar diagram `caterpillar6` has `90` channels (`6! / 8 = 90`,
`counting.tex:944`). -/
theorem card_orbit_caterpillar6 :
    Fintype.card
      (MulAction.orbit (Equiv.Perm (Fin 6)) (⟦caterpillar6⟧ : LeafLabeledDiagram 6 4)) = 90 := by
  rw [card_orbit_leafLabeledDiagram caterpillar6, card_aut_caterpillar6.1]; decide

end ExternalRelabeling

end Papers.arxiv_2510_24866
