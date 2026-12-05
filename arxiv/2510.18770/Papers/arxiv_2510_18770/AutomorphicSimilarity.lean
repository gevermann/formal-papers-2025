module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Emily McMillon, JD Nir,
   Amanda Redlich, "Long paths need not minimize $H$-colorings among trees", arXiv:2510.18770v1,
   https://arxiv.org/abs/2510.18770. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.TreeHomomorphismBound
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2510_18770.PathFamilies

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Automorphic Similarity, Orbit Partitions, and Path-Like Homomorphism Enumeration

This module formalizes Sidorenko's tree homomorphism bound interface and the automorphic
similarity enumeration framework of `arXiv:2510.18770v1`:
`Papers.arxiv_2510_18770.homCount_le_starGraph`,
`Papers.arxiv_2510_18770.not_isLeontovichAt_of_le_two`,
`Papers.arxiv_2510_18770.exists_eq_starGraph_of_diam_le_two`,
`Papers.arxiv_2510_18770.AutomorphicallySimilar`, `Papers.arxiv_2510_18770.AutomorphicOrbit`,
`Papers.arxiv_2510_18770.automorphicMatrix`, `Papers.arxiv_2510_18770.orbitPinnedVec`,
`Papers.arxiv_2510_18770.homCount_pathAppend_eq`,
`Papers.arxiv_2510_18770.automorphicEigenvalues`,
`Papers.arxiv_2510_18770.pathLikeCoefficients`,
`Papers.arxiv_2510_18770.homCount_pathAppend_eq_sum_eigenvalues`, and
`Papers.arxiv_2510_18770.exists_coeffs_of_orbitEquiv_roots`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_18770

open SimpleGraph
open scoped Matrix

/-! ### Sidorenko's Bound, Hoffman–London, and Diameter-2 Star Trees -/

/-- Sidorenko's tree homomorphism inequality: for any finite tree `T`, vertex `r`, and finite
symmetric target digraph `H`, `starGraph r` admits at least as many `H`-homomorphisms as `T`. -/
theorem homCount_le_starGraph {U W : Type*} [Finite U] [Finite W] {T : SimpleGraph U}
    (hT : T.IsTree) (r : U) {H : Digraph W} (hH : H.IsSymmetric) :
    homCount T H ≤ homCount (SimpleGraph.starGraph r) H := by
  rw [homCount_def, homCount_def]; exact hT.card_isRelHom_le_starGraph r hH

/-- Sidorenko's tree homomorphism inequality on `Fin n` (`1 ≤ n`) with star center `0`. -/
theorem homCount_fin_tree_le_starGraph {W : Type*} [Finite W] {n : ℕ} (hn : 1 ≤ n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {H : Digraph W} (hH : H.IsSymmetric) :
    homCount T H ≤ homCount (SimpleGraph.starGraph (⟨0, hn⟩ : Fin n)) H :=
  homCount_le_starGraph hT ⟨0, hn⟩ hH

/-- Hoffman–London bound: `homCount (pathGraph n) H ≤ homCount (starGraph 0) H`. -/
theorem homCount_pathGraph_le_starGraph {W : Type*} [Finite W] {n : ℕ} (hn : 1 ≤ n)
    {H : Digraph W} (hH : H.IsSymmetric) :
    homCount (SimpleGraph.pathGraph n) H ≤ homCount (SimpleGraph.starGraph (⟨0, hn⟩ : Fin n)) H :=
  homCount_fin_tree_le_starGraph hn (SimpleGraph.isTree_pathGraph.mpr (by omega)) hH

/-- No target digraph `H` is Leontovich at `n` for `n ≤ 2`. -/
theorem not_isLeontovichAt_of_le_two {W : Type*} {H : Digraph W} {n : ℕ} (hn : n ≤ 2) :
    ¬ IsLeontovichAt H n := by
  rw [isLeontovichAt_iff]; rintro ⟨T, hT, hlt⟩
  rcases n with _ | _ | _ | n
  · exact IsEmpty.false hT.connected.nonempty.some
  · have hEq : T = SimpleGraph.pathGraph 1 := by
      ext i j; rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]; simp
    exact lt_irrefl _ (hEq ▸ hlt)
  · obtain ⟨p⟩ := hT.connected 0 1
    have h01 : T.Adj 0 1 := by
      cases p with | @cons _ y _ h₁ _ =>
      fin_cases y
      · exact False.elim (T.loopless.irrefl 0 h₁)
      · exact h₁
    have hEq : T = SimpleGraph.pathGraph 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h01.symm, SimpleGraph.pathGraph_adj]
    exact lt_irrefl _ (hEq ▸ hlt)
  · omega

/-- A tree `T` with universal vertex `r` satisfies `homCount (pathGraph n) H ≤ homCount T H`. -/
theorem homCount_pathGraph_le_of_exists_universal_adj {W : Type*} [Finite W] {n : ℕ}
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r : Fin n} (hr : T.IsUniversal r)
    {H : Digraph W} (hH : H.IsSymmetric) :
    homCount (SimpleGraph.pathGraph n) H ≤ homCount T H := by
  rw [SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three hr
    hT.isAcyclic.cliqueFree_three, homCount_def, homCount_def]
  exact SimpleGraph.card_isRelHom_pathGraph_le_starGraph r hH

private lemma exists_mid_of_walk_length_two {U : Type*} {G : SimpleGraph U} {u v : U}
    (p : G.Walk u v) (hp : p.length = 2) : ∃ r : U, G.Adj u r ∧ G.Adj r v := by
  rcases p with _ | ⟨hur, _ | ⟨hrz, _ | _⟩⟩ <;> first | exact ⟨_, hur, hrz⟩ | simp at hp

/-- Every finite tree of diameter at most `2` is a star graph. -/
theorem exists_eq_starGraph_of_diam_le_two {U : Type*} [Finite U] {T : SimpleGraph U}
    (hT : T.IsTree) (hd : T.diam ≤ 2) : ∃ r : U, T = SimpleGraph.starGraph r := by
  have hne : Nonempty U := hT.connected.nonempty
  have hle2 : ∀ x y : U, T.dist x y ≤ 2 := fun x y ↦
    (T.dist_le_diam (T.connected_iff_ediam_ne_top.mp hT.connected)).trans hd
  by_cases hle1 : ∀ x y : U, T.dist x y ≤ 1
  · refine ⟨hne.some, SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three
      (fun w hrw ↦ T.dist_eq_one_iff_adj.mp ?_) hT.isAcyclic.cliqueFree_three⟩
    exact le_antisymm (hle1 _ w) (hT.connected.pos_dist_of_ne hrw)
  · push Not at hle1; obtain ⟨u, v, huv1⟩ := hle1
    have huv_dist : T.dist u v = 2 := le_antisymm (hle2 u v) huv1
    have huv_ne : u ≠ v := fun h ↦ by subst h; simp at huv_dist
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
    obtain ⟨r, hur, hrz⟩ := exists_mid_of_walk_length_two p (hp.trans huv_dist)
    refine ⟨r, SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three (fun w hrw ↦ ?_)
      hT.isAcyclic.cliqueFree_three⟩
    by_contra hnot
    have hrw_dist : T.dist r w = 2 := by
      have := hT.connected.pos_dist_of_ne hrw; have := hle2 r w
      have : T.dist r w ≠ 1 := fun h1 ↦ hnot (T.dist_eq_one_iff_adj.mp h1); omega
    obtain ⟨pw, hpw⟩ := hT.connected.exists_walk_length_eq_dist r w
    obtain ⟨x, hrx, hxw⟩ := exists_mid_of_walk_length_two pw (hpw.trans hrw_dist)
    have hpath3 : ∀ {y : U}, T.Adj r y → x ≠ y → False := fun {y} hry hxy ↦ by
      let walk3 : T.Walk w y := .cons hxw.symm (.cons hrx.symm (.cons hry .nil))
      have hp3 : walk3.IsPath := by
        rw [Walk.isPath_def]
        simp [walk3, hxw.ne.symm, hrw.symm, show w ≠ y from fun h ↦ hnot (h ▸ hry),
          hrx.ne.symm, hxy, hry.ne]
      obtain ⟨q₀, hq₀_path, hq₀_len⟩ := hT.connected.exists_path_of_dist w y
      have hd3 : T.dist w y = 3 := by
        simpa [walk3, hq₀_len] using
          congrArg Walk.length ((hT.existsUnique_path w y).unique hq₀_path hp3)
      have := hle2 w y; omega
    by_cases hxu : x = u
    · exact hpath3 hrz (hxu ▸ huv_ne)
    · exact hpath3 hur.symm hxu

/-- Any `n`-vertex tree `T` with `T.diam ≤ 2` has `homCount (pathGraph n) H ≤ homCount T H`. -/
theorem homCount_pathGraph_le_of_diam_le_two {W : Type*} [Finite W] {n : ℕ}
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hd : T.diam ≤ 2)
    {H : Digraph W} (hH : H.IsSymmetric) :
    homCount (SimpleGraph.pathGraph n) H ≤ homCount T H := by
  obtain ⟨r, hr⟩ := exists_eq_starGraph_of_diam_le_two hT hd
  rw [hr, homCount_def, homCount_def]; exact SimpleGraph.card_isRelHom_pathGraph_le_starGraph r hH

/-! ### Automorphic Similarity and Orbit Partitions -/

/-- Vertices `u, v` of `H` are automorphically similar if an automorphism of `H` maps `u` to `v`. -/
def AutomorphicallySimilar {W : Type*} (H : Digraph W) (u v : W) : Prop := ∃ φ : H.Iso H, φ u = v
/-- Definitional unfolding of `AutomorphicallySimilar`. -/
theorem automorphicallySimilar_def {W : Type*} (H : Digraph W) (u v : W) :
    AutomorphicallySimilar H u v = (∃ φ : H.Iso H, φ u = v) := by rfl
/-- Characterization of `AutomorphicallySimilar`. -/
@[simp] theorem automorphicallySimilar_iff {W : Type*} {H : Digraph W} {u v : W} :
    AutomorphicallySimilar H u v ↔ ∃ φ : H.Iso H, φ u = v := by rfl
/-- Automorphic similarity is reflexive. -/
theorem AutomorphicallySimilar.refl {W : Type*} (H : Digraph W) (u : W) :
    AutomorphicallySimilar H u u := ⟨RelIso.refl _, rfl⟩
/-- Automorphic similarity is symmetric. -/
theorem AutomorphicallySimilar.symm {W : Type*} {H : Digraph W} {u v : W}
    (h : AutomorphicallySimilar H u v) : AutomorphicallySimilar H v u := by
  obtain ⟨φ, rfl⟩ := h; exact ⟨φ.symm, φ.symm_apply_apply u⟩
/-- Automorphic similarity is transitive. -/
theorem AutomorphicallySimilar.trans {W : Type*} {H : Digraph W} {u v w : W}
    (h₁ : AutomorphicallySimilar H u v) (h₂ : AutomorphicallySimilar H v w) :
    AutomorphicallySimilar H u w := by
  obtain ⟨φ₁, rfl⟩ := h₁; obtain ⟨φ₂, rfl⟩ := h₂; exact ⟨φ₁.trans φ₂, rfl⟩

/-- The setoid on `W` induced by automorphic similarity in `H`. -/
def automorphicallySimilarSetoid {W : Type*} (H : Digraph W) : Setoid W where
  r := AutomorphicallySimilar H
  iseqv := ⟨AutomorphicallySimilar.refl H,
    AutomorphicallySimilar.symm, AutomorphicallySimilar.trans⟩

private lemma automorphicallySimilarSetoid_r {W : Type*} (H : Digraph W) (u v : W) :
    (automorphicallySimilarSetoid H).r u v ↔ AutomorphicallySimilar H u v := Iff.rfl

/-- The type of automorphic similarity classes (automorphism orbits) of `H`. -/
def AutomorphicOrbit {W : Type*} (H : Digraph W) : Type _ :=
  Quotient (automorphicallySimilarSetoid H)

/-- Canonical projection sending each vertex of `H` to its automorphic similarity class. -/
def orbitProj {W : Type*} (H : Digraph W) : W → AutomorphicOrbit H :=
  Quotient.mk (automorphicallySimilarSetoid H)
/-- `orbitProj H` is surjective. -/
theorem surjective_orbitProj {W : Type*} (H : Digraph W) : Function.Surjective (orbitProj H) :=
  Quotient.mk_surjective
/-- Two vertices project to the same automorphic orbit iff they are automorphically similar. -/
@[simp] theorem orbitProj_eq_iff {W : Type*} {H : Digraph W} {u v : W} :
    orbitProj H u = orbitProj H v ↔ AutomorphicallySimilar H u v := Quotient.eq

private lemma orbitInd {W : Type*} {H : Digraph W} {motive : AutomorphicOrbit H → Prop}
    (h : ∀ w : W, motive (orbitProj H w)) (i : AutomorphicOrbit H) : motive i := Quotient.ind h i

/-- Lift an orbit-invariant function `f : W → α` to `AutomorphicOrbit H → α`. -/
def AutomorphicOrbit.liftOn {W : Type*} {H : Digraph W} {α : Sort*} (i : AutomorphicOrbit H)
    (f : W → α) (hf : ∀ u v : W, AutomorphicallySimilar H u v → f u = f v) : α := by
  exact Quotient.liftOn (s := automorphicallySimilarSetoid H) i f fun u v huv ↦
    hf u v ((automorphicallySimilarSetoid_r H u v).mp huv)
/-- Evaluation of `AutomorphicOrbit.liftOn` on `orbitProj H w`. -/
@[simp] theorem AutomorphicOrbit.liftOn_orbitProj {W : Type*} {H : Digraph W} {α : Sort*} (w : W)
    (f : W → α) (hf : ∀ u v : W, AutomorphicallySimilar H u v → f u = f v) :
    (orbitProj H w).liftOn f hf = f w := by rfl

/-- Scoped `Fintype` instance on `AutomorphicOrbit H` for finite `W`. -/
noncomputable scoped instance instFintypeAutomorphicOrbit {W : Type*} [Fintype W]
    (H : Digraph W) : Fintype (AutomorphicOrbit H) := by
  classical exact Fintype.ofSurjective (orbitProj H) (surjective_orbitProj H)

/-- Equivalence `AutomorphicOrbit H ≃ K` from a surjective complete orbit invariant `f : W → K`. -/
noncomputable def automorphicOrbitEquiv {W K : Type*} (H : Digraph W) (f : W → K)
    (hf_surj : Function.Surjective f)
    (hf_iff : ∀ u v : W, AutomorphicallySimilar H u v ↔ f u = f v) : AutomorphicOrbit H ≃ K :=
  Equiv.ofBijective (fun i ↦ i.liftOn f fun u v huv ↦ (hf_iff u v).mp huv) ⟨fun i j hij ↦ by
    induction i using orbitInd with | _ u => induction j using orbitInd with | _ v =>
    exact orbitProj_eq_iff.mpr ((hf_iff u v).mpr hij),
    fun k ↦ let ⟨w, hw⟩ := hf_surj k; ⟨orbitProj H w, hw⟩⟩
/-- Evaluation of `automorphicOrbitEquiv` on `orbitProj H w`. -/
@[simp] theorem automorphicOrbitEquiv_orbitProj {W K : Type*} (H : Digraph W) (f : W → K)
    (hf_surj : Function.Surjective f)
    (hf_iff : ∀ u v : W, AutomorphicallySimilar H u v ↔ f u = f v) (w : W) :
    automorphicOrbitEquiv H f hf_surj hf_iff (orbitProj H w) = f w := by rfl

/-- Vector `a(H)` whose `i`-th entry is the cardinality `|H^i|` of the orbit `i`. -/
noncomputable def orbitSizeVec {W : Type*} (H : Digraph W) : AutomorphicOrbit H → ℕ :=
  fun i ↦ Nat.card {w : W // orbitProj H w = i}
/-- Definitional unfolding of `orbitSizeVec`. -/
theorem orbitSizeVec_def {W : Type*} (H : Digraph W) :
    orbitSizeVec H = fun i ↦ Nat.card {w : W // orbitProj H w = i} := by rfl
/-- Evaluation of `orbitSizeVec`. -/
@[simp] theorem orbitSizeVec_apply {W : Type*} (H : Digraph W) (i : AutomorphicOrbit H) :
    orbitSizeVec H i = Nat.card {w : W // orbitProj H w = i} := by rfl
/-- On a `Fintype` vertex set, `orbitSizeVec H i` equals the filtered fiber cardinality. -/
theorem orbitSizeVec_eq_card_filter {W : Type*} [Fintype W] (H : Digraph W)
    [DecidableEq (AutomorphicOrbit H)] (i : AutomorphicOrbit H) :
    orbitSizeVec H i = (Finset.univ.filter (fun w : W ↦ orbitProj H w = i)).card := by
  rw [orbitSizeVec_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
/-- Every automorphic orbit of a finite digraph has strictly positive size. -/
theorem orbitSizeVec_pos {W : Type*} [Finite W] (H : Digraph W) (i : AutomorphicOrbit H) :
    0 < orbitSizeVec H i := by
  obtain ⟨w, rfl⟩ := surjective_orbitProj H i
  have : Nonempty {x : W // orbitProj H x = orbitProj H w} := ⟨⟨w, rfl⟩⟩; exact Nat.card_pos

/-! ### Automorphic Similarity Matrix and Equitable Partition -/

/-- Automorphically similar vertices have equal out-degree into every automorphic orbit `j`. -/
theorem natCard_outNeighbor_inter_eq_of_automorphicallySimilar {W : Type*} (H : Digraph W)
    {u v : W} (huv : AutomorphicallySimilar H u v) (j : AutomorphicOrbit H) :
    Nat.card {w : W // H.Adj u w ∧ orbitProj H w = j} =
      Nat.card {w : W // H.Adj v w ∧ orbitProj H w = j} := by
  obtain ⟨φ, rfl⟩ := huv
  refine Nat.card_congr (Equiv.subtypeEquiv φ.toEquiv fun w ↦ and_congr φ.map_rel_iff.symm ?_)
  exact ⟨fun hj ↦ (orbitProj_eq_iff.mpr ⟨φ, rfl⟩).symm.trans hj,
    fun hj ↦ (orbitProj_eq_iff.mpr ⟨φ, rfl⟩).trans hj⟩

/-- Filtered-finset out-neighbor invariance for vertices `u, v` in the same orbit `i`. -/
theorem card_filter_adj_orbitProj_eq {W : Type*} [Fintype W] (H : Digraph W)
    [DecidableRel H.Adj] [DecidableEq (AutomorphicOrbit H)]
    {u v : W} {i : AutomorphicOrbit H} (hu : orbitProj H u = i) (hv : orbitProj H v = i)
    (j : AutomorphicOrbit H) :
    (Finset.univ.filter (fun w : W ↦ H.Adj u w ∧ orbitProj H w = j)).card =
      (Finset.univ.filter (fun w : W ↦ H.Adj v w ∧ orbitProj H w = j)).card := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
    natCard_outNeighbor_inter_eq_of_automorphicallySimilar H
      (orbitProj_eq_iff.mp (hu.trans hv.symm)) j

/-- Automorphic similarity matrix `M(H)` counting out-neighbors in orbit `j` from orbit `i`. -/
noncomputable def automorphicMatrix {W : Type*} (H : Digraph W) :
    Matrix (AutomorphicOrbit H) (AutomorphicOrbit H) ℕ :=
  Matrix.of fun i j ↦ i.liftOn (fun u ↦ Nat.card {w : W // H.Adj u w ∧ orbitProj H w = j})
    fun _ _ huv ↦ natCard_outNeighbor_inter_eq_of_automorphicallySimilar H huv j
/-- Definitional unfolding of `automorphicMatrix`. -/
theorem automorphicMatrix_def {W : Type*} (H : Digraph W) : automorphicMatrix H =
    Matrix.of fun i j ↦ i.liftOn (fun u ↦ Nat.card {w : W // H.Adj u w ∧ orbitProj H w = j})
      fun _ _ huv ↦ natCard_outNeighbor_inter_eq_of_automorphicallySimilar H huv j := by rfl
/-- Evaluation of `automorphicMatrix H` on `(orbitProj H u, j)`. -/
@[simp] theorem automorphicMatrix_orbitProj {W : Type*} (H : Digraph W) (u : W)
    (j : AutomorphicOrbit H) : automorphicMatrix H (orbitProj H u) j =
      Nat.card {w : W // H.Adj u w ∧ orbitProj H w = j} := by rfl

/-- Real `{0, 1}` adjacency matrix of a target digraph `H` (allowing self-loops). -/
noncomputable def digraphAdjMatrix {W : Type*} (H : Digraph W) : Matrix W W ℝ := by
  classical exact Matrix.of fun u v ↦ if H.Adj u v then 1 else 0
/-- Definitional unfolding of `digraphAdjMatrix`. -/
theorem digraphAdjMatrix_def {W : Type*} (H : Digraph W) : digraphAdjMatrix H =
    Matrix.of fun u v ↦ @ite ℝ (H.Adj u v) (Classical.propDecidable _) 1 0 := by rfl
/-- Entrywise evaluation of `digraphAdjMatrix`. -/
@[simp] theorem digraphAdjMatrix_apply {W : Type*} (H : Digraph W) (u v : W) :
    digraphAdjMatrix H u v = @ite ℝ (H.Adj u v) (Classical.propDecidable _) 1 0 := by rfl
/-- For a symmetric digraph `H`, `digraphAdjMatrix H` is symmetric. -/
theorem isSymm_digraphAdjMatrix {W : Type*} {H : Digraph W} (hH : H.IsSymmetric) :
    (digraphAdjMatrix H).IsSymm := by
  ext u v; by_cases h : H.Adj u v
  · simp [digraphAdjMatrix_apply, h, hH h]
  · simp [digraphAdjMatrix_apply, h, show ¬ H.Adj v u from fun hv ↦ h (hH hv)]
/-- For a symmetric digraph `H`, `digraphAdjMatrix H` is Hermitian. -/
theorem isHermitian_digraphAdjMatrix {W : Type*} {H : Digraph W} (hH : H.IsSymmetric) :
    (digraphAdjMatrix H).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_digraphAdjMatrix hH)

/-- `orbitProj H` forms an equitable partition of `digraphAdjMatrix H` with quotient `M(H)`. -/
theorem isEquitablePartition_orbitProj {W : Type*} [Fintype W] (H : Digraph W)
    [DecidableEq (AutomorphicOrbit H)] :
    Matrix.IsEquitablePartition (orbitProj H)
      ((automorphicMatrix H).map (Nat.cast : ℕ → ℝ)) (digraphAdjMatrix H) := by
  classical
  rw [Matrix.isEquitablePartition_iff]; intro u j
  rw [Matrix.map_apply, automorphicMatrix_orbitProj,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [digraphAdjMatrix_apply, Finset.sum_boole, Finset.filter_filter, and_comm]

/-- Symmetric edge-balance identity `|H^i| m_{i, j} = |H^j| m_{j, i}` between orbits of `H`. -/
theorem orbitSizeVec_mul_automorphicMatrix_eq {W : Type*} [Finite W] {H : Digraph W}
    (hH : H.IsSymmetric) (i j : AutomorphicOrbit H) :
    orbitSizeVec H i * automorphicMatrix H i j = orbitSizeVec H j * automorphicMatrix H j i := by
  classical
  let _ := Fintype.ofFinite W
  let cell : AutomorphicOrbit H → Finset W := fun a ↦
    Finset.univ.filter (fun u : W ↦ orbitProj H u = a)
  have hsum : ∀ a b : AutomorphicOrbit H,
      (∑ u ∈ cell a, ∑ v ∈ cell b, if H.Adj u v then 1 else 0) =
        orbitSizeVec H a * automorphicMatrix H a b := fun a b ↦ by
    have hrow : ∀ u ∈ cell a,
        (∑ v ∈ cell b, if H.Adj u v then 1 else 0) = automorphicMatrix H a b := fun u hu ↦ by
      rw [← (Finset.mem_filter.mp hu).2, automorphicMatrix_orbitProj, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      simp [cell, Finset.sum_boole, Finset.filter_filter, and_comm]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, orbitSizeVec_eq_card_filter H a]
  rw [← hsum i j, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_).trans (hsum j i)
  simp [show (H.Adj u v ↔ H.Adj v u) from ⟨fun h ↦ hH h, fun h ↦ hH h⟩]

/-! ### Seed Homomorphism Vector and Path-Like Extension Framework -/

/-- Automorphically similar vertices `w, w'` receive equal pinned homomorphism counts. -/
theorem pinnedHomCount_eq_of_automorphicallySimilar {U W : Type*} (G : SimpleGraph U) (v : U)
    {H : Digraph W} {w w' : W} (hww' : AutomorphicallySimilar H w w') :
    pinnedHomCount G v H w = pinnedHomCount G v H w' := by
  obtain ⟨φ, rfl⟩ := hww'; exact pinnedHomCount_congr_right v φ w

/-- Seed vector `h(G, v)` counting `H`-homomorphisms sending `v` to a representative in `i`. -/
noncomputable def orbitPinnedVec {U W : Type*} (G : SimpleGraph U) (v : U) (H : Digraph W) :
    AutomorphicOrbit H → ℕ :=
  fun i ↦ i.liftOn (pinnedHomCount G v H)
    fun _ _ hww' ↦ pinnedHomCount_eq_of_automorphicallySimilar G v hww'
/-- Definitional unfolding of `orbitPinnedVec`. -/
theorem orbitPinnedVec_def {U W : Type*} (G : SimpleGraph U) (v : U) (H : Digraph W) :
    orbitPinnedVec G v H = fun i ↦ i.liftOn (pinnedHomCount G v H)
      fun _ _ hww' ↦ pinnedHomCount_eq_of_automorphicallySimilar G v hww' := by rfl
/-- Evaluation of `orbitPinnedVec` at `orbitProj H w`. -/
@[simp] theorem orbitPinnedVec_orbitProj {U W : Type*} (G : SimpleGraph U) (v : U) (H : Digraph W)
    (w : W) : orbitPinnedVec G v H (orbitProj H w) = pinnedHomCount G v H w := by rfl
/-- Source graph isomorphisms preserve `orbitPinnedVec` when transporting the pinned vertex. -/
theorem orbitPinnedVec_congr_left {U₁ U₂ W : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    {H : Digraph W} (e : G₁ ≃g G₂) (v : U₁) :
    orbitPinnedVec G₁ v H = orbitPinnedVec G₂ (e v) H := by
  funext i; induction i using orbitInd with | _ w => simp [pinnedHomCount_congr_left e v w]

/-- Fiberwise dot-product identity `homCount G H = orbitSizeVec H ⬝ᵥ orbitPinnedVec G v H`. -/
theorem homCount_eq_orbitSizeVec_dotProduct_orbitPinnedVec {U W : Type*} [Finite U] [Fintype W]
    (G : SimpleGraph U) (v : U) (H : Digraph W) :
    homCount G H = orbitSizeVec H ⬝ᵥ orbitPinnedVec G v H := by
  classical
  rw [homCount_eq_sum_pinnedHomCount G v H, ← Finset.sum_fiberwise_of_maps_to
    (g := orbitProj H) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∀ w ∈ Finset.univ.filter (fun w : W ↦ orbitProj H w = i),
      pinnedHomCount G v H w = orbitPinnedVec G v H i := fun w hw ↦ by
    rw [← (Finset.mem_filter.mp hw).2, orbitPinnedVec_orbitProj]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    smul_eq_mul, ← orbitSizeVec_eq_card_filter H i]

/-- Appending one leaf `.inr 0` multiplies `orbitPinnedVec G v H` by `automorphicMatrix H`. -/
theorem orbitPinnedVec_pathAppend_one {U W : Type*} [Finite U] [Fintype W]
    (G : SimpleGraph U) (v : U) {H : Digraph W} (hH : H.IsSymmetric) :
    orbitPinnedVec (pathAppend G v 1) (.inr 0) H =
      automorphicMatrix H *ᵥ orbitPinnedVec G v H := by
  classical
  let _ := Fintype.ofFinite U
  funext i; induction i using orbitInd with | _ w₁ =>
  rw [orbitPinnedVec_orbitProj, pinnedHomCount_def]
  have e : {F : U ⊕ Fin 1 → W //
      PaperLib.SimpleGraph.IsRelHom (pathAppend G v 1) H.Adj F ∧ F (.inr 0) = w₁} ≃
      Σ w₀ : {w₀ : W // H.Adj w₁ w₀},
        {f : U → W // PaperLib.SimpleGraph.IsRelHom G H.Adj f ∧ f v = w₀.1} :=
    { toFun := fun ⟨F, hF, hFw⟩ ↦
        ⟨⟨F (.inl v), by
            simpa [hFw] using hF ((pathAppend_adj_inr_inl G v 1 0 v).mpr ⟨rfl, rfl⟩)⟩,
         ⟨fun u ↦ F (.inl u), fun _ _ huv ↦ hF ((pathAppend_adj_inl_inl G v 1 _ _).mpr huv), rfl⟩⟩
      invFun := fun ⟨⟨w₀, hadj⟩, ⟨f, hf, hfv⟩⟩ ↦ ⟨Sum.elim f (fun _ ↦ w₁), ⟨by
        rintro (u | j₁) (u' | j₂) hxy
        · exact hf ((pathAppend_adj_inl_inl G v 1 u u').mp hxy)
        · obtain ⟨rfl, _⟩ := (pathAppend_adj_inl_inr G v 1 u j₂).mp hxy; simpa [hfv] using hH hadj
        · obtain ⟨rfl, _⟩ := (pathAppend_adj_inr_inl G v 1 j₁ u').mp hxy; simpa [hfv] using hadj
        · rw [Fin.fin_one_eq_zero j₁, Fin.fin_one_eq_zero j₂] at hxy
          exact False.elim ((pathAppend G v 1).loopless.irrefl _ hxy), rfl⟩⟩
      left_inv := fun ⟨F, _, hFw⟩ ↦ Subtype.ext (funext fun
        | .inl _ => rfl | .inr j => by rw [Fin.fin_one_eq_zero j]; exact hFw.symm)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, hfv⟩⟩ ↦ by dsimp only at hfv; subst hfv; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum1 : ∑ w₀ : {w₀ : W // H.Adj w₁ w₀},
      Fintype.card {f : U → W // PaperLib.SimpleGraph.IsRelHom G H.Adj f ∧ f v = w₀.1} =
      ∑ w₀ ∈ Finset.univ.filter (fun w₀ : W ↦ H.Adj w₁ w₀), pinnedHomCount G v H w₀ := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun w₀ : W ↦ H.Adj w₁ w₀))
      (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
      (fun w₀ : W ↦
        Fintype.card {f : U → W // PaperLib.SimpleGraph.IsRelHom G H.Adj f ∧ f v = w₀})]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pinnedHomCount_def, Nat.card_eq_fintype_card]
  rw [hsum1, ← Finset.sum_fiberwise_of_maps_to (g := orbitProj H) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.filter_filter, automorphicMatrix_orbitProj, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hconst : ∀ w₀ ∈ Finset.univ.filter (fun w₀ : W ↦ H.Adj w₁ w₀ ∧ orbitProj H w₀ = j),
      pinnedHomCount G v H w₀ = orbitPinnedVec G v H j := fun w₀ hw₀ ↦ by
    rw [← (Finset.mem_filter.mp hw₀).2.2, orbitPinnedVec_orbitProj]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

private def pathAppendEndVertex {U : Type*} (v₀ : U) (n : ℕ) : U ⊕ Fin n :=
  if hn : n = 0 then .inl v₀ else .inr ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩

/-- Matrix-power formula `homCount (pathAppend G₀ v₀ n) H = a(H) ⬝ᵥ (M(H)^n *ᵥ h(G₀, v₀))`. -/
theorem homCount_pathAppend_eq {U W : Type*} [Finite U] [Fintype W]
    (G₀ : SimpleGraph U) (v₀ : U) {H : Digraph W} (hH : H.IsSymmetric)
    [DecidableEq (AutomorphicOrbit H)] (n : ℕ) :
    homCount (pathAppend G₀ v₀ n) H =
      orbitSizeVec H ⬝ᵥ ((automorphicMatrix H ^ n) *ᵥ orbitPinnedVec G₀ v₀ H) := by
  have hendVec : ∀ m : ℕ, orbitPinnedVec (pathAppend G₀ v₀ m) (pathAppendEndVertex v₀ m) H =
      (automorphicMatrix H ^ m) *ᵥ orbitPinnedVec G₀ v₀ H := fun m ↦ by
    induction m with
    | zero =>
      change orbitPinnedVec (pathAppend G₀ v₀ 0) (.inl v₀) H = _
      rw [orbitPinnedVec_congr_left (pathAppendZeroIso G₀ v₀) (.inl v₀),
        pathAppendZeroIso_apply_inl, pow_zero, Matrix.one_mulVec]
    | succ m ih =>
      have hend : pathAppendEndVertex v₀ (m + 1) = .inr ⟨m, Nat.lt_succ_self m⟩ := by
        simp [pathAppendEndVertex]
      rw [hend, orbitPinnedVec_congr_left (pathAppendSuccIso G₀ v₀ m),
        pathAppendSuccIso_apply_inr_last]
      change orbitPinnedVec (pathAppend (pathAppend G₀ v₀ m) (pathAppendEndVertex v₀ m) 1)
        (.inr 0) H = _
      rw [orbitPinnedVec_pathAppend_one _ _ hH, ih, Matrix.mulVec_mulVec, ← pow_succ']
  rw [homCount_eq_orbitSizeVec_dotProduct_orbitPinnedVec (pathAppend G₀ v₀ n)
    (pathAppendEndVertex v₀ n) H, hendVec n]

/-- Concrete index transport for `homCount_pathAppend_eq` along `e : AutomorphicOrbit H ≃ K`. -/
theorem homCount_pathAppend_eq_of_orbitEquiv {U W K : Type*} [Finite U] [Finite W]
    [Fintype K] [DecidableEq K] (G₀ : SimpleGraph U) (v₀ : U) {H : Digraph W}
    (hH : H.IsSymmetric) (e : AutomorphicOrbit H ≃ K) (n : ℕ) :
    homCount (pathAppend G₀ v₀ n) H = (orbitSizeVec H ∘ e.symm) ⬝ᵥ
      (((Matrix.reindex e e (automorphicMatrix H)) ^ n) *ᵥ
        (orbitPinnedVec G₀ v₀ H ∘ e.symm)) := by
  classical
  let _ := Fintype.ofFinite W; rw [homCount_pathAppend_eq G₀ v₀ hH n]
  have hpow : ∀ m : ℕ, (((Matrix.reindex e e (automorphicMatrix H)) ^ m) *ᵥ
      (orbitPinnedVec G₀ v₀ H ∘ e.symm)) =
      (((automorphicMatrix H ^ m) *ᵥ orbitPinnedVec G₀ v₀ H) ∘ e.symm) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, pow_succ', ← Matrix.mulVec_mulVec]; funext k
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      exact Equiv.sum_comp e.symm fun j ↦
        automorphicMatrix H (e.symm k) j * ((automorphicMatrix H ^ m) *ᵥ orbitPinnedVec G₀ v₀ H) j
  rw [hpow n]
  simpa only [dotProduct, Function.comp_apply] using (Equiv.sum_comp e.symm fun i ↦
    orbitSizeVec H i * ((automorphicMatrix H ^ n) *ᵥ orbitPinnedVec G₀ v₀ H) i).symm

/-! ### Spectral Exponential Expansion -/

private noncomputable def symmetrizedAutomorphicMatrix {W : Type*} [Fintype W] (H : Digraph W) :
    Matrix (AutomorphicOrbit H) (AutomorphicOrbit H) ℝ :=
  @Matrix.symmetrizedEquitableQuotient W (AutomorphicOrbit H) _ (Classical.typeDecidableEq _)
    (orbitProj H) ((automorphicMatrix H).map (Nat.cast : ℕ → ℝ))

private lemma isHermitian_symmetrizedAutomorphicMatrix {W : Type*} [Fintype W]
    {H : Digraph W} (hH : H.IsSymmetric) : (symmetrizedAutomorphicMatrix H).IsHermitian := by
  let _ := Classical.typeDecidableEq (AutomorphicOrbit H)
  exact (isEquitablePartition_orbitProj H).isHermitian_symmetrizedEquitableQuotient
    (isHermitian_digraphAdjMatrix hH)
/-- Real eigenvalues `λ_i` of `M(H)` defined via its Hermitian symmetrization `B M(H) B⁻¹`. -/
noncomputable def automorphicEigenvalues {W : Type*} [Finite W] {H : Digraph W}
    (hH : H.IsSymmetric) : AutomorphicOrbit H → ℝ :=
  let _ := Fintype.ofFinite W; let _ := Classical.typeDecidableEq (AutomorphicOrbit H)
  (isHermitian_symmetrizedAutomorphicMatrix hH).eigenvalues
/-- Multiset of `automorphicEigenvalues hH` equals the roots of `(M(H).map Nat.cast).charpoly`. -/
theorem multiset_automorphicEigenvalues_eq_roots_charpoly {W : Type*} [instF : Fintype W]
    {H : Digraph W} (hH : H.IsSymmetric) [instD : DecidableEq (AutomorphicOrbit H)] :
    Multiset.map (automorphicEigenvalues hH) Finset.univ.val =
      ((automorphicMatrix H).map (Nat.cast : ℕ → ℝ)).charpoly.roots := by
  have haux : ∀ (f₁ f₂ : Fintype W) (d : DecidableEq (AutomorphicOrbit H)),
      Multiset.map (let _ := f₁; let _ := Classical.typeDecidableEq (AutomorphicOrbit H);
        (isHermitian_symmetrizedAutomorphicMatrix hH).eigenvalues) (let _ := f₂; Finset.univ.val) =
      (let _ := f₂; let _ := d;
        ((automorphicMatrix H).map (Nat.cast : ℕ → ℝ)).charpoly).roots := by
    intro f₁ f₂ d; obtain rfl : f₁ = f₂ := Subsingleton.elim _ _
    obtain rfl : d = Classical.typeDecidableEq (AutomorphicOrbit H) := Subsingleton.elim _ _
    let _ := f₁; let _ := Classical.typeDecidableEq (AutomorphicOrbit H)
    have hc : (symmetrizedAutomorphicMatrix H).charpoly =
        ((automorphicMatrix H).map (Nat.cast : ℕ → ℝ)).charpoly :=
      Matrix.charpoly_symmetrizedEquitableQuotient (surjective_orbitProj H) _
    rw [← hc]
    simpa using (isHermitian_symmetrizedAutomorphicMatrix hH).roots_charpoly_eq_eigenvalues.symm
  exact haux (Fintype.ofFinite W) instF instD
/-- Spectral coefficients `c_i` in the expansion of `homCount (pathAppend G₀ v₀ n) H`. -/
noncomputable def pathLikeCoefficients {U W : Type*} [Finite W] (G₀ : SimpleGraph U) (v₀ : U)
    {H : Digraph W} (hH : H.IsSymmetric) : AutomorphicOrbit H → ℝ :=
  let _ := Fintype.ofFinite W; let _ := Classical.typeDecidableEq (AutomorphicOrbit H)
  let Umat : Matrix (AutomorphicOrbit H) (AutomorphicOrbit H) ℝ :=
    (isHermitian_symmetrizedAutomorphicMatrix hH).eigenvectorUnitary
  let b : AutomorphicOrbit H → ℝ := fun j ↦ Real.sqrt (orbitSizeVec H j : ℝ)
  fun i ↦ (Umatᵀ *ᵥ b) i * (Umatᵀ *ᵥ fun j ↦ b j * (orbitPinnedVec G₀ v₀ H j : ℝ)) i
private lemma pow_eq_conj {K : Type*} [Fintype K] [DecidableEq K]
    (P Q : Matrix K K ℝ) (hQP : Q * P = 1) (hPQ : P * Q = 1) (S : Matrix K K ℝ) :
    ∀ n : ℕ, (P * S * Q) ^ n = P * (S ^ n) * Q
  | 0 => by simp [hPQ]
  | n + 1 => by
    rw [pow_succ, pow_eq_conj P Q hQP hPQ S n, pow_succ]
    calc (P * S ^ n * Q) * (P * S * Q)
        = P * S ^ n * (Q * P) * S * Q := by simp only [Matrix.mul_assoc]
      _ = P * (S ^ n * S) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
private lemma homCount_pathAppend_eq_sum_eigenvalues_ofFinite {U W : Type*} [Finite U] [Finite W]
    (G₀ : SimpleGraph U) (v₀ : U) {H : Digraph W} (hH : H.IsSymmetric) (n : ℕ) :
    (homCount (pathAppend G₀ v₀ n) H : ℝ) = (let _ := Fintype.ofFinite W
      ∑ i : AutomorphicOrbit H,
        pathLikeCoefficients G₀ v₀ hH i * (automorphicEigenvalues hH i) ^ n) := by
  let _ : Fintype W := Fintype.ofFinite W; let _ := Classical.typeDecidableEq (AutomorphicOrbit H)
  let K := AutomorphicOrbit H; let S : Matrix K K ℝ := symmetrizedAutomorphicMatrix H
  let Mℝ : Matrix K K ℝ := (automorphicMatrix H).map (Nat.cast : ℕ → ℝ)
  let hHerm := isHermitian_symmetrizedAutomorphicMatrix hH
  let Umat : Matrix K K ℝ := hHerm.eigenvectorUnitary
  let b : K → ℝ := fun j ↦ Real.sqrt (orbitSizeVec H j : ℝ); let binv : K → ℝ := fun j ↦ (b j)⁻¹
  have hb_ne : ∀ j : K, b j ≠ 0 := fun j ↦
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (orbitSizeVec_pos H j))).ne'
  have hbinv_b : Matrix.diagonal binv * Matrix.diagonal b = 1 := by
    simp [Matrix.diagonal_mul_diagonal,
      show (fun j ↦ binv j * b j) = 1 from funext fun j ↦ inv_mul_cancel₀ (hb_ne j)]
  have hb_binv : Matrix.diagonal b * Matrix.diagonal binv = 1 := by
    simp [Matrix.diagonal_mul_diagonal,
      show (fun j ↦ b j * binv j) = 1 from funext fun j ↦ mul_inv_cancel₀ (hb_ne j)]
  have hM_eq : Mℝ = Matrix.diagonal binv * S * Matrix.diagonal b := by
    ext i j; have hi : √(orbitSizeVec H i : ℝ) ≠ 0 := hb_ne i
    have hj : √(orbitSizeVec H j : ℝ) ≠ 0 := hb_ne j
    simp only [S, Mℝ, symmetrizedAutomorphicMatrix, Matrix.symmetrizedEquitableQuotient_apply,
      ← orbitSizeVec_eq_card_filter H, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply,
      b, binv]; field_simp
  have hstarU : star Umat = Umatᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : Umat * Umatᵀ = 1 :=
    hstarU ▸ (Unitary.coe_mul_star_self hHerm.eigenvectorUnitary : Umat * star Umat = 1)
  have hUtU : Umatᵀ * Umat = 1 :=
    hstarU ▸ (Unitary.coe_star_mul_self hHerm.eigenvectorUnitary : star Umat * Umat = 1)
  have hSpow : S ^ n = Umat * Matrix.diagonal (hHerm.eigenvalues ^ n) * Umatᵀ := by
    have hs := hHerm.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs
    have hspec : S = Umat * Matrix.diagonal hHerm.eigenvalues * Umatᵀ := by
      simpa [S, Umat, hstarU] using hs
    conv_lhs => rw [hspec]; rw [pow_eq_conj Umat Umatᵀ hUtU hUU _ n, Matrix.diagonal_pow]
  have hMpow_cast : ((automorphicMatrix H ^ n).map (Nat.cast : ℕ → ℝ)) = Mℝ ^ n := by
    simpa [Mℝ] using (Matrix.map_pow (automorphicMatrix H) (Nat.castRingHom ℝ) n)
  have hcast : (homCount (pathAppend G₀ v₀ n) H : ℝ) = (fun j ↦ (orbitSizeVec H j : ℝ)) ⬝ᵥ
      ((Mℝ ^ n) *ᵥ (fun j ↦ (orbitPinnedVec G₀ v₀ H j : ℝ))) := by
    rw [homCount_pathAppend_eq G₀ v₀ hH n]
    simp only [dotProduct, Matrix.mulVec, Nat.cast_sum, Nat.cast_mul, ← hMpow_cast,
      Matrix.map_apply]; rfl
  rw [hcast, hM_eq, pow_eq_conj _ _ hb_binv hbinv_b S n, hSpow]
  let y : K → ℝ := fun j ↦ b j * (orbitPinnedVec G₀ v₀ H j : ℝ)
  have hy : Matrix.diagonal b *ᵥ (fun j : K ↦ (orbitPinnedVec G₀ v₀ H j : ℝ)) = y := by
    funext j; simp [y, Matrix.mulVec_diagonal]
  have hleft : ∀ z : K → ℝ,
      (fun j : K ↦ (orbitSizeVec H j : ℝ)) ⬝ᵥ (Matrix.diagonal binv *ᵥ z) = b ⬝ᵥ z := fun z ↦ by
    simp only [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.mul_self_sqrt (Nat.cast_nonneg (orbitSizeVec H j)), ← mul_assoc,
      mul_assoc (b j) (b j) (binv j), mul_inv_cancel₀ (hb_ne j), mul_one]
  calc (fun j ↦ (orbitSizeVec H j : ℝ)) ⬝ᵥ
        ((Matrix.diagonal binv * (Umat * Matrix.diagonal (hHerm.eigenvalues ^ n) * Umatᵀ) *
          Matrix.diagonal b) *ᵥ (fun j ↦ (orbitPinnedVec G₀ v₀ H j : ℝ)))
      = b ⬝ᵥ (Umat *ᵥ (Matrix.diagonal (hHerm.eigenvalues ^ n) *ᵥ (Umatᵀ *ᵥ y))) := by
        simp only [← Matrix.mulVec_mulVec, hy]; rw [hleft]
    _ = (Umatᵀ *ᵥ b) ⬝ᵥ (Matrix.diagonal (hHerm.eigenvalues ^ n) *ᵥ (Umatᵀ *ᵥ y)) := by
        rw [Matrix.dotProduct_mulVec]
        congr 1; funext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    _ = ∑ i : K, pathLikeCoefficients G₀ v₀ hH i * (automorphicEigenvalues hH i) ^ n := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.pow_apply, pathLikeCoefficients,
          automorphicEigenvalues]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Orbit-indexed spectral expansion `homCount (pathAppend G₀ v₀ n) H = ∑ i, c_i * λ_i ^ n`. -/
theorem homCount_pathAppend_eq_sum_eigenvalues {U W : Type*} [Finite U] [Fintype W]
    (G₀ : SimpleGraph U) (v₀ : U) {H : Digraph W} (hH : H.IsSymmetric) (n : ℕ) :
    (homCount (pathAppend G₀ v₀ n) H : ℝ) =
      ∑ i : AutomorphicOrbit H,
        pathLikeCoefficients G₀ v₀ hH i * (automorphicEigenvalues hH i) ^ n := by
  rw [homCount_pathAppend_eq_sum_eigenvalues_ofFinite G₀ v₀ hH n]; dsimp only; congr 1
  exact congrArg (fun inst ↦ @Finset.univ _ (@instFintypeAutomorphicOrbit W inst H))
    (Subsingleton.elim _ _)

/-- Existential spectral expansion for path-like families with `lam` depending only on `H`. -/
theorem exists_eigenvalues_homCount_pathAppend.{u} {W : Type*} [Finite W]
    {H : Digraph W} (hH : H.IsSymmetric) :
    ∃ (k : ℕ) (lam : Fin k → ℝ),
      ∀ {U : Type u} [Finite U] (G₀ : SimpleGraph U) (v₀ : U),
        ∃ c : Fin k → ℝ, ∀ n : ℕ,
          (homCount (pathAppend G₀ v₀ n) H : ℝ) = ∑ i : Fin k, c i * (lam i) ^ n := by
  let _ := Fintype.ofFinite W
  let e : AutomorphicOrbit H ≃ Fin (Fintype.card (AutomorphicOrbit H)) := Fintype.equivFin _
  refine ⟨Fintype.card (AutomorphicOrbit H), automorphicEigenvalues hH ∘ e.symm,
    fun G₀ v₀ ↦ ⟨pathLikeCoefficients G₀ v₀ hH ∘ e.symm, fun n ↦ ?_⟩⟩
  rw [homCount_pathAppend_eq_sum_eigenvalues G₀ v₀ hH n]
  exact (Equiv.sum_comp e.symm fun i ↦
    pathLikeCoefficients G₀ v₀ hH i * (automorphicEigenvalues hH i) ^ n).symm

/-- Spectral expansion along `k` distinct roots of the reindexed characteristic polynomial. -/
theorem exists_coeffs_of_orbitEquiv_roots {U W : Type*} [Finite U] [Finite W]
    {H : Digraph W} (hH : H.IsSymmetric) {k : ℕ} (e : AutomorphicOrbit H ≃ Fin k)
    {lam : Fin k → ℝ} (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ j : Fin k, ((Matrix.reindex e e (automorphicMatrix H)).map
      (Nat.cast : ℕ → ℝ)).charpoly.IsRoot (lam j)) (G₀ : SimpleGraph U) (v₀ : U) :
    ∃ c : Fin k → ℝ, ∀ n : ℕ,
      (homCount (pathAppend G₀ v₀ n) H : ℝ) = ∑ j : Fin k, c j * (lam j) ^ n := by
  classical
  let _ := Fintype.ofFinite W
  have hp_reindex : ((Matrix.reindex e e (automorphicMatrix H)).map (Nat.cast : ℕ → ℝ)).charpoly =
      ((automorphicMatrix H).map (Nat.cast : ℕ → ℝ)).charpoly := by
    have hmap : (Matrix.reindex e e (automorphicMatrix H)).map (Nat.cast : ℕ → ℝ) =
        Matrix.reindex e e ((automorphicMatrix H).map (Nat.cast : ℕ → ℝ)) := by ext i j; simp
    rw [hmap, Matrix.charpoly_reindex]
  have hroots := multiset_automorphicEigenvalues_eq_roots_charpoly hH
  have hle : Multiset.map lam Finset.univ.val ≤
      ((automorphicMatrix H).map (Nat.cast : ℕ → ℝ)).charpoly.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map hlam_inj)]
    intro r hr; obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hr
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, ← hp_reindex]; exact hlam_root j
  have hcard : ((automorphicMatrix H).map (Nat.cast : ℕ → ℝ)).charpoly.roots.card ≤
      (Multiset.map lam Finset.univ.val).card := by
    rw [← hroots, Multiset.card_map, Multiset.card_map, Finset.card_val, Finset.card_val,
      Finset.card_univ, Finset.card_univ, Fintype.card_congr e]
  have heq_ms := hroots.trans (Multiset.eq_of_le_of_card_le hle hcard).symm
  have hex : ∀ i : AutomorphicOrbit H, ∃ j : Fin k, automorphicEigenvalues hH i = lam j :=
    fun i ↦ by
      obtain ⟨j, _, hj⟩ :=
        Multiset.mem_map.mp (heq_ms ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
      exact ⟨j, hj.symm⟩
  let σ : AutomorphicOrbit H → Fin k := fun i ↦ (hex i).choose
  refine ⟨fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ σ i = j), pathLikeCoefficients G₀ v₀ hH i,
    fun n ↦ ?_⟩
  rw [homCount_pathAppend_eq_sum_eigenvalues G₀ v₀ hH n,
    ← Finset.sum_fiberwise_of_maps_to (g := σ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hσi : (hex i).choose = j := (Finset.mem_filter.mp hi).2
  rw [(hex i).choose_spec, hσi]

end Papers.arxiv_2510_18770
