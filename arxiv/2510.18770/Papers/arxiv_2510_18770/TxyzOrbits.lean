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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2510_18770.PathFamilies

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Depth Orbits, Similarity Matrices, Characteristic Polynomials, and $P_4$ Seeds for $T(x, y, z)$

This module characterizes the automorphism orbits, level-size vectors, level-neighbor similarity
matrices, characteristic polynomials, and $P_4$-pinned homomorphism seed vectors of $T(x, y, z)$
and $\widehat{T}(x, y, z)$ from `arXiv:2510.18770v1` (Section 3).

## Main declarations

* `Papers.arxiv_2510_18770.exists_iso_Txyz_of_txyzDepth_eq`,
  `Papers.arxiv_2510_18770.exists_iso_TxyzHat_of_txyzDepth_eq`,
  `Papers.arxiv_2510_18770.txyzDepth_iso_TxyzHat`,
  `Papers.arxiv_2510_18770.txyzDepth_iso_Txyz`: level transitivity and depth preservation under
  digraph automorphisms of $T(x, y, z)$ and $\widehat{T}(x, y, z)$.
* `Papers.arxiv_2510_18770.txyzRep`, `Papers.arxiv_2510_18770.txyzSizeVec`,
  `Papers.arxiv_2510_18770.txyzMatrix`, `Papers.arxiv_2510_18770.txyzHatMatrix`,
  `Papers.arxiv_2510_18770.charpoly_txyzMatrix`,
  `Papers.arxiv_2510_18770.charpoly_txyzHatMatrix`: explicit level representatives, level
  cardinalities, $4 \times 4$ level-neighbor matrices, and characteristic polynomials over
  $\mathbb{R}$.
* `Papers.arxiv_2510_18770.txyzLeafSeed`, `Papers.arxiv_2510_18770.txyzNonleafSeed`,
  `Papers.arxiv_2510_18770.txyzHatLeafSeed`, `Papers.arxiv_2510_18770.txyzHatNonleafSeed`:
  explicit $P_4$-pinned homomorphism seed vectors at leaf `0` and interior vertex `1`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_18770

open SimpleGraph
open scoped Matrix

/-! ### Coordinate Adjacency Characterization and Automorphism Orbits -/

section Orbits

/-- Graph distance from `txyzRoot x y z` in `Txyz x y z` equals `(txyzDepth u).1`. -/
theorem dist_txyzRoot_eq_txyzDepth (x y z : ℕ) (u : TxyzVertex x y z) :
    (Txyz x y z).dist (txyzRoot x y z) u = (txyzDepth u).1 := by
  rw [Txyz_def, txyzRoot_def, txyzDepth_val]
  exact SimpleGraph.dist_root_sphericallySymmetricTree (TxyzDeg x y z) u

private lemma Txyz_adj_iff_list_append {x y z : ℕ} {u v : TxyzVertex x y z} :
    (Txyz x y z).Adj u v ↔ (∃ k : ℕ, v.1 = u.1 ++ [k]) ∨ (∃ k : ℕ, u.1 = v.1 ++ [k]) := by
  rw [Txyz_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact Or.inl ⟨k, u.snoc_val k hk⟩
    · exact Or.inr ⟨k, v.snoc_val k hk⟩
  · rcases h with ⟨k, hv⟩ | ⟨k, hu⟩
    · have hk : k < TxyzDeg x y z u.1.length := by simpa [hv] using v.2 u.1.length (by simp [hv])
      exact Or.inl ⟨k, hk, Subtype.ext (hv.trans (u.snoc_val k hk).symm)⟩
    · have hk : k < TxyzDeg x y z v.1.length := by simpa [hu] using u.2 v.1.length (by simp [hu])
      exact Or.inr ⟨k, hk, Subtype.ext (hu.trans (v.snoc_val k hk).symm)⟩

private def TxyzSumAdj {x y z : ℕ} :
    (Unit ⊕ Fin x ⊕ (Fin x × Fin y) ⊕ (Fin x × Fin y × Fin z)) →
      (Unit ⊕ Fin x ⊕ (Fin x × Fin y) ⊕ (Fin x × Fin y × Fin z)) → Prop
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inr (.inl a), .inr (.inr (.inl p)) => a = p.1
  | .inr (.inr (.inl p)), .inr (.inl a) => p.1 = a
  | .inr (.inr (.inl p)), .inr (.inr (.inr q)) => p.1 = q.1 ∧ p.2 = q.2.1
  | .inr (.inr (.inr q)), .inr (.inr (.inl p)) => q.1 = p.1 ∧ q.2.1 = p.2
  | _, _ => False

private lemma Txyz_adj_symm_iff {x y z : ℕ}
    (s t : Unit ⊕ Fin x ⊕ (Fin x × Fin y) ⊕ (Fin x × Fin y × Fin z)) :
    (Txyz x y z).Adj ((txyzVertexEquiv x y z).symm s) ((txyzVertexEquiv x y z).symm t) ↔
      TxyzSumAdj s t := by
  rw [Txyz_adj_iff_list_append]
  rcases s with ⟨⟩ | a | ⟨a, b⟩ | ⟨a, b, c⟩ <;>
    rcases t with ⟨⟩ | a' | ⟨a', b'⟩ | ⟨a', b', c'⟩ <;> simp [TxyzSumAdj, Fin.ext_iff] <;> omega

private def txyzSumPerm {x y z : ℕ} (σx : Equiv.Perm (Fin x)) (σy : Equiv.Perm (Fin y))
    (σz : Equiv.Perm (Fin z)) :
    Equiv.Perm (Unit ⊕ Fin x ⊕ (Fin x × Fin y) ⊕ (Fin x × Fin y × Fin z)) :=
  Equiv.sumCongr (Equiv.refl Unit)
    (Equiv.sumCongr σx
      (Equiv.sumCongr (Equiv.prodCongr σx σy) (Equiv.prodCongr σx (Equiv.prodCongr σy σz))))

private def txyzCoordIso {x y z : ℕ} (σx : Equiv.Perm (Fin x)) (σy : Equiv.Perm (Fin y))
    (σz : Equiv.Perm (Fin z)) : (Txyz x y z).toDigraph.Iso (Txyz x y z).toDigraph where
  toEquiv := (txyzVertexEquiv x y z).trans
    ((txyzSumPerm σx σy σz).trans (txyzVertexEquiv x y z).symm)
  map_rel_iff' := by
    intro u v
    rw [(Txyz x y z).toDigraph_adj, (Txyz x y z).toDigraph_adj]
    obtain ⟨s, rfl⟩ := (txyzVertexEquiv x y z).symm.surjective u
    obtain ⟨t, rfl⟩ := (txyzVertexEquiv x y z).symm.surjective v
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Txyz_adj_symm_iff]
    rcases s with ⟨⟩ | a | ⟨a, b⟩ | ⟨a, b, c⟩ <;>
      rcases t with ⟨⟩ | a' | ⟨a', b'⟩ | ⟨a', b', c'⟩ <;> simp [txyzSumPerm, TxyzSumAdj]

private lemma txyzCoordIso_txyzRoot {x y z : ℕ} (σx : Equiv.Perm (Fin x))
    (σy : Equiv.Perm (Fin y)) (σz : Equiv.Perm (Fin z)) :
    txyzCoordIso σx σy σz (txyzRoot x y z) = txyzRoot x y z := by
  change (txyzVertexEquiv x y z).symm
    (txyzSumPerm σx σy σz (txyzVertexEquiv x y z (txyzRoot x y z))) = txyzRoot x y z
  simp [txyzSumPerm]

private def liftRootFixingIsoToHat {x y z : ℕ}
    (φ : (Txyz x y z).toDigraph.Iso (Txyz x y z).toDigraph)
    (hroot : φ (txyzRoot x y z) = txyzRoot x y z) : (TxyzHat x y z).Iso (TxyzHat x y z) where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v; simp only [RelIso.coe_fn_toEquiv, TxyzHat_adj_iff]
    have hadj : (Txyz x y z).Adj (φ u) (φ v) ↔ (Txyz x y z).Adj u v := by
      rw [← (Txyz x y z).toDigraph_adj, ← (Txyz x y z).toDigraph_adj]; exact φ.map_rel_iff
    have hr : ∀ w, φ w = txyzRoot x y z ↔ w = txyzRoot x y z :=
      fun w ↦ ⟨fun h ↦ φ.injective (h.trans hroot.symm), fun h ↦ h.symm ▸ hroot⟩
    rw [hadj, hr u, hr v]

/-- Any two vertices `u, v` at the same depth in `Txyz x y z` are related by a root-fixing
automorphism of `(Txyz x y z).toDigraph` (for all `x, y, z : ℕ`). -/
theorem exists_iso_Txyz_of_txyzDepth_eq {x y z : ℕ} {u v : TxyzVertex x y z}
    (huv : txyzDepth u = txyzDepth v) :
    ∃ φ : (Txyz x y z).toDigraph.Iso (Txyz x y z).toDigraph,
      φ u = v ∧ φ (txyzRoot x y z) = txyzRoot x y z := by
  classical
  obtain ⟨s, rfl⟩ := (txyzVertexEquiv x y z).symm.surjective u
  obtain ⟨t, rfl⟩ := (txyzVertexEquiv x y z).symm.surjective v
  rcases s with ⟨⟩ | a | ⟨a, b⟩ | ⟨a, b, c⟩ <;>
    rcases t with ⟨⟩ | a' | ⟨a', b'⟩ | ⟨a', b', c'⟩ <;> simp at huv
  · exact ⟨txyzCoordIso 1 1 1,
      by change (txyzVertexEquiv x y z).symm (txyzSumPerm 1 1 1 _) = _; simp [txyzSumPerm],
      txyzCoordIso_txyzRoot 1 1 1⟩
  · exact ⟨txyzCoordIso (Equiv.swap a a') 1 1,
      by change (txyzVertexEquiv x y z).symm (txyzSumPerm _ _ _ _) = _; simp [txyzSumPerm],
      txyzCoordIso_txyzRoot _ _ _⟩
  · exact ⟨txyzCoordIso (Equiv.swap a a') (Equiv.swap b b') 1,
      by change (txyzVertexEquiv x y z).symm (txyzSumPerm _ _ _ _) = _; simp [txyzSumPerm],
      txyzCoordIso_txyzRoot _ _ _⟩
  · exact ⟨txyzCoordIso (Equiv.swap a a') (Equiv.swap b b') (Equiv.swap c c'),
      by change (txyzVertexEquiv x y z).symm (txyzSumPerm _ _ _ _) = _; simp [txyzSumPerm],
      txyzCoordIso_txyzRoot _ _ _⟩

/-- Any two vertices `u, v` at the same depth in `TxyzHat x y z` are related by a root-fixing
automorphism of `TxyzHat x y z` (for all `x, y, z : ℕ`). -/
theorem exists_iso_TxyzHat_of_txyzDepth_eq {x y z : ℕ} {u v : TxyzVertex x y z}
    (huv : txyzDepth u = txyzDepth v) :
    ∃ φ : (TxyzHat x y z).Iso (TxyzHat x y z),
      φ u = v ∧ φ (txyzRoot x y z) = txyzRoot x y z := by
  obtain ⟨φ, hφ, hroot⟩ := exists_iso_Txyz_of_txyzDepth_eq huv
  exact ⟨liftRootFixingIsoToHat φ hroot, hφ, hroot⟩

private lemma map_dist_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (ψ : G ≃g G) (u v : V) : G.dist (ψ u) (ψ v) = G.dist u v := by
  have hle : ∀ (f : G ≃g G) (a b : V), G.dist (f a) (f b) ≤ G.dist a b := fun f a b ↦ by
    obtain ⟨p, hp⟩ := (hG a b).exists_walk_length_eq_dist
    have h := SimpleGraph.dist_le (p.map f.toHom); rwa [Walk.length_map, hp] at h
  refine le_antisymm (hle ψ u v) ?_
  have h := hle ψ.symm (ψ u) (ψ v); rwa [ψ.symm_apply_apply, ψ.symm_apply_apply] at h

private lemma txyzDepth_iso_of_map_root {x y z : ℕ} (ψ : Txyz x y z ≃g Txyz x y z)
    (hroot : ψ (txyzRoot x y z) = txyzRoot x y z) (u : TxyzVertex x y z) :
    txyzDepth (ψ u) = txyzDepth u := by
  ext; rw [← dist_txyzRoot_eq_txyzDepth, ← dist_txyzRoot_eq_txyzDepth]
  calc (Txyz x y z).dist (txyzRoot x y z) (ψ u)
      = (Txyz x y z).dist (ψ (txyzRoot x y z)) (ψ u) := by rw [hroot]
    _ = (Txyz x y z).dist (txyzRoot x y z) u :=
        map_dist_of_connected (isTree_Txyz x y z).connected ψ _ _

/-- Every digraph automorphism of `TxyzHat x y z` fixes `txyzRoot x y z` (for all `x, y, z : ℕ`). -/
theorem iso_TxyzHat_txyzRoot {x y z : ℕ} (φ : (TxyzHat x y z).Iso (TxyzHat x y z)) :
    φ (txyzRoot x y z) = txyzRoot x y z := by
  rw [← TxyzHat_adj_self_iff, φ.map_rel_iff, TxyzHat_adj_self_iff]

private def unliftHatIso {x y z : ℕ} (φ : (TxyzHat x y z).Iso (TxyzHat x y z)) :
    Txyz x y z ≃g Txyz x y z where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v; simp only [RelIso.coe_fn_toEquiv]
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.irrefl]
    · have h1 : ¬ (φ u = txyzRoot x y z ∧ φ v = txyzRoot x y z) :=
        fun ⟨ha, hb⟩ ↦ huv (φ.injective (ha.trans hb.symm))
      have h2 : ¬ (u = txyzRoot x y z ∧ v = txyzRoot x y z) :=
        fun ⟨ha, hb⟩ ↦ huv (ha.trans hb.symm)
      have hm := φ.map_rel_iff (a := u) (b := v)
      simp only [TxyzHat_adj_iff, h1, h2, or_false] at hm; exact hm

/-- Every digraph automorphism of `TxyzHat x y z` preserves `txyzDepth` (for all `x, y, z : ℕ`). -/
theorem txyzDepth_iso_TxyzHat {x y z : ℕ} (φ : (TxyzHat x y z).Iso (TxyzHat x y z))
    (u : TxyzVertex x y z) : txyzDepth (φ u) = txyzDepth u :=
  txyzDepth_iso_of_map_root (unliftHatIso φ) (iso_TxyzHat_txyzRoot φ) u

/-- Automorphic similarity in `TxyzHat x y z` coincides with equality of `txyzDepth` (for all
`x, y, z : ℕ`). -/
theorem exists_iso_TxyzHat_iff_txyzDepth_eq {x y z : ℕ} {u v : TxyzVertex x y z} :
    (∃ φ : (TxyzHat x y z).Iso (TxyzHat x y z), φ u = v) ↔ txyzDepth u = txyzDepth v :=
  ⟨fun ⟨φ, h⟩ ↦ h ▸ (txyzDepth_iso_TxyzHat φ u).symm,
    fun h ↦ let ⟨φ, hφ, _⟩ := exists_iso_TxyzHat_of_txyzDepth_eq h; ⟨φ, hφ⟩⟩

private lemma head?_eq_of_adj_of_ne_root {x y z : ℕ} {u v : TxyzVertex x y z}
    (hadj : (Txyz x y z).Adj u v) (hu : u ≠ txyzRoot x y z) (hv : v ≠ txyzRoot x y z) :
    u.1.head? = v.1.head? := by
  rw [Txyz_adj_iff_list_append] at hadj
  rcases hadj with ⟨k, hvk⟩ | ⟨k, huk⟩
  · rcases h : u.1 with _ | ⟨hd, tl⟩
    · exact False.elim (hu (eq_txyzRoot_iff.mpr h))
    · simp [hvk, h]
  · rcases h : v.1 with _ | ⟨hd, tl⟩
    · exact False.elim (hv (eq_txyzRoot_iff.mpr h))
    · simp [huk, h]

private lemma txyzRoot_mem_support_of_head?_ne {x y z : ℕ} {u v : TxyzVertex x y z}
    (p : (Txyz x y z).Walk u v) (hne : u.1.head? ≠ v.1.head?) :
    txyzRoot x y z ∈ p.support := by
  induction p with
  | nil => exact False.elim (hne rfl)
  | @cons a b c hab tail ih =>
    rw [Walk.support_cons, List.mem_cons]
    by_cases ha : a = txyzRoot x y z
    · exact Or.inl ha.symm
    · by_cases hb : b = txyzRoot x y z
      · exact Or.inr (hb ▸ tail.start_mem_support)
      · exact Or.inr (ih (head?_eq_of_adj_of_ne_root hab ha hb ▸ hne))

private def toSimpleGraphIso {V : Type*} {G : SimpleGraph V}
    (φ : G.toDigraph.Iso G.toDigraph) : G ≃g G where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v; simp only [RelIso.coe_fn_toEquiv]
    rw [← G.toDigraph_adj, ← G.toDigraph_adj]; exact φ.map_rel_iff

/-- When `2 ≤ x`, `1 ≤ y`, and `1 ≤ z`, every digraph automorphism of `(Txyz x y z).toDigraph`
fixes `txyzRoot x y z`. -/
theorem iso_Txyz_txyzRoot {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (φ : (Txyz x y z).toDigraph.Iso (Txyz x y z).toDigraph) :
    φ (txyzRoot x y z) = txyzRoot x y z := by
  let ψ := toSimpleGraphIso φ
  have hconn := (isTree_Txyz x y z).connected
  have hmax : ∀ w : TxyzVertex x y z, (Txyz x y z).dist (φ (txyzRoot x y z)) w ≤ 3 := fun w ↦ by
    have heq : w = ψ (ψ.symm w) := (ψ.apply_symm_apply w).symm
    calc (Txyz x y z).dist (ψ (txyzRoot x y z)) w
        = (Txyz x y z).dist (ψ (txyzRoot x y z)) (ψ (ψ.symm w)) := by rw [← heq]
      _ = (txyzDepth (ψ.symm w)).1 :=
          (map_dist_of_connected hconn ψ _ _).trans (dist_txyzRoot_eq_txyzDepth x y z _)
      _ ≤ 3 := Nat.lt_succ_iff.mp (txyzDepth (ψ.symm w)).2
  by_contra hne
  rcases hlist : (φ (txyzRoot x y z)).1 with _ | ⟨a₀, tl⟩
  · exact hne (eq_txyzRoot_iff.mpr hlist)
  · let a₁ : ℕ := if a₀ = 0 then 1 else 0
    have ha₁_lt : a₁ < x := by dsimp [a₁]; split_ifs <;> omega
    have ha₁_ne : a₀ ≠ a₁ := by dsimp [a₁]; split_ifs <;> omega
    let w : TxyzVertex x y z :=
      (txyzVertexEquiv x y z).symm (Sum.inr (Sum.inr (Sum.inr (⟨a₁, ha₁_lt⟩, ⟨0, hy⟩, ⟨0, hz⟩))))
    obtain ⟨p, hp⟩ := (hconn (φ (txyzRoot x y z)) w).exists_walk_length_eq_dist
    have hmem := txyzRoot_mem_support_of_head?_ne p (by simp [hlist, w, ha₁_ne])
    have hsplit := congrArg Walk.length (Walk.take_spec p hmem)
    rw [Walk.length_append, hp] at hsplit
    have hd1 : 1 ≤ (p.takeUntil (txyzRoot x y z) hmem).length := by
      have hpos : 1 ≤ (Txyz x y z).dist (φ (txyzRoot x y z)) (txyzRoot x y z) := by
        rw [SimpleGraph.dist_comm, dist_txyzRoot_eq_txyzDepth, txyzDepth_val, hlist]; simp
      exact hpos.trans (SimpleGraph.dist_le _)
    have hd2 : 3 ≤ (p.dropUntil (txyzRoot x y z) hmem).length := by
      have h3 : 3 = (Txyz x y z).dist (txyzRoot x y z) w := by
        rw [dist_txyzRoot_eq_txyzDepth]; simp [w]
      exact h3.le.trans (SimpleGraph.dist_le _)
    have := hmax w; omega

/-- When `2 ≤ x`, `1 ≤ y`, and `1 ≤ z`, every digraph automorphism of `(Txyz x y z).toDigraph`
preserves `txyzDepth`. -/
theorem txyzDepth_iso_Txyz {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (φ : (Txyz x y z).toDigraph.Iso (Txyz x y z).toDigraph) (u : TxyzVertex x y z) :
    txyzDepth (φ u) = txyzDepth u :=
  txyzDepth_iso_of_map_root (toSimpleGraphIso φ) (iso_Txyz_txyzRoot hx hy hz φ) u

/-- When `2 ≤ x`, `1 ≤ y`, and `1 ≤ z`, automorphic similarity in `(Txyz x y z).toDigraph`
coincides with equality of `txyzDepth`. -/
theorem exists_iso_Txyz_iff_txyzDepth_eq {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    {u v : TxyzVertex x y z} :
    (∃ φ : (Txyz x y z).toDigraph.Iso (Txyz x y z).toDigraph, φ u = v) ↔
      txyzDepth u = txyzDepth v :=
  ⟨fun ⟨φ, h⟩ ↦ h ▸ (txyzDepth_iso_Txyz hx hy hz φ u).symm,
    fun h ↦ let ⟨φ, hφ, _⟩ := exists_iso_Txyz_of_txyzDepth_eq h; ⟨φ, hφ⟩⟩

end Orbits

/-! ### Level Representatives, Cardinalities, Similarity Matrices, and Characteristic Polynomials -/

section MatricesAndCharpoly

/-- Canonical representative vertex at each depth `i : Fin 4` in `Txyz x y z` when
`1 ≤ x`, `1 ≤ y`, and `1 ≤ z`. -/
def txyzRep {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : Fin 4 → TxyzVertex x y z :=
  fun i ↦ if i = 0 then txyzRoot x y z
    else if i = 1 then (txyzVertexEquiv x y z).symm (Sum.inr (Sum.inl ⟨0, hx⟩))
    else if i = 2 then (txyzVertexEquiv x y z).symm (Sum.inr (Sum.inr (Sum.inl (⟨0, hx⟩, ⟨0, hy⟩))))
    else (txyzVertexEquiv x y z).symm (Sum.inr (Sum.inr (Sum.inr (⟨0, hx⟩, ⟨0, hy⟩, ⟨0, hz⟩))))

/-- Definitional unfolding of `txyzRep`. -/
theorem txyzRep_def {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzRep hx hy hz = fun i ↦ if i = 0 then txyzRoot x y z
      else if i = 1 then (txyzVertexEquiv x y z).symm (Sum.inr (Sum.inl ⟨0, hx⟩))
      else if i = 2 then
        (txyzVertexEquiv x y z).symm (Sum.inr (Sum.inr (Sum.inl (⟨0, hx⟩, ⟨0, hy⟩))))
      else (txyzVertexEquiv x y z).symm
        (Sum.inr (Sum.inr (Sum.inr (⟨0, hx⟩, ⟨0, hy⟩, ⟨0, hz⟩)))) := by rfl
/-- Evaluation of `txyzRep` at depth `i`. -/
theorem txyzRep_apply {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (i : Fin 4) :
    txyzRep hx hy hz i = if i = 0 then txyzRoot x y z
      else if i = 1 then (txyzVertexEquiv x y z).symm (Sum.inr (Sum.inl ⟨0, hx⟩))
      else if i = 2 then
        (txyzVertexEquiv x y z).symm (Sum.inr (Sum.inr (Sum.inl (⟨0, hx⟩, ⟨0, hy⟩))))
      else (txyzVertexEquiv x y z).symm
        (Sum.inr (Sum.inr (Sum.inr (⟨0, hx⟩, ⟨0, hy⟩, ⟨0, hz⟩)))) := by rfl
/-- At depth `0`, `txyzRep` is `txyzRoot x y z`. -/
@[simp] theorem txyzRep_zero {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzRep hx hy hz 0 = txyzRoot x y z := by rfl
/-- The representative `txyzRep hx hy hz i` has depth `i`. -/
@[simp] theorem txyzDepth_txyzRep {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (i : Fin 4) :
    txyzDepth (txyzRep hx hy hz i) = i := by fin_cases i <;> simp [txyzRep_apply]

/-- When `1 ≤ x`, `1 ≤ y`, and `1 ≤ z`, `txyzDepth` is surjective onto `Fin 4`. -/
theorem surjective_txyzDepth {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    Function.Surjective (txyzDepth (x := x) (y := y) (z := z)) :=
  fun i ↦ ⟨txyzRep hx hy hz i, txyzDepth_txyzRep hx hy hz i⟩

/-- Vector `![1, x, x * y, x * y * z]` of level cardinalities in `Txyz x y z` and `TxyzHat x y z`.
-/
def txyzSizeVec (x y z : ℕ) : Fin 4 → ℕ := ![1, x, x * y, x * y * z]
/-- Definitional unfolding of `txyzSizeVec`. -/
theorem txyzSizeVec_def (x y z : ℕ) : txyzSizeVec x y z = ![1, x, x * y, x * y * z] := by rfl
/-- Entry evaluation of `txyzSizeVec`. -/
@[simp] theorem txyzSizeVec_apply (x y z : ℕ) (i : Fin 4) :
    txyzSizeVec x y z i = ![1, x, x * y, x * y * z] i := by rfl

/-- Exact cardinality of depth level `i` in `TxyzVertex x y z` for all `x, y, z : ℕ`. -/
theorem natCard_txyzDepth_eq (x y z : ℕ) (i : Fin 4) :
    Nat.card {v : TxyzVertex x y z // txyzDepth v = i} = txyzSizeVec x y z i := by
  let hT := SimpleGraph.isTree_sphericallySymmetricTree (TxyzDeg x y z)
  let o := SimpleGraph.SphericallySymmetricVertex.root (TxyzDeg x y z)
  have hmem : ∀ v : TxyzVertex x y z, txyzDepth v = i ↔ v ∈ hT.levelFinset o i.1 := fun v ↦ by
    rw [hT.mem_levelFinset_iff, SimpleGraph.dist_root_sphericallySymmetricTree, Fin.ext_iff,
      txyzDepth_val]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hmem), Nat.card_eq_fintype_card, Fintype.card_coe,
    SimpleGraph.card_levelFinset_sphericallySymmetricTree]
  fin_cases i <;> simp [Finset.prod_range_succ, Nat.mul_assoc]

/-- Explicit $4 \times 4$ level-neighbor matrix of $T(x, y, z)$. -/
def txyzMatrix (x y z : ℕ) : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    if (i, j) = (0, 1) then x else if (i, j) = (1, 0) then 1
    else if (i, j) = (1, 2) then y else if (i, j) = (2, 1) then 1
    else if (i, j) = (2, 3) then z else if (i, j) = (3, 2) then 1 else 0
/-- Definitional unfolding of `txyzMatrix`. -/
theorem txyzMatrix_def (x y z : ℕ) :
    txyzMatrix x y z = Matrix.of fun i j ↦
      if (i, j) = (0, 1) then x else if (i, j) = (1, 0) then 1
      else if (i, j) = (1, 2) then y else if (i, j) = (2, 1) then 1
      else if (i, j) = (2, 3) then z else if (i, j) = (3, 2) then 1 else 0 := by rfl
/-- Entry evaluation of `txyzMatrix`. -/
@[simp] theorem txyzMatrix_apply (x y z : ℕ) (i j : Fin 4) :
    txyzMatrix x y z i j =
      if (i, j) = (0, 1) then x else if (i, j) = (1, 0) then 1
      else if (i, j) = (1, 2) then y else if (i, j) = (2, 1) then 1
      else if (i, j) = (2, 3) then z else if (i, j) = (3, 2) then 1 else 0 := by rfl

/-- Explicit $4 \times 4$ level-neighbor matrix of $\widehat{T}(x, y, z)$, obtained from
`txyzMatrix x y z` by setting entry `(0, 0)` to `1`. -/
def txyzHatMatrix (x y z : ℕ) : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦ if (i, j) = (0, 0) then 1 else txyzMatrix x y z i j
/-- Definitional unfolding of `txyzHatMatrix`. -/
theorem txyzHatMatrix_def (x y z : ℕ) :
    txyzHatMatrix x y z =
      Matrix.of fun i j ↦ if (i, j) = (0, 0) then 1 else txyzMatrix x y z i j := by rfl
/-- Entry evaluation of `txyzHatMatrix`. -/
@[simp] theorem txyzHatMatrix_apply (x y z : ℕ) (i j : Fin 4) :
    txyzHatMatrix x y z i j = if (i, j) = (0, 0) then 1 else txyzMatrix x y z i j := by rfl

/-- For every vertex `u` of `Txyz x y z` and every level `j : Fin 4`, the number of neighbors of
`u` in `Txyz x y z` at depth `j` equals `txyzMatrix x y z (txyzDepth u) j` (for all `x, y, z : ℕ`).
-/
theorem natCard_adj_Txyz_txyzDepth_eq (x y z : ℕ) (u : TxyzVertex x y z) (j : Fin 4) :
    Nat.card {w : TxyzVertex x y z // (Txyz x y z).Adj u w ∧ txyzDepth w = j} =
      txyzMatrix x y z (txyzDepth u) j := by
  let S := Unit ⊕ Fin x ⊕ (Fin x × Fin y) ⊕ (Fin x × Fin y × Fin z)
  let lvlS : S → Fin 4
    | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr (.inl _)) => 2 | .inr (.inr (.inr _)) => 3
  have hlvl : ∀ t : S, txyzDepth ((txyzVertexEquiv x y z).symm t) = lvlS t := by
    rintro (⟨⟩ | a | ⟨a, b⟩ | ⟨a, b, c⟩) <;> simp [lvlS]
  obtain ⟨s, rfl⟩ := (txyzVertexEquiv x y z).symm.surjective u; rw [hlvl s]
  have e : {w : TxyzVertex x y z //
        (Txyz x y z).Adj ((txyzVertexEquiv x y z).symm s) w ∧ txyzDepth w = j} ≃
      {t : S // TxyzSumAdj s t ∧ lvlS t = j} :=
    { toFun := fun ⟨w, hw1, hw2⟩ ↦ ⟨txyzVertexEquiv x y z w, by
        have h1 : (Txyz x y z).Adj ((txyzVertexEquiv x y z).symm s)
            ((txyzVertexEquiv x y z).symm (txyzVertexEquiv x y z w)) := by simpa using hw1
        exact ⟨(Txyz_adj_symm_iff s _).mp h1,
          ((Equiv.symm_apply_apply _ w) ▸ hlvl (txyzVertexEquiv x y z w)).symm.trans hw2⟩⟩
      invFun := fun ⟨t, ht1, ht2⟩ ↦
        ⟨(txyzVertexEquiv x y z).symm t, (Txyz_adj_symm_iff s t).mpr ht1, (hlvl t).trans ht2⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext ((txyzVertexEquiv x y z).symm_apply_apply w)
      right_inv := fun ⟨t, _⟩ ↦ Subtype.ext ((txyzVertexEquiv x y z).apply_symm_apply t) }
  have hemp : ∀ {P : S → Prop}, (∀ t, ¬ P t) → Nat.card {t : S // P t} = 0 :=
    fun h ↦ @Nat.card_of_isEmpty _ ⟨fun ⟨t, ht⟩ ↦ h t ht⟩
  have huniq : ∀ {P : S → Prop} (t₀ : S),
      P t₀ → (∀ t, P t → t = t₀) → Nat.card {t : S // P t} = 1 :=
    fun t₀ ht₀ hu ↦ (Nat.card_congr
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨t₀, ht₀⟩
        left_inv := fun ⟨t, ht⟩ ↦ Subtype.ext (hu t ht).symm, right_inv := fun ⟨⟩ ↦ rfl }).trans
      (by simp)
  rw [Nat.card_congr e]
  rcases s with ⟨⟩ | a | ⟨a, b⟩ | ⟨a, b, c⟩ <;> fin_cases j <;>
    simp only [lvlS, txyzMatrix_apply, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, and_self, ↓reduceIte] <;> norm_num <;>
    try { refine hemp fun t ⟨ht1, ht2⟩ ↦ ?_;
          rcases t with ⟨⟩ | _ | _ | _ <;> simp [TxyzSumAdj] at ht1 ht2 }
  · refine (Nat.card_congr
      { toFun := fun ⟨t, _, ht2⟩ ↦ match t, ht2 with | .inr (.inl a'), _ => a'
        invFun := fun a' ↦ ⟨.inr (.inl a'), trivial, rfl⟩
        left_inv := fun ⟨t, _, ht2⟩ ↦ by rcases t with ⟨⟩ | a' | p | q <;> simp at ht2; rfl
        right_inv := fun _ ↦ rfl }).trans (by simp)
  · refine huniq (.inl ()) ⟨trivial, rfl⟩ fun t ⟨_, ht2⟩ ↦ ?_
    rcases t with ⟨⟩ | a' | p | q <;> simp at ht2 ⊢
  · refine (Nat.card_congr
      { toFun := fun ⟨t, _, ht2⟩ ↦ match t, ht2 with | .inr (.inr (.inl p)), _ => p.2
        invFun := fun b' ↦ ⟨.inr (.inr (.inl (a, b'))), rfl, rfl⟩
        left_inv := fun ⟨t, ht1, ht2⟩ ↦ by
          rcases t with ⟨⟩ | a' | ⟨a', b'⟩ | q <;> simp at ht2
          dsimp only [TxyzSumAdj] at ht1; subst ht1; rfl
        right_inv := fun _ ↦ rfl }).trans (by simp)
  · refine huniq (.inr (.inl a)) ⟨rfl, rfl⟩ fun t ⟨ht1, ht2⟩ ↦ ?_
    rcases t with ⟨⟩ | a' | p | q <;> simp at ht2
    dsimp only [TxyzSumAdj] at ht1; subst ht1; rfl
  · refine (Nat.card_congr
      { toFun := fun ⟨t, _, ht2⟩ ↦ match t, ht2 with | .inr (.inr (.inr q)), _ => q.2.2
        invFun := fun c' ↦ ⟨.inr (.inr (.inr (a, b, c'))), ⟨rfl, rfl⟩, rfl⟩
        left_inv := fun ⟨t, ht1, ht2⟩ ↦ Subtype.ext (by
          rcases t with ⟨⟩ | a' | p | ⟨a', b', c'⟩ <;> simp at ht2
          dsimp only [TxyzSumAdj] at ht1; rcases ht1 with ⟨rfl, rfl⟩; rfl)
        right_inv := fun _ ↦ rfl }).trans (by simp)
  · refine huniq (.inr (.inr (.inl (a, b)))) ⟨⟨rfl, rfl⟩, rfl⟩ fun t ⟨ht1, ht2⟩ ↦ ?_
    rcases t with ⟨⟩ | a' | ⟨a', b'⟩ | q <;> simp at ht2
    dsimp only [TxyzSumAdj] at ht1; rcases ht1 with ⟨rfl, rfl⟩; rfl

/-- For every vertex `u` of `TxyzHat x y z` and every level `j : Fin 4`, the number of neighbors
of `u` in `TxyzHat x y z` at depth `j` equals `txyzHatMatrix x y z (txyzDepth u) j` (for all
`x, y, z : ℕ`). -/
theorem natCard_adj_TxyzHat_txyzDepth_eq (x y z : ℕ) (u : TxyzVertex x y z) (j : Fin 4) :
    Nat.card {w : TxyzVertex x y z // (TxyzHat x y z).Adj u w ∧ txyzDepth w = j} =
      txyzHatMatrix x y z (txyzDepth u) j := by
  by_cases h0 : txyzDepth u = 0 ∧ j = 0
  · rcases h0 with ⟨hu0, rfl⟩
    have hw_eq : ∀ w : TxyzVertex x y z, txyzDepth w = 0 → w = txyzRoot x y z := fun w hw0 ↦ by
      rw [eq_txyzRoot_iff, ← List.length_eq_zero_iff, ← txyzDepth_val, hw0]; rfl
    obtain rfl := hw_eq u hu0; rw [txyzDepth_txyzRoot]
    refine (Nat.card_congr
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨txyzRoot x y z, TxyzHat_adj_self_iff.mpr rfl, txyzDepth_txyzRoot x y z⟩
        left_inv := fun ⟨w, _, hw0⟩ ↦ Subtype.ext (hw_eq w hw0).symm
        right_inv := fun ⟨⟩ ↦ rfl }).trans (by simp)
  · have hsame : ∀ w : TxyzVertex x y z,
        ((TxyzHat x y z).Adj u w ∧ txyzDepth w = j) ↔ ((Txyz x y z).Adj u w ∧ txyzDepth w = j) := by
      intro w; rw [TxyzHat_adj_iff]
      refine ⟨fun ⟨hadj, hw⟩ ↦ ⟨?_, hw⟩, fun ⟨hadj, hw⟩ ↦ ⟨Or.inl hadj, hw⟩⟩
      rcases hadj with hT | ⟨hu_r, hw_r⟩
      · exact hT
      · exact False.elim (h0 ⟨hu_r ▸ txyzDepth_txyzRoot x y z,
          hw.symm.trans (hw_r ▸ txyzDepth_txyzRoot x y z)⟩)
    have hne : (txyzDepth u, j) ≠ (0, 0) := fun h ↦ h0 (Prod.mk.inj h)
    rw [txyzHatMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
      ← natCard_adj_Txyz_txyzDepth_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight hsame)

/-- Characteristic polynomial of `txyzMatrix x y z` over `ℝ`. -/
theorem charpoly_txyzMatrix (x y z : ℕ) :
    ((txyzMatrix x y z).map (Nat.cast : ℕ → ℝ)).charpoly =
      Polynomial.X ^ 4 - Polynomial.C ((x + y + z : ℕ) : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C ((x * z : ℕ) : ℝ) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.charmatrix_apply,
    Matrix.diagonal_apply, Matrix.map_apply, txyzMatrix_apply, Prod.mk.injEq, Fin.ext_iff,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, Fin.val_zero, Fin.val_one,
    Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
    Fin.lt_def, ↓reduceIte, Nat.cast_add, Nat.cast_mul, map_add, map_mul]
  norm_num; ring

/-- Characteristic polynomial of `txyzHatMatrix x y z` over `ℝ`. -/
theorem charpoly_txyzHatMatrix (x y z : ℕ) :
    ((txyzHatMatrix x y z).map (Nat.cast : ℕ → ℝ)).charpoly =
      Polynomial.X ^ 4 - Polynomial.X ^ 3 -
        Polynomial.C ((x + y + z : ℕ) : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C ((y + z : ℕ) : ℝ) * Polynomial.X +
        Polynomial.C ((x * z : ℕ) : ℝ) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.charmatrix_apply,
    Matrix.diagonal_apply, Matrix.map_apply, txyzHatMatrix_apply, txyzMatrix_apply, Prod.mk.injEq,
    Fin.ext_iff, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, Fin.val_zero,
    Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, Fin.lt_def, ↓reduceIte, Nat.cast_one,
    Nat.cast_add, Nat.cast_mul, map_one, map_add, map_mul]
  norm_num; ring

end MatricesAndCharpoly

/-! ### $P_4$ Pinned Seed Vectors for $T(x, y, z)$ and $\widehat{T}(x, y, z)$ -/

section SeedVectors

/-- Pinned $P_4$-homomorphism seed vector for $T(x, y, z)$ at the leaf vertex `0 : Fin 4`. -/
def txyzLeafSeed (x y z : ℕ) : Fin 4 → ℕ :=
  ![x * (x + y * (1 + z)), x * (1 + y) + y * (1 + y + z),
    x + y * (1 + z) + z * (1 + z), 1 + y + z]
/-- Definitional unfolding of `txyzLeafSeed`. -/
theorem txyzLeafSeed_def (x y z : ℕ) :
    txyzLeafSeed x y z = ![x * (x + y * (1 + z)), x * (1 + y) + y * (1 + y + z),
      x + y * (1 + z) + z * (1 + z), 1 + y + z] := by rfl
/-- Entry evaluation of `txyzLeafSeed`. -/
@[simp] theorem txyzLeafSeed_apply (x y z : ℕ) (i : Fin 4) :
    txyzLeafSeed x y z i = ![x * (x + y * (1 + z)), x * (1 + y) + y * (1 + y + z),
      x + y * (1 + z) + z * (1 + z), 1 + y + z] i := by rfl

/-- Pinned $P_4$-homomorphism seed vector for $T(x, y, z)$ at the interior vertex `1 : Fin 4`. -/
def txyzNonleafSeed (x y z : ℕ) : Fin 4 → ℕ :=
  ![x * (1 + y) * x, (x + y * (1 + z)) * (1 + y), (1 + y + z) * (1 + z), 1 + z]
/-- Definitional unfolding of `txyzNonleafSeed`. -/
theorem txyzNonleafSeed_def (x y z : ℕ) :
    txyzNonleafSeed x y z =
      ![x * (1 + y) * x, (x + y * (1 + z)) * (1 + y), (1 + y + z) * (1 + z), 1 + z] := by rfl
/-- Entry evaluation of `txyzNonleafSeed`. -/
@[simp] theorem txyzNonleafSeed_apply (x y z : ℕ) (i : Fin 4) :
    txyzNonleafSeed x y z i =
      ![x * (1 + y) * x, (x + y * (1 + z)) * (1 + y), (1 + y + z) * (1 + z), 1 + z] i := by rfl

/-- Pinned $P_4$-homomorphism seed vector for $\widehat{T}(x, y, z)$ at the leaf vertex
`0 : Fin 4`. -/
def txyzHatLeafSeed (x y z : ℕ) : Fin 4 → ℕ :=
  ![(1 + x) + x * (1 + y) + x * ((1 + x) + y * (1 + z)),
    (1 + x) + x * (1 + y) + y * (1 + y + z), (1 + x) + y * (1 + z) + z * (1 + z), 1 + y + z]
/-- Definitional unfolding of `txyzHatLeafSeed`. -/
theorem txyzHatLeafSeed_def (x y z : ℕ) :
    txyzHatLeafSeed x y z = ![(1 + x) + x * (1 + y) + x * ((1 + x) + y * (1 + z)),
      (1 + x) + x * (1 + y) + y * (1 + y + z),
      (1 + x) + y * (1 + z) + z * (1 + z), 1 + y + z] := by rfl
/-- Entry evaluation of `txyzHatLeafSeed`. -/
@[simp] theorem txyzHatLeafSeed_apply (x y z : ℕ) (i : Fin 4) :
    txyzHatLeafSeed x y z i = ![(1 + x) + x * (1 + y) + x * ((1 + x) + y * (1 + z)),
      (1 + x) + x * (1 + y) + y * (1 + y + z),
      (1 + x) + y * (1 + z) + z * (1 + z), 1 + y + z] i := by rfl

/-- Pinned $P_4$-homomorphism seed vector for $\widehat{T}(x, y, z)$ at the interior vertex
`1 : Fin 4`. -/
def txyzHatNonleafSeed (x y z : ℕ) : Fin 4 → ℕ :=
  ![((1 + x) + x * (1 + y)) * (1 + x), ((1 + x) + y * (1 + z)) * (1 + y),
    (1 + y + z) * (1 + z), 1 + z]
/-- Definitional unfolding of `txyzHatNonleafSeed`. -/
theorem txyzHatNonleafSeed_def (x y z : ℕ) :
    txyzHatNonleafSeed x y z = ![((1 + x) + x * (1 + y)) * (1 + x),
      ((1 + x) + y * (1 + z)) * (1 + y), (1 + y + z) * (1 + z), 1 + z] := by rfl
/-- Entry evaluation of `txyzHatNonleafSeed`. -/
@[simp] theorem txyzHatNonleafSeed_apply (x y z : ℕ) (i : Fin 4) :
    txyzHatNonleafSeed x y z i = ![((1 + x) + x * (1 + y)) * (1 + x),
      ((1 + x) + y * (1 + z)) * (1 + y), (1 + y + z) * (1 + z), 1 + z] i := by rfl

private lemma natCard_sigma_adj_eq_mulVec {W : Type*} [Finite W] {H : Digraph W}
    {lvl : W → Fin 4} {M : Matrix (Fin 4) (Fin 4) ℕ}
    (hM : ∀ a j, Nat.card {w : W // H.Adj a w ∧ lvl w = j} = M (lvl a) j)
    {F : W → Type*} [∀ w, Finite (F w)] {g : Fin 4 → ℕ}
    (hF : ∀ w, Nat.card (F w) = g (lvl w)) (a : W) :
    Nat.card (Σ w : {w : W // H.Adj a w}, F w.1) = (M *ᵥ g) (lvl a) := by
  classical
  have := Fintype.ofFinite W
  have := fun w ↦ Fintype.ofFinite (F w)
  have e : (Σ w : {w : W // H.Adj a w}, F w.1) ≃
      Σ j : Fin 4, Σ w : {w : W // H.Adj a w ∧ lvl w = j}, F w.1 :=
    { toFun := fun ⟨⟨w, hw⟩, x⟩ ↦ ⟨lvl w, ⟨w, hw, rfl⟩, x⟩
      invFun := fun ⟨_, ⟨w, hw, _⟩, x⟩ ↦ ⟨⟨w, hw⟩, x⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, h⟩, _⟩ ↦ by subst h; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_sigma]
  have hconst : ∀ w : {w : W // H.Adj a w ∧ lvl w = j}, Fintype.card (F w.1) = g j := fun w ↦ by
    rw [← Nat.card_eq_fintype_card, hF w.1, w.2.2]
  rw [Finset.sum_congr rfl fun w _ ↦ hconst w, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hM a j, smul_eq_mul]

private lemma natCard_adj_eq_mulVec_ones {W : Type*} [Finite W] {H : Digraph W}
    {lvl : W → Fin 4} {M : Matrix (Fin 4) (Fin 4) ℕ}
    (hM : ∀ a j, Nat.card {w : W // H.Adj a w ∧ lvl w = j} = M (lvl a) j) (a : W) :
    Nat.card {w : W // H.Adj a w} = (M *ᵥ ![1, 1, 1, 1]) (lvl a) := by
  have ep : {w : W // H.Adj a w} ≃ Σ _ : {w : W // H.Adj a w}, PUnit.{1} :=
    { toFun := fun w ↦ ⟨w, PUnit.unit⟩, invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, ⟨⟩⟩ ↦ rfl }
  rw [Nat.card_congr ep]
  exact natCard_sigma_adj_eq_mulVec (F := fun _ ↦ PUnit.{1}) (g := ![1, 1, 1, 1]) hM
    (fun w ↦ by generalize lvl w = i; fin_cases i <;> simp) a

private lemma pathGraph_four_isRelHom_iff {W : Type*} {H : Digraph W} (hH : H.IsSymmetric)
    (f : Fin 4 → W) :
    PaperLib.SimpleGraph.IsRelHom (SimpleGraph.pathGraph 4) H.Adj f ↔
      H.Adj (f 0) (f 1) ∧ H.Adj (f 1) (f 2) ∧ H.Adj (f 2) (f 3) := by
  refine ⟨fun hf ↦ ⟨hf (SimpleGraph.pathGraph_adj.mpr (by decide)),
    hf (SimpleGraph.pathGraph_adj.mpr (by decide)),
    hf (SimpleGraph.pathGraph_adj.mpr (by decide))⟩, ?_⟩
  rintro ⟨h01, h12, h23⟩ i j hij; rw [SimpleGraph.pathGraph_adj] at hij
  fin_cases i <;> fin_cases j <;> simp at hij
  exacts [h01, hH h01, h12, hH h12, h23, hH h23]

private lemma pinnedHomCount_pathGraph_four_zero_of_levelMatrix {W : Type*} [Finite W]
    {H : Digraph W} (hH : H.IsSymmetric) {lvl : W → Fin 4} {M : Matrix (Fin 4) (Fin 4) ℕ}
    (hM : ∀ a j, Nat.card {w : W // H.Adj a w ∧ lvl w = j} = M (lvl a) j) (u : W) :
    pinnedHomCount (SimpleGraph.pathGraph 4) 0 H u =
      (M *ᵥ (M *ᵥ (M *ᵥ ![1, 1, 1, 1]))) (lvl u) := by
  rw [pinnedHomCount_def]
  have e : {f : Fin 4 → W //
      PaperLib.SimpleGraph.IsRelHom (SimpleGraph.pathGraph 4) H.Adj f ∧ f 0 = u} ≃
      Σ w₁ : {w : W // H.Adj u w}, Σ w₂ : {w : W // H.Adj w₁.1 w}, {w₃ : W // H.Adj w₂.1 w₃} :=
    { toFun := fun ⟨f, hf, hf0⟩ ↦
        let ⟨h01, h12, h23⟩ := (pathGraph_four_isRelHom_iff hH f).mp hf
        ⟨⟨f 1, hf0 ▸ h01⟩, ⟨f 2, h12⟩, ⟨f 3, h23⟩⟩
      invFun := fun ⟨w₁, w₂, w₃⟩ ↦
        ⟨![u, w₁.1, w₂.1, w₃.1], (pathGraph_four_isRelHom_iff hH _).mpr ⟨w₁.2, w₂.2, w₃.2⟩, rfl⟩
      left_inv := fun ⟨f, _, hf0⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp [hf0])
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr e]
  exact natCard_sigma_adj_eq_mulVec hM
    (natCard_sigma_adj_eq_mulVec hM (natCard_adj_eq_mulVec_ones hM)) u

private lemma pinnedHomCount_pathGraph_four_one_of_levelMatrix {W : Type*} [Finite W]
    {H : Digraph W} (hH : H.IsSymmetric) {lvl : W → Fin 4} {M : Matrix (Fin 4) (Fin 4) ℕ}
    (hM : ∀ a j, Nat.card {w : W // H.Adj a w ∧ lvl w = j} = M (lvl a) j) (u : W) :
    pinnedHomCount (SimpleGraph.pathGraph 4) 1 H u =
      ((M *ᵥ ![1, 1, 1, 1]) (lvl u)) * ((M *ᵥ (M *ᵥ ![1, 1, 1, 1])) (lvl u)) := by
  rw [pinnedHomCount_def]
  have e : {f : Fin 4 → W //
      PaperLib.SimpleGraph.IsRelHom (SimpleGraph.pathGraph 4) H.Adj f ∧ f 1 = u} ≃
      {w₀ : W // H.Adj u w₀} × (Σ w₂ : {w : W // H.Adj u w}, {w₃ : W // H.Adj w₂.1 w₃}) :=
    { toFun := fun ⟨f, hf, hf1⟩ ↦
        let ⟨h01, h12, h23⟩ := (pathGraph_four_isRelHom_iff hH f).mp hf
        (⟨f 0, hH (hf1 ▸ h01)⟩, ⟨⟨f 2, hf1 ▸ h12⟩, ⟨f 3, h23⟩⟩)
      invFun := fun ⟨w₀, w₂, w₃⟩ ↦
        ⟨![w₀.1, u, w₂.1, w₃.1],
          (pathGraph_four_isRelHom_iff hH _).mpr ⟨hH w₀.2, w₂.2, w₃.2⟩, rfl⟩
      left_inv := fun ⟨f, _, hf1⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp [hf1])
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, natCard_adj_eq_mulVec_ones hM u,
    natCard_sigma_adj_eq_mulVec hM (natCard_adj_eq_mulVec_ones hM) u]

private lemma isSymmetric_Txyz_toDigraph (x y z : ℕ) : (Txyz x y z).toDigraph.IsSymmetric :=
  fun u v huv ↦ ((Txyz x y z).toDigraph_adj v u).mpr (((Txyz x y z).toDigraph_adj u v).mp huv).symm

private lemma natCard_adj_Txyz_toDigraph_eq (x y z : ℕ) (a : TxyzVertex x y z) (j : Fin 4) :
    Nat.card {w : TxyzVertex x y z // (Txyz x y z).toDigraph.Adj a w ∧ txyzDepth w = j} =
      txyzMatrix x y z (txyzDepth a) j := by
  simp only [SimpleGraph.toDigraph_adj]; exact natCard_adj_Txyz_txyzDepth_eq x y z a j

/-- Exact count of $P_4$-homomorphisms into `(Txyz x y z).toDigraph` sending leaf `0` to `u`
(for all `x, y, z : ℕ`). -/
theorem pinnedHomCount_pathGraph_four_zero_Txyz (x y z : ℕ) (u : TxyzVertex x y z) :
    pinnedHomCount (SimpleGraph.pathGraph 4) 0 (Txyz x y z).toDigraph u =
      txyzLeafSeed x y z (txyzDepth u) := by
  rw [pinnedHomCount_pathGraph_four_zero_of_levelMatrix (isSymmetric_Txyz_toDigraph x y z)
    (natCard_adj_Txyz_toDigraph_eq x y z)]
  generalize txyzDepth u = i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Exact count of $P_4$-homomorphisms into `(Txyz x y z).toDigraph` sending interior vertex `1`
to `u` (for all `x, y, z : ℕ`). -/
theorem pinnedHomCount_pathGraph_four_one_Txyz (x y z : ℕ) (u : TxyzVertex x y z) :
    pinnedHomCount (SimpleGraph.pathGraph 4) 1 (Txyz x y z).toDigraph u =
      txyzNonleafSeed x y z (txyzDepth u) := by
  rw [pinnedHomCount_pathGraph_four_one_of_levelMatrix (isSymmetric_Txyz_toDigraph x y z)
    (natCard_adj_Txyz_toDigraph_eq x y z)]
  generalize txyzDepth u = i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Exact count of $P_4$-homomorphisms into `TxyzHat x y z` sending leaf `0` to `u` (for all
`x, y, z : ℕ`). -/
theorem pinnedHomCount_pathGraph_four_zero_TxyzHat (x y z : ℕ) (u : TxyzVertex x y z) :
    pinnedHomCount (SimpleGraph.pathGraph 4) 0 (TxyzHat x y z) u =
      txyzHatLeafSeed x y z (txyzDepth u) := by
  rw [pinnedHomCount_pathGraph_four_zero_of_levelMatrix (isSymmetric_TxyzHat x y z)
    (natCard_adj_TxyzHat_txyzDepth_eq x y z)]
  generalize txyzDepth u = i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Exact count of $P_4$-homomorphisms into `TxyzHat x y z` sending interior vertex `1` to `u`
(for all `x, y, z : ℕ`). -/
theorem pinnedHomCount_pathGraph_four_one_TxyzHat (x y z : ℕ) (u : TxyzVertex x y z) :
    pinnedHomCount (SimpleGraph.pathGraph 4) 1 (TxyzHat x y z) u =
      txyzHatNonleafSeed x y z (txyzDepth u) := by
  rw [pinnedHomCount_pathGraph_four_one_of_levelMatrix (isSymmetric_TxyzHat x y z)
    (natCard_adj_TxyzHat_txyzDepth_eq x y z)]
  generalize txyzDepth u = i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

end SeedVectors

end Papers.arxiv_2510_18770
