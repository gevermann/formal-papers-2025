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

public import Papers.arxiv_2510_18770.AutomorphicSimilarity
public import Papers.arxiv_2510_18770.TxyzOrbits

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Tree.Basic
import Mathlib.Tactic.FinCases

/-!
# Explicit Leontovich Witness at $n = 7$, Recursive Tree Vectors, and 78-Vertex Bounds

This module formalizes the explicit enumeration and tree extremality results for $T(x, y, z)$ from
`arXiv:2510.18770v1`:

* `Papers.arxiv_2510_18770.txyzOrbitEquiv`,
  `Papers.arxiv_2510_18770.homCount_pathGraph_add_four_Txyz`,
  `Papers.arxiv_2510_18770.homCount_enGraph_add_four_Txyz`: identification of the automorphic
  orbits of $T(x, y, z)$ with `Fin 4` and matrix-power formulas for $\mathrm{hom}(P_{n + 4}, H)$
  and $\mathrm{hom}(E_{n + 4}, H)$ when $H = T(x, y, z)$.
* `Papers.arxiv_2510_18770.natCard_txyzVertex_18_3_32`,
  `Papers.arxiv_2510_18770.homCount_pathGraph_seven_Txyz_18_3_32`,
  `Papers.arxiv_2510_18770.homCount_enGraph_seven_Txyz_18_3_32`,
  `Papers.arxiv_2510_18770.homCount_enGraph_lt_pathGraph_seven_Txyz_18_3_32`,
  `Papers.arxiv_2510_18770.isLeontovichAt_Txyz_18_3_32_seven`: explicit proof that the
  1801-vertex tree $T(18, 3, 32)$ is Leontovich at $n = 7$.
* `Papers.arxiv_2510_18770.txyzChildStep`, `Papers.arxiv_2510_18770.txyzPinnedVec`,
  `Papers.arxiv_2510_18770.txyzPinnedVec_eq_txyzChildStep`,
  `Papers.arxiv_2510_18770.txyzPinnedVec_eq_prod_neighbors`: recursive calculation of pinned
  $T(x, y, z)$-homomorphism vectors of trees across branch components.
* `Papers.arxiv_2510_18770.homCount_enGraph_seven_le_of_isTree_Txyz_18_3_32`,
  `Papers.arxiv_2510_18770.not_isLeontovichAt_Txyz_7_1_9_seven`,
  `Papers.arxiv_2510_18770.natCard_txyzVertex_7_1_9`,
  `Papers.arxiv_2510_18770.isLeontovichAt_Txyz_7_1_9_thirteen`,
  `Papers.arxiv_2510_18770.exists_isLeontovichAt_Txyz_7_1_9`: $E_7$ minimizes
  $T(18, 3, 32)$-colorings among all 7-vertex trees, whereas the 78-vertex target $T(7, 1, 9)$ is
  not Leontovich at $n = 7$ (minimized by $P_7$ with $106302$ homomorphisms) and is Leontovich at
  $n = 13$ ($161161476 < 161209734$).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_18770

open SimpleGraph
open scoped Matrix

/-! ### Orbit Equivalence Bridge and Matrix-Power Path-Family Formulas for $T(x, y, z)$ -/

section TxyzOrbitBridge

private lemma isSymmetric_Txyz_digraph (x y z : ℕ) : (Txyz x y z).toDigraph.IsSymmetric :=
  fun u v huv ↦ ((Txyz x y z).toDigraph_adj v u).mpr (((Txyz x y z).toDigraph_adj u v).mp huv).symm

/-- Equivalence identifying the automorphic similarity classes of `(Txyz x y z).toDigraph` with
`Fin 4` via `txyzDepth` when `2 ≤ x`, `1 ≤ y`, and `1 ≤ z`. -/
noncomputable def txyzOrbitEquiv {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    AutomorphicOrbit (Txyz x y z).toDigraph ≃ Fin 4 :=
  automorphicOrbitEquiv (Txyz x y z).toDigraph txyzDepth (surjective_txyzDepth (by omega) hy hz)
    fun _ _ ↦ automorphicallySimilar_iff.trans (exists_iso_Txyz_iff_txyzDepth_eq hx hy hz)

/-- Evaluation of `txyzOrbitEquiv` on `orbitProj`. -/
@[simp] theorem txyzOrbitEquiv_orbitProj {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (w : TxyzVertex x y z) :
    txyzOrbitEquiv hx hy hz (orbitProj (Txyz x y z).toDigraph w) = txyzDepth w := by
  simp [txyzOrbitEquiv]

/-- Evaluation of `(txyzOrbitEquiv hx hy hz).symm` via `txyzRep`. -/
theorem txyzOrbitEquiv_symm_apply {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (i : Fin 4) :
    (txyzOrbitEquiv hx hy hz).symm i =
      orbitProj (Txyz x y z).toDigraph (txyzRep (Nat.one_le_of_lt hx) hy hz i) := by
  apply (txyzOrbitEquiv hx hy hz).injective; simp

/-- Transporting `orbitSizeVec` of `(Txyz x y z).toDigraph` along `txyzOrbitEquiv` yields
`txyzSizeVec x y z`. -/
theorem orbitSizeVec_comp_txyzOrbitEquiv_symm {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    orbitSizeVec (Txyz x y z).toDigraph ∘ (txyzOrbitEquiv hx hy hz).symm = txyzSizeVec x y z := by
  funext i; rw [Function.comp_apply, orbitSizeVec_apply, ← natCard_txyzDepth_eq x y z i]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
  rw [(txyzOrbitEquiv hx hy hz).eq_symm_apply, txyzOrbitEquiv_orbitProj]

/-- Reindexing `automorphicMatrix (Txyz x y z).toDigraph` along `txyzOrbitEquiv` yields
`txyzMatrix x y z`. -/
theorem reindex_txyzOrbitEquiv_automorphicMatrix {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) :
    Matrix.reindex (txyzOrbitEquiv hx hy hz) (txyzOrbitEquiv hx hy hz)
      (automorphicMatrix (Txyz x y z).toDigraph) = txyzMatrix x y z := by
  ext i j
  let r := txyzRep (Nat.one_le_of_lt hx) hy hz i
  have hr : txyzDepth r = i := txyzDepth_txyzRep (Nat.one_le_of_lt hx) hy hz i
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, txyzOrbitEquiv_symm_apply hx hy hz i,
    automorphicMatrix_orbitProj]
  conv_rhs => rw [← hr, ← natCard_adj_Txyz_txyzDepth_eq x y z r j]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun w ↦
    and_congr ((Txyz x y z).toDigraph_adj r w) ?_)
  rw [(txyzOrbitEquiv hx hy hz).eq_symm_apply, txyzOrbitEquiv_orbitProj]

/-- Transporting `orbitPinnedVec (pathGraph 4) 0` along `txyzOrbitEquiv` yields `txyzLeafSeed`. -/
theorem orbitPinnedVec_pathGraph_four_zero_Txyz {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) :
    orbitPinnedVec (SimpleGraph.pathGraph 4) 0 (Txyz x y z).toDigraph ∘
        (txyzOrbitEquiv hx hy hz).symm = txyzLeafSeed x y z := by
  funext i; rw [Function.comp_apply, txyzOrbitEquiv_symm_apply, orbitPinnedVec_orbitProj,
    pinnedHomCount_pathGraph_four_zero_Txyz, txyzDepth_txyzRep]

/-- Transporting `orbitPinnedVec (pathGraph 4) 1` along `txyzOrbitEquiv` yields
`txyzNonleafSeed`. -/
theorem orbitPinnedVec_pathGraph_four_one_Txyz {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) :
    orbitPinnedVec (SimpleGraph.pathGraph 4) 1 (Txyz x y z).toDigraph ∘
        (txyzOrbitEquiv hx hy hz).symm = txyzNonleafSeed x y z := by
  funext i; rw [Function.comp_apply, txyzOrbitEquiv_symm_apply, orbitPinnedVec_orbitProj,
    pinnedHomCount_pathGraph_four_one_Txyz, txyzDepth_txyzRep]

/-- Explicit action of `txyzMatrix x y z` on any 4-vector `w : Fin 4 → ℕ`. -/
theorem txyzMatrix_mulVec (x y z : ℕ) (w : Fin 4 → ℕ) :
    txyzMatrix x y z *ᵥ w = ![x * w 1, w 0 + y * w 2, w 1 + z * w 3, w 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Matrix-power formula for `homCount (pathGraph (n + 4)) (Txyz x y z).toDigraph`. -/
theorem homCount_pathGraph_add_four_Txyz {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (n : ℕ) :
    homCount (SimpleGraph.pathGraph (n + 4)) (Txyz x y z).toDigraph =
      txyzSizeVec x y z ⬝ᵥ ((txyzMatrix x y z ^ n) *ᵥ txyzLeafSeed x y z) := by
  have : Finite (TxyzVertex x y z) := finite_txyzVertex x y z
  rw [← homCount_congr_left (pathAppendPathFourLeafIso n),
    homCount_pathAppend_eq_of_orbitEquiv (SimpleGraph.pathGraph 4) 0
      (isSymmetric_Txyz_digraph x y z) (txyzOrbitEquiv hx hy hz) n,
    orbitSizeVec_comp_txyzOrbitEquiv_symm hx hy hz,
    reindex_txyzOrbitEquiv_automorphicMatrix hx hy hz,
    orbitPinnedVec_pathGraph_four_zero_Txyz hx hy hz]

/-- Matrix-power formula for `homCount (enGraph (n + 4)) (Txyz x y z).toDigraph`. -/
theorem homCount_enGraph_add_four_Txyz {x y z : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (n : ℕ) :
    homCount (enGraph (n + 4)) (Txyz x y z).toDigraph =
      txyzSizeVec x y z ⬝ᵥ ((txyzMatrix x y z ^ n) *ᵥ txyzNonleafSeed x y z) := by
  have : Finite (TxyzVertex x y z) := finite_txyzVertex x y z
  rw [← homCount_congr_left (pathAppendPathFourNonleafIso n),
    homCount_pathAppend_eq_of_orbitEquiv (SimpleGraph.pathGraph 4) 1
      (isSymmetric_Txyz_digraph x y z) (txyzOrbitEquiv hx hy hz) n,
    orbitSizeVec_comp_txyzOrbitEquiv_symm hx hy hz,
    reindex_txyzOrbitEquiv_automorphicMatrix hx hy hz,
    orbitPinnedVec_pathGraph_four_one_Txyz hx hy hz]

end TxyzOrbitBridge

/-! ### Explicit Leontovich Target $T(18, 3, 32)$ at $n = 7$ -/

section ExplicitExampleSeven

private lemma matrix_pow_succ_mulVec {R : Type*} [Semiring R] (M : Matrix (Fin 4) (Fin 4) R)
    (n : ℕ) (v : Fin 4 → R) : (M ^ (n + 1)) *ᵥ v = M *ᵥ ((M ^ n) *ᵥ v) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

/-- The tree $T(18, 3, 32)$ has exactly `1801` vertices. -/
theorem natCard_txyzVertex_18_3_32 : Nat.card (TxyzVertex 18 3 32) = 1801 := by
  rw [natCard_txyzVertex]

/-- Exact homomorphism count $\mathrm{hom}(P_7, T(18, 3, 32)) = 81558090$. -/
theorem homCount_pathGraph_seven_Txyz_18_3_32 :
    homCount (SimpleGraph.pathGraph 7) (Txyz 18 3 32).toDigraph = 81558090 := by
  change homCount (SimpleGraph.pathGraph (3 + 4)) (Txyz 18 3 32).toDigraph = 81558090
  rw [homCount_pathGraph_add_four_Txyz (by decide) (by decide) (by decide) 3]
  simp [matrix_pow_succ_mulVec, txyzMatrix_mulVec, txyzLeafSeed_def, dotProduct, Fin.sum_univ_four]

/-- Exact homomorphism count $\mathrm{hom}(E_7, T(18, 3, 32)) = 81548856$. -/
theorem homCount_enGraph_seven_Txyz_18_3_32 :
    homCount (enGraph 7) (Txyz 18 3 32).toDigraph = 81548856 := by
  change homCount (enGraph (3 + 4)) (Txyz 18 3 32).toDigraph = 81548856
  rw [homCount_enGraph_add_four_Txyz (by decide) (by decide) (by decide) 3]
  simp [matrix_pow_succ_mulVec, txyzMatrix_mulVec, txyzNonleafSeed_def, dotProduct,
    Fin.sum_univ_four]

/-- Strict inequality $\mathrm{hom}(E_7, T(18, 3, 32)) < \mathrm{hom}(P_7, T(18, 3, 32))$. -/
theorem homCount_enGraph_lt_pathGraph_seven_Txyz_18_3_32 :
    homCount (enGraph 7) (Txyz 18 3 32).toDigraph <
      homCount (SimpleGraph.pathGraph 7) (Txyz 18 3 32).toDigraph := by
  rw [homCount_enGraph_seven_Txyz_18_3_32, homCount_pathGraph_seven_Txyz_18_3_32]; decide

/-- The target graph $T(18, 3, 32)$ is Leontovich at $n = 7$. -/
theorem isLeontovichAt_Txyz_18_3_32_seven : IsLeontovichAt (Txyz 18 3 32).toDigraph 7 :=
  isLeontovichAt_iff.mpr
    ⟨enGraph 7, isTree_enGraph (by decide), homCount_enGraph_lt_pathGraph_seven_Txyz_18_3_32⟩

end ExplicitExampleSeven

/-! ### Recursive Tree Homomorphism Vector Formula -/

section RecursiveTreeFormula

/-- Recursive child-subtree update operator on 4-entry depth-indexed homomorphism vectors into
$T(x, y, z)$. -/
def txyzChildStep (x y z : ℕ) (parentVec childVec : Fin 4 → ℕ) : Fin 4 → ℕ :=
  ![parentVec 0 * (x * childVec 1), parentVec 1 * (childVec 0 + y * childVec 2),
    parentVec 2 * (childVec 1 + z * childVec 3), parentVec 3 * childVec 2]
/-- Definitional unfolding of `txyzChildStep`. -/
theorem txyzChildStep_def (x y z : ℕ) (parentVec childVec : Fin 4 → ℕ) :
    txyzChildStep x y z parentVec childVec =
      ![parentVec 0 * (x * childVec 1), parentVec 1 * (childVec 0 + y * childVec 2),
        parentVec 2 * (childVec 1 + z * childVec 3), parentVec 3 * childVec 2] := by rfl
/-- Entrywise evaluation of `txyzChildStep`. -/
@[simp] theorem txyzChildStep_apply (x y z : ℕ) (parentVec childVec : Fin 4 → ℕ) (i : Fin 4) :
    txyzChildStep x y z parentVec childVec i =
      ![parentVec 0 * (x * childVec 1), parentVec 1 * (childVec 0 + y * childVec 2),
        parentVec 2 * (childVec 1 + z * childVec 3), parentVec 3 * childVec 2] i := by rfl

/-- Depth-indexed pinned homomorphism vector $\mathbf{h}(G, v)$ into `(Txyz x y z).toDigraph` when
`1 ≤ x`, `1 ≤ y`, and `1 ≤ z`. -/
noncomputable def txyzPinnedVec {U : Type*} {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (G : SimpleGraph U) (v : U) : Fin 4 → ℕ :=
  fun i ↦ pinnedHomCount G v (Txyz x y z).toDigraph (txyzRep hx hy hz i)
/-- Definitional unfolding of `txyzPinnedVec`. -/
theorem txyzPinnedVec_def {U : Type*} {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (G : SimpleGraph U) (v : U) :
    txyzPinnedVec hx hy hz G v =
      fun i ↦ pinnedHomCount G v (Txyz x y z).toDigraph (txyzRep hx hy hz i) := by rfl
/-- Entrywise evaluation of `txyzPinnedVec`. -/
@[simp] theorem txyzPinnedVec_apply {U : Type*} {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (G : SimpleGraph U) (v : U) (i : Fin 4) :
    txyzPinnedVec hx hy hz G v i =
      pinnedHomCount G v (Txyz x y z).toDigraph (txyzRep hx hy hz i) := by rfl

/-- For every target vertex `w`, `pinnedHomCount G v (Txyz x y z).toDigraph w` depends only on
`txyzDepth w` via `txyzPinnedVec`. -/
theorem pinnedHomCount_Txyz_eq_txyzPinnedVec {U : Type*} {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (G : SimpleGraph U) (v : U) (w : TxyzVertex x y z) :
    pinnedHomCount G v (Txyz x y z).toDigraph w = txyzPinnedVec hx hy hz G v (txyzDepth w) := by
  obtain ⟨φ, hφ, _⟩ := exists_iso_Txyz_of_txyzDepth_eq
    (txyzDepth_txyzRep hx hy hz (txyzDepth w)).symm
  rw [txyzPinnedVec_apply, ← hφ]; exact pinnedHomCount_congr_right v φ w

/-- Source graph isomorphisms preserve `txyzPinnedVec` when transporting the pinned vertex. -/
theorem txyzPinnedVec_congr_left {U₁ U₂ : Type*} {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂} (e : G₁ ≃g G₂) (v : U₁) :
    txyzPinnedVec hx hy hz G₁ v = txyzPinnedVec hx hy hz G₂ (e v) :=
  funext fun i ↦ pinnedHomCount_congr_left e v (txyzRep hx hy hz i)

/-- Total homomorphism count into `(Txyz x y z).toDigraph` as the dot product of `txyzSizeVec` and
`txyzPinnedVec`. -/
theorem homCount_Txyz_eq_dotProduct_txyzPinnedVec {U : Type*} [Finite U] {x y z : ℕ} (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hz : 1 ≤ z) (G : SimpleGraph U) (v : U) :
    homCount G (Txyz x y z).toDigraph = txyzSizeVec x y z ⬝ᵥ txyzPinnedVec hx hy hz G v := by
  classical
  rw [homCount_eq_sum_pinnedHomCount G v (Txyz x y z).toDigraph,
    ← Finset.sum_fiberwise_of_maps_to (g := txyzDepth) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∀ w ∈ Finset.univ.filter (fun w : TxyzVertex x y z ↦ txyzDepth w = i),
      pinnedHomCount G v (Txyz x y z).toDigraph w = txyzPinnedVec hx hy hz G v i := fun w hw ↦ by
    rw [pinnedHomCount_Txyz_eq_txyzPinnedVec hx hy hz G v w, (Finset.mem_filter.mp hw).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, natCard_txyzDepth_eq]

/-- On a 1-vertex graph (`Subsingleton U`), `txyzPinnedVec` equals `![1, 1, 1, 1]`. -/
theorem txyzPinnedVec_of_subsingleton {U : Type*} [Subsingleton U] {x y z : ℕ} (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hz : 1 ≤ z) (G : SimpleGraph U) (v : U) :
    txyzPinnedVec hx hy hz G v = ![1, 1, 1, 1] := by
  funext i; rw [txyzPinnedVec_apply, pinnedHomCount_def]
  have e : {f : U → TxyzVertex x y z //
        PaperLib.SimpleGraph.IsRelHom G (Txyz x y z).toDigraph.Adj f ∧
          f v = txyzRep hx hy hz i} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨fun _ ↦ txyzRep hx hy hz i,
        ⟨fun a b hab ↦ False.elim (G.ne_of_adj hab (Subsingleton.elim a b)), rfl⟩⟩
      left_inv := fun ⟨f, _, hfv⟩ ↦
        Subtype.ext (funext fun u ↦ ((congrArg f (Subsingleton.elim u v)).trans hfv).symm)
      right_inv := fun ⟨⟩ ↦ rfl }
  rw [Nat.card_congr e]; fin_cases i <;> simp

private lemma isChild_root_iff_adj {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) {v u : U} :
    hT.IsChild v v u ↔ T.Adj v u := by
  rw [hT.isChild_iff_adj_and_dist_eq, SimpleGraph.dist_self, zero_add]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, T.dist_eq_one_iff_adj.mpr h⟩⟩

private lemma notMem_sector_self_of_adj {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {v u : U} (hvu : T.Adj v u) : v ∈ (hT.sector v u)ᶜ :=
  hT.notMem_sector_of_isChild ((isChild_root_iff_adj hT).mpr hvu)

private lemma adj_between_compl_sector_iff {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {v u x y : U} (hvu : T.Adj v u) (hx : x ∉ hT.sector v u) (hy : y ∈ hT.sector v u) :
    T.Adj x y ↔ x = v ∧ y = u := by
  refine ⟨fun hxy ↦ ?_, fun ⟨rfl, rfl⟩ ↦ hvu⟩
  have hcu : hT.IsChild v v u := (isChild_root_iff_adj hT).mpr hvu
  rcases (hT.adj_iff_isChild_or_isChild (o := v)).mp hxy with hxy_c | hyx_c
  · rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxy_c.ne_root).mp
        (hT.mem_sector_iff.mp hy) with rfl | hup
    · exact ⟨hxy_c.unique_parent hcu, rfl⟩
    · rw [hT.isAncestor_treeParent_of_isChild hxy_c] at hup
      exact False.elim (hx (hT.mem_sector_iff.mpr hup))
  · exact False.elim (hx (hT.mem_sector_iff.mpr
      (hT.isAncestor_trans (hT.mem_sector_iff.mp hy) hyx_c.isAncestor)))

private def walkInduce {U : Type*} {G : SimpleGraph U} {A : Set U} :
    ∀ {a b : U} (p : G.Walk a b) (ha : a ∈ A) (hb : b ∈ A),
      (∀ z ∈ p.support, z ∈ A) → (G.induce A).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hxy q, ha, hb, hp =>
    Walk.cons (G := G.induce A)
      (u := ⟨_, ha⟩) (v := ⟨_, hp _ (List.mem_cons_of_mem _ q.start_mem_support)⟩) hxy
      (walkInduce q (hp _ (List.mem_cons_of_mem _ q.start_mem_support)) hb
        fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

private lemma map_val_support_walkInduce {U : Type*} {G : SimpleGraph U} {A : Set U} {a b : U}
    (p : G.Walk a b) (ha : a ∈ A) (hb : b ∈ A) (hp : ∀ z ∈ p.support, z ∈ A) :
    (walkInduce p ha hb hp).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) (ih _ _ _)

private lemma isTree_induce_compl_sector {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {v u : U} (hvu : T.Adj v u) : (T.induce (hT.sector v u)ᶜ).IsTree := by
  have hv := notMem_sector_self_of_adj hT hvu
  have : Nonempty ↥((hT.sector v u)ᶜ) := ⟨⟨v, hv⟩⟩
  refine ⟨Connected.mk fun x y ↦ ?_, hT.isAcyclic.induce _⟩
  have hreach : ∀ q : ↥((hT.sector v u)ᶜ),
      (T.induce (hT.sector v u)ᶜ).Reachable ⟨v, hv⟩ q := fun q ↦
    ⟨walkInduce (hT.uniquePath v q.1) hv q.2 fun z hz hzs ↦
      q.2 (hT.mem_sector_iff.mpr (hT.isAncestor_trans
        (hT.mem_sector_iff.mp hzs) ((hT.isAncestor_def v z q.1).mpr hz)))⟩
  exact (hreach x).symm.trans (hreach y)

private lemma isTree_induce_sector {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (v u : U) :
    (T.induce (hT.sector v u)).IsTree := by
  have hu : u ∈ hT.sector v u := hT.self_mem_sector v u
  have : Nonempty ↥(hT.sector v u) := ⟨⟨u, hu⟩⟩
  refine ⟨Connected.mk fun x y ↦ ?_, hT.isAcyclic.induce _⟩
  have hreach : ∀ q : ↥(hT.sector v u),
      (T.induce (hT.sector v u)).Reachable ⟨u, hu⟩ q := fun q ↦ by
    refine ⟨walkInduce (hT.uniquePath u q.1) hu q.2 fun z hz ↦ ?_⟩
    have huq : hT.IsAncestor v u q.1 := hT.mem_sector_iff.mp q.2
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp huq
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp ((hT.isAncestor_def u z q.1).mpr hz)
    have hmem_vq : z ∈ (hT.uniquePath v q.1).support := by
      rw [← hT.uniquePath_append_of_mem_support ((hT.isAncestor_def v u q.1).mp huq)]
      exact Walk.support_subset_support_append_right _ _ hz
    have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp ((hT.isAncestor_def v z q.1).mpr hmem_vq)
    exact hT.mem_sector_iff.mpr (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega))
  exact (hreach x).symm.trans (hreach y)

private lemma pinnedHomCount_eq_mul_of_adj_tree {U W : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {v u : U} (hvu : T.Adj v u) {H : Digraph W} (hH : H.IsSymmetric) (w : W) :
    pinnedHomCount T v H w =
      pinnedHomCount (T.induce (hT.sector v u)ᶜ) ⟨v, notMem_sector_self_of_adj hT hvu⟩ H w *
      Nat.card {f₂ : ↥(hT.sector v u) → W //
        PaperLib.SimpleGraph.IsRelHom (T.induce (hT.sector v u)) H.Adj f₂ ∧
          H.Adj w (f₂ ⟨u, hT.self_mem_sector v u⟩)} := by
  classical
  let S : Set U := hT.sector v u
  let hv : v ∈ Sᶜ := notMem_sector_self_of_adj hT hvu
  rw [pinnedHomCount_def, pinnedHomCount_def, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨f, hf, hfv⟩ ↦
        (⟨fun x ↦ f x.1, fun _ _ h ↦ hf h, hfv⟩, ⟨fun y ↦ f y.1, fun _ _ h ↦ hf h, hfv ▸ hf hvu⟩)
      invFun := fun ⟨⟨f₁, hf₁, hfv⟩, ⟨f₂, hf₂, hwu⟩⟩ ↦
        ⟨fun x ↦ if hx : x ∈ S then f₂ ⟨x, hx⟩ else f₁ ⟨x, hx⟩, ⟨fun a b hab ↦ by
          by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
          · simp only [ha, hb, ↓reduceDIte]; exact hf₂ hab
          · obtain ⟨rfl, rfl⟩ := (adj_between_compl_sector_iff hT hvu hb ha).mp hab.symm
            simp only [ha, hb, ↓reduceDIte]; exact hfv.symm ▸ hH hwu
          · obtain ⟨rfl, rfl⟩ := (adj_between_compl_sector_iff hT hvu ha hb).mp hab
            simp only [ha, hb, ↓reduceDIte]; exact hfv.symm ▸ hwu
          · simp only [ha, hb, ↓reduceDIte]; exact hf₁ hab, by
          have hvnot : v ∉ S := hv; simp [hvnot, hfv]⟩⟩
      left_inv := fun ⟨f, _, _⟩ ↦ Subtype.ext (funext fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
      right_inv := fun ⟨⟨f₁, _, _⟩, ⟨f₂, _, _⟩⟩ ↦
        Prod.ext (Subtype.ext (funext fun x ↦ by have hx : x.1 ∉ S := x.2; simp [hx]))
          (Subtype.ext (funext fun y ↦ by simp)) }

/-- Single-branch recursive identity for `txyzPinnedVec` along an edge `T.Adj v u` of a finite
tree `T`. -/
theorem txyzPinnedVec_eq_txyzChildStep {U : Type*} [Finite U] {T : SimpleGraph U} (hT : T.IsTree)
    {v u : U} (hvu : T.Adj v u) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    txyzPinnedVec hx hy hz T v =
      txyzChildStep x y z
        (txyzPinnedVec hx hy hz (T.induce (hT.sector v u)ᶜ)
          ⟨v, fun hv ↦ hvu.ne (hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp hv)).symm⟩)
        (txyzPinnedVec hx hy hz (T.induce (hT.sector v u)) ⟨u, hT.self_mem_sector v u⟩) := by
  classical
  have := Fintype.ofFinite U
  let H := (Txyz x y z).toDigraph; let S : Set U := hT.sector v u
  let hu : u ∈ S := hT.self_mem_sector v u
  let cVec := txyzPinnedVec hx hy hz (T.induce S) ⟨u, hu⟩
  funext i; rw [txyzPinnedVec_apply,
    pinnedHomCount_eq_mul_of_adj_tree hT hvu (isSymmetric_Txyz_digraph x y z)]
  set r := txyzRep hx hy hz i
  have hsigma : Nat.card {f₂ : ↥S → TxyzVertex x y z //
        PaperLib.SimpleGraph.IsRelHom (T.induce S) H.Adj f₂ ∧ H.Adj r (f₂ ⟨u, hu⟩)} =
      (txyzMatrix x y z *ᵥ cVec) i := by
    have e : {f₂ : ↥S → TxyzVertex x y z //
          PaperLib.SimpleGraph.IsRelHom (T.induce S) H.Adj f₂ ∧ H.Adj r (f₂ ⟨u, hu⟩)} ≃
        Σ j : Fin 4, Σ w' : {w' : TxyzVertex x y z // (Txyz x y z).Adj r w' ∧ txyzDepth w' = j},
          {f₂ : ↥S → TxyzVertex x y z //
            PaperLib.SimpleGraph.IsRelHom (T.induce S) H.Adj f₂ ∧ f₂ ⟨u, hu⟩ = w'.1} :=
      { toFun := fun ⟨f₂, hf₂, hrf⟩ ↦
          ⟨txyzDepth (f₂ ⟨u, hu⟩), ⟨f₂ ⟨u, hu⟩, ((Txyz x y z).toDigraph_adj r _).mp hrf, rfl⟩,
           ⟨f₂, hf₂, rfl⟩⟩
        invFun := fun ⟨_, ⟨w', hw', _⟩, ⟨f₂, hf₂, hfu⟩⟩ ↦
          ⟨f₂, hf₂, hfu.symm ▸ ((Txyz x y z).toDigraph_adj r w').mpr hw'⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ ↦ by
          dsimp only at h1 h2; subst h2; subst h1; rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_sigma]
    have hconst : ∀ w' : {w' : TxyzVertex x y z // (Txyz x y z).Adj r w' ∧ txyzDepth w' = j},
        Fintype.card {f₂ : ↥S → TxyzVertex x y z //
          PaperLib.SimpleGraph.IsRelHom (T.induce S) H.Adj f₂ ∧
            f₂ ⟨u, hu⟩ = w'.1} = cVec j := fun w' ↦ by
      rw [← Nat.card_eq_fintype_card, ← pinnedHomCount_def,
        pinnedHomCount_Txyz_eq_txyzPinnedVec hx hy hz (T.induce S) ⟨u, hu⟩ w'.1, w'.2.2]
    rw [Finset.sum_congr rfl fun w' _ ↦ hconst w', Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, natCard_adj_Txyz_txyzDepth_eq, smul_eq_mul,
      txyzDepth_txyzRep hx hy hz i]
  rw [hsigma, txyzMatrix_mulVec]; fin_cases i <;> rfl

/-- Recursive product formula for `txyzPinnedVec` of a finite tree `T` at vertex `v` across all
neighbors `u ∈ T.neighborFinset v` and their branch components `T.induce (hT.sector v u)`. -/
theorem txyzPinnedVec_eq_prod_neighbors {U : Type*} [Fintype U] {T : SimpleGraph U}
    [DecidableRel T.Adj] (hT : T.IsTree) (v : U) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) :
    txyzPinnedVec hx hy hz T v =
      ![∏ u ∈ T.neighborFinset v,
          x * txyzPinnedVec hx hy hz (T.induce (hT.sector v u)) ⟨u, hT.self_mem_sector v u⟩ 1,
        ∏ u ∈ T.neighborFinset v,
          (txyzPinnedVec hx hy hz (T.induce (hT.sector v u)) ⟨u, hT.self_mem_sector v u⟩ 0 +
           y * txyzPinnedVec hx hy hz (T.induce (hT.sector v u)) ⟨u, hT.self_mem_sector v u⟩ 2),
        ∏ u ∈ T.neighborFinset v,
          (txyzPinnedVec hx hy hz (T.induce (hT.sector v u)) ⟨u, hT.self_mem_sector v u⟩ 1 +
           z * txyzPinnedVec hx hy hz (T.induce (hT.sector v u)) ⟨u, hT.self_mem_sector v u⟩ 3),
        ∏ u ∈ T.neighborFinset v,
          txyzPinnedVec hx hy hz (T.induce (hT.sector v u)) ⟨u, hT.self_mem_sector v u⟩ 2] := by
  induction hn : Fintype.card U using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    classical
    by_cases hempty : T.neighborFinset v = ∅
    · have : Subsingleton U := ⟨fun a b ↦ by
        have ha : ∀ q : U, q = v := fun q ↦ by
          by_contra hqv; cases hp : hT.uniquePath v q with
          | nil => exact hqv rfl
          | @cons _ w _ hvw _ =>
            exact Finset.notMem_empty w (hempty ▸ (T.mem_neighborFinset v w).mpr hvw)
        exact (ha a).trans (ha b).symm⟩
      rw [txyzPinnedVec_of_subsingleton hx hy hz T v, hempty]; simp
    · obtain ⟨u, hu_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hvu : T.Adj v u := (T.mem_neighborFinset v u).mp hu_mem
      let S : Set U := hT.sector v u
      let hv : v ∈ Sᶜ := fun hv ↦ hvu.ne (hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp hv)).symm
      let T' : SimpleGraph ↥(Sᶜ) := T.induce Sᶜ
      let hT' : T'.IsTree := isTree_induce_compl_sector hT hvu
      have hlt : Fintype.card ↥(Sᶜ) < n := by
        have hsum := Fintype.card_congr (Equiv.Set.sumCompl S); rw [Fintype.card_sum, hn] at hsum
        have hpos : 0 < Fintype.card ↥S := Fintype.card_pos_iff.mpr ⟨⟨u, hT.self_mem_sector v u⟩⟩
        omega
      rw [txyzPinnedVec_eq_txyzChildStep hT hvu hx hy hz,
        ih (Fintype.card ↥(Sᶜ)) hlt hT' ⟨v, hv⟩ rfl]
      have hsec_eq : ∀ u' ∈ T'.neighborFinset ⟨v, hv⟩, ∀ z : ↥(Sᶜ),
          z ∈ hT'.sector ⟨v, hv⟩ u' ↔ z.1 ∈ hT.sector v u'.1 := fun u' _ z ↦ by
        have hsupp : ∀ q ∈ (hT.uniquePath v z.1).support, q ∈ Sᶜ := fun q hq hqs ↦
          z.2 (hT.mem_sector_iff.mpr (hT.isAncestor_trans (hT.mem_sector_iff.mp hqs)
            ((hT.isAncestor_def v q z.1).mpr hq)))
        let w : T'.Walk ⟨v, hv⟩ z := walkInduce (hT.uniquePath v z.1) hv z.2 hsupp
        have hmap := map_val_support_walkInduce (hT.uniquePath v z.1) hv z.2 hsupp
        have hw_path : w.IsPath := by
          rw [Walk.isPath_def]; have hnodup := (hT.uniquePath_isPath v z.1).support_nodup
          rw [← hmap] at hnodup; exact List.Nodup.of_map _ hnodup
        rw [hT'.mem_sector_iff, hT'.isAncestor_def, ← hT'.uniquePath_eq_of_isPath hw_path,
          hT.mem_sector_iff, hT.isAncestor_def]
        refine ⟨fun hw ↦ hmap ▸ List.mem_map_of_mem hw, fun hu' ↦ ?_⟩
        obtain ⟨a, ha, ha_eq⟩ := List.mem_map.mp (hmap.symm ▸ hu'); exact Subtype.ext ha_eq ▸ ha
      have hiso_vec : ∀ u' (hu' : u' ∈ T'.neighborFinset ⟨v, hv⟩),
          txyzPinnedVec hx hy hz (T'.induce (hT'.sector ⟨v, hv⟩ u'))
            ⟨u', hT'.self_mem_sector ⟨v, hv⟩ u'⟩ =
          txyzPinnedVec hx hy hz (T.induce (hT.sector v u'.1))
            ⟨u'.1, hT.self_mem_sector v u'.1⟩ := fun u' hu' ↦ by
        have hdisj : Disjoint S (hT.sector v u'.1) :=
          hT.disjoint_sector_of_isChild_ne ((isChild_root_iff_adj hT).mpr hvu)
            ((isChild_root_iff_adj hT).mpr ((T'.mem_neighborFinset _ _).mp hu'))
            fun heq ↦ u'.2 (heq ▸ hT.self_mem_sector v u)
        let eIso : T'.induce (hT'.sector ⟨v, hv⟩ u') ≃g T.induce (hT.sector v u'.1) :=
          { toFun := fun q ↦ ⟨q.1.1, (hsec_eq u' hu' q.1).mp q.2⟩
            invFun := fun q ↦ ⟨⟨q.1, Disjoint.notMem_of_mem_right hdisj q.2⟩,
              (hsec_eq u' hu' _).mpr q.2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            map_rel_iff' := fun {_ _} ↦ Iff.rfl }
        exact txyzPinnedVec_congr_left hx hy hz eIso ⟨u', hT'.self_mem_sector ⟨v, hv⟩ u'⟩
      have hbij : ∀ F : U → ℕ, (∏ u' ∈ T'.neighborFinset ⟨v, hv⟩, F u'.1) =
          ∏ w ∈ (T.neighborFinset v).erase u, F w := fun F ↦
        Finset.prod_bij (fun u' _ ↦ u'.1)
          (fun u' hu' ↦ Finset.mem_erase.mpr ⟨fun heq ↦ u'.2 (heq ▸ hT.self_mem_sector v u),
             (T.mem_neighborFinset v u'.1).mpr ((T'.mem_neighborFinset _ _).mp hu')⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ by
            obtain ⟨hw_ne, hw_nb⟩ := Finset.mem_erase.mp hw
            exact ⟨⟨w, Disjoint.notMem_of_mem_right
              (hT.disjoint_sector_of_isChild_ne ((isChild_root_iff_adj hT).mpr hvu)
                ((isChild_root_iff_adj hT).mpr ((T.mem_neighborFinset v w).mp hw_nb)) hw_ne.symm)
              (hT.self_mem_sector v w)⟩,
              (T'.mem_neighborFinset _ _).mpr ((T.mem_neighborFinset v w).mp hw_nb), rfl⟩)
          (fun _ _ ↦ rfl)
      let hSub : U → (Fin 4 → ℕ) := fun w ↦
        txyzPinnedVec hx hy hz (T.induce (hT.sector v w)) ⟨w, hT.self_mem_sector v w⟩
      have hprod : ∀ g : (Fin 4 → ℕ) → ℕ,
          (∏ u' ∈ T'.neighborFinset ⟨v, hv⟩,
            g (txyzPinnedVec hx hy hz (T'.induce (hT'.sector ⟨v, hv⟩ u'))
              ⟨u', hT'.self_mem_sector ⟨v, hv⟩ u'⟩)) * g (hSub u) =
          ∏ w ∈ T.neighborFinset v, g (hSub w) := fun g ↦ by
        rw [Finset.prod_congr rfl fun u' hu' ↦ congrArg g (hiso_vec u' hu'),
          hbij (fun w ↦ g (hSub w)), mul_comm, Finset.mul_prod_erase (T.neighborFinset v)
            (fun w ↦ g (hSub w)) hu_mem]
      rw [txyzChildStep_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [hprod (fun c ↦ x * c 1), hprod (fun c ↦ c 0 + y * c 2),
        hprod (fun c ↦ c 1 + z * c 3), hprod (fun c ↦ c 2)]

end RecursiveTreeFormula

/-! ### 7-Vertex Tree Extremality and the 78-Vertex Target $T(7, 1, 9)$ -/

section SevenVertexExtremalityAndOrder78

private def vecToTuple (g : Fin 4 → ℕ) : ℕ × ℕ × ℕ × ℕ := (g 0, g 1, g 2, g 3)
private def tupleDot (x y z : ℕ) : (ℕ × ℕ × ℕ × ℕ) → ℕ
  | (t0, t1, t2, t3) =>
    Nat.add (Nat.add (Nat.add t0 (Nat.mul x t1)) (Nat.mul (Nat.mul x y) t2))
      (Nat.mul (Nat.mul (Nat.mul x y) z) t3)
private def stepTuple (x y z : ℕ) : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ
  | (p0, p1, p2, p3), (c0, c1, c2, c3) =>
    (Nat.mul p0 (Nat.mul x c1), Nat.mul p1 (Nat.add c0 (Nat.mul y c2)),
     Nat.mul p2 (Nat.add c1 (Nat.mul z c3)), Nat.mul p3 c2)
private lemma tupleDot_vecToTuple (x y z : ℕ) (g : Fin 4 → ℕ) :
    tupleDot x y z (vecToTuple g) = txyzSizeVec x y z ⬝ᵥ g := by
  simp [tupleDot, vecToTuple, dotProduct, Fin.sum_univ_four]
private lemma vecToTuple_txyzChildStep (x y z : ℕ) (p c : Fin 4 → ℕ) :
    vecToTuple (txyzChildStep x y z p c) = stepTuple x y z (vecToTuple p) (vecToTuple c) := rfl

private def evalBTree (x y z : ℕ) : BinaryTree Unit → ℕ × ℕ × ℕ × ℕ
  | .nil => (1, 1, 1, 1)
  | .node _ l r => stepTuple x y z (evalBTree x y z l) (evalBTree x y z r)

private def btreesFuel : ℕ → ℕ → List (BinaryTree Unit)
  | _, 0 => [.nil]
  | 0, _ + 1 => []
  | fuel + 1, m + 1 =>
    (List.range (m + 1)).flatMap fun k ↦
      (btreesFuel fuel k).flatMap fun l ↦ (btreesFuel fuel (m - k)).map fun r ↦ .node () l r

private lemma mem_btreesFuel : ∀ {fuel : ℕ} (b : BinaryTree Unit),
    b.numNodes ≤ fuel → b ∈ btreesFuel fuel b.numNodes
  | fuel, .nil, _ => by cases fuel <;> exact List.mem_singleton_self _
  | 0, .node _ _ _, h => absurd h (by simp)
  | fuel + 1, .node _ l r, h => by
    simp only [BinaryTree.numNodes] at h ⊢
    refine List.mem_flatMap.mpr ⟨l.numNodes, List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨l, mem_btreesFuel l (by omega), List.mem_map.mpr ⟨r, ?_, rfl⟩⟩⟩
    rw [show l.numNodes + r.numNodes - l.numNodes = r.numNodes by omega]
    exact mem_btreesFuel r (by omega)

private lemma exists_btree_evalBTree {U : Type*} [Fintype U] {x y z : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (m : ℕ) (T : SimpleGraph U) (hT : T.IsTree) (v : U)
    (hcard : Fintype.card U = m + 1) :
    ∃ b : BinaryTree Unit, b.numNodes = m ∧
      evalBTree x y z b = vecToTuple (txyzPinnedVec hx hy hz T v) := by
  induction m using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    rcases m with _ | m
    · have : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨.nil, rfl, by rw [txyzPinnedVec_of_subsingleton hx hy hz T v]; rfl⟩
    · classical
      obtain ⟨q, hqv⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
      obtain ⟨u, hvu⟩ : ∃ u : U, T.Adj v u := by
        cases hp : hT.uniquePath v q with
        | nil => exact False.elim (hqv rfl)
        | @cons _ u _ hvu _ => exact ⟨u, hvu⟩
      let S : Set U := hT.sector v u
      let hv : v ∈ Sᶜ := fun hv ↦ hvu.ne (hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp hv)).symm
      let hu : u ∈ S := hT.self_mem_sector v u
      have hsum := Fintype.card_congr (Equiv.Set.sumCompl S); rw [Fintype.card_sum, hcard] at hsum
      have hc1 : 1 ≤ Fintype.card ↥(Sᶜ) := Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
      have hc2 : 1 ≤ Fintype.card ↥S := Fintype.card_pos_iff.mpr ⟨⟨u, hu⟩⟩
      obtain ⟨b₁, hb₁, hev₁⟩ := ih (Fintype.card ↥(Sᶜ) - 1) (by omega) (T.induce Sᶜ)
        (isTree_induce_compl_sector hT hvu) ⟨v, hv⟩ (by omega)
      obtain ⟨b₂, hb₂, hev₂⟩ := ih (Fintype.card ↥S - 1) (by omega) (T.induce S)
        (isTree_induce_sector hT v u) ⟨u, hu⟩ (by omega)
      refine ⟨.node () b₁ b₂, by simp only [BinaryTree.numNodes, hb₁, hb₂]; omega, ?_⟩
      rw [evalBTree, hev₁, hev₂, txyzPinnedVec_eq_txyzChildStep hT hvu hx hy hz,
        vecToTuple_txyzChildStep]

private def checkSevenMin (x y z bound : ℕ) : Bool :=
  (List.range 6).all fun k ↦ (btreesFuel 5 k).all fun l ↦ (btreesFuel 5 (5 - k)).all fun r ↦
    Nat.ble bound (tupleDot x y z (evalBTree x y z (.node () l r)))

private lemma bound_le_of_checkSevenMin {U : Type*} [Fintype U] {x y z bound : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hcheck : checkSevenMin x y z bound = true)
    {T : SimpleGraph U} (hT : T.IsTree) (v : U) (hcard : Fintype.card U = 7) :
    bound ≤ txyzSizeVec x y z ⬝ᵥ txyzPinnedVec hx hy hz T v := by
  obtain ⟨b, hb, hev⟩ := exists_btree_evalBTree hx hy hz 6 T hT v hcard
  rw [← tupleDot_vecToTuple, ← hev]
  cases b with
  | nil => cases hb
  | node _ l r =>
    have hlr : l.numNodes + r.numNodes = 5 := Nat.succ.inj hb
    have hr : r ∈ btreesFuel 5 (5 - l.numNodes) := by
      rw [show 5 - l.numNodes = r.numNodes by omega]; exact mem_btreesFuel r (by omega)
    exact Nat.ble_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hcheck l.numNodes (List.mem_range.mpr (by omega)))
      l (mem_btreesFuel l (by omega))) r hr)

private lemma checkSevenMin_18_3_32 : checkSevenMin 18 3 32 81548856 = true := rfl
private lemma checkSevenMin_7_1_9 : checkSevenMin 7 1 9 106302 = true := rfl

/-- Among all 7-vertex trees, `enGraph 7` ($E_7$) minimizes the number of homomorphisms into
$T(18, 3, 32)$. -/
theorem homCount_enGraph_seven_le_of_isTree_Txyz_18_3_32 {T : SimpleGraph (Fin 7)} (hT : T.IsTree) :
    homCount (enGraph 7) (Txyz 18 3 32).toDigraph ≤ homCount T (Txyz 18 3 32).toDigraph := by
  rw [homCount_enGraph_seven_Txyz_18_3_32,
    homCount_Txyz_eq_dotProduct_txyzPinnedVec (by decide) (by decide) (by decide) T 0]
  exact bound_le_of_checkSevenMin (by decide) (by decide) (by decide) checkSevenMin_18_3_32 hT 0
    (Fintype.card_fin 7)

/-- Exact homomorphism count $\mathrm{hom}(P_7, T(7, 1, 9)) = 106302$. -/
theorem homCount_pathGraph_seven_Txyz_7_1_9 :
    homCount (SimpleGraph.pathGraph 7) (Txyz 7 1 9).toDigraph = 106302 := by
  change homCount (SimpleGraph.pathGraph (3 + 4)) (Txyz 7 1 9).toDigraph = 106302
  rw [homCount_pathGraph_add_four_Txyz (by decide) (by decide) (by decide) 3]
  simp [matrix_pow_succ_mulVec, txyzMatrix_mulVec, txyzLeafSeed_def, dotProduct, Fin.sum_univ_four]

/-- Among all 7-vertex trees, `SimpleGraph.pathGraph 7` ($P_7$) minimizes the number of
homomorphisms into $T(7, 1, 9)$. -/
theorem homCount_pathGraph_seven_le_of_isTree_Txyz_7_1_9 {T : SimpleGraph (Fin 7)} (hT : T.IsTree) :
    homCount (SimpleGraph.pathGraph 7) (Txyz 7 1 9).toDigraph ≤
      homCount T (Txyz 7 1 9).toDigraph := by
  rw [homCount_pathGraph_seven_Txyz_7_1_9,
    homCount_Txyz_eq_dotProduct_txyzPinnedVec (by decide) (by decide) (by decide) T 0]
  exact bound_le_of_checkSevenMin (by decide) (by decide) (by decide) checkSevenMin_7_1_9 hT 0
    (Fintype.card_fin 7)

/-- The 78-vertex target graph $T(7, 1, 9)$ is not Leontovich at $n = 7$. -/
theorem not_isLeontovichAt_Txyz_7_1_9_seven : ¬ IsLeontovichAt (Txyz 7 1 9).toDigraph 7 := by
  rw [isLeontovichAt_iff]; rintro ⟨T, hT, hlt⟩
  exact not_lt_of_ge (homCount_pathGraph_seven_le_of_isTree_Txyz_7_1_9 hT) hlt

/-- The tree $T(7, 1, 9)$ has exactly `78` vertices. -/
theorem natCard_txyzVertex_7_1_9 : Nat.card (TxyzVertex 7 1 9) = 78 := by rw [natCard_txyzVertex]

/-- Exact homomorphism count $\mathrm{hom}(P_{13}, T(7, 1, 9)) = 161209734$. -/
theorem homCount_pathGraph_thirteen_Txyz_7_1_9 :
    homCount (SimpleGraph.pathGraph 13) (Txyz 7 1 9).toDigraph = 161209734 := by
  change homCount (SimpleGraph.pathGraph (9 + 4)) (Txyz 7 1 9).toDigraph = 161209734
  rw [homCount_pathGraph_add_four_Txyz (by decide) (by decide) (by decide) 9]
  simp [matrix_pow_succ_mulVec, txyzMatrix_mulVec, txyzLeafSeed_def, dotProduct, Fin.sum_univ_four]

/-- Exact homomorphism count $\mathrm{hom}(E_{13}, T(7, 1, 9)) = 161161476$. -/
theorem homCount_enGraph_thirteen_Txyz_7_1_9 :
    homCount (enGraph 13) (Txyz 7 1 9).toDigraph = 161161476 := by
  change homCount (enGraph (9 + 4)) (Txyz 7 1 9).toDigraph = 161161476
  rw [homCount_enGraph_add_four_Txyz (by decide) (by decide) (by decide) 9]
  simp [matrix_pow_succ_mulVec, txyzMatrix_mulVec, txyzNonleafSeed_def, dotProduct,
    Fin.sum_univ_four]

/-- The 78-vertex target graph $T(7, 1, 9)$ is Leontovich at $n = 13$. -/
theorem isLeontovichAt_Txyz_7_1_9_thirteen : IsLeontovichAt (Txyz 7 1 9).toDigraph 13 := by
  refine isLeontovichAt_iff.mpr ⟨enGraph 13, isTree_enGraph (by decide), ?_⟩
  rw [homCount_enGraph_thirteen_Txyz_7_1_9, homCount_pathGraph_thirteen_Txyz_7_1_9]; decide

/-- There exists an order $n$ at which the 78-vertex target graph $T(7, 1, 9)$ is Leontovich. -/
theorem exists_isLeontovichAt_Txyz_7_1_9 :
    ∃ n : ℕ, IsLeontovichAt (Txyz 7 1 9).toDigraph n :=
  ⟨13, isLeontovichAt_Txyz_7_1_9_thirteen⟩

end SevenVertexExtremalityAndOrder78

end Papers.arxiv_2510_18770
