module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12909.SigmaPerturbations

/-!
# Leaf-Shifting, 2-Switch, and Bulk Leaf Relocation Operations for $\sigma$-Irregularity

This module formalizes under standard Lean axioms the leaf-shifting operation (`leafShift`),
degree-preserving 2-switch (`twoSwitchGraph`), ordered-dart formulation of $\sigma$-irregularity
(`dartSigma`), and bulk pendant-vertex relocation (`bulkShiftGraph`) used to prove the maximal
$\sigma$-irregularity leaf-attachment property.

## Main declarations

- **Single-leaf shift (Move B)**: `leafShift`, `leafShift_def`, `leafShift_adj`,
  `leafShift_props`, `moveB_le_zero`.
- **Degree-preserving 2-switch**: `symPair`, `symPair_def`, `symPair_iff`, `twoSwitchGraph`,
  `twoSwitchGraph_adj_def`, `twoSwitchGraph_adj`, `twoSwitch_mul_le_zero`.
- **Dart-sum $\sigma$-irregularity and bulk leaf relocation**: `dartSigma`, `dartSigma_def`,
  `dartSigma_eq_two_mul_sigmaZ`, `bulkShiftGraph`, `bulkShiftGraph_adj_def`,
  `bulkShiftGraph_adj`, `neighborFinset_bulkShiftGraph_center`, `degree_bulkShiftGraph_center`,
  `connected_bulkShiftGraph`, `neighborFinset_bulkShiftGraph_leaf`,
  `degree_bulkShiftGraph_leaf`, `neighborFinset_bulkShiftGraph_sdiff`,
  `neighborFinset_bulkShiftGraph_other`, `degree_bulkShiftGraph_other`.

## Source correspondence

Supports Lemma 2.3 (`\label{le2.1}`, `main.tex` L145–147, Yang & Deng) of
`main.tex`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

/-! ### 1. Single-Leaf Shift (Move B) -/

/-- Graph obtained from `G` by detaching a pendant vertex `ℓ` from `z` and reattaching `ℓ` to
`y` (`y ≠ ℓ`). -/
def leafShift {V : Type*} (G : SimpleGraph V) (z y ℓ : V) (hyℓ : y ≠ ℓ) : SimpleGraph V :=
  addEdge (delEdge G z ℓ) y ℓ hyℓ

/-- Definitional expansion of `leafShift`. -/
theorem leafShift_def {V : Type*} (G : SimpleGraph V) (z y ℓ : V) (hyℓ : y ≠ ℓ) :
    leafShift G z y ℓ hyℓ = addEdge (delEdge G z ℓ) y ℓ hyℓ := by rfl

/-- Adjacency characterization in `leafShift G z y ℓ hyℓ`. -/
@[simp, grind =]
theorem leafShift_adj {V : Type*} (G : SimpleGraph V) {z y ℓ u v : V} (hyℓ : y ≠ ℓ) :
    (leafShift G z y ℓ hyℓ).Adj u v ↔
      (G.Adj u v ∧ ¬((u = z ∧ v = ℓ) ∨ (u = ℓ ∧ v = z))) ∨
        (u = y ∧ v = ℓ) ∨ (u = ℓ ∧ v = y) := by
  rw [leafShift_def, addEdge_adj, delEdge_adj]

/-- Connectivity, degree profile, neighbor preservation, and exact `sigmaZ` change under shifting
a leaf `ℓ` from `z` to `y`. -/
theorem leafShift_props {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {z y ℓ : V} (hzℓ : G.Adj z ℓ) (hℓ : G.degree ℓ = 1)
    (hyz : y ≠ z) (hyℓ : y ≠ ℓ) [DecidableRel (leafShift G z y ℓ hyℓ).Adj] :
    (leafShift G z y ℓ hyℓ).Connected ∧
      (leafShift G z y ℓ hyℓ).degree y = G.degree y + 1 ∧
      (leafShift G z y ℓ hyℓ).degree z = G.degree z - 1 ∧
      (leafShift G z y ℓ hyℓ).degree ℓ = 1 ∧
      (∀ w, w ≠ z → w ≠ y → w ≠ ℓ → (leafShift G z y ℓ hyℓ).degree w = G.degree w) ∧
      (∀ w, w ≠ z → w ≠ y → w ≠ ℓ →
        (leafShift G z y ℓ hyℓ).neighborFinset w = G.neighborFinset w) ∧
      sigmaZ (leafShift G z y ℓ hyℓ) - sigmaZ G =
        (fZ G y + (G.degree y : ℤ) ^ 2) -
          (fZ G z + (G.degree z : ℤ) ^ 2 - 6 * (G.degree z : ℤ) + 4) +
          (if G.Adj y z then 2 else 0) := by
  classical
  have hleaf_ℓ : G.IsLeaf ℓ := G.isLeaf_iff_degree_eq_one.mpr hℓ
  have hz_ne_ℓ : z ≠ ℓ := G.ne_of_adj hzℓ
  have hnyℓ : ¬ G.Adj y ℓ := fun h ↦ hyz (hleaf_ℓ.eq_of_adj h.symm hzℓ.symm)
  let G₀ := delEdge G z ℓ
  have hnadj₀_zℓ : ¬ G₀.Adj z ℓ := not_delEdge_adj_self G z ℓ
  have hnadj₀_yℓ : ¬ G₀.Adj y ℓ := fun h ↦ hnyℓ ((delEdge_adj G).mp h).1
  have heqG : addEdge G₀ z ℓ hz_ne_ℓ = G := addEdge_delEdge_eq G hzℓ
  let G₁ := addEdge G₀ y ℓ hyℓ
  have hG₁_eq : G₁ = leafShift G z y ℓ hyℓ := (leafShift_def G z y ℓ hyℓ).symm
  have hreach₀ : ∀ {a b : V}, G.Walk a b →
      G₀.Reachable (if a = ℓ then z else a) (if b = ℓ then z else b) := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w huv _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases huℓ : u = ℓ
      · have hvz : v = z := hleaf_ℓ.eq_of_adj (huℓ ▸ huv) hzℓ.symm
        simp [huℓ, hvz]
      · by_cases hvℓ : v = ℓ
        · have huz : u = z := hleaf_ℓ.eq_of_adj (hvℓ ▸ huv).symm hzℓ.symm
          simp [hvℓ, huz]
        · simp only [huℓ, hvℓ, ↓reduceIte]
          exact SimpleGraph.Adj.reachable ((delEdge_adj G).mpr ⟨huv, fun h ↦
            h.elim (fun h1 ↦ hvℓ h1.2) (fun h2 ↦ huℓ h2.1)⟩)
  have hconn₁ : (leafShift G z y ℓ hyℓ).Connected := by
    have : Nonempty V := ⟨y⟩
    have hreach_y : ∀ v : V, (leafShift G z y ℓ hyℓ).Reachable y v := fun v ↦ by
      by_cases hvℓ : v = ℓ
      · rw [hvℓ]
        exact SimpleGraph.Adj.reachable ((leafShift_adj G hyℓ).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · obtain ⟨p⟩ := hconn.preconnected y v
        have hr₀ := hreach₀ p
        simp only [hyℓ, hvℓ, ↓reduceIte] at hr₀
        exact hr₀.mono fun a b h ↦ (leafShift_adj G hyℓ).mpr (Or.inl ((delEdge_adj G).mp h))
    exact ⟨fun u v ↦ (hreach_y u).symm.trans (hreach_y v)⟩
  have hdz₀ : G.degree z = G₀.degree z + 1 :=
    (degree_eq_of_eq heqG.symm z).trans (degree_addEdge_left G₀ hz_ne_ℓ hnadj₀_zℓ)
  have hdℓ₀ : G₀.degree ℓ = 0 := by
    have h := (degree_eq_of_eq heqG.symm ℓ).trans (degree_addEdge_right G₀ hz_ne_ℓ hnadj₀_zℓ)
    omega
  have hdw₀ : ∀ w, w ≠ z → w ≠ ℓ → G.degree w = G₀.degree w := fun w hwz hwℓ ↦
    (degree_eq_of_eq heqG.symm w).trans (degree_addEdge_other G₀ hz_ne_ℓ hwz hwℓ)
  have hdy₁ : (leafShift G z y ℓ hyℓ).degree y = G.degree y + 1 :=
    (degree_eq_of_eq hG₁_eq.symm y).trans
      ((degree_addEdge_left G₀ hyℓ hnadj₀_yℓ).trans (by rw [← hdw₀ y hyz hyℓ]))
  have hdz₁ : (leafShift G z y ℓ hyℓ).degree z = G.degree z - 1 := by
    have h := (degree_eq_of_eq hG₁_eq.symm z).trans
      (degree_addEdge_other G₀ hyℓ hyz.symm hz_ne_ℓ)
    omega
  have hdℓ₁ : (leafShift G z y ℓ hyℓ).degree ℓ = 1 :=
    (degree_eq_of_eq hG₁_eq.symm ℓ).trans
      ((degree_addEdge_right G₀ hyℓ hnadj₀_yℓ).trans (by rw [hdℓ₀]))
  have hdw₁ : ∀ w, w ≠ z → w ≠ y → w ≠ ℓ → (leafShift G z y ℓ hyℓ).degree w = G.degree w :=
    fun w hwz hwy hwℓ ↦
      (degree_eq_of_eq hG₁_eq.symm w).trans
        ((degree_addEdge_other G₀ hyℓ hwy hwℓ).trans (hdw₀ w hwz hwℓ).symm)
  have hnbw₁ : ∀ w, w ≠ z → w ≠ y → w ≠ ℓ →
      (leafShift G z y ℓ hyℓ).neighborFinset w = G.neighborFinset w :=
    fun w hwz hwy hwℓ ↦
      (neighborFinset_eq_of_eq hG₁_eq.symm w).trans
        ((neighborFinset_addEdge_other G₀ hyℓ hwy hwℓ).trans
          ((neighborFinset_eq_of_eq heqG.symm w).trans
            (neighborFinset_addEdge_other G₀ hz_ne_ℓ hwz hwℓ)).symm)
  have hsig₁ : sigmaZ (leafShift G z y ℓ hyℓ) - sigmaZ G₀ = QZ G₀ y ℓ := by
    rw [← sigmaZ_eq_of_eq hG₁_eq]
    exact sigmaZ_addEdge G₀ hyℓ hnadj₀_yℓ
  have hsigG : sigmaZ G - sigmaZ G₀ = QZ G₀ z ℓ := by
    linarith [sigmaZ_addEdge G₀ hz_ne_ℓ hnadj₀_zℓ, sigmaZ_eq_of_eq heqG]
  have hfℓ₀ : fZ G₀ ℓ = 0 := by
    rw [fZ_eq, hdℓ₀]
    have hempty : G₀.neighborFinset ℓ = ∅ :=
      Finset.card_eq_zero.mp (by rw [G₀.card_neighborFinset_eq_degree, hdℓ₀])
    simp [hempty]
  have hsum_z : ∑ w ∈ G.neighborFinset z, (G.degree w : ℤ) =
      1 + ∑ w ∈ G₀.neighborFinset z, (G₀.degree w : ℤ) := by
    have hnb : G.neighborFinset z = insert ℓ (G₀.neighborFinset z) :=
      (neighborFinset_eq_of_eq heqG.symm z).trans (neighborFinset_addEdge_left G₀ hz_ne_ℓ)
    rw [hnb, Finset.sum_insert ((G₀.mem_neighborFinset z ℓ).not.mpr hnadj₀_zℓ), hℓ]
    push_cast; congr 1
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwz : w ≠ z := G₀.ne_of_adj ((G₀.mem_neighborFinset z w).mp hw) |>.symm
    have hwℓ : w ≠ ℓ := fun h ↦ hnadj₀_zℓ (h ▸ (G₀.mem_neighborFinset z w).mp hw)
    rw [hdw₀ w hwz hwℓ]
  have hqz_z : QZ G₀ z ℓ = fZ G z + (G.degree z : ℤ) ^ 2 - 6 * (G.degree z : ℤ) + 4 := by
    rw [QZ_def, hfℓ₀, hdℓ₀, fZ_eq G₀ z, fZ_eq G z, hsum_z, hdz₀]; push_cast; ring
  have hnby : G₀.neighborFinset y = G.neighborFinset y :=
    ((neighborFinset_eq_of_eq heqG.symm y).trans
      (neighborFinset_addEdge_other G₀ hz_ne_ℓ hyz hyℓ)).symm
  have hsum_y : ∑ w ∈ G₀.neighborFinset y, (G₀.degree w : ℤ) =
      (∑ w ∈ G.neighborFinset y, (G.degree w : ℤ)) - (if G.Adj y z then 1 else 0) := by
    rw [hnby]
    split_ifs with hyz_adj
    · have hz_mem : z ∈ G.neighborFinset y := (G.mem_neighborFinset y z).mpr hyz_adj
      rw [← Finset.add_sum_erase _ _ hz_mem,
        ← Finset.add_sum_erase (G.neighborFinset y) (fun w ↦ (G.degree w : ℤ)) hz_mem]
      have hrest : ∑ w ∈ (G.neighborFinset y).erase z, (G₀.degree w : ℤ) =
          ∑ w ∈ (G.neighborFinset y).erase z, (G.degree w : ℤ) :=
        Finset.sum_congr rfl fun w hw ↦ by
          have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
          have hwℓ : w ≠ ℓ := fun h ↦ hnyℓ (h ▸ (G.mem_neighborFinset y w).mp
            (Finset.mem_of_mem_erase hw))
          rw [hdw₀ w hwz hwℓ]
      rw [hrest, hdz₀]; push_cast; ring
    · rw [sub_zero]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwy : G.Adj y w := (G.mem_neighborFinset y w).mp hw
      rw [hdw₀ w (fun h ↦ hyz_adj (h ▸ hwy)) (fun h ↦ hnyℓ (h ▸ hwy))]
  have hqz_y : QZ G₀ y ℓ = fZ G y + (G.degree y : ℤ) ^ 2 + (if G.Adj y z then 2 else 0) := by
    rw [QZ_def, hfℓ₀, hdℓ₀, fZ_eq G₀ y, fZ_eq G y, hsum_y, ← hdw₀ y hyz hyℓ]
    push_cast; split_ifs <;> ring
  exact ⟨hconn₁, hdy₁, hdz₁, hdℓ₁, hdw₁, hnbw₁, by linarith⟩

/-- **Move B (Leaf shift from `z` to `y`)**: shifting a leaf `ℓ` from `z` (`d_z ≥ 3`) to `y`
(`d_y ≥ 2`, `y ≠ z`) preserves connectivity and `leafFinset`, yielding an extremal upper bound on
`fZ G y - fZ G z`. -/
theorem moveB_le_zero {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → H.leafFinset.card = G.leafFinset.card →
      H.sigmaIrregularity ≤ G.sigmaIrregularity)
    {z y ℓ : V} (hzℓ : G.Adj z ℓ) (hℓ : G.degree ℓ = 1)
    (hz : 3 ≤ G.degree z) (hy : 2 ≤ G.degree y) (hyz : y ≠ z) :
    (fZ G y + (G.degree y : ℤ) ^ 2) -
      (fZ G z + (G.degree z : ℤ) ^ 2 - 6 * (G.degree z : ℤ) + 4) +
      (if G.Adj y z then 2 else 0) ≤ 0 := by
  classical
  have hyℓ : y ≠ ℓ := fun h ↦ by rw [h] at hy; omega
  obtain ⟨hconn₁, hdy₁, hdz₁, hdℓ₁, hdw₁, _, hsig⟩ := leafShift_props hconn hzℓ hℓ hyz hyℓ
  let G₁ := leafShift G z y ℓ hyℓ
  have hleaf₁ : G₁.leafFinset = G.leafFinset := by
    ext v
    rw [SimpleGraph.mem_leafFinset, SimpleGraph.mem_leafFinset,
      G₁.isLeaf_iff_degree_eq_one, G.isLeaf_iff_degree_eq_one]
    by_cases hvy : v = y
    · rw [hvy, hdy₁]; omega
    · by_cases hvz : v = z
      · rw [hvz, hdz₁]; omega
      · by_cases hvℓ : v = ℓ
        · rw [hvℓ, hdℓ₁, hℓ]
        · rw [hdw₁ v hvz hvy hvℓ]
  have hle : sigmaZ G₁ ≤ sigmaZ G :=
    (sigmaIrregularity_le_iff_sigmaZ_le G₁ G).mp (hmax G₁ hconn₁ (congrArg Finset.card hleaf₁))
  linarith

/-! ### 2. Degree-Preserving 2-Switch -/

/-- Symmetric unordered-pair predicate `(p = c ∧ q = d) ∨ (p = d ∧ q = c)`. -/
def symPair {V : Type*} (p q c d : V) : Prop :=
  (p = c ∧ q = d) ∨ (p = d ∧ q = c)

/-- Definitional expansion of `symPair`. -/
theorem symPair_def {V : Type*} (p q c d : V) :
    symPair p q c d = ((p = c ∧ q = d) ∨ (p = d ∧ q = c)) := by rfl

/-- Characterization of `symPair p q c d`. -/
@[simp, grind =]
theorem symPair_iff {V : Type*} {p q c d : V} :
    symPair p q c d ↔ (p = c ∧ q = d) ∨ (p = d ∧ q = c) := by rfl

private lemma symPair_comm {V : Type*} (p q c d : V) :
    symPair p q c d ↔ symPair q p c d := by
  rw [symPair_iff, symPair_iff]; tauto

/-- Graph obtained from `G` by performing a degree-preserving 2-switch that deletes `{x, b₀}` and
`{u, a}` and inserts `{u, b₀}` and `{x, a}`. -/
def twoSwitchGraph {V : Type*} (G : SimpleGraph V) (u x b₀ a : V)
    (hub : u ≠ b₀) (hxa : x ≠ a) : SimpleGraph V where
  Adj p q := (G.Adj p q ∧ ¬symPair p q x b₀ ∧ ¬symPair p q u a) ∨
    symPair p q u b₀ ∨ symPair p q x a
  symm := ⟨fun p q h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | h4 | h5
    · exact Or.inl ⟨h1.symm, mt (symPair_comm q p x b₀).mp h2,
        mt (symPair_comm q p u a).mp h3⟩
    · exact Or.inr (Or.inl ((symPair_comm p q u b₀).mp h4))
    · exact Or.inr (Or.inr ((symPair_comm p q x a).mp h5))⟩
  loopless := ⟨fun p h ↦ by
    rcases h with ⟨h1, _, _⟩ | (⟨rfl, hbu⟩ | ⟨rfl, hub'⟩) | (⟨rfl, hax⟩ | ⟨rfl, hxa'⟩)
    · exact G.loopless.irrefl p h1
    · exact hub hbu
    · exact hub hub'.symm
    · exact hxa hax
    · exact hxa hxa'.symm⟩

/-- Definitional expansion of adjacency in `twoSwitchGraph G u x b₀ a hub hxa`. -/
theorem twoSwitchGraph_adj_def {V : Type*} (G : SimpleGraph V) (u x b₀ a : V)
    (hub : u ≠ b₀) (hxa : x ≠ a) :
    (twoSwitchGraph G u x b₀ a hub hxa).Adj = fun p q ↦
      (G.Adj p q ∧ ¬symPair p q x b₀ ∧ ¬symPair p q u a) ∨
        symPair p q u b₀ ∨ symPair p q x a := by rfl

/-- Adjacency characterization in `twoSwitchGraph G u x b₀ a hub hxa`. -/
@[simp, grind =]
theorem twoSwitchGraph_adj {V : Type*} (G : SimpleGraph V) {u x b₀ a p q : V}
    (hub : u ≠ b₀) (hxa : x ≠ a) :
    (twoSwitchGraph G u x b₀ a hub hxa).Adj p q ↔
      (G.Adj p q ∧ ¬symPair p q x b₀ ∧ ¬symPair p q u a) ∨
        symPair p q u b₀ ∨ symPair p q x a := by rfl

private lemma twoSwitchGraph_nbhd_first {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u x b₀ a : V}
    (hux : u ≠ x) (hua : u ≠ a) (hub : u ≠ b₀) (hxa : x ≠ a)
    [DecidableRel (twoSwitchGraph G u x b₀ a hub hxa).Adj] :
    (twoSwitchGraph G u x b₀ a hub hxa).neighborFinset u =
      insert b₀ ((G.neighborFinset u).erase a) := by
  ext z
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
    SimpleGraph.mem_neighborFinset, twoSwitchGraph_adj,
    symPair_iff, symPair_iff, symPair_iff, symPair_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨h1, _, h3⟩ | (⟨_, rfl⟩ | ⟨hbu, _⟩) | (⟨hux', _⟩ | ⟨hua', _⟩)
    · exact Or.inr ⟨fun hza ↦ h3 (Or.inl ⟨rfl, hza⟩), h1⟩
    · exact Or.inl rfl
    · exact absurd hbu hub
    · exact absurd hux' hux
    · exact absurd hua' hua
  · rcases h with rfl | ⟨hza, h1⟩
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · refine Or.inl ⟨h1, ?_, ?_⟩
      · rintro (⟨hux', _⟩ | ⟨hub', _⟩); exacts [hux hux', hub hub']
      · rintro (⟨_, rfl⟩ | ⟨hua', _⟩); exacts [hza rfl, hua hua']

/-- **2-Switch Lemma**: degree-preserving 2-switch on `(u, x, b₀, a)` with `G.Adj u x` preserves
connectivity and all degrees, forcing `(d_u - d_x) * (d_a - d_{b₀}) ≤ 0`. -/
theorem twoSwitch_mul_le_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → H.leafFinset.card = G.leafFinset.card →
      H.sigmaIrregularity ≤ G.sigmaIrregularity)
    {u x b₀ a : V} (hux : G.Adj u x) (hxb : G.Adj x b₀) (hbu : b₀ ≠ u)
    (hnub : ¬ G.Adj u b₀) (hua : G.Adj u a) (hax : a ≠ x) (hnxa : ¬ G.Adj x a) :
    ((G.degree u : ℤ) - (G.degree x : ℤ)) * ((G.degree a : ℤ) - (G.degree b₀ : ℤ)) ≤ 0 := by
  classical
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have hxb_ne : x ≠ b₀ := G.ne_of_adj hxb
  have hua_ne : u ≠ a := G.ne_of_adj hua
  have hub_ne : u ≠ b₀ := hbu.symm
  have hxa_ne : x ≠ a := hax.symm
  have hab_ne : a ≠ b₀ := fun h ↦ hnub (h ▸ hua)
  let G₁ := twoSwitchGraph G u x b₀ a hub_ne hxa_ne
  have heq_xu : G₁ = twoSwitchGraph G x u a b₀ hxa_ne hub_ne := by
    ext p q
    simp only [G₁, twoSwitchGraph_adj, symPair_iff]
    constructor <;>
      · rintro (⟨h1, h2, h3⟩ | h4 | h5)
        · exact Or.inl ⟨h1, by tauto, by tauto⟩
        · exact Or.inr (Or.inr (by tauto))
        · exact Or.inr (Or.inl (by tauto))
  have heq_ba : G₁ = twoSwitchGraph G b₀ a u x hbu hax := by
    ext p q
    simp only [G₁, twoSwitchGraph_adj, symPair_iff]
    constructor <;>
      · rintro (⟨h1, h2, h3⟩ | h4 | h5)
        · exact Or.inl ⟨h1, by tauto, by tauto⟩
        · exact Or.inr (Or.inl (by tauto))
        · exact Or.inr (Or.inr (by tauto))
  have heq_ab : G₁ = twoSwitchGraph G a b₀ x u hax hbu := by
    ext p q
    simp only [G₁, twoSwitchGraph_adj, symPair_iff]
    constructor <;>
      · rintro (⟨h1, h2, h3⟩ | h4 | h5)
        · exact Or.inl ⟨h1, by tauto, by tauto⟩
        · exact Or.inr (Or.inr (by tauto))
        · exact Or.inr (Or.inl (by tauto))
  have hnb_u : G₁.neighborFinset u = insert b₀ ((G.neighborFinset u).erase a) :=
    twoSwitchGraph_nbhd_first G hux_ne hua_ne hub_ne hxa_ne
  have hnb_x : G₁.neighborFinset x = insert a ((G.neighborFinset x).erase b₀) :=
    (neighborFinset_eq_of_eq heq_xu x).trans
      (twoSwitchGraph_nbhd_first G hux_ne.symm hxb_ne hxa_ne hub_ne)
  have hnb_b : G₁.neighborFinset b₀ = insert u ((G.neighborFinset b₀).erase x) :=
    (neighborFinset_eq_of_eq heq_ba b₀).trans
      (twoSwitchGraph_nbhd_first G hab_ne.symm hxb_ne.symm hbu hax)
  have hnb_a : G₁.neighborFinset a = insert x ((G.neighborFinset a).erase u) :=
    (neighborFinset_eq_of_eq heq_ab a).trans
      (twoSwitchGraph_nbhd_first G hab_ne hua_ne.symm hax hbu)
  have hnb_other : ∀ z, z ≠ u → z ≠ x → z ≠ b₀ → z ≠ a →
      G₁.neighborFinset z = G.neighborFinset z := fun z hzu hzx hzb hza ↦ by
    ext w
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, twoSwitchGraph_adj,
      symPair_iff, symPair_iff, symPair_iff, symPair_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨h1, _, _⟩ | (⟨hpu, _⟩ | ⟨hpb, _⟩) | (⟨hpx, _⟩ | ⟨hpa, _⟩)
      · exact h1
      · exact absurd hpu hzu
      · exact absurd hpb hzb
      · exact absurd hpx hzx
      · exact absurd hpa hza
    · refine Or.inl ⟨h, ?_, ?_⟩
      · rintro (⟨hpx, _⟩ | ⟨hpb, _⟩); exacts [hzx hpx, hzb hpb]
      · rintro (⟨hpu, _⟩ | ⟨hpa, _⟩); exacts [hzu hpu, hza hpa]
  have hcard_swap : ∀ (s : Finset V) (p q : V), p ∈ s → q ∉ s →
      (insert q (s.erase p)).card = s.card := fun s p q hp hq ↦ by
    have hq' : q ∉ s.erase p := fun h ↦ hq (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hq', Finset.card_erase_add_one hp]
  have hdeg₁ : ∀ z : V, G₁.degree z = G.degree z := fun z ↦ by
    rw [← G₁.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzu : z = u
    · rw [hzu, hnb_u]; exact hcard_swap _ a b₀ ((G.mem_neighborFinset u a).mpr hua)
        ((G.mem_neighborFinset u b₀).not.mpr hnub)
    · by_cases hzx : z = x
      · rw [hzx, hnb_x]; exact hcard_swap _ b₀ a ((G.mem_neighborFinset x b₀).mpr hxb)
          ((G.mem_neighborFinset x a).not.mpr hnxa)
      · by_cases hzb : z = b₀
        · rw [hzb, hnb_b]; exact hcard_swap _ x u ((G.mem_neighborFinset b₀ x).mpr hxb.symm)
            ((G.mem_neighborFinset b₀ u).not.mpr fun h ↦ hnub h.symm)
        · by_cases hza : z = a
          · rw [hza, hnb_a]; exact hcard_swap _ u x ((G.mem_neighborFinset a u).mpr hua.symm)
              ((G.mem_neighborFinset a x).not.mpr fun h ↦ hnxa h.symm)
          · rw [hnb_other z hzu hzx hzb hza]
  have hleaf₁ : G₁.leafFinset = G.leafFinset := by
    ext z
    rw [SimpleGraph.mem_leafFinset, SimpleGraph.mem_leafFinset,
      G₁.isLeaf_iff_degree_eq_one, G.isLeaf_iff_degree_eq_one, hdeg₁]
  have hux₁ : G₁.Adj u x := by
    rw [twoSwitchGraph_adj, symPair_iff, symPair_iff]
    refine Or.inl ⟨hux, ?_, ?_⟩
    · rintro (⟨h1, _⟩ | ⟨h2, _⟩); exacts [hux_ne h1, hub_ne h2]
    · rintro (⟨_, h1⟩ | ⟨h2, _⟩); exacts [hxa_ne h1, hua_ne h2]
  have hub₁ : G₁.Adj u b₀ :=
    (twoSwitchGraph_adj G hub_ne hxa_ne).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
  have hxa₁ : G₁.Adj x a :=
    (twoSwitchGraph_adj G hub_ne hxa_ne).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hconn₁ : G₁.Connected := by
    have : Nonempty V := ⟨u⟩
    refine ⟨fun p q ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected p q
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons r s t hrs _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases hxb_pair : symPair r s x b₀
      · rcases symPair_iff.mp hxb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hux₁.symm.reachable.trans hub₁.reachable
        · exact hub₁.symm.reachable.trans hux₁.reachable
      · by_cases hua_pair : symPair r s u a
        · rcases symPair_iff.mp hua_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hux₁.reachable.trans hxa₁.reachable
          · exact hxa₁.symm.reachable.trans hux₁.symm.reachable
        · exact SimpleGraph.Adj.reachable
            ((twoSwitchGraph_adj G hub_ne hxa_ne).mpr (Or.inl ⟨hrs, hxb_pair, hua_pair⟩))
  have hle : sigmaZ G₁ ≤ sigmaZ G :=
    (sigmaIrregularity_le_iff_sigmaZ_le G₁ G).mp (hmax G₁ hconn₁ (congrArg Finset.card hleaf₁))
  have hsum_swap : ∀ (s : Finset V) (p q : V) (c : ℤ), p ∈ s → q ∉ s →
      (∑ z ∈ insert q (s.erase p), c * (G.degree z : ℤ)) -
        (∑ z ∈ s, c * (G.degree z : ℤ)) = c * ((G.degree q : ℤ) - (G.degree p : ℤ)) :=
    fun s p q c hp hq ↦ by
      have hq' : q ∉ s.erase p := fun h ↦ hq (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hq', ← Finset.add_sum_erase s _ hp]
      ring
  have hdiff : sigmaZ G₁ - sigmaZ G =
      2 * ((G.degree u : ℤ) - (G.degree x : ℤ)) *
        ((G.degree a : ℤ) - (G.degree b₀ : ℤ)) := by
    rw [sigmaZ_def, sigmaZ_def]
    have hcube : (∑ z : V, (G₁.degree z : ℤ) ^ 3) = ∑ z : V, (G.degree z : ℤ) ^ 3 :=
      Finset.sum_congr rfl fun z _ ↦ by rw [hdeg₁ z]
    have hrew : (∑ z : V, ∑ w ∈ G₁.neighborFinset z, (G₁.degree z : ℤ) * (G₁.degree w : ℤ)) =
        ∑ z : V, ∑ w ∈ G₁.neighborFinset z, (G.degree z : ℤ) * (G.degree w : ℤ) :=
      Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ by rw [hdeg₁ z, hdeg₁ w]
    rw [hcube, hrew]
    let diffAt : V → ℤ := fun z ↦
      (∑ w ∈ G₁.neighborFinset z, (G.degree z : ℤ) * (G.degree w : ℤ)) -
        (∑ w ∈ G.neighborFinset z, (G.degree z : ℤ) * (G.degree w : ℤ))
    have htot : (∑ z : V, ∑ w ∈ G₁.neighborFinset z, (G.degree z : ℤ) * (G.degree w : ℤ)) -
        (∑ z : V, ∑ w ∈ G.neighborFinset z, (G.degree z : ℤ) * (G.degree w : ℤ)) =
        ∑ z : V, diffAt z := (Finset.sum_sub_distrib _ _).symm
    have h4 : ∑ z : V, diffAt z = diffAt u + diffAt x + diffAt b₀ + diffAt a := by
      have s1 := Finset.add_sum_erase Finset.univ diffAt (Finset.mem_univ u)
      have s2 := Finset.add_sum_erase (Finset.univ.erase u) diffAt
        (Finset.mem_erase.mpr ⟨hux_ne.symm, Finset.mem_univ x⟩)
      have s3 := Finset.add_sum_erase ((Finset.univ.erase u).erase x) diffAt
        (Finset.mem_erase.mpr ⟨hxb_ne.symm, Finset.mem_erase.mpr ⟨hbu, Finset.mem_univ b₀⟩⟩)
      have s4 := Finset.add_sum_erase (((Finset.univ.erase u).erase x).erase b₀) diffAt
        (Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_erase.mpr ⟨hax,
          Finset.mem_erase.mpr ⟨hua_ne.symm, Finset.mem_univ a⟩⟩⟩)
      have s0 : ∑ z ∈ ((((Finset.univ.erase u).erase x).erase b₀).erase a), diffAt z = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by
          have hza : z ≠ a := (Finset.mem_erase.mp hz).1
          have hz1 := (Finset.mem_erase.mp hz).2
          have hzb : z ≠ b₀ := (Finset.mem_erase.mp hz1).1
          have hz2 := (Finset.mem_erase.mp hz1).2
          have hzx : z ≠ x := (Finset.mem_erase.mp hz2).1
          have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2).2).1
          dsimp [diffAt]; rw [hnb_other z hzu hzx hzb hza, sub_self]
      linarith
    have du : diffAt u = (G.degree u : ℤ) * ((G.degree b₀ : ℤ) - (G.degree a : ℤ)) := by
      dsimp [diffAt]; rw [hnb_u]
      exact hsum_swap _ a b₀ _ ((G.mem_neighborFinset u a).mpr hua)
        ((G.mem_neighborFinset u b₀).not.mpr hnub)
    have dx : diffAt x = (G.degree x : ℤ) * ((G.degree a : ℤ) - (G.degree b₀ : ℤ)) := by
      dsimp [diffAt]; rw [hnb_x]
      exact hsum_swap _ b₀ a _ ((G.mem_neighborFinset x b₀).mpr hxb)
        ((G.mem_neighborFinset x a).not.mpr hnxa)
    have db : diffAt b₀ = (G.degree b₀ : ℤ) * ((G.degree u : ℤ) - (G.degree x : ℤ)) := by
      dsimp [diffAt]; rw [hnb_b]
      exact hsum_swap _ x u _ ((G.mem_neighborFinset b₀ x).mpr hxb.symm)
        ((G.mem_neighborFinset b₀ u).not.mpr fun h ↦ hnub h.symm)
    have da : diffAt a = (G.degree a : ℤ) * ((G.degree x : ℤ) - (G.degree u : ℤ)) := by
      dsimp [diffAt]; rw [hnb_a]
      exact hsum_swap _ u x _ ((G.mem_neighborFinset a u).mpr hua.symm)
        ((G.mem_neighborFinset a x).not.mpr fun h ↦ hnxa h.symm)
    have hval : ∑ z : V, diffAt z =
        -2 * ((G.degree u : ℤ) - (G.degree x : ℤ)) *
          ((G.degree a : ℤ) - (G.degree b₀ : ℤ)) := by
      rw [h4, du, dx, db, da]; ring
    linarith [htot, hval]
  nlinarith

/-! ### 3. Dart-Sum $\sigma$-Irregularity and Bulk Leaf Relocation -/

/-- Sum of squared degree differences `(d_x - d_y)^2` over all ordered adjacent pairs `(x, y)` of
`H`, equal to `2 * sigmaZ H`. -/
def dartSigma {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] : ℤ :=
  ∑ x : V, ∑ y ∈ H.neighborFinset x, ((H.degree x : ℤ) - (H.degree y : ℤ)) ^ 2

/-- Definitional expansion of `dartSigma`. -/
theorem dartSigma_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    dartSigma H =
      ∑ x : V, ∑ y ∈ H.neighborFinset x, ((H.degree x : ℤ) - (H.degree y : ℤ)) ^ 2 := by rfl

/-- Ordered-dart sum `dartSigma H` equals `2 * sigmaZ H`. -/
theorem dartSigma_eq_two_mul_sigmaZ {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : dartSigma H = 2 * sigmaZ H := by
  have hexp : dartSigma H =
      (∑ x : V, ∑ _y ∈ H.neighborFinset x, (H.degree x : ℤ) ^ 2) -
        2 * (∑ x : V, ∑ y ∈ H.neighborFinset x, (H.degree x : ℤ) * (H.degree y : ℤ)) +
        (∑ x : V, ∑ y ∈ H.neighborFinset x, (H.degree y : ℤ) ^ 2) := by
    rw [dartSigma_def, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcube1 : (∑ x : V, ∑ _y ∈ H.neighborFinset x, (H.degree x : ℤ) ^ 2) =
      ∑ x : V, (H.degree x : ℤ) ^ 3 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul]; ring
  have hcube2 : (∑ x : V, ∑ y ∈ H.neighborFinset x, (H.degree y : ℤ) ^ 2) =
      ∑ x : V, (H.degree x : ℤ) ^ 3 := by
    rw [sum_neighbor_symm H (fun _ y ↦ (H.degree y : ℤ) ^ 2), hcube1]
  rw [sigmaZ_def]
  linarith [hexp, hcube1, hcube2]

/-- Graph obtained from `G` by deleting all edges incident to vertices in `L` and attaching every
vertex in `L` as a neighbor of `vΔ` (`vΔ ∉ L`). -/
def bulkShiftGraph {V : Type*} (G : SimpleGraph V) (L : Finset V) (vΔ : V)
    (hvL : vΔ ∉ L) : SimpleGraph V where
  Adj x y := (G.Adj x y ∧ x ∉ L ∧ y ∉ L) ∨ (x = vΔ ∧ y ∈ L) ∨ (y = vΔ ∧ x ∈ L)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨h1, _, _⟩ | ⟨rfl, hxL⟩ | ⟨rfl, hxL⟩
    · exact G.loopless.irrefl x h1
    · exact hvL hxL
    · exact hvL hxL⟩

/-- Definitional expansion of adjacency in `bulkShiftGraph G L vΔ hvL`. -/
theorem bulkShiftGraph_adj_def {V : Type*} (G : SimpleGraph V) (L : Finset V) (vΔ : V)
    (hvL : vΔ ∉ L) :
    (bulkShiftGraph G L vΔ hvL).Adj = fun x y ↦
      (G.Adj x y ∧ x ∉ L ∧ y ∉ L) ∨ (x = vΔ ∧ y ∈ L) ∨ (y = vΔ ∧ x ∈ L) := by rfl

/-- Adjacency characterization in `bulkShiftGraph G L vΔ hvL`. -/
@[simp, grind =]
theorem bulkShiftGraph_adj {V : Type*} (G : SimpleGraph V) (L : Finset V) (vΔ : V)
    (hvL : vΔ ∉ L) {x y : V} :
    (bulkShiftGraph G L vΔ hvL).Adj x y ↔
      (G.Adj x y ∧ x ∉ L ∧ y ∉ L) ∨ (x = vΔ ∧ y ∈ L) ∨ (y = vΔ ∧ x ∈ L) := by rfl

/-- When `vΔ` is already adjacent in `G` to every vertex outside `L` other than `vΔ`, its neighbor
set in `bulkShiftGraph G L vΔ hvL` is `Finset.univ.erase vΔ`. -/
theorem neighborFinset_bulkShiftGraph_center {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : Finset V) (vΔ : V) (hvL : vΔ ∉ L)
    (h_univ : ∀ w : V, w ∉ L → w ≠ vΔ → G.Adj vΔ w)
    [DecidableRel (bulkShiftGraph G L vΔ hvL).Adj] :
    (bulkShiftGraph G L vΔ hvL).neighborFinset vΔ = Finset.univ.erase vΔ := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, bulkShiftGraph_adj]
  refine ⟨fun h ↦ ⟨?_, Finset.mem_univ w⟩, fun ⟨hwv, _⟩ ↦ ?_⟩
  · rcases h with ⟨h1, _, _⟩ | ⟨_, hwL⟩ | ⟨_, hvL'⟩
    · exact (G.ne_of_adj h1).symm
    · exact fun h ↦ hvL (h ▸ hwL)
    · exact absurd hvL' hvL
  · by_cases hwL : w ∈ L
    · exact Or.inr (Or.inl ⟨rfl, hwL⟩)
    · exact Or.inl ⟨h_univ w hwL hwv, hvL, hwL⟩

/-- Under the hypotheses of `neighborFinset_bulkShiftGraph_center`, `vΔ` has degree
`Fintype.card V - 1` in `bulkShiftGraph G L vΔ hvL`. -/
theorem degree_bulkShiftGraph_center {V : Type*} [Fintype V]
    (G : SimpleGraph V) (L : Finset V) (vΔ : V) (hvL : vΔ ∉ L)
    (h_univ : ∀ w : V, w ∉ L → w ≠ vΔ → G.Adj vΔ w)
    [DecidableRel (bulkShiftGraph G L vΔ hvL).Adj] :
    (bulkShiftGraph G L vΔ hvL).degree vΔ = Fintype.card V - 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_bulkShiftGraph_center G L vΔ hvL h_univ,
    Finset.card_erase_of_mem (Finset.mem_univ vΔ), Finset.card_univ]

/-- When `vΔ` is adjacent in `G` to every vertex outside `L` other than `vΔ`,
`bulkShiftGraph G L vΔ hvL` is connected. -/
theorem connected_bulkShiftGraph {V : Type*}
    (G : SimpleGraph V) (L : Finset V) (vΔ : V) (hvL : vΔ ∉ L)
    (h_univ : ∀ w : V, w ∉ L → w ≠ vΔ → G.Adj vΔ w) :
    (bulkShiftGraph G L vΔ hvL).Connected := by
  have : Nonempty V := ⟨vΔ⟩
  have hreach : ∀ x : V, (bulkShiftGraph G L vΔ hvL).Reachable vΔ x := fun x ↦ by
    by_cases hxv : x = vΔ
    · rw [hxv]
    · refine SimpleGraph.Adj.reachable ((bulkShiftGraph_adj G L vΔ hvL).mpr ?_)
      by_cases hxL : x ∈ L
      · exact Or.inr (Or.inl ⟨rfl, hxL⟩)
      · exact Or.inl ⟨h_univ x hxL hxv, hvL, hxL⟩
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Every vertex `ℓ ∈ L` has `{vΔ}` as its neighbor finset in `bulkShiftGraph G L vΔ hvL`. -/
theorem neighborFinset_bulkShiftGraph_leaf {V : Type*} [Fintype V]
    (G : SimpleGraph V) (L : Finset V) (vΔ : V) (hvL : vΔ ∉ L) {ℓ : V} (hℓ : ℓ ∈ L)
    [DecidableRel (bulkShiftGraph G L vΔ hvL).Adj] :
    (bulkShiftGraph G L vΔ hvL).neighborFinset ℓ = {vΔ} := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, bulkShiftGraph_adj]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd hℓ h1.2.1)
    (fun h2 ↦ h2.elim (fun h3 ↦ absurd (h3.1 ▸ hℓ) hvL) (fun h3 ↦ h3.1)),
    fun hw ↦ Or.inr (Or.inr ⟨hw, hℓ⟩)⟩

/-- Every vertex `ℓ ∈ L` has degree `1` in `bulkShiftGraph G L vΔ hvL`. -/
theorem degree_bulkShiftGraph_leaf {V : Type*} [Fintype V]
    (G : SimpleGraph V) (L : Finset V) (vΔ : V) (hvL : vΔ ∉ L) {ℓ : V} (hℓ : ℓ ∈ L)
    [DecidableRel (bulkShiftGraph G L vΔ hvL).Adj] :
    (bulkShiftGraph G L vΔ hvL).degree ℓ = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_bulkShiftGraph_leaf G L vΔ hvL hℓ, Finset.card_singleton]

/-- For any vertex `u ∉ L` with `u ≠ vΔ`, its neighbor finset in `bulkShiftGraph G L vΔ hvL` is
`G.neighborFinset u \ L`. -/
theorem neighborFinset_bulkShiftGraph_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (vΔ : V) (hvL : vΔ ∉ L)
    {u : V} (huL : u ∉ L) (huv : u ≠ vΔ)
    [DecidableRel (bulkShiftGraph G L vΔ hvL).Adj] :
    (bulkShiftGraph G L vΔ hvL).neighborFinset u = G.neighborFinset u \ L := by
  ext z
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
    bulkShiftGraph_adj]
  refine ⟨fun h ↦ ?_, fun ⟨h1, hzL⟩ ↦ Or.inl ⟨h1, huL, hzL⟩⟩
  rcases h with ⟨h1, _, hzL⟩ | ⟨huv', _⟩ | ⟨_, huL'⟩
  · exact ⟨h1, hzL⟩
  · exact absurd huv' huv
  · exact absurd huL' huL

/-- For any vertex `w ∉ L` with `w ≠ vΔ` having no `G`-neighbors in `L`, its neighbor finset in
`bulkShiftGraph G L vΔ hvL` equals `G.neighborFinset w`. -/
theorem neighborFinset_bulkShiftGraph_other {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (vΔ : V) (hvL : vΔ ∉ L)
    {w : V} (hwL : w ∉ L) (hwv : w ≠ vΔ) (hnoL : ∀ z ∈ G.neighborFinset w, z ∉ L)
    [DecidableRel (bulkShiftGraph G L vΔ hvL).Adj] :
    (bulkShiftGraph G L vΔ hvL).neighborFinset w = G.neighborFinset w := by
  classical
  rw [neighborFinset_bulkShiftGraph_sdiff G L vΔ hvL hwL hwv, Finset.sdiff_eq_self_iff_disjoint]
  exact Finset.disjoint_left.mpr hnoL

/-- Under the hypotheses of `neighborFinset_bulkShiftGraph_other`, `w` has the same degree in
`bulkShiftGraph G L vΔ hvL` as in `G`. -/
theorem degree_bulkShiftGraph_other {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (vΔ : V) (hvL : vΔ ∉ L)
    {w : V} (hwL : w ∉ L) (hwv : w ≠ vΔ) (hnoL : ∀ z ∈ G.neighborFinset w, z ∉ L)
    [DecidableRel (bulkShiftGraph G L vΔ hvL).Adj] :
    (bulkShiftGraph G L vΔ hvL).degree w = G.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_bulkShiftGraph_other G L vΔ hvL hwL hwv hnoL,
    G.card_neighborFinset_eq_degree]

end Papers.arxiv_2503_12909
