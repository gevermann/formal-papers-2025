module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.PivotRounding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Atom Construction for Chromatic Preclustering (`main.tex:658-758`)

This module formalizes the atom-construction phase of Section 4.1 (`main.tex:658-758`) of
Dahoon Lee, Chenglin Fan, and Euiwoong Lee, *1.64-Approximation for Chromatic Correlation
Clustering via Chromatic Cluster LP* (`arXiv:2507.15417`):

- Algorithm 4 (`alg:atom`, `main.tex:662-681`): `constructAtoms` producing the atom clustering
  `Φ^p`.
- Lemma 66 extension (`main.tex:682-684`): `obj_constructAtoms_le`.
- Lemma `lem:atom-1` (Lemma 67 extension, `main.tex:686-693`): `d0_lt_beta_mul_card_of_atom`.
- Lemma `lem:atom` (Lemma 68 extension, `main.tex:694-758`): `isOptimal_le_constructAtoms`
  (`Φ* ≤ Φ^p` for `β = 1 / 10`).
-/

public section

namespace Papers.arxiv_2507_15417

section Atoms

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]

/-! ### Algorithm 4: Constructing atoms (`alg:atom`, `main.tex:662-681`) -/

/-- Vertex marking predicate in Algorithm 4 (`main.tex:670`):
`d₀(φ_u, Φ_u) > (β / 2) * |C_u|`. -/
def isMarkedVertex (φ : CCCInstance V L) (Φ : ChromaticClustering V L) (β : ℝ) (u : V) : Prop :=
  (β / 2) * ((Φ.clusterOf u).card : ℝ) < (d0 (φ.row u) (Φ.row u) : ℝ)

/-- Set of marked vertices inside a cluster `C` (`main.tex:669-672`). -/
noncomputable def markedVerticesIn (φ : CCCInstance V L) (Φ : ChromaticClustering V L) (β : ℝ)
    (C : Finset V) : Finset V := by
  classical
  exact C.filter fun u ↦ (β / 2) * (C.card : ℝ) < (d0 (φ.row u) (Φ.row u) : ℝ)

/-- Cluster marking predicate in Algorithm 4 (`main.tex:673`): at least a `β / 3` fraction of `C`
is marked. -/
def isMarkedCluster (φ : CCCInstance V L) (Φ : ChromaticClustering V L) (β : ℝ)
    (C : Finset V) : Prop :=
  (β / 3) * (C.card : ℝ) ≤ ((markedVerticesIn φ Φ β C).card : ℝ)

/-- Combined marking predicate: vertex `u` is marked or its cluster `Φ.clusterOf u` is marked. -/
def isAtomMarked (φ : CCCInstance V L) (Φ : ChromaticClustering V L) (β : ℝ) (u : V) : Prop :=
  isMarkedVertex φ Φ β u ∨ isMarkedCluster φ Φ β (Φ.clusterOf u)

/-- Algorithm 4 (`alg:atom`, `main.tex:662-681`): constructs the atom clustering `Φ^p` by isolating
every marked vertex and every vertex in a marked cluster into singletons. -/
noncomputable def constructAtoms (φ : CCCInstance V L) (Φ : ChromaticClustering V L) (β : ℝ) :
    ChromaticClustering V L where
  val u v := by
    classical
    exact if u = v then CCCLabel.diag
      else if isAtomMarked φ Φ β u ∨ isAtomMarked φ Φ β v then CCCLabel.neg
      else Φ.val u v
  symm u v := by
    classical
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, Ne.symm huv, ↓reduceIte, or_comm, Φ.symm u v]
  eq_diag_iff u v := by
    classical
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      split_ifs
      · simp
      · simp [Φ.val_ne_diag huv]
  color_trans u v c h w hwu hwv := by
    classical
    have huv : u ≠ v := by intro heq; subst heq; simp at h
    simp only [huv, ↓reduceIte] at h
    by_cases hm : isAtomMarked φ Φ β u ∨ isAtomMarked φ Φ β v
    · rw [ite_eq_left hm] at h; cases h
    · rw [ite_eq_right hm] at h
      push Not at hm
      simp only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte]
      by_cases hw : isAtomMarked φ Φ β w
      · simp [hw]
      · simp only [hm.1, hm.2, hw, or_self, ↓reduceIte]
        exact Φ.color_trans u v c h w hwu hwv

/-- `Φ ≤ constructAtoms φ Φ β` in the flat label order (atoms only refine `Φ`). -/
theorem le_constructAtoms (φ : CCCInstance V L) (Φ : ChromaticClustering V L) (β : ℝ) :
    Φ ≤ constructAtoms φ Φ β := by
  classical
  rw [ChromaticClustering.le_iff]
  intro u v
  change Φ.val u v ≤ if u = v then CCCLabel.diag
    else if isAtomMarked φ Φ β u ∨ isAtomMarked φ Φ β v then CCCLabel.neg else Φ.val u v
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right huv]
    split_ifs
    · exact CCCLabel.le_neg _
    · exact le_rfl

/-- If `obj φ Φ = 0` and `0 < β`, then Algorithm 4 marks no vertices and fixes `Φ`. -/
theorem constructAtoms_eq_self_of_obj_eq_zero (φ : CCCInstance V L)
    (Φ : ChromaticClustering V L) {β : ℝ} (hβ : 0 < β) (hobj : obj φ Φ = 0) :
    constructAtoms φ Φ β = Φ := by
  classical
  have hd0_zero : ∀ w : V, d0 (φ.row w) (Φ.row w) = 0 := by
    have h2 : ∑ u : V, d0 (φ.row u) (Φ.row u) = 0 := by
      have := two_mul_obj φ Φ; omega
    exact fun w ↦ (Finset.sum_eq_zero_iff.1 h2) w (Finset.mem_univ w)
  have hnot_mv : ∀ w : V, ¬ isMarkedVertex φ Φ β w := by
    intro w hm
    unfold isMarkedVertex at hm
    rw [hd0_zero w, Nat.cast_zero] at hm
    have hpos : (0 : ℝ) < ((Φ.clusterOf w).card : ℝ) :=
      Nat.cast_pos.2 (Φ.clusterOf_nonempty w).card_pos
    nlinarith
  have hnot_am : ∀ w : V, ¬ isAtomMarked φ Φ β w := by
    intro w hm
    rcases hm with hmv | hmc
    · exact hnot_mv w hmv
    · unfold isMarkedCluster markedVerticesIn at hmc
      have hpos : (0 : ℝ) < ((Φ.clusterOf w).card : ℝ) :=
        Nat.cast_pos.2 (Φ.clusterOf_nonempty w).card_pos
      have hemp : ((Φ.clusterOf w).filter fun u ↦
          (β / 2) * ((Φ.clusterOf w).card : ℝ) < (d0 (φ.row u) (Φ.row u) : ℝ)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
        intro _
        rw [hd0_zero x, Nat.cast_zero]
        nlinarith
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hmc
      nlinarith
  ext u v
  change (if u = v then CCCLabel.diag
    else if isAtomMarked φ Φ β u ∨ isAtomMarked φ Φ β v then CCCLabel.neg
    else Φ.val u v) = Φ.val u v
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, hnot_am u, hnot_am v]

/-- An atom-marked vertex forms a singleton atom in `constructAtoms φ Φ β`. -/
theorem constructAtoms_clusterOf_of_marked (φ : CCCInstance V L) (Φ : ChromaticClustering V L)
    (β : ℝ) {u : V} (hm : isAtomMarked φ Φ β u) :
    (constructAtoms φ Φ β).clusterOf u = {u} := by
  classical
  ext v
  simp only [ChromaticClustering.mem_clusterOf, ChromaticClustering.sameCluster_iff,
    Finset.mem_singleton]
  change (if u = v then CCCLabel.diag
    else if isAtomMarked φ Φ β u ∨ isAtomMarked φ Φ β v then CCCLabel.neg else Φ.val u v) ≠
      CCCLabel.neg ↔ v = u
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv, hm]

/-- An unmarked vertex has atom `C \ markedVerticesIn C` inside `C := Φ.clusterOf u`. -/
theorem constructAtoms_clusterOf_of_not_marked (φ : CCCInstance V L) (Φ : ChromaticClustering V L)
    (β : ℝ) {u : V} (hm : ¬ isAtomMarked φ Φ β u) :
    (constructAtoms φ Φ β).clusterOf u =
      Φ.clusterOf u \ markedVerticesIn φ Φ β (Φ.clusterOf u) := by
  classical
  have hmc : ¬ isMarkedCluster φ Φ β (Φ.clusterOf u) := fun h ↦ hm (Or.inr h)
  ext v
  simp only [ChromaticClustering.mem_clusterOf, ChromaticClustering.sameCluster_iff,
    Finset.mem_sdiff, markedVerticesIn, Finset.mem_filter]
  change (if u = v then CCCLabel.diag
    else if isAtomMarked φ Φ β u ∨ isAtomMarked φ Φ β v then CCCLabel.neg else Φ.val u v) ≠
      CCCLabel.neg ↔ Φ.val u v ≠ CCCLabel.neg ∧ ¬ (Φ.val u v ≠ CCCLabel.neg ∧
        (β / 2) * ((Φ.clusterOf u).card : ℝ) < (d0 (φ.row v) (Φ.row v) : ℝ))
  by_cases huv : u = v
  · subst huv
    have hmv : ¬ isMarkedVertex φ Φ β u := fun h ↦ hm (Or.inl h)
    unfold isMarkedVertex at hmv
    simp [hmv]
  · rw [ite_eq_right huv]
    by_cases hsame : Φ.sameCluster u v
    · have hne_neg : Φ.val u v ≠ CCCLabel.neg := (Φ.sameCluster_iff u v).1 hsame
      have hCeq : Φ.clusterOf v = Φ.clusterOf u :=
        Φ.clusterOf_eq_of_mem ((Φ.mem_clusterOf u v).2 hsame)
      have hvm : isAtomMarked φ Φ β v ↔
          (β / 2) * ((Φ.clusterOf u).card : ℝ) < (d0 (φ.row v) (Φ.row v) : ℝ) := by
        unfold isAtomMarked isMarkedVertex
        rw [hCeq]
        simp [hmc]
      by_cases hmv : isAtomMarked φ Φ β v
      · simp [hm, hmv, hne_neg, hvm.1 hmv]
      · simp [hm, hmv, hne_neg, mt hvm.2 hmv]
    · have hval : Φ.val u v = CCCLabel.neg := by
        by_contra hne; exact hsame ((Φ.sameCluster_iff u v).2 hne)
      split_ifs <;> simp [hval]

/-- Every vertex in a non-singleton atom is unmarked. -/
theorem not_isAtomMarked_of_two_le_card (φ : CCCInstance V L) (Φ : ChromaticClustering V L)
    (β : ℝ) {u : V} (h2 : 2 ≤ ((constructAtoms φ Φ β).clusterOf u).card) :
    ¬ isAtomMarked φ Φ β u := by
  intro hm
  rw [constructAtoms_clusterOf_of_marked φ Φ β hm, Finset.card_singleton] at h2
  omega

/-- Lemma 66 extension (`main.tex:682-684`): for `0 < β ≤ 1`,
`obj(Φ^p) ≤ (1 + 6 / β²) * obj(Φ)`. -/
theorem obj_constructAtoms_le (φ : CCCInstance V L) (Φ : ChromaticClustering V L)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (obj φ (constructAtoms φ Φ β) : ℝ) ≤ (1 + 6 / β ^ 2) * (obj φ Φ : ℝ) := by
  classical
  set Φp := constructAtoms φ Φ β
  -- Step 1: Bound `2 * obj φ Φp - 2 * obj φ Φ` by ordered pairs where `Φ` and `Φp` differ.
  have hdiff_le : (2 * obj φ Φp : ℝ) ≤ (2 * obj φ Φ : ℝ) +
      ∑ C ∈ Φ.clusters, ∑ u ∈ C, ∑ v ∈ C, if Φ.val u v ≠ Φp.val u v then (1 : ℝ) else 0 := by
    rw [two_mul_obj_eq_sum_ite, two_mul_obj_eq_sum_ite]
    have hsplit_pair : ∀ u v : V,
        (if φ.edge u v ≠ Φp.val u v then (1 : ℝ) else 0) ≤
        (if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) +
        (if Φ.val u v ≠ Φp.val u v then (1 : ℝ) else 0) := by
      intro u v
      split_ifs <;> simp_all
    have hsum1 : (∑ u : V, ∑ v : V, if φ.edge u v ≠ Φp.val u v then (1 : ℝ) else 0) ≤
        (∑ u : V, ∑ v : V, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) +
        ∑ u : V, ∑ v : V, if Φ.val u v ≠ Φp.val u v then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ ↦ hsplit_pair u v
    refine hsum1.trans (add_le_add le_rfl (le_of_eq ?_))
    have honly_same : ∀ u v : V, Φ.val u v ≠ Φp.val u v → Φ.sameCluster u v := by
      intro u v hne
      by_contra hnot
      have hneg : Φ.val u v = CCCLabel.neg := by
        by_contra h; exact hnot ((Φ.sameCluster_iff u v).2 h)
      have hle : Φ.val u v ≤ Φp.val u v := (ChromaticClustering.le_iff Φ Φp).1
        (le_constructAtoms φ Φ β) u v
      rw [hneg] at hle
      exact hne (hneg.trans (le_antisymm (CCCLabel.le_neg _) hle).symm)
    have hpart : ∀ g : V → ℝ, (∑ u : V, g u) = ∑ C ∈ Φ.clusters, ∑ u ∈ C, g u := by
      intro g
      rw [← Finset.sum_biUnion]
      · congr 1
        ext u
        simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
        exact ⟨Φ.clusterOf u, (Φ.mem_clusters_iff _).2 ⟨u, rfl⟩, Φ.self_mem_clusterOf u⟩
      · intro C₁ h₁ C₂ h₂ hne
        rcases (Φ.mem_clusters_iff C₁).1 h₁ with ⟨u₁, rfl⟩
        rcases (Φ.mem_clusters_iff C₂).1 h₂ with ⟨u₂, rfl⟩
        rcases Φ.clusterOf_disjoint_or_eq u₁ u₂ with heq | hdisj
        · exact absurd heq hne
        · exact hdisj
    rw [hpart]
    refine Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    have hCeq : Φ.clusterOf u = C := by
      rcases (Φ.mem_clusters_iff C).1 hC with ⟨w, rfl⟩
      exact Φ.clusterOf_eq_of_mem hu
    rw [← Finset.sum_subset (Finset.subset_univ C)]
    intro v _ hvC
    refine ite_eq_right fun hne ↦ hvC ?_
    rw [← hCeq, Φ.mem_clusterOf]
    exact honly_same u v hne
  -- Step 2: For each cluster `C ∈ Φ.clusters`, bound changed pairs in `C × C` by
  -- `(6 / β²) * ∑_{u ∈ C} d0 (φ_u, Φ_u)`.
  have hcluster_bound : ∀ C ∈ Φ.clusters,
      (∑ u ∈ C, ∑ v ∈ C, if Φ.val u v ≠ Φp.val u v then (1 : ℝ) else 0) ≤
        (6 / β ^ 2) * ∑ u ∈ C, (d0 (φ.row u) (Φ.row u) : ℝ) := by
    intro C hC
    let M := markedVerticesIn φ Φ β C
    have hMsub : M ⊆ C := Finset.filter_subset _ C
    have hcost_M : ((M.card : ℝ) * ((β / 2) * (C.card : ℝ))) ≤
        ∑ u ∈ C, (d0 (φ.row u) (Φ.row u) : ℝ) := by
      calc (M.card : ℝ) * ((β / 2) * (C.card : ℝ))
          = ∑ _u ∈ M, (β / 2) * (C.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ M, (d0 (φ.row u) (Φ.row u) : ℝ) :=
            Finset.sum_le_sum fun u hu ↦ le_of_lt (Finset.mem_filter.1 hu).2
        _ ≤ ∑ u ∈ C, (d0 (φ.row u) (Φ.row u) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hMsub fun _ _ _ ↦ Nat.cast_nonneg _
    have hβ2_pos : 0 < β ^ 2 := sq_pos_of_pos hβ0
    by_cases hmc : isMarkedCluster φ Φ β C
    · have hpair_le : (∑ u ∈ C, ∑ v ∈ C, if Φ.val u v ≠ Φp.val u v then (1 : ℝ) else 0) ≤
          (C.card : ℝ) * (C.card : ℝ) := by
        calc (∑ u ∈ C, ∑ v ∈ C, if Φ.val u v ≠ Φp.val u v then (1 : ℝ) else 0)
            ≤ ∑ _u ∈ C, ∑ _v ∈ C, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = (C.card : ℝ) * (C.card : ℝ) := by simp
      have hmc' : (β / 3) * (C.card : ℝ) ≤ (M.card : ℝ) := hmc
      have h1 : (β ^ 2 / 6) * ((C.card : ℝ) * (C.card : ℝ)) ≤
          ∑ u ∈ C, (d0 (φ.row u) (Φ.row u) : ℝ) := by
        have hCnn : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
        have hfac_nn : (0 : ℝ) ≤ (β / 2) * (C.card : ℝ) := mul_nonneg (by linarith) hCnn
        have := mul_le_mul_of_nonneg_right hmc' hfac_nn
        linarith
      have h2 : (C.card : ℝ) * (C.card : ℝ) ≤
          (6 / β ^ 2) * ∑ u ∈ C, (d0 (φ.row u) (Φ.row u) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hβ2_pos]
        linarith
      exact hpair_le.trans h2
    · have hpair_le : (∑ u ∈ C, ∑ v ∈ C, if Φ.val u v ≠ Φp.val u v then (1 : ℝ) else 0) ≤
          2 * (M.card : ℝ) * (C.card : ℝ) := by
        have hpt : ∀ u ∈ C, ∀ v ∈ C, (if Φ.val u v ≠ Φp.val u v then (1 : ℝ) else 0) ≤
            (if u ∈ M then (1 : ℝ) else 0) + (if v ∈ M then (1 : ℝ) else 0) := by
          intro u hu v hv
          by_cases hne : Φ.val u v ≠ Φp.val u v
          · rw [ite_eq_left hne]
            have huv : u ≠ v := by intro heq; subst heq; exact hne (by simp)
            have hCu : Φ.clusterOf u = C := by
              rcases (Φ.mem_clusters_iff C).1 hC with ⟨w, rfl⟩; exact Φ.clusterOf_eq_of_mem hu
            have hCv : Φ.clusterOf v = C := by
              rcases (Φ.mem_clusters_iff C).1 hC with ⟨w, rfl⟩; exact Φ.clusterOf_eq_of_mem hv
            have hmk : isAtomMarked φ Φ β u ∨ isAtomMarked φ Φ β v := by
              by_contra hnot
              apply hne
              change Φ.val u v = if u = v then CCCLabel.diag
                else if isAtomMarked φ Φ β u ∨ isAtomMarked φ Φ β v then CCCLabel.neg
                else Φ.val u v
              simp [huv, hnot]
            have hmem : u ∈ M ∨ v ∈ M := by
              rcases hmk with (hmu | hmc') | (hmv | hmc')
              · exact Or.inl (Finset.mem_filter.2 ⟨hu, by rwa [← hCu]⟩)
              · exact absurd (hCu ▸ hmc') hmc
              · exact Or.inr (Finset.mem_filter.2 ⟨hv, by rwa [← hCv]⟩)
              · exact absurd (hCv ▸ hmc') hmc
            rcases hmem with huM | hvM
            · simp [huM]; split_ifs <;> norm_num
            · simp [hvM]; split_ifs <;> norm_num
          · rw [ite_eq_right hne]; split_ifs <;> norm_num
        calc (∑ u ∈ C, ∑ v ∈ C, if Φ.val u v ≠ Φp.val u v then (1 : ℝ) else 0)
            ≤ ∑ u ∈ C, ∑ v ∈ C, ((if u ∈ M then (1 : ℝ) else 0) + (if v ∈ M then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hpt u hu v hv
          _ = (∑ u ∈ C, if u ∈ M then (C.card : ℝ) else 0) +
              (C.card : ℝ) * (∑ v ∈ C, if v ∈ M then (1 : ℝ) else 0) := by
              simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_ite, mul_one,
                mul_zero]
          _ = 2 * (M.card : ℝ) * (C.card : ℝ) := by
              have h1 : (∑ u ∈ C, if u ∈ M then (C.card : ℝ) else 0) =
                  (M.card : ℝ) * (C.card : ℝ) := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hMsub,
                  Finset.sum_const, nsmul_eq_mul]
              have h2 : (∑ v ∈ C, if v ∈ M then (1 : ℝ) else 0) = (M.card : ℝ) := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hMsub,
                  Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [h1, h2]; ring
      have h46 : (4 / β : ℝ) ≤ 6 / β ^ 2 := by
        rw [div_le_div_iff₀ hβ0 hβ2_pos]
        nlinarith
      have h4 : 2 * (M.card : ℝ) * (C.card : ℝ) ≤
          (4 / β) * ∑ u ∈ C, (d0 (φ.row u) (Φ.row u) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hβ0]
        linarith
      have hsum_nn : 0 ≤ ∑ u ∈ C, (d0 (φ.row u) (Φ.row u) : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      exact hpair_le.trans (h4.trans (mul_le_mul_of_nonneg_right h46 hsum_nn))
  -- Step 3: Sum over all clusters and divide by 2.
  have hsum_part : (∑ C ∈ Φ.clusters, ∑ u ∈ C, (d0 (φ.row u) (Φ.row u) : ℝ)) =
      (2 * obj φ Φ : ℝ) := by
    have hpart : (∑ C ∈ Φ.clusters, ∑ u ∈ C, (d0 (φ.row u) (Φ.row u) : ℝ)) =
        ∑ u : V, (d0 (φ.row u) (Φ.row u) : ℝ) := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
        exact ⟨Φ.clusterOf u, (Φ.mem_clusters_iff _).2 ⟨u, rfl⟩, Φ.self_mem_clusterOf u⟩
      · intro C₁ h₁ C₂ h₂ hne
        rcases (Φ.mem_clusters_iff C₁).1 h₁ with ⟨u₁, rfl⟩
        rcases (Φ.mem_clusters_iff C₂).1 h₂ with ⟨u₂, rfl⟩
        rcases Φ.clusterOf_disjoint_or_eq u₁ u₂ with heq | hdisj
        · exact absurd heq hne
        · exact hdisj
    rw [hpart, obj_eq_half_sum_d0]
    ring
  have htot := Finset.sum_le_sum hcluster_bound
  rw [← Finset.mul_sum, hsum_part] at htot
  linarith

/-- Lemma `lem:atom-1` (Chromatic Extension of Lemma 67 of Cao et al. 2024, `main.tex:686-693`):
for `0 < β ≤ 1 / 2`, every vertex `u` in a non-singleton atom `K` of `Φ^p = constructAtoms φ Φ β`
satisfies `d₀(φ_u, Φ^p_u) < β * |K|`. -/
theorem d0_lt_beta_mul_card_of_atom (φ : CCCInstance V L) (Φ : ChromaticClustering V L)
    {β : ℝ} (hβ0 : 0 < β) (hβhalf : β ≤ 1 / 2) {u : V}
    (h2 : 2 ≤ ((constructAtoms φ Φ β).clusterOf u).card) :
    (d0 (φ.row u) ((constructAtoms φ Φ β).row u) : ℝ) <
      β * (((constructAtoms φ Φ β).clusterOf u).card : ℝ) := by
  classical
  set Φp := constructAtoms φ Φ β
  set C := Φ.clusterOf u
  set M := markedVerticesIn φ Φ β C
  have hum : ¬ isAtomMarked φ Φ β u := not_isAtomMarked_of_two_le_card φ Φ β h2
  have hmv : ¬ isMarkedVertex φ Φ β u := fun h ↦ hum (Or.inl h)
  have hmc : ¬ isMarkedCluster φ Φ β C := fun h ↦ hum (Or.inr h)
  have hKeq : Φp.clusterOf u = C \ M := constructAtoms_clusterOf_of_not_marked φ Φ β hum
  have hMsub : M ⊆ C := Finset.filter_subset _ C
  have hKcard : ((Φp.clusterOf u).card : ℝ) = (C.card : ℝ) - (M.card : ℝ) := by
    rw [hKeq, Finset.card_sdiff_of_subset hMsub, Nat.cast_sub (Finset.card_le_card hMsub)]
  have hd0_orig : (d0 (φ.row u) (Φ.row u) : ℝ) ≤ (β / 2) * (C.card : ℝ) := not_lt.1 hmv
  have hM_lt : (M.card : ℝ) < (β / 3) * (C.card : ℝ) := not_le.1 hmc
  have hd0_diff : d0 (Φ.row u) (Φp.row u) ≤ M.card := by
    refine Finset.card_le_card ?_
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have huv : u ≠ v := by intro heq; subst heq; exact hv (by simp [ChromaticClustering.row_apply])
    have hvC : v ∈ C := by
      by_contra hvC
      have hneg : Φ.val u v = CCCLabel.neg := by
        by_contra hne
        exact hvC ((Φ.mem_clusterOf u v).2 ((Φ.sameCluster_iff u v).2 hne))
      have hle : Φ.val u v ≤ Φp.val u v :=
        (ChromaticClustering.le_iff Φ Φp).1 (le_constructAtoms φ Φ β) u v
      rw [hneg] at hle
      exact hv (hneg.trans (le_antisymm (CCCLabel.le_neg _) hle).symm)
    have hvm : isAtomMarked φ Φ β v := by
      by_contra hvm
      apply hv
      change Φ.val u v = if u = v then CCCLabel.diag
        else if isAtomMarked φ Φ β u ∨ isAtomMarked φ Φ β v then CCCLabel.neg else Φ.val u v
      simp [huv, hum, hvm]
    have hCv : Φ.clusterOf v = C := Φ.clusterOf_eq_of_mem hvC
    rcases hvm with hmv' | hmc'
    · exact Finset.mem_filter.2 ⟨hvC, by rwa [← hCv]⟩
    · exact absurd (hCv ▸ hmc') hmc
  have htri : (d0 (φ.row u) (Φp.row u) : ℝ) ≤ (d0 (φ.row u) (Φ.row u) : ℝ) + (M.card : ℝ) := by
    have hnat : d0 (φ.row u) (Φp.row u) ≤ d0 (φ.row u) (Φ.row u) + M.card :=
      (d0_triangle (φ.row u) (Φ.row u) (Φp.row u)).trans (Nat.add_le_add_left hd0_diff _)
    exact_mod_cast hnat
  have hCnn : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
  have hkey : (1 + β) * (M.card : ℝ) < (β / 2) * (C.card : ℝ) := by
    have h1 : (1 + β) * (M.card : ℝ) < (1 + β) * ((β / 3) * (C.card : ℝ)) :=
      mul_lt_mul_of_pos_left hM_lt (by linarith)
    have h2' : (1 + β) * ((β / 3) * (C.card : ℝ)) ≤ (3 / 2) * ((β / 3) * (C.card : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hCnn)
    linarith
  rw [hKcard]
  nlinarith

/-! ### Lemma `lem:atom` (Lemma 68 extension, `main.tex:694-758`) -/

/-- Move `k₀ ∉ C` into an existing cluster `C` of `Φ` with color `c` (`main.tex:741-746`). -/
private def moveVertexToCluster (Φ : ChromaticClustering V L) (k₀ : V) (C : Finset V) (c : L)
    (hk₀ : k₀ ∉ C) (hC_mem : ∀ u ∈ C, Φ.clusterOf u = C)
    (hC_col : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Φ.val u v = CCCLabel.color c) :
    ChromaticClustering V L where
  val u v :=
    if u = v then CCCLabel.diag
    else if (u = k₀ ∧ v ∈ C) ∨ (u ∈ C ∧ v = k₀) then CCCLabel.color c
    else if u = k₀ ∨ v = k₀ then CCCLabel.neg
    else Φ.val u v
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, Ne.symm huv, ↓reduceIte, Φ.symm u v]
      have h1 : ((u = k₀ ∧ v ∈ C) ∨ (u ∈ C ∧ v = k₀)) ↔ ((v = k₀ ∧ u ∈ C) ∨ (v ∈ C ∧ u = k₀)) :=
        by tauto
      have h2 : (u = k₀ ∨ v = k₀) ↔ (v = k₀ ∨ u = k₀) := or_comm
      simp only [h1, h2]
  eq_diag_iff u v := by
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      split_ifs <;> simp [Φ.val_ne_diag huv]
  color_trans u v d h w hwu hwv := by
    have huv : u ≠ v := by intro heq; subst heq; simp at h
    simp only [huv, ↓reduceIte] at h
    simp only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte]
    by_cases h1 : (u = k₀ ∧ v ∈ C) ∨ (u ∈ C ∧ v = k₀)
    · rw [ite_eq_left h1] at h
      have hdc : c = d := CCCLabel.color.inj h
      subst hdc
      rcases h1 with ⟨rfl, hvC⟩ | ⟨huC, rfl⟩
      · by_cases hwC : w ∈ C
        · have hvw : v ≠ w := Ne.symm hwv
          have hwk : w ≠ u := hwu
          have hval : Φ.val v w = CCCLabel.color c := hC_col v hvC w hwC hvw
          simp [hwC, hwk, hval, hk₀]
        · have hwk : w ≠ u := hwu
          have hvn : Φ.val v w = CCCLabel.neg := by
            by_contra hne
            have : w ∈ Φ.clusterOf v := (Φ.mem_clusterOf v w).2 ((Φ.sameCluster_iff v w).2 hne)
            rw [hC_mem v hvC] at this
            exact hwC this
          simp [hwC, hwk, hk₀, hvn]
      · by_cases hwC : w ∈ C
        · have huw : u ≠ w := Ne.symm hwu
          have hwk : w ≠ v := hwv
          have hval : Φ.val u w = CCCLabel.color c := hC_col u huC w hwC huw
          simp [hwC, hwk, hk₀, hval]
        · have hwk : w ≠ v := hwv
          have hun : Φ.val u w = CCCLabel.neg := by
            by_contra hne
            have : w ∈ Φ.clusterOf u := (Φ.mem_clusterOf u w).2 ((Φ.sameCluster_iff u w).2 hne)
            rw [hC_mem u huC] at this
            exact hwC this
          simp [hwC, hwk, hk₀, hun]
    · rw [ite_eq_right h1] at h
      by_cases h2 : u = k₀ ∨ v = k₀
      · rw [ite_eq_left h2] at h; cases h
      · rw [ite_eq_right h2] at h
        push Not at h2
        have htrans := Φ.color_trans u v d h w hwu hwv
        by_cases hwk : w = k₀
        · subst hwk
          by_cases huC : u ∈ C
          · have hvC : v ∈ C := by
              rw [← hC_mem u huC, Φ.mem_clusterOf, Φ.sameCluster_iff, h]; simp
            have hcd : c = d := CCCLabel.color.inj ((hC_col u huC v hvC huv).symm.trans h)
            subst hcd
            simp [huC, hvC, h2.1, h2.2]
          · have hvC : v ∉ C := by
              intro hvC
              have : u ∈ Φ.clusterOf v :=
                (Φ.mem_clusterOf v u).2 ((Φ.sameCluster_iff v u).2 (by rw [Φ.symm, h]; simp))
              rw [hC_mem v hvC] at this
              exact huC this
            simp [huC, hvC, h2.1, h2.2]
        · simp only [h2.1, h2.2, hwk, false_and, and_false, or_self, ↓reduceIte, htrans.1, true_and]
          rw [← htrans.1]
          exact htrans.2

/-- Lemma `lem:atom` (Chromatic Extension of Lemma 68 of Cao et al. 2024, `main.tex:694-758`):
with `β = 1 / 10`, every optimal clustering `Φ*` satisfies `Φ* ≤ constructAtoms φ Φ (1/10)`. -/
theorem isOptimal_le_constructAtoms (φ : CCCInstance V L) (Φ : ChromaticClustering V L)
    {Φstar : ChromaticClustering V L} (hopt : IsOptimal φ Φstar) :
    Φstar ≤ constructAtoms φ Φ (1 / 10) := by
  classical
  set Φp := constructAtoms φ Φ (1 / 10)
  rw [ChromaticClustering.le_iff]
  intro u₀ v₀
  by_cases huv0 : u₀ = v₀
  · subst huv0; simp
  by_cases hsamep : Φp.sameCluster u₀ v₀
  · -- `u₀` and `v₀` lie in the same non-singleton atom `K := Φp.clusterOf u₀`.
    set K := Φp.clusterOf u₀
    have hu0K : u₀ ∈ K := Φp.self_mem_clusterOf u₀
    have hv0K : v₀ ∈ K := (Φp.mem_clusterOf u₀ v₀).2 hsamep
    have hK2 : 2 ≤ K.card := by
      calc 2 = ({u₀, v₀} : Finset V).card := (Finset.card_pair huv0).symm
        _ ≤ K.card := Finset.card_le_card (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
    obtain ⟨cK, hcK⟩ := Φp.exists_color_clusterLabel_of_two_le_card hK2
    have hΦp_K : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Φp.val a b = CCCLabel.color cK := by
      intro a ha b hb hab
      have hKa : Φp.clusterOf a = K := Φp.clusterOf_eq_of_mem ha
      have hsame_ab : Φp.sameCluster a b := by rw [← Φp.mem_clusterOf, hKa]; exact hb
      have hlbl_a : Φp.clusterLabel a = CCCLabel.color cK :=
        (Φp.clusterLabel_eq_of_sameCluster ((Φp.mem_clusterOf u₀ a).1 ha)).symm.trans hcK
      exact (Φp.clusterLabel_eq_val hab hsame_ab).symm.trans hlbl_a
    have hΦp_out : ∀ a ∈ K, ∀ b ∉ K, Φp.val a b = CCCLabel.neg := by
      intro a ha b hb
      by_contra hne
      have : b ∈ Φp.clusterOf a := (Φp.mem_clusterOf a b).2 ((Φp.sameCluster_iff a b).2 hne)
      rw [Φp.clusterOf_eq_of_mem ha] at this
      exact hb this
    have hatom_d0 : ∀ a ∈ K, (d0 (φ.row a) (Φp.row a) : ℝ) < (1 / 10 : ℝ) * (K.card : ℝ) := by
      intro a ha
      have hKa : Φp.clusterOf a = K := Φp.clusterOf_eq_of_mem ha
      have h2a : 2 ≤ (Φp.clusterOf a).card := hKa.symm ▸ hK2
      have h := d0_lt_beta_mul_card_of_atom φ Φ (β := 1 / 10) (by norm_num) (by norm_num) h2a
      rwa [hKa] at h
    -- Step 1 (`main.tex:701-714`): there exists `C ∈ Φstar.clusters` with `|K ∩ C| ≥ (2/3) |K|`.
    have hex_C : ∃ C ∈ Φstar.clusters, (2 / 3 : ℝ) * (K.card : ℝ) ≤ ((K ∩ C).card : ℝ) := by
      by_contra hno
      push Not at hno
      let Φ' := ChromaticClustering.overrideCluster K cK Φstar
      have hdiff : ∀ a b, Φstar.val a b ≠ Φ'.val a b → a ∈ K ∨ b ∈ K := by
        intro a b hne
        by_contra hnot
        push Not at hnot
        exact hne (ChromaticClustering.overrideCluster_val_not_mem K cK Φstar hnot.1 hnot.2).symm
      have hrow_eq : ∀ a ∈ K, Φ'.row a = Φp.row a := by
        intro a ha
        funext b
        change Φ'.val a b = Φp.val a b
        by_cases hab : a = b
        · subst hab; simp
        · by_cases hb : b ∈ K
          · rw [ChromaticClustering.overrideCluster_val_mem K cK Φstar hab ha hb,
              hΦp_K a ha b hb hab]
          · rw [ChromaticClustering.overrideCluster_val_cross K cK Φstar (Or.inl ⟨ha, hb⟩),
              hΦp_out a ha b hb]
      have hpt : ∀ a ∈ K, (0 : ℝ) < (d0K K (φ.row a) (Φstar.row a) : ℝ) -
          (d0K K (φ.row a) (Φ'.row a) : ℝ) := by
        intro a ha
        rw [hrow_eq a ha]
        set Ca := Φstar.clusterOf a
        have hCa_mem : Ca ∈ Φstar.clusters := (Φstar.mem_clusters_iff _).2 ⟨a, rfl⟩
        have hlt_Ca : ((K ∩ Ca).card : ℝ) < (2 / 3 : ℝ) * (K.card : ℝ) := hno Ca hCa_mem
        have hdiff_card : ((K \ Ca).card : ℝ) > (1 / 3 : ℝ) * (K.card : ℝ) := by
          have hsum : (K ∩ Ca).card + (K \ Ca).card = K.card :=
            Finset.card_inter_add_card_sdiff K Ca
          have hsumR : ((K ∩ Ca).card : ℝ) + ((K \ Ca).card : ℝ) = (K.card : ℝ) := by
            exact_mod_cast hsum
          linarith
        have hdisag : (K \ Ca).card ≤ (K.filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card +
            (K.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card := by
          have hsub : K \ Ca ⊆ K.filter (fun b ↦ φ.edge a b ≠ Φstar.val a b) ∪
              K.filter (fun b ↦ φ.edge a b ≠ Φp.val a b) := by
            intro b hb
            rcases Finset.mem_sdiff.1 hb with ⟨hbK, hbCa⟩
            have hab : a ≠ b := by intro heq; subst heq; exact hbCa (Φstar.self_mem_clusterOf a)
            have hstar_neg : Φstar.val a b = CCCLabel.neg := by
              by_contra hne
              exact hbCa ((Φstar.mem_clusterOf a b).2 ((Φstar.sameCluster_iff a b).2 hne))
            have hp_col : Φp.val a b = CCCLabel.color cK := hΦp_K a ha b hbK hab
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            by_cases hφ : φ.edge a b = CCCLabel.neg
            · exact Or.inr ⟨hbK, by rw [hφ, hp_col]; simp⟩
            · exact Or.inl ⟨hbK, by rw [hstar_neg]; exact hφ⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h1 : (d0K K (φ.row a) (Φstar.row a) : ℝ) ≥
            ((K.filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card : ℝ) := by
          rw [d0K_eq_add_two_mul]
          push_cast
          change ((K.filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card : ℝ) +
            2 * (((Finset.univ \ K).filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card : ℝ) ≥ _
          linarith
        have h2' : (d0K K (φ.row a) (Φp.row a) : ℝ) +
            ((K.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card : ℝ) =
            2 * (d0 (φ.row a) (Φp.row a) : ℝ) := by
          have hnat : d0K K (φ.row a) (Φp.row a) +
              (K.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card = 2 * d0 (φ.row a) (Φp.row a) := by
            have hdecomp : d0 (φ.row a) (Φp.row a) =
                (K.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card +
                ((Finset.univ \ K).filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card := by
              have hu : Finset.univ.filter (fun b ↦ φ.edge a b ≠ Φp.val a b) =
                  K.filter (fun b ↦ φ.edge a b ≠ Φp.val a b) ∪
                  (Finset.univ \ K).filter (fun b ↦ φ.edge a b ≠ Φp.val a b) := by
                ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  Finset.mem_sdiff]; by_cases hb : b ∈ K <;> simp [hb]
              have hd : Disjoint (K.filter (fun b ↦ φ.edge a b ≠ Φp.val a b))
                  ((Finset.univ \ K).filter (fun b ↦ φ.edge a b ≠ Φp.val a b)) := by
                rw [Finset.disjoint_left]; intro b h1 h2
                exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 h1).1
              change (Finset.univ.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card = _
              rw [hu, Finset.card_union_of_disjoint hd]
            rw [d0K_eq_add_two_mul]
            change (K.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card +
              2 * ((Finset.univ \ K).filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card +
              (K.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card = 2 * d0 (φ.row a) (Φp.row a)
            omega
          exact_mod_cast hnat
        have hdisagR : ((K \ Ca).card : ℝ) ≤
            ((K.filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card : ℝ) +
            ((K.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card : ℝ) := by exact_mod_cast hdisag
        have hd0a := hatom_d0 a ha
        linarith
      have hsum_pos : (0 : ℝ) < ∑ a ∈ K, ((d0K K (φ.row a) (Φstar.row a) : ℝ) -
          (d0K K (φ.row a) (Φ'.row a) : ℝ)) :=
        Finset.sum_pos hpt ⟨u₀, hu0K⟩
      have hobj_diff := obj_sub_obj_of_diff_subset φ Φstar Φ' K hdiff
      have hle : (obj φ Φstar : ℝ) ≤ (obj φ Φ' : ℝ) := by exact_mod_cast hopt Φ'
      linarith
    rcases hex_C with ⟨C, hC_mem, hKC_ge⟩
    set S := K ∩ C
    have hS2 : 2 ≤ S.card := by
      have hK2R : (2 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hK2
      have hSR : (4 / 3 : ℝ) ≤ (S.card : ℝ) := by linarith
      have : (1 : ℕ) < S.card := by
        by_contra hle; push Not at hle
        have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hle
        linarith
      omega
    obtain ⟨uS, huS⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have hC_eq_uS : Φstar.clusterOf uS = C := by
      rcases (Φstar.mem_clusters_iff C).1 hC_mem with ⟨w, rfl⟩
      exact Φstar.clusterOf_eq_of_mem (Finset.mem_inter.1 huS).2
    have hC2 : 2 ≤ C.card := hS2.trans (Finset.card_le_card Finset.inter_subset_right)
    obtain ⟨cStar, hcStar⟩ :=
      Φstar.exists_color_clusterLabel_of_two_le_card (hC_eq_uS.symm ▸ hC2)
    have hC_mem_eq : ∀ a ∈ C, Φstar.clusterOf a = C := by
      intro a ha
      rcases (Φstar.mem_clusters_iff C).1 hC_mem with ⟨w, rfl⟩
      exact Φstar.clusterOf_eq_of_mem ha
    have hC_col : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Φstar.val a b = CCCLabel.color cStar := by
      intro a ha b hb hab
      have hCa : Φstar.clusterOf a = C := hC_mem_eq a ha
      have hsame_ab : Φstar.sameCluster a b := by rw [← Φstar.mem_clusterOf, hCa]; exact hb
      have hsame_ua : Φstar.sameCluster uS a := by rw [← Φstar.mem_clusterOf, hC_eq_uS]; exact ha
      have hlbl_a : Φstar.clusterLabel a = CCCLabel.color cStar :=
        (Φstar.clusterLabel_eq_of_sameCluster hsame_ua).symm.trans hcStar
      exact (Φstar.clusterLabel_eq_val hab hsame_ab).symm.trans hlbl_a
    -- Step 2 (`main.tex:716-726`): `cStar = cK`.
    have hc_eq : cStar = cK := by
      by_contra hc_ne
      let Φ' := ChromaticClustering.overrideCluster S cK Φstar
      have hdiff : ∀ a b, Φstar.val a b ≠ Φ'.val a b → a ∈ S ∨ b ∈ S := by
        intro a b hne
        by_contra hnot; push Not at hnot
        exact hne (ChromaticClustering.overrideCluster_val_not_mem S cK Φstar hnot.1 hnot.2).symm
      have hpt : ∀ a ∈ S, (0 : ℝ) < (d0K S (φ.row a) (Φstar.row a) : ℝ) -
          (d0K S (φ.row a) (Φ'.row a) : ℝ) := by
        intro a ha
        have haK : a ∈ K := (Finset.mem_inter.1 ha).1
        have haC : a ∈ C := (Finset.mem_inter.1 ha).2
        have hdisag_S : S.card - 1 ≤ (S.filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card +
            (S.filter (fun b ↦ φ.edge a b ≠ Φ'.val a b)).card := by
          have hsub : S.erase a ⊆ S.filter (fun b ↦ φ.edge a b ≠ Φstar.val a b) ∪
              S.filter (fun b ↦ φ.edge a b ≠ Φ'.val a b) := by
            intro b hb
            rcases Finset.mem_erase.1 hb with ⟨hba, hbS⟩
            have hbC : b ∈ C := (Finset.mem_inter.1 hbS).2
            have h1 := hC_col a haC b hbC (Ne.symm hba)
            have h2 := ChromaticClustering.overrideCluster_val_mem S cK Φstar (Ne.symm hba) ha hbS
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            by_cases hφ : φ.edge a b = CCCLabel.color cStar
            · exact Or.inr ⟨hbS, by rw [hφ, h2]; simp [hc_ne]⟩
            · exact Or.inl ⟨hbS, by rw [h1]; exact hφ⟩
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rwa [Finset.card_erase_of_mem ha] at hcard
        have hS_eq : S.filter (fun b ↦ φ.edge a b ≠ Φ'.val a b) =
            S.filter (fun b ↦ φ.edge a b ≠ Φp.val a b) := by
          refine Finset.filter_congr fun b hbS ↦ ?_
          by_cases hab : a = b
          · subst hab; simp
          · rw [ChromaticClustering.overrideCluster_val_mem S cK Φstar hab ha hbS,
              hΦp_K a haK b (Finset.mem_inter.1 hbS).1 hab]
        have hout_sub : (((Finset.univ \ S).filter (fun b ↦ φ.edge a b ≠ Φ'.val a b)).card : ℤ) -
            (((Finset.univ \ S).filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card : ℤ) ≤
            (((Finset.univ \ K).filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card : ℤ) := by
          have hsub : (Finset.univ \ S).filter (fun b ↦ φ.edge a b ≠ Φ'.val a b) ⊆
              (Finset.univ \ S).filter (fun b ↦ φ.edge a b ≠ Φstar.val a b) ∪
              (Finset.univ \ K).filter (fun b ↦ φ.edge a b ≠ Φp.val a b) := by
            intro b hb
            rcases Finset.mem_filter.1 hb with ⟨hb_notS, hne'⟩
            have hbS : b ∉ S := (Finset.mem_sdiff.1 hb_notS).2
            have hΦ'_neg : Φ'.val a b = CCCLabel.neg :=
              ChromaticClustering.overrideCluster_val_cross S cK Φstar (Or.inl ⟨ha, hbS⟩)
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            by_cases hbC : b ∈ C
            · have hbK : b ∉ K := fun hbK ↦ hbS (Finset.mem_inter.2 ⟨hbK, hbC⟩)
              exact Or.inr ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ b, hbK⟩, by
                rw [hΦp_out a haK b hbK]; rwa [hΦ'_neg] at hne'⟩
            · have hstar_neg : Φstar.val a b = CCCLabel.neg := by
                by_contra hne
                have : b ∈ Φstar.clusterOf a :=
                  (Φstar.mem_clusterOf a b).2 ((Φstar.sameCluster_iff a b).2 hne)
                rw [hC_mem_eq a haC] at this; exact hbC this
              exact Or.inl ⟨hb_notS, by rw [hstar_neg]; rwa [hΦ'_neg] at hne'⟩
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
        have hd0_split : (S.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card +
            ((Finset.univ \ K).filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card ≤
            d0 (φ.row a) (Φp.row a) := by
          have hdisj : Disjoint (S.filter (fun b ↦ φ.edge a b ≠ Φp.val a b))
              ((Finset.univ \ K).filter (fun b ↦ φ.edge a b ≠ Φp.val a b)) := by
            rw [Finset.disjoint_left]; intro b h1 h2
            exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2
              (Finset.mem_inter.1 (Finset.mem_filter.1 h1).1).1
          rw [← Finset.card_union_of_disjoint hdisj]
          refine Finset.card_le_card fun b hb ↦ ?_
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          rcases hb with h | h <;> exact h.2
        have hS1_ge : (1 / 3 : ℝ) * (K.card : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by
          have h1 : (S.card : ℝ) ≤ 2 * ((S.card - 1 : ℕ) : ℝ) := by
            have : S.card ≤ 2 * (S.card - 1) := by omega
            exact_mod_cast this
          linarith
        have hdiff_d0K : (d0K S (φ.row a) (Φstar.row a) : ℝ) - (d0K S (φ.row a) (Φ'.row a) : ℝ) ≥
            ((S.card - 1 : ℕ) : ℝ) - 2 * (d0 (φ.row a) (Φp.row a) : ℝ) := by
          rw [d0K_eq_add_two_mul, d0K_eq_add_two_mul]
          have hS_eq' : (S.filter (fun b ↦ φ.edge a b ≠ Φ'.val a b)).card =
              (S.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card := congrArg Finset.card hS_eq
          have hdisagR : ((S.card - 1 : ℕ) : ℝ) ≤
              ((S.filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card : ℝ) +
              ((S.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card : ℝ) := by
            rw [← hS_eq']; exact_mod_cast hdisag_S
          have houtR : (((Finset.univ \ S).filter (fun b ↦ φ.edge a b ≠ Φ'.val a b)).card : ℝ) -
              (((Finset.univ \ S).filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card : ℝ) ≤
              (((Finset.univ \ K).filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card : ℝ) := by
            exact_mod_cast hout_sub
          have hd0R : ((S.filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card : ℝ) +
              (((Finset.univ \ K).filter (fun b ↦ φ.edge a b ≠ Φp.val a b)).card : ℝ) ≤
              (d0 (φ.row a) (Φp.row a) : ℝ) := by exact_mod_cast hd0_split
          push_cast
          change (((S.filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card : ℝ) +
              2 * (((Finset.univ \ S).filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card : ℝ)) -
            (((S.filter (fun b ↦ φ.edge a b ≠ Φ'.val a b)).card : ℝ) +
              2 * (((Finset.univ \ S).filter (fun b ↦ φ.edge a b ≠ Φ'.val a b)).card : ℝ)) ≥ _
          rw [hS_eq']; linarith
        have hd0a := hatom_d0 a haK
        linarith
      have hsum_pos : (0 : ℝ) < ∑ a ∈ S, ((d0K S (φ.row a) (Φstar.row a) : ℝ) -
          (d0K S (φ.row a) (Φ'.row a) : ℝ)) := Finset.sum_pos hpt ⟨uS, huS⟩
      have hobj_diff := obj_sub_obj_of_diff_subset φ Φstar Φ' S hdiff
      have hle : (obj φ Φstar : ℝ) ≤ (obj φ Φ' : ℝ) := by exact_mod_cast hopt Φ'
      linarith
    subst hc_eq
    -- Step 3 (`main.tex:735-757`): `K ⊆ C`.
    have hK_sub_C : K ⊆ C := by
      by_contra hnot_sub
      set R := K \ C
      set T := C \ K
      have hR_ne : R.Nonempty := Finset.sdiff_nonempty.2 hnot_sub
      -- Substep 3a: Splitting `S = K ∩ C` from `C` cannot improve `Φstar`.
      let Φ1 := ChromaticClustering.overrideCluster S cStar Φstar
      have hdiff1 : ∀ a b, Φ1.val a b ≠ Φstar.val a b → a ∈ S ∨ b ∈ S := by
        intro a b hne
        by_contra hnot; push Not at hnot
        exact hne (ChromaticClustering.overrideCluster_val_not_mem S cStar Φstar hnot.1 hnot.2)
      have hobj1 : (0 : ℝ) ≤ (obj φ Φ1 : ℝ) - (obj φ Φstar : ℝ) := by
        have : (obj φ Φstar : ℝ) ≤ (obj φ Φ1 : ℝ) := by exact_mod_cast hopt Φ1
        linarith
      have h1_diff_row : ∀ a ∈ S,
          (d0K S (φ.row a) (Φ1.row a) : ℝ) - (d0K S (φ.row a) (Φstar.row a) : ℝ) =
          2 * (∑ b ∈ T, ((if φ.edge a b ≠ CCCLabel.neg then (1 : ℝ) else 0) -
            (if φ.edge a b ≠ CCCLabel.color cStar then (1 : ℝ) else 0))) := by
        intro a ha
        have haC : a ∈ C := (Finset.mem_inter.1 ha).2
        have hS_agree : S.filter (fun b ↦ φ.edge a b ≠ Φ1.val a b) =
            S.filter (fun b ↦ φ.edge a b ≠ Φstar.val a b) := by
          refine Finset.filter_congr fun b hb ↦ ?_
          by_cases hab : a = b
          · subst hab; simp
          · rw [ChromaticClustering.overrideCluster_val_mem S cStar Φstar hab ha hb,
              hC_col a haC b (Finset.mem_inter.1 hb).2 hab]
        rw [d0K_eq_add_two_mul, d0K_eq_add_two_mul]
        change (((S.filter (fun b ↦ φ.edge a b ≠ Φ1.val a b)).card +
            2 * ((Finset.univ \ S).filter (fun b ↦ φ.edge a b ≠ Φ1.val a b)).card : ℕ) : ℝ) -
          (((S.filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card +
            2 * ((Finset.univ \ S).filter (fun b ↦ φ.edge a b ≠ Φstar.val a b)).card : ℕ) : ℝ) = _
        rw [hS_agree]
        push_cast
        have hout_eq : ∀ Φx : ChromaticClustering V L,
            (((Finset.univ \ S).filter (fun b ↦ φ.edge a b ≠ Φx.val a b)).card : ℝ) =
            ∑ b ∈ Finset.univ \ S, if φ.edge a b ≠ Φx.val a b then (1 : ℝ) else 0 := by
          intro Φx; rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
        rw [hout_eq Φ1, hout_eq Φstar]
        have hsub_eq : (∑ b ∈ Finset.univ \ S, if φ.edge a b ≠ Φ1.val a b then (1 : ℝ) else 0) -
            (∑ b ∈ Finset.univ \ S, if φ.edge a b ≠ Φstar.val a b then (1 : ℝ) else 0) =
            ∑ b ∈ T, ((if φ.edge a b ≠ CCCLabel.neg then (1 : ℝ) else 0) -
              (if φ.edge a b ≠ CCCLabel.color cStar then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_sub_distrib]
          have hTsub : T ⊆ Finset.univ \ S := by
            intro b hb
            exact Finset.mem_sdiff.2 ⟨Finset.mem_univ b,
              fun hbS ↦ (Finset.mem_sdiff.1 hb).2 (Finset.mem_inter.1 hbS).1⟩
          rw [← Finset.sum_subset hTsub]
          · refine Finset.sum_congr rfl fun b hbT ↦ ?_
            have hbS : b ∉ S := fun hbS ↦ (Finset.mem_sdiff.1 hbT).2 (Finset.mem_inter.1 hbS).1
            have hab : a ≠ b := fun heq ↦ hbS (heq ▸ ha)
            rw [ChromaticClustering.overrideCluster_val_cross S cStar Φstar (Or.inl ⟨ha, hbS⟩),
              hC_col a haC b (Finset.mem_sdiff.1 hbT).1 hab]
          · intro b hb_notS hbT
            have hbS : b ∉ S := (Finset.mem_sdiff.1 hb_notS).2
            have hbC : b ∉ C := fun hbC ↦
              hbT (Finset.mem_sdiff.2 ⟨hbC, fun hbK ↦ hbS (Finset.mem_inter.2 ⟨hbK, hbC⟩)⟩)
            have hstar_neg : Φstar.val a b = CCCLabel.neg := by
              by_contra hne
              have : b ∈ Φstar.clusterOf a :=
                (Φstar.mem_clusterOf a b).2 ((Φstar.sameCluster_iff a b).2 hne)
              rw [hC_mem_eq a haC] at this; exact hbC this
            rw [ChromaticClustering.overrideCluster_val_cross S cStar Φstar (Or.inl ⟨ha, hbS⟩),
              hstar_neg, sub_self]
        linarith
      have hT_nonneg_ge : (T.card : ℝ) / 2 * (S.card : ℝ) ≤
          ∑ a ∈ S, ∑ b ∈ T, if φ.edge a b ≠ CCCLabel.neg then (1 : ℝ) else 0 := by
        have hobj_eq := obj_sub_obj_of_diff_subset φ Φ1 Φstar S hdiff1
        have hsum_nn : (0 : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ T,
            ((if φ.edge a b ≠ CCCLabel.neg then (1 : ℝ) else 0) -
             (if φ.edge a b ≠ CCCLabel.color cStar then (1 : ℝ) else 0)) := by
          have : ∑ a ∈ S, ((d0K S (φ.row a) (Φ1.row a) : ℝ) - (d0K S (φ.row a) (Φstar.row a) : ℝ)) =
              2 * ∑ a ∈ S, ∑ b ∈ T, ((if φ.edge a b ≠ CCCLabel.neg then (1 : ℝ) else 0) -
                (if φ.edge a b ≠ CCCLabel.color cStar then (1 : ℝ) else 0)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl h1_diff_row
          linarith
        have hpt_le : ∀ a ∈ S, ∀ b ∈ T,
            (1 : ℝ) ≤ (if φ.edge a b ≠ CCCLabel.neg then (1 : ℝ) else 0) +
              (if φ.edge a b ≠ CCCLabel.color cStar then (1 : ℝ) else 0) := by
          intro a _ b _
          by_cases h1 : φ.edge a b = CCCLabel.neg
          · rw [h1]; simp
          · simp [h1]; split_ifs <;> norm_num
        have hsum_card : (S.card : ℝ) * (T.card : ℝ) ≤
            (∑ a ∈ S, ∑ b ∈ T, if φ.edge a b ≠ CCCLabel.neg then (1 : ℝ) else 0) +
            (∑ a ∈ S, ∑ b ∈ T, if φ.edge a b ≠ CCCLabel.color cStar then (1 : ℝ) else 0) := by
          calc (S.card : ℝ) * (T.card : ℝ)
              = ∑ _a ∈ S, ∑ _b ∈ T, (1 : ℝ) := by simp
            _ ≤ ∑ a ∈ S, ∑ b ∈ T, ((if φ.edge a b ≠ CCCLabel.neg then (1 : ℝ) else 0) +
                  (if φ.edge a b ≠ CCCLabel.color cStar then (1 : ℝ) else 0)) :=
                Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hpt_le a ha b hb
            _ = _ := by simp_rw [Finset.sum_add_distrib]
        simp_rw [Finset.sum_sub_distrib] at hsum_nn
        linarith
      -- Substep 3b: Bound total disagreements between `S` and `R` using `lem:atom-1`.
      have hSR_sum_lt :
          (∑ b ∈ R, ∑ a ∈ S, if φ.edge b a ≠ CCCLabel.color cStar then (1 : ℝ) else 0) <
            ((1 / 10 : ℝ) * (K.card : ℝ) - (T.card : ℝ) / 2) * (S.card : ℝ) := by
        have hsum_d0 : (∑ a ∈ S, ((∑ b ∈ T, if φ.edge a b ≠ CCCLabel.neg then (1 : ℝ) else 0) +
            (∑ b ∈ R, if φ.edge a b ≠ CCCLabel.color cStar then (1 : ℝ) else 0))) <
            (1 / 10 : ℝ) * (K.card : ℝ) * (S.card : ℝ) := by
          calc (∑ a ∈ S, ((∑ b ∈ T, if φ.edge a b ≠ CCCLabel.neg then (1 : ℝ) else 0) +
                (∑ b ∈ R, if φ.edge a b ≠ CCCLabel.color cStar then (1 : ℝ) else 0)))
              ≤ ∑ a ∈ S, (d0 (φ.row a) (Φp.row a) : ℝ) := by
                refine Finset.sum_le_sum fun a ha ↦ ?_
                have haK : a ∈ K := (Finset.mem_inter.1 ha).1
                have hTR_disj : Disjoint T R := by
                  rw [Finset.disjoint_left]; intro b hbT hbR
                  exact (Finset.mem_sdiff.1 hbT).2 (Finset.mem_sdiff.1 hbR).1
                have hT_eq : (∑ b ∈ T, if φ.edge a b ≠ CCCLabel.neg then (1 : ℝ) else 0) =
                    ∑ b ∈ T, if φ.edge a b ≠ Φp.val a b then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun b hbT ↦ by
                    rw [hΦp_out a haK b (Finset.mem_sdiff.1 hbT).2]
                have hR_eq : (∑ b ∈ R, if φ.edge a b ≠ CCCLabel.color cStar then (1 : ℝ) else 0) =
                    ∑ b ∈ R, if φ.edge a b ≠ Φp.val a b then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun b hbR ↦ by
                    have hab : a ≠ b := fun heq ↦
                      (Finset.mem_sdiff.1 hbR).2 (heq ▸ (Finset.mem_inter.1 ha).2)
                    rw [hΦp_K a haK b (Finset.mem_sdiff.1 hbR).1 hab]
                rw [hT_eq, hR_eq, ← Finset.sum_union hTR_disj, d0_eq_sum_ite]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ by split_ifs <;> norm_num
            _ < ∑ _a ∈ S, (1 / 10 : ℝ) * (K.card : ℝ) :=
                Finset.sum_lt_sum_of_nonempty ⟨uS, huS⟩ fun a ha ↦
                  hatom_d0 a (Finset.mem_inter.1 ha).1
            _ = (1 / 10 : ℝ) * (K.card : ℝ) * (S.card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        rw [Finset.sum_add_distrib] at hsum_d0
        have hswap : (∑ b ∈ R, ∑ a ∈ S, if φ.edge b a ≠ CCCLabel.color cStar then (1 : ℝ) else 0) =
            ∑ a ∈ S, ∑ b ∈ R, if φ.edge a b ≠ CCCLabel.color cStar then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [φ.symm]
        linarith
      -- Pick `k₀ ∈ R` minimizing disagreements with `S`.
      have hex_k0 : ∃ k₀ ∈ R,
          (∑ a ∈ S, if φ.edge k₀ a ≠ CCCLabel.color cStar then (1 : ℝ) else 0) * (R.card : ℝ) <
            ((1 / 10 : ℝ) * (K.card : ℝ) - (T.card : ℝ) / 2) * (S.card : ℝ) := by
        by_contra hall
        push Not at hall
        have hRpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.2 hR_ne.card_pos
        have hsum_ge : ((1 / 10 : ℝ) * (K.card : ℝ) - (T.card : ℝ) / 2) * (S.card : ℝ) ≤
            ∑ b ∈ R, ∑ a ∈ S, if φ.edge b a ≠ CCCLabel.color cStar then (1 : ℝ) else 0 := by
          have := Finset.sum_le_sum fun b hb ↦ hall b hb
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at this
          nlinarith
        linarith
      rcases hex_k0 with ⟨k₀, hk0R, hk0_bound⟩
      have hk0K : k₀ ∈ K := (Finset.mem_sdiff.1 hk0R).1
      have hk0_notC : k₀ ∉ C := (Finset.mem_sdiff.1 hk0R).2
      -- Substep 3c: Move `k₀` into `C` (`main.tex:740-756`).
      let Φ2 := moveVertexToCluster Φstar k₀ C cStar hk0_notC hC_mem_eq hC_col
      have hdiff2 : ∀ a b, Φstar.val a b ≠ Φ2.val a b → a ∈ ({k₀} : Finset V) ∨
          b ∈ ({k₀} : Finset V) := by
        intro a b hne
        by_contra hnot
        simp only [Finset.mem_singleton, not_or] at hnot
        apply hne
        change Φstar.val a b = if a = b then CCCLabel.diag
          else if (a = k₀ ∧ b ∈ C) ∨ (a ∈ C ∧ b = k₀) then CCCLabel.color cStar
          else if a = k₀ ∨ b = k₀ then CCCLabel.neg else Φstar.val a b
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, hnot.1, hnot.2]
      set badS : ℝ := ∑ a ∈ S, if φ.edge k₀ a ≠ CCCLabel.color cStar then (1 : ℝ) else 0
      set badOut : ℝ := ∑ a ∈ Finset.univ \ K, if φ.edge k₀ a ≠ CCCLabel.neg then (1 : ℝ) else 0
      have hbad_sum : badS + badOut < (1 / 10 : ℝ) * (K.card : ℝ) := by
        have hS_eq : badS = ∑ a ∈ S, if φ.edge k₀ a ≠ Φp.val k₀ a then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun a ha ↦ by
            have hne : k₀ ≠ a := fun heq ↦ hk0_notC (heq ▸ (Finset.mem_inter.1 ha).2)
            rw [hΦp_K k₀ hk0K a (Finset.mem_inter.1 ha).1 hne]
        have hout_eq : badOut = ∑ a ∈ Finset.univ \ K,
            if φ.edge k₀ a ≠ Φp.val k₀ a then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun a ha ↦ by
            rw [hΦp_out k₀ hk0K a (Finset.mem_sdiff.1 ha).2]
        have hdisj : Disjoint S (Finset.univ \ K) := by
          rw [Finset.disjoint_left]; intro a h1 h2
          exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).1
        have hle : badS + badOut ≤ (d0 (φ.row k₀) (Φp.row k₀) : ℝ) := by
          rw [hS_eq, hout_eq, ← Finset.sum_union hdisj, d0_eq_sum_ite]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ by split_ifs <;> norm_num
        exact lt_of_le_of_lt hle (hatom_d0 k₀ hk0K)
      have hbadOut_nn : 0 ≤ badOut :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      have hbadS_lt : badS < (1 / 10 : ℝ) * (K.card : ℝ) := by linarith
      have hd0_gain : (S.card : ℝ) - (R.card : ℝ) - (T.card : ℝ) - 2 * badS - badOut ≤
          (d0 (φ.row k₀) (Φstar.row k₀) : ℝ) - (d0 (φ.row k₀) (Φ2.row k₀) : ℝ) := by
        rw [d0_eq_sum_ite, d0_eq_sum_ite, ← Finset.sum_sub_distrib]
        have hK_split : K = S ∪ R := by
          ext a; simp only [S, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hSR_disj : Disjoint S R := by
          rw [Finset.disjoint_left]; intro a h1 h2
          exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
        have hKC_part : (∑ a : V, ((if φ.edge k₀ a ≠ Φstar.val k₀ a then (1 : ℝ) else 0) -
            (if φ.edge k₀ a ≠ Φ2.val k₀ a then (1 : ℝ) else 0))) =
            (∑ a ∈ S, ((if φ.edge k₀ a ≠ Φstar.val k₀ a then (1 : ℝ) else 0) -
              (if φ.edge k₀ a ≠ Φ2.val k₀ a then (1 : ℝ) else 0))) +
            (∑ a ∈ R, ((if φ.edge k₀ a ≠ Φstar.val k₀ a then (1 : ℝ) else 0) -
              (if φ.edge k₀ a ≠ Φ2.val k₀ a then (1 : ℝ) else 0))) +
            (∑ a ∈ Finset.univ \ K, ((if φ.edge k₀ a ≠ Φstar.val k₀ a then (1 : ℝ) else 0) -
              (if φ.edge k₀ a ≠ Φ2.val k₀ a then (1 : ℝ) else 0))) := by
          rw [← Finset.sum_union hSR_disj, ← hK_split, ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ K)]
        change _ ≤ ∑ a : V, ((if φ.edge k₀ a ≠ Φstar.val k₀ a then (1 : ℝ) else 0) -
          (if φ.edge k₀ a ≠ Φ2.val k₀ a then (1 : ℝ) else 0))
        rw [hKC_part]
        -- Term 1: `a ∈ S` gives `≥ |S| - 2 * badS`.
        have hpartS : (S.card : ℝ) - 2 * badS ≤
            ∑ a ∈ S, ((if φ.edge k₀ a ≠ Φstar.val k₀ a then (1 : ℝ) else 0) -
              (if φ.edge k₀ a ≠ Φ2.val k₀ a then (1 : ℝ) else 0)) := by
          have hpt : ∀ a ∈ S, (1 : ℝ) -
              2 * (if φ.edge k₀ a ≠ CCCLabel.color cStar then (1 : ℝ) else 0) ≤
              (if φ.edge k₀ a ≠ Φstar.val k₀ a then (1 : ℝ) else 0) -
              (if φ.edge k₀ a ≠ Φ2.val k₀ a then (1 : ℝ) else 0) := by
            intro a ha
            have haC : a ∈ C := (Finset.mem_inter.1 ha).2
            have hne : k₀ ≠ a := fun heq ↦ hk0_notC (heq ▸ haC)
            have hstar_neg : Φstar.val k₀ a = CCCLabel.neg := by
              by_contra h
              have : k₀ ∈ Φstar.clusterOf a :=
                (Φstar.mem_clusterOf a k₀).2 ((Φstar.sameCluster_iff a k₀).2 (by rwa [Φstar.symm]))
              rw [hC_mem_eq a haC] at this; exact hk0_notC this
            have h2_col : Φ2.val k₀ a = CCCLabel.color cStar := by
              change (if k₀ = a then CCCLabel.diag
                else if (k₀ = k₀ ∧ a ∈ C) ∨ (k₀ ∈ C ∧ a = k₀) then CCCLabel.color cStar
                else if k₀ = k₀ ∨ a = k₀ then CCCLabel.neg else Φstar.val k₀ a) = _
              simp [hne, haC]
            rw [hstar_neg, h2_col]
            by_cases hφ : φ.edge k₀ a = CCCLabel.color cStar
            · rw [hφ]; simp
            · simp [hφ]; split_ifs <;> norm_num
          calc (S.card : ℝ) - 2 * badS
              = ∑ a ∈ S, ((1 : ℝ) -
                  2 * (if φ.edge k₀ a ≠ CCCLabel.color cStar then (1 : ℝ) else 0)) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
                  ← Finset.mul_sum]
            _ ≤ _ := Finset.sum_le_sum hpt
        -- Term 2: `a ∈ R` gives `≥ -|R|`.
        have hpartR : -(R.card : ℝ) ≤
            ∑ a ∈ R, ((if φ.edge k₀ a ≠ Φstar.val k₀ a then (1 : ℝ) else 0) -
              (if φ.edge k₀ a ≠ Φ2.val k₀ a then (1 : ℝ) else 0)) := by
          calc -(R.card : ℝ) = ∑ _a ∈ R, (-1 : ℝ) := by simp
            _ ≤ _ := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        -- Term 3: `a ∈ Finset.univ \ K` gives `≥ -|T| - badOut`.
        have hpartOut : -(T.card : ℝ) - badOut ≤
            ∑ a ∈ Finset.univ \ K, ((if φ.edge k₀ a ≠ Φstar.val k₀ a then (1 : ℝ) else 0) -
              (if φ.edge k₀ a ≠ Φ2.val k₀ a then (1 : ℝ) else 0)) := by
          have hpt : ∀ a ∈ Finset.univ \ K,
              -(if a ∈ T then (1 : ℝ) else 0) -
                (if φ.edge k₀ a ≠ CCCLabel.neg then (1 : ℝ) else 0) ≤
              (if φ.edge k₀ a ≠ Φstar.val k₀ a then (1 : ℝ) else 0) -
              (if φ.edge k₀ a ≠ Φ2.val k₀ a then (1 : ℝ) else 0) := by
            intro a ha
            have haK : a ∉ K := (Finset.mem_sdiff.1 ha).2
            have hne : k₀ ≠ a := fun heq ↦ haK (heq ▸ hk0K)
            by_cases haC : a ∈ C
            · have haT : a ∈ T := Finset.mem_sdiff.2 ⟨haC, haK⟩
              simp only [haT, ↓reduceIte]
              split_ifs <;> norm_num
            · have haT : a ∉ T := fun h ↦ haC (Finset.mem_sdiff.1 h).1
              have h2_neg : Φ2.val k₀ a = CCCLabel.neg := by
                change (if k₀ = a then CCCLabel.diag
                  else if (k₀ = k₀ ∧ a ∈ C) ∨ (k₀ ∈ C ∧ a = k₀) then CCCLabel.color cStar
                  else if k₀ = k₀ ∨ a = k₀ then CCCLabel.neg else Φstar.val k₀ a) = _
                simp [hne, haC, hk0_notC]
              rw [ite_eq_right haT, h2_neg]
              split_ifs <;> norm_num
          have hT_sum : (∑ a ∈ Finset.univ \ K, if a ∈ T then (1 : ℝ) else 0) = (T.card : ℝ) := by
            have hTsub : T ⊆ Finset.univ \ K := fun a ha ↦
              Finset.mem_sdiff.2 ⟨Finset.mem_univ a, (Finset.mem_sdiff.1 ha).2⟩
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hTsub,
              Finset.sum_const, nsmul_eq_mul, mul_one]
          calc -(T.card : ℝ) - badOut
              = ∑ a ∈ Finset.univ \ K, (-(if a ∈ T then (1 : ℝ) else 0) -
                  (if φ.edge k₀ a ≠ CCCLabel.neg then (1 : ℝ) else 0)) := by
                rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hT_sum]
            _ ≤ _ := Finset.sum_le_sum hpt
        linarith
      -- Final algebraic inequality (`main.tex:752-755`): `|S| - |R| - |T| - 2 badS - badOut > 0`.
      have hSR_card : (S.card : ℝ) + (R.card : ℝ) = (K.card : ℝ) := by
        have := Finset.card_inter_add_card_sdiff K C
        exact_mod_cast this
      have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 (by omega)
      have hRpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.2 hR_ne.card_pos
      have hKpos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.2 (by omega)
      have h2R_le_S : 2 * (R.card : ℝ) ≤ (S.card : ℝ) := by linarith
      have hT_badS_le : (T.card : ℝ) + badS ≤
          (1 / 10 : ℝ) * (K.card : ℝ) +
            2 * (1 / 10 : ℝ) * ((S.card : ℝ) - (R.card : ℝ)) / (S.card : ℝ) * (K.card : ℝ) := by
        let c₀ : ℝ :=
          2 * (1 / 10 : ℝ) * ((S.card : ℝ) - (R.card : ℝ)) / (S.card : ℝ) * (K.card : ℝ)
        by_cases hc : (T.card : ℝ) ≤ c₀
        · dsimp [c₀] at hc; linarith
        · push Not at hc
          have h1 : badS < ((1 / 10 : ℝ) * (K.card : ℝ) - (T.card : ℝ) / 2) *
              ((S.card : ℝ) / (R.card : ℝ)) := by
            rw [mul_div_assoc', lt_div_iff₀ hRpos]
            exact hk0_bound
          have h2 : (T.card : ℝ) + ((1 / 10 : ℝ) * (K.card : ℝ) - (T.card : ℝ) / 2) *
              ((S.card : ℝ) / (R.card : ℝ)) ≤
              c₀ + ((1 / 10 : ℝ) * (K.card : ℝ) - c₀ / 2) * ((S.card : ℝ) / (R.card : ℝ)) := by
            have hcoeff : 0 ≤ (S.card : ℝ) / (R.card : ℝ) - 2 := by
              rw [sub_nonneg, le_div_iff₀ hRpos]; linarith
            have hdiff_id : (c₀ + ((1 / 10 : ℝ) * (K.card : ℝ) - c₀ / 2) *
                ((S.card : ℝ) / (R.card : ℝ))) -
                ((T.card : ℝ) + ((1 / 10 : ℝ) * (K.card : ℝ) - (T.card : ℝ) / 2) *
                  ((S.card : ℝ) / (R.card : ℝ))) =
                (((T.card : ℝ) - c₀) / 2) * ((S.card : ℝ) / (R.card : ℝ) - 2) := by ring
            have hnn : 0 ≤ (((T.card : ℝ) - c₀) / 2) * ((S.card : ℝ) / (R.card : ℝ) - 2) :=
              mul_nonneg (by linarith) hcoeff
            linarith
          have hc₀_val : ((1 / 10 : ℝ) * (K.card : ℝ) - c₀ / 2) * ((S.card : ℝ) / (R.card : ℝ)) =
              (1 / 10 : ℝ) * (K.card : ℝ) := by
            dsimp [c₀]
            field_simp [hSpos.ne', hRpos.ne']
            ring
          dsimp [c₀] at h2 hc₀_val ⊢
          linarith
      have hpos_final : (0 : ℝ) < (S.card : ℝ) - (R.card : ℝ) - (1 / 10 : ℝ) * (K.card : ℝ) -
          ((T.card : ℝ) + badS) := by
        have hfac : ((S.card : ℝ) - (R.card : ℝ) - 2 * (1 / 10 : ℝ) * (K.card : ℝ) -
            2 * (1 / 10 : ℝ) * ((S.card : ℝ) - (R.card : ℝ)) / (S.card : ℝ) * (K.card : ℝ)) -
            (1 / 30 : ℝ) * (K.card : ℝ) =
            (3 * (S.card : ℝ) - 2 * (K.card : ℝ)) * (20 * (S.card : ℝ) - 3 * (K.card : ℝ)) /
              (30 * (S.card : ℝ)) := by
          have hR_eq : (R.card : ℝ) = (K.card : ℝ) - (S.card : ℝ) := by linarith
          rw [hR_eq]
          field_simp [hSpos.ne']
          ring
        have hnn : 0 ≤ (3 * (S.card : ℝ) - 2 * (K.card : ℝ)) *
            (20 * (S.card : ℝ) - 3 * (K.card : ℝ)) / (30 * (S.card : ℝ)) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
        linarith
      have hd0K_eq : (d0K ({k₀} : Finset V) (φ.row k₀) (Φstar.row k₀) : ℝ) -
          (d0K ({k₀} : Finset V) (φ.row k₀) (Φ2.row k₀) : ℝ) =
          2 * ((d0 (φ.row k₀) (Φstar.row k₀) : ℝ) - (d0 (φ.row k₀) (Φ2.row k₀) : ℝ)) := by
        have h1 : ∀ Φx : ChromaticClustering V L, d0K ({k₀} : Finset V) (φ.row k₀) (Φx.row k₀) =
            2 * d0 (φ.row k₀) (Φx.row k₀) := by
          intro Φx
          rw [d0K_eq_add_two_mul]
          have hsing : (({k₀} : Finset V).filter (fun v ↦ φ.row k₀ v ≠ Φx.row k₀ v)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v hv
            simp [Finset.mem_singleton.1 hv, CCCInstance.row_apply, ChromaticClustering.row_apply]
          have hrest : ((Finset.univ \ {k₀}).filter (fun v ↦ φ.row k₀ v ≠ Φx.row k₀ v)) =
              Finset.univ.filter (fun v ↦ φ.row k₀ v ≠ Φx.row k₀ v) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
              true_and]
            constructor
            · exact fun h ↦ h.2
            · intro h
              refine ⟨fun heq ↦ h ?_, h⟩
              subst heq; simp [CCCInstance.row_apply, ChromaticClustering.row_apply]
          rw [hsing, zero_add, hrest]
          rfl
        rw [h1 Φstar, h1 Φ2]; push_cast; ring
      have hobj2 := obj_sub_obj_of_diff_subset φ Φstar Φ2 {k₀} hdiff2
      rw [Finset.sum_singleton, hd0K_eq] at hobj2
      have hle2 : (obj φ Φstar : ℝ) ≤ (obj φ Φ2 : ℝ) := by exact_mod_cast hopt Φ2
      linarith
    -- Therefore `u₀, v₀ ∈ K ⊆ C`, so `Φstar.val u₀ v₀ = color cStar = Φp.val u₀ v₀`.
    rw [hC_col u₀ (hK_sub_C hu0K) v₀ (hK_sub_C hv0K) huv0, hΦp_K u₀ hu0K v₀ hv0K huv0]
  · -- `u₀` and `v₀` are in distinct atoms of `Φp`, so `Φp.val u₀ v₀ = neg`.
    have hneg : Φp.val u₀ v₀ = CCCLabel.neg := by
      by_contra hne; exact hsamep ((Φp.sameCluster_iff u₀ v₀).2 hne)
    rw [hneg]
    exact CCCLabel.le_neg _

end Atoms

end Papers.arxiv_2507_15417
