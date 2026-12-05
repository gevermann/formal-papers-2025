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

public import Papers.arxiv_2507_15417.Atoms
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chromatic Preclustering: Admissible Edges and Theorem `thm:preclustering` (`main.tex:759-834`)

This module completes Section 4.1 (`subsec:preclust`, `main.tex:646-834`) of Dahoon Lee,
Chenglin Fan, and Euiwoong Lee, *1.64-Approximation for Chromatic Correlation Clustering via
Chromatic Cluster LP* (`arXiv:2507.15417`):

- Algorithm 5 (`alg:phi1`, `main.tex:773-785`): `conceptualSplit1` producing `Φ₁*` with
  `obj(Φ₁*) ≤ (1 / (1 - 4ε)) * obj(Φ*)`, `Φ₁* ≤ Φ^p`, and the non-splitting guarantee.
- Both color-specific normalized weights (`colorWeight`, `colorDeg`, `main.tex:762`) and the
  Case-1 repaired color-blind positive weights (`posWeight`, `posDeg`, `admissibleN1`,
  `isAdmissibleEdge`, `admissibleN2`, `admissibleEdges`; see `PreclusteringCounterexamples.lean`
  and `README.md` `## Formalization Notes` for the color-specific counterexamples to Lemmas 70 and
  72).
- Repaired Lemmas 70, 72, and 74 (`main.tex:794-834`), plus Theorem `thm:preclustering`
  (`main.tex:649-657`).
-/

public section

namespace Papers.arxiv_2507_15417

/-! ### Atom splitting (`main.tex:782`) -/

/-- Split a subset `K : Finset V` away from all vertices outside `K` (`main.tex:782`). -/
def splitAtom {V L : Type*} [DecidableEq V] (Φ : ChromaticClustering V L) (K : Finset V) :
    ChromaticClustering V L where
  val u v :=
    if (u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K) then CCCLabel.neg else Φ.val u v
  symm u v := by
    have h : ((u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K)) ↔ ((v ∈ K ∧ u ∉ K) ∨ (v ∉ K ∧ u ∈ K)) := by
      tauto
    simp only [h, Φ.symm u v]
  eq_diag_iff u v := by
    by_cases huv : u = v
    · subst huv; simp
    · split_ifs
      · simp [huv]
      · exact Φ.eq_diag_iff u v
  color_trans u v c h w hwu hwv := by
    by_cases hcross : (u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K)
    · rw [ite_eq_left hcross] at h; cases h
    · rw [ite_eq_right hcross] at h
      have hsame_mem : (u ∈ K ↔ v ∈ K) := by tauto
      by_cases hw : w ∈ K
      · by_cases hu : u ∈ K
        · have hv : v ∈ K := hsame_mem.1 hu
          simp only [hu, hv, hw, not_true_eq_false, and_false]
          exact Φ.color_trans u v c h w hwu hwv
        · have hv : v ∉ K := fun hv ↦ hu (hsame_mem.2 hv)
          simp [hu, hv, hw]
      · by_cases hu : u ∈ K
        · have hv : v ∈ K := hsame_mem.1 hu
          simp [hu, hv, hw]
        · have hv : v ∉ K := fun hv ↦ hu (hsame_mem.2 hv)
          simp only [hu, hv, hw, false_and]
          exact Φ.color_trans u v c h w hwu hwv

/-- Value of `splitAtom Φ K` on any pair `(u, v)`. -/
theorem splitAtom_val {V L : Type*} [DecidableEq V] (Φ : ChromaticClustering V L) (K : Finset V)
    (u v : V) :
    (splitAtom Φ K).val u v =
      if (u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K) then CCCLabel.neg else Φ.val u v := by
  unfold splitAtom
  rfl

/-- `Φ ≤ splitAtom Φ K` always. -/
theorem le_splitAtom {V L : Type*} [DecidableEq V] (Φ : ChromaticClustering V L) (K : Finset V) :
    Φ ≤ splitAtom Φ K := by
  rw [ChromaticClustering.le_iff]
  intro u v
  change Φ.val u v ≤ if (u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K) then CCCLabel.neg else Φ.val u v
  split_ifs
  · exact CCCLabel.le_neg _
  · exact le_rfl

section Preclustering

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]

/-- If `Φ ≤ Φp` and `K ∈ Φp.clusters`, then `splitAtom Φ K ≤ Φp`. -/
theorem splitAtom_le_of_mem_clusters {Φ Φp : ChromaticClustering V L} (hle : Φ ≤ Φp)
    {K : Finset V} (hK : K ∈ Φp.clusters) : splitAtom Φ K ≤ Φp := by
  rw [ChromaticClustering.le_iff] at hle ⊢
  intro u v
  change (if (u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K) then CCCLabel.neg else Φ.val u v) ≤ Φp.val u v
  split_ifs with hcross
  · have hneg : Φp.val u v = CCCLabel.neg := by
      rcases (Φp.mem_clusters_iff K).1 hK with ⟨w, hw⟩
      rcases hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · by_contra hne
        have : v ∈ Φp.clusterOf u := (Φp.mem_clusterOf u v).2 ((Φp.sameCluster_iff u v).2 hne)
        rw [Φp.clusterOf_eq_of_mem (hw.symm ▸ hu), hw] at this; exact hv this
      · by_contra hne
        have : u ∈ Φp.clusterOf v :=
          (Φp.mem_clusterOf v u).2 ((Φp.sameCluster_iff v u).2 (by rwa [Φp.symm]))
        rw [Φp.clusterOf_eq_of_mem (hw.symm ▸ hv), hw] at this; exact hu this
    rw [hneg]
  · exact hle u v

/-- Number of ordered co-cluster pairs `(u, v)` (`u ≠ v`) in `Φ`, used as termination measure. -/
def coClusterCount (Φ : ChromaticClustering V L) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ p.1 ≠ p.2 ∧ Φ.sameCluster p.1 p.2).card

/-- Splitting a strict sub-atom `K ⊂neq Φ.clusterOf u` strictly decreases `coClusterCount`. -/
theorem coClusterCount_splitAtom_lt {Φ : ChromaticClustering V L} {K : Finset V}
    (hstrict : ∃ u ∈ K, ∃ v ∉ K, Φ.sameCluster u v) :
    coClusterCount (splitAtom Φ K) < coClusterCount Φ := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.1, ?_⟩
    rw [ChromaticClustering.sameCluster_iff] at hp ⊢
    intro hneg
    apply hp.2
    change (if (p.1 ∈ K ∧ p.2 ∉ K) ∨ (p.1 ∉ K ∧ p.2 ∈ K) then CCCLabel.neg else Φ.val p.1 p.2) = _
    split_ifs <;> simp [hneg]
  · intro heq
    rcases hstrict with ⟨u, hu, v, hv, hsame⟩
    have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
    have hmem : (u, v) ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : V × V ↦ p.1 ≠ p.2 ∧ Φ.sameCluster p.1 p.2) :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ u, Finset.mem_univ v⟩, huv, hsame⟩
    rw [← heq] at hmem
    have hsame' := (Finset.mem_filter.1 hmem).2.2
    rw [ChromaticClustering.sameCluster_iff] at hsame'
    exact hsame' (by change (if (u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K) then CCCLabel.neg
      else Φ.val u v) = CCCLabel.neg; simp [hu, hv])

/-! ### Algorithm 5: Conceptual Construction of Near-Optimal Clustering - 1 (`main.tex:773-785`) -/

/-- Split condition of Algorithm 5 (`alg:phi1`, `main.tex:780-781`) for atom `K` in `Φ₁`. -/
def canSplit1 (φ : CCCInstance V L) (Φp Φ₁ : ChromaticClustering V L) (ε : ℝ) (K : Finset V) :
    Prop :=
  K ∈ Φp.clusters ∧ (∃ u ∈ K, ∃ v ∉ K, Φ₁.sameCluster u v) ∧
    ∑ u ∈ K, ((d0K K (φ.row u) ((splitAtom Φ₁ K).row u) : ℝ) -
      (d0K K (φ.row u) (Φ₁.row u) : ℝ)) ≤
      2 * ε * ∑ u ∈ K, (d0K K (φ.row u) ((splitAtom Φ₁ K).row u) : ℝ)

/-- Characterization of the Algorithm 5 split predicate `canSplit1`. -/
theorem canSplit1_iff (φ : CCCInstance V L) (Φp Φ₁ : ChromaticClustering V L) (ε : ℝ)
    (K : Finset V) :
    canSplit1 φ Φp Φ₁ ε K ↔
      K ∈ Φp.clusters ∧ (∃ u ∈ K, ∃ v ∉ K, Φ₁.sameCluster u v) ∧
        ∑ u ∈ K, ((d0K K (φ.row u) ((splitAtom Φ₁ K).row u) : ℝ) -
          (d0K K (φ.row u) (Φ₁.row u) : ℝ)) ≤
          2 * ε * ∑ u ∈ K, (d0K K (φ.row u) ((splitAtom Φ₁ K).row u) : ℝ) := by
  unfold canSplit1; exact Iff.rfl

/-- Algorithm 5 (`alg:phi1`, `main.tex:773-785`): iteratively splits atoms `K ∈ Φp.clusters`
satisfying `canSplit1` until no such atom remains. -/
noncomputable def conceptualSplit1 (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (ε : ℝ)
    (Φ₁ : ChromaticClustering V L) : ChromaticClustering V L :=
  @dite _ (∃ K : Finset V, canSplit1 φ Φp Φ₁ ε K) (Classical.propDecidable _)
    (fun h ↦ conceptualSplit1 φ Φp ε (splitAtom Φ₁ h.choose))
    (fun _ ↦ Φ₁)
termination_by coClusterCount Φ₁
decreasing_by exact coClusterCount_splitAtom_lt h.choose_spec.2.1

/-- Algorithm 5 returns `Φ₁` unchanged when no atom satisfies `canSplit1`. -/
theorem conceptualSplit1_eq_self_of_no_split (φ : CCCInstance V L)
    (Φp Φ₁ : ChromaticClustering V L) (ε : ℝ)
    (hno : ∀ K, ¬ canSplit1 φ Φp Φ₁ ε K) :
    conceptualSplit1 φ Φp ε Φ₁ = Φ₁ := by
  have hnot : ¬ ∃ K : Finset V, canSplit1 φ Φp Φ₁ ε K := by
    push Not; exact hno
  unfold conceptualSplit1
  rw [dite_eq_right hnot]

/-- Core invariants of Algorithm 5 (`alg:phi1`, `main.tex:772-785`). -/
private theorem conceptualSplit1_spec (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    {ε : ℝ} (hε0 : 0 ≤ ε) (Φ₁ : ChromaticClustering V L) (hle : Φ₁ ≤ Φp) :
    let Φ_out := conceptualSplit1 φ Φp ε Φ₁
    Φ₁ ≤ Φ_out ∧ Φ_out ≤ Φp ∧ (∀ K, ¬ canSplit1 φ Φp Φ_out ε K) ∧
      (obj φ Φ_out : ℝ) - (obj φ Φ₁ : ℝ) ≤
        ε * ∑ u : V,
          if Φ_out.clusterOf u = Φp.clusterOf u ∧ Φ₁.clusterOf u ≠ Φp.clusterOf u then
            (d0K (Φp.clusterOf u) (φ.row u) (Φ_out.row u) : ℝ)
          else 0 := by
  classical
  induction hm : coClusterCount Φ₁ using Nat.strong_induction_on generalizing Φ₁ with
  | ind m ih =>
    by_cases h : ∃ K : Finset V, canSplit1 φ Φp Φ₁ ε K
    · set K := h.choose
      have hK : canSplit1 φ Φp Φ₁ ε K := h.choose_spec
      set Φ₂ := splitAtom Φ₁ K
      have hlt : coClusterCount Φ₂ < m := hm ▸ coClusterCount_splitAtom_lt hK.2.1
      have hle2 : Φ₂ ≤ Φp := splitAtom_le_of_mem_clusters hle hK.1
      have hstep_eq : conceptualSplit1 φ Φp ε Φ₁ = conceptualSplit1 φ Φp ε Φ₂ := by
        rw [conceptualSplit1, dite_eq_left h]
      rcases ih _ hlt Φ₂ hle2 rfl with ⟨h2_le, hout_le, hno, hcost2⟩
      rw [← hstep_eq] at h2_le hout_le hno hcost2
      set Φ_out := conceptualSplit1 φ Φp ε Φ₁
      have h1_le : Φ₁ ≤ Φ_out := (le_splitAtom Φ₁ K).trans h2_le
      have hKp_of_mem : ∀ u ∈ K, Φp.clusterOf u = K := by
        intro u hu
        rcases (Φp.mem_clusters_iff K).1 hK.1 with ⟨w, hw⟩
        exact (Φp.clusterOf_eq_of_mem (hw.symm ▸ hu)).trans hw
      have hK_cl2 : ∀ u ∈ K, Φ₂.clusterOf u = K := by
        intro u hu
        ext v
        rw [Φ₂.mem_clusterOf, Φ₂.sameCluster_iff]
        change (if (u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K) then CCCLabel.neg else Φ₁.val u v) ≠
          CCCLabel.neg ↔ v ∈ K
        by_cases hv : v ∈ K
        · simp only [hu, hv, not_true_eq_false, and_false, false_and, or_self, ↓reduceIte, iff_true]
          have hKp : Φp.clusterOf u = K := hKp_of_mem u hu
          have hsamep : Φp.val u v ≠ CCCLabel.neg :=
            (Φp.sameCluster_iff u v).1 ((Φp.mem_clusterOf u v).1 (hKp.symm ▸ hv))
          intro hneg
          have hle_uv := (ChromaticClustering.le_iff Φ₁ Φp).1 hle u v
          rw [hneg] at hle_uv
          exact hsamep (le_antisymm (CCCLabel.le_neg _) hle_uv)
        · simp [hu, hv]
      have hK_row_out : ∀ u ∈ K, Φ_out.row u = Φ₂.row u ∧ Φ_out.clusterOf u = K ∧
          Φp.clusterOf u = K ∧ Φ₁.clusterOf u ≠ K := by
        intro u hu
        have hKp : Φp.clusterOf u = K := hKp_of_mem u hu
        have hrow : Φ_out.row u = Φ₂.row u := by
          funext v
          change Φ_out.val u v = Φ₂.val u v
          have h1 := (ChromaticClustering.le_iff Φ₂ Φ_out).1 h2_le u v
          have h2 := (ChromaticClustering.le_iff Φ_out Φp).1 hout_le u v
          by_cases hv : v ∈ K
          · by_cases huv : u = v
            · subst huv; simp
            · have h2_le_p := (ChromaticClustering.le_iff Φ₂ Φp).1 hle2 u v
              have hval_p_ne : Φp.val u v ≠ CCCLabel.neg :=
                (Φp.sameCluster_iff u v).1 ((Φp.mem_clusterOf u v).1 (hKp.symm ▸ hv))
              cases hp : Φp.val u v with
              | diag => exact absurd hp (Φp.val_ne_diag huv)
              | neg => exact absurd hp hval_p_ne
              | color c =>
                rw [hp, CCCLabel.le_color_iff] at h2 h2_le_p
                have h2_eq : Φ₂.val u v = CCCLabel.color c :=
                  h2_le_p.resolve_left (Φ₂.val_ne_diag huv)
                have ho_eq : Φ_out.val u v = CCCLabel.color c :=
                  h2.resolve_left (Φ_out.val_ne_diag huv)
                rw [ho_eq, h2_eq]
          · have h2_neg : Φ₂.val u v = CCCLabel.neg := by
              change (if (u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K) then CCCLabel.neg else Φ₁.val u v) = _
              simp [hu, hv]
            rw [h2_neg] at h1 ⊢
            exact le_antisymm (CCCLabel.le_neg _) h1
        have hcl_out : Φ_out.clusterOf u = K := by
          rw [← hK_cl2 u hu]
          ext v
          simp only [ChromaticClustering.mem_clusterOf, ChromaticClustering.sameCluster_iff]
          exact iff_of_eq (congrArg (· ≠ CCCLabel.neg) (congrFun hrow v))
        have hcl1_ne : Φ₁.clusterOf u ≠ K := by
          rcases hK.2.1 with ⟨u', hu'K, v', hv'K, hsame'⟩
          intro heq
          have h1u' : Φ₁.clusterOf u' = Φ₁.clusterOf u := by
            have hsame_uu' : Φ₁.sameCluster u u' := by
              have h2same : Φ₂.sameCluster u u' := by
                rw [← Φ₂.mem_clusterOf, hK_cl2 u hu]; exact hu'K
              rw [Φ₁.sameCluster_iff]
              intro hneg
              have := (ChromaticClustering.le_iff Φ₁ Φ₂).1 (le_splitAtom Φ₁ K) u u'
              rw [hneg] at this
              exact ((Φ₂.sameCluster_iff u u').1 h2same) (le_antisymm (CCCLabel.le_neg _) this)
            exact (Φ₁.clusterOf_eq_of_mem ((Φ₁.mem_clusterOf u u').2 hsame_uu'))
          have : v' ∈ Φ₁.clusterOf u' := (Φ₁.mem_clusterOf u' v').2 hsame'
          rw [h1u', heq] at this
          exact hv'K this
        exact ⟨hrow, hcl_out, hKp, hcl1_ne⟩
      have hdiff12 : ∀ a b, Φ₂.val a b ≠ Φ₁.val a b → a ∈ K ∨ b ∈ K := by
        intro a b hne
        by_contra hnot; push Not at hnot
        apply hne
        change (if (a ∈ K ∧ b ∉ K) ∨ (a ∉ K ∧ b ∈ K) then CCCLabel.neg else Φ₁.val a b) = _
        simp [hnot.1, hnot.2]
      have hstep_cost : (obj φ Φ₂ : ℝ) - (obj φ Φ₁ : ℝ) ≤
          ε * ∑ u ∈ K, (d0K K (φ.row u) (Φ_out.row u) : ℝ) := by
        have hobj_eq := obj_sub_obj_of_diff_subset φ Φ₂ Φ₁ K hdiff12
        have hsum_eq : (∑ u ∈ K, (d0K K (φ.row u) (Φ₂.row u) : ℝ)) =
            ∑ u ∈ K, (d0K K (φ.row u) (Φ_out.row u) : ℝ) :=
          Finset.sum_congr rfl fun u hu ↦ by rw [(hK_row_out u hu).1]
        have hsplit_ineq : ∑ u ∈ K, ((d0K K (φ.row u) (Φ₂.row u) : ℝ) -
            (d0K K (φ.row u) (Φ₁.row u) : ℝ)) ≤
            2 * ε * ∑ u ∈ K, (d0K K (φ.row u) (Φ₂.row u) : ℝ) := hK.2.2
        rw [hobj_eq, ← hsum_eq]
        linarith
      have hind_le :
          (∑ u ∈ K, (d0K K (φ.row u) (Φ_out.row u) : ℝ)) +
          (∑ u : V, if Φ_out.clusterOf u = Φp.clusterOf u ∧ Φ₂.clusterOf u ≠ Φp.clusterOf u then
            (d0K (Φp.clusterOf u) (φ.row u) (Φ_out.row u) : ℝ) else 0) ≤
          ∑ u : V, if Φ_out.clusterOf u = Φp.clusterOf u ∧ Φ₁.clusterOf u ≠ Φp.clusterOf u then
            (d0K (Φp.clusterOf u) (φ.row u) (Φ_out.row u) : ℝ) else 0 := by
        have hK_as_univ : (∑ u ∈ K, (d0K K (φ.row u) (Φ_out.row u) : ℝ)) =
            ∑ u : V, if u ∈ K then (d0K (Φp.clusterOf u) (φ.row u) (Φ_out.row u) : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.sum_congr rfl fun u hu ↦ by rw [(hK_row_out u hu).2.2.1]
        rw [hK_as_univ, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        by_cases huK : u ∈ K
        · rcases hK_row_out u huK with ⟨_, hcl_out, hKp, hcl1_ne⟩
          have hcl2_eq : Φ₂.clusterOf u = Φp.clusterOf u := (hK_cl2 u huK).trans hKp.symm
          simp [huK, hcl_out, hKp, hcl1_ne, hcl2_eq]
        · rw [ite_eq_right huK, zero_add]
          by_cases h2c : Φ_out.clusterOf u = Φp.clusterOf u ∧ Φ₂.clusterOf u ≠ Φp.clusterOf u
          · have h1c : Φ₁.clusterOf u ≠ Φp.clusterOf u := by
              intro h1eq
              apply h2c.2
              ext v
              simp only [ChromaticClustering.mem_clusterOf, ChromaticClustering.sameCluster_iff]
              constructor
              · intro h2ne hp_neg
                have h1_neg : Φ₁.val u v = CCCLabel.neg := by
                  by_contra h1ne
                  have : v ∈ Φ₁.clusterOf u :=
                    (Φ₁.mem_clusterOf u v).2 ((Φ₁.sameCluster_iff u v).2 h1ne)
                  rw [h1eq, Φp.mem_clusterOf, Φp.sameCluster_iff] at this
                  exact this hp_neg
                have h12 := (ChromaticClustering.le_iff Φ₁ Φ₂).1 (le_splitAtom Φ₁ K) u v
                rw [h1_neg] at h12
                exact h2ne (le_antisymm (CCCLabel.le_neg _) h12)
              · intro hp_ne
                have hv_notK : v ∉ K := by
                  intro hvK
                  have hv_cl : Φp.clusterOf v = K := hKp_of_mem v hvK
                  have hu_in : u ∈ Φp.clusterOf v :=
                    (Φp.mem_clusterOf v u).2 ((Φp.sameCluster_iff v u).2 (by rwa [Φp.symm]))
                  rw [hv_cl] at hu_in; exact huK hu_in
                have h1ne : Φ₁.val u v ≠ CCCLabel.neg := by
                  have : v ∈ Φp.clusterOf u :=
                    (Φp.mem_clusterOf u v).2 ((Φp.sameCluster_iff u v).2 hp_ne)
                  rw [← h1eq, Φ₁.mem_clusterOf, Φ₁.sameCluster_iff] at this
                  exact this
                change (if (u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K) then CCCLabel.neg else Φ₁.val u v) ≠ _
                simp [huK, hv_notK, h1ne]
            rw [ite_eq_left h2c, ite_eq_left ⟨h2c.1, h1c⟩]
          · rw [ite_eq_right h2c]
            split_ifs <;> positivity
      refine ⟨h1_le, hout_le, hno, ?_⟩
      have := mul_le_mul_of_nonneg_left hind_le hε0
      linarith
    · have hbase : conceptualSplit1 φ Φp ε Φ₁ = Φ₁ := by
        rw [conceptualSplit1, dite_eq_right h]
      rw [hbase]
      push Not at h
      refine ⟨le_rfl, hle, h, ?_⟩
      simp

/-- Cost and structural guarantees of Algorithm 5 (`alg:phi1`, `main.tex:772-785`):
for `0 ≤ ε < 1 / 4` and `Φ₁ ≤ Φp`, `Φ₁* := conceptualSplit1 φ Φp ε Φ₁` satisfies
`Φ₁* ≤ Φp`, no split condition holds, and `(1 - 4 ε) * obj(Φ₁*) ≤ obj(Φ₁)`. -/
theorem conceptualSplit1_properties (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    {ε : ℝ} (hε0 : 0 ≤ ε) (Φ₁ : ChromaticClustering V L) (hle : Φ₁ ≤ Φp) :
    let Φ₁star := conceptualSplit1 φ Φp ε Φ₁
    Φ₁ ≤ Φ₁star ∧ Φ₁star ≤ Φp ∧ (∀ K, ¬ canSplit1 φ Φp Φ₁star ε K) ∧
      (1 - 4 * ε) * (obj φ Φ₁star : ℝ) ≤ (obj φ Φ₁ : ℝ) := by
  rcases conceptualSplit1_spec φ Φp hε0 Φ₁ hle with ⟨h1, h2, h3, hcost⟩
  set Φ₁star := conceptualSplit1 φ Φp ε Φ₁
  refine ⟨h1, h2, h3, ?_⟩
  have hsum_le : (∑ u : V,
      if Φ₁star.clusterOf u = Φp.clusterOf u ∧ Φ₁.clusterOf u ≠ Φp.clusterOf u then
        (d0K (Φp.clusterOf u) (φ.row u) (Φ₁star.row u) : ℝ) else 0) ≤
      4 * (obj φ Φ₁star : ℝ) := by
    calc (∑ u : V,
          if Φ₁star.clusterOf u = Φp.clusterOf u ∧ Φ₁.clusterOf u ≠ Φp.clusterOf u then
            (d0K (Φp.clusterOf u) (φ.row u) (Φ₁star.row u) : ℝ) else 0)
        ≤ ∑ u : V, 2 * (d0 (φ.row u) (Φ₁star.row u) : ℝ) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          split_ifs
          · exact_mod_cast d0K_le_two_mul_d0 (Φp.clusterOf u) (φ.row u) (Φ₁star.row u)
          · positivity
      _ = 2 * ∑ u : V, (d0 (φ.row u) (Φ₁star.row u) : ℝ) := by rw [← Finset.mul_sum]
      _ = 4 * (obj φ Φ₁star : ℝ) := by rw [obj_eq_half_sum_d0]; ring
  have := mul_le_mul_of_nonneg_left hsum_le hε0
  linarith

/-! ### Normalized weights and admissible edges (`main.tex:761-793`) -/

/-- Color-specific normalized edge weight `w_{uv}^c` (`main.tex:762`). -/
noncomputable def colorWeight (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    (c : L) (u v : V) : ℝ :=
  let Ku := Φp.clusterOf u
  let Kv := Φp.clusterOf v
  (((Ku ×ˢ Kv).filter fun p ↦ φ.edge p.1 p.2 = CCCLabel.color c).card : ℝ) /
    ((Ku.card : ℝ) * (Kv.card : ℝ))

omit [DecidableEq V] in
/-- Expansion of `colorWeight`. -/
theorem colorWeight_eq (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (c : L) (u v : V) :
    colorWeight φ Φp c u v =
      (((Φp.clusterOf u ×ˢ Φp.clusterOf v).filter
          fun p ↦ φ.edge p.1 p.2 = CCCLabel.color c).card : ℝ) /
        (((Φp.clusterOf u).card : ℝ) * ((Φp.clusterOf v).card : ℝ)) := by
  unfold colorWeight; rfl

/-- Color-specific normalized degree `w_u^c` (`main.tex:762`). -/
noncomputable def colorDeg (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    (c : L) (u : V) : ℝ :=
  (∑ v ∈ Finset.univ \ Φp.clusterOf u, colorWeight φ Φp c u v) +
    if Φp.clusterLabel u ≤ CCCLabel.color c then ((Φp.clusterOf u).card : ℝ) else 0

/-- Expansion of `colorDeg`. -/
theorem colorDeg_eq (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (c : L) (u : V) :
    colorDeg φ Φp c u =
      (∑ v ∈ Finset.univ \ Φp.clusterOf u, colorWeight φ Φp c u v) +
        if Φp.clusterLabel u ≤ CCCLabel.color c then ((Φp.clusterOf u).card : ℝ) else 0 := by
  unfold colorDeg; rfl

/-- Case-1 repaired color-blind normalized positive edge weight `w̃_{uv}`:
`1` if `K_u = K_v`, and `|{(x, y) ∈ K_u × K_v | φ(x, y) ≠ γ}| / (|K_u| |K_v|)` if `K_u ≠ K_v`.
See `PreclusteringCounterexamples.lean` and `README.md` `## Formalization Notes` for why color-blind
weights are required for Lemmas 70 and 72 when `|L| ≥ 2`. -/
noncomputable def posWeight (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    (u v : V) : ℝ :=
  let Ku := Φp.clusterOf u
  let Kv := Φp.clusterOf v
  if Ku = Kv then 1
  else (((Ku ×ˢ Kv).filter fun p ↦ φ.edge p.1 p.2 ≠ CCCLabel.neg).card : ℝ) /
    ((Ku.card : ℝ) * (Kv.card : ℝ))

/-- Color-blind normalized positive degree `w̃_u := ∑_{v ∈ V} w̃_{uv}`. -/
noncomputable def posDeg (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (u : V) : ℝ :=
  ∑ v : V, posWeight φ Φp u v

/-- `posWeight` lies in `[0, 1]`. -/
theorem posWeight_mem_Icc (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (u v : V) :
    posWeight φ Φp u v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold posWeight
  dsimp only
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · have hpos : (0 : ℝ) < ((Φp.clusterOf u).card : ℝ) * ((Φp.clusterOf v).card : ℝ) :=
      mul_pos (Nat.cast_pos.2 (Φp.clusterOf_nonempty u).card_pos)
        (Nat.cast_pos.2 (Φp.clusterOf_nonempty v).card_pos)
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 ?_⟩
    have hle : ((Φp.clusterOf u ×ˢ Φp.clusterOf v).filter
        fun p ↦ φ.edge p.1 p.2 ≠ CCCLabel.neg).card ≤
        (Φp.clusterOf u ×ˢ Φp.clusterOf v).card := Finset.card_filter_le _ _
    rw [Finset.card_product] at hle
    exact_mod_cast hle

/-- `posWeight` is symmetric in `u` and `v`. -/
theorem posWeight_symm (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (u v : V) :
    posWeight φ Φp u v = posWeight φ Φp v u := by
  unfold posWeight
  dsimp only
  by_cases heq : Φp.clusterOf u = Φp.clusterOf v
  · rw [ite_eq_left heq, ite_eq_left heq.symm]
  · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]
    congr 1
    · congr 1
      refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [φ.symm]; exact hp.2⟩
      · intro _ _ _ _ h; exact Prod.swap_injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨p.swap, by simp [hp.1.1, hp.1.2, φ.symm, hp.2], Prod.swap_swap p⟩
    · ring

/-- `posWeight` depends only on the atoms `K_u, K_v`. -/
theorem posWeight_congr_atom (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    {u u' v v' : V} (hu : Φp.clusterOf u = Φp.clusterOf u')
    (hv : Φp.clusterOf v = Φp.clusterOf v') :
    posWeight φ Φp u v = posWeight φ Φp u' v' := by
  simp only [posWeight, hu, hv]

/-- `posWeight u v = 1` when `v ∈ Φp.clusterOf u`. -/
theorem posWeight_eq_one_of_mem (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    {u v : V} (hv : v ∈ Φp.clusterOf u) : posWeight φ Φp u v = 1 := by
  unfold posWeight
  dsimp only
  rw [ite_eq_left (Φp.clusterOf_eq_of_mem hv).symm]

/-- Atom-level identity for a union of atoms `S`: for any atom `K := Φp.clusterOf u`,
`|K| * ∑_{v ∈ S \ K} w̃_{uv} = |{(x, y) ∈ K × (S \ K) | φ(x, y) ≠ neg}|` whenever `S` is a union
of atoms of `Φp`. -/
theorem card_mul_sum_posWeight_eq (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    (u : V) (S : Finset V) (hS_union : ∀ w ∈ S, Φp.clusterOf w ⊆ S) :
    ((Φp.clusterOf u).card : ℝ) * ∑ v ∈ S \ Φp.clusterOf u, posWeight φ Φp u v =
      ∑ x ∈ Φp.clusterOf u, ∑ y ∈ S \ Φp.clusterOf u,
        if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0 := by
  set Ku := Φp.clusterOf u
  let atoms := Φp.clusters.filter fun Kv ↦ Kv ⊆ S \ Ku
  have hpart_set : S \ Ku = atoms.biUnion id := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, atoms, Finset.mem_filter]
    constructor
    · intro hv
      rcases Finset.mem_sdiff.1 hv with ⟨hvS, hvKu⟩
      refine ⟨Φp.clusterOf v, ⟨(Φp.mem_clusters_iff _).2 ⟨v, rfl⟩, ?_⟩, Φp.self_mem_clusterOf v⟩
      intro w hw
      refine Finset.mem_sdiff.2 ⟨hS_union v hvS hw, fun hwKu ↦ hvKu ?_⟩
      have h1 : Φp.clusterOf w = Φp.clusterOf v := Φp.clusterOf_eq_of_mem hw
      have h2 : Φp.clusterOf w = Ku := Φp.clusterOf_eq_of_mem hwKu
      rw [← h2, h1]; exact Φp.self_mem_clusterOf v
    · rintro ⟨Kv, ⟨_, hsub⟩, hvKv⟩
      exact hsub hvKv
  have hpair_disj : (atoms : Set (Finset V)).PairwiseDisjoint id := by
    intro C₁ h₁ C₂ h₂ hne
    rcases (Φp.mem_clusters_iff C₁).1 (Finset.mem_filter.1 h₁).1 with ⟨a, rfl⟩
    rcases (Φp.mem_clusters_iff C₂).1 (Finset.mem_filter.1 h₂).1 with ⟨b, rfl⟩
    rcases Φp.clusterOf_disjoint_or_eq a b with heq | hdisj
    · exact absurd heq hne
    · exact hdisj
  have hKu_pos : (Ku.card : ℝ) ≠ 0 := (Nat.cast_pos.2 (Φp.clusterOf_nonempty u).card_pos).ne'
  rw [hpart_set, Finset.sum_biUnion hpair_disj, Finset.mul_sum]
  have hrhs : (∑ x ∈ Ku, ∑ y ∈ atoms.biUnion id, if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0) =
      ∑ Kv ∈ atoms, ∑ x ∈ Ku, ∑ y ∈ Kv, if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0 := by
    simp_rw [Finset.sum_biUnion hpair_disj]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun Kv hKv ↦ ?_
  have hKv_mem : Kv ∈ Φp.clusters := (Finset.mem_filter.1 hKv).1
  have hKv_sub : Kv ⊆ S \ Ku := (Finset.mem_filter.1 hKv).2
  have hKv_ne : Kv.Nonempty := Φp.nonempty_of_mem_clusters hKv_mem
  have hKv_pos : (Kv.card : ℝ) ≠ 0 := (Nat.cast_pos.2 hKv_ne.card_pos).ne'
  have hKu_ne_Kv : Ku ≠ Kv := by
    intro heq
    rcases hKv_ne with ⟨w, hw⟩
    exact (Finset.mem_sdiff.1 (hKv_sub hw)).2 (heq ▸ hw)
  have hterm : ∀ v ∈ Kv, posWeight φ Φp u v =
      (((Ku ×ˢ Kv).filter fun p ↦ φ.edge p.1 p.2 ≠ CCCLabel.neg).card : ℝ) /
        ((Ku.card : ℝ) * (Kv.card : ℝ)) := by
    intro v hv
    have hKv_eq : Φp.clusterOf v = Kv := by
      rcases (Φp.mem_clusters_iff Kv).1 hKv_mem with ⟨w, rfl⟩
      exact Φp.clusterOf_eq_of_mem hv
    unfold posWeight
    simp only [Ku, hKv_eq, ite_eq_right hKu_ne_Kv]
  dsimp only [id]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : (((Ku ×ˢ Kv).filter fun p ↦ φ.edge p.1 p.2 ≠ CCCLabel.neg).card : ℝ) =
      ∑ x ∈ Ku, ∑ y ∈ Kv, if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  rw [hcard_eq]
  field_simp [hKu_pos, hKv_pos]

/-- `|K_u| ≤ posDeg φ Φp u` for every vertex `u`. -/
theorem card_le_posDeg (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (u : V) :
    ((Φp.clusterOf u).card : ℝ) ≤ posDeg φ Φp u := by
  have hsplit : posDeg φ Φp u =
      (∑ v ∈ Φp.clusterOf u, posWeight φ Φp u v) +
      ∑ v ∈ Finset.univ \ Φp.clusterOf u, posWeight φ Φp u v := by
    unfold posDeg
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ (Φp.clusterOf u))]
  have h1 : (∑ v ∈ Φp.clusterOf u, posWeight φ Φp u v) = ((Φp.clusterOf u).card : ℝ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ posWeight_eq_one_of_mem φ Φp hv,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : 0 ≤ ∑ v ∈ Finset.univ \ Φp.clusterOf u, posWeight φ Φp u v :=
    Finset.sum_nonneg fun v _ ↦ (posWeight_mem_Icc φ Φp u v).1
  linarith

/-- Exact formula `posDeg u - |K_u| = ∑_{v ∉ K_u} posWeight u v`. -/
theorem posDeg_sub_card (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (u : V) :
    posDeg φ Φp u - ((Φp.clusterOf u).card : ℝ) =
      ∑ v ∈ Finset.univ \ Φp.clusterOf u, posWeight φ Φp u v := by
  have hsplit : posDeg φ Φp u =
      (∑ v ∈ Φp.clusterOf u, posWeight φ Φp u v) +
      ∑ v ∈ Finset.univ \ Φp.clusterOf u, posWeight φ Φp u v := by
    unfold posDeg
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ (Φp.clusterOf u))]
  have h1 : (∑ v ∈ Φp.clusterOf u, posWeight φ Φp u v) = ((Φp.clusterOf u).card : ℝ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ posWeight_eq_one_of_mem φ Φp hv,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- Global degree-excess bound: `∑_{u ∈ V} (w̃_u - |K_u|) ≤ 2 * obj(Φ^p)`. -/
theorem sum_posDeg_sub_card_le (φ : CCCInstance V L) (Φp : ChromaticClustering V L) :
    ∑ u : V, (posDeg φ Φp u - ((Φp.clusterOf u).card : ℝ)) ≤ 2 * (obj φ Φp : ℝ) := by
  have hpart : (∑ u : V, (posDeg φ Φp u - ((Φp.clusterOf u).card : ℝ))) =
      ∑ K ∈ Φp.clusters, ∑ u ∈ K, (posDeg φ Φp u - ((Φp.clusterOf u).card : ℝ)) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
      exact ⟨Φp.clusterOf u, (Φp.mem_clusters_iff _).2 ⟨u, rfl⟩, Φp.self_mem_clusterOf u⟩
    · intro C₁ h₁ C₂ h₂ hne
      rcases (Φp.mem_clusters_iff C₁).1 h₁ with ⟨a, rfl⟩
      rcases (Φp.mem_clusters_iff C₂).1 h₂ with ⟨b, rfl⟩
      rcases Φp.clusterOf_disjoint_or_eq a b with heq | hdisj
      · exact absurd heq hne
      · exact hdisj
  have hpart_d0 : (2 * (obj φ Φp : ℝ)) =
      ∑ K ∈ Φp.clusters, ∑ x ∈ K, (d0 (φ.row x) (Φp.row x) : ℝ) := by
    rw [obj_eq_half_sum_d0, ← Finset.sum_biUnion]
    · ring_nf; congr 1; ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
      exact ⟨Φp.clusterOf u, (Φp.mem_clusters_iff _).2 ⟨u, rfl⟩, Φp.self_mem_clusterOf u⟩
    · intro C₁ h₁ C₂ h₂ hne
      rcases (Φp.mem_clusters_iff C₁).1 h₁ with ⟨a, rfl⟩
      rcases (Φp.mem_clusters_iff C₂).1 h₂ with ⟨b, rfl⟩
      rcases Φp.clusterOf_disjoint_or_eq a b with heq | hdisj
      · exact absurd heq hne
      · exact hdisj
  rw [hpart, hpart_d0]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  rcases (Φp.mem_clusters_iff K).1 hK with ⟨u₀, rfl⟩
  have hconst : ∀ u ∈ Φp.clusterOf u₀,
      posDeg φ Φp u - ((Φp.clusterOf u).card : ℝ) =
      posDeg φ Φp u₀ - ((Φp.clusterOf u₀).card : ℝ) := by
    intro u hu
    have hcl := Φp.clusterOf_eq_of_mem hu
    rw [posDeg_sub_card, posDeg_sub_card, hcl]
    exact Finset.sum_congr rfl fun v _ ↦ posWeight_congr_atom φ Φp hcl rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, posDeg_sub_card,
    card_mul_sum_posWeight_eq φ Φp u₀ Finset.univ (fun _ _ ↦ Finset.subset_univ _)]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [d0_eq_sum_ite]
  have hsub :
      (∑ y ∈ Finset.univ \ Φp.clusterOf u₀, if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0) =
      ∑ y ∈ Finset.univ \ Φp.clusterOf u₀, if φ.edge x y ≠ Φp.val x y then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hneg : Φp.val x y = CCCLabel.neg := by
      by_contra hne
      have : y ∈ Φp.clusterOf x := (Φp.mem_clusterOf x y).2 ((Φp.sameCluster_iff x y).2 hne)
      rw [Φp.clusterOf_eq_of_mem hx] at this
      exact (Finset.mem_sdiff.1 hy).2 this
    rw [hneg]
  rw [hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ ↦ by split_ifs <;> norm_num

/-- First-level admissible neighborhood `Ñ_u¹ := {v | ε w̃_v < w̃_u ∧ ε w̃_u < w̃_v}`
(repaired `E¹` from `main.tex:790`). -/
noncomputable def admissibleN1 (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    (ε : ℝ) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    ε * posDeg φ Φp v < posDeg φ Φp u ∧ ε * posDeg φ Φp u < posDeg φ Φp v

/-- Second-level admissible relation `Ẽ²` (repaired `E²` from `main.tex:791`):
`K_u ≠ K_v` and `∑_{p ∈ Ñ_u¹ ∩ Ñ_v¹} w̃_{up} w̃_{vp} > ε (w̃_u + w̃_v)`. -/
def isAdmissibleEdge (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (ε : ℝ)
    (u v : V) : Prop :=
  Φp.clusterOf u ≠ Φp.clusterOf v ∧
    ε * (posDeg φ Φp u + posDeg φ Φp v) <
      ∑ p ∈ admissibleN1 φ Φp ε u ∩ admissibleN1 φ Φp ε v,
        posWeight φ Φp u p * posWeight φ Φp v p

/-- `isAdmissibleEdge` is symmetric in `u` and `v`. -/
theorem isAdmissibleEdge_symm (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (ε : ℝ)
    {u v : V} (h : isAdmissibleEdge φ Φp ε u v) : isAdmissibleEdge φ Φp ε v u := by
  refine ⟨Ne.symm h.1, ?_⟩
  rw [add_comm, Finset.inter_comm]
  simpa [mul_comm] using h.2

/-- Admissible closed neighborhood `Ñ_u² := K_u ∪ {v | isAdmissibleEdge φ Φp ε u v}`
(repaired `N_u^{2;c}` from `main.tex:791, 830`). -/
noncomputable def admissibleN2 (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    (ε : ℝ) (u : V) : Finset V := by
  classical
  exact Φp.clusterOf u ∪ Finset.univ.filter fun v ↦ isAdmissibleEdge φ Φp ε u v

/-- Set of unordered admissible edges `Ẽ²` (`main.tex:651, 791`). -/
noncomputable def admissibleEdges (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    (ε : ℝ) : Finset (Sym2 V) := by
  classical
  exact (Finset.univ.offDiag.image (fun p ↦ s(p.1, p.2))).filter fun e ↦
    Sym2.lift ⟨fun u v ↦ isAdmissibleEdge φ Φp ε u v,
      fun _ _ ↦ propext ⟨isAdmissibleEdge_symm φ Φp ε, isAdmissibleEdge_symm φ Φp ε⟩⟩ e

/-- Core non-splitting bounds on any strict sub-atom `K_u ⊂neq C ∈ Φ₁*.clusters`
(repaired `eq:phi1_lb1` and `eq:phi1_ub1` from `main.tex:806-818`). -/
private theorem nonsplit_atom_bounds (φ : CCCInstance V L) (Φp Φ₁ : ChromaticClustering V L)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hle : Φ₁ ≤ Φp) (hno : ∀ K, ¬ canSplit1 φ Φp Φ₁ ε K)
    {u v : V} {c : L} (hval : Φ₁.val u v = CCCLabel.color c)
    (hne_atom : Φp.clusterOf u ≠ Φp.clusterOf v) :
    2 * ε * posDeg φ Φp u < ((Φ₁.clusterOf u).card : ℝ) ∧
    ((Φ₁.clusterOf u).card : ℝ) / 2 + ε * posDeg φ Φp u <
      ∑ p ∈ Φ₁.clusterOf u, posWeight φ Φp u p := by
  set Ku := Φp.clusterOf u
  set C := Φ₁.clusterOf u
  have hKu_mem : Ku ∈ Φp.clusters := (Φp.mem_clusters_iff _).2 ⟨u, rfl⟩
  have hC_union : ∀ w ∈ C, Φp.clusterOf w ⊆ C := by
    intro w hw x hx
    have hsamep : Φp.sameCluster w x := (Φp.mem_clusterOf w x).1 hx
    have hsame1 : Φ₁.sameCluster w x := by
      rw [Φ₁.sameCluster_iff]
      intro hneg
      have := (ChromaticClustering.le_iff Φ₁ Φp).1 hle w x
      rw [hneg] at this
      exact ((Φp.sameCluster_iff w x).1 hsamep) (le_antisymm (CCCLabel.le_neg _) this)
    exact (Φ₁.mem_clusterOf u x).2 (Φ₁.sameCluster_trans ((Φ₁.mem_clusterOf u w).1 hw) hsame1)
  have hKu_sub_C : Ku ⊆ C := hC_union u (Φ₁.self_mem_clusterOf u)
  have hv_in_C : v ∈ C := (Φ₁.mem_clusterOf u v).2 (by rw [Φ₁.sameCluster_iff, hval]; simp)
  have hv_not_Ku : v ∉ Ku := fun hv ↦ hne_atom (Φp.clusterOf_eq_of_mem hv).symm
  have hstrict : ∃ a ∈ Ku, ∃ b ∉ Ku, Φ₁.sameCluster a b :=
    ⟨u, Φp.self_mem_clusterOf u, v, hv_not_Ku, (Φ₁.mem_clusterOf u v).1 hv_in_C⟩
  have hgt : 2 * ε * ∑ x ∈ Ku, (d0K Ku (φ.row x) ((splitAtom Φ₁ Ku).row x) : ℝ) <
      ∑ x ∈ Ku, ((d0K Ku (φ.row x) ((splitAtom Φ₁ Ku).row x) : ℝ) -
        (d0K Ku (φ.row x) (Φ₁.row x) : ℝ)) := by
    have hnot := hno Ku
    unfold canSplit1 at hnot
    push Not at hnot
    exact hnot hKu_mem hstrict
  have hrhs_lb : 2 * (Ku.card : ℝ) * (posDeg φ Φp u - (Ku.card : ℝ)) ≤
      ∑ x ∈ Ku, (d0K Ku (φ.row x) ((splitAtom Φ₁ Ku).row x) : ℝ) := by
    rw [posDeg_sub_card, mul_assoc,
      card_mul_sum_posWeight_eq φ Φp u Finset.univ (fun _ _ ↦ Finset.subset_univ _),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hx' : x ∈ Ku := hx
    rw [d0K_eq_add_two_mul]
    have hout : (∑ y ∈ Finset.univ \ Ku, if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0) =
        (((Finset.univ \ Ku).filter fun y ↦ φ.edge x y ≠ (splitAtom Φ₁ Ku).val x y).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyK : y ∉ Ku := (Finset.mem_sdiff.1 hy).2
      have hneg : (splitAtom Φ₁ Ku).val x y = CCCLabel.neg := by
        change (if (x ∈ Ku ∧ y ∉ Ku) ∨ (x ∉ Ku ∧ y ∈ Ku) then CCCLabel.neg else Φ₁.val x y) = _
        simp [hx', hyK]
      rw [hneg]; split_ifs <;> simp
    rw [hout]
    push_cast
    change 2 * (((Finset.univ \ Ku).filter
      fun y ↦ φ.edge x y ≠ (splitAtom Φ₁ Ku).val x y).card : ℝ) ≤
      ((Ku.filter fun y ↦ φ.edge x y ≠ (splitAtom Φ₁ Ku).val x y).card : ℝ) +
      2 * (((Finset.univ \ Ku).filter
        fun y ↦ φ.edge x y ≠ (splitAtom Φ₁ Ku).val x y).card : ℝ)
    linarith
  have hC_col : ∀ x ∈ Ku, ∀ y ∈ C \ Ku, Φ₁.val x y = CCCLabel.color c := by
    intro x hx y hy
    have hxC : x ∈ C := hKu_sub_C hx
    have hyC : y ∈ C := (Finset.mem_sdiff.1 hy).1
    have hxy : x ≠ y := fun h ↦ (Finset.mem_sdiff.1 hy).2 (h ▸ hx)
    have hsame_ux : Φ₁.sameCluster u x := (Φ₁.mem_clusterOf u x).1 hxC
    have hsame_xy : Φ₁.sameCluster x y :=
      Φ₁.sameCluster_trans (Φ₁.sameCluster_symm hsame_ux) ((Φ₁.mem_clusterOf u y).1 hyC)
    have huv : u ≠ v := fun h ↦ hv_not_Ku (h ▸ Φp.self_mem_clusterOf u)
    have hlbl_u : Φ₁.clusterLabel u = CCCLabel.color c :=
      (Φ₁.clusterLabel_eq_val huv ((Φ₁.mem_clusterOf u v).1 hv_in_C)).trans hval
    have hlbl_x : Φ₁.clusterLabel x = CCCLabel.color c :=
      (Φ₁.clusterLabel_eq_of_sameCluster hsame_ux).symm.trans hlbl_u
    exact (Φ₁.clusterLabel_eq_val hxy hsame_xy).symm.trans hlbl_x
  have hlhs_ub : ∑ x ∈ Ku, ((d0K Ku (φ.row x) ((splitAtom Φ₁ Ku).row x) : ℝ) -
      (d0K Ku (φ.row x) (Φ₁.row x) : ℝ)) ≤
      4 * (Ku.card : ℝ) * (∑ y ∈ C \ Ku, posWeight φ Φp u y) -
        2 * (Ku.card : ℝ) * ((C \ Ku).card : ℝ) := by
    have hrow_ub : ∀ x ∈ Ku,
        (d0K Ku (φ.row x) ((splitAtom Φ₁ Ku).row x) : ℝ) - (d0K Ku (φ.row x) (Φ₁.row x) : ℝ) ≤
        4 * (∑ y ∈ C \ Ku, if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0) -
          2 * ((C \ Ku).card : ℝ) := by
      intro x hx
      have hK_eq : Ku.filter (fun y ↦ φ.edge x y ≠ (splitAtom Φ₁ Ku).val x y) =
          Ku.filter (fun y ↦ φ.edge x y ≠ Φ₁.val x y) :=
        Finset.filter_congr fun y hy ↦ by
          change (φ.edge x y ≠ if (x ∈ Ku ∧ y ∉ Ku) ∨ (x ∉ Ku ∧ y ∈ Ku) then CCCLabel.neg
            else Φ₁.val x y) ↔ _
          simp [hx, hy]
      rw [d0K_eq_add_two_mul, d0K_eq_add_two_mul]
      change (((Ku.filter (fun y ↦ φ.edge x y ≠ (splitAtom Φ₁ Ku).val x y)).card +
          2 * ((Finset.univ \ Ku).filter
            (fun y ↦ φ.edge x y ≠ (splitAtom Φ₁ Ku).val x y)).card : ℕ) : ℝ) -
        (((Ku.filter (fun y ↦ φ.edge x y ≠ Φ₁.val x y)).card +
          2 * ((Finset.univ \ Ku).filter
            (fun y ↦ φ.edge x y ≠ Φ₁.val x y)).card : ℕ) : ℝ) ≤ _
      rw [hK_eq]
      push_cast
      have hout_eq : ∀ Φx : ChromaticClustering V L,
          (((Finset.univ \ Ku).filter (fun y ↦ φ.edge x y ≠ Φx.val x y)).card : ℝ) =
          ∑ y ∈ Finset.univ \ Ku, if φ.edge x y ≠ Φx.val x y then (1 : ℝ) else 0 := by
        intro Φx; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
      rw [hout_eq (splitAtom Φ₁ Ku), hout_eq Φ₁]
      have hdiff_sub :
          (∑ y ∈ Finset.univ \ Ku, if φ.edge x y ≠ (splitAtom Φ₁ Ku).val x y then (1 : ℝ) else 0) -
          (∑ y ∈ Finset.univ \ Ku, if φ.edge x y ≠ Φ₁.val x y then (1 : ℝ) else 0) ≤
          2 * (∑ y ∈ C \ Ku, if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0) -
            ((C \ Ku).card : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        have hCKsub : C \ Ku ⊆ Finset.univ \ Ku :=
          Finset.sdiff_subset_sdiff (Finset.subset_univ C) Finset.Subset.rfl
        have hzero : ∀ y ∈ Finset.univ \ Ku, y ∉ C \ Ku →
            (if φ.edge x y ≠ (splitAtom Φ₁ Ku).val x y then (1 : ℝ) else 0) -
            (if φ.edge x y ≠ Φ₁.val x y then (1 : ℝ) else 0) = 0 := by
          intro y hy hyCK
          have hyK : y ∉ Ku := (Finset.mem_sdiff.1 hy).2
          have hyC : y ∉ C := fun hyC ↦ hyCK (Finset.mem_sdiff.2 ⟨hyC, hyK⟩)
          have h1_neg : Φ₁.val x y = CCCLabel.neg := by
            by_contra hne
            have : y ∈ Φ₁.clusterOf x := (Φ₁.mem_clusterOf x y).2 ((Φ₁.sameCluster_iff x y).2 hne)
            rw [Φ₁.clusterOf_eq_of_mem (hKu_sub_C hx)] at this; exact hyC this
          have h2_neg : (splitAtom Φ₁ Ku).val x y = CCCLabel.neg := by
            change (if (x ∈ Ku ∧ y ∉ Ku) ∨ (x ∉ Ku ∧ y ∈ Ku) then CCCLabel.neg else Φ₁.val x y) = _
            simp [hx, hyK]
          rw [h1_neg, h2_neg, sub_self]
        rw [← Finset.sum_subset hCKsub hzero]
        calc (∑ y ∈ C \ Ku, ((if φ.edge x y ≠ (splitAtom Φ₁ Ku).val x y then (1 : ℝ) else 0) -
              (if φ.edge x y ≠ Φ₁.val x y then (1 : ℝ) else 0)))
            ≤ ∑ y ∈ C \ Ku, (2 * (if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0) - 1) := by
              refine Finset.sum_le_sum fun y hy ↦ ?_
              have hyK : y ∉ Ku := (Finset.mem_sdiff.1 hy).2
              have h2_neg : (splitAtom Φ₁ Ku).val x y = CCCLabel.neg := by
                change (if (x ∈ Ku ∧ y ∉ Ku) ∨ (x ∉ Ku ∧ y ∈ Ku) then CCCLabel.neg
                  else Φ₁.val x y) = _
                simp [hx, hyK]
              rw [h2_neg, hC_col x hx y hy]
              by_cases hφ : φ.edge x y = CCCLabel.neg
              · rw [hφ]; simp
              · simp [hφ]; split_ifs <;> norm_num
          _ = 2 * (∑ y ∈ C \ Ku, if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0) -
                ((C \ Ku).card : ℝ) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    calc ∑ x ∈ Ku, ((d0K Ku (φ.row x) ((splitAtom Φ₁ Ku).row x) : ℝ) -
          (d0K Ku (φ.row x) (Φ₁.row x) : ℝ))
        ≤ ∑ x ∈ Ku, (4 * (∑ y ∈ C \ Ku, if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0) -
            2 * ((C \ Ku).card : ℝ)) := Finset.sum_le_sum hrow_ub
      _ = 4 * (∑ x ∈ Ku, ∑ y ∈ C \ Ku, if φ.edge x y ≠ CCCLabel.neg then (1 : ℝ) else 0) -
            2 * (Ku.card : ℝ) * ((C \ Ku).card : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ = 4 * (Ku.card : ℝ) * (∑ y ∈ C \ Ku, posWeight φ Φp u y) -
            2 * (Ku.card : ℝ) * ((C \ Ku).card : ℝ) := by
          rw [← card_mul_sum_posWeight_eq φ Φp u C hC_union]; ring
  have hKu_pos : (0 : ℝ) < (Ku.card : ℝ) := Nat.cast_pos.2 (Φp.clusterOf_nonempty u).card_pos
  have hC_card : ((C \ Ku).card : ℝ) + (Ku.card : ℝ) = (C.card : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card hKu_sub_C
    exact_mod_cast this
  have hC_weight : (∑ p ∈ C, posWeight φ Φp u p) =
      (Ku.card : ℝ) + ∑ p ∈ C \ Ku, posWeight φ Φp u p := by
    have hsplit : (∑ p ∈ C, posWeight φ Φp u p) =
        (∑ p ∈ Ku, posWeight φ Φp u p) + ∑ p ∈ C \ Ku, posWeight φ Φp u p := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hKu_sub_C]
    rw [hsplit, Finset.sum_congr rfl fun p hp ↦ posWeight_eq_one_of_mem φ Φp hp,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hw_le_card : (∑ p ∈ C \ Ku, posWeight φ Φp u p) ≤ ((C \ Ku).card : ℝ) := by
    calc ∑ p ∈ C \ Ku, posWeight φ Φp u p
        ≤ ∑ _p ∈ C \ Ku, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ (posWeight_mem_Icc φ Φp u p).2
      _ = ((C \ Ku).card : ℝ) := by simp
  have hcomb : 4 * ε * (Ku.card : ℝ) * (posDeg φ Φp u - (Ku.card : ℝ)) <
      4 * (Ku.card : ℝ) * (∑ y ∈ C \ Ku, posWeight φ Φp u y) -
        2 * (Ku.card : ℝ) * ((C \ Ku).card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hrhs_lb (by linarith : (0 : ℝ) ≤ 2 * ε)
    linarith
  have hdiv : 2 * ε * (posDeg φ Φp u - (Ku.card : ℝ)) <
      2 * (∑ y ∈ C \ Ku, posWeight φ Φp u y) - ((C \ Ku).card : ℝ) := by
    nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- Repaired Lemma 70 (`main.tex:794-819`, color-blind weights): if `Φ₁*(u, v) = color c` and
`0 < ε ≤ 1 / 2`, then `ε * w̃_v < w̃_u`. -/
theorem repaired_lemma70 (φ : CCCInstance V L) (Φp Φ₁ : ChromaticClustering V L)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hle : Φ₁ ≤ Φp) (hno : ∀ K, ¬ canSplit1 φ Φp Φ₁ ε K)
    {u v : V} {c : L} (hval : Φ₁.val u v = CCCLabel.color c) :
    ε * posDeg φ Φp v < posDeg φ Φp u := by
  by_cases hsame : Φp.clusterOf u = Φp.clusterOf v
  · have hdeg_eq : posDeg φ Φp u = posDeg φ Φp v :=
      Finset.sum_congr rfl fun p _ ↦ posWeight_congr_atom φ Φp hsame rfl
    have hpos : 0 < posDeg φ Φp u :=
      lt_of_lt_of_le (Nat.cast_pos.2 (Φp.clusterOf_nonempty u).card_pos) (card_le_posDeg φ Φp u)
    rw [← hdeg_eq]; nlinarith
  · have hu := nonsplit_atom_bounds φ Φp Φ₁ hε0 hεhalf hle hno hval hsame
    have hval' : Φ₁.val v u = CCCLabel.color c := by rw [Φ₁.symm, hval]
    have hv := nonsplit_atom_bounds φ Φp Φ₁ hε0 hεhalf hle hno hval' (Ne.symm hsame)
    have hCeq : Φ₁.clusterOf v = Φ₁.clusterOf u :=
      Φ₁.clusterOf_eq_of_mem ((Φ₁.mem_clusterOf u v).2 (by rw [Φ₁.sameCluster_iff, hval]; simp))
    have hwu_le : (∑ p ∈ Φ₁.clusterOf u, posWeight φ Φp u p) ≤ posDeg φ Φp u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun p _ _ ↦ (posWeight_mem_Icc φ Φp u p).1
    have hdeg_pos : 0 ≤ posDeg φ Φp u :=
      le_trans (Nat.cast_nonneg _) (card_le_posDeg φ Φp u)
    rw [hCeq] at hv
    linarith [hu.2, hv.1, mul_nonneg hε0.le hdeg_pos]

/-- Repaired Lemma 72 (`main.tex:826-828`, color-blind weights): if `Φ₁*(u, v) = color c`,
`v ∉ K_u`, and `0 < ε ≤ 1 / 2`, then `isAdmissibleEdge φ Φp ε u v`, i.e.,
`∑_{p ∈ Ñ_u¹ ∩ Ñ_v¹} w̃_{up} w̃_{vp} > ε (w̃_u + w̃_v)`. -/
theorem repaired_lemma72 (φ : CCCInstance V L) (Φp Φ₁ : ChromaticClustering V L)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hle : Φ₁ ≤ Φp) (hno : ∀ K, ¬ canSplit1 φ Φp Φ₁ ε K)
    {u v : V} {c : L} (hval : Φ₁.val u v = CCCLabel.color c)
    (hv_not : v ∉ Φp.clusterOf u) :
    isAdmissibleEdge φ Φp ε u v := by
  have hne_atom : Φp.clusterOf u ≠ Φp.clusterOf v := fun heq ↦
    hv_not (heq ▸ Φp.self_mem_clusterOf v)
  refine ⟨hne_atom, ?_⟩
  set C := Φ₁.clusterOf u
  have hCeq : Φ₁.clusterOf v = C :=
    Φ₁.clusterOf_eq_of_mem ((Φ₁.mem_clusterOf u v).2 (by rw [Φ₁.sameCluster_iff, hval]; simp))
  have hu := nonsplit_atom_bounds φ Φp Φ₁ hε0 hεhalf hle hno hval hne_atom
  have hval' : Φ₁.val v u = CCCLabel.color c := by rw [Φ₁.symm, hval]
  have hv := nonsplit_atom_bounds φ Φp Φ₁ hε0 hεhalf hle hno hval' (Ne.symm hne_atom)
  rw [hCeq] at hv
  have hC_sub : C ⊆ admissibleN1 φ Φp ε u ∩ admissibleN1 φ Φp ε v := by
    have huv : u ≠ v := fun h ↦ hv_not (h ▸ Φp.self_mem_clusterOf u)
    have hlbl_u : Φ₁.clusterLabel u = CCCLabel.color c :=
      (Φ₁.clusterLabel_eq_val huv (by rw [Φ₁.sameCluster_iff, hval]; simp)).trans hval
    have hmem1 : ∀ x ∈ C, ∀ p ∈ C, p ∈ admissibleN1 φ Φp ε x := by
      intro x hx p hp
      classical
      simp only [admissibleN1, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxp : x = p
      · subst hxp
        have hpos : 0 < posDeg φ Φp x :=
          lt_of_lt_of_le (Nat.cast_pos.2 (Φp.clusterOf_nonempty x).card_pos) (card_le_posDeg φ Φp x)
        exact ⟨by nlinarith, by nlinarith⟩
      · have hsame_ux : Φ₁.sameCluster u x := (Φ₁.mem_clusterOf u x).1 hx
        have hsame_xp : Φ₁.sameCluster x p :=
          Φ₁.sameCluster_trans (Φ₁.sameCluster_symm hsame_ux) ((Φ₁.mem_clusterOf u p).1 hp)
        have hval_xp : Φ₁.val x p = CCCLabel.color c := by
          have hlbl_x : Φ₁.clusterLabel x = CCCLabel.color c :=
            (Φ₁.clusterLabel_eq_of_sameCluster hsame_ux).symm.trans hlbl_u
          exact (Φ₁.clusterLabel_eq_val hxp hsame_xp).symm.trans hlbl_x
        have hval_px : Φ₁.val p x = CCCLabel.color c := by rw [Φ₁.symm, hval_xp]
        exact ⟨repaired_lemma70 φ Φp Φ₁ hε0 hεhalf hle hno hval_xp,
          repaired_lemma70 φ Φp Φ₁ hε0 hεhalf hle hno hval_px⟩
    intro p hp
    exact Finset.mem_inter.2 ⟨hmem1 u (Φ₁.self_mem_clusterOf u) p hp,
      hmem1 v ((Φ₁.mem_clusterOf u v).2 (by rw [Φ₁.sameCluster_iff, hval]; simp)) p hp⟩
  have hprod_ge : ∀ p ∈ C, posWeight φ Φp u p + posWeight φ Φp v p - 1 ≤
      posWeight φ Φp u p * posWeight φ Φp v p := by
    intro p _
    have h1 := (posWeight_mem_Icc φ Φp u p).2
    have h2 := (posWeight_mem_Icc φ Φp v p).2
    nlinarith
  calc ε * (posDeg φ Φp u + posDeg φ Φp v)
      < (∑ p ∈ C, posWeight φ Φp u p) + (∑ p ∈ C, posWeight φ Φp v p) - (C.card : ℝ) := by
        linarith [hu.2, hv.2]
    _ = ∑ p ∈ C, (posWeight φ Φp u p + posWeight φ Φp v p - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ p ∈ C, posWeight φ Φp u p * posWeight φ Φp v p := Finset.sum_le_sum hprod_ge
    _ ≤ ∑ p ∈ admissibleN1 φ Φp ε u ∩ admissibleN1 φ Φp ε v,
          posWeight φ Φp u p * posWeight φ Φp v p :=
        Finset.sum_le_sum_of_subset_of_nonneg hC_sub fun p _ _ ↦
          mul_nonneg (posWeight_mem_Icc φ Φp u p).1 (posWeight_mem_Icc φ Φp v p).1

/-- Lemma 74 extension (`main.tex:829-831`): for `0 < ε ≤ 1`,
`|Ñ_u² \ K_u| ≤ (2 / ε²) * (w̃_u - |K_u|)`. -/
theorem card_admissibleN2_sdiff_le (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (u : V) :
    (((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ)) ≤
      (2 / ε ^ 2) * (posDeg φ Φp u - ((Φp.clusterOf u).card : ℝ)) := by
  classical
  set Ku := Φp.clusterOf u
  set D := admissibleN2 φ Φp ε u \ Ku
  have hD_adm : ∀ v ∈ D, isAdmissibleEdge φ Φp ε u v := by
    intro v hv
    rcases Finset.mem_sdiff.1 hv with ⟨hv2, hvK⟩
    unfold admissibleN2 at hv2
    rcases Finset.mem_union.1 hv2 with h | h
    · exact absurd h hvK
    · exact (Finset.mem_filter.1 h).2
  have hw_u_pos : 0 < posDeg φ Φp u :=
    lt_of_lt_of_le (Nat.cast_pos.2 (Φp.clusterOf_nonempty u).card_pos) (card_le_posDeg φ Φp u)
  have hD_sum : ε * posDeg φ Φp u * (D.card : ℝ) ≤
      ∑ p ∈ admissibleN1 φ Φp ε u, posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p := by
    calc ε * posDeg φ Φp u * (D.card : ℝ)
        = ∑ _v ∈ D, ε * posDeg φ Φp u := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ D, ε * (posDeg φ Φp u + posDeg φ Φp v) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hv0 : 0 ≤ posDeg φ Φp v := le_trans (Nat.cast_nonneg _) (card_le_posDeg φ Φp v)
          nlinarith
      _ ≤ ∑ v ∈ D, ∑ p ∈ admissibleN1 φ Φp ε u ∩ admissibleN1 φ Φp ε v,
            posWeight φ Φp u p * posWeight φ Φp v p :=
          Finset.sum_le_sum fun v hv ↦ le_of_lt (hD_adm v hv).2
      _ ≤ ∑ v ∈ D, ∑ p ∈ admissibleN1 φ Φp ε u,
            posWeight φ Φp u p * posWeight φ Φp v p :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
            fun p _ _ ↦ mul_nonneg (posWeight_mem_Icc φ Φp u p).1 (posWeight_mem_Icc φ Φp v p).1
      _ = ∑ p ∈ admissibleN1 φ Φp ε u, posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
  have hsplit : (∑ p ∈ admissibleN1 φ Φp ε u, posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p) ≤
      ((Ku.card : ℝ) + posDeg φ Φp u / ε) * (posDeg φ Φp u - (Ku.card : ℝ)) := by
    have hdisj_N1 : Disjoint (admissibleN1 φ Φp ε u ∩ Ku) (admissibleN1 φ Φp ε u \ Ku) :=
      Finset.disjoint_left.2 fun x h1 h2 ↦ (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
    have hunion_N1 : admissibleN1 φ Φp ε u =
        (admissibleN1 φ Φp ε u ∩ Ku) ∪ (admissibleN1 φ Φp ε u \ Ku) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hpart : (∑ p ∈ admissibleN1 φ Φp ε u, posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p) =
        (∑ p ∈ admissibleN1 φ Φp ε u ∩ Ku, posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p) +
        (∑ p ∈ admissibleN1 φ Φp ε u \ Ku, posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p) := by
      rw [← Finset.sum_union hdisj_N1, ← hunion_N1]
    rw [hpart]
    have hD_sub : D ⊆ Finset.univ \ Ku := fun v hv ↦
      Finset.mem_sdiff.2 ⟨Finset.mem_univ v, (Finset.mem_sdiff.1 hv).2⟩
    have h1 : (∑ p ∈ admissibleN1 φ Φp ε u ∩ Ku, posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p) ≤
        (Ku.card : ℝ) * (posDeg φ Φp u - (Ku.card : ℝ)) := by
      have hterm : ∀ p ∈ admissibleN1 φ Φp ε u ∩ Ku,
          posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p ≤ posDeg φ Φp u - (Ku.card : ℝ) := by
        intro p hp
        have hpK : p ∈ Ku := (Finset.mem_inter.1 hp).2
        rw [posWeight_eq_one_of_mem φ Φp hpK, one_mul, posDeg_sub_card]
        have hcongr : (∑ v ∈ D, posWeight φ Φp v p) = ∑ v ∈ D, posWeight φ Φp u v :=
          Finset.sum_congr rfl fun v _ ↦
            (posWeight_symm φ Φp v p).trans
              (posWeight_congr_atom φ Φp (Φp.clusterOf_eq_of_mem hpK) rfl)
        rw [hcongr]
        exact Finset.sum_le_sum_of_subset_of_nonneg hD_sub
          fun v _ _ ↦ (posWeight_mem_Icc φ Φp u v).1
      calc (∑ p ∈ admissibleN1 φ Φp ε u ∩ Ku, posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p)
          ≤ ∑ _p ∈ admissibleN1 φ Φp ε u ∩ Ku, (posDeg φ Φp u - (Ku.card : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((admissibleN1 φ Φp ε u ∩ Ku).card : ℝ) * (posDeg φ Φp u - (Ku.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Ku.card : ℝ) * (posDeg φ Φp u - (Ku.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (card_le_posDeg φ Φp u))
            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h2 : (∑ p ∈ admissibleN1 φ Φp ε u \ Ku, posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p) ≤
        (posDeg φ Φp u / ε) * (posDeg φ Φp u - (Ku.card : ℝ)) := by
      have hterm : ∀ p ∈ admissibleN1 φ Φp ε u \ Ku,
          posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p ≤
          posWeight φ Φp u p * (posDeg φ Φp u / ε) := by
        intro p hp
        refine mul_le_mul_of_nonneg_left ?_ (posWeight_mem_Icc φ Φp u p).1
        have hp1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).2.1
        have hsum_le : (∑ v ∈ D, posWeight φ Φp v p) ≤ posDeg φ Φp p := by
          have : (∑ v ∈ D, posWeight φ Φp v p) = ∑ v ∈ D, posWeight φ Φp p v :=
            Finset.sum_congr rfl fun v _ ↦ posWeight_symm φ Φp v p
          rw [this]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
            fun v _ _ ↦ (posWeight_mem_Icc φ Φp p v).1
        have hp_le : posDeg φ Φp p ≤ posDeg φ Φp u / ε := (le_div_iff₀ hε0).2 (by linarith)
        exact hsum_le.trans hp_le
      calc (∑ p ∈ admissibleN1 φ Φp ε u \ Ku, posWeight φ Φp u p * ∑ v ∈ D, posWeight φ Φp v p)
          ≤ ∑ p ∈ admissibleN1 φ Φp ε u \ Ku, posWeight φ Φp u p * (posDeg φ Φp u / ε) :=
            Finset.sum_le_sum hterm
        _ = (posDeg φ Φp u / ε) * ∑ p ∈ admissibleN1 φ Φp ε u \ Ku, posWeight φ Φp u p := by
            rw [← Finset.sum_mul]; ring
        _ ≤ (posDeg φ Φp u / ε) * (posDeg φ Φp u - (Ku.card : ℝ)) := by
            rw [posDeg_sub_card]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hw_u_pos.le hε0.le)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun p _ _ ↦ (posWeight_mem_Icc φ Φp u p).1
            exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
    linarith
  have hexcess_nn : 0 ≤ posDeg φ Φp u - (Ku.card : ℝ) := sub_nonneg.2 (card_le_posDeg φ Φp u)
  have hKu_le : (Ku.card : ℝ) ≤ posDeg φ Φp u / ε := by
    have h1 := card_le_posDeg φ Φp u
    rw [le_div_iff₀ hε0]
    nlinarith
  have hcomb : ε * posDeg φ Φp u * (D.card : ℝ) ≤
      (2 * posDeg φ Φp u / ε) * (posDeg φ Φp u - (Ku.card : ℝ)) := by
    have h2div : (Ku.card : ℝ) + posDeg φ Φp u / ε ≤ 2 * posDeg φ Φp u / ε := by
      have : posDeg φ Φp u / ε + posDeg φ Φp u / ε = 2 * posDeg φ Φp u / ε := by ring
      linarith
    have : ((Ku.card : ℝ) + posDeg φ Φp u / ε) * (posDeg φ Φp u - (Ku.card : ℝ)) ≤
        (2 * posDeg φ Φp u / ε) * (posDeg φ Φp u - (Ku.card : ℝ)) :=
      mul_le_mul_of_nonneg_right h2div hexcess_nn
    linarith
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hmul : (D.card : ℝ) * (ε ^ 2 * posDeg φ Φp u) ≤
      2 * (posDeg φ Φp u - (Ku.card : ℝ)) * posDeg φ Φp u := by
    have h1 := mul_le_mul_of_nonneg_right hcomb hε0.le
    have hcancel : (2 * posDeg φ Φp u / ε) * (posDeg φ Φp u - (Ku.card : ℝ)) * ε =
        2 * (posDeg φ Φp u - (Ku.card : ℝ)) * posDeg φ Φp u := by
      field_simp [hε0.ne']
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hε2_pos]
  nlinarith

/-- Global admissible-edge count bound: `|Ẽ²| ≤ (2 / ε²) * obj(Φ^p)` for `0 < ε ≤ 1`. -/
theorem card_admissibleEdges_le (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((admissibleEdges φ Φp ε).card : ℝ) ≤ (2 / ε ^ 2) * (obj φ Φp : ℝ) := by
  classical
  have hdouble : 2 * ((admissibleEdges φ Φp ε).card : ℝ) =
      ∑ u : V, (((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ)) := by
    have hnat : 2 * (admissibleEdges φ Φp ε).card =
        ∑ u : V, (admissibleN2 φ Φp ε u \ Φp.clusterOf u).card := by
      let ord := (Finset.univ ×ˢ Finset.univ).filter
        fun p : V × V ↦ p.1 ≠ p.2 ∧ isAdmissibleEdge φ Φp ε p.1 p.2
      have hord_sum : ord.card = ∑ u : V, (admissibleN2 φ Φp ε u \ Φp.clusterOf u).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hset : admissibleN2 φ Φp ε u \ Φp.clusterOf u =
            Finset.univ.filter fun v ↦ isAdmissibleEdge φ Φp ε u v := by
          ext v
          simp only [admissibleN2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h | h, hnot⟩
            · exact absurd h hnot
            · exact h
          · intro h
            refine ⟨Or.inr h, fun hvK ↦ h.1 (Φp.clusterOf_eq_of_mem hvK).symm⟩
        rw [hset, Finset.card_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : u = v
        · subst huv; simp [isAdmissibleEdge]
        · simp [huv]
      rw [← hord_sum]
      have hfib : ord.card = ∑ e ∈ admissibleEdges φ Φp ε,
          (ord.filter fun p ↦ s(p.1, p.2) = e).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p
          simp only [ord, Finset.mem_biUnion, Finset.mem_filter, admissibleEdges, Finset.mem_image,
            Finset.mem_offDiag, Finset.mem_product, Finset.mem_univ, true_and]
          constructor
          · intro hp
            refine ⟨s(p.1, p.2), ⟨⟨p, hp.1, rfl⟩, hp.2⟩, hp, rfl⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro e₁ _ e₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      rw [hfib]
      have htwo : ∀ e ∈ admissibleEdges φ Φp ε, (ord.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
        intro e he
        rcases Finset.mem_image.1 (Finset.mem_filter.1 he).1 with ⟨⟨a, b⟩, hab_off, rfl⟩
        have hab : a ≠ b := (Finset.mem_offDiag.1 hab_off).2.2
        have hadm : isAdmissibleEdge φ Φp ε a b := (Finset.mem_filter.1 he).2
        have heq_set : ord.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [ord, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨hab, hadm⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨Ne.symm hab, isAdmissibleEdge_symm φ Φp ε hadm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [heq_set, Finset.card_pair (by intro h; exact hab (Prod.mk.inj h).1)]
      rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  have hsum_le : ∑ u : V, (((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ)) ≤
      (2 / ε ^ 2) * (2 * (obj φ Φp : ℝ)) := by
    calc ∑ u : V, (((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ))
        ≤ ∑ u : V, (2 / ε ^ 2) * (posDeg φ Φp u - ((Φp.clusterOf u).card : ℝ)) :=
          Finset.sum_le_sum fun u _ ↦ card_admissibleN2_sdiff_le φ Φp hε0 hε1 u
      _ = (2 / ε ^ 2) * ∑ u : V, (posDeg φ Φp u - ((Φp.clusterOf u).card : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / ε ^ 2) * (2 * (obj φ Φp : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_posDeg_sub_card_le φ Φp) (by positivity)
  linarith

/-! ### Theorem `thm:preclustering` (`main.tex:649-657`) -/

/-- Theorem `thm:preclustering` (Chromatic Extension of Theorem 14 of Cao et al. 2024,
`main.tex:649-657`): for any finite CCC instance with nonempty finite color set `L` and
`0 < ε < 1 / 4`, there exists an atom clustering `Φp` (with admissible edge set `Ẽ²`) and a
near-optimal clustering `Φ₁* ≤ Φp` such that:
1. `(obj φ Φ₁* : ℝ) ≤ (1 / (1 - 4 * ε)) * (opt φ : ℝ)`,
2. Every non-atom co-cluster pair `Φ₁*(u, v) = color c` with `v ∉ K_u` lies in `Ẽ²`,
3. `|Ẽ²| ≤ (3606 / ε²) * opt(φ)` and `obj(Φp) ≤ 1803 * opt(φ)`. -/
theorem exists_preclustering [Finite L] [Nonempty L] (φ : CCCInstance V L)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Φp Φ₁star : ChromaticClustering V L),
      (obj φ Φp : ℝ) ≤ 1803 * (opt φ : ℝ) ∧
      Φ₁star ≤ Φp ∧
      (obj φ Φ₁star : ℝ) ≤ (1 / (1 - 4 * ε)) * (opt φ : ℝ) ∧
      (∀ u v c, Φ₁star.val u v = CCCLabel.color c → v ∉ Φp.clusterOf u →
        isAdmissibleEdge φ Φp ε u v) ∧
      ((admissibleEdges φ Φp ε).card : ℝ) ≤ (3606 / ε ^ 2) * (opt φ : ℝ) := by
  obtain ⟨Φ3, hΦ3⟩ := exists_three_approx_clustering φ
  obtain ⟨Φstar, hopt⟩ := exists_isOptimal φ
  set Φp := constructAtoms φ Φ3 (1 / 10)
  have hΦp_obj : (obj φ Φp : ℝ) ≤ 1803 * (opt φ : ℝ) := by
    have h1 := obj_constructAtoms_le φ Φ3 (β := 1 / 10) (by norm_num) (by norm_num)
    have h3 : (obj φ Φ3 : ℝ) ≤ 3 * (opt φ : ℝ) := by exact_mod_cast hΦ3
    have hval : (1 + 6 / (1 / 10 : ℝ) ^ 2) = 601 := by norm_num
    rw [hval] at h1
    linarith
  have hstar_le : Φstar ≤ Φp := isOptimal_le_constructAtoms φ Φ3 hopt
  set Φ₁star := conceptualSplit1 φ Φp ε Φstar
  rcases conceptualSplit1_properties φ Φp hε0.le Φstar hstar_le with ⟨_, hle1, hno1, hcost1⟩
  have h1m4 : 0 < 1 - 4 * ε := by linarith
  have hobj1 : (obj φ Φ₁star : ℝ) ≤ (1 / (1 - 4 * ε)) * (opt φ : ℝ) := by
    rw [hopt.obj_eq_opt] at hcost1
    rw [one_div_mul_eq_div, le_div_iff₀ h1m4]
    linarith
  have hadm : ∀ u v c, Φ₁star.val u v = CCCLabel.color c → v ∉ Φp.clusterOf u →
      isAdmissibleEdge φ Φp ε u v := fun u v c hval hv ↦
    repaired_lemma72 φ Φp Φ₁star hε0 (by linarith) hle1 hno1 hval hv
  have hcard : ((admissibleEdges φ Φp ε).card : ℝ) ≤ (3606 / ε ^ 2) * (opt φ : ℝ) := by
    have h1 := card_admissibleEdges_le φ Φp hε0 (by linarith)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have h2 : (2 / ε ^ 2) * (obj φ Φp : ℝ) ≤ (2 / ε ^ 2) * (1803 * (opt φ : ℝ)) :=
      mul_le_mul_of_nonneg_left hΦp_obj (by positivity)
    have h3 : (2 / ε ^ 2) * (1803 * (opt φ : ℝ)) = (3606 / ε ^ 2) * (opt φ : ℝ) := by ring
    linarith
  exact ⟨Φp, Φ₁star, hΦp_obj, hle1, hobj1, hadm, hcard⟩

/-- Membership in `admissibleN2 φ Φp ε u`. -/
theorem mem_admissibleN2_iff (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (ε : ℝ)
    (u v : V) :
    v ∈ admissibleN2 φ Φp ε u ↔ v ∈ Φp.clusterOf u ∨ isAdmissibleEdge φ Φp ε u v := by
  classical
  unfold admissibleN2
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `posDeg` is constant on atoms of `Φp`. -/
theorem posDeg_congr_atom (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    {u u' : V} (h : Φp.clusterOf u = Φp.clusterOf u') :
    posDeg φ Φp u = posDeg φ Φp u' := by
  unfold posDeg
  exact Finset.sum_congr rfl fun v _ ↦ posWeight_congr_atom φ Φp h rfl

/-- `isAdmissibleEdge` depends only on the atoms of its endpoints. -/
theorem isAdmissibleEdge_congr_atom (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (ε : ℝ)
    {u u' v v' : V} (hu : Φp.clusterOf u = Φp.clusterOf u')
    (hv : Φp.clusterOf v = Φp.clusterOf v') :
    isAdmissibleEdge φ Φp ε u v ↔ isAdmissibleEdge φ Φp ε u' v' := by
  have hN1 : ∀ a b, Φp.clusterOf a = Φp.clusterOf b →
      admissibleN1 φ Φp ε a = admissibleN1 φ Φp ε b := by
    intro a b hab
    classical
    unfold admissibleN1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, posDeg_congr_atom φ Φp hab]
  unfold isAdmissibleEdge
  rw [hu, hv, posDeg_congr_atom φ Φp hu, posDeg_congr_atom φ Φp hv, hN1 u u' hu, hN1 v v' hv]
  have hsum : (∑ p ∈ admissibleN1 φ Φp ε u' ∩ admissibleN1 φ Φp ε v',
        posWeight φ Φp u p * posWeight φ Φp v p) =
      ∑ p ∈ admissibleN1 φ Φp ε u' ∩ admissibleN1 φ Φp ε v',
        posWeight φ Φp u' p * posWeight φ Φp v' p :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [posWeight_congr_atom φ Φp hu rfl, posWeight_congr_atom φ Φp hv rfl]
  rw [hsum]

/-- `admissibleN2` is constant on atoms of `Φp`. -/
theorem admissibleN2_congr_atom (φ : CCCInstance V L) (Φp : ChromaticClustering V L) (ε : ℝ)
    {u u' : V} (hu : Φp.clusterOf u = Φp.clusterOf u') :
    admissibleN2 φ Φp ε u = admissibleN2 φ Φp ε u' := by
  ext v
  rw [mem_admissibleN2_iff, mem_admissibleN2_iff, hu, isAdmissibleEdge_congr_atom φ Φp ε hu rfl]

/-- `admissibleN2 φ Φp ε u \ Φp.clusterOf u` is a union of atoms of `Φp`. -/
theorem admissibleN2_sdiff_union_atoms (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    (ε : ℝ) (u : V) :
    ∀ w ∈ admissibleN2 φ Φp ε u \ Φp.clusterOf u,
      Φp.clusterOf w ⊆ admissibleN2 φ Φp ε u \ Φp.clusterOf u := by
  intro w hw x hx
  rcases Finset.mem_sdiff.1 hw with ⟨hwN, hwK⟩
  have hwx : Φp.clusterOf w = Φp.clusterOf x := (Φp.clusterOf_eq_of_mem hx).symm
  have hadm_w : isAdmissibleEdge φ Φp ε u w :=
    ((mem_admissibleN2_iff φ Φp ε u w).1 hwN).resolve_left hwK
  have hadm_x : isAdmissibleEdge φ Φp ε u x :=
    (isAdmissibleEdge_congr_atom φ Φp ε rfl hwx).1 hadm_w
  refine Finset.mem_sdiff.2 ⟨(mem_admissibleN2_iff φ Φp ε u x).2 (Or.inr hadm_x), fun hxK ↦ ?_⟩
  exact hadm_x.1 (Φp.clusterOf_eq_of_mem hxK).symm

/-- Handshaking identity: `∑_{u ∈ V} |Ñ_u² \ K_u| = 2 * |Ẽ²|`. -/
theorem sum_card_admissibleN2_sdiff_eq_two_mul (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    (ε : ℝ) :
    ∑ u : V, ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) =
      2 * ((admissibleEdges φ Φp ε).card : ℝ) := by
  classical
  have hnat : 2 * (admissibleEdges φ Φp ε).card =
      ∑ u : V, (admissibleN2 φ Φp ε u \ Φp.clusterOf u).card := by
    let ord := (Finset.univ ×ˢ Finset.univ).filter
      fun p : V × V ↦ p.1 ≠ p.2 ∧ isAdmissibleEdge φ Φp ε p.1 p.2
    have hord_sum : ord.card = ∑ u : V, (admissibleN2 φ Φp ε u \ Φp.clusterOf u).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hset : admissibleN2 φ Φp ε u \ Φp.clusterOf u =
          Finset.univ.filter fun v ↦ isAdmissibleEdge φ Φp ε u v := by
        ext v
        simp only [admissibleN2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h | h, hnot⟩
          · exact absurd h hnot
          · exact h
        · intro h
          refine ⟨Or.inr h, fun hvK ↦ h.1 (Φp.clusterOf_eq_of_mem hvK).symm⟩
      rw [hset, Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : u = v
      · subst huv; simp [isAdmissibleEdge]
      · simp [huv]
    rw [← hord_sum]
    have hfib : ord.card = ∑ e ∈ admissibleEdges φ Φp ε,
        (ord.filter fun p ↦ s(p.1, p.2) = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [ord, Finset.mem_biUnion, Finset.mem_filter, admissibleEdges, Finset.mem_image,
          Finset.mem_offDiag, Finset.mem_product, Finset.mem_univ, true_and]
        constructor
        · intro hp
          refine ⟨s(p.1, p.2), ⟨⟨p, hp.1, rfl⟩, hp.2⟩, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hfib]
    have htwo : ∀ e ∈ admissibleEdges φ Φp ε, (ord.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      rcases Finset.mem_image.1 (Finset.mem_filter.1 he).1 with ⟨⟨a, b⟩, hab_off, rfl⟩
      have hab : a ≠ b := (Finset.mem_offDiag.1 hab_off).2.2
      have hadm : isAdmissibleEdge φ Φp ε a b := (Finset.mem_filter.1 he).2
      have heq_set : ord.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [ord, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hab, hadm⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨Ne.symm hab, isAdmissibleEdge_symm φ Φp ε hadm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq_set, Finset.card_pair (by intro h; exact hab (Prod.mk.inj h).1)]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  exact_mod_cast hnat.symm

end Preclustering

end Papers.arxiv_2507_15417
