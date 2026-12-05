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

public import Papers.arxiv_2507_15417.Preclustering
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bounded Chromatic Sub-Cluster LP Relaxation (`main.tex:835-868`)

This module formalizes Section 4.2 (`subsec:bsclp`, `main.tex:835-868`) of Dahoon Lee, Chenglin
Fan, and Euiwoong Lee, *1.64-Approximation for Chromatic Correlation Clustering via Chromatic
Cluster LP* (`arXiv:2507.15417`):

- Algorithm 6 (`alg:phi1_1`, `main.tex:840-848`): `conceptualSplit2`, splitting any strict
  sub-atom `K_u ⊂neq C` of `Φ₁*` with `|C| ≤ |K_u| + ε₁ * |Ñ_u² \ K_u|`, incurring total extra
  cost at most `2 * ε₁ * |Ẽ²|` and guaranteeing the size-gap property `eq:size`.
- `BSCLPSol`, `BSCLPFeasible`, and `bsclpObj`: the bounded chromatic sub-cluster LP relaxation
  (`eq:sLP_CCC`, `main.tex:849-863`), with the Case-1 repaired cluster-size range `1 ≤ s ≤ |V|`
  and subset-size bound `|S| ≤ r` (see `PreclusteringCounterexamples.lean` and `README.md`
  `## Formalization Notes` for the clique infeasibility of `s ≤ r`).
- Structural LP identities: subset monotonicity (`BSCLPFeasible.mono`), atom-swap invariance
  (`BSCLPFeasible.val_insert_atom`), exact integral feasibility (`bsclpOfClustering_feasible`,
  `bsclpObj_ofClustering`), and existence of an optimal solution (`exists_optimal_bsclp`) via
  compactness (`IsCompact.exists_isMinOn`).
-/

public section

namespace Papers.arxiv_2507_15417

/-! ### Algorithm 6 (`alg:phi1_1`, `main.tex:840-848`): Conceptual Split 2 -/

section ConceptualSplit2

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]

/-- Splitting criterion of Algorithm 6 (`main.tex:844`): atom `K ∈ Φp.clusters` is strictly
contained in a cluster `C` of `Φ₁` whose size satisfies `|C| ≤ |K| + ε₁ * |Ñ_u² \ K|`. -/
def canSplit2 (φ : CCCInstance V L) (Φp Φ₁ : ChromaticClustering V L) (ε ε₁ : ℝ)
    (K : Finset V) : Prop :=
  K ∈ Φp.clusters ∧
    (∃ u ∈ K, ∃ v ∉ K, Φ₁.sameCluster u v) ∧
    ∀ u ∈ K, ((Φ₁.clusterOf u).card : ℝ) ≤
      (K.card : ℝ) + ε₁ * ((admissibleN2 φ Φp ε u \ K).card : ℝ)

/-- Algorithm 6 (`alg:phi1_1`, `main.tex:840-848`): iteratively splits atoms satisfying `canSplit2`
until none remain. -/
noncomputable def conceptualSplit2 (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    (ε ε₁ : ℝ) (Φ₁ : ChromaticClustering V L) : ChromaticClustering V L :=
  @dite _ (∃ K, canSplit2 φ Φp Φ₁ ε ε₁ K) (Classical.propDecidable _)
    (fun h ↦ conceptualSplit2 φ Φp ε ε₁ (splitAtom Φ₁ h.choose))
    (fun _ ↦ Φ₁)
termination_by coClusterCount Φ₁
decreasing_by exact coClusterCount_splitAtom_lt h.choose_spec.2.1

/-- Splitting a single atom `K ⊆ C` from `Φ₁` increases `obj` by at most `|K| * (|C| - |K|)`. -/
private theorem obj_splitAtom_sub_le (φ : CCCInstance V L) {Φ₁ Φp : ChromaticClustering V L}
    (hle : Φ₁ ≤ Φp) {K : Finset V} (hK : K ∈ Φp.clusters) {u₀ : V} (hu₀ : u₀ ∈ K) :
    (obj φ (splitAtom Φ₁ K) : ℝ) - (obj φ Φ₁ : ℝ) ≤
      (K.card : ℝ) * (((Φ₁.clusterOf u₀).card : ℝ) - (K.card : ℝ)) := by
  have hK_eq : Φp.clusterOf u₀ = K := by
    rcases (Φp.mem_clusters_iff K).1 hK with ⟨w, hw⟩
    exact (Φp.clusterOf_eq_of_mem (hw.symm ▸ hu₀)).trans hw
  have hK_sub_C : K ⊆ Φ₁.clusterOf u₀ := by
    intro x hx
    have hsamep : Φp.sameCluster u₀ x := (Φp.mem_clusterOf u₀ x).1 (hK_eq.symm ▸ hx)
    refine (Φ₁.mem_clusterOf u₀ x).2 ?_
    rw [Φ₁.sameCluster_iff]
    intro hneg
    have h1 := (ChromaticClustering.le_iff Φ₁ Φp).1 hle u₀ x
    rw [hneg] at h1
    exact ((Φp.sameCluster_iff u₀ x).1 hsamep) (le_antisymm (CCCLabel.le_neg _) h1)
  have hdiff_le : (2 * (obj φ (splitAtom Φ₁ K) : ℝ)) - (2 * (obj φ Φ₁ : ℝ)) ≤
      ∑ u : V, ∑ v : V,
        if (splitAtom Φ₁ K).val u v ≠ Φ₁.val u v then (1 : ℝ) else 0 := by
    rw [two_mul_obj_eq_sum_ite, two_mul_obj_eq_sum_ite, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs <;> simp_all
  have hcount : (∑ u : V, ∑ v : V,
        if (splitAtom Φ₁ K).val u v ≠ Φ₁.val u v then (1 : ℝ) else 0) ≤
      2 * ((K.card : ℝ) * (((Φ₁.clusterOf u₀).card : ℝ) - (K.card : ℝ))) := by
    have hpair_le : ∀ u v : V,
        (if (splitAtom Φ₁ K).val u v ≠ Φ₁.val u v then (1 : ℝ) else 0) ≤
        (if u ∈ K ∧ v ∈ Φ₁.clusterOf u₀ \ K then (1 : ℝ) else 0) +
        (if v ∈ K ∧ u ∈ Φ₁.clusterOf u₀ \ K then (1 : ℝ) else 0) := by
      intro u v
      by_cases hne : (splitAtom Φ₁ K).val u v ≠ Φ₁.val u v
      · rw [ite_eq_left hne]
        rw [splitAtom_val] at hne
        have hcross : (u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K) := by
          by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
        have hval_ne_neg : Φ₁.val u v ≠ CCCLabel.neg := by
          intro hneg; rw [ite_eq_left hcross, hneg] at hne; exact hne rfl
        have hsame1 : Φ₁.sameCluster u v := (Φ₁.sameCluster_iff u v).2 hval_ne_neg
        rcases hcross with ⟨huK, hvK⟩ | ⟨huK, hvK⟩
        · have hvC : v ∈ Φ₁.clusterOf u₀ :=
            (Φ₁.mem_clusterOf u₀ v).2
              (Φ₁.sameCluster_trans ((Φ₁.mem_clusterOf u₀ u).1 (hK_sub_C huK)) hsame1)
          have h1 : u ∈ K ∧ v ∈ Φ₁.clusterOf u₀ \ K := ⟨huK, Finset.mem_sdiff.2 ⟨hvC, hvK⟩⟩
          rw [ite_eq_left h1]
          split_ifs <;> norm_num
        · have huC : u ∈ Φ₁.clusterOf u₀ :=
            (Φ₁.mem_clusterOf u₀ u).2
              (Φ₁.sameCluster_trans ((Φ₁.mem_clusterOf u₀ v).1 (hK_sub_C hvK))
                (Φ₁.sameCluster_symm hsame1))
          have h2 : v ∈ K ∧ u ∈ Φ₁.clusterOf u₀ \ K := ⟨hvK, Finset.mem_sdiff.2 ⟨huC, huK⟩⟩
          rw [ite_eq_left h2]
          split_ifs <;> norm_num
      · rw [ite_eq_right hne]
        split_ifs <;> norm_num
    have hsum_le : (∑ u : V, ∑ v : V,
          if (splitAtom Φ₁ K).val u v ≠ Φ₁.val u v then (1 : ℝ) else 0) ≤
        (∑ u : V, ∑ v : V, if u ∈ K ∧ v ∈ Φ₁.clusterOf u₀ \ K then (1 : ℝ) else 0) +
        (∑ u : V, ∑ v : V, if v ∈ K ∧ u ∈ Φ₁.clusterOf u₀ \ K then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ ↦ hpair_le u v
    have hA : (∑ u : V, ∑ v : V, if u ∈ K ∧ v ∈ Φ₁.clusterOf u₀ \ K then (1 : ℝ) else 0) =
        (K.card : ℝ) * (((Φ₁.clusterOf u₀).card : ℝ) - (K.card : ℝ)) := by
      have hinner : ∀ u : V,
          (∑ v : V, if u ∈ K ∧ v ∈ Φ₁.clusterOf u₀ \ K then (1 : ℝ) else 0) =
          if u ∈ K then ((Φ₁.clusterOf u₀ \ K).card : ℝ) else 0 := by
        intro u
        by_cases hu : u ∈ K
        · simp only [hu, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        · rw [ite_eq_right hu]
          simp [hu]
      simp_rw [hinner]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset hK_sub_C, Nat.cast_sub (Finset.card_le_card hK_sub_C)]
    have hB : (∑ u : V, ∑ v : V, if v ∈ K ∧ u ∈ Φ₁.clusterOf u₀ \ K then (1 : ℝ) else 0) =
        (K.card : ℝ) * (((Φ₁.clusterOf u₀).card : ℝ) - (K.card : ℝ)) := by
      rw [Finset.sum_comm]
      exact hA
    linarith
  linarith

/-- Core invariant of Algorithm 6 (`conceptualSplit2`, `main.tex:840-848, 866-867`). -/
theorem conceptualSplit2_properties (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    {ε ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (Φ₁ : ChromaticClustering V L) (hle : Φ₁ ≤ Φp) :
    let Φ₂ := conceptualSplit2 φ Φp ε ε₁ Φ₁
    Φ₁ ≤ Φ₂ ∧ Φ₂ ≤ Φp ∧ (∀ K, ¬ canSplit2 φ Φp Φ₂ ε ε₁ K) ∧
      (obj φ Φ₂ : ℝ) - (obj φ Φ₁ : ℝ) ≤
        2 * ε₁ * ((admissibleEdges φ Φp ε).card : ℝ) := by
  have hstrong : ∀ m : ℕ, ∀ Φ₁ : ChromaticClustering V L, Φ₁ ≤ Φp → coClusterCount Φ₁ = m →
      let Φ_out := conceptualSplit2 φ Φp ε ε₁ Φ₁
      Φ₁ ≤ Φ_out ∧ Φ_out ≤ Φp ∧ (∀ K, ¬ canSplit2 φ Φp Φ_out ε ε₁ K) ∧
        (obj φ Φ_out : ℝ) - (obj φ Φ₁ : ℝ) ≤
          ε₁ * ∑ u : V,
            if Φ_out.clusterOf u = Φp.clusterOf u ∧ Φ₁.clusterOf u ≠ Φp.clusterOf u
            then ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) else 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro Φ₁ hle hm
      by_cases h : ∃ K, canSplit2 φ Φp Φ₁ ε ε₁ K
      · set K := h.choose
        have hK : canSplit2 φ Φp Φ₁ ε ε₁ K := h.choose_spec
        set Φ₂ := splitAtom Φ₁ K
        have hlt : coClusterCount Φ₂ < m := hm ▸ coClusterCount_splitAtom_lt hK.2.1
        have hle2 : Φ₂ ≤ Φp := splitAtom_le_of_mem_clusters hle hK.1
        set Φ_out := conceptualSplit2 φ Φp ε ε₁ Φ₁
        have hstep_eq : Φ_out = conceptualSplit2 φ Φp ε ε₁ Φ₂ := by
          change conceptualSplit2 φ Φp ε ε₁ Φ₁ = _
          rw [conceptualSplit2]
          exact dite_eq_left h
        have hrec := ih (coClusterCount Φ₂) hlt Φ₂ hle2 rfl
        rw [← hstep_eq] at hrec
        rcases hrec with ⟨h2_le, hout_le, hno, hcost2⟩
        have h1_le : Φ₁ ≤ Φ_out := (le_splitAtom Φ₁ K).trans h2_le
        have hKp_of_mem : ∀ u ∈ K, Φp.clusterOf u = K := fun u hu ↦ by
          rcases (Φp.mem_clusters_iff K).1 hK.1 with ⟨w, hw⟩
          exact (Φp.clusterOf_eq_of_mem (hw.symm ▸ hu)).trans hw
        have hK_cl2 : ∀ u ∈ K, Φ₂.clusterOf u = K := fun u hu ↦ by
          ext v
          simp only [ChromaticClustering.mem_clusterOf, ChromaticClustering.sameCluster_iff]
          change (splitAtom Φ₁ K).val u v ≠ CCCLabel.neg ↔ v ∈ K
          rw [splitAtom_val]
          by_cases hv : v ∈ K
          · simp only [hu, hv, not_true_eq_false, and_false, false_and, or_self, ↓reduceIte,
              iff_true]
            have hKp : Φp.clusterOf u = K := hKp_of_mem u hu
            have hsamep : Φp.val u v ≠ CCCLabel.neg :=
              (Φp.sameCluster_iff u v).1 ((Φp.mem_clusterOf u v).1 (hKp.symm ▸ hv))
            intro hneg
            have hle_uv := (ChromaticClustering.le_iff Φ₁ Φp).1 hle u v
            rw [hneg] at hle_uv
            exact hsamep (le_antisymm (CCCLabel.le_neg _) hle_uv)
          · simp [hu, hv]
        have hK_cl_out : ∀ u ∈ K, Φ_out.clusterOf u = K ∧ Φ₁.clusterOf u ≠ K := by
          intro u hu
          have hcl_out : Φ_out.clusterOf u = K := by
            ext v
            simp only [ChromaticClustering.mem_clusterOf, ChromaticClustering.sameCluster_iff]
            have h1 := (ChromaticClustering.le_iff Φ₂ Φ_out).1 h2_le u v
            have h2 := (ChromaticClustering.le_iff Φ_out Φp).1 hout_le u v
            by_cases hv : v ∈ K
            · simp only [hv, iff_true]
              have hsamep : Φp.val u v ≠ CCCLabel.neg :=
                (Φp.sameCluster_iff u v).1
                  ((Φp.mem_clusterOf u v).1 ((hKp_of_mem u hu).symm ▸ hv))
              intro hneg
              rw [hneg] at h2
              exact hsamep (le_antisymm (CCCLabel.le_neg _) h2)
            · simp only [hv, iff_false, not_not]
              have h2neg : Φ₂.val u v = CCCLabel.neg := by
                change (splitAtom Φ₁ K).val u v = CCCLabel.neg
                rw [splitAtom_val]; simp [hu, hv]
              rw [h2neg] at h1
              exact le_antisymm (CCCLabel.le_neg _) h1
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
              exact Φ₁.clusterOf_eq_of_mem ((Φ₁.mem_clusterOf u u').2 hsame_uu')
            have : v' ∈ Φ₁.clusterOf u' := (Φ₁.mem_clusterOf u' v').2 hsame'
            rw [h1u', heq] at this
            exact hv'K this
          exact ⟨hcl_out, hcl1_ne⟩
        rcases Φp.nonempty_of_mem_clusters hK.1 with ⟨u₀, hu₀⟩
        have hstep_cost : (obj φ Φ₂ : ℝ) - (obj φ Φ₁ : ℝ) ≤
            ε₁ * ∑ u ∈ K, ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) := by
          have h1 := obj_splitAtom_sub_le φ hle hK.1 hu₀
          have h2 : ((Φ₁.clusterOf u₀).card : ℝ) - (K.card : ℝ) ≤
              ε₁ * ((admissibleN2 φ Φp ε u₀ \ K).card : ℝ) := by
            linarith [hK.2.2 u₀ hu₀]
          have h3 : (K.card : ℝ) * (((Φ₁.clusterOf u₀).card : ℝ) - (K.card : ℝ)) ≤
              (K.card : ℝ) * (ε₁ * ((admissibleN2 φ Φp ε u₀ \ K).card : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
          have hsum_K : (∑ u ∈ K, ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ)) =
              (K.card : ℝ) * ((admissibleN2 φ Φp ε u₀ \ K).card : ℝ) := by
            have hcongr : ∀ u ∈ K,
                ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) =
                ((admissibleN2 φ Φp ε u₀ \ K).card : ℝ) := fun u hu ↦ by
              have hcl : Φp.clusterOf u = Φp.clusterOf u₀ :=
                (hKp_of_mem u hu).trans (hKp_of_mem u₀ hu₀).symm
              rw [admissibleN2_congr_atom φ Φp ε hcl, hKp_of_mem u hu]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          rw [hsum_K]
          linarith
        have hind_le :
            (∑ u ∈ K, ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ)) +
            (∑ u : V, if Φ_out.clusterOf u = Φp.clusterOf u ∧ Φ₂.clusterOf u ≠ Φp.clusterOf u
              then ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) else 0) ≤
            ∑ u : V, if Φ_out.clusterOf u = Φp.clusterOf u ∧ Φ₁.clusterOf u ≠ Φp.clusterOf u
              then ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) else 0 := by
          have hK_as_univ : (∑ u ∈ K, ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ)) =
              ∑ u : V, if u ∈ K then ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ)
                else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hK_as_univ, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun u _ ↦ ?_
          by_cases huK : u ∈ K
          · have hkp := hKp_of_mem u huK
            have hcl2 := hK_cl2 u huK
            rcases hK_cl_out u huK with ⟨hcl_out, hcl1_ne⟩
            have hnot2 : ¬ (Φ_out.clusterOf u = Φp.clusterOf u ∧ Φ₂.clusterOf u ≠ Φp.clusterOf u) :=
              fun hc ↦ hc.2 (hcl2.trans hkp.symm)
            have hcond1 : Φ_out.clusterOf u = Φp.clusterOf u ∧ Φ₁.clusterOf u ≠ Φp.clusterOf u :=
              ⟨hcl_out.trans hkp.symm, hkp.symm ▸ hcl1_ne⟩
            rw [ite_eq_left huK, ite_eq_right hnot2, ite_eq_left hcond1, add_zero]
          · rw [ite_eq_right huK, zero_add]
            by_cases hcond2 :
                Φ_out.clusterOf u = Φp.clusterOf u ∧ Φ₂.clusterOf u ≠ Φp.clusterOf u
            · have hne1 : Φ₁.clusterOf u ≠ Φp.clusterOf u := by
                intro heq1
                apply hcond2.2
                ext v
                simp only [ChromaticClustering.mem_clusterOf, ChromaticClustering.sameCluster_iff]
                have h1 := (ChromaticClustering.le_iff Φ₁ Φ₂).1 (le_splitAtom Φ₁ K) u v
                have h2 := (ChromaticClustering.le_iff Φ₂ Φp).1 hle2 u v
                constructor
                · intro hne
                  have h1ne : Φ₁.val u v ≠ CCCLabel.neg := fun hneg ↦ by
                    rw [hneg] at h1; exact hne (le_antisymm (CCCLabel.le_neg _) h1)
                  have : v ∈ Φ₁.clusterOf u :=
                    (Φ₁.mem_clusterOf u v).2 ((Φ₁.sameCluster_iff u v).2 h1ne)
                  rw [heq1] at this
                  exact (Φp.sameCluster_iff u v).1 ((Φp.mem_clusterOf u v).1 this)
                · intro hne hneg
                  rw [hneg] at h2
                  exact hne (le_antisymm (CCCLabel.le_neg _) h2)
              rw [ite_eq_left hcond2, ite_eq_left ⟨hcond2.1, hne1⟩]
            · rw [ite_eq_right hcond2]
              split_ifs <;> positivity
        refine ⟨h1_le, hout_le, hno, ?_⟩
        have hmul := mul_le_mul_of_nonneg_left hind_le hε₁
        linarith
      · have heq : conceptualSplit2 φ Φp ε ε₁ Φ₁ = Φ₁ := by
          rw [conceptualSplit2]
          exact dite_eq_right h
        rw [heq]
        refine ⟨le_rfl, hle, fun K hK ↦ h ⟨K, hK⟩, ?_⟩
        simp
  rcases hstrong (coClusterCount Φ₁) Φ₁ hle rfl with ⟨h1, h2, hno, hcost⟩
  refine ⟨h1, h2, hno, ?_⟩
  have hsum_le : (∑ u : V,
        if (conceptualSplit2 φ Φp ε ε₁ Φ₁).clusterOf u = Φp.clusterOf u ∧
            Φ₁.clusterOf u ≠ Φp.clusterOf u
        then ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) else 0) ≤
      ∑ u : V, ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) :=
    Finset.sum_le_sum fun u _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
  have hhand := sum_card_admissibleN2_sdiff_eq_two_mul φ Φp ε
  have hmul := mul_le_mul_of_nonneg_left hsum_le hε₁
  rw [hhand] at hmul
  linarith

/-- Size-gap guarantee of `conceptualSplit2` (`main.tex:844, 860`): for every `u`, either
`Φ₂.clusterOf u = K_u` or `|Φ₂.clusterOf u| > |K_u| + ε₁ * |Ñ_u² \ K_u|`. -/
theorem conceptualSplit2_size_gap (φ : CCCInstance V L) (Φp Φ₁ : ChromaticClustering V L)
    {ε ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (hle : Φ₁ ≤ Φp) (u : V) :
    let Φ₂ := conceptualSplit2 φ Φp ε ε₁ Φ₁
    Φ₂.clusterOf u = Φp.clusterOf u ∨
      ((Φp.clusterOf u).card : ℝ) +
        ε₁ * ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) <
      ((Φ₂.clusterOf u).card : ℝ) := by
  rcases conceptualSplit2_properties φ Φp hε₁ Φ₁ hle with ⟨_, hle2, hno, _⟩
  set Φ₂ := conceptualSplit2 φ Φp ε ε₁ Φ₁
  by_cases hcl : Φ₂.clusterOf u = Φp.clusterOf u
  · exact Or.inl hcl
  · right
    have hK_sub : Φp.clusterOf u ⊆ Φ₂.clusterOf u := by
      intro x hx
      refine (Φ₂.mem_clusterOf u x).2 ?_
      rw [Φ₂.sameCluster_iff]
      intro hneg
      have h2 := (ChromaticClustering.le_iff Φ₂ Φp).1 hle2 u x
      rw [hneg] at h2
      exact ((Φp.sameCluster_iff u x).1 ((Φp.mem_clusterOf u x).1 hx))
        (le_antisymm (CCCLabel.le_neg _) h2)
    have hstrict : ∃ a ∈ Φp.clusterOf u, ∃ b ∉ Φp.clusterOf u, Φ₂.sameCluster a b := by
      by_contra hall
      push Not at hall
      apply hcl
      refine Finset.Subset.antisymm (fun x hx ↦ ?_) hK_sub
      by_contra hxnot
      exact hall u (Φp.self_mem_clusterOf u) x hxnot ((Φ₂.mem_clusterOf u x).1 hx)
    by_contra hle_size
    push Not at hle_size
    apply hno (Φp.clusterOf u)
    refine ⟨(Φp.mem_clusters_iff _).2 ⟨u, rfl⟩, hstrict, fun w hw ↦ ?_⟩
    have hwp : Φp.clusterOf w = Φp.clusterOf u := Φp.clusterOf_eq_of_mem hw
    have hw2 : Φ₂.clusterOf w = Φ₂.clusterOf u := Φ₂.clusterOf_eq_of_mem (hK_sub hw)
    rw [hw2, admissibleN2_congr_atom φ Φp ε hwp]
    exact hle_size

end ConceptualSplit2

/-! ### Bounded Chromatic Sub-Cluster LP (`eq:sLP_CCC`, `main.tex:849-868`) -/

/-- Variables `{y_S^{s, c}}` of the bounded chromatic sub-cluster LP (`main.tex:838, 849-863`). -/
structure BSCLPSol (V L : Type*) [DecidableEq V] where
  /-- Fractional count `y_S^{s, c}` of clusters of size `s` and color `c` containing `S`. -/
  val : ℕ → L → Finset V → ℝ

section BSCLPDef

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- Sum over valid cluster sizes `1 ≤ s ≤ |V|`: `y_S^c = ∑_s y_S^{s, c}`. -/
@[expose] def BSCLPSol.sumS (y : BSCLPSol V L) (c : L) (S : Finset V) : ℝ :=
  ∑ s ∈ Finset.Icc 1 (Fintype.card V), y.val s c S

omit [Fintype L] [DecidableEq L] in
/-- Expansion of `BSCLPSol.sumS`. -/
theorem BSCLPSol.sumS_eq (y : BSCLPSol V L) (c : L) (S : Finset V) :
    y.sumS c S = ∑ s ∈ Finset.Icc 1 (Fintype.card V), y.val s c S := rfl

/-- Sum over all valid sizes and colors: `y_S = ∑_c y_S^c`. -/
@[expose] def BSCLPSol.sumSC (y : BSCLPSol V L) (S : Finset V) : ℝ :=
  ∑ c : L, y.sumS c S

omit [DecidableEq L] in
/-- Expansion of `BSCLPSol.sumSC`. -/
theorem BSCLPSol.sumSC_eq (y : BSCLPSol V L) (S : Finset V) :
    y.sumSC S = ∑ c : L, y.sumS c S := rfl

/-- Total fractional number of clusters of color `c`: `y_∅^c`. -/
@[expose] def BSCLPSol.emptyColor (y : BSCLPSol V L) (c : L) : ℝ :=
  y.sumS c ∅

omit [Fintype L] [DecidableEq L] in
/-- Expansion of `BSCLPSol.emptyColor`. -/
theorem BSCLPSol.emptyColor_eq (y : BSCLPSol V L) (c : L) :
    y.emptyColor c = y.sumS c ∅ := rfl

/-- Total fractional number of clusters across all colors: `y_∅`. -/
@[expose] def BSCLPSol.emptyTotal (y : BSCLPSol V L) : ℝ :=
  y.sumSC ∅

omit [DecidableEq L] in
/-- Expansion of `BSCLPSol.emptyTotal`. -/
theorem BSCLPSol.emptyTotal_eq (y : BSCLPSol V L) :
    y.emptyTotal = y.sumSC ∅ := rfl

/-- Objective of the bounded chromatic sub-cluster LP (`main.tex:850`):
`∑_{φ(uv) ∈ L} (1 - y_{uv}^{φ(uv)}) + ∑_{φ(uv) = γ} y_{uv}` over unordered pairs `{u, v}`. -/
@[expose] noncomputable def bsclpObj (φ : CCCInstance V L) (y : BSCLPSol V L) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if u = v then 0
    else match φ.edge u v with
      | CCCLabel.color c => 1 - y.sumS c {u, v}
      | CCCLabel.neg => y.sumSC {u, v}
      | CCCLabel.diag => 0

omit [DecidableEq L] in
/-- Expansion of `bsclpObj`. -/
theorem bsclpObj_eq (φ : CCCInstance V L) (y : BSCLPSol V L) :
    bsclpObj φ y = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      if u = v then 0
      else match φ.edge u v with
        | CCCLabel.color c => 1 - y.sumS c {u, v}
        | CCCLabel.neg => y.sumSC {u, v}
        | CCCLabel.diag => 0 := rfl

/-- Feasibility predicate for the bounded chromatic sub-cluster LP (`eq:sLP_CCC`,
`main.tex:852-863`), with the Case-1 repaired cluster-size range `1 ≤ s ≤ |V|` and subset-size
bound `|S| ≤ r`. -/
structure BSCLPFeasible (φ : CCCInstance V L) (Φp : ChromaticClustering V L)
    (ε ε₁ : ℝ) (r : ℕ) (y : BSCLPSol V L) : Prop where
  /-- Zero outside the active variable domain `1 ≤ s ≤ |V|` and `|S| ≤ r`. -/
  support_zero : ∀ s c S, (s = 0 ∨ Fintype.card V < s ∨ r < S.card) → y.val s c S = 0
  /-- Nonnegativity `y_S^{s, c} ≥ 0` (`main.tex:857`). -/
  nonneg : ∀ s c S, 0 ≤ y.val s c S
  /-- Vertex coverage `y_u = 1` (`main.tex:853`). -/
  vertex_one : ∀ u : V, y.sumSC {u} = 1
  /-- Size transition `(1 / s) ∑_{u ∈ V} y_{S ∪ {u}}^{s, c} = y_S^{s, c}` (`main.tex:855`). -/
  trans : ∀ s ∈ Finset.Icc 1 (Fintype.card V), ∀ c : L, ∀ S : Finset V,
    S.card + 1 ≤ r → (1 / (s : ℝ)) * ∑ u : V, y.val s c (insert u S) = y.val s c S
  /-- Atom preservation `y_{uv}^{Φ^p(K)} = 1` for distinct `u, v ∈ K` (`main.tex:858`). -/
  atom_preserve : ∀ u v : V, ∀ c : L, Φp.val u v = CCCLabel.color c → y.sumS c {u, v} = 1
  /-- Admissible support `y_{uv}^c = 0` for `v ∉ Ñ_u²` (`main.tex:859`). -/
  admissible_support : ∀ u v : V, ∀ c : L, v ∉ admissibleN2 φ Φp ε u → y.sumS c {u, v} = 0
  /-- Size gap (`eq:size`, `main.tex:860`): `y_u^{s, c} = 0` for
  `s ≠ |K_u|` and `s ≤ |K_u| + ε₁ * |Ñ_u² \ K_u|`. -/
  size_gap : ∀ u : V, ∀ s : ℕ, ∀ c : L, s ≠ (Φp.clusterOf u).card →
    (s : ℝ) ≤ ((Φp.clusterOf u).card : ℝ) +
      ε₁ * ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) →
    y.val s c {u} = 0
  /-- Inclusion-exclusion bounds `∑_{T' ⊆ T} (-1)^|T'| y_{S ∪ T'}^{s, c} ∈ [0, y_S^{s, c}]`
  (`main.tex:861-862`). -/
  incl_excl : ∀ s ∈ Finset.Icc 1 (Fintype.card V), ∀ c : L, ∀ S T : Finset V,
    Disjoint S T → (S ∪ T).card ≤ r →
    0 ≤ ∑ T' ∈ T.powerset, (-1 : ℝ) ^ T'.card * y.val s c (S ∪ T') ∧
      ∑ T' ∈ T.powerset, (-1 : ℝ) ^ T'.card * y.val s c (S ∪ T') ≤ y.val s c S

/-! ### Structural properties of feasible BSCLP solutions -/

/-- `y.val s c` is antitone in `S` on subsets of size `≤ r`. -/
theorem BSCLPFeasible.mono {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r : ℕ} {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (Fintype.card V)) (c : L)
    {A B : Finset V} (hAB : A ⊆ B) (hBr : B.card ≤ r) :
    y.val s c B ≤ y.val s c A := by
  have hstep : ∀ (X : Finset V) (x : V), x ∉ X → (insert x X).card ≤ r →
      y.val s c (insert x X) ≤ y.val s c X := by
    intro X x hx hcard
    have hdisj : Disjoint X {x} := Finset.disjoint_singleton_right.2 hx
    have hcard' : (X ∪ {x}).card ≤ r := by
      simpa [Finset.union_singleton] using hcard
    have hie := (hy.incl_excl s hs c X {x} hdisj hcard').1
    have hpow : ({x} : Finset V).powerset = {∅, {x}} := by
      ext T; simp [Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (Finset.empty_ne_singleton x)] at hie
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.union_empty, Finset.card_singleton,
      pow_one, neg_mul, one_mul, Finset.union_singleton] at hie
    linarith
  induction hD : B \ A using Finset.induction_on generalizing A with
  | empty =>
    have heq : A = B := Finset.Subset.antisymm hAB (Finset.sdiff_eq_empty_iff_subset.1 hD)
    rw [heq]
  | insert x D hx ih =>
    have hxB : x ∈ B := (Finset.mem_sdiff.1 (hD ▸ Finset.mem_insert_self x D)).1
    have hxA : x ∉ A := (Finset.mem_sdiff.1 (hD ▸ Finset.mem_insert_self x D)).2
    have hsub' : insert x A ⊆ B := Finset.insert_subset hxB hAB
    have hcard' : (insert x A).card ≤ r := (Finset.card_le_card hsub').trans hBr
    have hD' : B \ insert x A = D := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨hzB, hzx, hzA⟩
        have : z ∈ insert x D := hD ▸ Finset.mem_sdiff.2 ⟨hzB, hzA⟩
        exact (Finset.mem_insert.1 this).resolve_left hzx
      · intro hzD
        have hzBA : z ∈ B \ A := hD ▸ Finset.mem_insert_of_mem hzD
        exact ⟨(Finset.mem_sdiff.1 hzBA).1, fun hzx ↦ hx (hzx ▸ hzD), (Finset.mem_sdiff.1 hzBA).2⟩
    exact (ih hsub' hD').trans (hstep A x hxA hcard')

/-- Monotonicity of `y.sumS c` on subsets of size `≤ r`. -/
theorem BSCLPFeasible.sumS_mono {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r : ℕ} {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    (c : L) {A B : Finset V} (hAB : A ⊆ B) (hBr : B.card ≤ r) :
    y.sumS c B ≤ y.sumS c A :=
  Finset.sum_le_sum fun _ hs ↦ hy.mono hs c hAB hBr

/-- Upper bound `y.val s c S ≤ Fintype.card V` for every feasible BSCLP solution (`r ≥ 1`). -/
theorem BSCLPFeasible.val_le_card {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r : ℕ} (hr : 1 ≤ r) {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    (s : ℕ) (c : L) (S : Finset V) :
    y.val s c S ≤ (Fintype.card V : ℝ) := by
  by_cases hdom : s ∈ Finset.Icc 1 (Fintype.card V) ∧ S.card ≤ r
  · rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · have ht := hy.trans s hdom.1 c ∅ (by simpa using hr)
      rw [← ht]
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hdom.1).1
      have hdiv : (1 / (s : ℝ)) ≤ 1 := div_le_one_of_le₀ hs1 (by linarith)
      have hsum_le : (∑ u : V, y.val s c (insert u ∅)) ≤ (Fintype.card V : ℝ) := by
        calc (∑ u : V, y.val s c {u})
            ≤ ∑ u : V, y.sumSC {u} := Finset.sum_le_sum fun u _ ↦ by
              have h1 : y.val s c {u} ≤ y.sumS c {u} :=
                Finset.single_le_sum (fun s' _ ↦ hy.nonneg s' c {u}) hdom.1
              have h2 : y.sumS c {u} ≤ y.sumSC {u} :=
                Finset.single_le_sum (fun c' _ ↦
                  Finset.sum_nonneg fun s' _ ↦ hy.nonneg s' c' {u}) (Finset.mem_univ c)
              exact h1.trans h2
          _ = ∑ _u : V, (1 : ℝ) := Finset.sum_congr rfl fun u _ ↦ hy.vertex_one u
          _ = (Fintype.card V : ℝ) := by simp
      have hsum_nn : 0 ≤ ∑ u : V, y.val s c (insert u ∅) :=
        Finset.sum_nonneg fun u _ ↦ hy.nonneg s c _
      calc (1 / (s : ℝ)) * ∑ u : V, y.val s c (insert u ∅)
          ≤ 1 * ∑ u : V, y.val s c (insert u ∅) := mul_le_mul_of_nonneg_right hdiv hsum_nn
        _ = ∑ u : V, y.val s c (insert u ∅) := one_mul _
        _ ≤ (Fintype.card V : ℝ) := hsum_le
    · have h1 : y.val s c S ≤ y.val s c {u} :=
        hy.mono hdom.1 c (Finset.singleton_subset_iff.2 hu) hdom.2
      have h2 : y.val s c {u} ≤ y.sumSC {u} := by
        have ha : y.val s c {u} ≤ y.sumS c {u} :=
          Finset.single_le_sum (fun s' _ ↦ hy.nonneg s' c {u}) hdom.1
        have hb : y.sumS c {u} ≤ y.sumSC {u} :=
          Finset.single_le_sum (fun c' _ ↦
            Finset.sum_nonneg fun s' _ ↦ hy.nonneg s' c' {u}) (Finset.mem_univ c)
        exact ha.trans hb
      have hcard_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
        have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨u⟩
        exact_mod_cast this
      linarith [hy.vertex_one u]
  · have hzero : y.val s c S = 0 := by
      apply hy.support_zero
      simp only [Finset.mem_Icc, not_and_or, not_le] at hdom
      rcases hdom with (h1 | h2) | h3
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rw [hzero]
    exact Nat.cast_nonneg _

/-- Atom-preserving insertion invariance: if `a ∈ R`, `Φp.clusterOf a = Φp.clusterOf b`, and
`|R| + 1 ≤ r`, then `y.val s c R = y.val s c (insert b R)` for every `(s, c)`. -/
theorem BSCLPFeasible.val_insert_atom {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r : ℕ} {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (Fintype.card V)) (c : L)
    {R : Finset V} (hRr : R.card + 1 ≤ r) {a b : V} (haR : a ∈ R)
    (hab : Φp.clusterOf a = Φp.clusterOf b) :
    y.val s c R = y.val s c (insert b R) := by
  by_cases hba : b ∈ R
  · rw [Finset.insert_eq_of_mem hba]
  · have hab_ne : a ≠ b := fun heq ↦ hba (heq ▸ haR)
    have hval_ab : ∃ cK : L, Φp.val a b = CCCLabel.color cK := by
      have hsame : Φp.sameCluster a b := (Φp.mem_clusterOf a b).1 (hab ▸ Φp.self_mem_clusterOf b)
      cases hv : Φp.val a b with
      | diag => exact absurd hv (Φp.val_ne_diag hab_ne)
      | neg => exact absurd hv ((Φp.sameCluster_iff a b).1 hsame)
      | color cK => exact ⟨cK, rfl⟩
    rcases hval_ab with ⟨cK, hcK⟩
    have h2r : ({a, b} : Finset V).card ≤ r := by
      have h1 : 1 ≤ R.card := Finset.card_pos.2 ⟨a, haR⟩
      have h2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    have hbase : y.val s c {a} = y.val s c {a, b} := by
      have hsum_cK : y.sumS cK {a, b} = 1 := hy.atom_preserve a b cK hcK
      have hle_a : y.sumS cK {a, b} ≤ y.sumS cK {a} :=
        hy.sumS_mono cK (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a {b})) h2r
      have hle_all : y.sumS cK {a} ≤ y.sumSC {a} :=
        Finset.single_le_sum (fun c' _ ↦
          Finset.sum_nonneg fun s' _ ↦ hy.nonneg s' c' {a}) (Finset.mem_univ cK)
      have hsc_one : y.sumSC {a} = 1 := hy.vertex_one a
      have hcK_eq : y.sumS cK {a} = 1 := by linarith
      by_cases hcc : c = cK
      · subst hcc
        have hdiff_zero : ∑ s' ∈ Finset.Icc 1 (Fintype.card V),
            (y.val s' c {a} - y.val s' c {a, b}) = 0 := by
          rw [Finset.sum_sub_distrib]
          change y.sumS c {a} - y.sumS c {a, b} = 0
          linarith
        have hnn : ∀ s' ∈ Finset.Icc 1 (Fintype.card V),
            0 ≤ y.val s' c {a} - y.val s' c {a, b} := fun s' hs' ↦
          sub_nonneg.2 (hy.mono hs' c
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a {b})) h2r)
        have hpt := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hdiff_zero s hs
        linarith
      · have hother_zero : y.sumS c {a} = 0 := by
          have hsub : y.sumS c {a} + y.sumS cK {a} ≤ y.sumSC {a} := by
            unfold BSCLPSol.sumSC
            have hpair : ({c, cK} : Finset L) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c' ↦ y.sumS c' {a}) hpair
              (fun c' _ _ ↦ Finset.sum_nonneg fun s' _ ↦ hy.nonneg s' c' {a})
            rwa [Finset.sum_pair hcc] at hle
          have hnn : 0 ≤ y.sumS c {a} := Finset.sum_nonneg fun s' _ ↦ hy.nonneg s' c {a}
          linarith
        have ha0 : y.val s c {a} = 0 := by
          have hle : y.val s c {a} ≤ y.sumS c {a} :=
            Finset.single_le_sum (fun s' _ ↦ hy.nonneg s' c {a}) hs
          have hnn := hy.nonneg s c {a}
          linarith
        have hab0 : y.val s c {a, b} = 0 := by
          have hle := hy.mono hs c
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a {b})) h2r
          have hnn := hy.nonneg s c {a, b}
          linarith
        linarith
    -- Induction on `D = R.erase a`: `y(A) - y(insert b A)` decreases when inserting `x`.
    have hind : ∀ (D : Finset V), a ∉ D → b ∉ D → (insert a D).card + 1 ≤ r →
        y.val s c (insert a D) = y.val s c (insert b (insert a D)) := by
      intro D
      induction D using Finset.induction_on with
      | empty =>
        intro _ _ _
        have hpair : insert b (insert a (∅ : Finset V)) = {a, b} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            or_false]; tauto
        have hsng : insert a (∅ : Finset V) = {a} := rfl
        rw [hpair, hsng]
        exact hbase
      | insert x D' hx ih =>
        intro haD hbD hcard
        have haD' : a ∉ D' := fun h ↦ haD (Finset.mem_insert_of_mem h)
        have hbD' : b ∉ D' := fun h ↦ hbD (Finset.mem_insert_of_mem h)
        have hax : x ≠ a := fun h ↦ haD (h ▸ Finset.mem_insert_self x D')
        have hbx : x ≠ b := fun h ↦ hbD (h ▸ Finset.mem_insert_self x D')
        set A := insert a D'
        have hxA : x ∉ A := by simp [A, hax, hx]
        have hbA : b ∉ A := by simp [A, hab_ne.symm, hbD']
        have hAcard : A.card + 1 ≤ r := by
          have hsub : A ⊆ insert a (insert x D') :=
            Finset.insert_subset_insert a (Finset.subset_insert x D')
          exact (Nat.add_le_add_right (Finset.card_le_card hsub) 1).trans hcard
        have hih := ih haD' hbD' hAcard
        have hdisj : Disjoint A {b, x} := by
          rw [Finset.disjoint_right]
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hbA
          · exact hxA
        have hUcard : (A ∪ {b, x}).card ≤ r := by
          have heq : A ∪ {b, x} = insert b (insert a (insert x D')) := by
            ext z; simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
          rw [heq]
          exact (Finset.card_insert_le _ _).trans hcard
        have hie := (hy.incl_excl s hs c A {b, x} hdisj hUcard).1
        have hpow : ({b, x} : Finset V).powerset = {∅, {b}, {x}, {b, x}} := by
          ext T
          simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hT
            by_cases hbT : b ∈ T <;> by_cases hxT : x ∈ T
            · right; right; right; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun hz ↦ by simpa using hT hz,
                fun hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
            · right; left; ext z; simp only [Finset.mem_singleton]
              exact ⟨fun hz ↦ (by simpa using hT hz : z = b ∨ z = x).resolve_right
                (fun h ↦ hxT (h ▸ hz)), fun h ↦ h ▸ hbT⟩
            · right; right; left; ext z; simp only [Finset.mem_singleton]
              exact ⟨fun hz ↦ (by simpa using hT hz : z = b ∨ z = x).resolve_left
                (fun h ↦ hbT (h ▸ hz)), fun h ↦ h ▸ hxT⟩
            · left; ext z; simp only [Finset.notMem_empty, iff_false]
              intro hz
              rcases (by simpa using hT hz : z = b ∨ z = x) with rfl | rfl <;> contradiction
          · rintro (rfl | rfl | rfl | rfl) <;> simp
        rw [hpow] at hie
        have h1ne : (∅ : Finset V) ∉ ({({b} : Finset V), {x}, {b, x}} : Finset (Finset V)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Finset.empty_ne_singleton b, Finset.empty_ne_singleton x,
            (Finset.insert_ne_empty b {x}).symm⟩
        have h2ne : ({b} : Finset V) ∉ ({({x} : Finset V), {b, x}} : Finset (Finset V)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h ↦ hbx ((Finset.singleton_inj.1 h).symm), fun h ↦ ?_⟩
          have : x ∈ ({b} : Finset V) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
          exact hbx (Finset.mem_singleton.1 this)
        have h3ne : ({x} : Finset V) ∉ ({({b, x} : Finset V)} : Finset (Finset V)) := by
          simp only [Finset.mem_singleton]
          intro h
          have : b ∈ ({x} : Finset V) := h ▸ Finset.mem_insert_self b {x}
          exact hbx (Finset.mem_singleton.1 this).symm
        rw [Finset.sum_insert h1ne, Finset.sum_insert h2ne, Finset.sum_insert h3ne,
          Finset.sum_singleton] at hie
        simp only [Finset.card_empty, pow_zero, one_mul, Finset.union_empty, Finset.card_singleton,
          pow_one, neg_mul, Finset.card_pair hbx.symm] at hie
        have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
        rw [hsq, one_mul] at hie
        have hUb : A ∪ {b} = insert b A := by ext z; simp
        have hUx : A ∪ {x} = insert a (insert x D') := by ext z; simp [A]
        have hUbx : A ∪ {b, x} = insert b (insert a (insert x D')) := by ext z; simp [A]
        rw [hUb, hUx, hUbx] at hie
        have hmono : y.val s c (insert b (insert a (insert x D'))) ≤
            y.val s c (insert a (insert x D')) :=
          hy.mono hs c (Finset.subset_insert _ _) ((Finset.card_insert_le _ _).trans hcard)
        linarith
    have hR_eq : insert a (R.erase a) = R := Finset.insert_erase haR
    have hres := hind (R.erase a) (Finset.notMem_erase a R)
      (fun h ↦ hba (Finset.mem_of_mem_erase h)) (by rwa [hR_eq])
    rwa [hR_eq] at hres

/-! ### Integral BSCLP solution from a clustering and existence of optimal BSCLP solution -/

/-- Canonical color of vertex `u`'s cluster in `Φ`, defaulting to `c₀` on singleton clusters. -/
noncomputable def bsclpClusterColorOf (c₀ : L) (Φ : ChromaticClustering V L) (u : V) : L :=
  match Φ.clusterLabel u with
  | CCCLabel.color c => c
  | _ => c₀

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
private theorem bsclpClusterColorOf_eq_of_sameCluster (c₀ : L) (Φ : ChromaticClustering V L)
    {u v : V} (h : Φ.sameCluster u v) :
    bsclpClusterColorOf c₀ Φ u = bsclpClusterColorOf c₀ Φ v := by
  unfold bsclpClusterColorOf
  rw [Φ.clusterLabel_eq_of_sameCluster h]

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
private theorem bsclpClusterColorOf_eq_of_val (c₀ : L) (Φ : ChromaticClustering V L)
    {u v : V} {c : L} (h : Φ.val u v = CCCLabel.color c) :
    bsclpClusterColorOf c₀ Φ u = c := by
  have huv : u ≠ v := fun heq ↦ by subst heq; simp at h
  have hsame : Φ.sameCluster u v := (Φ.sameCluster_iff u v).2 (by simp [h])
  unfold bsclpClusterColorOf
  rw [Φ.clusterLabel_eq_val huv hsame, h]

/-- Canonical color of a cluster `C ∈ Φ.clusters`. -/
noncomputable def bsclpClusterColor (c₀ : L) (Φ : ChromaticClustering V L) (C : Finset V) : L := by
  classical
  exact if h : C.Nonempty then bsclpClusterColorOf c₀ Φ h.choose else c₀

omit [Fintype L] in
private theorem bsclpClusterColor_eq_of_mem (c₀ : L) (Φ : ChromaticClustering V L)
    {C : Finset V} (hC : C ∈ Φ.clusters) {u : V} (hu : u ∈ C) :
    bsclpClusterColor c₀ Φ C = bsclpClusterColorOf c₀ Φ u := by
  have hne : C.Nonempty := ⟨u, hu⟩
  unfold bsclpClusterColor
  rw [dite_eq_left hne]
  rcases (Φ.mem_clusters_iff C).1 hC with ⟨w, rfl⟩
  exact bsclpClusterColorOf_eq_of_sameCluster c₀ Φ
    (Φ.sameCluster_trans (Φ.sameCluster_symm ((Φ.mem_clusterOf w _).1 hne.choose_spec))
      ((Φ.mem_clusterOf w u).1 hu))

/-- Integral BSCLP solution associated to a clustering `Φ` (defaulting singleton colors to `c₀`). -/
noncomputable def bsclpOfClustering (c₀ : L) (Φ : ChromaticClustering V L) (r : ℕ) :
    BSCLPSol V L where
  val s c S := by
    classical
    exact if 1 ≤ s ∧ s ≤ Fintype.card V ∧ S.card ≤ r then
      ((Φ.clusters.filter fun C ↦ C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ S ⊆ C).card : ℝ)
    else 0

/-- Alternating powerset sum `∑_{C ⊆ S} (-1)^|C| = if S = ∅ then 1 else 0`. -/
private theorem sum_powerset_neg_one_bsclp {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ C ∈ S.powerset, (-1 : ℝ) ^ C.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [Finset.powerset_insert, Finset.sum_union, ite_eq_right hne]
    · rw [Finset.sum_image (by
        intro x hx y hy heq
        have hxa : a ∉ x := fun h ↦ ha (Finset.mem_powerset.1 hx h)
        have hya : a ∉ y := fun h ↦ ha (Finset.mem_powerset.1 hy h)
        have h1 := congrArg (fun t ↦ Finset.erase t a) heq
        rwa [Finset.erase_insert hxa, Finset.erase_insert hya] at h1)]
      have hterm : ∀ x ∈ s.powerset, (-1 : ℝ) ^ (insert a x).card = -((-1 : ℝ) ^ x.card) := by
        intro x hx
        have hxa : a ∉ x := fun h ↦ ha (Finset.mem_powerset.1 hx h)
        rw [Finset.card_insert_of_notMem hxa, pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_neg_cancel]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.1 hx2 with ⟨y, _, rfl⟩
      exact ha (Finset.mem_powerset.1 hx1 (Finset.mem_insert_self a y))

omit [Fintype L] in
/-- For `u ≠ v` and `r ≥ 2`, `sumS c {u, v}` of `bsclpOfClustering` is `1` iff
`Φ(u, v) = color c`. -/
private theorem bsclpOfClustering_sumS_pair (c₀ : L) (Φ : ChromaticClustering V L) {r : ℕ}
    (hr : 2 ≤ r) {u v : V} (huv : u ≠ v) (c : L) :
    (bsclpOfClustering c₀ Φ r).sumS c {u, v} =
      if Φ.val u v = CCCLabel.color c then 1 else 0 := by
  classical
  unfold BSCLPSol.sumS bsclpOfClustering
  dsimp only
  have h2r : ({u, v} : Finset V).card ≤ r := (Finset.card_le_two).trans hr
  have hterm : ∀ s ∈ Finset.Icc 1 (Fintype.card V),
      (if 1 ≤ s ∧ s ≤ Fintype.card V ∧ ({u, v} : Finset V).card ≤ r then
        ((Φ.clusters.filter fun C ↦
          C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ {u, v} ⊆ C).card : ℝ)
      else 0) =
      if (Φ.clusterOf u).card = s ∧ Φ.val u v = CCCLabel.color c then 1 else 0 := by
    intro s hs
    rcases Finset.mem_Icc.1 hs with ⟨hs1, hsn⟩
    rw [ite_eq_left ⟨hs1, hsn, h2r⟩]
    by_cases hcond : (Φ.clusterOf u).card = s ∧ Φ.val u v = CCCLabel.color c
    · rw [ite_eq_left hcond]
      have hsame : Φ.sameCluster u v := (Φ.sameCluster_iff u v).2 (by simp [hcond.2])
      have hcol : bsclpClusterColor c₀ Φ (Φ.clusterOf u) = c := by
        rw [bsclpClusterColor_eq_of_mem c₀ Φ ((Φ.mem_clusters_iff _).2 ⟨u, rfl⟩)
          (Φ.self_mem_clusterOf u)]
        exact bsclpClusterColorOf_eq_of_val c₀ Φ hcond.2
      have hfilt : (Φ.clusters.filter fun C ↦
          C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ {u, v} ⊆ C) = {Φ.clusterOf u} := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hC, _, _, hsub⟩
          rcases (Φ.mem_clusters_iff C).1 hC with ⟨w, rfl⟩
          exact (Φ.clusterOf_eq_of_mem (hsub (Finset.mem_insert_self u {v}))).symm
        · rintro rfl
          refine ⟨(Φ.mem_clusters_iff _).2 ⟨u, rfl⟩, hcond.1, hcol, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Φ.self_mem_clusterOf x
          · exact (Φ.mem_clusterOf u x).2 hsame
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    · rw [ite_eq_right hcond]
      have hemp : (Φ.clusters.filter fun C ↦
          C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ {u, v} ⊆ C) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro C hC ⟨hcard, hcol, hsub⟩
        have huC : u ∈ C := hsub (Finset.mem_insert_self u {v})
        have hvC : v ∈ C := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        have hCeq : C = Φ.clusterOf u := by
          rcases (Φ.mem_clusters_iff C).1 hC with ⟨w, rfl⟩
          exact (Φ.clusterOf_eq_of_mem huC).symm
        have hsame : Φ.sameCluster u v := (Φ.mem_clusterOf u v).1 (hCeq ▸ hvC)
        have hval_c : Φ.val u v = CCCLabel.color c := by
          have h1 := bsclpClusterColor_eq_of_mem c₀ Φ hC huC
          rw [hcol] at h1
          cases hv : Φ.val u v with
          | diag => exact absurd hv (Φ.val_ne_diag huv)
          | neg => exact absurd hv ((Φ.sameCluster_iff u v).1 hsame)
          | color c' =>
            have h2 := bsclpClusterColorOf_eq_of_val c₀ Φ hv
            rw [h2] at h1
            rw [h1]
        exact hcond ⟨hCeq ▸ hcard, hval_c⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hval : Φ.val u v = CCCLabel.color c
  · rw [ite_eq_left hval]
    have hmem : (Φ.clusterOf u).card ∈ Finset.Icc 1 (Fintype.card V) :=
      Finset.mem_Icc.2 ⟨(Φ.clusterOf_nonempty u).card_pos, Finset.card_le_univ _⟩
    rw [Finset.sum_eq_single (Φ.clusterOf u).card]
    · simp [hval]
    · intro s _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hval]
    exact Finset.sum_eq_zero fun s _ ↦ by simp [hval]

/-- Integral BSCLP feasibility of a clustering `Φ ≤ Φp` satisfying admissible support and the
size-gap property (`r ≥ 2`). -/
theorem bsclpOfClustering_feasible (c₀ : L) (φ : CCCInstance V L)
    (Φp Φ : ChromaticClustering V L) {ε ε₁ : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hle : Φ ≤ Φp)
    (hadm : ∀ u v c, Φ.val u v = CCCLabel.color c → v ∉ Φp.clusterOf u →
      isAdmissibleEdge φ Φp ε u v)
    (hgap : ∀ u : V, Φ.clusterOf u = Φp.clusterOf u ∨
      ((Φp.clusterOf u).card : ℝ) +
        ε₁ * ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) <
      ((Φ.clusterOf u).card : ℝ)) :
    BSCLPFeasible φ Φp ε ε₁ r (bsclpOfClustering c₀ Φ r) where
  support_zero s c S h := by
    classical
    dsimp only [bsclpOfClustering]
    refine ite_eq_right fun hdom ↦ ?_
    rcases h with rfl | hgt | hS
    · omega
    · omega
    · omega
  nonneg s c S := by
    classical
    dsimp only [bsclpOfClustering]
    split_ifs <;> positivity
  vertex_one u := by
    classical
    dsimp only [BSCLPSol.sumSC, BSCLPSol.sumS, bsclpOfClustering]
    have h1r : ({u} : Finset V).card ≤ r := by simp; omega
    have hinner : ∀ c : L, ∀ s ∈ Finset.Icc 1 (Fintype.card V),
        (if 1 ≤ s ∧ s ≤ Fintype.card V ∧ ({u} : Finset V).card ≤ r then
          ((Φ.clusters.filter fun C ↦
            C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ {u} ⊆ C).card : ℝ)
        else 0) =
        if (Φ.clusterOf u).card = s ∧ bsclpClusterColorOf c₀ Φ u = c then 1 else 0 := by
      intro c s hs
      rcases Finset.mem_Icc.1 hs with ⟨hs1, hsn⟩
      rw [ite_eq_left ⟨hs1, hsn, h1r⟩]
      by_cases hcond : (Φ.clusterOf u).card = s ∧ bsclpClusterColorOf c₀ Φ u = c
      · rw [ite_eq_left hcond]
        have hfilt : (Φ.clusters.filter fun C ↦
            C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ {u} ⊆ C) = {Φ.clusterOf u} := by
          ext C
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.singleton_subset_iff]
          constructor
          · rintro ⟨hC, _, _, huC⟩
            rcases (Φ.mem_clusters_iff C).1 hC with ⟨w, rfl⟩
            exact (Φ.clusterOf_eq_of_mem huC).symm
          · rintro rfl
            refine ⟨(Φ.mem_clusters_iff _).2 ⟨u, rfl⟩, hcond.1, ?_, Φ.self_mem_clusterOf u⟩
            rw [bsclpClusterColor_eq_of_mem c₀ Φ ((Φ.mem_clusters_iff _).2 ⟨u, rfl⟩)
              (Φ.self_mem_clusterOf u), hcond.2]
        rw [hfilt, Finset.card_singleton, Nat.cast_one]
      · rw [ite_eq_right hcond]
        have hemp : (Φ.clusters.filter fun C ↦
            C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ {u} ⊆ C) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro C hC ⟨hcard, hcol, hsub⟩
          have huC : u ∈ C := hsub (Finset.mem_singleton_self u)
          have hCeq : C = Φ.clusterOf u := by
            rcases (Φ.mem_clusters_iff C).1 hC with ⟨w, rfl⟩
            exact (Φ.clusterOf_eq_of_mem huC).symm
          have hcol' : bsclpClusterColorOf c₀ Φ u = c := by
            rw [← bsclpClusterColor_eq_of_mem c₀ Φ hC huC, hcol]
          exact hcond ⟨hCeq ▸ hcard, hcol'⟩
        rw [hemp, Finset.card_empty, Nat.cast_zero]
    have h1 : ∀ c : L, (∑ s ∈ Finset.Icc 1 (Fintype.card V),
        if 1 ≤ s ∧ s ≤ Fintype.card V ∧ ({u} : Finset V).card ≤ r then
          ((Φ.clusters.filter fun C ↦
            C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ {u} ⊆ C).card : ℝ)
        else 0) = if bsclpClusterColorOf c₀ Φ u = c then 1 else 0 := by
      intro c
      rw [Finset.sum_congr rfl (hinner c)]
      by_cases hc : bsclpClusterColorOf c₀ Φ u = c
      · rw [ite_eq_left hc]
        have hmem : (Φ.clusterOf u).card ∈ Finset.Icc 1 (Fintype.card V) :=
          Finset.mem_Icc.2 ⟨(Φ.clusterOf_nonempty u).card_pos, Finset.card_le_univ _⟩
        rw [Finset.sum_eq_single (Φ.clusterOf u).card]
        · simp [hc]
        · intro s _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hmem hnot
      · rw [ite_eq_right hc]
        exact Finset.sum_eq_zero fun s _ ↦ by simp [hc]
    simp_rw [h1]
    simp
  trans s hs c S hSr := by
    classical
    rcases Finset.mem_Icc.1 hs with ⟨hs1, hsn⟩
    dsimp only [bsclpOfClustering]
    have hSr0 : S.card ≤ r := Nat.le_of_succ_le hSr
    rw [ite_eq_left ⟨hs1, hsn, hSr0⟩]
    have hterm : ∀ u : V, (if 1 ≤ s ∧ s ≤ Fintype.card V ∧ (insert u S).card ≤ r then
        ((Φ.clusters.filter fun C ↦
          C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ insert u S ⊆ C).card : ℝ)
        else 0) =
        ∑ C ∈ Φ.clusters.filter (fun C ↦
          C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ S ⊆ C),
          if u ∈ C then (1 : ℝ) else 0 := by
      intro u
      have hins : (insert u S).card ≤ r := (Finset.card_insert_le u S).trans hSr
      rw [ite_eq_left ⟨hs1, hsn, hins⟩]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext C
      simp only [Finset.mem_filter, Finset.insert_subset_iff]
      tauto
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ C ∈ Φ.clusters.filter (fun C ↦
        C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ S ⊆ C),
        (∑ u : V, if u ∈ C then (1 : ℝ) else 0) = (s : ℝ) := by
      intro C hC
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.mem_filter.1 hC).2.1
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hs_pos : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    field_simp [hs_pos]
  atom_preserve u v c hp := by
    have huv : u ≠ v := fun heq ↦ by subst heq; simp at hp
    have hle_uv := (ChromaticClustering.le_iff Φ Φp).1 hle u v
    rw [hp, CCCLabel.le_color_iff] at hle_uv
    have hval : Φ.val u v = CCCLabel.color c := hle_uv.resolve_left (Φ.val_ne_diag huv)
    rw [bsclpOfClustering_sumS_pair c₀ Φ hr huv c, ite_eq_left hval]
  admissible_support u v c hv := by
    have huv : u ≠ v := fun heq ↦ by
      subst heq
      exact hv ((mem_admissibleN2_iff φ Φp ε u u).2 (Or.inl (Φp.self_mem_clusterOf u)))
    rw [bsclpOfClustering_sumS_pair c₀ Φ hr huv c]
    refine ite_eq_right fun hval ↦ ?_
    have hvK : v ∉ Φp.clusterOf u := fun h ↦ hv ((mem_admissibleN2_iff φ Φp ε u v).2 (Or.inl h))
    exact hv ((mem_admissibleN2_iff φ Φp ε u v).2 (Or.inr (hadm u v c hval hvK)))
  size_gap u s c hs_ne hs_le := by
    classical
    dsimp only [bsclpOfClustering]
    split_ifs with hdom
    · have hemp : (Φ.clusters.filter fun C ↦
          C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ {u} ⊆ C) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro C hC ⟨hcard, _, hsub⟩
        have hCeq : C = Φ.clusterOf u := by
          rcases (Φ.mem_clusters_iff C).1 hC with ⟨w, rfl⟩
          exact (Φ.clusterOf_eq_of_mem (hsub (Finset.mem_singleton_self u))).symm
        rcases hgap u with hcl | hgt
        · exact hs_ne (by rw [← hcard, hCeq, hcl])
        · rw [← hCeq, hcard] at hgt
          linarith
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    · rfl
  incl_excl s hs c S T hdisj hST := by
    classical
    rcases Finset.mem_Icc.1 hs with ⟨hs1, hsn⟩
    set F := Φ.clusters.filter fun C ↦ C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ S ⊆ C
    have hterm : ∀ T' ∈ T.powerset,
        (-1 : ℝ) ^ T'.card * (bsclpOfClustering c₀ Φ r).val s c (S ∪ T') =
        ∑ C ∈ F, if T' ⊆ C then (-1 : ℝ) ^ T'.card else 0 := by
      intro T' hT'
      have hcard : (S ∪ T').card ≤ r :=
        (Finset.card_le_card
          (Finset.union_subset_union_right (Finset.mem_powerset.1 hT'))).trans hST
      dsimp only [bsclpOfClustering]
      rw [ite_eq_left ⟨hs1, hsn, hcard⟩, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
      have hfeq : (Φ.clusters.filter fun C ↦
          C.card = s ∧ bsclpClusterColor c₀ Φ C = c ∧ S ∪ T' ⊆ C) =
          F.filter fun C ↦ T' ⊆ C := by
        ext C
        simp only [F, Finset.mem_filter, Finset.union_subset_iff]
        tauto
      rw [hfeq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hinner : ∀ C ∈ F,
        (∑ T' ∈ T.powerset, if T' ⊆ C then (-1 : ℝ) ^ T'.card else 0) =
        if T ∩ C = ∅ then (1 : ℝ) else 0 := by
      intro C _
      have hsub : (T ∩ C).powerset ⊆ T.powerset := Finset.powerset_mono.2 Finset.inter_subset_left
      rw [← Finset.sum_subset hsub]
      · have hcongr : ∀ T' ∈ (T ∩ C).powerset,
            (if T' ⊆ C then (-1 : ℝ) ^ T'.card else 0) = (-1 : ℝ) ^ T'.card := fun T' hT' ↦
          ite_eq_left ((Finset.mem_powerset.1 hT').trans Finset.inter_subset_right)
        rw [Finset.sum_congr rfl hcongr, sum_powerset_neg_one_bsclp]
      · intro T' hT' hnot
        refine ite_eq_right fun hT'C ↦ hnot (Finset.mem_powerset.2
          (Finset.subset_inter (Finset.mem_powerset.1 hT') hT'C))
    rw [Finset.sum_congr rfl hinner]
    have hSr : S.card ≤ r := (Finset.card_le_card Finset.subset_union_left).trans hST
    have hvalS : (bsclpOfClustering c₀ Φ r).val s c S = (F.card : ℝ) := by
      dsimp only [bsclpOfClustering]
      rw [ite_eq_left ⟨hs1, hsn, hSr⟩]
    rw [hvalS]
    refine ⟨Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num, ?_⟩
    calc (∑ C ∈ F, if T ∩ C = ∅ then (1 : ℝ) else 0)
        ≤ ∑ _C ∈ F, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = (F.card : ℝ) := by simp

/-- Objective value of `bsclpOfClustering c₀ Φ r` equals `obj φ Φ` (for `r ≥ 2`). -/
theorem bsclpObj_ofClustering (c₀ : L) (φ : CCCInstance V L) (Φ : ChromaticClustering V L)
    {r : ℕ} (hr : 2 ≤ r) :
    bsclpObj φ (bsclpOfClustering c₀ Φ r) = (obj φ Φ : ℝ) := by
  have h2 := two_mul_obj_eq_sum_ite φ Φ
  have hobj : (obj φ Φ : ℝ) = (1 / 2 : ℝ) *
      ∑ u : V, ∑ v : V, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0 := by linarith
  rw [hobj, bsclpObj]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right huv]
    cases hedge : φ.edge u v with
    | diag =>
      exact absurd hedge (φ.edge_ne_diag huv)
    | color c =>
      dsimp only
      rw [bsclpOfClustering_sumS_pair c₀ Φ hr huv c]
      by_cases hval : Φ.val u v = CCCLabel.color c
      · simp [hval]
      · simp [hval, Ne.symm hval]
    | neg =>
      dsimp only
      unfold BSCLPSol.sumSC
      simp_rw [bsclpOfClustering_sumS_pair c₀ Φ hr huv]
      cases hval : Φ.val u v with
      | diag => exact absurd hval (Φ.val_ne_diag huv)
      | neg => simp
      | color c =>
        simp only [CCCLabel.color.injEq, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ c) hnot

private theorem continuous_finset_sum_bsclp {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hrew : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a :=
      funext fun a ↦ Finset.sum_insert hi
    rw [hrew]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Existence of an optimal BSCLP solution (`main.tex:866-868`), with value at most `obj φ Φ` for
any integral feasible clustering `Φ`. -/
theorem exists_optimal_bsclp [Nonempty L] (φ : CCCInstance V L)
    (Φp Φ : ChromaticClustering V L) {ε ε₁ : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hle : Φ ≤ Φp)
    (hadm : ∀ u v c, Φ.val u v = CCCLabel.color c → v ∉ Φp.clusterOf u →
      isAdmissibleEdge φ Φp ε u v)
    (hgap : ∀ u : V, Φ.clusterOf u = Φp.clusterOf u ∨
      ((Φp.clusterOf u).card : ℝ) +
        ε₁ * ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) <
      ((Φ.clusterOf u).card : ℝ)) :
    ∃ y : BSCLPSol V L,
      BSCLPFeasible φ Φp ε ε₁ r y ∧
      (∀ y', BSCLPFeasible φ Φp ε ε₁ r y' → bsclpObj φ y ≤ bsclpObj φ y') ∧
      bsclpObj φ y ≤ (obj φ Φ : ℝ) := by
  let n := Fintype.card V
  let P := Fin (n + 1) → L → Finset V → ℝ
  let ofProd : P → BSCLPSol V L := fun p ↦
    ⟨fun s c S ↦ if h : s < n + 1 then p ⟨s, h⟩ c S else 0⟩
  let toProd : BSCLPSol V L → P := fun y s c S ↦ y.val s.1 c S
  have hof_to : ∀ y : BSCLPSol V L, BSCLPFeasible φ Φp ε ε₁ r y → ofProd (toProd y) = y := by
    intro y hy
    cases y with
    | mk f =>
      dsimp only [ofProd, toProd]
      congr 1; funext s c S
      by_cases hs : s < n + 1
      · simp [hs]
      · rw [dite_eq_right hs]
        exact (hy.support_zero s c S (Or.inr (Or.inl (by omega)))).symm
  let S : Set P := {p : P | BSCLPFeasible φ Φp ε ε₁ r (ofProd p)}
  let B : Set P := Set.pi Set.univ fun _ : Fin (n + 1) ↦
    Set.pi Set.univ fun _ : L ↦ Set.pi Set.univ fun _ : Finset V ↦ Set.Icc (0 : ℝ) (n : ℝ)
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_sub : S ⊆ B := by
    intro p hp s _ c _ T _
    have hnn := hp.nonneg s.1 c T
    have hle_n := hp.val_le_card (by omega : 1 ≤ r) s.1 c T
    dsimp only [ofProd] at hnn hle_n
    simp only [s.2, ↓reduceDIte] at hnn hle_n
    exact ⟨hnn, hle_n⟩
  have hcoord : ∀ (s : ℕ) (c : L) (T : Finset V),
      Continuous (fun p : P ↦ (ofProd p).val s c T) := by
    intro s c T
    dsimp only [ofProd]
    by_cases hs : s < n + 1
    · simp only [hs, ↓reduceDIte]
      exact (continuous_apply T).comp
        ((continuous_apply c).comp (continuous_apply (⟨s, hs⟩ : Fin (n + 1))))
    · simp only [hs, ↓reduceDIte]
      exact continuous_const
  have hsumS_cont : ∀ c T, Continuous (fun p : P ↦ (ofProd p).sumS c T) := fun c T ↦
    continuous_finset_sum_bsclp _ _ fun s _ ↦ hcoord s c T
  have hsumSC_cont : ∀ T, Continuous (fun p : P ↦ (ofProd p).sumSC T) := fun T ↦
    continuous_finset_sum_bsclp _ _ fun c _ ↦ hsumS_cont c T
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {p : P | ∀ s c T, (s = 0 ∨ n < s ∨ r < T.card) →
        (ofProd p).val s c T = 0} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun s ↦ isClosed_iInter fun c ↦ isClosed_iInter fun T ↦
        isClosed_iInter fun _ ↦ isClosed_eq (hcoord s c T) continuous_const
    have h2 : IsClosed {p : P | ∀ s c T, 0 ≤ (ofProd p).val s c T} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun s ↦ isClosed_iInter fun c ↦ isClosed_iInter fun T ↦
        isClosed_le continuous_const (hcoord s c T)
    have h3 : IsClosed {p : P | ∀ u : V, (ofProd p).sumSC {u} = 1} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_eq (hsumSC_cont {u}) continuous_const
    have h4 : IsClosed {p : P | ∀ s ∈ Finset.Icc 1 n, ∀ c : L, ∀ T : Finset V,
        T.card + 1 ≤ r → (1 / (s : ℝ)) * ∑ u : V, (ofProd p).val s c (insert u T) =
          (ofProd p).val s c T} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun c ↦
        isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ (hcoord s c T)
      exact continuous_const.mul (continuous_finset_sum_bsclp _ _ fun u _ ↦ hcoord s c (insert u T))
    have h5 : IsClosed {p : P | ∀ u v : V, ∀ c : L, Φp.val u v = CCCLabel.color c →
        (ofProd p).sumS c {u, v} = 1} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun c ↦
        isClosed_iInter fun _ ↦ isClosed_eq (hsumS_cont c {u, v}) continuous_const
    have h6 : IsClosed {p : P | ∀ u v : V, ∀ c : L, v ∉ admissibleN2 φ Φp ε u →
        (ofProd p).sumS c {u, v} = 0} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun c ↦
        isClosed_iInter fun _ ↦ isClosed_eq (hsumS_cont c {u, v}) continuous_const
    have h7 : IsClosed {p : P | ∀ u : V, ∀ s : ℕ, ∀ c : L, s ≠ (Φp.clusterOf u).card →
        (s : ℝ) ≤ ((Φp.clusterOf u).card : ℝ) +
          ε₁ * ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) →
        (ofProd p).val s c {u} = 0} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_iInter fun s ↦ isClosed_iInter fun c ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_eq (hcoord s c {u}) continuous_const
    have h8 : IsClosed {p : P | ∀ s ∈ Finset.Icc 1 n, ∀ c : L, ∀ A T : Finset V,
        Disjoint A T → (A ∪ T).card ≤ r →
        0 ≤ ∑ T' ∈ T.powerset, (-1 : ℝ) ^ T'.card * (ofProd p).val s c (A ∪ T') ∧
        ∑ T' ∈ T.powerset, (-1 : ℝ) ^ T'.card * (ofProd p).val s c (A ∪ T') ≤
          (ofProd p).val s c A} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun c ↦
        isClosed_iInter fun A ↦ isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ ?_
      have hsumc : Continuous (fun p : P ↦
          ∑ T' ∈ T.powerset, (-1 : ℝ) ^ T'.card * (ofProd p).val s c (A ∪ T')) :=
        continuous_finset_sum_bsclp _ _ fun T' _ ↦ continuous_const.mul (hcoord s c (A ∪ T'))
      exact (isClosed_le continuous_const hsumc).inter (isClosed_le hsumc (hcoord s c A))
    have hEq : S = {p | ∀ s c T, (s = 0 ∨ n < s ∨ r < T.card) → (ofProd p).val s c T = 0} ∩
        ({p | ∀ s c T, 0 ≤ (ofProd p).val s c T} ∩
        ({p | ∀ u : V, (ofProd p).sumSC {u} = 1} ∩
        ({p | ∀ s ∈ Finset.Icc 1 n, ∀ c : L, ∀ T : Finset V, T.card + 1 ≤ r →
            (1 / (s : ℝ)) * ∑ u : V, (ofProd p).val s c (insert u T) = (ofProd p).val s c T} ∩
        ({p | ∀ u v : V, ∀ c : L, Φp.val u v = CCCLabel.color c → (ofProd p).sumS c {u, v} = 1} ∩
        ({p | ∀ u v : V, ∀ c : L, v ∉ admissibleN2 φ Φp ε u → (ofProd p).sumS c {u, v} = 0} ∩
        ({p | ∀ u : V, ∀ s : ℕ, ∀ c : L, s ≠ (Φp.clusterOf u).card →
            (s : ℝ) ≤ ((Φp.clusterOf u).card : ℝ) +
              ε₁ * ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) →
            (ofProd p).val s c {u} = 0} ∩
        {p | ∀ s ∈ Finset.Icc 1 n, ∀ c : L, ∀ A T : Finset V, Disjoint A T → (A ∪ T).card ≤ r →
            0 ≤ ∑ T' ∈ T.powerset, (-1 : ℝ) ^ T'.card * (ofProd p).val s c (A ∪ T') ∧
            ∑ T' ∈ T.powerset, (-1 : ℝ) ^ T'.card * (ofProd p).val s c (A ∪ T') ≤
              (ofProd p).val s c A})))))) := by
      ext p
      constructor
      · intro hp
        exact ⟨hp.support_zero, hp.nonneg, hp.vertex_one, hp.trans, hp.atom_preserve,
          hp.admissible_support, hp.size_gap, hp.incl_excl⟩
      · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    rw [hEq]
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
  have hS_compact : IsCompact S := hB_compact.of_isClosed_subset hS_closed hS_sub
  obtain ⟨c₀⟩ := ‹Nonempty L›
  let y₀ := bsclpOfClustering c₀ Φ r
  have hy₀ : BSCLPFeasible φ Φp ε ε₁ r y₀ :=
    bsclpOfClustering_feasible c₀ φ Φp Φ hr hle hadm hgap
  have hS_ne : S.Nonempty := ⟨toProd y₀, by simpa [S, hof_to y₀ hy₀] using hy₀⟩
  have hcont : Continuous (fun p : P ↦ bsclpObj φ (ofProd p)) := by
    unfold bsclpObj
    refine continuous_const.mul (continuous_finset_sum_bsclp _ _ fun u _ ↦
      continuous_finset_sum_bsclp _ _ fun v _ ↦ ?_)
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte]; exact continuous_const
    · simp only [huv, ↓reduceIte]
      cases φ.edge u v with
      | diag => exact continuous_const
      | color c => exact continuous_const.sub (hsumS_cont c {u, v})
      | neg => exact hsumSC_cont {u, v}
  rcases hS_compact.exists_isMinOn hS_ne hcont.continuousOn with ⟨pmin, hpminS, hmin⟩
  refine ⟨ofProd pmin, hpminS, fun y' hy' ↦ ?_, ?_⟩
  · have hmem : toProd y' ∈ S := by simpa [S, hof_to y' hy'] using hy'
    have hle' := hmin hmem
    simpa [hof_to y' hy'] using hle'
  · have hmem0 : toProd y₀ ∈ S := by simpa [S, hof_to y₀ hy₀] using hy₀
    have hle0 : bsclpObj φ (ofProd pmin) ≤ bsclpObj φ (ofProd (toProd y₀)) := hmin hmem0
    rw [hof_to y₀ hy₀, bsclpObj_ofClustering c₀ φ Φ hr] at hle0
    exact hle0

end BSCLPDef

end Papers.arxiv_2507_15417
