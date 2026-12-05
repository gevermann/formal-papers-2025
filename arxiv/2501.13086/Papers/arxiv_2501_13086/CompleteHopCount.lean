module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh Srivastava,
   and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import PaperLib.Probability.Combinatorics.UniformRecursiveTree.Basic
public import Papers.arxiv_2501_13086.DijkstraCoupling
public import Papers.arxiv_2501_13086.PercolationEquivalence

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Complete Gossip Network Hopcount, URT Coupling, and Exact Dijkstra Peeling

Formalizes complete-network (`SimpleGraph.completeGraph (Fin n)`) hopcounts:
graph/rate lemmas (`degree_completeGraph`, `isRegularOfDegree_completeGraph`), harmonic helpers
and Bhamidi's URT coupling (`urtMeanDepth`), Dijkstra stage model (`completeExpectedHopCount`), and
exact Dijkstra peeling for expectation and PGF.
-/

public section

namespace Papers.arxiv_2501_13086

open Filter Finset MeasureTheory Set SimpleGraph PaperLib.SimpleGraph ProbabilityTheory
open scoped BigOperators ENNReal Topology

/-! ### 1. Canonical Complete Graph `SimpleGraph.completeGraph (Fin n)` -/

theorem connected_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.completeGraph (Fin n)).Connected :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; SimpleGraph.connected_top
theorem degree_completeGraph (n : ℕ) (i : Fin n) :
    (SimpleGraph.completeGraph (Fin n)).degree i = n - 1 := by simp
theorem isRegularOfDegree_completeGraph (n : ℕ) :
    (SimpleGraph.completeGraph (Fin n)).IsRegularOfDegree (n - 1) := degree_completeGraph n
theorem auxEdgeRate_completeGraph (n : ℕ) (rate : ℝ) {u v : Fin n}
    (h : (SimpleGraph.completeGraph (Fin n)).Adj u v) :
    auxEdgeRate (SimpleGraph.completeGraph (Fin n)) rate (AuxEdge.internal h) =
        rate / ((n - 1 : ℕ) : ℝ) ∧ auxEdgeRate (SimpleGraph.completeGraph (Fin n)) rate
          (AuxEdge.toSource (SimpleGraph.completeGraph (Fin n)) u) = rate / (n : ℝ) := by
  simp [auxEdgeRate_internal, auxEdgeRate_toSource]

/-! ### 2. Harmonic Helpers, `bhamidiExpectedHopCount`, and URT Coupling -/

private lemma harmonic_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  rw [harmonic, Rat.cast_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
lemma harmonic_mono : Monotone (fun n : ℕ ↦ (harmonic n : ℝ)) := monotone_nat_of_le_succ fun n ↦ by
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  exact le_add_of_nonneg_right (by positivity)
theorem sum_Icc_harmonic (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, (harmonic k : ℝ) =
    ((m + 1 : ℕ) : ℝ) * (harmonic m : ℝ) - (m : ℝ) := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, harmonic_succ]; push_cast
    field_simp [show ((m : ℝ) + 1) ≠ 0 by positivity]; ring
private lemma sum_fin_harmonic {n : ℕ} (hn : 1 ≤ n) : ∑ v : Fin n, (harmonic (v : ℕ) : ℝ) =
    (n : ℝ) * (harmonic (n - 1) : ℝ) - ((n - 1 : ℕ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (harmonic x : ℝ)), show Finset.range n = insert 0
      (Finset.Icc 1 (n - 1)) by ext k; simp [Finset.mem_Icc]; omega, Finset.sum_insert (by simp),
    harmonic_zero, Rat.cast_zero, zero_add, sum_Icc_harmonic (n - 1), Nat.sub_add_cancel hn]
private lemma harmonic_eq_sub_add_inv {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) = (harmonic (n - 1) : ℝ) + (n : ℝ)⁻¹ := by
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  conv_lhs => rw [← h1, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, h1]

/-- Bhamidi--van der Hofstad--Hooghiemstra asymptotic vertex-to-vertex expected hopcount formula
$\frac{1}{n - 1} \sum_{k = 1}^{n - 1} H_k$ on $K_n$. -/
noncomputable def bhamidiExpectedHopCount (n : ℕ) : ℝ :=
  ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (n - 1), (harmonic k : ℝ)
lemma bhamidiExpectedHopCount_def (n : ℕ) : bhamidiExpectedHopCount n =
    ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (n - 1), (harmonic k : ℝ) := (rfl)
theorem bhamidiExpectedHopCount_eq {n : ℕ} (hn : 2 ≤ n) :
    bhamidiExpectedHopCount n = (n : ℝ) / ((n - 1 : ℕ) : ℝ) * (harmonic (n - 1) : ℝ) - 1 := by
  rw [bhamidiExpectedHopCount_def, sum_Icc_harmonic (n - 1), Nat.sub_add_cancel (by omega),
    mul_sub, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), div_eq_inv_mul]; ring
theorem bhamidiExpectedHopCount_bounds {n : ℕ} (hn : 2 ≤ n) : Real.log (n : ℝ) - 1 ≤
    bhamidiExpectedHopCount n ∧ bhamidiExpectedHopCount n ≤ 2 * Real.log (n : ℝ) + 1 := by
  rw [bhamidiExpectedHopCount_eq hn]
  have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) :=
    (le_div_iff₀ hm).mpr (by rw [one_mul, Nat.cast_sub (by omega)]; push_cast; linarith)
  have h2 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 :=
    (div_le_iff₀ hm).mpr (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
  have hlow : Real.log (n : ℝ) ≤ (harmonic (n - 1) : ℝ) := by exact_mod_cast
    (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using log_add_one_le_harmonic (n - 1))
  have hhigh : (harmonic (n - 1) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    linarith [harmonic_le_one_add_log (n - 1),
      Real.log_le_log hm (Nat.cast_le.mpr (Nat.sub_le n 1))]
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  exact ⟨by linarith [mul_le_mul h1 hlow hln (by linarith)],
    by linarith [mul_le_mul h2 hhigh (hlow.trans' hln) (by norm_num)]⟩
theorem tendsto_bhamidiExpectedHopCount_sub_log : Tendsto (fun n : ℕ ↦
    bhamidiExpectedHopCount n - Real.log (n : ℝ)) atTop (𝓝 (Real.eulerMascheroniConstant - 1)) := by
  have hsh : Tendsto (fun m : ℕ ↦ (harmonic m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.tendsto_harmonic_sub_log_add_one
  have hcomp := tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h 1)
    fun b ↦ ⟨b + 1, by omega⟩
  have hdiv : Tendsto (fun m : ℕ ↦ (harmonic m : ℝ) / (m : ℝ)) atTop (𝓝 0) := squeeze_zero'
    (Eventually.of_forall fun m ↦ div_nonneg (harmonic_nonneg m) (Nat.cast_nonneg m))
    (Eventually.of_forall fun m ↦ div_le_div_of_nonneg_right (harmonic_le_one_add_log m)
      (Nat.cast_nonneg m)) (by simpa [add_div, Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add ((Real.tendsto_pow_log_div_mul_add_atTop
          1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop))
  refine (by simpa using ((hsh.comp hcomp).add (hdiv.comp hcomp)).sub_const (1 : ℝ) :
      Tendsto (fun n : ℕ ↦ ((harmonic (n - 1) : ℝ) - Real.log ((n - 1 + 1 : ℕ) : ℝ)) +
        (harmonic (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) - 1) atTop
      (𝓝 (Real.eulerMascheroniConstant - 1))).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bhamidiExpectedHopCount_eq hn, Nat.sub_add_cancel (by omega), show (n : ℝ) /
    ((n - 1 : ℕ) : ℝ) = 1 + 1 / ((n - 1 : ℕ) : ℝ) by rw [one_add_div hne, ← Nat.cast_add_one,
      Nat.sub_add_cancel (by omega)]]; ring

/-- Average root-to-vertex graph distance in a uniform recursive tree on `n` vertices. -/
noncomputable def urtMeanDepth (n : ℕ) : ℝ := if hn : 1 ≤ n then (n : ℝ)⁻¹ *
    ∑ v : Fin n, ∫ T, (T.dist ⟨0, hn⟩ v : ℝ) ∂(uniformRecursiveTreeMeasure n) else 0
lemma urtMeanDepth_eq {n : ℕ} (hn : 1 ≤ n) : urtMeanDepth n = (n : ℝ)⁻¹ *
    ∑ v : Fin n, ∫ T, (T.dist ⟨0, hn⟩ v : ℝ) ∂(uniformRecursiveTreeMeasure n) := by
  rw [urtMeanDepth]; exact dite_eq_left hn
@[simp] lemma urtMeanDepth_zero : urtMeanDepth 0 = 0 := by
  rw [urtMeanDepth]; exact dite_eq_right (by omega)
private lemma walk_ne_exists_cons {V : Type*} {G : SimpleGraph V} : ∀ {a b : V} (p : G.Walk a b),
    a ≠ b → ∃ w, ∃ _ : G.Adj a w, ∃ q : G.Walk w b, p.length = q.length + 1
  | _, _, .nil, hne => absurd rfl hne | _, _, .cons hadj q, _ => ⟨_, hadj, q, rfl⟩
private lemma dist_last_recursiveTreeOfParent {m : ℕ} (π : AttachmentSeq (m + 2)) :
    (recursiveTreeOfParent π).dist ⟨0, Nat.succ_pos _⟩ (Fin.last (m + 1)) =
      (recursiveTreeOfParent π).dist ⟨0, Nat.succ_pos _⟩
        (π ⟨Fin.last (m + 1), Nat.succ_pos m⟩).castSucc + 1 := by
  let T := recursiveTreeOfParent π; let r : Fin (m + 2) := ⟨0, Nat.succ_pos _⟩
  let z : Fin (m + 2) := Fin.last (m + 1); let u : Fin (m + 1) := π ⟨z, Nat.succ_pos m⟩
  have hadj : T.Adj u.castSucc z := (recursiveTreeOfParent_adj_of_lt π u.isLt).mpr (Fin.ext rfl)
  apply le_antisymm
  · obtain ⟨p, hp⟩ := ((isIncreasingTree_recursiveTreeOfParent π).connected (Nat.succ_pos (m + 1))
      r u.castSucc).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le (p.concat hadj); rwa [SimpleGraph.Walk.length_concat, hp] at hle
  · obtain ⟨q, hq⟩ := ((isIncreasingTree_recursiveTreeOfParent π).connected (Nat.succ_pos (m + 1))
      r z).exists_walk_length_eq_dist
    obtain ⟨w, hzw, q', hlen⟩ := walk_ne_exists_cons q.reverse (by simp [z, r, Fin.ext_iff])
    have hw_eq : w = u.castSucc := Fin.ext (congrArg Fin.val ((recursiveTreeOfParent_adj_of_lt π
      (lt_of_le_of_ne (Fin.le_last w) (T.ne_of_adj hzw).symm)).mp hzw.symm)).symm
    rw [← hq, ← SimpleGraph.Walk.length_reverse, hlen, ← hw_eq]
    exact Nat.add_le_add_right (by rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q') 1
private def splitAttachmentSeqInv (m : ℕ)
    (p : Fin (m + 1) × AttachmentSeq (m + 1)) : AttachmentSeq (m + 2) :=
  fun i ↦ if h : (i.1 : ℕ) = m + 1 then Fin.cast h.symm p.1
    else p.2 ⟨⟨(i.1 : ℕ), by omega⟩, i.2⟩
private def splitAttachmentSeq (m : ℕ) :
    AttachmentSeq (m + 2) ≃ Fin (m + 1) × AttachmentSeq (m + 1) where
  toFun π := (π ⟨Fin.last (m + 1), Nat.succ_pos m⟩, attachmentSeqRestrict (Nat.le_succ _) π)
  invFun := splitAttachmentSeqInv m
  left_inv π := funext fun i ↦ by
    dsimp only [splitAttachmentSeqInv]; split_ifs with h
    · have hi : i = ⟨Fin.last (m + 1), Nat.succ_pos m⟩ := Subtype.ext (Fin.ext (by simp [h]))
      subst hi; rfl
    · rw [attachmentSeqRestrict_apply]
      exact Fin.ext (congrArg (fun a ↦ (π a : ℕ)) (Subtype.ext (Fin.ext rfl)))
  right_inv p := by
    ext : 1; · simp [splitAttachmentSeqInv]
    · funext j; dsimp only; rw [attachmentSeqRestrict_apply]; dsimp only [splitAttachmentSeqInv]
      rw [dite_eq_right (show ((Fin.castLE (Nat.le_succ (m + 1)) j.1 : Fin (m + 2)) : ℕ) ≠
        m + 1 by simp; omega)]
      exact Fin.ext (congrArg (fun a ↦ (p.2 a : ℕ)) (Subtype.ext (Fin.ext rfl)))
private lemma integral_uniformRecursiveTreeMeasure_eq_sum (n : ℕ) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ T, f T ∂(uniformRecursiveTreeMeasure n) =
      ((n - 1).factorial : ℝ)⁻¹ * ∑ π : AttachmentSeq n, f (recursiveTreeOfParent π) := by
  let μ := Measure.pi fun i : {i : Fin n // 0 < (i : ℕ)} ↦
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))
  have hfac : ∀ i : {i : Fin n // 0 < (i : ℕ)},
      IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))) :=
    fun i ↦ let _ : Nonempty (Fin (i : ℕ)) := ⟨⟨0, i.2⟩⟩; inferInstance
  have hm : @Measurable (∀ i : {i : Fin n // 0 < (i : ℕ)}, Fin (i : ℕ)) (SimpleGraph (Fin n))
      MeasurableSpace.pi inferInstance recursiveTreeOfParent := measurable_of_countable _
  have hmap : ∫ T, f T ∂(uniformRecursiveTreeMeasure n) = ∫ π, f (recursiveTreeOfParent π) ∂μ := by
    rw [uniformRecursiveTreeMeasure_def]; exact integral_map (m := MeasurableSpace.pi) (μ := μ)
      hm.aemeasurable (measurable_of_countable f).aestronglyMeasurable
  rw [hmap, integral_fintype Integrable.of_finite]
  have hsing : ∀ π : ∀ i : {i : Fin n // 0 < (i : ℕ)}, Fin (i : ℕ),
      μ.real {π} = ((n - 1).factorial : ℝ)⁻¹ := fun π ↦ by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    have hc : ∀ i : {i : Fin n // 0 < (i : ℕ)}, (ProbabilityTheory.uniformOn (Set.univ :
        Set (Fin (i : ℕ))) {π i}).toReal = (Fintype.card (Fin (i : ℕ)) : ℝ)⁻¹ := fun i ↦ by
      simp [ProbabilityTheory.uniformOn_univ, ENNReal.toReal_inv]
    simp_rw [hc, Finset.prod_inv_distrib]; rw [← Nat.cast_prod, ← Fintype.card_pi]
    change (Fintype.card (AttachmentSeq n) : ℝ)⁻¹ = _; rw [card_attachmentSeq]
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]

theorem integral_dist_uniformRecursiveTreeMeasure : ∀ {n : ℕ} (hn : 1 ≤ n) (v : Fin n),
    ∫ T, (T.dist ⟨0, hn⟩ v : ℝ) ∂(uniformRecursiveTreeMeasure n) = (harmonic (v : ℕ) : ℝ)
  | 0, hn, _ => by omega
  | 1, _, v => by have hv : v = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega); subst hv; simp
  | m + 2, _, v => by
    by_cases hlast : (v : ℕ) < m + 1
    · let k := m + 1; let v' : Fin k := ⟨(v : ℕ), hlast⟩
      have hae : (fun T : SimpleGraph (Fin (m + 2)) ↦ (T.dist ⟨0, by omega⟩ v : ℝ))
          =ᵐ[uniformRecursiveTreeMeasure (m + 2)]
          fun T ↦ ((T.comap (Fin.castLE (Nat.le_succ k))).dist ⟨0, Nat.succ_pos m⟩ v' : ℝ) := by
        filter_upwards [ae_isIncreasingTree_uniformRecursiveTreeMeasure (m + 2)] with T hT
        rw [hT.dist_comap_castLE (Nat.le_succ k) (Nat.succ_pos m) v']; rfl
      have hih := integral_dist_uniformRecursiveTreeMeasure (Nat.succ_pos m) v'
      rw [← map_comap_castLE_uniformRecursiveTreeMeasure (Nat.le_succ k), integral_map
        (measurable_comap _).aemeasurable (measurable_of_countable _).aestronglyMeasurable] at hih
      rw [integral_congr_ae hae, hih]
    · have hv_last : v = Fin.last (m + 1) := Fin.ext (by simp; omega)
      subst hv_last; rw [integral_uniformRecursiveTreeMeasure_eq_sum]
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [← Equiv.sum_comp (splitAttachmentSeq m).symm, Fintype.sum_prod_type]
      have hterm : ∀ (u : Fin (m + 1)) (π' : AttachmentSeq (m + 1)),
          ((recursiveTreeOfParent ((splitAttachmentSeq m).symm (u, π'))).dist
            ⟨0, Nat.succ_pos _⟩ (Fin.last (m + 1)) : ℝ) =
            ((recursiveTreeOfParent π').dist ⟨0, Nat.succ_pos m⟩ u : ℝ) + 1 := fun u π' ↦ by
        let π := (splitAttachmentSeq m).symm (u, π')
        have hsp := (splitAttachmentSeq m).right_inv (u, π')
        have hfst : π ⟨Fin.last (m + 1), Nat.succ_pos m⟩ = u := congrArg Prod.fst hsp
        have hsnd : attachmentSeqRestrict (Nat.le_succ (m + 1)) π = π' := congrArg Prod.snd hsp
        have hdist := dist_last_recursiveTreeOfParent π; rw [hfst] at hdist
        have hcom := (isIncreasingTree_recursiveTreeOfParent π).dist_comap_castLE
          (Nat.le_succ (m + 1)) (Nat.succ_pos m) u
        rw [comap_castLE_recursiveTreeOfParent, hsnd] at hcom
        rw [hdist, show (u.castSucc : Fin (m + 2)) = Fin.castLE (Nat.le_succ (m + 1)) u from rfl,
          ← hcom]; push_cast; rfl
      have hih (u : Fin (m + 1)) : ∑ π' : AttachmentSeq (m + 1),
            ((recursiveTreeOfParent π').dist ⟨0, Nat.succ_pos m⟩ u : ℝ) =
          (m.factorial : ℝ) * (harmonic (u : ℕ) : ℝ) := by
        have h2 := integral_dist_uniformRecursiveTreeMeasure (Nat.succ_pos m) u
        rw [integral_uniformRecursiveTreeMeasure_eq_sum (m + 1), Nat.add_sub_cancel] at h2
        exact (inv_mul_eq_iff_eq_mul₀ hfac_ne).mp h2
      have hinner (u : Fin (m + 1)) :
          ∑ π' : AttachmentSeq (m + 1),
            ((recursiveTreeOfParent ((splitAttachmentSeq m).symm (u, π'))).dist
              ⟨0, Nat.succ_pos _⟩ (Fin.last (m + 1)) : ℝ) =
            (m.factorial : ℝ) * (harmonic (u : ℕ) : ℝ) + (m.factorial : ℝ) := by
        simp_rw [hterm u, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          card_attachmentSeq, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, hih u]
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_fin_harmonic (Nat.succ_pos m)]
      rw [Fin.val_last, show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        harmonic_succ]; push_cast; field_simp [hfac_ne, show ((m : ℝ) + 1) ≠ 0 by positivity]; ring

theorem urtMeanDepth_eq_harmonic_sub_one {n : ℕ} (hn : 1 ≤ n) :
    urtMeanDepth n = (harmonic n : ℝ) - 1 := by
  rw [urtMeanDepth_eq hn]; simp_rw [integral_dist_uniformRecursiveTreeMeasure hn]
  rw [sum_fin_harmonic hn, harmonic_eq_sub_add_inv hn, Nat.cast_sub hn]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring
theorem bhamidiExpectedHopCount_eq_urtMeanDepth {n : ℕ} (hn : 2 ≤ n) :
    bhamidiExpectedHopCount n = (n : ℝ) / ((n - 1 : ℕ) : ℝ) * urtMeanDepth n := by
  rw [bhamidiExpectedHopCount_eq hn, urtMeanDepth_eq_harmonic_sub_one (by omega)]
  conv_rhs => rw [harmonic_eq_sub_add_inv (by omega)]
  rw [Nat.cast_sub (by omega)]
  have h1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  field_simp [h1, h2]; ring

/-! ### 3. Dijkstra-Peeling Stage Model on `completeGraph (Fin n)` -/

/-- Stage-`k` source absorption probability in the Dijkstra cut exploration of `K_n`. -/
noncomputable def completeStageAbsorbProb (n k : ℕ) : ℝ :=
  if k < n then ((n - 1 : ℕ) : ℝ) / (((n - 1 : ℕ) : ℝ) + (n : ℝ) * ((n - k : ℕ) : ℝ)) else 1
lemma completeStageAbsorbProb_def (n k : ℕ) : completeStageAbsorbProb n k = if k < n then
    ((n - 1 : ℕ) : ℝ) / (((n - 1 : ℕ) : ℝ) + (n : ℝ) * ((n - k : ℕ) : ℝ)) else 1 := (rfl)
/-- Survival probability of Dijkstra cut exploration through stage `m` on `K_n`. -/
noncomputable def completeStageSurvProb (n m : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 (m + 1), (1 - completeStageAbsorbProb n j)
lemma completeStageSurvProb_def (n m : ℕ) : completeStageSurvProb n m =
    ∏ j ∈ Finset.Ico 1 (m + 1), (1 - completeStageAbsorbProb n j) := (rfl)
@[simp] lemma completeStageSurvProb_zero (n : ℕ) : completeStageSurvProb n 0 = 1 := by
  simp [completeStageSurvProb]
lemma completeStageSurvProb_succ (n m : ℕ) : completeStageSurvProb n (m + 1) =
    completeStageSurvProb n m * (1 - completeStageAbsorbProb n (m + 1)) := by
  rw [completeStageSurvProb_def, Nat.Ico_succ_right_eq_insert_Ico (Nat.succ_pos m),
    Finset.prod_insert Finset.right_notMem_Ico, completeStageSurvProb_def, mul_comm]
/-- Exact stopping probability at stage `k` of Dijkstra cut exploration on `K_n`. -/
noncomputable def completeStageStopProb (n k : ℕ) : ℝ :=
  if 1 ≤ k then completeStageSurvProb n (k - 1) * completeStageAbsorbProb n k else 0
lemma completeStageStopProb_def (n k : ℕ) : completeStageStopProb n k =
    if 1 ≤ k then completeStageSurvProb n (k - 1) * completeStageAbsorbProb n k else 0 := (rfl)
lemma completeStageStopProb_of_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : completeStageStopProb n k =
    (∏ j ∈ Finset.Ico 1 k, (1 - completeStageAbsorbProb n j)) * completeStageAbsorbProb n k := by
  rw [completeStageStopProb_def, ite_eq_left hk, completeStageSurvProb_def, Nat.sub_add_cancel hk]
/-- Exact expected hopcount $\mathbb{E}[H_{K_n}(i, n_0)]$ via `completeStageStopProb`. -/
noncomputable def completeExpectedHopCount (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, completeStageStopProb n k * (harmonic k : ℝ)
lemma completeExpectedHopCount_def (n : ℕ) : completeExpectedHopCount n =
    ∑ k ∈ Finset.Icc 1 n, completeStageStopProb n k * (harmonic k : ℝ) := (rfl)

theorem completeStageAbsorbProb_mem_Icc {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    0 ≤ completeStageAbsorbProb n k ∧ completeStageAbsorbProb n k ≤ 1 := by
  rw [completeStageAbsorbProb_def]; split_ifs
  · have hden : 0 < ((n - 1 : ℕ) : ℝ) + (n : ℝ) * ((n - k : ℕ) : ℝ) := by
      have : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    exact ⟨div_nonneg (Nat.cast_nonneg _) hden.le,
      (div_le_one hden).mpr (le_add_of_nonneg_right (by positivity))⟩
  · exact ⟨zero_le_one, le_rfl⟩
theorem completeStageStopProb_nonneg {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    0 ≤ completeStageStopProb n k := by
  rw [completeStageStopProb_def]; split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ by
      linarith [(completeStageAbsorbProb_mem_Icc hn j).2]) (completeStageAbsorbProb_mem_Icc hn k).1
  · exact le_rfl
private lemma sum_completeStageStopProb_add_surv (n m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, completeStageStopProb n k) + completeStageSurvProb n m = 1 := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), completeStageSurvProb_succ,
      completeStageStopProb_of_pos n (Nat.succ_pos m)]
    change _ + completeStageSurvProb n m * completeStageAbsorbProb n (m + 1) +
      completeStageSurvProb n m * (1 - completeStageAbsorbProb n (m + 1)) = 1; linarith
theorem sum_completeStageStopProb_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, completeStageStopProb n k = 1 := by
  have h := sum_completeStageStopProb_add_surv n n
  have hlast : completeStageSurvProb n n = 0 := by
    rw [completeStageSurvProb_def]; exact Finset.prod_eq_zero (i := n)
      (Finset.mem_Ico.mpr ⟨hn, Nat.lt_succ_self n⟩) (by simp [completeStageAbsorbProb])
  linarith
theorem completeStageAbsorbProb_le_two_div {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n / 2) :
    completeStageAbsorbProb n k ≤ 2 / (n : ℝ) := by
  rw [completeStageAbsorbProb_def, ite_eq_left (by omega : k < n)]
  have hsub : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - k))
  have hden : 0 < ((n - 1 : ℕ) : ℝ) + (n : ℝ) * ((n - k : ℕ) : ℝ) := by
    have : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  rw [div_le_div_iff₀ hden (Nat.cast_pos.mpr (by omega))]
  nlinarith [show ((n - 1 : ℕ) : ℝ) ≤ n from Nat.cast_le.mpr (Nat.sub_le n 1),
    show (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) from Nat.cast_nonneg _]
theorem completeExpectedHopCount_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ completeExpectedHopCount n ∧ completeExpectedHopCount n ≤ 1 + Real.log (n : ℝ) := by
  have hsum1 := sum_completeStageStopProb_eq_one (by omega : 1 ≤ n); refine ⟨?_, ?_⟩
  · calc (1 : ℝ) = ∑ k ∈ Finset.Icc 1 n, completeStageStopProb n k * 1 := by
          rw [← Finset.sum_mul, hsum1, mul_one]
      _ ≤ completeExpectedHopCount n := Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (by simpa using harmonic_mono (Finset.mem_Icc.mp hk).1)
            (completeStageStopProb_nonneg hn k)
  · calc completeExpectedHopCount n ≤ ∑ k ∈ Finset.Icc 1 n, completeStageStopProb n k *
          (harmonic n : ℝ) := Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (harmonic_mono (Finset.mem_Icc.mp hk).2) (completeStageStopProb_nonneg hn k)
      _ = (harmonic n : ℝ) := by rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
theorem quarter_log_le_completeExpectedHopCount {n : ℕ} (hn : 2 ≤ n) :
    (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ completeExpectedHopCount n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hn16 : n ≤ 16
  · have h4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h16 : (16 : ℝ) ≤ Real.exp 4 := by
      linarith [pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] :
        (2 : ℝ) ≤ Real.exp 1) 4, show (16 : ℝ) ≤ (2 : ℝ) ^ 4 by norm_num]
    linarith [(completeExpectedHopCount_bounds hn).1,
      (Real.log_le_iff_le_exp hn_pos).mpr (le_trans (Nat.cast_le.mpr hn16) h16)]
  · push Not at hn16; let m := n / 4
    have hbern : ∀ k ≤ m, 1 - (k : ℝ) * (2 / (n : ℝ)) ≤ completeStageSurvProb n k := fun k hk ↦ by
      induction k with | zero => simp | succ k ih =>
        rw [completeStageSurvProb_succ, mul_comm (completeStageSurvProb n k)]
        have habs := completeStageAbsorbProb_le_two_div hn (by omega : k + 1 ≤ n / 2)
        have ha1 := sub_nonneg.mpr (completeStageAbsorbProb_mem_Icc hn (k + 1)).2
        have hp : 0 ≤ completeStageSurvProb n k := Finset.prod_nonneg fun j _ ↦
          sub_nonneg.mpr (completeStageAbsorbProb_mem_Icc hn j).2
        have hsq : 0 ≤ (k : ℝ) * (2 / (n : ℝ)) ^ 2 := by positivity
        calc 1 - ((k + 1 : ℕ) : ℝ) * (2 / (n : ℝ))
            ≤ (1 - 2 / (n : ℝ)) * (1 - (k : ℝ) * (2 / (n : ℝ))) := by push_cast; linarith
          _ ≤ (1 - completeStageAbsorbProb n (k + 1)) * completeStageSurvProb n k := by
              rcases le_or_gt 0 (1 - (k : ℝ) * (2 / (n : ℝ))) with hnn | hneg
              · exact mul_le_mul (by linarith) (ih (by omega)) hnn ha1
              · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((div_le_one
                  (by positivity)).mpr (by exact_mod_cast hn))) hneg.le).trans (mul_nonneg ha1 hp)
    have hsurv : (1 / 2 : ℝ) ≤ completeStageSurvProb n m := by
      have h4m : 4 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 4
      have : (m : ℝ) * (2 / (n : ℝ)) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hn_pos]; linarith
      linarith [hbern m le_rfl]
    have htail : completeStageSurvProb n m =
        ∑ k ∈ Finset.Icc (m + 1) n, completeStageStopProb n k := by
      have h1 := sum_completeStageStopProb_add_surv n m
      have h2 := sum_completeStageStopProb_eq_one (by omega : 1 ≤ n)
      rw [show Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n by ext k; simp; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun k a b ↦ by simp at a b; omega)] at h2
      linarith
    have hlog_half : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (harmonic (m + 1) : ℝ) := by
      have hm4 : n < 4 * (m + 1) := Nat.lt_mul_div_succ n (by decide)
      have hnm : n ≤ (m + 2) ^ 2 := by nlinarith
      have hlg := Real.log_le_log (Real.sqrt_pos.mpr hn_pos)
        ((Real.sqrt_le_left (by positivity)).mpr (show (n : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 by
          exact_mod_cast hnm))
      rw [Real.log_sqrt (Nat.cast_nonneg n)] at hlg; push_cast at hlg
      have hhl := log_add_one_le_harmonic (m + 1)
      rw [show m + 1 + 1 = m + 2 by omega] at hhl; push_cast at hhl; linarith
    calc (1 / 4 : ℝ) * Real.log (n : ℝ) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ (∑ k ∈ Finset.Icc (m + 1) n, completeStageStopProb n k) * (harmonic (m + 1) : ℝ) :=
          htail ▸ mul_le_mul hsurv hlog_half (by positivity)
            (htail ▸ Finset.sum_nonneg fun k _ ↦ completeStageStopProb_nonneg hn k)
      _ ≤ ∑ k ∈ Finset.Icc (m + 1) n, completeStageStopProb n k * (harmonic k : ℝ) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (harmonic_mono (Finset.mem_Icc.mp hk).1) (completeStageStopProb_nonneg hn k)
      _ ≤ completeExpectedHopCount n := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc (by omega) le_rfl) fun k _ _ ↦
          mul_nonneg (completeStageStopProb_nonneg hn k) (harmonic_nonneg k)

/-! ### 4. Exact Dijkstra Peeling Coupling on `completeGraph (Fin n)` -/

private lemma integral_comp_cutMinHopCount_completeGraph_step {n : ℕ} (hn : 2 ≤ n)
    {rate : ℝ} (hrate : 0 < rate) (S : Finset (Fin n)) (hS : S.Nonempty) (h0 : Fin n → ℕ)
    (f : ℕ → ℝ) : ∫ ω, f (cutMinHopCount (SimpleGraph.completeGraph (Fin n)) S hS h0 ω)
        ∂(auxWeightMeasure (SimpleGraph.completeGraph (Fin n)) rate) =
      (completeStageAbsorbProb n S.card / (S.card : ℝ)) * ∑ u ∈ S, f (h0 u + 1) +
        if _ : S.card < n then ((1 - completeStageAbsorbProb n S.card) / ((S.card : ℝ) *
          ((n - S.card : ℕ) : ℝ))) * ∑ u ∈ S, ∑ v ∈ Finset.univ \ S,
            ∫ ω, f (cutMinHopCount (SimpleGraph.completeGraph (Fin n)) (insert v S)
              (Finset.insert_nonempty v S) (Function.update h0 v (h0 u + 1)) ω)
              ∂(auxWeightMeasure (SimpleGraph.completeGraph (Fin n)) rate) else 0 := by
  let G := SimpleGraph.completeGraph (Fin n)
  have hadj : ∀ uv : ↥(S ×ˢ (Finset.univ \ S)), G.Adj uv.1.1 uv.1.2 := fun uv h ↦
    (Finset.mem_sdiff.mp (Finset.mem_product.mp uv.2).2).2 (h ▸ (Finset.mem_product.mp uv.2).1)
  let srcEmb : Fin n ↪ AuxEdge G := ⟨AuxEdge.toSource G, fun _ _ h ↦
    Option.some.inj (by simpa using congrArg (fun e : AuxEdge G ↦ e.val.1) h)⟩
  let intEmb : ↥(S ×ˢ (Finset.univ \ S)) ↪ AuxEdge G := ⟨fun uv ↦ AuxEdge.internal (hadj uv),
    fun _ _ h ↦ Subtype.ext (Prod.ext
      (Option.some.inj (by simpa using congrArg (fun e : AuxEdge G ↦ e.val.1) h))
      (Option.some.inj (by simpa using congrArg (fun e : AuxEdge G ↦ e.val.2) h)))⟩
  have hdisj : Disjoint (S.map srcEmb) ((S ×ˢ (Finset.univ \ S)).attach.map intEmb) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
      have h2' := congrArg (fun e : AuxEdge G ↦ e.val.2) h
      change (some _ : Option (Fin n)) = none at h2'; cases h2'
  have hcut_eq : cutOutEdges G S = S.map srcEmb ∪ (S ×ˢ (Finset.univ \ S)).attach.map intEmb := by
    ext e; simp only [Finset.mem_union, mem_cutOutEdges_iff]; constructor
    · rintro ⟨⟨u, hu, hu_eq⟩, hnot⟩; rcases h2 : e.val.2 with _ | v
      · left; exact Finset.mem_map.mpr ⟨u, hu, Subtype.ext (Prod.ext hu_eq.symm h2.symm)⟩
      · right; exact Finset.mem_map.mpr ⟨⟨(u, v), Finset.mem_product.mpr ⟨hu,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hv ↦ hnot v hv h2⟩⟩⟩,
          Finset.mem_attach _ _, Subtype.ext (Prod.ext hu_eq.symm h2.symm)⟩
    · rintro (h | h)
      · rcases Finset.mem_map.mp h with ⟨u, hu, rfl⟩; refine ⟨⟨u, hu, rfl⟩, fun v _ hv ↦ ?_⟩
        change (AuxEdge.toSource G u).val.2 =
          some v at hv; rw [AuxEdge.toSource_val] at hv; cases hv
      · rcases Finset.mem_map.mp h with ⟨uv, _, rfl⟩; have hm := Finset.mem_product.mp uv.2
        refine ⟨⟨uv.1.1, hm.1, rfl⟩, fun z hz hv ↦ ?_⟩
        have hv' : (intEmb uv).val.2 = some uv.1.2 := rfl; rw [hv'] at hv
        exact (Finset.mem_sdiff.mp hm.2).2 ((Option.some.inj hv).symm ▸ hz)
  have hsdiff : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hn1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hden : 0 < ((n - 1 : ℕ) : ℝ) + (n : ℝ) * ((n - S.card : ℕ) : ℝ) := by
    have : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have hsrc_val : ∀ u, auxEdgeRate G rate (srcEmb u) = rate / (n : ℝ) := fun u ↦ by
    change auxEdgeRate G rate (AuxEdge.toSource G u) =
      _; rw [auxEdgeRate_toSource, Fintype.card_fin]
  have hint_val : ∀ uv, auxEdgeRate G rate (intEmb uv) = rate / ((n - 1 : ℕ) : ℝ) := fun uv ↦ by
    change auxEdgeRate G rate (AuxEdge.internal (hadj uv)) = _; rw [auxEdgeRate_internal]; simp [G]
  have htot : cutTotalRate G rate S = rate * (S.card : ℝ) * (((n - 1 : ℕ) : ℝ) + (n : ℝ) *
      ((n - S.card : ℕ) : ℝ)) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
    rw [cutTotalRate_def, hcut_eq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map,
      Finset.sum_congr rfl (fun u _ ↦ hsrc_val u), Finset.sum_const, nsmul_eq_mul,
      Finset.sum_congr rfl (fun uv _ ↦ hint_val uv), Finset.sum_const, Finset.card_attach,
      Finset.card_product, hsdiff, nsmul_eq_mul]; push_cast; field_simp [hn1, hn2]
  have hsrc_ratio : ∀ u, auxEdgeRate G rate (srcEmb u) / cutTotalRate G rate S =
      completeStageAbsorbProb n S.card / (S.card : ℝ) := fun u ↦ by
    rw [htot, hsrc_val, completeStageAbsorbProb_def]; split_ifs
    · field_simp [hrate.ne', hn1, hn2, hk_ne, hden.ne']
    · have : n - S.card = 0 := by have := S.card_le_univ; simp at this; omega
      rw [this, Nat.cast_zero, mul_zero, add_zero]; field_simp [hrate.ne', hn1, hn2, hk_ne]
  rw [integral_comp_cutMinHopCount_peeling G hrate S hS h0 f, hcut_eq, Finset.sum_union hdisj,
    Finset.sum_map, Finset.sum_map]; congr 1
  · simp_rw [hsrc_ratio]; rw [← Finset.mul_sum]; rfl
  · split_ifs with hlt
    · let g : Fin n → Fin n → ℝ := fun u v ↦ ∫ ω, f (cutMinHopCount G (insert v S)
        (Finset.insert_nonempty v S) (Function.update h0 v (h0 u + 1)) ω) ∂(auxWeightMeasure G rate)
      have hint_ratio : ∀ uv, auxEdgeRate G rate (intEmb uv) / cutTotalRate G rate S =
          (1 - completeStageAbsorbProb n S.card) / ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ)) :=
        fun uv ↦ by
          rw [htot, hint_val, completeStageAbsorbProb_def, ite_eq_left hlt]
          field_simp [hrate.ne', hn1, hn2, hk_ne, Nat.cast_ne_zero.mpr (by omega : n - S.card ≠ 0),
            hden.ne']; ring
      trans ∑ uv ∈ (S ×ˢ (Finset.univ \ S)).attach, ((1 - completeStageAbsorbProb n S.card) /
          ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ))) * g uv.1.1 uv.1.2
      · exact Finset.sum_congr rfl fun uv _ ↦ by rw [hint_ratio uv]; rfl
      · rw [Finset.sum_attach (S ×ˢ (Finset.univ \ S)) (fun uv ↦ ((1 - completeStageAbsorbProb n
          S.card) / ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ))) * g uv.1 uv.2), ← Finset.mul_sum,
          Finset.sum_product]
    · have hnil : S ×ˢ (Finset.univ \ S) = ∅ := by
        rw [Finset.product_eq_empty, or_iff_right hS.ne_empty, ← Finset.card_eq_zero, hsdiff]; omega
      rw [show (S ×ˢ (Finset.univ \ S)).attach = ∅ by simp [hnil]]; simp

private lemma ico_insert {k m : ℕ} (hkm : k < m) :
    Finset.Ico k m = insert k (Finset.Ico (k + 1) m) := by ext j; simp [Finset.mem_Ico]; omega
private lemma icc_insert {k n : ℕ} (hkn : k ≤ n) :
    Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by ext m; simp [Finset.mem_Icc]; omega
private lemma sum_Icc_absorb_prod_eq_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ m ∈ Finset.Icc k n, (∏ j ∈ Finset.Ico k m, (1 - completeStageAbsorbProb n j)) *
      completeStageAbsorbProb n m = 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn; induction d generalizing k with
  | zero => rw [show k = n by omega, Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self,
      Finset.prod_empty, one_mul]; simp [completeStageAbsorbProb]
  | succ d ih =>
    rw [icc_insert hkn, Finset.sum_insert (by simp), Finset.Ico_self, Finset.prod_empty, one_mul]
    have htail : ∑ m ∈ Finset.Icc (k + 1) n, (∏ j ∈ Finset.Ico k m,
        (1 - completeStageAbsorbProb n j)) * completeStageAbsorbProb n m =
        (1 - completeStageAbsorbProb n k) * ∑ m ∈ Finset.Icc (k + 1) n,
          (∏ j ∈ Finset.Ico (k + 1) m, (1 - completeStageAbsorbProb n j)) *
            completeStageAbsorbProb n m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ico_insert (Finset.mem_Icc.mp hm).1, Finset.prod_insert (by simp)]; ring
    rw [htail, ih (by omega) (by omega) (by omega)]; ring

private lemma integral_cutMinHopCount_completeGraph_affine {n : ℕ} (hn : 2 ≤ n)
    {rate : ℝ} (hrate : 0 < rate) (f : ℕ → ℝ) (α β : ℝ) (hf : ∀ m, f (m + 1) = α * f m + β)
    (A B : ℕ → ℝ) (hAn : A n = β) (hBn : B n = α)
    (hA : ∀ k, 1 ≤ k → k < n → A k = completeStageAbsorbProb n k * β +
      (1 - completeStageAbsorbProb n k) * (A (k + 1) + B (k + 1) * (β / ((k + 1 : ℕ) : ℝ))))
    (hB : ∀ k, 1 ≤ k → k < n → B k = completeStageAbsorbProb n k * α +
      (1 - completeStageAbsorbProb n k) * B (k + 1) * (((k : ℝ) + α) / ((k : ℝ) + 1))) :
    ∀ d : ℕ, ∀ (S : Finset (Fin n)) (hS : S.Nonempty), n - S.card = d → ∀ (h0 : Fin n → ℕ),
      ∫ ω, f (cutMinHopCount (SimpleGraph.completeGraph (Fin n)) S hS h0 ω)
          ∂(auxWeightMeasure (SimpleGraph.completeGraph (Fin n)) rate) =
        A S.card + B S.card * ((S.card : ℝ)⁻¹ * ∑ u ∈ S, f (h0 u)) := by
  intro d; induction d with
  | zero =>
    intro S hS hd h0
    have hkn : S.card = n := by have := S.card_le_univ; simp at this; omega
    rw [integral_comp_cutMinHopCount_completeGraph_step hn hrate S hS h0 f,
      dite_eq_right (by omega), add_zero, hkn, hAn, hBn]
    simp_rw [hf, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      show completeStageAbsorbProb n n = 1 by simp [completeStageAbsorbProb], ← hkn]
    field_simp [Nat.cast_ne_zero.mpr hS.card_pos.ne']; ring
  | succ d ih =>
    intro S hS hd h0; have hlt : S.card < n := by omega
    rw [integral_comp_cutMinHopCount_completeGraph_step hn hrate S hS h0 f, dite_eq_left hlt]
    have hsdiff : (Finset.univ \ S).card = n - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hsum_v : ∑ u ∈ S, ∑ v ∈ Finset.univ \ S,
        ∫ ω, f (cutMinHopCount (SimpleGraph.completeGraph (Fin n)) (insert v S)
            (Finset.insert_nonempty v S) (Function.update h0 v (h0 u + 1)) ω)
            ∂(auxWeightMeasure (SimpleGraph.completeGraph (Fin n)) rate) =
        ((n - S.card : ℕ) : ℝ) * ∑ u ∈ S, (A (S.card + 1) + B (S.card + 1) *
          (((S.card + 1 : ℕ) : ℝ)⁻¹ * ((α * f (h0 u) + β) + ∑ w ∈ S, f (h0 w)))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_congr rfl fun v hv ↦ ?_, Finset.sum_const, hsdiff, nsmul_eq_mul]
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
      have hupd : ∑ w ∈ S, f (Function.update h0 v (h0 u + 1) w) = ∑ w ∈ S, f (h0 w) :=
        Finset.sum_congr rfl fun w hw ↦ by
          have hne : w ≠ v := fun h ↦ hvS (h ▸ hw); rw [Function.update_of_ne hne]
      rw [ih (insert v S) (Finset.insert_nonempty v S) (by
        rw [Finset.card_insert_of_notMem hvS]; omega) _, Finset.card_insert_of_notMem hvS,
        Finset.sum_insert hvS, Function.update_self, hf, hupd]
    rw [hsum_v, hA S.card hS.card_pos hlt, hB S.card hS.card_pos hlt]
    have hsum_f1 : ∑ u ∈ S, f (h0 u + 1) = α * ∑ u ∈ S, f (h0 u) + (S.card : ℝ) * β := by
      simp_rw [hf, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h1 : ∑ u ∈ S, ((α * f (h0 u) + β) + ∑ w ∈ S, f (h0 w)) =
        (α + (S.card : ℝ)) * ∑ u ∈ S, f (h0 u) + (S.card : ℝ) * β := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_f2 : ∑ u ∈ S, (A (S.card + 1) + B (S.card + 1) * (((S.card + 1 : ℕ) : ℝ)⁻¹ *
        ((α * f (h0 u) + β) + ∑ w ∈ S, f (h0 w)))) = (S.card : ℝ) * A (S.card + 1) +
        B (S.card + 1) * (((S.card + 1 : ℕ) : ℝ)⁻¹ * ((α + (S.card : ℝ)) * ∑ u ∈ S, f (h0 u) +
          (S.card : ℝ) * β)) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, h1]
    rw [hsum_f1, hsum_f2]
    have hc1 : ((S.card + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hc1 ⊢; field_simp [Nat.cast_ne_zero.mpr hS.card_pos.ne', hc1,
      Nat.cast_ne_zero.mpr (by omega : n - S.card ≠ 0), show (S.card : ℝ) + 1 ≠ 0 by positivity]
    ring

theorem expectedAuxHopCount_completeGraph {n : ℕ} (hn : 2 ≤ n) {rate : ℝ} (hrate : 0 < rate)
    (i : Fin n) : ∫ ω, (auxHopCount (SimpleGraph.completeGraph (Fin n)) i ω : ℝ)
        ∂(auxWeightMeasure (SimpleGraph.completeGraph (Fin n)) rate) =
      completeExpectedHopCount n := by
  let A : ℕ → ℝ := fun k ↦ ∑ m ∈ Finset.Icc k n, (∏ j ∈ Finset.Ico k m,
    (1 - completeStageAbsorbProb n j)) * completeStageAbsorbProb n m *
      (1 + (harmonic m : ℝ) - (harmonic k : ℝ))
  have hA : ∀ k, 1 ≤ k → k < n → A k = completeStageAbsorbProb n k * 1 +
      (1 - completeStageAbsorbProb n k) * (A (k + 1) + 1 * (1 / ((k + 1 : ℕ) : ℝ))) := by
    intro k hk1 hkn; dsimp only [A]; rw [icc_insert hkn.le, Finset.sum_insert (by simp),
      Finset.Ico_self, Finset.prod_empty, one_mul, add_sub_cancel_right]; congr 1
    have hsplit : (1 - completeStageAbsorbProb n k) * (1 * (1 / ((k + 1 : ℕ) : ℝ))) =
        ∑ m ∈ Finset.Icc (k + 1) n, (1 - completeStageAbsorbProb n k) *
          ((∏ j ∈ Finset.Ico (k + 1) m, (1 - completeStageAbsorbProb n j)) *
            completeStageAbsorbProb n m) * (1 / ((k + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        sum_Icc_absorb_prod_eq_one (by omega : 1 ≤ k + 1) hkn, one_mul, mul_one]
    rw [mul_add, Finset.mul_sum, hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [ico_insert (Finset.mem_Icc.mp hm).1, Finset.prod_insert (by simp), harmonic_succ,
      Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]; ring
  have h1 : A 1 = completeExpectedHopCount n := by
    dsimp only [A]; rw [completeExpectedHopCount_def]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [completeStageStopProb_of_pos n (Finset.mem_Icc.mp hm).1,
      show (harmonic 1 : ℝ) = 1 by norm_num [harmonic, harmonic_succ]]; ring
  rw [integral_congr_ae ((ae_cutMinHopCount_singleton_eq_auxHopCount
      (SimpleGraph.completeGraph (Fin n)) hrate i).mono fun _ h ↦
        congrArg (fun m : ℕ ↦ (m : ℝ)) h.symm),
    integral_cutMinHopCount_completeGraph_affine hn hrate (fun m ↦ (m : ℝ)) 1 1
      (fun m ↦ by push_cast; ring) A (fun _ ↦ 1) (by simp [A, completeStageAbsorbProb]) rfl hA
      (fun k _ _ ↦ by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring)
      (n - 1) {i} (Finset.singleton_nonempty i) (by simp) (fun _ ↦ 0),
    Finset.card_singleton, h1]; simp

theorem integral_pow_auxHopCount_completeGraph {n : ℕ} (hn : 2 ≤ n) {rate : ℝ} (hrate : 0 < rate)
    (i : Fin n) (p : ℝ) : ∫ ω, p ^ (auxHopCount (SimpleGraph.completeGraph (Fin n)) i ω)
        ∂(auxWeightMeasure (SimpleGraph.completeGraph (Fin n)) rate) =
      ∑ k ∈ Finset.Icc 1 n,
        completeStageStopProb n k * ∏ j ∈ Finset.range k, ((j : ℝ) + p) / ((j : ℝ) + 1) := by
  let B : ℕ → ℝ := fun k ↦ ∑ m ∈ Finset.Icc k n, (∏ j ∈ Finset.Ico k m,
    (1 - completeStageAbsorbProb n j)) * completeStageAbsorbProb n m *
      (p * ∏ j ∈ Finset.Ico k m, ((j : ℝ) + p) / ((j : ℝ) + 1))
  have hB : ∀ k, 1 ≤ k → k < n → B k = completeStageAbsorbProb n k * p +
      (1 - completeStageAbsorbProb n k) * B (k + 1) * (((k : ℝ) + p) / ((k : ℝ) + 1)) := by
    intro k _ hkn; dsimp only [B]; rw [icc_insert hkn.le, Finset.sum_insert (by simp),
      Finset.Ico_self, Finset.prod_empty, Finset.prod_empty, one_mul, mul_one]
    congr 1; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [ico_insert (Finset.mem_Icc.mp hm).1, Finset.prod_insert (by simp),
      Finset.prod_insert (by simp)]; ring
  have h1 : B 1 = ∑ k ∈ Finset.Icc 1 n,
      completeStageStopProb n k * ∏ j ∈ Finset.range k, ((j : ℝ) + p) / ((j : ℝ) + 1) := by
    dsimp only [B]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hrg : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [completeStageStopProb_of_pos n hm1, hrg, Finset.prod_insert (by simp)]; simp
  rw [integral_congr_ae ((ae_cutMinHopCount_singleton_eq_auxHopCount
      (SimpleGraph.completeGraph (Fin n)) hrate i).mono fun _ h ↦
        congrArg (fun m : ℕ ↦ p ^ m) h.symm),
    integral_cutMinHopCount_completeGraph_affine hn hrate (fun m ↦ p ^ m) p 0
      (fun m ↦ by rw [pow_succ', add_zero]) (fun _ ↦ 0) B rfl
      (by simp [B, completeStageAbsorbProb]) (fun _ _ _ ↦ by ring) hB
      (n - 1) {i} (Finset.singleton_nonempty i) (by simp) (fun _ ↦ 0),
    Finset.card_singleton, h1]; simp

end Papers.arxiv_2501_13086
