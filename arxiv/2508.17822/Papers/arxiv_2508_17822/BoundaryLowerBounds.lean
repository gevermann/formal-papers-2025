module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesic
public import Papers.arxiv_2508_17822.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeIndependence
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesicCDF
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.WalkExpectation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.WalkPatternBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Geodesic-Boundary Lower Bounds and Spectral Connectivity Bounds

Unconditional companion results for Rubin, Loomba, and Jones, *Limits of message passing for node
classification: How class-bottlenecks restrict signal-to-noise ratio* (`arXiv:2508.17822v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `setIntegral_pow_moorePenroseSymmAdj_boundary_ge`: matching lower bound on the geodesic
   boundary `{G | G.edist i j = r}` for sparse inhomogeneous random graph ensembles.
2. `higherOrderTotalConn_moorePenroseSymmAdj_le_one` and
   `higherOrderHomophily_moorePenroseSymmAdj_le_one`: spectral upper bounds `≤ 1` for higher-order
   total connectivity and homophily of `G.moorePenroseSymmAdj`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators NNReal Topology unitInterval

namespace Papers.arxiv_2508_17822

/-! ### 1. Elementary Jensen and Bernoulli Inequalities -/

section JensenBernoulli

private lemma inv_integral_le_integral_inv {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : ∀ x, 0 < f x) (ha : 0 < ∫ x, f x ∂μ) :
    (∫ x, f x ∂μ)⁻¹ ≤ ∫ x, (f x)⁻¹ ∂μ := by
  set a := ∫ x, f x ∂μ
  have hpoint : ∀ x, a⁻¹ - a⁻¹ ^ 2 * (f x - a) ≤ (f x)⁻¹ := fun x ↦ by
    have hdiff : (f x)⁻¹ - (a⁻¹ - a⁻¹ ^ 2 * (f x - a)) = (f x - a) ^ 2 / (a ^ 2 * f x) := by
      field_simp [ha.ne', (hf x).ne']; ring
    linarith [div_nonneg (sq_nonneg (f x - a)) (mul_nonneg (sq_nonneg a) (hf x).le)]
  have hmono := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpoint
  have hlhs : ∫ x, (a⁻¹ - a⁻¹ ^ 2 * (f x - a)) ∂μ = a⁻¹ := by
    rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const_mul,
      integral_sub Integrable.of_finite (integrable_const _), integral_const, integral_const,
      probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]; ring
  rwa [hlhs] at hmono

private lemma inv_sqrt_integral_le_integral_inv_sqrt {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : ∀ x, 0 < f x) (ha : 0 < ∫ x, f x ∂μ) :
    (Real.sqrt (∫ x, f x ∂μ))⁻¹ ≤ ∫ x, (Real.sqrt (f x))⁻¹ ∂μ := by
  set a := ∫ x, f x ∂μ
  set v := Real.sqrt a
  have hv : 0 < v := Real.sqrt_pos.mpr ha
  have hpoint : ∀ x, v⁻¹ - (2 * v ^ 3)⁻¹ * (f x - a) ≤ (Real.sqrt (f x))⁻¹ := fun x ↦ by
    set u := Real.sqrt (f x)
    have hu : 0 < u := Real.sqrt_pos.mpr (hf x)
    have hdiff : u⁻¹ - (v⁻¹ - (2 * v ^ 3)⁻¹ * (f x - a)) =
        (u - v) ^ 2 * (u + 2 * v) / (2 * u * v ^ 3) := by
      rw [← Real.sq_sqrt (hf x).le, ← Real.sq_sqrt ha.le]; field_simp [hu.ne', hv.ne']; ring
    linarith [div_nonneg (mul_nonneg (sq_nonneg (u - v)) (by linarith : 0 ≤ u + 2 * v))
      (by positivity : (0 : ℝ) ≤ 2 * u * v ^ 3)]
  have hmono := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpoint
  have hlhs : ∫ x, (v⁻¹ - (2 * v ^ 3)⁻¹ * (f x - a)) ∂μ = v⁻¹ := by
    rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const_mul,
      integral_sub Integrable.of_finite (integrable_const _), integral_const, integral_const,
      probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]; ring
  rwa [hlhs] at hmono

private lemma one_sub_mul_le_inv_one_add_pow (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 - (r : ℝ) * x ≤ ((1 + x)⁻¹) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hneg : 1 - ((r + 1 : ℕ) : ℝ) * x ≤ 0
    · exact hneg.trans (by positivity)
    · push Not at hneg
      have h1x : 0 ≤ 1 - x := by
        have : (0 : ℝ) ≤ (r : ℝ) * x := mul_nonneg (Nat.cast_nonneg r) hx
        push_cast at hneg; linarith
      have hstep : 1 - ((r + 1 : ℕ) : ℝ) * x ≤ (1 - (r : ℝ) * x) * (1 - x) := by
        have : 0 ≤ (r : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg r) (sq_nonneg x)
        push_cast; nlinarith
      have hinv : 1 - x ≤ (1 + x)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
      calc
        1 - ((r + 1 : ℕ) : ℝ) * x ≤ (1 - (r : ℝ) * x) * (1 - x) := hstep
        _ ≤ ((1 + x)⁻¹) ^ r * (1 + x)⁻¹ := mul_le_mul ih hinv h1x (by positivity)
        _ = ((1 + x)⁻¹) ^ (r + 1) := (pow_succ _ r).symm

end JensenBernoulli

/-! ### 2. Single-Path Lower Bound and Non-Injective Tail -/

section SinglePathLower

private lemma integral_ncard_inter_finset_eq {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ∫ G, ((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) ∂(inhomogeneousRandomMeasure V p) =
      ∑ e ∈ S, (p e : ℝ) := by
  classical
  have hncard : ∀ G : SimpleGraph V,
      ((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) =
        ∑ e ∈ S, Set.indicator {G' : SimpleGraph V | e ∈ G'.edgeSet} (fun _ ↦ (1 : ℝ)) G := by
    intro G
    have hset : G.edgeSet ∩ (S : Set (Sym2 V)) =
        ((S.filter (fun e ↦ e ∈ G.edgeSet) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e; simp [and_comm]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by by_cases he : e ∈ G.edgeSet <;> simp [he]
  simp_rw [hncard]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [integral_indicator (Set.toFinite _).measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  have heq : {G' : SimpleGraph V | e ∈ G'.edgeSet} =
      {G' : SimpleGraph V | ∀ e' ∈ ({e} : Finset (Sym2 V)), e' ∈ G'.edgeSet} := by ext G'; simp
  rw [heq, measureReal_edgeFinset_subset_inhomogeneousRandomMeasure p
    (fun e' he' ↦ by rw [Finset.mem_singleton.mp he']; exact hS e he)]
  simp

private lemma ncard_neighborSet_le_ext_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {U : Finset V} {u : V} (hu : u ∈ U) :
    (G.neighborSet u).ncard ≤
      (G.edgeSet ∩ (extIncidentEdges U u : Set (Sym2 V))).ncard + (U.card - 1) := by
  classical
  rw [← G.coe_neighborFinset, Set.ncard_coe_finset]
  have hunion : G.neighborFinset u = (G.neighborFinset u \ U) ∪ (G.neighborFinset u ∩ U) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hcard_le : (G.neighborFinset u).card ≤
      (G.neighborFinset u \ U).card + (G.neighborFinset u ∩ U).card := by
    conv_lhs => rw [hunion]
    exact Finset.card_union_le _ _
  have hin_le : (G.neighborFinset u ∩ U).card ≤ U.card - 1 := by
    have hsub : G.neighborFinset u ∩ U ⊆ U.erase u := fun x hx ↦ by
      rcases Finset.mem_inter.mp hx with ⟨hxn, hxU⟩
      exact Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset G u x).mp hxn).ne', hxU⟩
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hu)
  have hout_le : (G.neighborFinset u \ U).card ≤
      (G.edgeSet ∩ (extIncidentEdges U u : Set (Sym2 V))).ncard := by
    let T := (extIncidentEdges U u).filter (fun e ↦ e ∈ G.edgeSet)
    have hT_eq : G.edgeSet ∩ (extIncidentEdges U u : Set (Sym2 V)) = (T : Set (Sym2 V)) := by
      ext e; simp [T, and_comm]
    rw [hT_eq, Set.ncard_coe_finset]
    refine Finset.card_le_card_of_injOn (fun x ↦ s(u, x)) (fun x hx ↦ ?_) (fun x hx y _ hxy ↦ ?_)
    · rcases Finset.mem_sdiff.mp hx with ⟨hxn, hxU⟩
      exact Finset.mem_filter.mpr ⟨mem_extIncidentEdges_iff.mpr ⟨x, hxU, rfl⟩,
        (SimpleGraph.mem_edgeSet (G := G)).mpr ((SimpleGraph.mem_neighborFinset G u x).mp hxn)⟩
    · rcases Sym2.eq_iff.mp hxy with ⟨_, hEq⟩ | ⟨_, hxu⟩
      · exact hEq
      · exact absurd hxu.symm
          ((SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_sdiff.mp hx).1).ne
  omega

private lemma path_neighborSet_ncard_pos {V : Type*} [Finite V]
    {i j : V} {m : ℕ} {f : Fin m → V} {G : SimpleGraph V}
    (hG : G ∈ pathEdgeEvent (i := i) (j := j) f) (t : Fin (m + 2)) :
    0 < (G.neighborSet (pathVertices i j f t)).ncard := by
  classical
  let _ := Fintype.ofFinite V
  rw [← G.coe_neighborFinset, Set.ncard_coe_finset, Finset.card_pos]
  rw [pathEdgeEvent_def] at hG
  exact Fin.cases ⟨_, (SimpleGraph.mem_neighborFinset G _ _).mpr (hG 0)⟩
    (fun l ↦ ⟨_, (SimpleGraph.mem_neighborFinset G _ _).mpr (hG l).symm⟩) t

private lemma integral_path_inv_deg_ge {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} {m : ℕ} {f : Fin m → V}
    (hinj : Function.Injective (pathVertices i j f)) :
    pathExpectedEdgeProd p (i := i) (j := j) f *
        ((Real.sqrt (expectedDegreeVec p i + (m + 1 : ℕ)))⁻¹ *
          (Real.sqrt (expectedDegreeVec p j + (m + 1 : ℕ)))⁻¹) *
        ∏ s : Fin m, (expectedDegreeVec p (f s) + (m + 1 : ℕ))⁻¹ ≤
      ∫ G in pathEdgeEvent (i := i) (j := j) f,
        (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
          ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
        ∂(inhomogeneousRandomMeasure V p) := by
  classical
  let μ := inhomogeneousRandomMeasure V p
  let v := pathVertices i j f
  let U := walkVertexFinset v
  let B := walkEdgeFinset v
  let E : Set (SimpleGraph V) := pathEdgeEvent (i := i) (j := j) f
  let rR : ℝ := ((m + 1 : ℕ) : ℝ)
  have hrR_pos : 0 < rR := by positivity
  have hv_mem : ∀ t : Fin (m + 2), v t ∈ U := fun t ↦ (mem_walkVertexFinset_iff v).mpr ⟨t, rfl⟩
  have hU_card : U.card - 1 ≤ m + 1 := by
    have hc : U.card ≤ m + 2 := by
      dsimp [U]; rw [walkVertexFinset_def]; exact Finset.card_image_le.trans_eq (by simp)
    omega
  have hE_iff : ∀ G : SimpleGraph V, G ∈ E ↔ ∀ e ∈ B, e ∈ G.edgeSet := fun G ↦ by
    simp only [E, pathEdgeEvent_def, Set.mem_ofPred_eq, B, mem_walkEdgeFinset_iff]
    constructor
    · rintro hG e ⟨l, rfl⟩; exact (SimpleGraph.mem_edgeSet (G := G)).mpr (hG l)
    · exact fun hG l ↦ (SimpleGraph.mem_edgeSet (G := G)).mp (hG _ ⟨l, rfl⟩)
  have hB_nd : ∀ e ∈ B, ¬ e.IsDiag := fun e he ↦ by
    obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff v).mp he
    have hne : v l.castSucc ≠ v l.succ := fun h ↦ by
      have hv := congrArg Fin.val (hinj h); simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
    simpa using hne
  have hB_in : ∀ e ∈ B, ∀ x ∈ e, x ∈ U := fun e he x hx ↦ by
    obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff v).mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hv_mem l.castSucc
    · exact hv_mem l.succ
  let T : Fin (m + 2) → Finset (Sym2 V) := fun t ↦ extIncidentEdges U (v t)
  have hT_nd : ∀ t ∈ (Finset.univ : Finset (Fin (m + 2))), ∀ e ∈ T t, ¬ e.IsDiag :=
    fun t _ e he ↦ mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag (hv_mem t) he)
  have hT_disj : Set.Pairwise ((Finset.univ : Finset (Fin (m + 2))) : Set (Fin (m + 2)))
      (fun t₁ t₂ ↦ Disjoint (T t₁) (T t₂)) := fun t₁ _ t₂ _ hne ↦
    pairwiseDisjoint_extIncidentEdges U (hv_mem t₁) (hv_mem t₂) (fun h ↦ hne (hinj h))
  let g : Fin (m + 2) → SimpleGraph V → ℝ := fun t G ↦
    if t = 0 ∨ t = Fin.last (m + 1) then
      (Real.sqrt (((G.edgeSet ∩ (T t : Set (Sym2 V))).ncard : ℝ) + rR))⁻¹
    else
      (((G.edgeSet ∩ (T t : Set (Sym2 V))).ncard : ℝ) + rR)⁻¹
  have hg_zero : ∀ G, g 0 G =
      (Real.sqrt (((G.edgeSet ∩ (T 0 : Set (Sym2 V))).ncard : ℝ) + rR))⁻¹ := fun G ↦ by simp [g]
  have hg_last : ∀ G, g (Fin.last (m + 1)) G =
      (Real.sqrt (((G.edgeSet ∩ (T (Fin.last (m + 1)) : Set (Sym2 V))).ncard : ℝ) + rR))⁻¹ :=
    fun G ↦ by simp [g]
  have hg_inner : ∀ (s : Fin m) (G : SimpleGraph V), g s.castSucc.succ G =
      (((G.edgeSet ∩ (T s.castSucc.succ : Set (Sym2 V))).ncard : ℝ) + rR)⁻¹ := fun s G ↦ by
    have hlast : s.castSucc.succ ≠ Fin.last (m + 1) := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
      omega
    simp [g, Fin.succ_ne_zero, hlast]
  have hprod_split : ∀ h : Fin (m + 2) → ℝ,
      ∏ t : Fin (m + 2), h t = (h 0 * h (Fin.last (m + 1))) * ∏ s : Fin m, h s.castSucc.succ :=
    fun h ↦ by
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      change h 0 * ((∏ s : Fin m, h s.castSucc.succ) * h (Fin.last (m + 1))) = _; ring
  have hpoint : ∀ G : SimpleGraph V,
      (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) * (∏ t : Fin (m + 2), g t G) ≤
        E.indicator (fun G' ↦
          (Real.sqrt (((G'.neighborSet i).ncard : ℝ) * (G'.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G'.neighborSet (f s)).ncard : ℝ)⁻¹) G := by
    intro G
    by_cases hG : G ∈ E
    · rw [Set.indicator_of_mem hG, ite_eq_left_iff.mpr fun h ↦ (h ((hE_iff G).mp hG)).elim,
        one_mul, hprod_split, hg_zero, hg_last]
      have hdeg_le : ∀ t : Fin (m + 2), ((G.neighborSet (v t)).ncard : ℝ) ≤
          ((G.edgeSet ∩ (T t : Set (Sym2 V))).ncard : ℝ) + rR := fun t ↦ by
        dsimp [rR, T]
        exact_mod_cast (ncard_neighborSet_le_ext_add G (hv_mem t)).trans
          (Nat.add_le_add_left hU_card _)
      have hdeg_pos : ∀ t : Fin (m + 2), (0 : ℝ) < ((G.neighborSet (v t)).ncard : ℝ) := fun t ↦
        Nat.cast_pos.mpr (path_neighborSet_ncard_pos hG t)
      have hend : (Real.sqrt (((G.edgeSet ∩ (T 0 : Set (Sym2 V))).ncard : ℝ) + rR))⁻¹ *
            (Real.sqrt (((G.edgeSet ∩ (T (Fin.last (m + 1)) : Set (Sym2 V))).ncard : ℝ) + rR))⁻¹ ≤
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
        have h0 := inv_anti₀ (Real.sqrt_pos.mpr (hdeg_pos 0)) (Real.sqrt_le_sqrt (hdeg_le 0))
        have hl := inv_anti₀ (Real.sqrt_pos.mpr (hdeg_pos (Fin.last (m + 1))))
          (Real.sqrt_le_sqrt (hdeg_le (Fin.last (m + 1))))
        simp only [v, pathVertices_zero, pathVertices_last] at h0 hl
        exact mul_le_mul h0 hl (by positivity) (by positivity)
      have hmid : ∏ s : Fin m, g s.castSucc.succ G ≤
          ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹ := by
        refine Finset.prod_le_prod₀ (fun s _ ↦ by rw [hg_inner]; positivity) fun s _ ↦ ?_
        rw [hg_inner]
        simpa [v, pathVertices_inner] using inv_anti₀ (hdeg_pos s.castSucc.succ)
          (hdeg_le s.castSucc.succ)
      exact mul_le_mul hend hmid (Finset.prod_nonneg fun s _ ↦ by rw [hg_inner]; positivity)
        (by positivity)
    · rw [Set.indicator_of_notMem hG,
        ite_eq_right_iff.mpr fun h ↦ (hG ((hE_iff G).mpr h)).elim, zero_mul]
  have hmono := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpoint
  rw [integral_indicator (Set.toFinite E).measurableSet] at hmono
  refine le_trans ?_ hmono
  have hsupp_g : ∀ t ∈ (Finset.univ : Finset (Fin (m + 2))), ∀ G₁ G₂ : SimpleGraph V,
      (∀ e ∈ T t, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → g t G₁ = g t G₂ := fun t _ G₁ G₂ hEq ↦ by
    have hset : G₁.edgeSet ∩ (T t : Set (Sym2 V)) = G₂.edgeSet ∩ (T t : Set (Sym2 V)) := by
      ext e; simp only [Set.mem_inter_iff, Finset.mem_coe]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hEq e h2).mp h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨(hEq e h2).mpr h1, h2⟩⟩
    simp only [g, hset]
  have hdisj_BT : Disjoint B ((Finset.univ : Finset (Fin (m + 2))).biUnion T) :=
    Finset.disjoint_right.mpr fun e he hBe ↦ by
      obtain ⟨t, _, het⟩ := Finset.mem_biUnion.mp he
      exact Finset.disjoint_left.mp (disjoint_extIncidentEdges_of_subset hB_in) hBe het
  have hfac1 := integral_mul_of_disjoint_edgeSupport p hB_nd
    (fun e he ↦ by obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he; exact hT_nd t ht e het)
    hdisj_BT
    (f := fun G ↦ if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0)
    (g := fun G ↦ ∏ t : Fin (m + 2), g t G)
    (fun G₁ G₂ hEq ↦ by
      have : (∀ e ∈ B, e ∈ G₁.edgeSet) ↔ (∀ e ∈ B, e ∈ G₂.edgeSet) :=
        ⟨fun h e he ↦ (hEq e he).mp (h e he), fun h e he ↦ (hEq e he).mpr (h e he)⟩
      simp [this])
    (fun G₁ G₂ hEq ↦ Finset.prod_congr rfl fun t ht ↦ hsupp_g t ht G₁ G₂ fun e he ↦
      hEq e (Finset.mem_biUnion.mpr ⟨t, ht, he⟩))
  rw [hfac1, integral_finset_prod_of_pairwise_disjoint_edgeSupport p Finset.univ T g
    hT_nd hT_disj hsupp_g, hprod_split]
  have hB_int : ∫ G, (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) ∂μ =
      pathExpectedEdgeProd p (i := i) (j := j) f := by
    have hind : (fun G : SimpleGraph V ↦ if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) =
        E.indicator (fun _ ↦ (1 : ℝ)) := by
      funext G; by_cases hG : G ∈ E
      · rw [Set.indicator_of_mem hG, ite_eq_left_iff.mpr fun h ↦ (h ((hE_iff G).mp hG)).elim]
      · rw [Set.indicator_of_notMem hG, ite_eq_right_iff.mpr fun h ↦ (hG ((hE_iff G).mpr h)).elim]
    rw [hind, integral_indicator (Set.toFinite E).measurableSet, setIntegral_const, smul_eq_mul,
      mul_one, measureReal_pathEdgeEvent_inhomogeneousRandomMeasure p f hinj]
  rw [hB_int]
  have hint_deg : ∀ t : Fin (m + 2),
      ∫ G, (((G.edgeSet ∩ (T t : Set (Sym2 V))).ncard : ℝ) + rR) ∂μ =
        extExpectedDeg p U (v t) + rR := fun t ↦ by
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_ncard_inter_finset_eq p (hT_nd t (Finset.mem_univ t)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, extExpectedDeg_def]
  have hjensen_inv : ∀ t : Fin (m + 2), (expectedDegreeVec p (v t) + rR)⁻¹ ≤
      ∫ G, (((G.edgeSet ∩ (T t : Set (Sym2 V))).ncard : ℝ) + rR)⁻¹ ∂μ := fun t ↦ by
    have hpos : 0 < extExpectedDeg p U (v t) + rR := by linarith [extExpectedDeg_nonneg p U (v t)]
    have h1 := inv_integral_le_integral_inv (μ := μ)
      (fun G ↦ add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hrR_pos) (hint_deg t ▸ hpos)
    rw [hint_deg t] at h1
    exact (inv_anti₀ hpos (by linarith [extExpectedDeg_le_expectedDegreeVec p (hv_mem t)])).trans h1
  have hjensen_sqrt : ∀ t : Fin (m + 2), (Real.sqrt (expectedDegreeVec p (v t) + rR))⁻¹ ≤
      ∫ G, (Real.sqrt (((G.edgeSet ∩ (T t : Set (Sym2 V))).ncard : ℝ) + rR))⁻¹ ∂μ := fun t ↦ by
    have hpos : 0 < extExpectedDeg p U (v t) + rR := by linarith [extExpectedDeg_nonneg p U (v t)]
    have h1 := inv_sqrt_integral_le_integral_inv_sqrt (μ := μ)
      (fun G ↦ add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hrR_pos) (hint_deg t ▸ hpos)
    rw [hint_deg t] at h1
    exact (inv_anti₀ (Real.sqrt_pos.mpr hpos)
      (Real.sqrt_le_sqrt (by linarith [extExpectedDeg_le_expectedDegreeVec p (hv_mem t)]))).trans h1
  have hend_ge :
      (Real.sqrt (expectedDegreeVec p i + rR))⁻¹ * (Real.sqrt (expectedDegreeVec p j + rR))⁻¹ ≤
        (∫ G, g 0 G ∂μ) * (∫ G, g (Fin.last (m + 1)) G ∂μ) := by
    simp_rw [hg_zero, hg_last]
    have h0 := hjensen_sqrt 0
    have hl := hjensen_sqrt (Fin.last (m + 1))
    simp only [v, pathVertices_zero, pathVertices_last] at h0 hl
    exact mul_le_mul h0 hl (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hmid_ge : ∏ s : Fin m, (expectedDegreeVec p (f s) + rR)⁻¹ ≤
      ∏ s : Fin m, ∫ G, g s.castSucc.succ G ∂μ := by
    refine Finset.prod_le_prod₀ (fun s _ ↦ inv_nonneg.mpr
      (add_nonneg (expectedDegreeVec_nonneg p (f s)) hrR_pos.le)) fun s _ ↦ ?_
    simp_rw [hg_inner]
    simpa [v, pathVertices_inner] using hjensen_inv s.castSucc.succ
  have hpep_nn : 0 ≤ pathExpectedEdgeProd p (i := i) (j := j) f := by
    rw [pathExpectedEdgeProd_def]; exact Finset.prod_nonneg fun _ _ ↦ expectedAdjMatrix_nonneg p _ _
  have hg0_nn : 0 ≤ ∫ G, g 0 G ∂μ := integral_nonneg fun G ↦ by rw [hg_zero]; positivity
  have hgl_nn : 0 ≤ ∫ G, g (Fin.last (m + 1)) G ∂μ :=
    integral_nonneg fun G ↦ by rw [hg_last]; positivity
  conv_rhs => rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hend_ge hpep_nn) hmid_ge
    (Finset.prod_nonneg fun s _ ↦ inv_nonneg.mpr
      (add_nonneg (expectedDegreeVec_nonneg p (f s)) hrR_pos.le))
    (mul_nonneg hpep_nn (mul_nonneg hg0_nn hgl_nn))

private lemma prod_expectedSymmNormAdjMatrix_pathVertices {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} {m : ℕ} (f : Fin m → V) :
    ∏ l : Fin (m + 1),
        expectedSymmNormAdjMatrix p (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) =
      (Real.sqrt (expectedDegreeVec p i))⁻¹ * (Real.sqrt (expectedDegreeVec p j))⁻¹ *
        (∏ s : Fin m, (expectedDegreeVec p (f s))⁻¹) *
        pathExpectedEdgeProd p (i := i) (j := j) f := by
  let a : Fin (m + 2) → ℝ := fun k ↦ (Real.sqrt (expectedDegreeVec p (pathVertices i j f k)))⁻¹
  have hfac : ∀ l : Fin (m + 1),
      expectedSymmNormAdjMatrix p (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) =
        (a l.castSucc * a l.succ) *
          expectedAdjMatrix p (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) :=
    fun l ↦ by rw [expectedSymmNormAdjMatrix_apply]; dsimp [a]; ring
  simp_rw [hfac, Finset.prod_mul_distrib]
  have h1 : ∏ l : Fin (m + 1), a l.castSucc = a 0 * ∏ s : Fin m, a s.castSucc.succ := by
    rw [Fin.prod_univ_succ]; rfl
  have h2 : ∏ l : Fin (m + 1), a l.succ =
      (∏ s : Fin m, a s.castSucc.succ) * a (Fin.last (m + 1)) := by
    rw [Fin.prod_univ_castSucc]; rfl
  have hsq : (∏ s : Fin m, a s.castSucc.succ) * (∏ s : Fin m, a s.castSucc.succ) =
      ∏ s : Fin m, (expectedDegreeVec p (f s))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp only [a, pathVertices_inner, ← mul_inv, Real.mul_self_sqrt (expectedDegreeVec_nonneg p _)]
  rw [h1, h2, ← pathExpectedEdgeProd_def]
  have ha0 : a 0 = (Real.sqrt (expectedDegreeVec p i))⁻¹ := by simp [a, pathVertices_zero]
  have hal : a (Fin.last (m + 1)) = (Real.sqrt (expectedDegreeVec p j))⁻¹ := by
    simp [a, pathVertices_last]
  calc
    (a 0 * ∏ s : Fin m, a s.castSucc.succ) *
        ((∏ s : Fin m, a s.castSucc.succ) * a (Fin.last (m + 1))) *
        pathExpectedEdgeProd p (i := i) (j := j) f
        = (a 0 * a (Fin.last (m + 1))) *
            ((∏ s : Fin m, a s.castSucc.succ) * (∏ s : Fin m, a s.castSucc.succ)) *
            pathExpectedEdgeProd p (i := i) (j := j) f := by ring
    _ = _ := by rw [ha0, hal, hsq]

private lemma card_fiber_coord_le {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (s₀ : Fin m) (g : ({t : Fin m // t ≠ s₀} → V) → V) :
    (Finset.univ.filter (fun f : Fin m → V ↦ f s₀ = g (fun t ↦ f t.1))).card ≤
      Fintype.card V ^ (m - 1) := by
  let res : (Fin m → V) → ({t : Fin m // t ≠ s₀} → V) := fun f t ↦ f t.1
  have hinj : Set.InjOn res
      ((Finset.univ.filter (fun f : Fin m → V ↦ f s₀ = g (fun t ↦ f t.1))) : Set _) := by
    intro f₁ hf₁ f₂ hf₂ hEq
    funext s
    by_cases hs : s = s₀
    · subst hs; rw [(Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2]
      exact congrArg g hEq
    · exact congrFun hEq ⟨s, hs⟩
  calc
    (Finset.univ.filter (fun f : Fin m → V ↦ f s₀ = g (fun t ↦ f t.1))).card
        = ((Finset.univ.filter _).image res).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card ({t : Fin m // t ≠ s₀} → V) := Finset.card_le_univ _
    _ = Fintype.card V ^ Fintype.card {t : Fin m // t ≠ s₀} := Fintype.card_fun
    _ = Fintype.card V ^ (m - 1) := by
        congr 1
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

private lemma card_noninj_pathVertices_le {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} (hij : i ≠ j) {m : ℕ} :
    (Finset.univ.filter (fun f : Fin m → V ↦ ¬ Function.Injective (pathVertices i j f))).card ≤
      (m + 2) ^ 2 * Fintype.card V ^ (m - 1) := by
  let Ai : Fin m → Finset (Fin m → V) := fun s ↦ Finset.univ.filter fun f ↦ f s = i
  let Aj : Fin m → Finset (Fin m → V) := fun s ↦ Finset.univ.filter fun f ↦ f s = j
  let Ap : Fin m × Fin m → Finset (Fin m → V) := fun p ↦
    if p.1 ≠ p.2 then Finset.univ.filter fun f ↦ f p.1 = f p.2 else ∅
  have hsub : Finset.univ.filter (fun f : Fin m → V ↦ ¬ Function.Injective (pathVertices i j f)) ⊆
      (Finset.univ.biUnion Ai ∪ Finset.univ.biUnion Aj) ∪ Finset.univ.biUnion Ap := by
    intro f hf
    have hni := (Finset.mem_filter.mp hf).2
    rw [Function.Injective] at hni; push Not at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    have hsplit : ∀ k : Fin (m + 2),
        k = 0 ∨ k = Fin.last (m + 1) ∨ ∃ s : Fin m, k = s.castSucc.succ := fun k ↦ by
      refine Fin.cases (Or.inl rfl) (fun k' ↦ ?_) k
      refine Fin.lastCases (Or.inr (Or.inl rfl)) (fun s ↦ Or.inr (Or.inr ⟨s, rfl⟩)) k'
    rcases hsplit a with rfl | rfl | ⟨sa, rfl⟩ <;> rcases hsplit b with rfl | rfl | ⟨sb, rfl⟩
    · exact (hne rfl).elim
    · exact absurd (by simpa [pathVertices_zero, pathVertices_last] using hab) hij
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨sb, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [pathVertices_zero, pathVertices_inner] using hab.symm⟩⟩))
    · exact absurd (by simpa [pathVertices_zero, pathVertices_last] using hab.symm) hij
    · exact (hne rfl).elim
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨sb, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [pathVertices_last, pathVertices_inner] using hab.symm⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨sa, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [pathVertices_zero, pathVertices_inner] using hab⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨sa, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [pathVertices_last, pathVertices_inner] using hab⟩⟩))
    · have hsne : sa ≠ sb := fun h ↦ hne (by rw [h])
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(sa, sb), Finset.mem_univ _, by
        simpa [Ap, hsne, pathVertices_inner] using hab⟩)
  have hAi : (Finset.univ.biUnion Ai).card ≤ m * Fintype.card V ^ (m - 1) :=
    (Finset.card_biUnion_le).trans <| (Finset.sum_le_sum fun s _ ↦
      card_fiber_coord_le s (fun _ ↦ i)).trans_eq (by simp)
  have hAj : (Finset.univ.biUnion Aj).card ≤ m * Fintype.card V ^ (m - 1) :=
    (Finset.card_biUnion_le).trans <| (Finset.sum_le_sum fun s _ ↦
      card_fiber_coord_le s (fun _ ↦ j)).trans_eq (by simp)
  have hAp : (Finset.univ.biUnion Ap).card ≤ m ^ 2 * Fintype.card V ^ (m - 1) := by
    refine (Finset.card_biUnion_le).trans ?_
    have hle : ∀ p : Fin m × Fin m, (Ap p).card ≤ Fintype.card V ^ (m - 1) := fun ⟨s₁, s₂⟩ ↦ by
      by_cases heq : s₁ = s₂
      · subst heq; simp [Ap]
      · have hAp_eq : Ap (s₁, s₂) = Finset.univ.filter fun f : Fin m → V ↦ f s₁ = f s₂ := by
          simp [Ap, heq]
        rw [hAp_eq]
        exact card_fiber_coord_le s₁ (fun r ↦ r ⟨s₂, fun h ↦ heq h.symm⟩)
    exact (Finset.sum_le_sum fun p _ ↦ hle p).trans_eq (by simp [sq])
  have hunion := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcoef : m + m + m ^ 2 ≤ (m + 2) ^ 2 := by nlinarith
  calc
    (Finset.univ.filter _).card ≤ (m + m + m ^ 2) * Fintype.card V ^ (m - 1) := by
      have := Nat.add_le_add (Nat.add_le_add hAi hAj) hAp
      linarith [hunion]
    _ ≤ (m + 2) ^ 2 * Fintype.card V ^ (m - 1) := Nat.mul_le_mul_right _ hcoef

end SinglePathLower

/-! ### 3. Overlap Error Bound via Simple-Path Concatenation Patterns -/

section OverlapError

private def concatWalk {V : Type*} {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) : Fin (r + t + 1) → V :=
  fun q ↦ if h : q.val ≤ r then v ⟨q.val, by omega⟩ else u ⟨r + t - q.val, by omega⟩

private lemma concatWalk_at_rev {V : Type*} {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) (hmid : v (Fin.last r) = u (Fin.last t))
    (k : Fin (t + 1)) :
    concatWalk v u ⟨r + t - k.val, by omega⟩ = u k := by
  by_cases hk : k.val = t
  · have hle : r + t - k.val ≤ r := by omega
    simp only [concatWalk, hle, ↓reduceDIte]
    have h1 : (⟨r + t - k.val, by omega⟩ : Fin (r + 1)) = Fin.last r :=
      Fin.ext (by simp [Fin.last]; omega)
    rw [h1, hmid, show k = Fin.last t from Fin.ext hk]
  · have hgt : ¬ r + t - k.val ≤ r := by omega
    simp only [concatWalk, hgt, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)

private lemma walkVertexFinset_concatWalk_eq {V : Type*} [DecidableEq V] {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) (hmid : v (Fin.last r) = u (Fin.last t)) :
    walkVertexFinset (concatWalk v u) = walkVertexFinset v ∪ walkVertexFinset u := by
  ext x; simp only [mem_walkVertexFinset_iff, Finset.mem_union]
  constructor
  · rintro ⟨q, rfl⟩
    by_cases hq : q.val ≤ r
    · exact Or.inl ⟨⟨q.val, by omega⟩, by simp [concatWalk, hq]⟩
    · exact Or.inr ⟨⟨r + t - q.val, by omega⟩, by simp [concatWalk, hq]⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨⟨a.val, by omega⟩, by simp [concatWalk, Nat.lt_succ_iff.mp a.isLt]⟩
    · exact ⟨⟨r + t - b.val, by omega⟩, concatWalk_at_rev v u hmid b⟩

private lemma walkEdgeFinset_concatWalk_eq {V : Type*} [DecidableEq V] {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) (hmid : v (Fin.last r) = u (Fin.last t)) :
    walkEdgeFinset (concatWalk v u) = walkEdgeFinset v ∪ walkEdgeFinset u := by
  ext e; simp only [Finset.mem_union, mem_walkEdgeFinset_iff]
  constructor
  · rintro ⟨l, rfl⟩
    by_cases hlt : l.val < r
    · refine Or.inl ⟨⟨l.val, hlt⟩, ?_⟩
      simp only [concatWalk, Fin.val_castSucc, Fin.val_succ, show l.val ≤ r by omega,
        show l.val + 1 ≤ r by omega, ↓reduceDIte]; rfl
    · let k : Fin t := ⟨r + t - (l.val + 1), by omega⟩
      refine Or.inr ⟨k, ?_⟩
      have h1 : l.castSucc = ⟨r + t - k.succ.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      have h2 : l.succ = ⟨r + t - k.castSucc.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [h1, h2, concatWalk_at_rev v u hmid k.succ, concatWalk_at_rev v u hmid k.castSucc]
      exact Sym2.eq_swap
  · rintro (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · refine ⟨⟨l.val, by omega⟩, ?_⟩
      simp only [concatWalk, Fin.val_castSucc, Fin.val_succ, show l.val ≤ r by omega,
        show l.val + 1 ≤ r by omega, ↓reduceDIte]; rfl
    · let l : Fin (r + t) := ⟨r + t - (k.val + 1), by omega⟩
      refine ⟨l, ?_⟩
      have h1 : l.castSucc = ⟨r + t - k.succ.val, by omega⟩ := Fin.ext (by simp [l])
      have h2 : l.succ = ⟨r + t - k.castSucc.val, by omega⟩ := Fin.ext (by dsimp [l]; omega)
      rw [h1, h2, concatWalk_at_rev v u hmid k.succ, concatWalk_at_rev v u hmid k.castSucc]
      exact Sym2.eq_swap

private lemma concatWalk_pair_injective {V : Type*} (i j : V) (m k : ℕ) :
    Function.Injective (fun fg : (Fin m → V) × (Fin k → V) ↦
      concatWalk (pathVertices i j fg.1) (pathVertices i j fg.2)) := by
  rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ hEq
  ext s
  · have hq := congrFun hEq ⟨s.val + 1, by omega⟩
    simp only [concatWalk, show s.val + 1 ≤ m + 1 by omega, ↓reduceDIte] at hq
    simpa [show (⟨s.val + 1, by omega⟩ : Fin (m + 2)) = s.castSucc.succ from Fin.ext rfl,
      pathVertices_inner] using hq
  · have hq := congrFun hEq ⟨(m + 1) + (k + 1) - (s.val + 1), by omega⟩
    have hgt : ¬ (m + 1) + (k + 1) - (s.val + 1) ≤ m + 1 := by omega
    simp only [concatWalk, hgt, ↓reduceDIte] at hq
    have hs : (⟨(m + 1) + (k + 1) - ((m + 1) + (k + 1) - (s.val + 1)), by omega⟩ : Fin (k + 2)) =
        s.castSucc.succ := Fin.ext (by simp; omega)
    simpa [hs, pathVertices_inner] using hq

private lemma exists_uniform_poisson_const (M : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ k : ℕ, 1 ≤ k → k ≤ M → ∀ lam : ℝ≥0, 0 < lam →
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂(poissonMeasure lam) ≤ K * (lam : ℝ)⁻¹ ^ k := by
  induction M with
  | zero => exact ⟨1, le_rfl, fun k hk1 hk0 ↦ by omega⟩
  | succ M ih =>
    obtain ⟨K₁, hK₁, h1⟩ := ih
    obtain ⟨K₂, _, h2⟩ :=
      exists_integral_inv_add_one_pow_poissonMeasure_mul_le (k := M + 1) (Nat.succ_pos M)
    refine ⟨max K₁ K₂, le_trans hK₁ (le_max_left _ _), fun k hk1 hkM lam hlam ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hkM with rfl | hlt
    · exact (h2 lam hlam).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · exact (h1 k hk1 (Nat.lt_succ_iff.mp hlt) lam hlam).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma integral_overlap_pair_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {m t : ℕ} {C c d Kp : ℝ} (hC : 0 < C) (hc : 0 < c) (hd0 : 0 < d)
    (hKp1 : 1 ≤ Kp)
    (hPois : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * (m + 1) → ∀ lam : ℝ≥0, 0 < lam →
      ∫ k' : ℕ, (((k' : ℝ) + 1) ^ k)⁻¹ ∂(poissonMeasure lam) ≤ Kp * (lam : ℝ)⁻¹ ^ k)
    (hA : ∀ u v : V, expectedAdjMatrix p u v ≤ C * d / (Fintype.card V : ℝ))
    (hdeg : ∀ U : Finset V, U.card ≤ 2 * (m + 1) → ∀ u ∈ U, c * d ≤ extExpectedDeg p U u)
    {i j : V} {f : Fin m → V} {g : Fin t → V}
    (h1 : Function.Injective (pathVertices i j f))
    (h2 : Function.Injective (pathVertices i j g))
    (hU_card : (walkVertexFinset (concatWalk (pathVertices i j f) (pathVertices i j g))).card ≤
      2 * (m + 1)) :
    ∫ G in {G' : SimpleGraph V |
        ∀ e ∈ walkEdgeFinset (concatWalk (pathVertices i j f) (pathVertices i j g)),
          e ∈ G'.edgeSet},
      (∏ l : Fin (m + 1),
        G.moorePenroseSymmAdj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ))
      ∂(inhomogeneousRandomMeasure V p) ≤
      (C * d / (Fintype.card V : ℝ)) ^
          (walkEdgeFinset (concatWalk (pathVertices i j f) (pathVertices i j g))).card *
        ((Real.sqrt Kp) ^ (m + 2) * (c * d)⁻¹ ^ (m + 1)) := by
  have hKp_pos : 0 < Kp := zero_lt_one.trans_le hKp1
  let v := pathVertices i j f
  let w := concatWalk (pathVertices i j f) (pathVertices i j g)
  let U := walkVertexFinset w
  let B := walkEdgeFinset w
  have hV_eq : U = walkVertexFinset v ∪ walkVertexFinset (pathVertices i j g) :=
    walkVertexFinset_concatWalk_eq _ _ (by rw [pathVertices_last, pathVertices_last])
  have hE_eq : B = walkEdgeFinset v ∪ walkEdgeFinset (pathVertices i j g) :=
    walkEdgeFinset_concatWalk_eq _ _ (by rw [pathVertices_last, pathVertices_last])
  have hB_nd : B ⊆ nonDiagSym2Finset V := fun e he ↦ by
    rw [hE_eq] at he; refine mem_nonDiagSym2Finset_iff.mpr ?_
    rcases Finset.mem_union.mp he with he1 | he2
    · obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff _).mp he1
      have : v l.castSucc ≠ v l.succ := fun h ↦ by
        have hv := congrArg Fin.val (h1 h); simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
      simpa using this
    · obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff _).mp he2
      have : pathVertices i j g l.castSucc ≠ pathVertices i j g l.succ := fun h ↦ by
        have hv := congrArg Fin.val (h2 h); simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
      simpa using this
  have hB_in : ∀ e ∈ B, ∀ x ∈ e, x ∈ U := fun e he x hx ↦ by
    obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff w).mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact (mem_walkVertexFinset_iff _).mpr ⟨l.castSucc, rfl⟩
    · exact (mem_walkVertexFinset_iff _).mpr ⟨l.succ, rfl⟩
  have hwalk_le := integral_walk_prod_on_edgeEvent_le p (Nat.succ_pos m) v
    (hV_eq ▸ Finset.subset_union_left) (hE_eq ▸ Finset.subset_union_left) hB_nd hB_in
  have hedge_le : ∏ e ∈ B, (p e : ℝ) ≤ (C * d / (Fintype.card V : ℝ)) ^ B.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun e _ ↦ (p e).2.1) fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by simpa using mem_nonDiagSym2Finset_iff.mp (hB_nd he)
      simpa [expectedAdjMatrix_apply, hxy] using hA x y
  have hsqrt_pow : ∀ k : ℕ, Real.sqrt ((c * d)⁻¹ ^ k) = (Real.sqrt (c * d)⁻¹) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg (by positivity) k), ih]
  have hpois_le : ∏ u ∈ walkVertexFinset v,
      Real.sqrt (∫ k : ℕ, (((k : ℝ) + 1) ^ walkIncidence v u)⁻¹
        ∂(poissonMeasure (extExpectedDeg p U u).toNNReal)) ≤
      (Real.sqrt Kp) ^ (m + 2) * (c * d)⁻¹ ^ (m + 1) := by
    have hterm_p : ∀ u ∈ walkVertexFinset v,
        Real.sqrt (∫ k : ℕ, (((k : ℝ) + 1) ^ walkIncidence v u)⁻¹
          ∂(poissonMeasure (extExpectedDeg p U u).toNNReal)) ≤
        Real.sqrt Kp * (Real.sqrt ((c * d)⁻¹)) ^ walkIncidence v u := fun u hu ↦ by
      have hincM : walkIncidence v u ≤ 2 * (m + 1) :=
        sum_walkIncidence v ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
      have hdeg_u := hdeg U hU_card u ((hV_eq ▸ Finset.subset_union_left) hu)
      have hlam_pos : (0 : ℝ≥0) < (extExpectedDeg p U u).toNNReal :=
        Real.toNNReal_pos.mpr (lt_of_lt_of_le (mul_pos hc hd0) hdeg_u)
      have hp1 := hPois (walkIncidence v u) (walkIncidence_pos_of_mem (Nat.succ_pos m) v hu)
        hincM _ hlam_pos
      rw [Real.coe_toNNReal _ (extExpectedDeg_nonneg p U u)] at hp1
      have hp2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr (extExpectedDeg_nonneg p U u))
          (inv_anti₀ (mul_pos hc hd0) hdeg_u) (walkIncidence v u)) hKp_pos.le
      have hsq := Real.sqrt_le_sqrt (hp1.trans hp2)
      rwa [Real.sqrt_mul hKp_pos.le, hsqrt_pow] at hsq
    have hprod_p := Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) hterm_p
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
      sum_walkIncidence v, pow_mul, Real.sq_sqrt (inv_nonneg.mpr (mul_pos hc hd0).le)] at hprod_p
    have hcard_v : (walkVertexFinset v).card ≤ m + 2 := by
      dsimp [v]; rw [walkVertexFinset_def]; exact Finset.card_image_le.trans_eq (by simp)
    exact hprod_p.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hKp1) hcard_v)
      (by positivity))
  exact hwalk_le.trans (mul_le_mul hedge_le hpois_le
    (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by positivity))

private lemma overlap_pair_sum_le.{u} {m t : ℕ} (ht : t < m) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (p : Sym2 V → unitInterval) {d : ℝ},
      1 ≤ d → 0 < Fintype.card V →
      (∀ u v : V, expectedAdjMatrix p u v ≤ C * d / (Fintype.card V : ℝ)) →
      (∀ U : Finset V, U.card ≤ 2 * (m + 1) → ∀ u ∈ U, c * d ≤ extExpectedDeg p U u) →
      ∀ {i j : V}, i ≠ j →
        ∑ fg ∈ (Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f))) ×ˢ
            (Finset.univ.filter (fun g : Fin t → V ↦ Function.Injective (pathVertices i j g))),
          ∫ G in {G' : SimpleGraph V |
              ∀ e ∈ walkEdgeFinset (concatWalk (pathVertices i j fg.1) (pathVertices i j fg.2)),
                e ∈ G'.edgeSet},
            (∏ l : Fin (m + 1),
              G.moorePenroseSymmAdj (pathVertices i j fg.1 l.castSucc)
                (pathVertices i j fg.1 l.succ))
            ∂(inhomogeneousRandomMeasure V p) ≤
          K * (d ^ m / (Fintype.card V : ℝ) ^ 2) := by
  obtain ⟨Kp, hKp1, hPois⟩ := exists_uniform_poisson_const (2 * (m + 1))
  have hKp_pos : 0 < Kp := zero_lt_one.trans_le hKp1
  let Ac : ℝ := (max C 1) ^ (2 * m + 1) * (Real.sqrt Kp) ^ (m + 2) * c⁻¹ ^ (m + 1)
  let Pcard : ℝ := (Fintype.card (Fin ((m + 1) + (t + 1) + 1) → Fin ((m + 1) + (t + 1) + 1)) : ℝ)
  refine ⟨Pcard * Ac, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity), ?_⟩
  intro V _ _ p d hd hV hA hdeg i j hij
  classical
  let μ := inhomogeneousRandomMeasure V p
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := zero_lt_one.trans_le hn1
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  let n : ℝ := (Fintype.card V : ℝ)
  let Finj := Finset.univ.filter fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)
  let Ginj := Finset.univ.filter fun g : Fin t → V ↦ Function.Injective (pathVertices i j g)
  let wOf : (Fin m → V) × (Fin t → V) → Fin ((m + 1) + (t + 1) + 1) → V :=
    fun fg ↦ concatWalk (pathVertices i j fg.1) (pathVertices i j fg.2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun fg ↦ walkFirstOcc (wOf fg)) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hpat_le : ∀ pat : Fin ((m + 1) + (t + 1) + 1) → Fin ((m + 1) + (t + 1) + 1),
      ∑ fg ∈ (Finj ×ˢ Ginj).filter (fun fg ↦ walkFirstOcc (wOf fg) = pat),
        ∫ G in {G' : SimpleGraph V | ∀ e ∈ walkEdgeFinset (wOf fg), e ∈ G'.edgeSet},
          (∏ l : Fin (m + 1), G.moorePenroseSymmAdj (pathVertices i j fg.1 l.castSucc)
            (pathVertices i j fg.1 l.succ)) ∂μ ≤ Ac * (d ^ m / n ^ 2) := by
    intro pat
    let fib := (Finj ×ˢ Ginj).filter (fun fg ↦ walkFirstOcc (wOf fg) = pat)
    change ∑ fg ∈ fib, _ ≤ _
    by_cases hfib : fib.Nonempty
    · obtain ⟨fg₀, hfg₀⟩ := hfib
      have hpat₀ : walkFirstOcc (wOf fg₀) = pat := (Finset.mem_filter.mp hfg₀).2
      have hfg₀_mem := Finset.mem_product.mp (Finset.mem_filter.mp hfg₀).1
      have h1₀ := (Finset.mem_filter.mp hfg₀_mem.1).2
      have h2₀ := (Finset.mem_filter.mp hfg₀_mem.2).2
      let u_cnt := (walkVertexFinset pat).card
      let b_cnt := (walkEdgeFinset pat).card
      have hu_eq₀ : (walkVertexFinset (wOf fg₀)).card = u_cnt := by
        rw [card_walkVertexFinset_eq_card_walkFirstOcc, hpat₀]
      have hb_eq₀ : (walkEdgeFinset (wOf fg₀)).card = b_cnt := by
        rw [card_walkEdgeFinset_eq_card_walkFirstOcc, hpat₀]
      have hV_eq₀ := walkVertexFinset_concatWalk_eq (pathVertices i j fg₀.1)
        (pathVertices i j fg₀.2)
        (by rw [pathVertices_last, pathVertices_last])
      have hE_eq₀ := walkEdgeFinset_concatWalk_eq (pathVertices i j fg₀.1) (pathVertices i j fg₀.2)
        (by rw [pathVertices_last, pathVertices_last])
      have hu_le_b : u_cnt ≤ b_cnt := by
        rw [← hu_eq₀, ← hb_eq₀]; dsimp [wOf]; rw [hV_eq₀, hE_eq₀]
        exact card_walkVertexFinset_le_card_walkEdgeFinset_of_ne_simple_paths hij fg₀.1 fg₀.2
          h1₀ h2₀ (fun h ↦ by have : m = t := congrArg Sigma.fst h; omega)
      have hb_le : b_cnt ≤ 2 * m + 1 := by
        rw [← hb_eq₀]; dsimp [wOf]; rw [hE_eq₀]
        have hc := Finset.card_union_le (walkEdgeFinset (pathVertices i j fg₀.1))
          (walkEdgeFinset (pathVertices i j fg₀.2))
        rw [card_walkEdgeFinset_of_injective h1₀, card_walkEdgeFinset_of_injective h2₀] at hc; omega
      have hu_ge2 : 2 ≤ u_cnt := by
        rw [← hu_eq₀, ← Finset.card_pair hij]
        refine Finset.card_le_card fun x hx ↦ ?_
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (mem_walkVertexFinset_iff _).mpr ⟨0, by simp [wOf, concatWalk, pathVertices_zero]⟩
        · rw [Finset.mem_singleton.mp hx']
          refine (mem_walkVertexFinset_iff _).mpr ⟨⟨m + 1, by omega⟩, ?_⟩
          simp only [wOf, concatWalk, le_rfl, ↓reduceDIte]
          exact pathVertices_last i j fg₀.1
      have hfib_card : fib.card ≤ Fintype.card V ^ (u_cnt - 2) := by
        have hsub : fib.image wOf ⊆ Finset.univ.filter
            (fun w : Fin ((m + 1) + (t + 1) + 1) → V ↦
              walkFirstOcc w = pat ∧ w 0 = i ∧ w ⟨m + 1, by omega⟩ = j) := fun w hw ↦ by
          obtain ⟨fg, hfg, rfl⟩ := Finset.mem_image.mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hfg).2,
            by simp [wOf, concatWalk, pathVertices_zero], ?_⟩
          simp only [wOf, concatWalk, le_rfl, ↓reduceDIte]
          exact pathVertices_last i j fg.1
        calc
          fib.card = (fib.image wOf).card :=
            (Finset.card_image_of_injective _ (concatWalk_pair_injective i j m t)).symm
          _ ≤ _ := Finset.card_le_card hsub
          _ ≤ Fintype.card V ^ (u_cnt - 2) :=
            card_fiber_walkFirstOcc_fix_two_le pat (q := ⟨m + 1, by omega⟩) hij
      have hterm_le : ∀ fg ∈ fib,
          ∫ G in {G' : SimpleGraph V | ∀ e ∈ walkEdgeFinset (wOf fg), e ∈ G'.edgeSet},
            (∏ l : Fin (m + 1), G.moorePenroseSymmAdj (pathVertices i j fg.1 l.castSucc)
              (pathVertices i j fg.1 l.succ)) ∂μ ≤
            (C * d / n) ^ b_cnt * ((Real.sqrt Kp) ^ (m + 2) * (c * d)⁻¹ ^ (m + 1)) :=
              fun fg hfg ↦ by
        have hfg_pat := (Finset.mem_filter.mp hfg).2
        have hfg_mem := Finset.mem_product.mp (Finset.mem_filter.mp hfg).1
        have hU_card : (walkVertexFinset (wOf fg)).card ≤ 2 * (m + 1) := by
          have : (walkVertexFinset (wOf fg)).card = u_cnt := by
            rw [card_walkVertexFinset_eq_card_walkFirstOcc, hfg_pat]
          omega
        have hB_card : (walkEdgeFinset (wOf fg)).card = b_cnt := by
          rw [card_walkEdgeFinset_eq_card_walkFirstOcc, hfg_pat]
        simpa [n, wOf, hB_card] using integral_overlap_pair_le p hC hc hd0 hKp1 hPois hA hdeg
          (Finset.mem_filter.mp hfg_mem.1).2 (Finset.mem_filter.mp hfg_mem.2).2 hU_card
      have hfibR : (fib.card : ℝ) ≤ n ^ (u_cnt - 2) := by dsimp [n]; exact_mod_cast hfib_card
      have hC_le : C ^ b_cnt ≤ (max C 1) ^ (2 * m + 1) :=
        (pow_le_pow_left₀ hC.le (le_max_left C 1) b_cnt).trans
          (pow_le_pow_right₀ (le_max_right C 1) hb_le)
      have hn_le : n ^ (u_cnt - 2) / n ^ b_cnt ≤ 1 / n ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hn0 b_cnt) (pow_pos hn0 2), one_mul, ← pow_add]
        exact pow_le_pow_right₀ hn1 (by omega)
      have hpow_d : d ^ (2 * m + 1) * d⁻¹ ^ (m + 1) = d ^ m := by
        rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hd0.ne', one_pow, mul_one]
      calc
        ∑ fg ∈ fib, _ ≤ (fib.card : ℝ) *
            ((C * d / n) ^ b_cnt * ((Real.sqrt Kp) ^ (m + 2) * (c * d)⁻¹ ^ (m + 1))) :=
          (Finset.sum_le_sum hterm_le).trans_eq (by simp)
        _ ≤ n ^ (u_cnt - 2) *
              ((C * d / n) ^ b_cnt * ((Real.sqrt Kp) ^ (m + 2) * (c * d)⁻¹ ^ (m + 1))) :=
            mul_le_mul_of_nonneg_right hfibR (by positivity)
        _ = (C ^ b_cnt * (Real.sqrt Kp) ^ (m + 2) * c⁻¹ ^ (m + 1)) *
              (d ^ b_cnt * d⁻¹ ^ (m + 1)) * (n ^ (u_cnt - 2) / n ^ b_cnt) := by
            rw [mul_div_assoc, mul_pow, div_pow, mul_inv, mul_pow]; ring
        _ ≤ Ac * (d ^ (2 * m + 1) * d⁻¹ ^ (m + 1)) * (1 / n ^ 2) := by
            refine mul_le_mul (mul_le_mul ?_
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd hb_le) (by positivity))
              (by positivity) (by positivity)) hn_le (by positivity) (by positivity)
            dsimp [Ac]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_le (by positivity)) (by positivity)
        _ = Ac * (d ^ m / n ^ 2) := by rw [hpow_d]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hfib, Finset.sum_empty]; positivity
  exact (Finset.sum_le_sum fun pat _ ↦ hpat_le pat).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [Pcard]; ring)

private lemma exists_overlap_error_le.{u} (m : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (p : Sym2 V → unitInterval) {d : ℝ},
      1 ≤ d → 0 < Fintype.card V →
      (∀ u v : V, expectedAdjMatrix p u v ≤ C * d / (Fintype.card V : ℝ)) →
      (∀ U : Finset V, U.card ≤ 2 * (m + 1) → ∀ u ∈ U, c * d ≤ extExpectedDeg p U u) →
      ∀ {i j : V}, i ≠ j →
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
          ∫ G in pathEdgeEvent (i := i) (j := j) f \
              {G : SimpleGraph V | G.edist i j = ((m + 1 : ℕ) : ℕ∞)},
            (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
              ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
            ∂(inhomogeneousRandomMeasure V p) ≤
          K * (d ^ m / (Fintype.card V : ℝ) ^ 2) := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨1, zero_lt_one, fun {V} _ _ p d hd hV _ _ i j hij ↦ ?_⟩
    have hzero : ∀ f : Fin 0 → V,
        pathEdgeEvent (i := i) (j := j) f \
            {G : SimpleGraph V | G.edist i j = ((0 + 1 : ℕ) : ℕ∞)} = ∅ := fun f ↦ by
      ext G; simp only [Set.mem_sdiff, pathEdgeEvent_def, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false,
        iff_false, not_and, not_not]
      intro hadj
      have h1 : G.Adj i j := by
        have h0 := hadj 0
        rw [show (0 : Fin 1).castSucc = 0 from rfl, pathVertices_zero,
          show (0 : Fin 1).succ = Fin.last 1 from rfl, pathVertices_last] at h0
        exact h0
      have hpos : (0 : ℕ∞) < G.edist i j :=
        pos_iff_ne_zero.mpr fun h0 ↦ hij (SimpleGraph.edist_eq_zero_iff.mp h0)
      exact le_antisymm (G.edist_le_one_iff_adj_or_eq.mpr (Or.inl h1)) (Order.succ_le_of_lt hpos)
    rw [Finset.sum_eq_zero fun f _ ↦ by rw [hzero f, setIntegral_empty]]; positivity
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    choose Kt hKt_pos hKt using fun t : Fin m ↦ overlap_pair_sum_le.{u} t.isLt hC hc
    refine ⟨∑ t : Fin m, Kt t, Finset.sum_pos (fun t _ ↦ hKt_pos t) ⟨⟨0, hm⟩, Finset.mem_univ _⟩,
      ?_⟩
    intro V _ _ p d hd hV hA hdeg i j hij
    classical
    let μ := inhomogeneousRandomMeasure V p
    let S : Set (SimpleGraph V) := {G : SimpleGraph V | G.edist i j = ((m + 1 : ℕ) : ℕ∞)}
    let Finj := Finset.univ.filter fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)
    let w : (Fin m → V) → SimpleGraph V → ℝ := fun f G ↦
      (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
        ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
    let rhsF : (t : Fin m) → (Fin m → V) → (Fin t.1 → V) → SimpleGraph V → ℝ := fun t f g ↦
      {G' : SimpleGraph V |
        ∀ e ∈ walkEdgeFinset (concatWalk (pathVertices i j f) (pathVertices i j g)),
          e ∈ G'.edgeSet}.indicator
        (fun G' ↦ ∏ l : Fin (m + 1),
          G'.moorePenroseSymmAdj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ))
    have hpoint : ∀ G : SimpleGraph V,
        ∑ f ∈ Finj, (pathEdgeEvent (i := i) (j := j) f \ S).indicator (w f) G ≤
          ∑ t : Fin m, ∑ fg ∈ Finj ×ˢ (Finset.univ.filter
              (fun g : Fin t.1 → V ↦ Function.Injective (pathVertices i j g))),
            rhsF t fg.1 fg.2 G := by
      intro G
      have hnn : ∀ t f g, 0 ≤ rhsF t f g G := fun t f g ↦
        Set.indicator_nonneg
          (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ moorePenroseSymmAdj_nonneg _ _ _) G
      by_cases hle : G.edist i j ≤ (m : ℕ∞)
      · have hmem : G ∈ ⋃ x ∈ simplePathFinset i j m, pathEdgeEvent (i := i) (j := j) x.2 := by
          rwa [← edist_le_eq_iUnion_pathEdgeEvent hij m]
        rcases Set.mem_iUnion₂.mp hmem with ⟨⟨t₀, g₀⟩, hx_mem, hg₀⟩
        have hx := (mem_simplePathFinset_iff i j m ⟨t₀, g₀⟩).mp hx_mem
        let t₁ : Fin m := ⟨t₀, hx.1⟩
        have hg₀_mem : g₀ ∈ Finset.univ.filter
            (fun g : Fin t₁.1 → V ↦ Function.Injective (pathVertices i j g)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, hx.2⟩
        refine le_trans ?_ (Finset.single_le_sum
          (fun t _ ↦ Finset.sum_nonneg fun fg _ ↦ hnn t fg.1 fg.2) (Finset.mem_univ t₁))
        rw [Finset.sum_product]
        refine Finset.sum_le_sum fun f _ ↦
          le_trans ?_ (Finset.single_le_sum (fun g _ ↦ hnn t₁ f g) hg₀_mem)
        by_cases hEf : G ∈ pathEdgeEvent (i := i) (j := j) f \ S
        · rw [Set.indicator_of_mem hEf]
          have hadjf : ∀ l : Fin (m + 1),
              G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
            have h1 := hEf.1; rwa [pathEdgeEvent_def] at h1
          have hadjg : ∀ l : Fin (t₁.1 + 1),
              G.Adj (pathVertices i j g₀ l.castSucc) (pathVertices i j g₀ l.succ) := by
            rwa [pathEdgeEvent_def] at hg₀
          have hall : G ∈ {G' : SimpleGraph V |
              ∀ e ∈ walkEdgeFinset (concatWalk (pathVertices i j f) (pathVertices i j g₀)),
                e ∈ G'.edgeSet} := fun e he ↦ by
            rw [walkEdgeFinset_concatWalk_eq _ _ (by rw [pathVertices_last, pathVertices_last])]
              at he
            rcases Finset.mem_union.mp he with he1 | he2
            · obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff _).mp he1
              exact (SimpleGraph.mem_edgeSet (G := G)).mpr (hadjf l)
            · obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff _).mp he2
              exact (SimpleGraph.mem_edgeSet (G := G)).mpr (hadjg l)
          dsimp only [rhsF]
          rw [Set.indicator_of_mem hall, prod_moorePenroseSymmAdj_pathVertices G f hadjf]
          have hdeg_eq : ∀ u : V, (G.degree u : ℝ) = ((G.neighborSet u).ncard : ℝ) := fun u ↦ by
            rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
          simp only [w, hdeg_eq]; exact le_rfl
        · rw [Set.indicator_of_notMem hEf]; exact hnn t₁ f g₀
      · have hzero : ∑ f ∈ Finj, (pathEdgeEvent (i := i) (j := j) f \ S).indicator (w f) G = 0 :=
          Finset.sum_eq_zero fun f hf ↦ Set.indicator_of_notMem (by
            rintro ⟨hEf, hnotS⟩
            have hle1 : G.edist i j ≤ ((m + 1 : ℕ) : ℕ∞) := by
              rw [show G.edist i j ≤ ((m + 1 : ℕ) : ℕ∞) ↔
                G ∈ {G' : SimpleGraph V | G'.edist i j ≤ ((m + 1 : ℕ) : ℕ∞)} from Iff.rfl,
                edist_le_eq_iUnion_pathEdgeEvent hij (m + 1)]
              exact Set.mem_iUnion₂.mpr ⟨⟨m, f⟩,
                (mem_simplePathFinset_iff i j (m + 1) ⟨m, f⟩).mpr
                  ⟨Nat.lt_succ_self m, (Finset.mem_filter.mp hf).2⟩, hEf⟩
            have hlt := lt_of_le_of_ne hle1 hnotS
            have hnt := ne_top_of_lt hlt
            rw [← ENat.natCast_toNat hnt] at hlt hle
            exact hle (Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.cast_lt.mp hlt)))) _
        rw [hzero]
        exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun fg _ ↦ hnn t fg.1 fg.2
    have hmono := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpoint
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
      integral_finsetSum _ fun _ _ ↦ Integrable.of_finite] at hmono
    simp_rw [integral_indicator (Set.toFinite _).measurableSet] at hmono
    refine hmono.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simp_rw [rhsF, integral_indicator (Set.toFinite _).measurableSet]
    exact hKt t p hd hV hA hdeg hij

end OverlapError

/-! ### 4. Geodesic-Boundary Lower Bound on Sparse Ensembles -/

section BoundaryLowerBound

private lemma setIntegral_edist_eq_sub_overlap {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (i j : V) (m : ℕ) :
    ∫ G in {G : SimpleGraph V | G.edist i j = ((m + 1 : ℕ) : ℕ∞)},
        (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂(inhomogeneousRandomMeasure V p) =
      (∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
        ∫ G in pathEdgeEvent (i := i) (j := j) f,
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
          ∂(inhomogeneousRandomMeasure V p)) -
      (∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
        ∫ G in pathEdgeEvent (i := i) (j := j) f \
            {G : SimpleGraph V | G.edist i j = ((m + 1 : ℕ) : ℕ∞)},
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
          ∂(inhomogeneousRandomMeasure V p)) := by
  classical
  let μ := inhomogeneousRandomMeasure V p
  let S : Set (SimpleGraph V) := {G : SimpleGraph V | G.edist i j = ((m + 1 : ℕ) : ℕ∞)}
  let Finj := Finset.univ.filter fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)
  let w : (Fin m → V) → SimpleGraph V → ℝ := fun f G ↦
    (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
      ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
  have hpt : ∀ G : SimpleGraph V,
      S.indicator (fun G' ↦ (G'.moorePenroseSymmAdj ^ (m + 1)) i j) G =
        ∑ f ∈ Finj, ((pathEdgeEvent (i := i) (j := j) f).indicator (w f) G -
          (pathEdgeEvent (i := i) (j := j) f \ S).indicator (w f) G) := by
    intro G
    by_cases hG : G ∈ S
    · rw [Set.indicator_of_mem hG, pow_moorePenroseSymmAdj_eq_sum_inv_degree_of_edist_eq G hG,
        Finset.mul_sum]
      have hdeg : ∀ u : V, (G.degree u : ℝ) = ((G.neighborSet u).ncard : ℝ) := fun u ↦ by
        rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hnotdiff : G ∉ pathEdgeEvent (i := i) (j := j) f \ S := fun h ↦ h.2 hG
      rw [Set.indicator_of_notMem hnotdiff, sub_zero, hdeg i, hdeg j]
      simp_rw [hdeg]
      by_cases hf : G ∈ pathEdgeEvent (i := i) (j := j) f
      · have hf' : ∀ l : Fin (m + 1),
            G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
          rwa [pathEdgeEvent_def] at hf
        rw [Set.indicator_of_mem hf, Finset.prod_eq_one fun l _ ↦ by simp [hf' l], one_mul]
      · have hex : ∃ l : Fin (m + 1),
            ¬ G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
          by_contra hall; push Not at hall; exact hf (by rw [pathEdgeEvent_def]; exact hall)
        obtain ⟨l, hl⟩ := hex
        rw [Set.indicator_of_notMem hf,
          Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl]), zero_mul, mul_zero]
    · rw [Set.indicator_of_notMem hG]
      symm
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      by_cases hf : G ∈ pathEdgeEvent (i := i) (j := j) f
      · have hmemdiff : G ∈ pathEdgeEvent (i := i) (j := j) f \ S := ⟨hf, hG⟩
        rw [Set.indicator_of_mem hf, Set.indicator_of_mem hmemdiff, sub_self]
      · have hnotdiff : G ∉ pathEdgeEvent (i := i) (j := j) f \ S := fun h ↦ hf h.1
        rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem hnotdiff, sub_self]
  rw [← integral_indicator (Set.toFinite S).measurableSet]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hsub : ∀ f ∈ Finj, ∫ G, ((pathEdgeEvent (i := i) (j := j) f).indicator (w f) G -
        (pathEdgeEvent (i := i) (j := j) f \ S).indicator (w f) G) ∂μ =
      (∫ G in pathEdgeEvent (i := i) (j := j) f, w f G ∂μ) -
        (∫ G in pathEdgeEvent (i := i) (j := j) f \ S, w f G ∂μ) := fun f _ ↦ by
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_indicator (Set.toFinite _).measurableSet,
      integral_indicator (Set.toFinite _).measurableSet]
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]

private lemma sum_injective_path_ge {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} {m : ℕ} {c₁ d : ℝ} (hc₁ : 0 < c₁) (hd0 : 0 < d)
    (hdeg : ∀ u : V, c₁ * d ≤ expectedDegreeVec p u) :
    (1 - (((m + 1 : ℕ) : ℝ) ^ 2 / c₁) * d⁻¹) *
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
          ∏ l : Fin (m + 1),
            expectedSymmNormAdjMatrix p (pathVertices i j f l.castSucc)
              (pathVertices i j f l.succ) ≤
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
        ∫ G in pathEdgeEvent (i := i) (j := j) f,
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
          ∂(inhomogeneousRandomMeasure V p) := by
  let x : ℝ := ((m + 1 : ℕ) : ℝ) / (c₁ * d)
  have hdeg_ratio : ∀ u : V, (1 + x)⁻¹ * (expectedDegreeVec p u)⁻¹ ≤
      (expectedDegreeVec p u + ((m + 1 : ℕ) : ℝ))⁻¹ := fun u ↦ by
    have hdu := hdeg u
    have hdu_pos : 0 < expectedDegreeVec p u := lt_of_lt_of_le (mul_pos hc₁ hd0) hdu
    have hmul : ((m + 1 : ℕ) : ℝ) ≤ x * expectedDegreeVec p u := by
      dsimp [x]; rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc₁ hd0)]
      exact mul_le_mul_of_nonneg_left hdu (Nat.cast_nonneg _)
    rw [← mul_inv]; exact inv_anti₀ (by positivity) (by linarith)
  have hdeg_sqrt_ratio : ∀ u : V,
      (Real.sqrt (1 + x))⁻¹ * (Real.sqrt (expectedDegreeVec p u))⁻¹ ≤
        (Real.sqrt (expectedDegreeVec p u + ((m + 1 : ℕ) : ℝ)))⁻¹ := fun u ↦ by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by rw [mul_inv]; exact hdeg_ratio u)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f hf ↦ ?_
  have hinj := (Finset.mem_filter.mp hf).2
  have hterm_nn : 0 ≤ ∏ l : Fin (m + 1),
      expectedSymmNormAdjMatrix p (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) :=
    Finset.prod_nonneg fun l _ ↦ by
      rw [expectedSymmNormAdjMatrix_apply]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (expectedAdjMatrix_nonneg _ _ _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hbern : 1 - (((m + 1 : ℕ) : ℝ) ^ 2 / c₁) * d⁻¹ ≤ ((1 + x)⁻¹) ^ (m + 1) := by
    rw [show (((m + 1 : ℕ) : ℝ) ^ 2 / c₁) * d⁻¹ = ((m + 1 : ℕ) : ℝ) * x by dsimp [x]; ring]
    exact one_sub_mul_le_inv_one_add_pow (m + 1) (by positivity)
  have hend : (1 + x)⁻¹ * ((Real.sqrt (expectedDegreeVec p i))⁻¹ *
        (Real.sqrt (expectedDegreeVec p j))⁻¹) ≤
      (Real.sqrt (expectedDegreeVec p i + (m + 1 : ℕ)))⁻¹ *
        (Real.sqrt (expectedDegreeVec p j + (m + 1 : ℕ)))⁻¹ := by
    have hsq : (Real.sqrt (1 + x))⁻¹ * (Real.sqrt (1 + x))⁻¹ = (1 + x)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    refine le_trans (le_of_eq (by rw [← hsq]; ring))
      (mul_le_mul (hdeg_sqrt_ratio i) (hdeg_sqrt_ratio j) (by positivity) (by positivity))
  have hmid : ((1 + x)⁻¹) ^ m * ∏ s : Fin m, (expectedDegreeVec p (f s))⁻¹ ≤
      ∏ s : Fin m, (expectedDegreeVec p (f s) + (m + 1 : ℕ))⁻¹ := by
    have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin m)))
      (fun s _ ↦ mul_nonneg (by positivity) (inv_nonneg.mpr (expectedDegreeVec_nonneg _ _)))
      (fun s _ ↦ hdeg_ratio (f s))
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have hpep_nn : 0 ≤ pathExpectedEdgeProd p (i := i) (j := j) f := by
    rw [pathExpectedEdgeProd_def]
    exact Finset.prod_nonneg fun _ _ ↦ expectedAdjMatrix_nonneg _ _ _
  have hfactor : ((1 + x)⁻¹) ^ (m + 1) *
        (∏ l : Fin (m + 1), expectedSymmNormAdjMatrix p (pathVertices i j f l.castSucc)
          (pathVertices i j f l.succ)) ≤
      pathExpectedEdgeProd p (i := i) (j := j) f *
        ((Real.sqrt (expectedDegreeVec p i + (m + 1 : ℕ)))⁻¹ *
          (Real.sqrt (expectedDegreeVec p j + (m + 1 : ℕ)))⁻¹) *
        ∏ s : Fin m, (expectedDegreeVec p (f s) + (m + 1 : ℕ))⁻¹ := by
    rw [prod_expectedSymmNormAdjMatrix_pathVertices p f]
    calc
      ((1 + x)⁻¹) ^ (m + 1) * _ = pathExpectedEdgeProd p (i := i) (j := j) f *
          ((1 + x)⁻¹ * ((Real.sqrt (expectedDegreeVec p i))⁻¹ *
            (Real.sqrt (expectedDegreeVec p j))⁻¹)) *
          (((1 + x)⁻¹) ^ m * ∏ s : Fin m, (expectedDegreeVec p (f s))⁻¹) := by
        rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hend hpep_nn) hmid
        (mul_nonneg (by positivity)
          (Finset.prod_nonneg fun s _ ↦ inv_nonneg.mpr (expectedDegreeVec_nonneg _ _)))
        (by positivity)
  exact (mul_le_mul_of_nonneg_right hbern hterm_nn).trans
    (hfactor.trans (integral_path_inv_deg_ge p hinj))

private lemma sum_noninj_path_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} (hij : i ≠ j) {m : ℕ} {C c₁ d : ℝ}
    (hC : 0 < C) (hc₁ : 0 < c₁) (hd1 : 1 ≤ d) (hV : 0 < Fintype.card V)
    (hA : ∀ u v : V, expectedAdjMatrix p u v ≤ C * d / (Fintype.card V : ℝ))
    (hdeg : ∀ u : V, c₁ * d ≤ expectedDegreeVec p u) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ ¬ Function.Injective (pathVertices i j f)),
        ∏ l : Fin (m + 1),
          expectedSymmNormAdjMatrix p (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) ≤
      (((m + 2 : ℕ) : ℝ) ^ 2 * (C / c₁) ^ (m + 1)) * (d ^ m / (Fintype.card V : ℝ) ^ 2) := by
  let nR : ℝ := (Fintype.card V : ℝ)
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have hn0 : 0 < nR := Nat.cast_pos.mpr hV
  by_cases hm0 : m = 0
  · subst hm0
    have hempty : Finset.univ.filter
        (fun f : Fin 0 → V ↦ ¬ Function.Injective (pathVertices i j f)) = ∅ := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_not]
      intro a b hab
      have h0 : pathVertices i j f 0 = i := pathVertices_zero i j f
      have h1 : pathVertices i j f 1 = j := pathVertices_last i j f
      rcases (by omega : a.val = 0 ∨ a.val = 1) with ha | ha <;>
        rcases (by omega : b.val = 0 ∨ b.val = 1) with hb | hb
      · exact Fin.ext (ha.trans hb.symm)
      · rw [show a = 0 from Fin.ext ha, show b = 1 from Fin.ext hb, h0, h1] at hab
        exact (hij hab).elim
      · rw [show a = 1 from Fin.ext ha, show b = 0 from Fin.ext hb, h0, h1] at hab
        exact (hij hab.symm).elim
      · exact Fin.ext (ha.trans hb.symm)
    rw [hempty, Finset.sum_empty]; positivity
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hentry_le : ∀ u v : V, expectedSymmNormAdjMatrix p u v ≤ (C / c₁) / nR := fun u v ↦ by
      rw [expectedSymmNormAdjMatrix_apply]
      have hdu := inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc₁ hd0)) (Real.sqrt_le_sqrt (hdeg u))
      have hdv := inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc₁ hd0)) (Real.sqrt_le_sqrt (hdeg v))
      have h1 := mul_le_mul (mul_le_mul hdu (hA u v) (expectedAdjMatrix_nonneg _ _ _)
        (by positivity)) hdv (by positivity) (by positivity)
      refine h1.trans_eq ?_
      have hsq : (Real.sqrt (c₁ * d))⁻¹ * (Real.sqrt (c₁ * d))⁻¹ = (c₁ * d)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (mul_pos hc₁ hd0).le]
      calc
        (Real.sqrt (c₁ * d))⁻¹ * (C * d / nR) * (Real.sqrt (c₁ * d))⁻¹
            = ((Real.sqrt (c₁ * d))⁻¹ * (Real.sqrt (c₁ * d))⁻¹) * (C * d / nR) := by ring
        _ = (c₁ * d)⁻¹ * (C * d / nR) := by rw [hsq]
        _ = (C / c₁) / nR := by field_simp [hc₁.ne', hd0.ne', hn0.ne']
    have hterm_le : ∀ f : Fin m → V,
        (∏ l : Fin (m + 1), expectedSymmNormAdjMatrix p (pathVertices i j f l.castSucc)
          (pathVertices i j f l.succ)) ≤ ((C / c₁) / nR) ^ (m + 1) := fun f ↦ by
      have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin (m + 1))))
        (fun l _ ↦ by
          rw [expectedSymmNormAdjMatrix_apply]
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
            (expectedAdjMatrix_nonneg _ _ _)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
        (fun l _ ↦ hentry_le (pathVertices i j f l.castSucc) (pathVertices i j f l.succ))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
      exact hprod
    have hcardR : ((Finset.univ.filter
        (fun f : Fin m → V ↦ ¬ Function.Injective (pathVertices i j f))).card : ℝ) ≤
        ((m + 2 : ℕ) : ℝ) ^ 2 * nR ^ (m - 1) := by
      dsimp [nR]; exact_mod_cast card_noninj_pathVertices_le hij
    calc
      ∑ f ∈ Finset.univ.filter
          (fun f : Fin m → V ↦ ¬ Function.Injective (pathVertices i j f)), _
          ≤ ((Finset.univ.filter
              (fun f : Fin m → V ↦ ¬ Function.Injective (pathVertices i j f))).card : ℝ) *
              ((C / c₁) / nR) ^ (m + 1) :=
            (Finset.sum_le_sum fun f _ ↦ hterm_le f).trans_eq (by simp)
      _ ≤ (((m + 2 : ℕ) : ℝ) ^ 2 * nR ^ (m - 1)) * ((C / c₁) / nR) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (((m + 2 : ℕ) : ℝ) ^ 2 * (C / c₁) ^ (m + 1)) * (1 / nR ^ 2) := by
          rw [div_pow, show nR ^ (m + 1) = nR ^ (m - 1) * nR ^ 2 by rw [← pow_add]; congr 1; omega]
          field_simp [hn0.ne']
      _ ≤ (((m + 2 : ℕ) : ℝ) ^ 2 * (C / c₁) ^ (m + 1)) * (d ^ m / nR ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (one_le_pow₀ hd1) (sq_nonneg nR))
            (by positivity)

/-- Matching geodesic-boundary lower bound on sparse inhomogeneous random graph ensembles:
for `1 ≤ r`, there exists `K > 0` such that eventually, whenever `1 ≤ expectedMeanDegree (p n)`
and `i ≠ j`, the restricted expectation
`∫ G in {G | G.edist i j = r}, (G.moorePenroseSymmAdj ^ r) i j ∂μ` is at least
`(1 - K * ⟨d⟩⁻¹) * (expectedSymmNormAdjMatrix (p n) ^ r) i j - K * (⟨d⟩ ^ (r - 1) / n ^ 2)`. -/
theorem setIntegral_pow_moorePenroseSymmAdj_boundary_ge {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {r : ℕ} (hr : 1 ≤ r)
    (hsp : IsSparseEnsemble V p) :
    ∃ K > (0 : ℝ),
      ∀ᶠ n in atTop, 1 ≤ expectedMeanDegree (p n) →
        ∀ i j : V n, i ≠ j →
          (1 - K * (expectedMeanDegree (p n))⁻¹) * (expectedSymmNormAdjMatrix (p n) ^ r) i j -
            K * ((expectedMeanDegree (p n)) ^ (r - 1) / (Fintype.card (V n) : ℝ) ^ 2) ≤
          ∫ G in {G : SimpleGraph (V n) | G.edist i j = (r : ℕ∞)},
              (G.moorePenroseSymmAdj ^ r) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  rcases (isSparseEnsemble_def V p).mp hsp with
    ⟨hcard, _, _, ⟨C, hC, hA_le⟩, ⟨c₁, _, hc₁, _, hdeg_cmp⟩, _⟩
  obtain ⟨K_ov, _, hOv⟩ := exists_overlap_error_le m hC (half_pos hc₁)
  let K_deg : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 / c₁
  let K_tail : ℝ := ((m + 2 : ℕ) : ℝ) ^ 2 * (C / c₁) ^ (m + 1)
  let K : ℝ := max K_deg (K_ov + K_tail)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  have hcard_pos : ∀ᶠ n in atTop, 0 < Fintype.card (V n) :=
    (hcard.eventually_gt_atTop 0).mono fun n hn ↦
      Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
  have hcard_large : ∀ᶠ n in atTop,
      (2 * (m + 1) : ℝ) * C / (c₁ / 2) ≤ (Fintype.card (V n) : ℝ) := hcard.eventually_ge_atTop _
  filter_upwards [hcard_pos, hcard_large, hA_le, hdeg_cmp] with
    n hn_pos hn_large hnA hncmp hd1 i j hij
  let d : ℝ := expectedMeanDegree (p n)
  let nR : ℝ := (Fintype.card (V n) : ℝ)
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have hn0 : 0 < nR := Nat.cast_pos.mpr hn_pos
  have hdecomp := setIntegral_edist_eq_sub_overlap (p n) i j m
  have hsum_inj := sum_injective_path_ge (p n) (i := i) (j := j) (m := m) hc₁ hd0
    (fun u ↦ (hncmp u).1)
  have hnoninj_le := sum_noninj_path_le (p n) hij (m := m) hC hc₁ hd1 hn_pos hnA
    (fun u ↦ (hncmp u).1)
  have hext_deg : ∀ U : Finset (V n), U.card ≤ 2 * (m + 1) →
      ∀ u ∈ U, (c₁ / 2) * d ≤ extExpectedDeg (p n) U u := fun U hU u hu ↦ by
    have hadd := extExpectedDeg_add_sum_eq_expectedDegreeVec (p n) hu
    have h1 : ∑ x ∈ U, expectedAdjMatrix (p n) u x ≤ (U.card : ℝ) * (C * d / nR) :=
      (Finset.sum_le_sum fun x _ ↦ hnA u x).trans_eq (by dsimp [d, nR]; simp)
    have hU_R : (U.card : ℝ) ≤ (2 * (m + 1) : ℝ) := by exact_mod_cast hU
    have hdiv : (2 * (m + 1) : ℝ) * C / nR ≤ c₁ / 2 := by
      rw [div_le_iff₀ hn0]
      have hmul := (div_le_iff₀ (half_pos hc₁)).mp hn_large
      linarith only [hmul]
    have h2 : (2 * (m + 1) : ℝ) * (C * d / nR) ≤ (c₁ / 2) * d := by
      rw [show (2 * (m + 1) : ℝ) * (C * d / nR) = ((2 * (m + 1) : ℝ) * C / nR) * d by ring]
      exact mul_le_mul_of_nonneg_right hdiv hd0.le
    have hsum_U := h1.trans ((mul_le_mul_of_nonneg_right hU_R (by positivity)).trans h2)
    have hdu := (hncmp u).1
    linarith only [hadd, hsum_U, hdu]
  have hoverlap := hOv (p n) hd1 hn_pos hnA hext_deg hij
  let Finj := Finset.univ.filter fun f : Fin m → V n ↦ Function.Injective (pathVertices i j f)
  let Fnoninj := Finset.univ.filter fun f : Fin m → V n ↦ ¬ Function.Injective (pathVertices i j f)
  let term : (Fin m → V n) → ℝ := fun f ↦
    ∏ l : Fin (m + 1),
      expectedSymmNormAdjMatrix (p n) (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)
  have hterm_nn : ∀ f, 0 ≤ term f := fun f ↦ Finset.prod_nonneg fun l _ ↦ by
    rw [expectedSymmNormAdjMatrix_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (expectedAdjMatrix_nonneg _ _ _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hpow_split : (expectedSymmNormAdjMatrix (p n) ^ (m + 1)) i j =
      (∑ f ∈ Finj, term f) + ∑ f ∈ Fnoninj, term f := by
    rw [pow_succ_eq_sum_pathVertices]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f : Fin m → V n ↦ Function.Injective (pathVertices i j f)) term).symm
  have hnoninj_nn : 0 ≤ ∑ f ∈ Fnoninj, term f := Finset.sum_nonneg fun f _ ↦ hterm_nn f
  have hpow_nn : 0 ≤ (expectedSymmNormAdjMatrix (p n) ^ (m + 1)) i j := by
    rw [hpow_split]; exact add_nonneg (Finset.sum_nonneg fun f _ ↦ hterm_nn f) hnoninj_nn
  have h1 : (1 - K * d⁻¹) * (expectedSymmNormAdjMatrix (p n) ^ (m + 1)) i j ≤
      (1 - K_deg * d⁻¹) * (expectedSymmNormAdjMatrix (p n) ^ (m + 1)) i j :=
    mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hd0.le)) 1)
      hpow_nn
  have h2 : (1 - K_deg * d⁻¹) * (expectedSymmNormAdjMatrix (p n) ^ (m + 1)) i j -
      (∑ f ∈ Fnoninj, term f) ≤ (1 - K_deg * d⁻¹) * ∑ f ∈ Finj, term f := by
    rw [hpow_split]
    have hmul : 0 ≤ (K_deg * d⁻¹) * ∑ f ∈ Fnoninj, term f :=
      mul_nonneg (by positivity) hnoninj_nn
    have heq : (1 - K_deg * d⁻¹) * (∑ f ∈ Finj, term f) -
        ((1 - K_deg * d⁻¹) * ((∑ f ∈ Finj, term f) + ∑ f ∈ Fnoninj, term f) -
          ∑ f ∈ Fnoninj, term f) = (K_deg * d⁻¹) * ∑ f ∈ Fnoninj, term f := by ring
    exact sub_nonneg.mp (heq ▸ hmul)
  have herr : (∑ f ∈ Fnoninj, term f) +
      (∑ f ∈ Finj,
        ∫ G in pathEdgeEvent (i := i) (j := j) f \
            {G : SimpleGraph (V n) | G.edist i j = ((m + 1 : ℕ) : ℕ∞)},
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
          ∂(inhomogeneousRandomMeasure (V n) (p n))) ≤ K * (d ^ m / nR ^ 2) := by
    calc
      _ ≤ K_tail * (d ^ m / nR ^ 2) + K_ov * (d ^ m / nR ^ 2) := add_le_add hnoninj_le hoverlap
      _ = (K_ov + K_tail) * (d ^ m / nR ^ 2) := by ring
      _ ≤ K * (d ^ m / nR ^ 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [hdecomp]
  calc
    (1 - K * d⁻¹) * (expectedSymmNormAdjMatrix (p n) ^ (m + 1)) i j - K * (d ^ m / nR ^ 2)
        ≤ (1 - K_deg * d⁻¹) * (expectedSymmNormAdjMatrix (p n) ^ (m + 1)) i j -
            ((∑ f ∈ Fnoninj, term f) +
              ∑ f ∈ Finj,
                ∫ G in pathEdgeEvent (i := i) (j := j) f \
                    {G : SimpleGraph (V n) | G.edist i j = ((m + 1 : ℕ) : ℕ∞)},
                  (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
                    ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
                  ∂(inhomogeneousRandomMeasure (V n) (p n))) := sub_le_sub h1 herr
    _ = ((1 - K_deg * d⁻¹) * (expectedSymmNormAdjMatrix (p n) ^ (m + 1)) i j -
            ∑ f ∈ Fnoninj, term f) -
          ∑ f ∈ Finj,
            ∫ G in pathEdgeEvent (i := i) (j := j) f \
                {G : SimpleGraph (V n) | G.edist i j = ((m + 1 : ℕ) : ℕ∞)},
              (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
                ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
              ∂(inhomogeneousRandomMeasure (V n) (p n)) := by ring
    _ ≤ (1 - K_deg * d⁻¹) * (∑ f ∈ Finj, term f) -
          ∑ f ∈ Finj,
            ∫ G in pathEdgeEvent (i := i) (j := j) f \
                {G : SimpleGraph (V n) | G.edist i j = ((m + 1 : ℕ) : ℕ∞)},
              (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
                ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
              ∂(inhomogeneousRandomMeasure (V n) (p n)) := sub_le_sub_right h2 _
    _ ≤ (∑ f ∈ Finj,
            ∫ G in pathEdgeEvent (i := i) (j := j) f,
              (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
                ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
              ∂(inhomogeneousRandomMeasure (V n) (p n))) -
          ∑ f ∈ Finj,
            ∫ G in pathEdgeEvent (i := i) (j := j) f \
                {G : SimpleGraph (V n) | G.edist i j = ((m + 1 : ℕ) : ℕ∞)},
              (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
                ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
              ∂(inhomogeneousRandomMeasure (V n) (p n)) := sub_le_sub_right hsum_inj _

end BoundaryLowerBound

/-! ### 5. Spectral Bounds for Higher-Order Connectivity and Homophily -/

section SpectralConnectivityBounds

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 := by
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∀ a b : ι, (f a - f b) ^ 2 = (f a ^ 2 + f b ^ 2) - 2 * (f a * f b) := fun a b ↦ by
    ring
  have hs1 : ∑ a ∈ s, ∑ _b ∈ s, f a ^ 2 = (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hs2 : ∑ _a ∈ s, ∑ b ∈ s, f b ^ 2 = (s.card : ℝ) * ∑ b ∈ s, f b ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hs3 : ∑ a ∈ s, ∑ b ∈ s, 2 * (f a * f b) = 2 * (∑ a ∈ s, f a) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hexp : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
      2 * (s.card : ℝ) * (∑ a ∈ s, f a ^ 2) - 2 * (∑ a ∈ s, f a) ^ 2 := by
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hs1, hs2, hs3]
    ring
  linarith only [hnn, hexp]

private lemma dotProduct_mulVec_moorePenroseSymmAdj_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V → ℝ) :
    (G.moorePenroseSymmAdj *ᵥ x) ⬝ᵥ (G.moorePenroseSymmAdj *ᵥ x) ≤ x ⬝ᵥ x := by
  classical
  have hrow : ∀ u : V, ((G.moorePenroseSymmAdj *ᵥ x) u) ^ 2 ≤
      ∑ v : V, if G.Adj u v then x v ^ 2 / (G.degree v : ℝ) else 0 := fun u ↦ by
    have hfilt : Finset.univ.filter (fun v : V ↦ G.Adj u v) = G.neighborFinset u := by
      ext v; simp [SimpleGraph.mem_neighborFinset]
    have hmul : (G.moorePenroseSymmAdj *ᵥ x) u =
        (Real.sqrt (G.degree u : ℝ))⁻¹ *
          ∑ v ∈ G.neighborFinset u, x v / Real.sqrt (G.degree v : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, moorePenroseSymmAdj_apply, Finset.mul_sum]
      have hterm : ∀ v : V,
          (if G.Adj u v then (Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ else 0) * x v =
            if G.Adj u v then (Real.sqrt (G.degree u : ℝ))⁻¹ * (x v / Real.sqrt (G.degree v : ℝ))
            else 0 := fun v ↦ by
        by_cases hadj : G.Adj u v
        · simp only [hadj, ↓reduceIte, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]; ring
        · simp [hadj]
      simp_rw [hterm]
      rw [← Finset.sum_filter, hfilt]
    rw [hmul, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcs : (∑ v ∈ G.neighborFinset u, x v / Real.sqrt (G.degree v : ℝ)) ^ 2 ≤
        (G.degree u : ℝ) * ∑ v ∈ G.neighborFinset u, (x v / Real.sqrt (G.degree v : ℝ)) ^ 2 := by
      simpa [G.card_neighborFinset_eq_degree] using
        sq_sum_le_card_mul_sum_sq_real (G.neighborFinset u)
          (fun v ↦ x v / Real.sqrt (G.degree v : ℝ))
    have hstep : (G.degree u : ℝ)⁻¹ *
          (∑ v ∈ G.neighborFinset u, x v / Real.sqrt (G.degree v : ℝ)) ^ 2 ≤
        ∑ v ∈ G.neighborFinset u, x v ^ 2 / (G.degree v : ℝ) := by
      by_cases hdu : G.degree u = 0
      · simp only [hdu, Nat.cast_zero, _root_.inv_zero, zero_mul]
        exact Finset.sum_nonneg fun v _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      · have hdu_ne : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdu
        calc
          (G.degree u : ℝ)⁻¹ *
              (∑ v ∈ G.neighborFinset u, x v / Real.sqrt (G.degree v : ℝ)) ^ 2
              ≤ (G.degree u : ℝ)⁻¹ *
                  ((G.degree u : ℝ) *
                    ∑ v ∈ G.neighborFinset u, (x v / Real.sqrt (G.degree v : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = ∑ v ∈ G.neighborFinset u, (x v / Real.sqrt (G.degree v : ℝ)) ^ 2 := by
                rw [← mul_assoc, inv_mul_cancel₀ hdu_ne, one_mul]
          _ = ∑ v ∈ G.neighborFinset u, x v ^ 2 / (G.degree v : ℝ) :=
                Finset.sum_congr rfl fun v _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine hstep.trans_eq ?_
    rw [← hfilt, Finset.sum_filter]
  calc
    (G.moorePenroseSymmAdj *ᵥ x) ⬝ᵥ (G.moorePenroseSymmAdj *ᵥ x)
        = ∑ u : V, ((G.moorePenroseSymmAdj *ᵥ x) u) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ u : V, ∑ v : V, if G.Adj u v then x v ^ 2 / (G.degree v : ℝ) else 0 :=
        Finset.sum_le_sum fun u _ ↦ hrow u
    _ = ∑ v : V, ∑ u : V, if G.Adj v u then x v ^ 2 / (G.degree v : ℝ) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by simp [G.adj_comm]
    _ ≤ x ⬝ᵥ x := by
        simp only [dotProduct]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hcard : (Finset.univ.filter (fun u : V ↦ G.Adj v u)).card = G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]
          congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
        by_cases hdv : G.degree v = 0
        · simp [hdv, mul_self_nonneg]
        · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hdv), sq]

private lemma dotProduct_pow_mulVec_moorePenroseSymmAdj_sq_le {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ) (x : V → ℝ) :
    ((G.moorePenroseSymmAdj ^ ℓ) *ᵥ x) ⬝ᵥ ((G.moorePenroseSymmAdj ^ ℓ) *ᵥ x) ≤ x ⬝ᵥ x := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (dotProduct_mulVec_moorePenroseSymmAdj_sq_le G _).trans ih

/-- Spectral upper bound: for any finite simple graph `G` on a nonempty vertex set and any `ℓ : ℕ`,
the `ℓ`-order total connectivity of `G.moorePenroseSymmAdj` is at most `1`. -/
theorem higherOrderTotalConn_moorePenroseSymmAdj_le_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (ℓ : ℕ) :
    higherOrderTotalConn G.moorePenroseSymmAdj ℓ ≤ 1 := by
  set y : V → ℝ := (G.moorePenroseSymmAdj ^ ℓ) *ᵥ (1 : V → ℝ)
  have hy_sq : y ⬝ᵥ y ≤ (Fintype.card V : ℝ) := by
    have h := dotProduct_pow_mulVec_moorePenroseSymmAdj_sq_le G ℓ (1 : V → ℝ)
    simpa [y, dotProduct] using h
  have hcs : (∑ i : V, y i) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i : V, y i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset V) y
  have hsum_sq : (∑ i : V, y i) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 := by
    have hy_eq : ∑ i : V, y i ^ 2 = y ⬝ᵥ y := by simp [dotProduct, sq]
    rw [hy_eq] at hcs
    simpa only [sq] using hcs.trans (mul_le_mul_of_nonneg_left hy_sq (Nat.cast_nonneg _))
  have hsum_le : ∑ i : V, y i ≤ (Fintype.card V : ℝ) := by
    have h := Real.sqrt_le_sqrt hsum_sq
    rw [Real.sqrt_sq (Nat.cast_nonneg _)] at h
    exact (le_abs_self _).trans (Real.sqrt_sq_eq_abs _ ▸ h)
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [higherOrderTotalConn_def, totalConnectivity_def]
  have hy_sum : ∑ i : V, ∑ j : V, (G.moorePenroseSymmAdj ^ ℓ) i j = ∑ i : V, y i := by
    simp [y, Matrix.mulVec, dotProduct]
  rw [hy_sum]
  calc
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, y i ≤ (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    _ = 1 := inv_mul_cancel₀ hcard_pos.ne'

/-- Spectral upper bound: for any finite simple graph `G` on a nonempty vertex set, any `ℓ : ℕ`,
and any node labeling `y : V → κ`, the `ℓ`-order homophily of `G.moorePenroseSymmAdj` is at most
`1`. -/
theorem higherOrderHomophily_moorePenroseSymmAdj_le_one {V κ : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [DecidableEq κ] (G : SimpleGraph V) (ℓ : ℕ) (y : V → κ) :
    higherOrderHomophily G.moorePenroseSymmAdj ℓ y ≤ 1 := by
  have hle : higherOrderHomophily G.moorePenroseSymmAdj ℓ y ≤
      higherOrderTotalConn G.moorePenroseSymmAdj ℓ := by
    rw [higherOrderHomophily_def, weightedHomophily_def, higherOrderTotalConn_def,
      totalConnectivity_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hδ : kroneckerDelta (y i) (y j) ≤ 1 := by rw [kroneckerDelta_def]; split_ifs <;> norm_num
    simpa using mul_le_mul_of_nonneg_left hδ (G.pow_moorePenroseSymmAdj_nonneg ℓ i j)
  exact hle.trans (higherOrderTotalConn_moorePenroseSymmAdj_le_one G ℓ)

end SpectralConnectivityBounds

end Papers.arxiv_2508_17822
