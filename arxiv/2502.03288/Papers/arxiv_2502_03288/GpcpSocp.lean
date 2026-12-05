module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Miguel Martínez-Antón,
   "Optimal Mediated Graphs: The role of Combinatorics in Conic Optimization", arXiv:2502.03288,
   https://arxiv.org/abs/2502.03288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03288.MinimalMaximal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Generalized Power Cone to SOCP Extended Reformulation (`arXiv:2502.03288`, Section 2.1)

This module formalizes the conic optimization application of Section 2.1 under standard Lean
axioms:
- General mediated geometric-mean upper bound (`mediated_geom_mean_le`) and achievability
  (`mediated_geom_mean_achieve`) for reduced mediated graphs on affinely independent bases.
- Standard simplex vertex sets `stdSimplexVerts m`, their cardinality `m + 1`, and affine
  independence (`stdSimplexVerts_affineIndependent`).
- Exact equivalence between Generalized Power Cone constraints $\|x\|_p \le z^\alpha$ and their
  SOCP extended reformulations built from reduced mediated graphs (`gpcp_iff_socp_reformulation`),
  together with the exact SOC constraint count (`gpcp_socp_constraint_count`).
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-! ### 1. Laplacian Weight Identities and Mediated Geometric Mean Inequalities -/

private noncomputable def lapWeight {d : ℕ} (G : GeoDigraph d) (A : Finset (Fin d → ℝ))
    (v : ↑(G.vertices \ A)) (a : Fin d → ℝ) : ℝ :=
  ∑ u : ↑(G.vertices \ A), (G.laplacianSubmatrix A)⁻¹ v u * arcInd G u.1 a

private noncomputable def extLapWeight {d : ℕ} (G : GeoDigraph d) (A : Finset (Fin d → ℝ))
    (u a : Fin d → ℝ) : ℝ :=
  if hu : u ∈ G.vertices \ A then lapWeight G A ⟨u, hu⟩ a
  else if u = a then 1 else 0

private theorem lapWeight_nonneg {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsMediatedGraph M A G)
    (v : ↑(G.vertices \ A)) (a : Fin d → ℝ) :
    0 ≤ lapWeight G A v a :=
  Finset.sum_nonneg fun u _ =>
    mul_nonneg (laplacianSubmatrix_inv_nonneg hG v u) (arcInd_nonneg G u.1 a)

private theorem extLapWeight_nonneg {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsMediatedGraph M A G) (u a : Fin d → ℝ) :
    0 ≤ extLapWeight G A u a := by
  simp only [extLapWeight]
  split_ifs with h1 h2
  · exact lapWeight_nonneg hG ⟨u, h1⟩ a
  · norm_num
  · norm_num

private theorem sum_lapWeight_eq_one {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsMediatedGraph M A G) (v : ↑(G.vertices \ A)) :
    ∑ a ∈ A, lapWeight G A v a = 1 := by
  classical
  simp only [lapWeight]
  rw [Finset.sum_comm]
  have h1 : ∀ u : ↑(G.vertices \ A),
      ∑ a ∈ A, (G.laplacianSubmatrix A)⁻¹ v u * arcInd G u.1 a =
        (G.laplacianSubmatrix A)⁻¹ v u *
          ∑ w : ↑(G.vertices \ A), G.laplacianSubmatrix A u w := fun u => by
    rw [← Finset.mul_sum, sum_laplacianSubmatrix_eq_base_outDeg u]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinv := Matrix.nonsing_inv_mul _ (laplacianSubmatrix_isUnit hG)
  have h2 : ∀ w : ↑(G.vertices \ A),
      ∑ u : ↑(G.vertices \ A), (G.laplacianSubmatrix A)⁻¹ v u *
          G.laplacianSubmatrix A u w = if v = w then 1 else 0 := fun w => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv v) w
  simp_rw [h2]; simp

private theorem sum_lapWeight_smul_eq {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsMediatedGraph M A G) (v : ↑(G.vertices \ A)) :
    ∑ a ∈ A, lapWeight G A v a • a = v.1 := by
  classical
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lapWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ u : ↑(G.vertices \ A),
      ∑ a ∈ A, (G.laplacianSubmatrix A)⁻¹ v u * arcInd G u.1 a * a i =
        (G.laplacianSubmatrix A)⁻¹ v u *
          ∑ w : ↑(G.vertices \ A), G.laplacianSubmatrix A u w * w.1 i := fun u => by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_laplacianSubmatrix_smul_eq_base hG u i]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinv := Matrix.nonsing_inv_mul _ (laplacianSubmatrix_isUnit hG)
  have h2 : ∀ w : ↑(G.vertices \ A),
      ∑ u : ↑(G.vertices \ A), (G.laplacianSubmatrix A)⁻¹ v u *
          (G.laplacianSubmatrix A u w * w.1 i) = (if v = w then 1 else 0) * w.1 i := fun w => by
    have hent : ∑ u : ↑(G.vertices \ A),
        (G.laplacianSubmatrix A)⁻¹ v u * G.laplacianSubmatrix A u w =
        if v = w then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv v) w
    simp_rw [← mul_assoc, ← Finset.sum_mul, hent]
  simp_rw [h2]; simp

private theorem lapWeight_eq_laplacianWeight {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} (hG : IsMediatedGraph M A G)
    (haff : AffineIndependent ℝ (fun a : A => (a : Fin d → ℝ)))
    (v : ↑(G.vertices \ A)) {a : Fin d → ℝ} (ha : a ∈ A) :
    lapWeight G A v a = laplacianWeight G A v a := by
  have huniq := haff.eq_of_sum_eq_sum (s := Finset.univ)
    (w₁ := fun x : A => lapWeight G A v x.1)
    (w₂ := fun x : A => laplacianWeight G A v x.1)
    (by rw [Finset.sum_coe_sort A, Finset.sum_coe_sort A,
      sum_lapWeight_eq_one hG v, sum_laplacianWeight_eq_one hG v])
    (by rw [Finset.sum_coe_sort A (fun x => lapWeight G A v x • x),
      Finset.sum_coe_sort A (fun x => laplacianWeight G A v x • x),
      sum_lapWeight_smul_eq hG v, sum_laplacianWeight_smul_eq hG v])
  exact huniq ⟨a, ha⟩ (Finset.mem_univ _)

private theorem laplacianSubmatrix_mulVec_eq {d : ℕ} (G : GeoDigraph d)
    (A : Finset (Fin d → ℝ)) (f : ↑(G.vertices \ A) → ℝ) (u : ↑(G.vertices \ A)) :
    (G.laplacianSubmatrix A).mulVec f u =
      (G.outDeg u.1 : ℝ) * f u -
        ∑ w : ↑(G.vertices \ A),
          @ite ℝ (G.digraph.Adj u.1 w.1) (Classical.propDecidable _) (f w) 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, GeoDigraph.laplacianSubmatrix_apply,
    GeoDigraph.adjMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp [ite_mul, zero_mul]
  · refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp

private theorem laplacianSubmatrix_mulVec_lapWeight {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} (hG : IsMediatedGraph M A G)
    (a : Fin d → ℝ) (u : ↑(G.vertices \ A)) :
    (G.laplacianSubmatrix A).mulVec (fun w => lapWeight G A w a) u = arcInd G u.1 a := by
  classical
  have hinv := Matrix.mul_nonsing_inv _ (laplacianSubmatrix_isUnit hG)
  simp only [Matrix.mulVec, dotProduct, lapWeight, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ w : ↑(G.vertices \ A),
      ∑ x : ↑(G.vertices \ A),
        G.laplacianSubmatrix A u x * ((G.laplacianSubmatrix A)⁻¹ x w * arcInd G w.1 a) =
      (if u = w then 1 else 0) * arcInd G w.1 a := fun w => by
    have hent : ∑ x : ↑(G.vertices \ A),
        G.laplacianSubmatrix A u x * (G.laplacianSubmatrix A)⁻¹ x w =
        if u = w then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv u) w
    simp_rw [← mul_assoc, ← Finset.sum_mul, hent]
  simp_rw [h1]; simp

private theorem extLapWeight_midpoint {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsReducedMediatedGraph M A G)
    {v w₁ w₂ : Fin d → ℝ} (hv : v ∈ G.vertices \ A)
    (hw12 : w₁ ≠ w₂) (hout : G.outNeighbors v = {w₁, w₂}) {a : Fin d → ℝ} (ha : a ∈ A) :
    2 * extLapWeight G A v a = extLapWeight G A w₁ a + extLapWeight G A w₂ a := by
  classical
  have hmed := (isReducedMediatedGraph_iff.mp hG).1
  have hmul := laplacianSubmatrix_mulVec_lapWeight hmed a ⟨v, hv⟩
  rw [laplacianSubmatrix_mulVec_eq, (isReducedMediatedGraph_iff.mp hG).2.1 v hv] at hmul
  have hadj_iff : ∀ u, G.digraph.Adj v u ↔ u = w₁ ∨ u = w₂ := fun u => by
    rw [← G.mem_outNeighbors_iff, hout, mem_insert, mem_singleton]
  have hsum : ∑ w : ↑(G.vertices \ A),
      @ite ℝ (G.digraph.Adj v w.1) (Classical.propDecidable _) (lapWeight G A w a) 0 =
      (if hw₁ : w₁ ∈ G.vertices \ A then lapWeight G A ⟨w₁, hw₁⟩ a else 0) +
      (if hw₂ : w₂ ∈ G.vertices \ A then lapWeight G A ⟨w₂, hw₂⟩ a else 0) := by
    have hsplit : ∀ w : ↑(G.vertices \ A),
        @ite ℝ (G.digraph.Adj v w.1) (Classical.propDecidable _) (lapWeight G A w a) 0 =
        (if w.1 = w₁ then lapWeight G A w a else 0) +
        (if w.1 = w₂ then lapWeight G A w a else 0) := fun w => by
      by_cases h1 : w.1 = w₁
      · have h2 : w.1 ≠ w₂ := h1 ▸ hw12
        have ha1 : G.digraph.Adj v w.1 := (hadj_iff w.1).mpr (Or.inl h1)
        rw [ite_eq_left_iff.mpr fun h => absurd ha1 h,
          ite_eq_left_iff.mpr fun h => absurd h1 h,
          ite_eq_right_iff.mpr fun h => absurd h h2, add_zero]
      · by_cases h2 : w.1 = w₂
        · have ha2 : G.digraph.Adj v w.1 := (hadj_iff w.1).mpr (Or.inr h2)
          rw [ite_eq_left_iff.mpr fun h => absurd ha2 h,
            ite_eq_right_iff.mpr fun h => absurd h h1,
            ite_eq_left_iff.mpr fun h => absurd h2 h, zero_add]
        · have hna : ¬ G.digraph.Adj v w.1 := fun h => by
            rcases (hadj_iff w.1).mp h with rfl | rfl <;> contradiction
          rw [ite_eq_right_iff.mpr fun h => absurd h hna,
            ite_eq_right_iff.mpr fun h => absurd h h1,
            ite_eq_right_iff.mpr fun h => absurd h h2, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · by_cases hw₁ : w₁ ∈ G.vertices \ A
      · simp only [hw₁, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨w₁, hw₁⟩]
        · simp
        · intro w _ hne; exact ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hw₁, ↓reduceDIte]
        exact Finset.sum_eq_zero fun w _ => ite_eq_right_iff.mpr fun h => absurd (h ▸ w.2) hw₁
    · by_cases hw₂ : w₂ ∈ G.vertices \ A
      · simp only [hw₂, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨w₂, hw₂⟩]
        · simp
        · intro w _ hne; exact ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hw₂, ↓reduceDIte]
        exact Finset.sum_eq_zero fun w _ => ite_eq_right_iff.mpr fun h => absurd (h ▸ w.2) hw₂
  have harc : arcInd G v a =
      (if w₁ ∈ G.vertices \ A then (0 : ℝ) else if w₁ = a then 1 else 0) +
      (if w₂ ∈ G.vertices \ A then (0 : ℝ) else if w₂ = a then 1 else 0) := by
    by_cases ha1 : a = w₁
    · subst ha1
      have hw₁A : a ∉ G.vertices \ A := fun h => (mem_sdiff.mp h).2 ha
      have ha2 : w₂ ≠ a := hw12.symm
      rw [arcInd_eq_one_of_adj G ((hadj_iff a).mpr (Or.inl rfl))]
      by_cases hw₂ : w₂ ∈ G.vertices \ A <;> simp [hw₁A, hw₂, ha2]
    · by_cases ha2 : a = w₂
      · subst ha2
        have hw₂A : a ∉ G.vertices \ A := fun h => (mem_sdiff.mp h).2 ha
        rw [arcInd_eq_one_of_adj G ((hadj_iff a).mpr (Or.inr rfl))]
        by_cases hw₁ : w₁ ∈ G.vertices \ A <;> simp [hw₁, hw₂A, Ne.symm ha1]
      · rw [arcInd_eq_zero_of_not_adj G (fun h => by
          rcases (hadj_iff a).mp h with h1 | h2 <;> contradiction)]
        by_cases hw₁ : w₁ ∈ G.vertices \ A <;> by_cases hw₂ : w₂ ∈ G.vertices \ A <;>
          simp [hw₁, hw₂, Ne.symm ha1, Ne.symm ha2]
  have h1 : extLapWeight G A w₁ a =
      (if hw₁ : w₁ ∈ G.vertices \ A then lapWeight G A ⟨w₁, hw₁⟩ a else 0) +
      (if w₁ ∈ G.vertices \ A then 0 else if w₁ = a then 1 else 0) := by
    by_cases hw₁ : w₁ ∈ G.vertices \ A <;> simp [extLapWeight, hw₁]
  have h2 : extLapWeight G A w₂ a =
      (if hw₂ : w₂ ∈ G.vertices \ A then lapWeight G A ⟨w₂, hw₂⟩ a else 0) +
      (if w₂ ∈ G.vertices \ A then 0 else if w₂ = a then 1 else 0) := by
    by_cases hw₂ : w₂ ∈ G.vertices \ A <;> simp [extLapWeight, hw₂]
  have hv_eq : extLapWeight G A v a = lapWeight G A ⟨v, hv⟩ a := by
    simp only [extLapWeight, hv, ↓reduceDIte]
  rw [hv_eq, h1, h2]
  rw [hsum, harc, Nat.cast_ofNat] at hmul
  linarith

private theorem rpow_sq_eq_mul_of_two_mul_eq_add {x l l₁ l₂ : ℝ}
    (hx : 0 ≤ x) (hl : 0 ≤ l) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (heq : 2 * l = l₁ + l₂) :
    (x ^ l) ^ 2 = x ^ l₁ * x ^ l₂ := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · by_cases hl0 : l = 0
    · have h1 : l₁ = 0 := by linarith
      have h2 : l₂ = 0 := by linarith
      simp [hl0, h1, h2]
    · have hl_pos : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
      rw [Real.zero_rpow hl0, zero_pow (by norm_num)]
      by_cases h1 : l₁ = 0
      · have h2 : l₂ ≠ 0 := by intro h2; linarith
        rw [Real.zero_rpow h2, mul_zero]
      · rw [Real.zero_rpow h1, zero_mul]
  · rw [sq, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    congr 1
    linarith

/-- Mediated geometric mean upper bound: for an affinely independent base set `A`, a reduced
`A`-mediated graph `G`, and nonnegative vertex values `η` satisfying the quadratic inequalities
$\eta_v^2 \le \prod_{w \in \delta^+(v)} \eta_w$ on $V \setminus \mathcal{A}$, every
$v \in V \setminus \mathcal{A}$ satisfies
$\eta_v \le \prod_{a \in \mathcal{A}} \eta_a^{w_v(a)}$. -/
theorem mediated_geom_mean_le {d : ℕ} {A : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (haff : AffineIndependent ℝ (fun a : A => (a : Fin d → ℝ)))
    (hG : IsReducedMediatedGraph Set.univ A G)
    (η : (Fin d → ℝ) → ℝ)
    (hη_nonneg : ∀ v ∈ G.vertices, 0 ≤ η v)
    (hη_sq : ∀ v ∈ G.vertices \ A, (η v) ^ 2 ≤ ∏ w ∈ G.outNeighbors v, η w)
    {v : Fin d → ℝ} (hv : v ∈ G.vertices \ A) :
    η v ≤ ∏ a ∈ A, (η a) ^ (laplacianWeight G A ⟨v, hv⟩ a) := by
  classical
  have hmed := (isReducedMediatedGraph_iff.mp hG).1
  have hAG : A ⊆ G.vertices := (isMediatedGraph_iff.mp hmed).2.1
  rcases eq_or_lt_of_le (hη_nonneg v (mem_sdiff.mp hv).1) with h0 | hpos
  · rw [← h0]
    exact Finset.prod_nonneg fun a ha => Real.rpow_nonneg (hη_nonneg a (hAG ha)) _
  · let R : Finset (Fin d → ℝ) := G.vertices.filter (fun u => DirReachable G v u)
    have hR_pos : ∀ u ∈ R, 0 < η u := by
      intro u hu
      have hreach : Relation.ReflTransGen G.digraph.Adj v u :=
        dirReachable_iff.mp (mem_filter.mp hu).2
      induction hreach with
      | refl => exact hpos
      | @tail x y _ hxy ih =>
        have hxV : x ∈ G.vertices := (G.adj_mem x y hxy).1
        have hxpos : 0 < η x := ih (mem_filter.mpr ⟨hxV, dirReachable_iff.mpr (by assumption)⟩)
        have hx_notA : x ∉ A := by
          intro hxA
          have hdeg0 := (isReducedMediatedGraph_iff.mp hG).2.2 x hxA
          rw [GeoDigraph.outDeg_def, Finset.card_eq_zero] at hdeg0
          have hy_out : y ∈ G.outNeighbors x := G.mem_outNeighbors_iff.mpr hxy
          rw [hdeg0] at hy_out
          exact Finset.notMem_empty y hy_out
        have hx_sdiff : x ∈ G.vertices \ A := mem_sdiff.mpr ⟨hxV, hx_notA⟩
        rcases hG.exists_children_pair hx_sdiff with ⟨w₁, w₂, hw12, hout, _⟩
        have hsq := hη_sq x hx_sdiff
        rw [hout, Finset.prod_pair hw12] at hsq
        have hprod_pos : 0 < η w₁ * η w₂ := lt_of_lt_of_le (sq_pos_of_pos hxpos) hsq
        have hw₁_nn : 0 ≤ η w₁ :=
          hη_nonneg w₁ (G.outNeighbors_subset_vertices x (hout ▸ mem_insert_self _ _))
        have hw₂_nn : 0 ≤ η w₂ :=
          hη_nonneg w₂ (G.outNeighbors_subset_vertices x
            (hout ▸ mem_insert_of_mem (mem_singleton_self _)))
        have hy_mem : y ∈ ({w₁, w₂} : Finset (Fin d → ℝ)) :=
          hout ▸ G.mem_outNeighbors_iff.mpr hxy
        simp only [mem_insert, mem_singleton] at hy_mem
        rcases hy_mem with hy1 | hy2
        · rw [hy1]
          by_contra hle
          have h0 : η w₁ = 0 := le_antisymm (not_lt.mp hle) hw₁_nn
          rw [h0, zero_mul] at hprod_pos; exact lt_irrefl _ hprod_pos
        · rw [hy2]
          by_contra hle
          have h0 : η w₂ = 0 := le_antisymm (not_lt.mp hle) hw₂_nn
          rw [h0, mul_zero] at hprod_pos; exact lt_irrefl _ hprod_pos
    let A' : Finset (Fin d → ℝ) := A ∩ R
    let G' : GeoDigraph d := G.induceSub R
    have hG'V : G'.vertices = R := GeoDigraph.induceSub_vertices G R
    have hG'out : ∀ u ∈ G'.vertices \ A', G'.outNeighbors u = G.outNeighbors u := by
      intro u hu
      rw [hG'V, mem_sdiff] at hu
      have huR : u ∈ R := hu.1
      have hreach_u : DirReachable G v u := (mem_filter.mp huR).2
      ext w
      rw [G'.mem_outNeighbors_iff, GeoDigraph.induceSub_adj, G.mem_outNeighbors_iff]
      refine ⟨fun h => h.2.2, fun hadj => ⟨huR, ?_, hadj⟩⟩
      exact mem_filter.mpr ⟨(G.adj_mem u w hadj).2,
        dirReachable_trans hreach_u (dirReachable_of_adj hadj)⟩
    have hG'red : IsReducedMediatedGraph Set.univ A' G' := by
      rw [isReducedMediatedGraph_iff, isMediatedGraph_iff]
      refine ⟨⟨Set.subset_univ _, hG'V.symm ▸ Finset.inter_subset_right, ?_⟩, ?_, ?_⟩
      · intro u hu
        have hu_sdiff : u ∈ G.vertices \ A := by
          rw [hG'V, mem_sdiff] at hu
          exact mem_sdiff.mpr ⟨(mem_filter.mp hu.1).1, fun h => hu.2 (mem_inter.mpr ⟨h, hu.1⟩)⟩
        rw [hG'out u hu]
        exact (isMediatedGraph_iff.mp hmed).2.2 u hu_sdiff
      · intro u hu
        have hu_sdiff : u ∈ G.vertices \ A := by
          rw [hG'V, mem_sdiff] at hu
          exact mem_sdiff.mpr ⟨(mem_filter.mp hu.1).1, fun h => hu.2 (mem_inter.mpr ⟨h, hu.1⟩)⟩
        rw [GeoDigraph.outDeg_def, hG'out u hu, ← GeoDigraph.outDeg_def]
        exact (isReducedMediatedGraph_iff.mp hG).2.1 u hu_sdiff
      · intro a ha
        rw [GeoDigraph.outDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hadj : G.digraph.Adj a w := (GeoDigraph.induceSub_adj _ _ _ _).mp
          (G'.mem_outNeighbors_iff.mp hw) |>.2.2
        have hdeg0 := (isReducedMediatedGraph_iff.mp hG).2.2 a (mem_inter.mp ha).1
        rw [GeoDigraph.outDeg_def, Finset.card_eq_zero] at hdeg0
        have hw' : w ∈ G.outNeighbors a := G.mem_outNeighbors_iff.mpr hadj
        rw [hdeg0] at hw'
        exact Finset.notMem_empty w hw'
    have hG'med := (isReducedMediatedGraph_iff.mp hG'red).1
    let f : ↑(G'.vertices \ A') → ℝ := fun u =>
      (∑ a ∈ A', lapWeight G' A' u a * Real.log (η a)) - Real.log (η u.1)
    have hf_mul_nonneg : ∀ u : ↑(G'.vertices \ A'),
        0 ≤ (G'.laplacianSubmatrix A').mulVec f u := by
      intro u
      have huR : u.1 ∈ R := hG'V ▸ (mem_sdiff.mp u.2).1
      have hu_sdiff : u.1 ∈ G.vertices \ A :=
        mem_sdiff.mpr ⟨(mem_filter.mp huR).1,
          fun h => (mem_sdiff.mp u.2).2 (mem_inter.mpr ⟨h, huR⟩)⟩
      rcases hG'red.exists_children_pair u.2 with ⟨w₁, w₂, hw12, hout', _⟩
      have hterm1 : (G'.laplacianSubmatrix A').mulVec
          (fun w => ∑ a ∈ A', lapWeight G' A' w a * Real.log (η a)) u =
          ∑ a ∈ A', arcInd G' u.1 a * Real.log (η a) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hma := laplacianSubmatrix_mulVec_lapWeight hG'med a u
        simp only [Matrix.mulVec, dotProduct] at hma
        calc
          ∑ x : ↑(G'.vertices \ A'), G'.laplacianSubmatrix A' u x *
              (lapWeight G' A' x a * Real.log (η a))
              = (∑ x : ↑(G'.vertices \ A'), G'.laplacianSubmatrix A' u x * lapWeight G' A' x a) *
                  Real.log (η a) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => by ring
          _ = arcInd G' u.1 a * Real.log (η a) := by rw [hma]
      have hterm2 : (G'.laplacianSubmatrix A').mulVec (fun w => Real.log (η w.1)) u =
          2 * Real.log (η u.1) -
            ∑ w : ↑(G'.vertices \ A'),
              @ite ℝ (G'.digraph.Adj u.1 w.1) (Classical.propDecidable _) (Real.log (η w.1)) 0 := by
        rw [laplacianSubmatrix_mulVec_eq, (isReducedMediatedGraph_iff.mp hG'red).2.1 u.1 u.2]
        norm_num
      have hmul_f : (G'.laplacianSubmatrix A').mulVec f u =
          (∑ a ∈ A', arcInd G' u.1 a * Real.log (η a)) +
            (∑ w : ↑(G'.vertices \ A'),
              @ite ℝ (G'.digraph.Adj u.1 w.1) (Classical.propDecidable _) (Real.log (η w.1)) 0) -
          2 * Real.log (η u.1) := by
        have hlin : (G'.laplacianSubmatrix A').mulVec f u =
            (G'.laplacianSubmatrix A').mulVec
              (fun w => ∑ a ∈ A', lapWeight G' A' w a * Real.log (η a)) u -
            (G'.laplacianSubmatrix A').mulVec (fun w => Real.log (η w.1)) u := by
          simp only [Matrix.mulVec, dotProduct, f, mul_sub, Finset.sum_sub_distrib]
        rw [hlin, hterm1, hterm2]; ring
      have hpart_sum : (∑ a ∈ A', arcInd G' u.1 a * Real.log (η a)) +
          (∑ w : ↑(G'.vertices \ A'),
            @ite ℝ (G'.digraph.Adj u.1 w.1) (Classical.propDecidable _) (Real.log (η w.1)) 0) =
          Real.log (η w₁) + Real.log (η w₂) := by
        have h1 : ∑ a ∈ A', arcInd G' u.1 a * Real.log (η a) =
            ∑ a ∈ G'.outNeighbors u.1 ∩ A', Real.log (η a) := by
          have hrew : ∑ a ∈ A', arcInd G' u.1 a * Real.log (η a) =
              ∑ a ∈ A', if G'.digraph.Adj u.1 a then Real.log (η a) else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases h : G'.digraph.Adj u.1 a
            · rw [arcInd_eq_one_of_adj G' h, one_mul,
                ite_eq_left_iff.mpr fun hn => absurd h hn]
            · rw [arcInd_eq_zero_of_not_adj G' h, zero_mul,
                ite_eq_right_iff.mpr fun hp => absurd hp h]
          rw [hrew, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext a; simp [G'.mem_outNeighbors_iff, and_comm]
        have h2 : ∑ w : ↑(G'.vertices \ A'),
            @ite ℝ (G'.digraph.Adj u.1 w.1) (Classical.propDecidable _) (Real.log (η w.1)) 0 =
            ∑ w ∈ G'.outNeighbors u.1 \ A', Real.log (η w) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro w hw
            exact mem_sdiff.mpr ⟨G'.mem_outNeighbors_iff.mpr (mem_filter.mp hw).2,
              (mem_sdiff.mp w.2).2⟩
          · intro w₁ _ w₂ _ h; exact Subtype.ext h
          · intro w hw
            rcases mem_sdiff.mp hw with ⟨hw_out, hw_notA⟩
            exact ⟨⟨w, mem_sdiff.mpr ⟨G'.outNeighbors_subset_vertices u.1 hw_out, hw_notA⟩⟩,
              mem_filter.mpr ⟨Finset.mem_univ _, G'.mem_outNeighbors_iff.mp hw_out⟩, rfl⟩
        rw [h1, h2]
        have hdisj : Disjoint (G'.outNeighbors u.1 ∩ A') (G'.outNeighbors u.1 \ A') :=
          Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
        rw [← Finset.sum_union hdisj]
        have hunion : (G'.outNeighbors u.1 ∩ A') ∪ (G'.outNeighbors u.1 \ A') =
            G'.outNeighbors u.1 := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        rw [hunion, hout', Finset.sum_pair hw12]
      rw [hmul_f, hpart_sum]
      have hw₁R : w₁ ∈ R := hG'V ▸ G'.outNeighbors_subset_vertices u.1 (hout' ▸ mem_insert_self _ _)
      have hw₂R : w₂ ∈ R :=
        hG'V ▸ G'.outNeighbors_subset_vertices u.1
          (hout' ▸ mem_insert_of_mem (mem_singleton_self _))
      have hsq := hη_sq u.1 hu_sdiff
      rw [← hG'out u.1 u.2, hout', Finset.prod_pair hw12] at hsq
      have hlog : Real.log ((η u.1) ^ 2) ≤ Real.log (η w₁ * η w₂) :=
        Real.log_le_log (sq_pos_of_pos (hR_pos u.1 huR)) hsq
      rw [Real.log_pow, Real.log_mul (ne_of_gt (hR_pos w₁ hw₁R))
        (ne_of_gt (hR_pos w₂ hw₂R))] at hlog
      norm_num at hlog
      linarith
    have hvR : v ∈ R := mem_filter.mpr ⟨(mem_sdiff.mp hv).1, dirReachable_refl G v⟩
    have hv' : v ∈ G'.vertices \ A' :=
      mem_sdiff.mpr ⟨hG'V.symm ▸ hvR, fun h => (mem_sdiff.mp hv).2 (mem_inter.mp h).1⟩
    have hfv : 0 ≤ f ⟨v, hv'⟩ :=
      laplacianSubmatrix_nonneg_of_mulVec_nonneg hG'med f hf_mul_nonneg ⟨v, hv'⟩
    have hlog_le : Real.log (η v) ≤ ∑ a ∈ A', lapWeight G' A' ⟨v, hv'⟩ a * Real.log (η a) := by
      simp only [f] at hfv; linarith
    have hwt_eq : ∀ a ∈ A, laplacianWeight G A ⟨v, hv⟩ a =
        if a ∈ A' then lapWeight G' A' ⟨v, hv'⟩ a else 0 := by
      have hA'sub : A' ⊆ A := Finset.inter_subset_left
      have huniq := haff.eq_of_sum_eq_sum (s := Finset.univ)
        (w₁ := fun x : A => laplacianWeight G A ⟨v, hv⟩ x.1)
        (w₂ := fun x : A => if x.1 ∈ A' then lapWeight G' A' ⟨v, hv'⟩ x.1 else 0)
        (by
          rw [Finset.sum_coe_sort A (fun x => laplacianWeight G A ⟨v, hv⟩ x),
            Finset.sum_coe_sort A (fun x => if x ∈ A' then lapWeight G' A' ⟨v, hv'⟩ x else 0),
            sum_laplacianWeight_eq_one hmed ⟨v, hv⟩, ← Finset.sum_filter]
          have hfA : A.filter (fun x => x ∈ A') = A' := by
            ext x; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨hA'sub h, h⟩⟩
          rw [hfA, sum_lapWeight_eq_one hG'med ⟨v, hv'⟩])
        (by
          rw [Finset.sum_coe_sort A (fun x => laplacianWeight G A ⟨v, hv⟩ x • x),
            Finset.sum_coe_sort A
              (fun x => (if x ∈ A' then lapWeight G' A' ⟨v, hv'⟩ x else 0) • x),
            sum_laplacianWeight_smul_eq hmed ⟨v, hv⟩]
          have hsub : ∑ x ∈ A, (if x ∈ A' then lapWeight G' A' ⟨v, hv'⟩ x else 0) • x =
              ∑ x ∈ A', lapWeight G' A' ⟨v, hv'⟩ x • x := by
            rw [← Finset.sum_subset hA'sub]
            · refine Finset.sum_congr rfl fun x hx => by simp [hx]
            · intro x _ hx; simp [hx]
          rw [hsub, sum_lapWeight_smul_eq hG'med ⟨v, hv'⟩])
      intro a ha
      exact huniq ⟨a, ha⟩ (Finset.mem_univ _)
    calc
      η v = Real.exp (Real.log (η v)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (∑ a ∈ A', lapWeight G' A' ⟨v, hv'⟩ a * Real.log (η a)) :=
        Real.exp_le_exp.mpr hlog_le
      _ = ∏ a ∈ A', Real.exp (lapWeight G' A' ⟨v, hv'⟩ a * Real.log (η a)) :=
        Real.exp_sum _ _
      _ = ∏ a ∈ A', (η a) ^ (lapWeight G' A' ⟨v, hv'⟩ a) := by
        refine Finset.prod_congr rfl fun a ha => ?_
        rw [Real.rpow_def_of_pos (hR_pos a (mem_inter.mp ha).2), mul_comm]
      _ = ∏ a ∈ A', (η a) ^ (laplacianWeight G A ⟨v, hv⟩ a) := by
        refine Finset.prod_congr rfl fun a ha => ?_
        rw [hwt_eq a (mem_inter.mp ha).1, ite_eq_left_iff.mpr fun h => absurd ha h]
      _ = ∏ a ∈ A, (η a) ^ (laplacianWeight G A ⟨v, hv⟩ a) := by
        refine Finset.prod_subset Finset.inter_subset_left fun a ha ha' => ?_
        rw [hwt_eq a ha, ite_eq_right_iff.mpr fun h => absurd h ha', Real.rpow_zero]

/-- Achievability of the mediated geometric mean: for an affinely independent base set `A`, a
reduced `A`-mediated graph `G`, and any nonnegative boundary values `η₀` on `A`, setting
$\eta(v) = \prod_{a \in \mathcal{A}} \eta_0(a)^{w_v(a)}$ for $v \in V \setminus \mathcal{A}$
(and $\eta(a) = \eta_0(a)$ for $a \in \mathcal{A}$) satisfies every quadratic constraint with
exact equality. -/
theorem mediated_geom_mean_achieve {d : ℕ} {A : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (haff : AffineIndependent ℝ (fun a : A => (a : Fin d → ℝ)))
    (hG : IsReducedMediatedGraph Set.univ A G)
    (η₀ : (Fin d → ℝ) → ℝ) (hη₀ : ∀ a ∈ A, 0 ≤ η₀ a) :
    let η : (Fin d → ℝ) → ℝ := fun v =>
      if hv : v ∈ G.vertices \ A then
        ∏ a ∈ A, (η₀ a) ^ (laplacianWeight G A ⟨v, hv⟩ a)
      else η₀ v
    (∀ v ∈ G.vertices, 0 ≤ η v) ∧
    (∀ a ∈ A, η a = η₀ a) ∧
    (∀ v ∈ G.vertices \ A, (η v) ^ 2 = ∏ w ∈ G.outNeighbors v, η w) := by
  classical
  have hmed := (isReducedMediatedGraph_iff.mp hG).1
  intro η
  have hη_eq : ∀ u ∈ G.vertices, η u = ∏ a ∈ A, (η₀ a) ^ (extLapWeight G A u a) := by
    intro u hu
    by_cases huA : u ∈ A
    · have hu_not : u ∉ G.vertices \ A := fun h => (mem_sdiff.mp h).2 huA
      dsimp only [η]
      rw [dite_eq_right_iff.mpr fun h => absurd h hu_not, Finset.prod_eq_single u]
      · simp [extLapWeight, hu_not]
      · intro a _ hau; simp [extLapWeight, hu_not, Ne.symm hau]
      · intro h; exact absurd huA h
    · have hu_sdiff : u ∈ G.vertices \ A := mem_sdiff.mpr ⟨hu, huA⟩
      simp only [η, hu_sdiff, ↓reduceDIte]
      refine Finset.prod_congr rfl fun a ha => ?_
      simp only [extLapWeight, hu_sdiff, ↓reduceDIte]
      rw [lapWeight_eq_laplacianWeight hmed haff ⟨u, hu_sdiff⟩ ha]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [hη_eq v hv]
    exact Finset.prod_nonneg fun a ha => Real.rpow_nonneg (hη₀ a ha) _
  · intro a ha
    have ha_not : a ∉ G.vertices \ A := fun h => (mem_sdiff.mp h).2 ha
    dsimp only [η]
    exact dite_eq_right_iff.mpr fun h => absurd h ha_not
  · intro v hv
    rcases hG.exists_children_pair hv with ⟨w₁, w₂, hw12, hout, _⟩
    have hw₁V : w₁ ∈ G.vertices := G.outNeighbors_subset_vertices v (hout ▸ mem_insert_self _ _)
    have hw₂V : w₂ ∈ G.vertices :=
      G.outNeighbors_subset_vertices v (hout ▸ mem_insert_of_mem (mem_singleton_self _))
    rw [hout, Finset.prod_pair hw12, hη_eq v (mem_sdiff.mp hv).1, hη_eq w₁ hw₁V, hη_eq w₂ hw₂V,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    exact rpow_sq_eq_mul_of_two_mul_eq_add (hη₀ a ha) (extLapWeight_nonneg hmed v a)
      (extLapWeight_nonneg hmed w₁ a) (extLapWeight_nonneg hmed w₂ a)
      (extLapWeight_midpoint hG hv hw12 hout ha)

/-! ### 2. Standard Simplex Vertices and GPCP-to-SOCP Extended Reformulation -/

/-- Standard simplex vertex set $\mathcal{A}_m = \{0, e_1, \ldots, e_m\} \subset \mathbb{R}^m$. -/
noncomputable def stdSimplexVerts (m : ℕ) : Finset (Fin m → ℝ) :=
  insert 0 (Finset.univ.image (fun i : Fin m => Pi.single i (1 : ℝ)))

theorem mem_stdSimplexVerts_iff {m : ℕ} {v : Fin m → ℝ} :
    v ∈ stdSimplexVerts m ↔ v = 0 ∨ ∃ i : Fin m, v = Pi.single i (1 : ℝ) := by
  simp only [stdSimplexVerts, mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩

theorem zero_mem_stdSimplexVerts (m : ℕ) : (0 : Fin m → ℝ) ∈ stdSimplexVerts m :=
  mem_stdSimplexVerts_iff.mpr (Or.inl rfl)

theorem single_mem_stdSimplexVerts {m : ℕ} (i : Fin m) :
    Pi.single i (1 : ℝ) ∈ stdSimplexVerts m :=
  mem_stdSimplexVerts_iff.mpr (Or.inr ⟨i, rfl⟩)

private theorem pi_single_one_injective (m : ℕ) :
    Function.Injective (fun i : Fin m => Pi.single i (1 : ℝ)) := by
  intro i j h
  have hi := congrFun h i
  simp only [Pi.single_eq_same] at hi
  by_contra hne
  rw [Pi.single_eq_of_ne hne] at hi
  norm_num at hi

private theorem zero_ne_pi_single_one {m : ℕ} (i : Fin m) :
    (0 : Fin m → ℝ) ≠ Pi.single i (1 : ℝ) := by
  intro h
  have hi := congrFun h i
  simp at hi

/-- The standard simplex vertex set $\mathcal{A}_m$ has cardinality $m + 1$. -/
theorem stdSimplexVerts_card (m : ℕ) : (stdSimplexVerts m).card = m + 1 := by
  rw [stdSimplexVerts, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (pi_single_one_injective m),
    Finset.card_univ, Fintype.card_fin]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro i h
  exact zero_ne_pi_single_one i h.symm

/-- The standard simplex vertex set $\mathcal{A}_m = \{0, e_1, \ldots, e_m\}$ is affinely
independent in $\mathbb{R}^m$. -/
theorem stdSimplexVerts_affineIndependent (m : ℕ) :
    AffineIndependent ℝ (fun a : stdSimplexVerts m => (a : Fin m → ℝ)) := by
  classical
  rw [affineIndependent_iff]
  intro s w hwsum hwvsub a has
  have hlin : ∑ x ∈ s, w x • x.1 = 0 := by
    simpa [Finset.weightedVSub_eq_linear_combination s hwsum] using hwvsub
  have hsingle : ∀ i : Fin m, ∀ x ∈ s, x.1 = Pi.single i (1 : ℝ) → w x = 0 := by
    intro i x hxs hxeq
    have hi := congrFun hlin i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    have hsum_single : ∑ y ∈ s, w y * y.1 i = w x := by
      rw [Finset.sum_eq_single x]
      · simp [hxeq]
      · intro y _ hyx
        rcases mem_stdSimplexVerts_iff.mp y.2 with hy0 | ⟨j, hyj⟩
        · simp [hy0]
        · have hij : i ≠ j := fun h =>
            hyx (Subtype.ext (by rw [hyj, hxeq, h]))
          rw [hyj, Pi.single_eq_of_ne hij, mul_zero]
      · intro h; exact absurd hxs h
    linarith
  rcases mem_stdSimplexVerts_iff.mp a.2 with ha0 | ⟨i, hai⟩
  · have hsum_zero : ∑ y ∈ s, w y = w a := by
      rw [Finset.sum_eq_single a]
      · intro y hys hya
        rcases mem_stdSimplexVerts_iff.mp y.2 with hy0 | ⟨i, hyi⟩
        · exact absurd (Subtype.ext (hy0.trans ha0.symm)) hya
        · exact hsingle i y hys hyi
      · intro h; exact absurd has h
    linarith
  · exact hsingle i a has hai

private theorem sum_stdSimplexVerts {m : ℕ} (f : (Fin m → ℝ) → ℝ) :
    ∑ a ∈ stdSimplexVerts m, f a = f 0 + ∑ i : Fin m, f (Pi.single i 1) := by
  have hnot0 : (0 : Fin m → ℝ) ∉ Finset.univ.image (fun i : Fin m => Pi.single i (1 : ℝ)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h; exact zero_ne_pi_single_one i h.symm
  rw [stdSimplexVerts, Finset.sum_insert hnot0,
    Finset.sum_image (fun a _ b _ h => pi_single_one_injective m h)]

private theorem prod_stdSimplexVerts {m : ℕ} (f : (Fin m → ℝ) → ℝ) :
    ∏ a ∈ stdSimplexVerts m, f a = f 0 * ∏ i : Fin m, f (Pi.single i 1) := by
  have hnot0 : (0 : Fin m → ℝ) ∉ Finset.univ.image (fun i : Fin m => Pi.single i (1 : ℝ)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h; exact zero_ne_pi_single_one i h.symm
  rw [stdSimplexVerts, Finset.prod_insert hnot0,
    Finset.prod_image (fun a _ b _ h => pi_single_one_injective m h)]

private theorem laplacianWeight_stdSimplex {m : ℕ} {G : GeoDigraph m}
    (hG : IsMediatedGraph Set.univ (stdSimplexVerts m) G)
    {v : Fin m → ℝ} (hv : v ∈ G.vertices \ stdSimplexVerts m) :
    (∀ i : Fin m, laplacianWeight G (stdSimplexVerts m) ⟨v, hv⟩ (Pi.single i 1) = v i) ∧
    laplacianWeight G (stdSimplexVerts m) ⟨v, hv⟩ 0 = 1 - ∑ i : Fin m, v i := by
  have hcoord : ∀ i : Fin m,
      laplacianWeight G (stdSimplexVerts m) ⟨v, hv⟩ (Pi.single i 1) = v i := by
    intro i
    have hv_eq := congrFun (sum_laplacianWeight_smul_eq hG ⟨v, hv⟩) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv_eq
    rw [sum_stdSimplexVerts] at hv_eq
    rw [Pi.zero_apply, mul_zero, zero_add, Finset.sum_eq_single i] at hv_eq
    · simpa using hv_eq
    · intro j _ hji; rw [Pi.single_eq_of_ne (Ne.symm hji), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨hcoord, ?_⟩
  have hsum1 := sum_laplacianWeight_eq_one hG ⟨v, hv⟩
  rw [sum_stdSimplexVerts] at hsum1
  simp_rw [hcoord] at hsum1
  linarith

private theorem prod_stdSimplex_weights {m : ℕ} {G : GeoDigraph m}
    (hG : IsMediatedGraph Set.univ (stdSimplexVerts m) G)
    (η : (Fin m → ℝ) → ℝ) {v : Fin m → ℝ} (hv : v ∈ G.vertices) :
    (if hv' : v ∈ G.vertices \ stdSimplexVerts m then
      ∏ a ∈ stdSimplexVerts m, (η a) ^ (laplacianWeight G (stdSimplexVerts m) ⟨v, hv'⟩ a)
    else η v) =
    (η 0) ^ (1 - ∑ i : Fin m, v i) * ∏ i : Fin m, (η (Pi.single i 1)) ^ (v i) := by
  by_cases hv' : v ∈ G.vertices \ stdSimplexVerts m
  · simp only [hv', ↓reduceDIte]
    have hwt := laplacianWeight_stdSimplex hG hv'
    rw [prod_stdSimplexVerts, hwt.2]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [hwt.1 i]
  · simp only [hv', ↓reduceDIte]
    have hvA : v ∈ stdSimplexVerts m := by
      by_contra h; exact hv' (mem_sdiff.mpr ⟨hv, h⟩)
    rcases mem_stdSimplexVerts_iff.mp hvA with rfl | ⟨i₀, rfl⟩
    · simp
    · have hsum : ∑ i : Fin m, (Pi.single i₀ (1 : ℝ) : Fin m → ℝ) i = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hji; exact Pi.single_eq_of_ne (M := fun _ : Fin m => ℝ) hji (1 : ℝ)
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum, sub_self, Real.rpow_zero, one_mul, Finset.prod_eq_single i₀]
      · simp
      · intro j _ hji
        rw [Pi.single_eq_of_ne (M := fun _ : Fin m => ℝ) hji (1 : ℝ), Real.rpow_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h

private theorem mul_rpow_sub_one_eq_rpow {a p : ℝ} (ha : 0 ≤ a) (hp : 1 ≤ p) :
    a * a ^ (p - 1) = a ^ p := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · conv_lhs => arg 1; rw [← Real.rpow_one a]
    rw [← Real.rpow_add hpos]
    congr 1; ring

/-- Exact equivalence between a Generalized Power Cone constraint
$\|x\|_p \le \prod_{j=1}^{m+1} z_j^{\alpha_j}$ and its extended SOCP reformulation built from
reduced mediated graphs $G_p \in \mathcal{M}_{\mathcal{A}_1}(\{1/p\})$ and
$G_\alpha \in \mathcal{M}_{\mathcal{A}_m}(\{(\alpha_1, \ldots, \alpha_m)\})$ (Section 2.1;
correcting the display typos $\sum_{j=1}^d t_j$ to $\sum_{j=1}^n t_j$ and $\xi_{j\beta_p} = x_j$
to $\xi_{j\beta_p} = |x_j|$ for general $x \in \mathbb{R}^n$ under $\xi \ge 0$). -/
theorem gpcp_iff_socp_reformulation {n m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (α : Fin (m + 1) → ℝ) (hα_sum : ∑ j, α j = 1)
    {G_p : GeoDigraph 1} {G_α : GeoDigraph m}
    (hGp : InReducedMediatedFamily Set.univ (stdSimplexVerts 1) {![1 / p]} G_p)
    (hGα : InReducedMediatedFamily Set.univ (stdSimplexVerts m)
      {fun i : Fin m => α i.castSucc} G_α)
    (x : Fin n → ℝ) (z : Fin (m + 1) → ℝ) (hz : ∀ j, 0 ≤ z j) :
    let β_p : Fin 1 → ℝ := ![1 / p]
    let β_α : Fin m → ℝ := fun i => α i.castSucc
    (∑ j : Fin n, |x j| ^ p) ^ (1 / p) ≤ ∏ j : Fin (m + 1), (z j) ^ (α j) ↔
    ∃ (t : Fin n → ℝ) (ξ : Fin n → (Fin 1 → ℝ) → ℝ) (η : (Fin m → ℝ) → ℝ),
      (∀ j, 0 ≤ t j) ∧
      (∀ j, ∀ v ∈ G_p.vertices, 0 ≤ ξ j v) ∧
      (∀ v ∈ G_α.vertices, 0 ≤ η v) ∧
      (∑ j : Fin n, t j ≤ η β_α) ∧
      (∀ j, ξ j β_p = |x j| ∧ ξ j ![1] = t j ∧ ξ j ![0] = η β_α) ∧
      (∀ i : Fin m, η (Pi.single i 1) = z i.castSucc) ∧
      (η 0 = z (Fin.last m)) ∧
      (∀ j, ∀ v ∈ G_p.vertices \ stdSimplexVerts 1,
        (ξ j v) ^ 2 ≤ ∏ u ∈ G_p.outNeighbors v, ξ j u) ∧
      (∀ v ∈ G_α.vertices \ stdSimplexVerts m,
        (η v) ^ 2 ≤ ∏ u ∈ G_α.outNeighbors v, η u) := by
  classical
  intro β_p β_α
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hGp_red := (inReducedMediatedFamily_iff.mp hGp).1
  have hGp_med := (isReducedMediatedGraph_iff.mp hGp_red).1
  have hβp_mem : β_p ∈ G_p.vertices :=
    (inReducedMediatedFamily_iff.mp hGp).2 (mem_singleton_self β_p)
  have hGα_red := (inReducedMediatedFamily_iff.mp hGα).1
  have hGα_med := (isReducedMediatedGraph_iff.mp hGα_red).1
  have hβα_mem : β_α ∈ G_α.vertices :=
    (inReducedMediatedFamily_iff.mp hGα).2 (mem_singleton_self β_α)
  have hzero1 : (0 : Fin 1 → ℝ) = ![(0 : ℝ)] := by ext i; fin_cases i; simp
  have hsingle1 : Pi.single (0 : Fin 1) (1 : ℝ) = ![(1 : ℝ)] := by ext i; fin_cases i; simp
  have hlast_α : 1 - ∑ i : Fin m, β_α i = α (Fin.last m) := by
    have h := Fin.sum_univ_castSucc α
    linarith
  have hprod_Z : ∀ η : (Fin m → ℝ) → ℝ,
      (∀ i : Fin m, η (Pi.single i 1) = z i.castSucc) → η 0 = z (Fin.last m) →
      (η 0) ^ (1 - ∑ i : Fin m, β_α i) * ∏ i : Fin m, (η (Pi.single i 1)) ^ (β_α i) =
      ∏ j : Fin (m + 1), (z j) ^ (α j) := by
    intro η hηi hη0
    rw [hlast_α, hη0, Fin.prod_univ_castSucc, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [hηi i]
  constructor
  · intro hgpcp
    let Z : ℝ := ∏ j : Fin (m + 1), (z j) ^ (α j)
    have hZ_nn : 0 ≤ Z := Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hz j) _
    let η₀ : (Fin m → ℝ) → ℝ := fun a =>
      if h : ∃ i : Fin m, a = Pi.single i (1 : ℝ) then z h.choose.castSucc else z (Fin.last m)
    have hη₀_nn : ∀ a ∈ stdSimplexVerts m, 0 ≤ η₀ a := by
      intro a _; simp only [η₀]; split_ifs <;> exact hz _
    have hη₀_zero : η₀ 0 = z (Fin.last m) := by
      have hno : ¬ ∃ i : Fin m, (0 : Fin m → ℝ) = Pi.single i (1 : ℝ) := by
        rintro ⟨i, hi⟩; exact zero_ne_pi_single_one i hi
      simp [η₀, hno]
    have hη₀_single : ∀ i : Fin m, η₀ (Pi.single i 1) = z i.castSucc := by
      intro i
      have hex : ∃ k : Fin m, (Pi.single i (1 : ℝ) : Fin m → ℝ) = Pi.single k (1 : ℝ) := ⟨i, rfl⟩
      simp only [η₀, hex, ↓reduceDIte]
      have heq : hex.choose = i := (pi_single_one_injective m hex.choose_spec).symm
      rw [heq]
    let η : (Fin m → ℝ) → ℝ := fun v =>
      if hv : v ∈ G_α.vertices \ stdSimplexVerts m then
        ∏ a ∈ stdSimplexVerts m, (η₀ a) ^ (laplacianWeight G_α (stdSimplexVerts m) ⟨v, hv⟩ a)
      else η₀ v
    have hη_ach :=
      mediated_geom_mean_achieve (stdSimplexVerts_affineIndependent m) hGα_red η₀ hη₀_nn
    have hη_βα : η β_α = Z := by
      have h1 := prod_stdSimplex_weights hGα_med η₀ hβα_mem
      have h2 := hprod_Z η₀ hη₀_single hη₀_zero
      simpa [η, Z] using h1.trans h2
    have hsum_le_Zp : ∑ j : Fin n, |x j| ^ p ≤ Z ^ p := by
      have hsum_nn : 0 ≤ ∑ j : Fin n, |x j| ^ p :=
        Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hgpcp hp_pos.le
      rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp_ne, Real.rpow_one] at hpow
      exact hpow
    let t : Fin n → ℝ := fun j => if Z = 0 then 0 else |x j| ^ p / Z ^ (p - 1)
    have ht_nn : ∀ j, 0 ≤ t j := by
      intro j; simp only [t]; split_ifs
      · exact le_rfl
      · exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hZ_nn _)
    have ht_sum : ∑ j : Fin n, t j ≤ η β_α := by
      rw [hη_βα]
      by_cases hZ0 : Z = 0
      · simp [t, hZ0]
      · have hZpos : 0 < Z := lt_of_le_of_ne hZ_nn (Ne.symm hZ0)
        have hZpm1 : 0 < Z ^ (p - 1) := Real.rpow_pos_of_pos hZpos _
        simp only [t, hZ0, ↓reduceIte, ← Finset.sum_div]
        rw [div_le_iff₀ hZpm1, mul_rpow_sub_one_eq_rpow hZ_nn hp]
        exact hsum_le_Zp
    let ξ₀ : Fin n → (Fin 1 → ℝ) → ℝ := fun j a => if a = ![(1 : ℝ)] then t j else Z
    have hξ₀_nn : ∀ j, ∀ a ∈ stdSimplexVerts 1, 0 ≤ ξ₀ j a := by
      intro j a _; simp only [ξ₀]; split_ifs
      · exact ht_nn j
      · exact hZ_nn
    let ξ : Fin n → (Fin 1 → ℝ) → ℝ := fun j v =>
      if hv : v ∈ G_p.vertices \ stdSimplexVerts 1 then
        ∏ a ∈ stdSimplexVerts 1, (ξ₀ j a) ^ (laplacianWeight G_p (stdSimplexVerts 1) ⟨v, hv⟩ a)
      else ξ₀ j v
    have hξ_ach : ∀ j, (∀ v ∈ G_p.vertices, 0 ≤ ξ j v) ∧
        (∀ a ∈ stdSimplexVerts 1, ξ j a = ξ₀ j a) ∧
        (∀ v ∈ G_p.vertices \ stdSimplexVerts 1, (ξ j v) ^ 2 = ∏ u ∈ G_p.outNeighbors v, ξ j u) :=
      fun j => mediated_geom_mean_achieve (stdSimplexVerts_affineIndependent 1) hGp_red
        (ξ₀ j) (hξ₀_nn j)
    have h01 : (![(0 : ℝ)] : Fin 1 → ℝ) ≠ ![(1 : ℝ)] := by
      intro h; have := congrFun h 0; norm_num at this
    refine ⟨t, ξ, η, ht_nn, fun j => (hξ_ach j).1, hη_ach.1, ht_sum, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      refine ⟨?_, ?_, ?_⟩
      · have h1 := prod_stdSimplex_weights hGp_med (ξ₀ j) hβp_mem
        simp only [Fin.sum_univ_one, Fin.prod_univ_one, hzero1, hsingle1] at h1
        have hβp_val : ξ j β_p = Z ^ (1 - 1 / p) * (t j) ^ (1 / p) := by
          simpa [ξ, ξ₀, h01, β_p] using h1
        rw [hβp_val]
        by_cases hZ0 : Z = 0
        · have hx0 : |x j| = 0 := by
            rw [hZ0, Real.zero_rpow hp_ne] at hsum_le_Zp
            have hj_le : |x j| ^ p ≤ 0 :=
              (Finset.single_le_sum (f := fun k => |x k| ^ p)
                (fun k _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ j)).trans hsum_le_Zp
            have hj_eq : |x j| ^ p = 0 := le_antisymm hj_le (Real.rpow_nonneg (abs_nonneg _) _)
            by_contra hne
            have : 0 < |x j| ^ p :=
              Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _
            linarith
          simp only [t, hZ0, ↓reduceIte, hx0]
          rw [Real.zero_rpow (one_div_ne_zero hp_ne), mul_zero]
        · have hZpos : 0 < Z := lt_of_le_of_ne hZ_nn (Ne.symm hZ0)
          simp only [t, hZ0, ↓reduceIte]
          rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hZ_nn _),
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hZ_nn,
            mul_one_div_cancel hp_ne, Real.rpow_one]
          have hexp : (p - 1) * (1 / p) = 1 - 1 / p := by field_simp [hp_ne]
          rw [hexp, mul_div_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hZpos _))]
      · have h := (hξ_ach j).2.1 ![(1 : ℝ)] (hsingle1 ▸ single_mem_stdSimplexVerts 0)
        simpa [ξ₀] using h
      · have h := (hξ_ach j).2.1 ![(0 : ℝ)] (hzero1 ▸ zero_mem_stdSimplexVerts 1)
        simpa [ξ₀, h01, hη_βα] using h
    · intro i
      exact (hη_ach.2.1 (Pi.single i 1) (single_mem_stdSimplexVerts i)).trans (hη₀_single i)
    · exact (hη_ach.2.1 0 (zero_mem_stdSimplexVerts m)).trans hη₀_zero
    · intro j v hv; exact le_of_eq ((hξ_ach j).2.2 v hv)
    · intro v hv; exact le_of_eq (hη_ach.2.2 v hv)
  · rintro ⟨t, ξ, η, ht_nn, hξ_nn, hη_nn, ht_sum, hξ_bd, hη_single, hη_zero, hξ_sq, hη_sq⟩
    have hη_le : η β_α ≤ ∏ j : Fin (m + 1), (z j) ^ (α j) := by
      have h1 : η β_α ≤ if hv : β_α ∈ G_α.vertices \ stdSimplexVerts m then
          ∏ a ∈ stdSimplexVerts m, (η a) ^ (laplacianWeight G_α (stdSimplexVerts m) ⟨β_α, hv⟩ a)
        else η β_α := by
        split_ifs with hv
        · exact mediated_geom_mean_le (stdSimplexVerts_affineIndependent m) hGα_red η hη_nn hη_sq hv
        · exact le_rfl
      rw [prod_stdSimplex_weights hGα_med η hβα_mem, hprod_Z η hη_single hη_zero] at h1
      exact h1
    have hη_βα_nn : 0 ≤ η β_α := hη_nn β_α hβα_mem
    have hxj_le : ∀ j : Fin n, |x j| ^ p ≤ t j * (η β_α) ^ (p - 1) := by
      intro j
      have h1 : ξ j β_p ≤ if hv : β_p ∈ G_p.vertices \ stdSimplexVerts 1 then
          ∏ a ∈ stdSimplexVerts 1,
            (ξ j a) ^ (laplacianWeight G_p (stdSimplexVerts 1) ⟨β_p, hv⟩ a)
        else ξ j β_p := by
        split_ifs with hv
        · exact mediated_geom_mean_le (stdSimplexVerts_affineIndependent 1) hGp_red
            (ξ j) (hξ_nn j) (hξ_sq j) hv
        · exact le_rfl
      rw [prod_stdSimplex_weights hGp_med (ξ j) hβp_mem] at h1
      simp only [Fin.sum_univ_one, Fin.prod_univ_one, hzero1, hsingle1, β_p,
        Matrix.cons_val_zero] at h1
      rw [(hξ_bd j).1, (hξ_bd j).2.1, (hξ_bd j).2.2] at h1
      have hpow := Real.rpow_le_rpow (abs_nonneg (x j)) h1 hp_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg hη_βα_nn _) (Real.rpow_nonneg (ht_nn j) _),
        ← Real.rpow_mul hη_βα_nn, ← Real.rpow_mul (ht_nn j),
        one_div_mul_cancel hp_ne, Real.rpow_one] at hpow
      have hexp : (1 - 1 / p) * p = p - 1 := by field_simp [hp_ne]
      rw [hexp, mul_comm] at hpow
      exact hpow
    have hsum_le : ∑ j : Fin n, |x j| ^ p ≤ (η β_α) ^ p := by
      calc
        ∑ j : Fin n, |x j| ^ p ≤ ∑ j : Fin n, t j * (η β_α) ^ (p - 1) :=
          Finset.sum_le_sum fun j _ => hxj_le j
        _ = (∑ j : Fin n, t j) * (η β_α) ^ (p - 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ η β_α * (η β_α) ^ (p - 1) :=
          mul_le_mul_of_nonneg_right ht_sum (Real.rpow_nonneg hη_βα_nn _)
        _ = (η β_α) ^ p := mul_rpow_sub_one_eq_rpow hη_βα_nn hp
    have hsum_nn : 0 ≤ ∑ j : Fin n, |x j| ^ p :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
    calc
      (∑ j : Fin n, |x j| ^ p) ^ (1 / p)
          ≤ ((η β_α) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hsum_nn hsum_le (one_div_nonneg.mpr hp_pos.le)
      _ = η β_α := by
        rw [← Real.rpow_mul hη_βα_nn, mul_one_div_cancel hp_ne, Real.rpow_one]
      _ ≤ ∏ j : Fin (m + 1), (z j) ^ (α j) := hη_le

/-- Exact SOC constraint count for the GPCP-to-SOCP extended reformulation (Section 2.1):
$n(|V_p| - 2) + |V_\alpha| - (m + 1)$. -/
theorem gpcp_socp_constraint_count {n m : ℕ} {p : ℝ} {α : Fin (m + 1) → ℝ}
    {G_p : GeoDigraph 1} {G_α : GeoDigraph m}
    (hGp : InReducedMediatedFamily Set.univ (stdSimplexVerts 1) {![1 / p]} G_p)
    (hGα : InReducedMediatedFamily Set.univ (stdSimplexVerts m)
      {fun i : Fin m => α i.castSucc} G_α) :
    n * (G_p.vertices \ stdSimplexVerts 1).card + (G_α.vertices \ stdSimplexVerts m).card =
      n * (G_p.vertices.card - 2) + (G_α.vertices.card - (m + 1)) := by
  have hsub_p : stdSimplexVerts 1 ⊆ G_p.vertices :=
    (isMediatedGraph_iff.mp (isReducedMediatedGraph_iff.mp
      (inReducedMediatedFamily_iff.mp hGp).1).1).2.1
  have hsub_α : stdSimplexVerts m ⊆ G_α.vertices :=
    (isMediatedGraph_iff.mp (isReducedMediatedGraph_iff.mp
      (inReducedMediatedFamily_iff.mp hGα).1).1).2.1
  rw [Finset.card_sdiff_of_subset hsub_p, Finset.card_sdiff_of_subset hsub_α,
    stdSimplexVerts_card 1, stdSimplexVerts_card m]

end Papers.arxiv_2502_03288
