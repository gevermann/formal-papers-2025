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

public import Papers.arxiv_2502_03288.Properties
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Laplacian Inverse-Positivity, Convex Hull, and Rationality (`arXiv:2502.03288`, Section 1.2)

This module formalizes:
- Property 1.1(vii) (`prop:laplacian`, Reznick 1989 Lemma 4.3): invertibility and entrywise
  nonnegativity of $(L^+(G)_{V \setminus \mathcal{A}})^{-1}$ for any $\mathcal{A}$-mediated graph.
- Explicit barycentric weights `laplacianWeight` expressing every $v \in V \setminus \mathcal{A}$
  as a rational convex combination of $\mathcal{A}$.
- Property 1.1(v) (`prop:chull`): $V \subseteq \mathrm{conv}(\mathcal{A})$.
- Property 1.1(vi) (`prop:last`): $\deg^-(a) \ge 1$ for all $a \in \mathcal{A}$ whenever
  $\mathcal{A}$ is affinely independent ($|\mathcal{A}| \ge 2$) and
  $V \cap \mathrm{conv}(\mathcal{A})^\circ \neq \emptyset$.
- Rationality of all vertices in an $\mathcal{A}$-mediated graph and finiteness of
  $\mathrm{conv}(\mathcal{A}) \cap \mathbb{Z}^d$.
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-! ### Property 1.1(vii): Inverse-Positivity of the Principal Out-Laplacian Submatrix -/

private theorem laplacianSubmatrix_mulVec_apply {d : ℕ} (G : GeoDigraph d)
    (A : Finset (Fin d → ℝ)) (x : ↑(G.vertices \ A) → ℝ) (u : ↑(G.vertices \ A)) :
    (G.laplacianSubmatrix A).mulVec x u =
      (G.outDeg u.1 : ℝ) * x u -
        ∑ v : ↑(G.vertices \ A),
          @ite ℝ (G.digraph.Adj u.1 v.1) (Classical.propDecidable _) (x v) 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, GeoDigraph.laplacianSubmatrix_apply,
    GeoDigraph.adjMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp [ite_mul, zero_mul]
  · refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp

/-- Key $M$-matrix maximum principle for $L^+(G)_{V \setminus \mathcal{A}}$: if
$L^+(G)_{V \setminus \mathcal{A}} x \ge 0$ entrywise, then $x \ge 0$ entrywise. -/
theorem laplacianSubmatrix_nonneg_of_mulVec_nonneg {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} (hG : IsMediatedGraph M A G)
    (x : ↑(G.vertices \ A) → ℝ)
    (hx : ∀ u : ↑(G.vertices \ A), 0 ≤ (G.laplacianSubmatrix A).mulVec x u) :
    ∀ u : ↑(G.vertices \ A), 0 ≤ x u := by
  classical
  have hG' := isMediatedGraph_iff.mp hG
  by_contra hneg
  push Not at hneg
  rcases hneg with ⟨u₀, hu₀⟩
  have huniv : (Finset.univ : Finset ↑(G.vertices \ A)).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  obtain ⟨umin, _, humin⟩ := Finset.exists_min_image Finset.univ x huniv
  have hm_neg : x umin < 0 := lt_of_le_of_lt (humin u₀ (Finset.mem_univ u₀)) hu₀
  let m := x umin
  let U : Finset (Fin d → ℝ) :=
    (G.vertices \ A).filter (fun v => ∃ hv : v ∈ G.vertices \ A, x ⟨v, hv⟩ = m)
  have hU_nonempty : U.Nonempty := ⟨umin.1, mem_filter.mpr ⟨umin.2, umin.2, rfl⟩⟩
  have hU_sub : U ⊆ G.vertices \ A := Finset.filter_subset _ _
  have hU_med : IsMediatedGraph M ∅ (G.induceSub U) := by
    rw [isMediatedGraph_iff]
    refine ⟨?_, Finset.empty_subset _, ?_⟩
    · intro v hv
      rw [GeoDigraph.induceSub_vertices] at hv
      exact hG'.1 (mem_sdiff.mp (hU_sub hv)).1
    · intro v hv
      rw [GeoDigraph.induceSub_vertices] at hv
      have hvU : v ∈ U := (mem_sdiff.mp hv).1
      rcases mem_filter.mp hvU with ⟨hv_sdiff, _, hxv⟩
      have hrow : 0 ≤ (G.laplacianSubmatrix A).mulVec x ⟨v, hv_sdiff⟩ := hx ⟨v, hv_sdiff⟩
      rw [laplacianSubmatrix_mulVec_apply] at hrow
      let S_in : Finset ↑(G.vertices \ A) :=
        Finset.univ.filter (fun w => G.digraph.Adj v w.1)
      have hsum_eq :
          ∑ w : ↑(G.vertices \ A),
            @ite ℝ (G.digraph.Adj v w.1) (Classical.propDecidable _) (x w) 0 =
          ∑ w ∈ S_in, x w := by
        rw [← Finset.sum_filter]
      rw [hsum_eq, hxv] at hrow
      have hcard_le : S_in.card ≤ G.outDeg v := by
        rw [GeoDigraph.outDeg_def]
        refine Finset.card_le_card_of_injOn (fun w => w.1) ?_ ?_
        · intro w hw
          exact G.mem_outNeighbors_iff.mpr (mem_filter.mp hw).2
        · intro w₁ _ w₂ _ h
          exact Subtype.ext h
      have hsum_ge : (S_in.card : ℝ) * m ≤ ∑ w ∈ S_in, x w := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun w _ => humin w (Finset.mem_univ w)
      have hdeg_le : (G.outDeg v : ℝ) * m ≤ (S_in.card : ℝ) * m := by
        have hcast : (S_in.card : ℝ) ≤ (G.outDeg v : ℝ) := Nat.cast_le.mpr hcard_le
        nlinarith
      have hcard_eq_real : (S_in.card : ℝ) * m = (G.outDeg v : ℝ) * m := by linarith
      have hcard_eq : S_in.card = G.outDeg v := by
        have h1 : (S_in.card : ℝ) = (G.outDeg v : ℝ) :=
          mul_right_cancel₀ (ne_of_lt hm_neg) hcard_eq_real
        exact Nat.cast_injective h1
      have hsum_eq_m : ∑ w ∈ S_in, x w = (S_in.card : ℝ) * m := by linarith
      have hall_m : ∀ w ∈ S_in, x w = m := by
        intro w hw
        by_contra hne
        have hgt : m < x w := lt_of_le_of_ne (humin w (Finset.mem_univ w)) (Ne.symm hne)
        have hstrict : ∑ z ∈ S_in, m < ∑ z ∈ S_in, x z :=
          Finset.sum_lt_sum (fun z _ => humin z (Finset.mem_univ z)) ⟨w, hw, hgt⟩
        rw [Finset.sum_const, nsmul_eq_mul] at hstrict
        linarith
      have hall_in_U : ∀ w ∈ G.outNeighbors v, w ∈ U := by
        intro w hw
        have hmap_sub : S_in.image Subtype.val ⊆ G.outNeighbors v := by
          intro y hy
          rcases mem_image.mp hy with ⟨z, hz, rfl⟩
          exact G.mem_outNeighbors_iff.mpr (mem_filter.mp hz).2
        have hmap_card : (S_in.image Subtype.val).card = (G.outNeighbors v).card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, ← GeoDigraph.outDeg_def,
            hcard_eq]
        have hmap_eq : S_in.image Subtype.val = G.outNeighbors v :=
          Finset.eq_of_subset_of_card_le hmap_sub hmap_card.ge
        rw [← hmap_eq] at hw
        rcases mem_image.mp hw with ⟨z, hz, rfl⟩
        exact mem_filter.mpr ⟨z.2, z.2, hall_m z hz⟩
      have hout_ind : (G.induceSub U).outNeighbors v = G.outNeighbors v := by
        ext w
        rw [(G.induceSub U).mem_outNeighbors_iff, GeoDigraph.induceSub_adj,
          G.mem_outNeighbors_iff]
        exact ⟨fun h => h.2.2, fun h => ⟨hvU, hall_in_U w (G.mem_outNeighbors_iff.mpr h), h⟩⟩
      rw [hout_ind]
      exact hG'.2.2 v hv_sdiff
  have hempty : G.induceSub U = GeoDigraph.empty d :=
    isMediatedGraph_empty_iff.mp hU_med
  have hU_empty : U = ∅ := by
    have := congrArg GeoDigraph.vertices hempty
    simpa using this
  exact hU_nonempty.ne_empty hU_empty

/-- Property 1.1(vii), part 1 (`prop:laplacian`): The principal submatrix
$L^+(G)_{V \setminus \mathcal{A}}$ of any $\mathcal{A}$-mediated graph is invertible. -/
theorem laplacianSubmatrix_isUnit {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsMediatedGraph M A G) :
    IsUnit (G.laplacianSubmatrix A).det := by
  classical
  have hinj : Function.Injective (G.laplacianSubmatrix A).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hpos : ∀ u, 0 ≤ x u :=
      laplacianSubmatrix_nonneg_of_mulVec_nonneg hG x (fun u => by
        change 0 ≤ (G.laplacianSubmatrix A).mulVecLin x u
        rw [hx]; rfl)
    have hneg : ∀ u, 0 ≤ (-x) u :=
      laplacianSubmatrix_nonneg_of_mulVec_nonneg hG (-x) (fun u => by
        change 0 ≤ (G.laplacianSubmatrix A).mulVecLin (-x) u
        rw [map_neg, hx, neg_zero]; rfl)
    ext u
    have h1 := hpos u
    have h2 := hneg u
    simp only [Pi.neg_apply, Pi.zero_apply] at h2 ⊢
    linarith
  have hdet_ne : (G.laplacianSubmatrix A).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have : v = 0 := hinj (by simpa [Matrix.mulVecLin_apply] using hv_ker)
    exact hv_ne this
  exact isUnit_iff_ne_zero.mpr hdet_ne

/-- Property 1.1(vii), part 2 (`prop:laplacian`): Every entry of
$(L^+(G)_{V \setminus \mathcal{A}})^{-1}$ is nonnegative. -/
theorem laplacianSubmatrix_inv_nonneg {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsMediatedGraph M A G)
    (u v : ↑(G.vertices \ A)) :
    0 ≤ (G.laplacianSubmatrix A)⁻¹ u v := by
  classical
  have hunit : IsUnit (G.laplacianSubmatrix A).det := laplacianSubmatrix_isUnit hG
  let col : ↑(G.vertices \ A) → ℝ := fun w => (G.laplacianSubmatrix A)⁻¹ w v
  have hmul : (G.laplacianSubmatrix A).mulVec col = Pi.single v (1 : ℝ) := by
    ext w
    have hinv : (G.laplacianSubmatrix A) * (G.laplacianSubmatrix A)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hunit
    have hent := congrFun (congrFun hinv w) v
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, col, Matrix.one_apply,
      Pi.single_apply, eq_comm] using hent
  have hnonneg : ∀ w, 0 ≤ (G.laplacianSubmatrix A).mulVec col w := by
    intro w
    rw [hmul, Pi.single_apply]
    split_ifs <;> norm_num
  exact laplacianSubmatrix_nonneg_of_mulVec_nonneg hG col hnonneg u

/-! ### Explicit Barycentric Representation via $(L^+(G)_{V \setminus \mathcal{A}})^{-1}$ -/

/-- The indicator $1$ if $(u, a)$ is an arc of $G$, else $0$. -/
noncomputable def arcInd {d : ℕ} (G : GeoDigraph d) (u a : Fin d → ℝ) : ℝ :=
  @ite ℝ (G.digraph.Adj u a) (Classical.propDecidable _) 1 0

theorem arcInd_nonneg {d : ℕ} (G : GeoDigraph d) (u a : Fin d → ℝ) :
    0 ≤ arcInd G u a := by
  unfold arcInd
  split_ifs <;> norm_num

theorem arcInd_eq_zero_of_not_adj {d : ℕ} (G : GeoDigraph d) {u a : Fin d → ℝ}
    (h : ¬G.digraph.Adj u a) : arcInd G u a = 0 := by
  simp [arcInd, h]

theorem arcInd_eq_one_of_adj {d : ℕ} (G : GeoDigraph d) {u a : Fin d → ℝ}
    (h : G.digraph.Adj u a) : arcInd G u a = 1 := by
  simp [arcInd, h]

/-- The Laplacian-induced weight of a base point $a \in \mathcal{A}$ for a mediated vertex
$v \in V \setminus \mathcal{A}$:
$w_v(a) = \sum_{u \in V \setminus \mathcal{A}} (L^+(G)_{V \setminus \mathcal{A}})^{-1}_{vu}
\cdot \mathrm{Adj}(G)_{ua}$. -/
noncomputable def laplacianWeight {d : ℕ} (G : GeoDigraph d) (A : Finset (Fin d → ℝ))
    (v : ↑(G.vertices \ A)) (a : Fin d → ℝ) : ℝ :=
  ∑ u : ↑(G.vertices \ A), (G.laplacianSubmatrix A)⁻¹ v u * arcInd G u.1 a

theorem laplacianWeight_nonneg {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsMediatedGraph M A G)
    (v : ↑(G.vertices \ A)) (a : Fin d → ℝ) :
    0 ≤ laplacianWeight G A v a :=
  Finset.sum_nonneg fun u _ =>
    mul_nonneg (laplacianSubmatrix_inv_nonneg hG v u) (arcInd_nonneg G u.1 a)

/-- Row-sum identity: for every finite geometric digraph $G$, finite set $\mathcal{A}$, and
$u \in V \setminus \mathcal{A}$,
$\sum_{w \in V \setminus \mathcal{A}} L^+(G)_{uw} = \sum_{a \in \mathcal{A}}
\mathrm{Adj}(G)_{ua}$. -/
theorem sum_laplacianSubmatrix_eq_base_outDeg {d : ℕ}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (u : ↑(G.vertices \ A)) :
    ∑ w : ↑(G.vertices \ A), G.laplacianSubmatrix A u w =
      ∑ a ∈ A, arcInd G u.1 a := by
  classical
  have hrow : ∑ w : ↑(G.vertices \ A), G.laplacianSubmatrix A u w =
      (G.outDeg u.1 : ℝ) -
        ∑ w : ↑(G.vertices \ A),
          @ite ℝ (G.digraph.Adj u.1 w.1) (Classical.propDecidable _) 1 0 := by
    have h1 := laplacianSubmatrix_mulVec_apply G A (fun _ => (1 : ℝ)) u
    simpa [Matrix.mulVec, dotProduct] using h1
  rw [hrow]
  have hpart : (G.outNeighbors u.1) =
      (G.outNeighbors u.1 \ A) ∪ (G.outNeighbors u.1 ∩ A) := by
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  have hdisj : Disjoint (G.outNeighbors u.1 \ A) (G.outNeighbors u.1 ∩ A) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ => (mem_sdiff.mp hx₁).2 (mem_inter.mp hx₂).2
  have hcard_split : G.outDeg u.1 =
      (G.outNeighbors u.1 \ A).card + (G.outNeighbors u.1 ∩ A).card := by
    rw [GeoDigraph.outDeg_def, ← Finset.card_union_of_disjoint hdisj, ← hpart]
  have hc1 :
      ∑ w : ↑(G.vertices \ A),
        @ite ℝ (G.digraph.Adj u.1 w.1) (Classical.propDecidable _) 1 0 =
      ((G.outNeighbors u.1 \ A).card : ℝ) := by
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_filter] at hw
      exact mem_sdiff.mpr ⟨G.mem_outNeighbors_iff.mpr hw.2, (mem_sdiff.mp w.2).2⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      rcases mem_sdiff.mp hw with ⟨hw_out, hw_notA⟩
      have hw_sdiff : w ∈ G.vertices \ A :=
        mem_sdiff.mpr ⟨G.outNeighbors_subset_vertices u.1 hw_out, hw_notA⟩
      exact ⟨⟨w, hw_sdiff⟩, mem_filter.mpr ⟨Finset.mem_univ _, G.mem_outNeighbors_iff.mp hw_out⟩,
        rfl⟩
  have hc2 : ∑ a ∈ A, arcInd G u.1 a = ((G.outNeighbors u.1 ∩ A).card : ℝ) := by
    unfold arcInd
    rw [Finset.sum_boole]
    congr 2
    ext a
    simp [GeoDigraph.mem_outNeighbors_iff, and_comm]
  rw [hc1, hc2, hcard_split, Nat.cast_add]
  ring

/-- Vector balance identity: for every $u \in V \setminus \mathcal{A}$,
$\sum_{w \in V \setminus \mathcal{A}} L^+(G)_{uw} w = \sum_{a \in \mathcal{A}}
\mathrm{Adj}(G)_{ua} a$. -/
theorem sum_laplacianSubmatrix_smul_eq_base {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} (hG : IsMediatedGraph M A G)
    (u : ↑(G.vertices \ A)) (i : Fin d) :
    ∑ w : ↑(G.vertices \ A), G.laplacianSubmatrix A u w * w.1 i =
      ∑ a ∈ A, arcInd G u.1 a * a i := by
  classical
  have hG' := isMediatedGraph_iff.mp hG
  have hsym : ∑ w ∈ G.outNeighbors u.1, w i = (G.outDeg u.1 : ℝ) * u.1 i := by
    have hbij : ∑ w ∈ G.outNeighbors u.1, (2 * u.1 i - w i) =
        ∑ w ∈ G.outNeighbors u.1, w i := by
      refine Finset.sum_bij (fun w _ => 2 • u.1 - w) ?_ ?_ ?_ ?_
      · intro w hw
        exact (hG'.2.2 u.1 u.2).2 w hw
      · intro w₁ _ w₂ _ h
        ext j
        have hj := congrFun h j
        simp only [Pi.sub_apply, two_nsmul, Pi.add_apply] at hj
        linarith
      · intro w hw
        refine ⟨2 • u.1 - w, (hG'.2.2 u.1 u.2).2 w hw, ?_⟩
        ext j
        simp only [Pi.sub_apply, two_nsmul, Pi.add_apply]
        ring
      · intro w _
        simp only [Pi.sub_apply, two_nsmul, Pi.add_apply]
        ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← GeoDigraph.outDeg_def] at hbij
    linarith
  have hrow := laplacianSubmatrix_mulVec_apply G A (fun w => w.1 i) u
  have hrow' : ∑ w : ↑(G.vertices \ A), G.laplacianSubmatrix A u w * w.1 i =
      (G.outDeg u.1 : ℝ) * u.1 i -
        ∑ w : ↑(G.vertices \ A),
          @ite ℝ (G.digraph.Adj u.1 w.1) (Classical.propDecidable _) (w.1 i) 0 := by
    simpa [Matrix.mulVec, dotProduct] using hrow
  rw [hrow', ← hsym]
  have hpart : (G.outNeighbors u.1) =
      (G.outNeighbors u.1 \ A) ∪ (G.outNeighbors u.1 ∩ A) := by
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  have hdisj : Disjoint (G.outNeighbors u.1 \ A) (G.outNeighbors u.1 ∩ A) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ => (mem_sdiff.mp hx₁).2 (mem_inter.mp hx₂).2
  have hsum_split : ∑ w ∈ G.outNeighbors u.1, w i =
      (∑ w ∈ G.outNeighbors u.1 \ A, w i) + (∑ w ∈ G.outNeighbors u.1 ∩ A, w i) := by
    rw [← Finset.sum_union hdisj, ← hpart]
  rw [hsum_split]
  have hs1 :
      ∑ w : ↑(G.vertices \ A),
        @ite ℝ (G.digraph.Adj u.1 w.1) (Classical.propDecidable _) (w.1 i) 0 =
      ∑ w ∈ G.outNeighbors u.1 \ A, w i := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ ?_
    · intro w hw
      exact mem_sdiff.mpr ⟨G.mem_outNeighbors_iff.mpr (mem_filter.mp hw).2,
        (mem_sdiff.mp w.2).2⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      rcases mem_sdiff.mp hw with ⟨hw_out, hw_notA⟩
      have hw_sdiff : w ∈ G.vertices \ A :=
        mem_sdiff.mpr ⟨G.outNeighbors_subset_vertices u.1 hw_out, hw_notA⟩
      exact ⟨⟨w, hw_sdiff⟩, mem_filter.mpr ⟨Finset.mem_univ _, G.mem_outNeighbors_iff.mp hw_out⟩,
        rfl⟩
    · intro _ _; rfl
  have hs2 : ∑ a ∈ A, arcInd G u.1 a * a i = ∑ a ∈ G.outNeighbors u.1 ∩ A, a i := by
    unfold arcInd
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp [GeoDigraph.mem_outNeighbors_iff, and_comm]
  rw [hs1, hs2]
  ring

/-- The Laplacian weights sum to $1$ for every $v \in V \setminus \mathcal{A}$. -/
theorem sum_laplacianWeight_eq_one {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsMediatedGraph M A G) (v : ↑(G.vertices \ A)) :
    ∑ a ∈ A, laplacianWeight G A v a = 1 := by
  classical
  simp only [laplacianWeight]
  rw [Finset.sum_comm]
  have h1 : ∀ u : ↑(G.vertices \ A),
      ∑ a ∈ A, (G.laplacianSubmatrix A)⁻¹ v u * arcInd G u.1 a =
        (G.laplacianSubmatrix A)⁻¹ v u *
          ∑ w : ↑(G.vertices \ A), G.laplacianSubmatrix A u w := by
    intro u
    rw [← Finset.mul_sum, sum_laplacianSubmatrix_eq_base_outDeg u]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinv : (G.laplacianSubmatrix A)⁻¹ * (G.laplacianSubmatrix A) = 1 :=
    Matrix.nonsing_inv_mul _ (laplacianSubmatrix_isUnit hG)
  have h2 : ∀ w : ↑(G.vertices \ A),
      ∑ u : ↑(G.vertices \ A), (G.laplacianSubmatrix A)⁻¹ v u *
          G.laplacianSubmatrix A u w = if v = w then 1 else 0 := by
    intro w
    have := congrFun (congrFun hinv v) w
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp_rw [h2]
  simp

/-- Every vertex $v \in V \setminus \mathcal{A}$ equals the convex combination of $\mathcal{A}$
given by `laplacianWeight G A v`. -/
theorem sum_laplacianWeight_smul_eq {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsMediatedGraph M A G) (v : ↑(G.vertices \ A)) :
    ∑ a ∈ A, laplacianWeight G A v a • a = v.1 := by
  classical
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, laplacianWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ u : ↑(G.vertices \ A),
      ∑ a ∈ A, (G.laplacianSubmatrix A)⁻¹ v u * arcInd G u.1 a * a i =
        (G.laplacianSubmatrix A)⁻¹ v u *
          ∑ w : ↑(G.vertices \ A), G.laplacianSubmatrix A u w * w.1 i := by
    intro u
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_laplacianSubmatrix_smul_eq_base hG u i]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinv : (G.laplacianSubmatrix A)⁻¹ * (G.laplacianSubmatrix A) = 1 :=
    Matrix.nonsing_inv_mul _ (laplacianSubmatrix_isUnit hG)
  have h2 : ∀ w : ↑(G.vertices \ A),
      ∑ u : ↑(G.vertices \ A), (G.laplacianSubmatrix A)⁻¹ v u *
          (G.laplacianSubmatrix A u w * w.1 i) = (if v = w then 1 else 0) * w.1 i := by
    intro w
    have hent : ∑ u : ↑(G.vertices \ A),
        (G.laplacianSubmatrix A)⁻¹ v u * G.laplacianSubmatrix A u w =
        if v = w then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv v) w
    simp_rw [← mul_assoc, ← Finset.sum_mul, hent]
  simp_rw [h2]
  simp

/-! ### Properties 1.1(v) and 1.1(vi) -/

/-- Property 1.1(v) (`prop:chull`): Every vertex of an $\mathcal{A}$-mediated graph lies in the
convex hull $\mathrm{conv}(\mathcal{A})$. -/
theorem isMediatedGraph_vertices_subset_convexHull {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} (hG : IsMediatedGraph M A G) :
    (G.vertices : Set (Fin d → ℝ)) ⊆ convexHull ℝ (A : Set (Fin d → ℝ)) := by
  classical
  intro v hv
  by_cases hvA : v ∈ A
  · exact subset_convexHull ℝ (A : Set (Fin d → ℝ)) hvA
  · have hv_sdiff : v ∈ G.vertices \ A := mem_sdiff.mpr ⟨hv, hvA⟩
    rw [Finset.convexHull_eq]
    refine ⟨laplacianWeight G A ⟨v, hv_sdiff⟩,
      fun a _ => laplacianWeight_nonneg hG ⟨v, hv_sdiff⟩ a,
      sum_laplacianWeight_eq_one hG ⟨v, hv_sdiff⟩, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ (sum_laplacianWeight_eq_one hG ⟨v, hv_sdiff⟩)]
    simpa only [id_eq] using sum_laplacianWeight_smul_eq hG ⟨v, hv_sdiff⟩

/-- Property 1.1(vi) (`prop:last`): If $\mathcal{A}$ is affinely independent ($|\mathcal{A}| \ge 2$)
and $V \cap \mathrm{conv}(\mathcal{A})^\circ \neq \emptyset$, then $\deg^-(a) \ge 1$ for every
$a \in \mathcal{A}$. -/
theorem isMediatedGraph_inDeg_pos_of_openSimplex {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} (hG : IsMediatedGraph M A G)
    (haff : AffineIndependent ℝ (fun a : A => (a : Fin d → ℝ)))
    (hcard : 2 ≤ A.card)
    {v : Fin d → ℝ} (hvV : v ∈ G.vertices) (hvOpen : inOpenSimplex A v) :
    ∀ a ∈ A, 1 ≤ G.inDeg a := by
  classical
  rcases inOpenSimplex_iff.mp hvOpen with ⟨w, hw_pos, hw_sum, hw_eq⟩
  have hv_notA : v ∉ A := by
    intro hvA
    have hcoeff_eq : ∀ a : A, w a.1 = if a.1 = v then (1 : ℝ) else 0 := by
      have h1 := haff.eq_of_sum_eq_sum (s := Finset.univ)
        (w₁ := fun a : A => w a.1) (w₂ := fun a : A => if a.1 = v then (1 : ℝ) else 0)
        (by
          rw [Finset.sum_coe_sort A w, hw_sum]
          have : ∑ a : A, (if a.1 = v then (1 : ℝ) else 0) =
              ∑ a ∈ A, (if a = v then (1 : ℝ) else 0) :=
            Finset.sum_coe_sort A (fun a => if a = v then (1 : ℝ) else 0)
          rw [this]; simp [hvA])
        (by
          have hL : ∑ a : A, w a.1 • a.1 = v := by
            rw [Finset.sum_coe_sort A (fun a => w a • a), hw_eq]
          have hR : ∑ a : A, (if a.1 = v then (1 : ℝ) else 0) • a.1 = v := by
            rw [Finset.sum_coe_sort A (fun a => (if a = v then (1 : ℝ) else 0) • a)]
            simp [hvA]
          rw [hL, hR])
      intro a
      exact h1 a (Finset.mem_univ a)
    obtain ⟨a', ha'A, ha'_ne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) v
    have h0 := hcoeff_eq ⟨a', ha'A⟩
    simp only [ha'_ne, ↓reduceIte] at h0
    linarith [hw_pos a' ha'A]
  have hv_sdiff : v ∈ G.vertices \ A := mem_sdiff.mpr ⟨hvV, hv_notA⟩
  have hwt_eq : ∀ a ∈ A, laplacianWeight G A ⟨v, hv_sdiff⟩ a = w a := by
    have huniq := haff.eq_of_sum_eq_sum (s := Finset.univ)
      (w₁ := fun a : A => laplacianWeight G A ⟨v, hv_sdiff⟩ a.1)
      (w₂ := fun a : A => w a.1)
      (by
        rw [Finset.sum_coe_sort A (laplacianWeight G A ⟨v, hv_sdiff⟩),
          Finset.sum_coe_sort A w, sum_laplacianWeight_eq_one hG ⟨v, hv_sdiff⟩, hw_sum])
      (by
        rw [Finset.sum_coe_sort A (fun a => laplacianWeight G A ⟨v, hv_sdiff⟩ a • a),
          Finset.sum_coe_sort A (fun a => w a • a),
          sum_laplacianWeight_smul_eq hG ⟨v, hv_sdiff⟩, hw_eq])
    intro a ha
    exact huniq ⟨a, ha⟩ (Finset.mem_univ _)
  intro a ha
  have hpos : 0 < laplacianWeight G A ⟨v, hv_sdiff⟩ a := by
    rw [hwt_eq a ha]
    exact hw_pos a ha
  have hex : ∃ u : ↑(G.vertices \ A), G.digraph.Adj u.1 a := by
    by_contra hall
    push Not at hall
    have hzero : laplacianWeight G A ⟨v, hv_sdiff⟩ a = 0 := by
      simp only [laplacianWeight]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [arcInd_eq_zero_of_not_adj G (hall u), mul_zero]
    linarith
  rcases hex with ⟨u, hu⟩
  rw [GeoDigraph.inDeg_def]
  exact Finset.one_le_card.mpr ⟨u.1, G.mem_inNeighbors_iff.mpr hu⟩

/-! ### Rationality of Mediated Vertices & Finiteness of Lattice Points in Convex Hulls -/

/-- Every vertex of an $\mathcal{A}$-mediated graph on $\mathbb{R}^d$ is a rational convex
combination of $\mathcal{A}$ (since $L^+(G)_{V \setminus \mathcal{A}}$ and $\mathrm{Adj}(G)$
are integer matrices). -/
theorem isMediatedGraph_vertex_isRationalConvexComb {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} (hG : IsMediatedGraph M A G)
    {v : Fin d → ℝ} (hv : v ∈ G.vertices) :
    IsRationalConvexComb A v := by
  classical
  rw [isRationalConvexComb_iff]
  by_cases hvA : v ∈ A
  · refine ⟨fun a => if a = v then 1 else 0, ?_, ?_⟩
    · simp [hvA]
    · simp [hvA]
  · have hv_sdiff : v ∈ G.vertices \ A := mem_sdiff.mpr ⟨hv, hvA⟩
    let Lint : Matrix ↑(G.vertices \ A) ↑(G.vertices \ A) ℤ := Matrix.of fun u w =>
      (if u = w then (G.outDeg u.1 : ℤ) else 0) -
        (if G.digraph.Adj u.1 w.1 then 1 else 0)
    have hLcast : (Int.castRingHom ℝ).mapMatrix Lint = G.laplacianSubmatrix A := by
      ext u w
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, GeoDigraph.laplacianSubmatrix_apply,
        GeoDigraph.adjMatrix_apply]
      simp only [Lint, Matrix.of_apply, Int.coe_castRingHom, Int.cast_sub]
      congr 1
      · split_ifs <;> simp
      · split_ifs <;> simp
    have hdet_cast : (Lint.det : ℝ) = (G.laplacianSubmatrix A).det := by
      have h := RingHom.map_det (Int.castRingHom ℝ) Lint
      rw [hLcast] at h
      simpa using h
    have hdet_ne : (Lint.det : ℝ) ≠ 0 := by
      rw [hdet_cast]
      exact (laplacianSubmatrix_isUnit hG).ne_zero
    let numInt : (Fin d → ℝ) → ℤ := fun a =>
      ∑ u : ↑(G.vertices \ A),
        Lint.adjugate ⟨v, hv_sdiff⟩ u * (if G.digraph.Adj u.1 a then 1 else 0)
    have hnum_cast : ∀ a : Fin d → ℝ,
        (numInt a : ℝ) = (Lint.det : ℝ) * laplacianWeight G A ⟨v, hv_sdiff⟩ a := by
      intro a
      have hadj_cast : (Int.castRingHom ℝ).mapMatrix Lint.adjugate =
          (G.laplacianSubmatrix A).adjugate := by
        rw [RingHom.map_adjugate (Int.castRingHom ℝ) Lint, hLcast]
      have hinv_eq : (G.laplacianSubmatrix A)⁻¹ =
          (G.laplacianSubmatrix A).det⁻¹ • (G.laplacianSubmatrix A).adjugate := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      simp only [numInt, laplacianWeight, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu : (Lint.adjugate ⟨v, hv_sdiff⟩ u : ℝ) =
          (G.laplacianSubmatrix A).adjugate ⟨v, hv_sdiff⟩ u := by
        have := congrFun (congrFun hadj_cast ⟨v, hv_sdiff⟩) u
        simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this
      rw [hu, hinv_eq, Matrix.smul_apply, smul_eq_mul, hdet_cast]
      have hdetR_ne : (G.laplacianSubmatrix A).det ≠ 0 :=
        (laplacianSubmatrix_isUnit hG).ne_zero
      unfold arcInd
      split_ifs <;> simp [hdetR_ne]
    let sgn : ℤ := if 0 < Lint.det then 1 else -1
    have hsgn_cast : (sgn : ℝ) * (Lint.det : ℝ) = |(Lint.det : ℝ)| := by
      simp only [sgn]
      split_ifs with h
      · have hR : (0 : ℝ) < (Lint.det : ℝ) := Int.cast_pos.mpr h
        rw [abs_of_pos hR]; norm_num
      · have hR : (Lint.det : ℝ) < 0 := by
          have : Lint.det < 0 := lt_of_le_of_ne (not_lt.mp h) (by
            intro h0; exact hdet_ne (by simp [h0]))
          exact Int.cast_lt_zero.mpr this
        rw [abs_of_neg hR]; norm_num
    have hnonneg_int : ∀ a ∈ A, 0 ≤ sgn * numInt a := by
      intro a _
      have hR : (0 : ℝ) ≤ ((sgn * numInt a : ℤ) : ℝ) := by
        rw [Int.cast_mul, hnum_cast a, ← mul_assoc, hsgn_cast]
        exact mul_nonneg (abs_nonneg _) (laplacianWeight_nonneg hG ⟨v, hv_sdiff⟩ a)
      exact_mod_cast hR
    let s : (Fin d → ℝ) → ℕ := fun a => (sgn * numInt a).toNat
    have hs_cast : ∀ a ∈ A, (s a : ℝ) = |(Lint.det : ℝ)| *
        laplacianWeight G A ⟨v, hv_sdiff⟩ a := by
      intro a ha
      have hnat : ((s a : ℕ) : ℤ) = sgn * numInt a := Int.toNat_of_nonneg (hnonneg_int a ha)
      have hR : (s a : ℝ) = ((sgn * numInt a : ℤ) : ℝ) := by
        exact_mod_cast hnat
      rw [hR, Int.cast_mul, hnum_cast a, ← mul_assoc, hsgn_cast]
    have hsum_R : ∑ a ∈ A, (s a : ℝ) = |(Lint.det : ℝ)| := by
      rw [Finset.sum_congr rfl hs_cast, ← Finset.mul_sum,
        sum_laplacianWeight_eq_one hG ⟨v, hv_sdiff⟩, mul_one]
    refine ⟨s, ?_, ?_⟩
    · intro h0
      have h0R : ∑ a ∈ A, (s a : ℝ) = 0 := by exact_mod_cast h0
      rw [hsum_R] at h0R
      exact hdet_ne (abs_eq_zero.mp h0R)
    · rw [hsum_R]
      calc
        |(Lint.det : ℝ)| • v = |(Lint.det : ℝ)| •
            ∑ a ∈ A, laplacianWeight G A ⟨v, hv_sdiff⟩ a • a := by
          rw [sum_laplacianWeight_smul_eq hG ⟨v, hv_sdiff⟩]
        _ = ∑ a ∈ A, (|(Lint.det : ℝ)| * laplacianWeight G A ⟨v, hv_sdiff⟩ a) • a := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [mul_smul]
        _ = ∑ a ∈ A, (s a : ℝ) • a :=
          Finset.sum_congr rfl fun a ha => by rw [hs_cast a ha]

/-- The set $\mathrm{conv}(\mathcal{A}) \cap \mathbb{Z}^d$ is finite for any finite
$\mathcal{A} \subset \mathbb{R}^d$. -/
theorem convexHull_inter_intLattice_finite {d : ℕ} (A : Finset (Fin d → ℝ)) :
    (convexHull ℝ (A : Set (Fin d → ℝ)) ∩ intLattice d).Finite := by
  classical
  by_cases hA : A = ∅
  · subst hA
    simp
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    let M : ℕ := ⌈(A.sup' hAne fun a => ∑ i : Fin d, |a i|)⌉₊ + 1
    have hbound : ∀ v ∈ convexHull ℝ (A : Set (Fin d → ℝ)), ∀ i : Fin d, |v i| ≤ (M : ℝ) := by
      intro v hv i
      rw [Finset.convexHull_eq] at hv
      rcases hv with ⟨w, hw0, hw1, rfl⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        |∑ a ∈ A, w a * a i| ≤ ∑ a ∈ A, |w a * a i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a ∈ A, w a * |a i| := Finset.sum_congr rfl fun a ha => by
          rw [abs_mul, abs_of_nonneg (hw0 a ha)]
        _ ≤ ∑ a ∈ A, w a * (M : ℝ) := by
          refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hw0 a ha)
          have h1 : |a i| ≤ ∑ j : Fin d, |a j| :=
            Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
          have h2 : ∑ j : Fin d, |a j| ≤ A.sup' hAne fun b => ∑ j : Fin d, |b j| :=
            Finset.le_sup' (fun b => ∑ j : Fin d, |b j|) ha
          have h3 : A.sup' hAne (fun b => ∑ j : Fin d, |b j|) ≤ (M : ℝ) := by
            have hc := Nat.le_ceil (A.sup' hAne fun b => ∑ j : Fin d, |b j|)
            have : (⌈A.sup' hAne fun b => ∑ j : Fin d, |b j|⌉₊ : ℝ) ≤ (M : ℝ) := by
              exact_mod_cast Nat.le_succ _
            linarith
          linarith
        _ = (M : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
    let box : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d => Finset.Icc (-(M : ℤ)) (M : ℤ)
    refine (box.image intToReal).finite_toSet.subset ?_
    intro v ⟨hvConv, hvInt⟩
    have hvInt' : ∀ i : Fin d, ∃ z : ℤ, v i = (z : ℝ) := (mem_intLattice_iff).mp hvInt
    choose z hz using hvInt'
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨z, ?_, funext fun i => by simp [intToReal_apply, (hz i).symm]⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hbi := hbound v hvConv i
    rw [hz i, ← Int.cast_abs] at hbi
    have habs : |z i| ≤ (M : ℤ) := by exact_mod_cast hbi
    exact abs_le.mp habs

end Papers.arxiv_2502_03288
