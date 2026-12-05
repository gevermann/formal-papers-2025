module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Bo Ning, "A new spectral Turán
   theorem for weighted graphs and consequences", arXiv:2510.26410,
   https://arxiv.org/abs/2510.26410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalClique
public import Papers.arxiv_2510_26410.Defs
public import Papers.arxiv_2510_26410.MultipartiteDefs
public import Papers.arxiv_2510_26410.WeightedMotzkinStraus

import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Degree Localized Turán Theorem (`arXiv:2510.26410`)

Formalizes the vertex-degree localized Turán inequality and its equality characterization
(`thm:local-Turan-degree`, `eq:local-Turan-degree`), together with the monotonicity deduction of
Turán's bound (`Remark 1.1`), from Liu and Ning, *A new spectral Turán theorem for weighted graphs
and consequences* (`arXiv:2510.26410`).

## Main declarations

- `Papers.arxiv_2510_26410.thm_local_turan_degree_quad_eq`: quadratic-form identity relating
  `∑ v, d(v) * (cl(v) - 1) / cl(v)` to `xᵀ (W(G) ⊙ A(G)) x` for
  `x v = vertexCliqueFactor G v`.
- `Papers.arxiv_2510_26410.thm_local_turan_degree_le`: vertex-degree localized Turán
  inequality (`thm:local-Turan-degree`, `eq:local-Turan-degree`).
- `Papers.arxiv_2510_26410.thm_local_turan_degree_eq_iff`: equality characterization for
  `thm:local-Turan-degree` (`G = ⊥` or `G.induce G.support` is regular complete multipartite).
- `Papers.arxiv_2510_26410.thm_local_turan_degree_diff_mono`,
  `Papers.arxiv_2510_26410.remark_turan_of_local_turan_degree`: monotonicity of the
  localized Turán difference and deduction of Turán's theorem (`Remark 1.1`).

## Source correspondence

Corresponds to `thm:local-Turan-degree` (`eq:local-Turan-degree`) and Remark 1.1 in Section 1 and
its proof in Section 4 of `arXiv:2510.26410`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_26410

open scoped Finset Matrix

section Helpers

private lemma quad_smul {V : Type*} [Fintype V] (M : Matrix V V ℝ) (c : ℝ) (x : V → ℝ) :
    (c • x) ⬝ᵥ (M *ᵥ (c • x)) = c ^ 2 * (x ⬝ᵥ (M *ᵥ x)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma mem_support_iff_degree_ne_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : v ∈ G.support ↔ G.degree v ≠ 0 := by
  rw [SimpleGraph.mem_support, ← G.degree_pos_iff_exists_adj v, Nat.pos_iff_ne_zero]

private lemma pos_smul_vertexCliqueFactor_iff_mem_support {V : Type*} [Finite V]
    (G : SimpleGraph V) {S : ℝ} (hS : 0 < S) (v : V) :
    0 < (S⁻¹ • fun u ↦ vertexCliqueFactor G u) v ↔ v ∈ G.support := by
  classical
  have := Fintype.ofFinite V
  simp only [Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr hS)]
  rw [lt_iff_le_and_ne, and_iff_right (vertexCliqueFactor_nonneg G v), ne_comm, ne_eq,
    (vertexCliqueFactor_eq_zero_iff_degree_eq_zero G v).not, ← ne_eq,
    ← mem_support_iff_degree_ne_zero]

private lemma exists_partition_of_iso_completeEquipartiteGraph {V : Type*}
    (G : SimpleGraph V) {r t : ℕ} (ht : 1 ≤ t)
    (e : G.induce G.support ≃g SimpleGraph.completeEquipartiteGraph r t) :
    ∃ P : Fin r → Finset V,
      IsCompleteMultipartiteOn G G.support P ∧ (∀ i, #(P i) = t) := by
  classical
  let P : Fin r → Finset V := fun i ↦
    Finset.univ.image fun a : Fin t ↦ (e.symm (i, a)).1
  have hinj : ∀ i : Fin r, Function.Injective fun a : Fin t ↦ (e.symm (i, a)).1 := by
    intro i a b hab
    exact congrArg Prod.snd (e.symm.injective (Subtype.ext hab))
  have hcard : ∀ i : Fin r, #(P i) = t := fun i ↦ by
    rw [Finset.card_image_of_injective _ (hinj i), Finset.card_univ, Fintype.card_fin]
  refine ⟨P, (isCompleteMultipartiteOn_iff G G.support P).mpr
    ⟨fun i ↦ ?_, fun i j hij ↦ ?_, Set.ext fun v ↦ ?_, fun i u hu v hv huv hadj ↦ ?_,
      fun i j hij u hu v hv ↦ ?_⟩, hcard⟩
  · exact ⟨(e.symm (i, ⟨0, ht⟩)).1, Finset.mem_image.mpr ⟨⟨0, ht⟩, Finset.mem_univ _, rfl⟩⟩
  · dsimp only
    rw [Finset.disjoint_left]
    rintro v hvi hvj
    rcases Finset.mem_image.mp hvi with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hvj with ⟨b, _, hab⟩
    exact hij (congrArg Prod.fst (e.symm.injective (Subtype.ext hab.symm)))
  · simp only [P, Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, a, rfl⟩
      exact (e.symm (i, a)).2
    · intro hv
      refine ⟨(e ⟨v, hv⟩).1, (e ⟨v, hv⟩).2, ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨v, hv⟩)
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨b, _, rfl⟩
    have hadj' : (G.induce G.support).Adj (e.symm (i, a)) (e.symm (i, b)) := hadj
    rw [e.symm.map_rel_iff] at hadj'
    exact hadj' rfl
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨b, _, rfl⟩
    change (G.induce G.support).Adj (e.symm (i, a)) (e.symm (j, b))
    rw [e.symm.map_rel_iff]
    exact hij

end Helpers

/-! ### Vertex-Degree Localized Turán Theorem (`thm:local-Turan-degree`) -/

section LocalTuranDegree

/-- Quadratic-form identity for the vertex-degree weighted clique sum:
`∑ v, d(v) * (cl(v) - 1) / cl(v) = xᵀ (W(G) ⊙ A(G)) x` where `x v = (cl(v) - 1) / cl(v)`. -/
theorem thm_local_turan_degree_quad_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v =
      (fun v ↦ vertexCliqueFactor G v) ⬝ᵥ
        ((vertexCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ (fun v ↦ vertexCliqueFactor G v)) := by
  let x : V → ℝ := fun v ↦ vertexCliqueFactor G v
  rw [dotProduct_hadamard_adjMatrix_mulVec G (vertexCliqueWeightMatrix G)
    (isSymm_vertexCliqueWeightMatrix G) x, Finset.mul_sum]
  have hterm : ∀ e ∈ G.edgeFinset,
      2 * Sym2.lift ⟨fun u v ↦ vertexCliqueWeightMatrix G u v * x u * x v,
        fun u v ↦ by
          have hij := congrFun (congrFun (isSymm_vertexCliqueWeightMatrix G).eq v) u
          simp only [Matrix.transpose_apply] at hij
          dsimp only; rw [hij]; ring⟩ e =
        Sym2.lift ⟨fun u v ↦ x u + x v, fun _ _ ↦ add_comm _ _⟩ e := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hu2 : (2 : ℝ) ≤ G.vertexCliqueNum u := by
      exact_mod_cast G.two_le_vertexCliqueNum_of_adj huv
    have hv2 : (2 : ℝ) ≤ G.vertexCliqueNum v := by
      exact_mod_cast G.two_le_vertexCliqueNum_of_adj huv.symm
    have hu0 : (G.vertexCliqueNum u : ℝ) ≠ 0 := by linarith
    have hu1 : (G.vertexCliqueNum u : ℝ) - 1 ≠ 0 := by linarith
    have hv0 : (G.vertexCliqueNum v : ℝ) ≠ 0 := by linarith
    have hv1 : (G.vertexCliqueNum v : ℝ) - 1 ≠ 0 := by linarith
    simp only [Sym2.lift_mk, x, vertexCliqueWeightMatrix_apply, vertexCliqueFactor_def]
    field_simp [hu0, hu1, hv0, hv1]
    ring
  rw [Finset.sum_congr rfl hterm, sum_edgeFinset_lift_add]

/-- **Vertex-degree localized Turán inequality (`thm:local-Turan-degree`,
`eq:local-Turan-degree`)**: for every finite simple graph `G`,
`∑ v, d(v) * (cl(v) - 1) / cl(v) ≤ (∑ v, (cl(v) - 1) / cl(v)) ^ 2`. -/
theorem thm_local_turan_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v ≤
      (∑ v : V, vertexCliqueFactor G v) ^ 2 := by
  let x : V → ℝ := fun v ↦ vertexCliqueFactor G v
  let S : ℝ := ∑ v : V, x v
  have hx_nn : ∀ v, 0 ≤ x v := fun v ↦ vertexCliqueFactor_nonneg G v
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ ↦ hx_nn v
  rcases hS_nn.eq_or_lt with hS0 | hSpos
  · have hx0 : ∀ v ∈ Finset.univ, x v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hx_nn v).mp hS0.symm
    have hlhs : ∑ v : V, (G.degree v : ℝ) * x v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by rw [hx0 v hv, mul_zero]
    rw [hlhs]
    exact sq_nonneg _
  · let y : V → ℝ := S⁻¹ • x
    have hy_simp : IsSimplexVec y := by
      refine ⟨fun v ↦ mul_nonneg (inv_nonneg.mpr hSpos.le) (hx_nn v), ?_⟩
      simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hSpos.ne'
    have hms := generalized_ms_ineq (G := G) hy_simp
    rw [quad_smul] at hms
    have hmul := mul_le_mul_of_nonneg_left hms (sq_nonneg S)
    have hquad :
        S ^ 2 * (S⁻¹ ^ 2 * (x ⬝ᵥ ((vertexCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x))) =
          x ⬝ᵥ ((vertexCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hSpos.ne', one_pow, one_mul]
    rw [hquad, mul_one, ← thm_local_turan_degree_quad_eq] at hmul
    exact hmul

/-- **Equality characterization for `thm:local-Turan-degree`**: equality holds in
`∑ v, d(v) * (cl(v) - 1) / cl(v) ≤ (∑ v, (cl(v) - 1) / cl(v)) ^ 2` if and only if `G = ⊥`
or `G.induce G.support` is a regular complete multipartite graph. -/
theorem thm_local_turan_degree_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v =
        (∑ v : V, vertexCliqueFactor G v) ^ 2 ↔
      G = ⊥ ∨ IsRegularCompleteMultipartite (G.induce G.support) := by
  let x : V → ℝ := fun v ↦ vertexCliqueFactor G v
  let S : ℝ := ∑ v : V, x v
  have hx_nn : ∀ v, 0 ≤ x v := fun v ↦ vertexCliqueFactor_nonneg G v
  constructor
  · intro heq
    by_cases hbot : G = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      have hadj : ∃ u v : V, G.Adj u v := by
        by_contra hnone
        push Not at hnone
        exact hbot (SimpleGraph.ext (funext₂ fun u v ↦
          propext ⟨fun h ↦ absurd h (hnone u v), False.elim⟩))
      obtain ⟨u₀, v₀, huv₀⟩ := hadj
      have hS_pos : 0 < S :=
        lt_of_lt_of_le (vertexCliqueFactor_pos_of_adj huv₀)
          (Finset.single_le_sum (fun v _ ↦ hx_nn v) (Finset.mem_univ u₀))
      let y : V → ℝ := S⁻¹ • x
      have hy_simp : IsSimplexVec y := by
        refine ⟨fun v ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (hx_nn v), ?_⟩
        simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hS_pos.ne'
      have hy_quad : y ⬝ᵥ ((vertexCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ y) = 1 := by
        rw [quad_smul, ← thm_local_turan_degree_quad_eq, heq]
        change S⁻¹ ^ 2 * S ^ 2 = 1
        rw [← mul_pow, inv_mul_cancel₀ hS_pos.ne', one_pow]
      obtain ⟨r, P, hr2, hP, hcl, hpart⟩ := (generalized_ms_eq_iff hy_simp).mp hy_quad
      have hsupp_eq : {v : V | 0 < y v} = G.support :=
        Set.ext fun v ↦ pos_smul_vertexCliqueFactor_iff_mem_support G hS_pos v
      have hP_supp : IsCompleteMultipartiteOn G G.support P := hsupp_eq ▸ hP
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hr1_ne : (r : ℝ) - 1 ≠ 0 := by
        have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        linarith
      have hcard_eq_val :
          ∀ i : Fin r, (#(P i) : ℝ) * (((r : ℝ) - 1) / (r : ℝ) / S) = 1 / (r : ℝ) :=
        fun i ↦ by
          have hsum : ∑ v ∈ P i, y v =
              ∑ _v ∈ P i, (((r : ℝ) - 1) / (r : ℝ) / S) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hv_pos : 0 < y v := by
              change v ∈ {w : V | 0 < y w}
              rw [← hP.2.2.1]
              exact Set.mem_iUnion.mpr ⟨i, hv⟩
            have hclv := hcl v hv_pos
            simp only [y, Pi.smul_apply, smul_eq_mul, x, vertexCliqueFactor_def, hclv]
            ring
          rw [hpart i, Finset.sum_const, nsmul_eq_mul] at hsum
          exact hsum.symm
      let i₀ : Fin r := ⟨0, by omega⟩
      let t : ℕ := #(P i₀)
      have ht : 1 ≤ t := Finset.card_pos.mpr (hP_supp.1 i₀)
      have hconst_ne : (((r : ℝ) - 1) / (r : ℝ) / S) ≠ 0 :=
        div_ne_zero (div_ne_zero hr1_ne hr_pos.ne') hS_pos.ne'
      have hcard : ∀ i : Fin r, #(P i) = t := fun i ↦ by
        have h1 := hcard_eq_val i
        have h0 := hcard_eq_val i₀
        have hreal : (#(P i) : ℝ) = (#(P i₀) : ℝ) :=
          mul_right_cancel₀ hconst_ne (h1.trans h0.symm)
        exact Nat.cast_injective hreal
      exact isRegularCompleteMultipartite_induce_of_equal_parts hr2 ht hP_supp hcard
  · rintro (hbot | hreg)
    · subst hbot
      have hx0 : ∀ v : V, x v = 0 := fun v ↦
        (vertexCliqueFactor_eq_zero_iff_degree_eq_zero ⊥ v).mpr (by simp)
      have hlhs : ∑ v : V, ((⊥ : SimpleGraph V).degree v : ℝ) * x v = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [hx0 v]
      have hrhs : ∑ v : V, vertexCliqueFactor ⊥ v = 0 := Finset.sum_eq_zero fun v _ ↦ hx0 v
      rw [hlhs, hrhs]
      norm_num
    · classical
      obtain ⟨r, t, hr, ht, ⟨e⟩⟩ := (isRegularCompleteMultipartite_iff _).mp hreg
      obtain ⟨P, hP, hcard⟩ := exists_partition_of_iso_completeEquipartiteGraph G ht e
      have hcl_supp := (localCliqueNum_eq_of_isCompleteMultipartiteOn_support hr hP).1
      have hdeg_supp : ∀ v (hv : v ∈ G.support), G.degree v = (r - 1) * t := fun v hv ↦ by
        have hd1 : G.degree v = (G.induce G.support).degree ⟨v, hv⟩ :=
          (G.degree_induce_support ⟨v, hv⟩).symm
        have hd2 : (G.induce G.support).degree ⟨v, hv⟩ =
            (SimpleGraph.completeEquipartiteGraph r t).degree (e ⟨v, hv⟩) := by
          convert (e.degree_eq ⟨v, hv⟩).symm
        rw [hd1, hd2, SimpleGraph.degree_completeEquipartiteGraph]
      let S_supp : Finset V := Finset.univ.biUnion P
      have hS_supp_mem : ∀ v : V, v ∈ S_supp ↔ v ∈ G.support := fun v ↦ by
        have hset : (S_supp : Set V) = G.support := by
          simpa [S_supp, Finset.coe_biUnion] using hP.2.2.1
        rw [← Finset.mem_coe, hset]
      have hS_supp_card : #S_supp = r * t := by
        rw [Finset.card_biUnion fun i _ j _ hij ↦ hP.2.1 hij]
        simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hx_off : ∀ v : V, v ∉ S_supp → x v = 0 := fun v hv ↦ by
        rw [hS_supp_mem] at hv
        exact (vertexCliqueFactor_eq_zero_iff_degree_eq_zero G v).mpr
          (by by_contra hne; exact hv ((mem_support_iff_degree_ne_zero G v).mpr hne))
      have hx_on : ∀ v ∈ S_supp, x v = ((r : ℝ) - 1) / (r : ℝ) := fun v hv ↦ by
        have hv' : v ∈ G.support := (hS_supp_mem v).mp hv
        simp only [x, vertexCliqueFactor_def, hcl_supp v hv']
      have hsum_x : S = ((r * t : ℕ) : ℝ) * (((r : ℝ) - 1) / (r : ℝ)) := by
        change ∑ v : V, x v = _
        rw [← Finset.sum_subset (Finset.subset_univ S_supp) fun v _ hv ↦ hx_off v hv,
          Finset.sum_congr rfl hx_on, Finset.sum_const, nsmul_eq_mul, hS_supp_card]
      have hsum_deg : ∑ v : V, (G.degree v : ℝ) * x v =
          ((r * t : ℕ) : ℝ) * (((((r - 1) * t : ℕ) : ℝ)) * (((r : ℝ) - 1) / (r : ℝ))) := by
        rw [← Finset.sum_subset (Finset.subset_univ S_supp)
          fun v _ hv ↦ by rw [hx_off v hv, mul_zero]]
        have hterm : ∀ v ∈ S_supp, (G.degree v : ℝ) * x v =
            ((((r - 1) * t : ℕ) : ℝ)) * (((r : ℝ) - 1) / (r : ℝ)) := fun v hv ↦ by
          have hv' : v ∈ G.support := (hS_supp_mem v).mp hv
          rw [hdeg_supp v hv', hx_on v hv]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hS_supp_card]
      change ∑ v : V, (G.degree v : ℝ) * x v = S ^ 2
      rw [hsum_deg, hsum_x]
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      field_simp [hr0]

/-- Monotonicity of the vertex-degree localized Turán difference
`∑ v, d(v) * y v - (∑ v, y v) ^ 2`: raising entries pointwise above `vertexCliqueFactor G`
decreases the difference, forcing it to remain nonpositive. -/
theorem thm_local_turan_degree_diff_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {y : V → ℝ} (hy : ∀ v : V, vertexCliqueFactor G v ≤ y v) :
    ∑ v : V, (G.degree v : ℝ) * y v - (∑ v : V, y v) ^ 2 ≤
      ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v -
        (∑ v : V, vertexCliqueFactor G v) ^ 2 := by
  let x : V → ℝ := fun v ↦ vertexCliqueFactor G v
  let Sx : ℝ := ∑ v : V, x v
  let Sy : ℝ := ∑ v : V, y v
  have hx_nn : ∀ v : V, 0 ≤ x v := fun v ↦ vertexCliqueFactor_nonneg G v
  have hy_nn : ∀ v : V, 0 ≤ y v := fun v ↦ (hx_nn v).trans (hy v)
  have hSx_nn : 0 ≤ Sx := Finset.sum_nonneg fun v _ ↦ hx_nn v
  have hSy_nn : 0 ≤ Sy := Finset.sum_nonneg fun v _ ↦ hy_nn v
  have hdeg_le : ∀ v : V, (G.degree v : ℝ) ≤ Sy + Sx := by
    intro v
    rcases Nat.eq_zero_or_pos (G.degree v) with hd0 | hdpos
    · rw [hd0, Nat.cast_zero]; linarith
    · classical
      let S_v : Finset V := insert v (G.neighborFinset v)
      have hv_nmem : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
      have hS_v_card : (#S_v : ℝ) = (G.degree v : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem hv_nmem, G.card_neighborFinset_eq_degree]
        push_cast; rfl
      have hx_ge_half : ∀ u ∈ S_v, (1 / 2 : ℝ) ≤ x u := fun u hu ↦ by
        have hu_adj : ∃ w : V, G.Adj u w := by
          rcases Finset.mem_insert.mp hu with huv_eq | huN
          · rw [huv_eq]; exact (G.degree_pos_iff_exists_adj v).mp hdpos
          · exact ⟨v, ((G.mem_neighborFinset v u).mp huN).symm⟩
        obtain ⟨w, huw⟩ := hu_adj
        have h2 : (2 : ℝ) ≤ G.vertexCliqueNum u := by
          exact_mod_cast G.two_le_vertexCliqueNum_of_adj huw
        have hxu : x u = 1 - 1 / (G.vertexCliqueNum u : ℝ) := by
          dsimp only [x]
          rw [vertexCliqueFactor_def]
          field_simp [show (G.vertexCliqueNum u : ℝ) ≠ 0 by linarith]
        have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2
        linarith
      have hSx_ge : ((G.degree v : ℝ) + 1) / 2 ≤ Sx := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_v)
          fun u _ _ ↦ hx_nn u
        have hlow : ((G.degree v : ℝ) + 1) / 2 ≤ ∑ u ∈ S_v, x u := by
          calc
            ((G.degree v : ℝ) + 1) / 2
                = ∑ _u ∈ S_v, (1 / 2 : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hS_v_card]; ring
            _ ≤ ∑ u ∈ S_v, x u := Finset.sum_le_sum hx_ge_half
        exact hlow.trans hsub
      have hSy_ge : Sx ≤ Sy := Finset.sum_le_sum fun u _ ↦ hy u
      linarith
  have hdiff_id :
      (∑ v : V, (G.degree v : ℝ) * y v - Sy ^ 2) -
          (∑ v : V, (G.degree v : ℝ) * x v - Sx ^ 2) =
        ∑ v : V, (y v - x v) * ((G.degree v : ℝ) - (Sy + Sx)) := by
    have h1 : ∑ v : V, (y v - x v) * (G.degree v : ℝ) =
        ∑ v : V, (G.degree v : ℝ) * y v - ∑ v : V, (G.degree v : ℝ) * x v := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    have h2 : ∑ v : V, (y v - x v) * (Sy + Sx) = Sy ^ 2 - Sx ^ 2 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      change (Sy - Sx) * (Sy + Sx) = Sy ^ 2 - Sx ^ 2
      ring
    have hsplit : ∑ v : V, (y v - x v) * ((G.degree v : ℝ) - (Sy + Sx)) =
        ∑ v : V, (y v - x v) * (G.degree v : ℝ) - ∑ v : V, (y v - x v) * (Sy + Sx) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hsplit, h1, h2]; ring
  have hsum_nonpos : ∑ v : V, (y v - x v) * ((G.degree v : ℝ) - (Sy + Sx)) ≤ 0 :=
    Finset.sum_nonpos fun v _ ↦
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hy v)) (sub_nonpos.mpr (hdeg_le v))
  linarith

/-- Turán's edge-count bound deduced from monotonicity of the vertex-degree localized Turán
difference (`eq:local-Turan-degree`) for `K_{r+1}`-free finite simple graphs. -/
theorem remark_turan_of_local_turan_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hcf : G.CliqueFree (r + 1)) :
    (#G.edgeFinset : ℝ) ≤ (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 := by
  rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
  · have hr_zero : r = 0 := by omega
    subst hr_zero
    have hempty : IsEmpty V := ⟨fun v ↦ hcf {v} (SimpleGraph.isNClique_singleton.mpr rfl)⟩
    have hedg : G.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦ by
      induction e using Sym2.ind with | _ u _ => exact IsEmpty.false u
    simp [hedg]
  · classical
    have hcf2 : G.CliqueFree 2 := hcf
    have he_empty : G.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
          simp [SimpleGraph.isClique_iff, Set.Pairwise, huv, huv.symm]
        exact hcf2 {u, v} ⟨hcl, Finset.card_pair huv.ne⟩
    simp [he_empty]
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    let c : ℝ := 1 - 1 / (r : ℝ)
    have hc_pos : 0 < c := by
      have : 1 / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hr2)
      dsimp only [c]; linarith
    have hcl_le : ∀ v : V, G.vertexCliqueNum v ≤ r := fun v ↦ by
      obtain ⟨K, hK, _⟩ := G.exists_isNClique_vertexCliqueNum v
      rw [← hK.card_eq]
      by_contra! hgt
      obtain ⟨T, hTK, hTcard⟩ := Finset.exists_subset_card_eq (by omega : r + 1 ≤ #K)
      exact hcf T ⟨hK.isClique.subset (Finset.coe_subset.mpr hTK), hTcard⟩
    have hy : ∀ v : V, vertexCliqueFactor G v ≤ c := fun v ↦ by
      have hv_pos : (0 : ℝ) < G.vertexCliqueNum v :=
        Nat.cast_pos.mpr (G.one_le_vertexCliqueNum v)
      have hv_le : (G.vertexCliqueNum v : ℝ) ≤ r := by exact_mod_cast hcl_le v
      have h1 : vertexCliqueFactor G v = 1 - 1 / (G.vertexCliqueNum v : ℝ) := by
        rw [vertexCliqueFactor_def]; field_simp [hv_pos.ne']
      have h2 := one_div_le_one_div_of_le hv_pos hv_le
      dsimp only [c]; linarith
    have hmono := (thm_local_turan_degree_diff_mono G hy).trans
      (sub_nonpos.mpr (thm_local_turan_degree_le G))
    have hdeg_cast : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hsum_lhs : ∑ v : V, (G.degree v : ℝ) * c = (2 * (#G.edgeFinset : ℝ)) * c := by
      rw [← Finset.sum_mul, hdeg_cast]
    have hsum_rhs : ∑ _v : V, c = (Fintype.card V : ℝ) * c := by simp
    rw [hsum_lhs, hsum_rhs] at hmono
    have hmul : (2 * (#G.edgeFinset : ℝ)) * c ≤ (c * (Fintype.card V : ℝ) ^ 2) * c := by
      linarith [show (c * (Fintype.card V : ℝ) ^ 2) * c = ((Fintype.card V : ℝ) * c) ^ 2 by ring]
    have h2m := le_of_mul_le_mul_right hmul hc_pos
    linarith

end LocalTuranDegree

end Papers.arxiv_2510_26410
