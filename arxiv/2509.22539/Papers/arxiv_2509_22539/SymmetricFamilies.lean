module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idweep J. Gogoi, J. Buragohain, A. Bharali,
   E. Devi, "On Randić energy of a vertex", arXiv:2509.22539, https://arxiv.org/abs/2509.22539v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import PaperLib.Combinatorics.WeightedSpectrum.Multipartite
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2509_22539.Defs

/-!
# Randić Vertex Energy of Complete Bipartite, Star, and Friendship Graphs

This module formalizes Propositions 4.3 and 4.4 of Idweep J. Gogoi, J. Buragohain, A. Bharali, and
E. Devi, *"On Randić energy of a vertex"* (`arXiv:2509.22539v1`):

1. **Complete bipartite graphs $K_{n_1, n_2}$ and star graphs $S_n$ (Proposition 4.3)**:
   $\mathcal{RE}(K_{n_1, n_2}) = 2$, equal partition sum $\sum_{v \in V_1} \mathcal{RE}(v) =
   \sum_{w \in V_2} \mathcal{RE}(w) = 1$, $\mathcal{RE}_{K_{n_1, n_2}}(v) = 1 / |V_i|$, and
   $\mathcal{RE}_{S_n}(v) = 1$ at the center and $1 / (n - 1)$ at each leaf ($n \ge 2$).
2. **Friendship graphs $F_n$ (Proposition 4.4, using `SimpleGraph.friendshipGraph`)**:
   $\mathcal{RE}_{F_n}(v_0) = 2 / 3$ at the common hub vertex,
   $\mathcal{RE}_{F_n}(v) = (3n + 1) / (6n)$ at each petal vertex, and
   $\mathcal{RE}(F_n) = n + 1$ for $n \ge 1$.

## Main declarations

- **Complete bipartite and star graphs (Proposition 4.3)**: `randicEnergy_completeBipartiteGraph`,
  `sum_randicVertexEnergy_completeBipartiteGraph_inl`,
  `sum_randicVertexEnergy_completeBipartiteGraph_inr`,
  `randicVertexEnergy_completeBipartiteGraph_inl`,
  `randicVertexEnergy_completeBipartiteGraph_inr`, `randicVertexEnergy_starGraph_center`,
  `randicVertexEnergy_starGraph_leaf`.
- **Friendship graphs $F_n$ (Proposition 4.4)**: `randicVertexEnergy_friendshipGraph_center`,
  `randicVertexEnergy_friendshipGraph_petal`, `randicEnergy_friendshipGraph`.

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Section 4, Propositions 4.3 and 4.4 (lines 485–567).

## Formalization Notes

See `README.md#formalization-notes` regarding Proposition 4.4: the statement writes
"Friendship graph $F_n$ with $n$ vertices", whereas the construction ($n$ copies of $C_3$ joined
at a common vertex) and Randić matrix have $2n + 1$ vertices
(`SimpleGraph.card_friendshipGraph_verts`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2509_22539

/-! ### 1. Complete Bipartite Graphs $K_{n_1, n_2}$ and Star Graphs $S_n$ (Proposition 4.3) -/

section CompleteBipartiteAndStar

private noncomputable def completeMultipartiteTwoIsoBipartite (V₁ V₂ : Type*)
    [Fintype V₁] [Fintype V₂] :
    SimpleGraph.completeMultipartiteGraphFin ![Fintype.card V₁, Fintype.card V₂] ≃g
      completeBipartiteGraph V₁ V₂ where
  toFun u := match u with
    | ⟨0, a⟩ => .inl ((Fintype.equivFin V₁).symm a)
    | ⟨1, b⟩ => .inr ((Fintype.equivFin V₂).symm b)
  invFun x := match x with
    | .inl v => ⟨0, Fintype.equivFin V₁ v⟩
    | .inr w => ⟨1, Fintype.equivFin V₂ w⟩
  left_inv u := by
    rcases u with ⟨i, a⟩
    fin_cases i
    · exact congrArg (Sigma.mk (0 : Fin 2)) ((Fintype.equivFin V₁).apply_symm_apply a)
    · exact congrArg (Sigma.mk (1 : Fin 2)) ((Fintype.equivFin V₂).apply_symm_apply a)
  right_inv x := by
    rcases x with v | w <;> simp
  map_rel_iff' {u v} := by
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> simp

/-- Total Randić energy of the complete bipartite graph $K_{n_1, n_2}$ with nonempty parts:
$\mathcal{RE}(K_{n_1, n_2}) = 2$. -/
theorem randicEnergy_completeBipartiteGraph (V₁ V₂ : Type*) [Fintype V₁] [DecidableEq V₁]
    [Nonempty V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    [DecidableRel (completeBipartiteGraph V₁ V₂).Adj] :
    randicEnergy (completeBipartiteGraph V₁ V₂) = 2 := by
  classical
  have h1 : 1 ≤ Fintype.card V₁ := Fintype.card_pos
  have h2 : 1 ≤ Fintype.card V₂ := Fintype.card_pos
  have hp : (0 : ℝ) < (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)
  rw [← Iso.randicEnergy_eq (completeMultipartiteTwoIsoBipartite V₁ V₂), randicEnergy_def,
    SimpleGraph.weightedEnergy_completeBipartiteFin h1 h2 SimpleGraph.randicWeight
      SimpleGraph.randicWeight_comm,
    SimpleGraph.randicWeight_def, mul_comm (Fintype.card V₂ : ℝ) (Fintype.card V₁ : ℝ),
    abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hp))]
  have hsqrt_ne : Real.sqrt ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr hp).ne'
  field_simp [hsqrt_ne]

private lemma degree_completeBipartiteGraph_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] [DecidableRel (completeBipartiteGraph V₁ V₂).Adj] (v : V₁) :
    (completeBipartiteGraph V₁ V₂).degree (.inl v) = Fintype.card V₂ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ match x with | .inl _ => Classical.arbitrary V₂ | .inr w => w)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [SimpleGraph.mem_neighborFinset] at hx₁ hx₂
    rcases x₁ with u₁ | w₁ <;> rcases x₂ with u₂ | w₂
    · simp at hx₁
    · simp at hx₁
    · simp at hx₂
    · simp only at heq; rw [heq]
  · intro w _
    exact ⟨.inr w, by simp, rfl⟩

private lemma degree_completeBipartiteGraph_inr {V₁ V₂ : Type*} [Fintype V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableRel (completeBipartiteGraph V₁ V₂).Adj] (w : V₂) :
    (completeBipartiteGraph V₁ V₂).degree (.inr w) = Fintype.card V₁ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ match x with | .inl v => v | .inr _ => Classical.arbitrary V₁)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [SimpleGraph.mem_neighborFinset] at hx₁ hx₂
    rcases x₁ with v₁ | z₁ <;> rcases x₂ with v₂ | z₂
    · simp only at heq; rw [heq]
    · simp at hx₂
    · simp at hx₁
    · simp at hx₁
  · intro v _
    exact ⟨.inl v, by simp, rfl⟩

private lemma randicMatrix_completeBipartiteGraph_pow_three {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Nonempty V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    [DecidableRel (completeBipartiteGraph V₁ V₂).Adj] :
    (randicMatrix (completeBipartiteGraph V₁ V₂)) ^ 3 =
      randicMatrix (completeBipartiteGraph V₁ V₂) := by
  have hn1 : (0 : ℝ) < Fintype.card V₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hn2 : (0 : ℝ) < Fintype.card V₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hsq1 : Real.sqrt (Fintype.card V₁ : ℝ) * Real.sqrt (Fintype.card V₁ : ℝ) =
      Fintype.card V₁ := Real.mul_self_sqrt hn1.le
  have hsq2 : Real.sqrt (Fintype.card V₂ : ℝ) * Real.sqrt (Fintype.card V₂ : ℝ) =
      Fintype.card V₂ := Real.mul_self_sqrt hn2.le
  have hne1 : Real.sqrt (Fintype.card V₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn1).ne'
  have hne2 : Real.sqrt (Fintype.card V₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn2).ne'
  have hsq_inl_inr : ∀ (v : V₁) (w : V₂),
      randicMatrix (completeBipartiteGraph V₁ V₂) (.inl v) (.inr w) =
      1 / Real.sqrt ((Fintype.card V₂ : ℝ) * (Fintype.card V₁ : ℝ)) := by
    intro v w
    rw [randicMatrix_apply_of_adj (completeBipartiteGraph V₁ V₂) (by simp),
      degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr]
  have hsq_inr_inl : ∀ (w : V₂) (v : V₁),
      randicMatrix (completeBipartiteGraph V₁ V₂) (.inr w) (.inl v) =
      1 / Real.sqrt ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) := by
    intro w v
    rw [randicMatrix_apply_of_adj (completeBipartiteGraph V₁ V₂) (by simp),
      degree_completeBipartiteGraph_inr, degree_completeBipartiteGraph_inl]
  have hR2 : ∀ x y : V₁ ⊕ V₂, ((randicMatrix (completeBipartiteGraph V₁ V₂)) ^ 2) x y =
      match x, y with
      | .inl _, .inl _ => 1 / (Fintype.card V₁ : ℝ)
      | .inr _, .inr _ => 1 / (Fintype.card V₂ : ℝ)
      | _, _ => 0 := by
    intro x y
    rw [sq, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
    · simp only [hsq_inl_inr, hsq_inr_inl]
      simp [randicMatrix_apply]
      field_simp [hne1, hne2]
      rw [sq, sq, hsq1, hsq2]
      ring
    · simp [randicMatrix_apply]
    · simp [randicMatrix_apply]
    · simp only [hsq_inr_inl, hsq_inl_inr]
      simp [randicMatrix_apply]
      field_simp [hne1, hne2]
      rw [sq, sq, hsq1, hsq2]
      ring
  ext x y
  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, Matrix.mul_apply, Fintype.sum_sum_type]
  rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
  · simp [randicMatrix_apply, hR2]
  · simp only [hsq_inl_inr, hR2]
    simp [randicMatrix_apply]
    have hn1_ne : (Fintype.card V₁ : ℝ) ≠ 0 := hn1.ne'
    field_simp [hn1_ne]
  · simp only [hsq_inr_inl, hR2]
    simp [randicMatrix_apply]
    have hn2_ne : (Fintype.card V₂ : ℝ) ≠ 0 := hn2.ne'
    field_simp [hn2_ne]
  · simp [randicMatrix_apply, hR2]

private lemma randicVertexEnergy_completeBipartiteGraph_eq_sq_diag {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Nonempty V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    [DecidableRel (completeBipartiteGraph V₁ V₂).Adj] (x : V₁ ⊕ V₂) :
    randicVertexEnergy (completeBipartiteGraph V₁ V₂) x =
      ((randicMatrix (completeBipartiteGraph V₁ V₂)) ^ 2) x x := by
  let G := completeBipartiteGraph V₁ V₂
  let hH := isHermitian_randicMatrix G
  have hY : (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) *
      (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ = 1 := by
    have hu := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hYtY : (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ *
      (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) = 1 := mul_eq_one_comm.mp hY
  have hR : randicMatrix G = (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) *
      Matrix.diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have heig : ∀ j : V₁ ⊕ V₂, |hH.eigenvalues j| = hH.eigenvalues j ^ 2 := by
    intro j
    have hpow3 : (randicMatrix G) ^ 3 =
        (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) *
          Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 3) *
          (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ := by
      calc
        (randicMatrix G) ^ 3 =
            Polynomial.aeval (randicMatrix G) (Polynomial.monomial 3 (1 : ℝ)) := by
          simp [Polynomial.aeval_monomial]
        _ = _ := by
          conv_lhs => rw [hR]
          rw [aeval_orth_conj_diagonal hY hH.eigenvalues (Polynomial.monomial 3 (1 : ℝ))]
          simp
    conv_lhs at hpow3 => rw [randicMatrix_completeBipartiteGraph_pow_three, hR]
    have hdiag_eq : Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 3) =
        Matrix.diagonal hH.eigenvalues := by
      have hconj := congrArg (fun M ↦
        (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ * M *
          (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)) hpow3
      calc
        Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 3)
            = ((hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ *
                (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)) *
              Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 3) *
              ((hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ *
                (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)) := by
                rw [hYtY, Matrix.one_mul, Matrix.mul_one]
        _ = (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ *
              ((hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) *
                Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 3) *
                (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ) *
              (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) := by
                simp only [Matrix.mul_assoc]
        _ = (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ *
              ((hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) *
                Matrix.diagonal hH.eigenvalues *
                (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ) *
              (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) := hconj.symm
        _ = ((hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ *
                (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)) *
              Matrix.diagonal hH.eigenvalues *
              ((hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)ᵀ *
                (hH.eigenvectorUnitary : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)) := by
                simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hH.eigenvalues := by
                rw [hYtY, Matrix.one_mul, Matrix.mul_one]
    have hj3 : hH.eigenvalues j ^ 3 = hH.eigenvalues j := by
      simpa using congrFun (congrFun hdiag_eq j) j
    have hfac : hH.eigenvalues j * (hH.eigenvalues j - 1) * (hH.eigenvalues j + 1) = 0 := by
      linarith [hj3]
    rcases mul_eq_zero.mp hfac with h01 | hneg1
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · simp [h0]
      · have hval : hH.eigenvalues j = 1 := sub_eq_zero.mp h1
        simp [hval]
    · have hval : hH.eigenvalues j = -1 := eq_neg_of_add_eq_zero_left hneg1
      rw [hval]
      norm_num
  rw [randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs G x,
    randicMatrix_pow_diag_eq_sum_sq_mul_pow G hY hR 2 x]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [heig j]

/-- In $K_{n_1, n_2}$ ($n_1, n_2 \ge 1$), every vertex in the first partition $V_1$ has Randić
vertex energy $1 / n_1$. -/
theorem randicVertexEnergy_completeBipartiteGraph_inl (V₁ V₂ : Type*) [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    [DecidableRel (completeBipartiteGraph V₁ V₂).Adj] (v : V₁) :
    randicVertexEnergy (completeBipartiteGraph V₁ V₂) (.inl v) = 1 / (Fintype.card V₁ : ℝ) := by
  have : Nonempty V₁ := ⟨v⟩
  rw [randicVertexEnergy_completeBipartiteGraph_eq_sq_diag,
    randicMatrix_sq_diag_eq (completeBipartiteGraph V₁ V₂) (.inl v),
    degree_completeBipartiteGraph_inl]
  have hsum :
      (∑ u ∈ (completeBipartiteGraph V₁ V₂).neighborFinset (.inl v),
        (1 / ((completeBipartiteGraph V₁ V₂).degree u : ℝ))) =
      (Fintype.card V₂ : ℝ) * (1 / (Fintype.card V₁ : ℝ)) := by
    have hconst : ∀ u ∈ (completeBipartiteGraph V₁ V₂).neighborFinset (.inl v),
        (1 / ((completeBipartiteGraph V₁ V₂).degree u : ℝ)) = 1 / (Fintype.card V₁ : ℝ) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      rcases u with u | w
      · simp at hu
      · rw [degree_completeBipartiteGraph_inr]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      degree_completeBipartiteGraph_inl, nsmul_eq_mul]
  rw [hsum]
  have hn2 : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp [hn2]

/-- In $K_{n_1, n_2}$ ($n_1, n_2 \ge 1$), every vertex in the second partition $V_2$ has Randić
vertex energy $1 / n_2$. -/
theorem randicVertexEnergy_completeBipartiteGraph_inr (V₁ V₂ : Type*) [Fintype V₁]
    [DecidableEq V₁] [Nonempty V₁] [Fintype V₂] [DecidableEq V₂]
    [DecidableRel (completeBipartiteGraph V₁ V₂).Adj] (w : V₂) :
    randicVertexEnergy (completeBipartiteGraph V₁ V₂) (.inr w) = 1 / (Fintype.card V₂ : ℝ) := by
  have : Nonempty V₂ := ⟨w⟩
  rw [randicVertexEnergy_completeBipartiteGraph_eq_sq_diag,
    randicMatrix_sq_diag_eq (completeBipartiteGraph V₁ V₂) (.inr w),
    degree_completeBipartiteGraph_inr]
  have hsum :
      (∑ u ∈ (completeBipartiteGraph V₁ V₂).neighborFinset (.inr w),
        (1 / ((completeBipartiteGraph V₁ V₂).degree u : ℝ))) =
      (Fintype.card V₁ : ℝ) * (1 / (Fintype.card V₂ : ℝ)) := by
    have hconst : ∀ u ∈ (completeBipartiteGraph V₁ V₂).neighborFinset (.inr w),
        (1 / ((completeBipartiteGraph V₁ V₂).degree u : ℝ)) = 1 / (Fintype.card V₂ : ℝ) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      rcases u with v | u
      · rw [degree_completeBipartiteGraph_inl]
      · simp at hu
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      degree_completeBipartiteGraph_inr, nsmul_eq_mul]
  rw [hsum]
  have hn1 : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp [hn1]

/-- Equal bipartite partition energy sum on $V_1$ in $K_{n_1, n_2}$:
$\sum_{v \in V_1} \mathcal{RE}_{K_{n_1, n_2}}(v) = 1$. -/
theorem sum_randicVertexEnergy_completeBipartiteGraph_inl (V₁ V₂ : Type*) [Fintype V₁]
    [DecidableEq V₁] [Nonempty V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    [DecidableRel (completeBipartiteGraph V₁ V₂).Adj] :
    ∑ v : V₁, randicVertexEnergy (completeBipartiteGraph V₁ V₂) (.inl v) = 1 := by
  simp_rw [randicVertexEnergy_completeBipartiteGraph_inl V₁ V₂]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn1 : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp [hn1]

/-- Equal bipartite partition energy sum on $V_2$ in $K_{n_1, n_2}$:
$\sum_{w \in V_2} \mathcal{RE}_{K_{n_1, n_2}}(w) = 1$. -/
theorem sum_randicVertexEnergy_completeBipartiteGraph_inr (V₁ V₂ : Type*) [Fintype V₁]
    [DecidableEq V₁] [Nonempty V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    [DecidableRel (completeBipartiteGraph V₁ V₂).Adj] :
    ∑ w : V₂, randicVertexEnergy (completeBipartiteGraph V₁ V₂) (.inr w) = 1 := by
  simp_rw [randicVertexEnergy_completeBipartiteGraph_inr V₁ V₂]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn2 : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp [hn2]

private noncomputable def starGraphIsoCompleteBipartite {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) ≃g
      completeBipartiteGraph Unit (Fin (n - 1)) where
  toFun i := if h : i = ⟨0, by omega⟩ then .inl () else .inr ⟨i.val - 1, by omega⟩
  invFun x := match x with
    | .inl () => ⟨0, by omega⟩
    | .inr k => ⟨k.val + 1, by omega⟩
  left_inv i := by
    by_cases h : i = ⟨0, by omega⟩
    · simp [h]
    · have hi : i.val ≠ 0 := fun h0 ↦ h (Fin.ext h0)
      simp only [h, ↓reduceDIte]
      ext
      simp only
      omega
  right_inv x := by
    rcases x with ⟨⟩ | k
    · simp
    · have hne : (⟨k.val + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      simp [hne]
  map_rel_iff' {i j} := by
    by_cases hi : i = ⟨0, by omega⟩ <;> by_cases hj : j = ⟨0, by omega⟩ <;>
      simp [hi, hj, eq_comm, SimpleGraph.starGraph_adj]

/-- In the star graph $S_n = K_{1, n-1}$ ($n \ge 2$), the central vertex has Randić vertex energy
$\mathcal{RE}_{S_n}(v_0) = 1$. -/
theorem randicVertexEnergy_starGraph_center {n : ℕ} (hn : 2 ≤ n) :
    randicVertexEnergy (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) ⟨0, by omega⟩ = 1 := by
  classical
  let hiso := starGraphIsoCompleteBipartite hn
  have h0 : hiso ⟨0, by omega⟩ = .inl () := by simp [hiso, starGraphIsoCompleteBipartite]
  have : Nonempty (Fin (n - 1)) := Fin.pos_iff_nonempty.mp (by omega)
  rw [← Iso.randicVertexEnergy_eq hiso ⟨0, by omega⟩, h0,
    randicVertexEnergy_completeBipartiteGraph_inl Unit (Fin (n - 1))]
  simp

/-- In the star graph $S_n = K_{1, n-1}$ ($n \ge 2$), every pendant (leaf) vertex $v \ne v_0$ has
Randić vertex energy $\mathcal{RE}_{S_n}(v) = 1 / (n - 1)$. -/
theorem randicVertexEnergy_starGraph_leaf {n : ℕ} (hn : 2 ≤ n) (v : Fin n)
    (hv : v ≠ ⟨0, by omega⟩) :
    randicVertexEnergy (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) v =
      1 / ((n : ℝ) - 1) := by
  classical
  let hiso := starGraphIsoCompleteBipartite hn
  have hv' : hiso v = .inr ⟨v.val - 1, by omega⟩ := by
    simp [hiso, starGraphIsoCompleteBipartite, hv]
  rw [← Iso.randicVertexEnergy_eq hiso v, hv',
    randicVertexEnergy_completeBipartiteGraph_inr Unit (Fin (n - 1)), Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

end CompleteBipartiteAndStar

/-! ### 2. Friendship Graphs $F_n$ (Proposition 4.4) -/

section FriendshipGraph

private def petalPartner {n : ℕ} (p : Σ _ : Fin n, Fin 2) : Σ _ : Fin n, Fin 2 :=
  ⟨p.1, 1 - p.2⟩

private lemma petalPartner_ne {n : ℕ} (p : Σ _ : Fin n, Fin 2) : petalPartner p ≠ p := by
  rcases p with ⟨i, ⟨b, hb⟩⟩
  intro h
  have h2 := eq_of_heq (Sigma.ext_iff.mp h).2
  interval_cases b <;> simp [petalPartner] at h2

private lemma petalPartner_involutive {n : ℕ} (p : Σ _ : Fin n, Fin 2) :
    petalPartner (petalPartner p) = p := by
  rcases p with ⟨i, ⟨b, hb⟩⟩
  interval_cases b <;> exact Sigma.ext rfl (heq_of_eq (by dsimp [petalPartner]))

private lemma petalPartner_eq_iff {n : ℕ} (p q : Σ _ : Fin n, Fin 2) :
    (p ≠ q ∧ p.1 = q.1) ↔ q = petalPartner p := by
  constructor
  · rcases p with ⟨ip, ⟨bp, hbp⟩⟩
    rcases q with ⟨iq, ⟨bq, hbq⟩⟩
    rintro ⟨hne, hfst⟩
    dsimp only at hfst
    subst hfst
    have hne' : (⟨bp, hbp⟩ : Fin 2) ≠ ⟨bq, hbq⟩ := fun h ↦ hne (by rw [h])
    interval_cases bp <;> interval_cases bq <;> simp_all [petalPartner]
  · rintro rfl
    exact ⟨(petalPartner_ne p).symm, rfl⟩

private lemma petalPartner_symm_iff {n : ℕ} (p q : Σ _ : Fin n, Fin 2) :
    q = petalPartner p ↔ p = petalPartner q := by
  rw [← petalPartner_eq_iff, ← petalPartner_eq_iff, ne_comm, eq_comm]

private lemma randicMatrix_friendshipGraph_apply {n : ℕ}
    (u v : Fin 1 ⊕ Σ _ : Fin n, Fin 2) :
    randicMatrix (SimpleGraph.friendshipGraph n) u v =
      match u, v with
      | .inl _, .inl _ => 0
      | .inl _, .inr _ => 1 / (2 * Real.sqrt (n : ℝ))
      | .inr _, .inl _ => 1 / (2 * Real.sqrt (n : ℝ))
      | .inr p, .inr q => if q = petalPartner p then 1 / 2 else 0 := by
  have hsqrt : Real.sqrt (((2 * n : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
    have h4n : (((2 * n : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 4 * (n : ℝ) := by push_cast; ring
    rw [h4n, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rcases u with u₀ | p <;> rcases v with v₀ | q
  · simp [randicMatrix_apply]
  · rw [randicMatrix_apply_of_adj (SimpleGraph.friendshipGraph n)
      (SimpleGraph.friendshipGraph_adj_inl_inr u₀ q),
      SimpleGraph.degree_friendshipGraph_inl, SimpleGraph.degree_friendshipGraph_inr, hsqrt]
  · rw [randicMatrix_apply_of_adj (SimpleGraph.friendshipGraph n)
      (SimpleGraph.friendshipGraph_adj_inr_inl p v₀),
      SimpleGraph.degree_friendshipGraph_inl, SimpleGraph.degree_friendshipGraph_inr,
      mul_comm ((2 : ℕ) : ℝ), hsqrt]
  · change randicMatrix (SimpleGraph.friendshipGraph n) (.inr p) (.inr q) =
      if q = petalPartner p then 1 / 2 else 0
    by_cases h : q = petalPartner p
    · have hadj : (SimpleGraph.friendshipGraph n).Adj (.inr p) (.inr q) :=
        SimpleGraph.friendshipGraph_adj_inr.mpr ((petalPartner_eq_iff p q).mpr h)
      rw [randicMatrix_apply_of_adj (SimpleGraph.friendshipGraph n) hadj,
        SimpleGraph.degree_friendshipGraph_inr, SimpleGraph.degree_friendshipGraph_inr]
      simp only [h, ↓reduceIte]
      have h2 : Real.sqrt ((2 : ℝ) * 2) = 2 := by rw [← sq, Real.sqrt_sq (by norm_num)]
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, h2]
    · have hnadj : ¬ (SimpleGraph.friendshipGraph n).Adj (.inr p) (.inr q) := by
        rw [SimpleGraph.friendshipGraph_adj_inr, petalPartner_eq_iff]
        exact h
      simp only [h, ↓reduceIte, randicMatrix_apply, hnadj]

private lemma card_sigma_fin_two (n : ℕ) :
    Fintype.card (Σ _ : Fin n, Fin 2) = 2 * n := by
  simp [Fintype.card_sigma, mul_comm]

private lemma randicMatrix_friendshipGraph_sq_apply {n : ℕ} (hn : 1 ≤ n)
    (u v : Fin 1 ⊕ Σ _ : Fin n, Fin 2) :
    ((randicMatrix (SimpleGraph.friendshipGraph n)) ^ 2) u v =
      match u, v with
      | .inl _, .inl _ => 1 / 2
      | .inl _, .inr _ => 1 / (4 * Real.sqrt (n : ℝ))
      | .inr _, .inl _ => 1 / (4 * Real.sqrt (n : ℝ))
      | .inr p, .inr q => if p = q then ((n : ℝ) + 1) / (4 * (n : ℝ)) else 1 / (4 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  rw [sq, Matrix.mul_apply, Fintype.sum_sum_type]
  rcases u with u₀ | p <;> rcases v with v₀ | q
  · simp only [Fin.sum_univ_one, randicMatrix_friendshipGraph_apply, mul_zero, zero_add,
      one_div_mul_one_div]
    rw [Finset.sum_const, Finset.card_univ, card_sigma_fin_two, nsmul_eq_mul]
    have hden : (2 * Real.sqrt (n : ℝ)) * (2 * Real.sqrt (n : ℝ)) = 4 * (n : ℝ) := by
      calc
        (2 * Real.sqrt (n : ℝ)) * (2 * Real.sqrt (n : ℝ))
            = 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 4 * (n : ℝ) := by rw [hsqrt_sq]
    rw [hden]; push_cast; field_simp [hn_ne]; ring
  · simp only [Fin.sum_univ_one, randicMatrix_friendshipGraph_apply, zero_mul, zero_add]
    have hsum :
        (∑ r : Σ _ : Fin n, Fin 2,
          (1 / (2 * Real.sqrt (n : ℝ))) * (if q = petalPartner r then (1 / 2 : ℝ) else 0)) =
        (1 / (2 * Real.sqrt (n : ℝ))) * (1 / 2) := by
      simp_rw [← petalPartner_symm_iff q]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]; ring
  · simp only [Fin.sum_univ_one, randicMatrix_friendshipGraph_apply, mul_zero]
    have hsum :
        (∑ r : Σ _ : Fin n, Fin 2,
          (if r = petalPartner p then (1 / 2 : ℝ) else 0) * (1 / (2 * Real.sqrt (n : ℝ)))) =
        (1 / 2) * (1 / (2 * Real.sqrt (n : ℝ))) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]; ring
  · simp only [Fin.sum_univ_one, randicMatrix_friendshipGraph_apply]
    have hfirst : (1 / (2 * Real.sqrt (n : ℝ))) * (1 / (2 * Real.sqrt (n : ℝ))) =
        1 / (4 * (n : ℝ)) := by
      rw [one_div_mul_one_div]; congr 1
      calc
        (2 * Real.sqrt (n : ℝ)) * (2 * Real.sqrt (n : ℝ))
            = 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 4 * (n : ℝ) := by rw [hsqrt_sq]
    have hsecond :
        (∑ r : Σ _ : Fin n, Fin 2,
          (if r = petalPartner p then (1 / 2 : ℝ) else 0) *
            (if q = petalPartner r then (1 / 2 : ℝ) else 0)) =
        if p = q then (1 / 4 : ℝ) else 0 := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        petalPartner_involutive]
      by_cases hpq : p = q
      · subst hpq; simp; norm_num
      · simp [hpq, Ne.symm hpq]
    rw [hfirst, hsecond]
    by_cases hpq : p = q <;> simp [hpq]
    field_simp [hn_ne]; ring

private lemma randicMatrix_friendshipGraph_cubic {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℝ) • ((randicMatrix (SimpleGraph.friendshipGraph n)) ^ 3) -
        randicMatrix (SimpleGraph.friendshipGraph n) =
      (4 : ℝ) • ((randicMatrix (SimpleGraph.friendshipGraph n)) ^ 2) - 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  ext u v
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have h3_eq : ((randicMatrix (SimpleGraph.friendshipGraph n)) ^ 3) u v =
      (randicMatrix (SimpleGraph.friendshipGraph n) *
        (randicMatrix (SimpleGraph.friendshipGraph n)) ^ 2) u v := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]
  rw [h3_eq, Matrix.mul_apply, Fintype.sum_sum_type]
  rcases u with u₀ | p <;> rcases v with v₀ | q
  · simp only [Fin.sum_univ_one, randicMatrix_friendshipGraph_apply,
      randicMatrix_friendshipGraph_sq_apply hn, Subsingleton.elim u₀ v₀, ↓reduceIte]
    rw [Finset.sum_const, Finset.card_univ, card_sigma_fin_two, nsmul_eq_mul]
    have hprod : (1 / (2 * Real.sqrt (n : ℝ))) * (1 / (4 * Real.sqrt (n : ℝ))) =
        1 / (8 * (n : ℝ)) := by
      rw [one_div_mul_one_div]; congr 1
      calc
        (2 * Real.sqrt (n : ℝ)) * (4 * Real.sqrt (n : ℝ))
            = 8 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 8 * (n : ℝ) := by rw [hsqrt_sq]
    rw [hprod]; push_cast; field_simp [hn_ne]; ring
  · simp only [Fin.sum_univ_one, randicMatrix_friendshipGraph_apply,
      randicMatrix_friendshipGraph_sq_apply hn, zero_mul, zero_add, reduceCtorEq, ↓reduceIte]
    have hsum_q :
        (∑ i : Σ _ : Fin n, Fin 2,
          if i = q then ((n : ℝ) + 1) / (4 * (n : ℝ)) else 1 / (4 * (n : ℝ))) = 3 / 4 := by
      have hterm : ∀ i : Σ _ : Fin n, Fin 2,
          (if i = q then ((n : ℝ) + 1) / (4 * (n : ℝ)) else 1 / (4 * (n : ℝ))) =
          1 / (4 * (n : ℝ)) + (if i = q then (1 / 4 : ℝ) else 0) := fun i ↦ by
        split_ifs
        · field_simp [hn_ne]; ring
        · ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        card_sigma_fin_two, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      push_cast; field_simp [hn_ne]; ring
    rw [← Finset.mul_sum, hsum_q]; field_simp [hn_ne, hsqrt_ne]; ring
  · simp only [Fin.sum_univ_one, randicMatrix_friendshipGraph_apply,
      randicMatrix_friendshipGraph_sq_apply hn, reduceCtorEq, ↓reduceIte]
    have hsum :
        (∑ r : Σ _ : Fin n, Fin 2,
          (if r = petalPartner p then (1 / 2 : ℝ) else 0) * (1 / (4 * Real.sqrt (n : ℝ)))) =
        (1 / 2) * (1 / (4 * Real.sqrt (n : ℝ))) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]; field_simp [hsqrt_ne]; ring
  · simp only [Fin.sum_univ_one, randicMatrix_friendshipGraph_apply,
      randicMatrix_friendshipGraph_sq_apply hn, Sum.inr.injEq]
    have hfirst : (1 / (2 * Real.sqrt (n : ℝ))) * (1 / (4 * Real.sqrt (n : ℝ))) =
        1 / (8 * (n : ℝ)) := by
      rw [one_div_mul_one_div]; congr 1
      calc
        (2 * Real.sqrt (n : ℝ)) * (4 * Real.sqrt (n : ℝ))
            = 8 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 8 * (n : ℝ) := by rw [hsqrt_sq]
    have hsecond :
        (∑ r : Σ _ : Fin n, Fin 2,
          (if r = petalPartner p then (1 / 2 : ℝ) else 0) *
            (if r = q then ((n : ℝ) + 1) / (4 * (n : ℝ)) else 1 / (4 * (n : ℝ)))) =
        (1 / 2) *
          (if petalPartner p = q then ((n : ℝ) + 1) / (4 * (n : ℝ)) else 1 / (4 * (n : ℝ))) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hfirst, hsecond]
    by_cases hpq : p = q
    · subst hpq
      have hne : petalPartner p ≠ p := petalPartner_ne p
      simp only [hne, hne.symm, ↓reduceIte]
      field_simp [hn_ne]; ring
    · by_cases hpart : q = petalPartner p
      · subst hpart
        simp only [hpq, ↓reduceIte]
        field_simp [hn_ne]; ring
      · have hpart' : petalPartner p ≠ q := fun h ↦ hpart h.symm
        simp only [hpq, hpart, hpart', ↓reduceIte]
        field_simp [hn_ne]; ring

private lemma randicVertexEnergy_friendshipGraph_eq {n : ℕ} (hn : 1 ≤ n)
    (v : Fin 1 ⊕ Σ _ : Fin n, Fin 2) :
    randicVertexEnergy (SimpleGraph.friendshipGraph n) v =
      1 / 3 + (2 / 3) * ((randicMatrix (SimpleGraph.friendshipGraph n)) ^ 2) v v := by
  let V := Fin 1 ⊕ Σ _ : Fin n, Fin 2
  let G := SimpleGraph.friendshipGraph n
  let hH := isHermitian_randicMatrix G
  have hY : (hH.eigenvectorUnitary : Matrix V V ℝ) *
      (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ = 1 := by
    have hu := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hYtY : (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ *
      (hH.eigenvectorUnitary : Matrix V V ℝ) = 1 := mul_eq_one_comm.mp hY
  have hR : randicMatrix G = (hH.eigenvectorUnitary : Matrix V V ℝ) *
      Matrix.diagonal hH.eigenvalues * (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hcol : ∑ j : V, ((hH.eigenvectorUnitary : Matrix V V ℝ) v j) ^ 2 = 1 := by
    have hvv := congrFun (congrFun hY v) v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte, ← sq]
      at hvv
    exact hvv
  have heig : ∀ j : V, |hH.eigenvalues j| = 1 / 3 + (2 / 3) * hH.eigenvalues j ^ 2 := by
    intro j
    have hpow2 : (randicMatrix G) ^ 2 = (hH.eigenvectorUnitary : Matrix V V ℝ) *
        Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 2) *
        (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
      calc
        (randicMatrix G) ^ 2 =
            Polynomial.aeval (randicMatrix G) (Polynomial.monomial 2 (1 : ℝ)) := by
          simp [Polynomial.aeval_monomial]
        _ = _ := by
          conv_lhs => rw [hR]
          rw [aeval_orth_conj_diagonal hY hH.eigenvalues (Polynomial.monomial 2 (1 : ℝ))]
          simp
    have hpow3 : (randicMatrix G) ^ 3 = (hH.eigenvectorUnitary : Matrix V V ℝ) *
        Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 3) *
        (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
      calc
        (randicMatrix G) ^ 3 =
            Polynomial.aeval (randicMatrix G) (Polynomial.monomial 3 (1 : ℝ)) := by
          simp [Polynomial.aeval_monomial]
        _ = _ := by
          conv_lhs => rw [hR]
          rw [aeval_orth_conj_diagonal hY hH.eigenvalues (Polynomial.monomial 3 (1 : ℝ))]
          simp
    have hcub := randicMatrix_friendshipGraph_cubic hn
    conv_lhs at hcub => arg 1; rw [hpow3]
    conv_lhs at hcub => arg 2; rw [hR]
    conv_rhs at hcub => arg 1; rw [hpow2]
    have hdiag_eq :
        (4 : ℝ) • Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 3) -
          Matrix.diagonal hH.eigenvalues =
        (4 : ℝ) • Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ 2) - 1 := by
      have hconj := congrArg (fun M ↦
        (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ * M * (hH.eigenvectorUnitary : Matrix V V ℝ)) hcub
      have hunit : ∀ D : Matrix V V ℝ,
          (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ * ((hH.eigenvectorUnitary : Matrix V V ℝ) *
            D * (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ) *
            (hH.eigenvectorUnitary : Matrix V V ℝ) = D := fun D ↦ by
        calc
          _ = ((hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ * (hH.eigenvectorUnitary : Matrix V V ℝ)) *
                D *
                ((hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ *
                  (hH.eigenvectorUnitary : Matrix V V ℝ)) := by
                simp only [Matrix.mul_assoc]
          _ = D := by rw [hYtY, Matrix.one_mul, Matrix.mul_one]
      simpa only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, hunit, hYtY] using hconj
    have hj_eq : 4 * hH.eigenvalues j ^ 3 - hH.eigenvalues j = 4 * hH.eigenvalues j ^ 2 - 1 := by
      simpa using congrFun (congrFun hdiag_eq j) j
    have hfac : (hH.eigenvalues j - 1) * (2 * hH.eigenvalues j - 1) *
        (2 * hH.eigenvalues j + 1) = 0 := by linarith [hj_eq]
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rw [sub_eq_zero.mp h1]; norm_num
      · rw [show hH.eigenvalues j = 1 / 2 by linarith]; norm_num
    · rw [show hH.eigenvalues j = -1 / 2 by linarith]; norm_num
  rw [randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs G v,
    randicMatrix_pow_diag_eq_sum_sq_mul_pow G hY hR 2 v]
  simp_rw [heig]
  calc
    ∑ j : V, ((hH.eigenvectorUnitary : Matrix V V ℝ) v j) ^ 2 *
          (1 / 3 + (2 / 3) * hH.eigenvalues j ^ 2)
        = (∑ j : V, ((hH.eigenvectorUnitary : Matrix V V ℝ) v j) ^ 2) * (1 / 3) +
          (2 / 3) * ∑ j : V, ((hH.eigenvectorUnitary : Matrix V V ℝ) v j) ^ 2 *
            hH.eigenvalues j ^ 2 := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 1 / 3 + (2 / 3) * ∑ j : V, ((hH.eigenvectorUnitary : Matrix V V ℝ) v j) ^ 2 *
          hH.eigenvalues j ^ 2 := by rw [hcol, one_mul]

/-- In the friendship graph $F_n$ (`SimpleGraph.friendshipGraph n`, $n \ge 1$), the common hub
vertex `.inl u` has Randić vertex energy $\mathcal{RE}_{F_n}(v_0) = 2 / 3$. -/
theorem randicVertexEnergy_friendshipGraph_center {n : ℕ} (hn : 1 ≤ n) (u : Fin 1) :
    randicVertexEnergy (SimpleGraph.friendshipGraph n) (.inl u) = 2 / 3 := by
  rw [randicVertexEnergy_friendshipGraph_eq hn (.inl u),
    randicMatrix_friendshipGraph_sq_apply hn (.inl u) (.inl u)]
  norm_num

/-- In the friendship graph $F_n$ (`SimpleGraph.friendshipGraph n`, $n \ge 1$), every non-central
petal vertex `.inr p` has Randić vertex energy $\mathcal{RE}_{F_n}(v) = (3n + 1) / (6n)$. -/
theorem randicVertexEnergy_friendshipGraph_petal {n : ℕ} (hn : 1 ≤ n)
    (p : Σ _ : Fin n, Fin 2) :
    randicVertexEnergy (SimpleGraph.friendshipGraph n) (.inr p) =
      (3 * (n : ℝ) + 1) / (6 * (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [randicVertexEnergy_friendshipGraph_eq hn (.inr p),
    randicMatrix_friendshipGraph_sq_apply hn (.inr p) (.inr p)]
  simp only [↓reduceIte]
  field_simp [hn_ne]
  ring

/-- The friendship graph $F_n$ (`SimpleGraph.friendshipGraph n`, $n \ge 1$) has total Randić
energy $\mathcal{RE}(F_n) = n + 1$. -/
theorem randicEnergy_friendshipGraph {n : ℕ} (hn : 1 ≤ n) :
    randicEnergy (SimpleGraph.friendshipGraph n) = (n : ℝ) + 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← sum_randicVertexEnergy_eq_randicEnergy (SimpleGraph.friendshipGraph n),
    Fintype.sum_sum_type]
  simp only [randicVertexEnergy_friendshipGraph_center hn,
    randicVertexEnergy_friendshipGraph_petal hn, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, card_sigma_fin_two, nsmul_eq_mul]
  push_cast
  field_simp [hn_ne]
  ring

end FriendshipGraph

end Papers.arxiv_2509_22539
