module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Eslahchi, E. Kokabifar, "Prescribed
   Eigenvalues via Optimal Perturbation of main-diagonal submatrix", arXiv:2510.18486,
   https://arxiv.org/abs/2510.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18486.SoutheastPerturbation

import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Compiling Errata Counterexamples (`arXiv:2510.18486v1`)

This module supplies genuine complex-matrix witnesses demonstrating the five printed mathematical
discrepancies documented in `Papers/arxiv_2510_18486/README.md` (`## Formalization Notes`):

1. **`erratum_theorem2_2_rank_formula_counterexample`** (Theorem 2.2 `\label{mainrank3}` and
   `\label{rho}`, lines 138–141, 203–206, 450–453): `[A; B]` is non-conformable/false in place of
   `[A; C]` (`rank([A; B]) ≠ rank([A; C])` on `1 × 1` blocks).
2. **`erratum_theorem2_2_schur_arg_counterexample`** (Theorem 2.2 `\label{mainrank3}`, line 149):
   evaluating `s_{r - ρ + 1}(S(X))` at the bound minimizer `X` instead of `S(D)` yields `0 ≠ 1`.
3. **`erratum_lemma3_3_lower_triangle_counterexample`** (Lemma 3.3 `\label{tend20}`, lines
   503–505): in the active regime `2 < k * n₁ = 6`, the lower-triangular `(1, 0)` block of
   `S₂(D, γ₀)` (`i > j`) vanishes (`rank = 0 < 2`) and `1 ≤ s₂(Q_A(t • γ₀))` for all `t`
   (contradicting `s₂(Q_A(γ)) → 0`), whereas `s₂(S₂(D, t • γ₀)) → 0` for upper-triangular `i < j`.
4. **`erratum_section2_2_column_order_counterexample`** (Section 2.2 lines 354–374 and Section 3.2
   lines 554–559): for a genuine simple global maximizer with `0 < α = 1`, `hUV`, `hV`, and
   `lam 0 ≠ lam 1`, `K_{X_*} W = W E` holds with reversed diagonal `(λ₂, λ₁)` on `E` and fails
   with forward diagonal `(λ₁, λ₂)`.
5. **`erratum_lemma3_4_full_rank_counterexample`** (Lemma 3.4 `\label{lem3k}`, lines 508–511):
   for `k = 3` and strictly positive `γ_*`, all invertibility (`A - λ_i I`, `M_i`, `N_{ij}`) and
   simple-maximizer hypotheses hold, yet every unit singular pair `(u, v)` at `s_6(S_3(D, γ_*))`
   fails full column rank.

## Main declarations

- `Papers.arxiv_2510_18486.erratum_theorem2_2_rank_formula_counterexample`
- `Papers.arxiv_2510_18486.erratum_theorem2_2_schur_arg_counterexample`
- `Papers.arxiv_2510_18486.erratum_lemma3_3_lower_triangle_counterexample`
- `Papers.arxiv_2510_18486.erratum_section2_2_column_order_counterexample`
- `Papers.arxiv_2510_18486.erratum_lemma3_4_full_rank_counterexample`

## Source correspondence

- `K_eigenvalue_SBMD.tex`, lines 138–149, 202–207, 361–374,
  450–454, 503–511, and 554–559; see `Papers/arxiv_2510_18486/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18486

section ErrataCounterexamples

open Matrix WithLp Filter Set
open scoped InnerProductSpace

/-- **Erratum 1 counterexample (Theorem 2.2 `\label{mainrank3}` and `\label{rho}`, lines 138–141,
203–206, 450–453):**
On `A = 0`, `B = !![1]`, `C = 0`, `D = 0` (`1 × 1`), `rank([A; B]) = 1 ≠ 0 = rank([A; C])`, so
substituting `B` for `C` in `\label{rho}` violates the generalized Schur rank identity. -/
theorem erratum_theorem2_2_rank_formula_counterexample :
    ∃ (A B C D : Matrix (Fin 1) (Fin 1) ℂ),
      (Matrix.fromRows A B).rank ≠ (Matrix.fromRows A C).rank ∧
      (seBlockPerturb A B C D).rank =
        blockBorderRank A B C + (compressedSchur A B C D).rank := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := 0
  let B : Matrix (Fin 1) (Fin 1) ℂ := !![1]
  let C : Matrix (Fin 1) (Fin 1) ℂ := 0
  let D : Matrix (Fin 1) (Fin 1) ℂ := 0
  refine ⟨A, B, C, D, ?_, ?_⟩
  · have hAB : (Matrix.fromRows A B).rank = 1 := by
      refine le_antisymm (Matrix.rank_le_card_width _) ?_
      have h1 : (Matrix.fromRows A B).mulVec (![1]) ≠ 0 := by
        intro h; have := congrFun h (Sum.inr 0); simp [A, B, mulVec, dotProduct] at this
      refine Nat.pos_of_ne_zero fun h0 ↦ h1 ?_
      have hbot : LinearMap.range (Matrix.fromRows A B).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      have hmem : (Matrix.fromRows A B).mulVec (![1]) ∈
          LinearMap.range (Matrix.fromRows A B).mulVecLin := ⟨![1], rfl⟩
      rwa [hbot, Submodule.mem_bot] at hmem
    have hAC : (Matrix.fromRows A C).rank = 0 := by
      have h0 : Matrix.fromRows A C = 0 := by ext (i | i) j <;> simp [A, C]
      rw [h0, Matrix.rank_zero]
    omega
  · have hK : (seBlockPerturb A B C D).rank = 1 := by
      refine le_antisymm ?_ ?_
      · have hmul : seBlockPerturb A B C D =
            Matrix.of (fun r (_ : Unit) ↦ seBlockPerturb A B C D r (Sum.inr 0)) *
              Matrix.of (fun (_ : Unit) c ↦ if c = Sum.inr 0 then (1 : ℂ) else 0) := by
          ext (r | r) (j | j) <;> fin_cases r <;> fin_cases j <;>
            simp [Matrix.mul_apply, A, B, C, D, seBlockPerturb_def]
        rw [hmul]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
      · have h1 : (seBlockPerturb A B C D).mulVec (Sum.elim 0 ![1]) ≠ 0 := by
          intro h; have := congrFun h (Sum.inl 0)
          simp [seBlockPerturb_def, A, B, C, D, mulVec, dotProduct] at this
        refine Nat.pos_of_ne_zero fun h0 ↦ h1 ?_
        have hbot : LinearMap.range (seBlockPerturb A B C D).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp h0
        have hmem : (seBlockPerturb A B C D).mulVec (Sum.elim 0 ![1]) ∈
            LinearMap.range (seBlockPerturb A B C D).mulVecLin := ⟨Sum.elim 0 ![1], rfl⟩
        rwa [hbot, Submodule.mem_bot] at hmem
    have hborder : blockBorderRank A B C = 1 := by
      have hAB_rank : (Matrix.fromCols A B).rank = 1 := by
        refine le_antisymm (Matrix.rank_le_card_height _) ?_
        have h1 : (Matrix.fromCols A B).mulVec (Sum.elim 0 ![1]) ≠ 0 := by
          intro h; have := congrFun h 0; simp [A, B, mulVec, dotProduct] at this
        refine Nat.pos_of_ne_zero fun h0 ↦ h1 ?_
        have hbot : LinearMap.range (Matrix.fromCols A B).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp h0
        have hmem : (Matrix.fromCols A B).mulVec (Sum.elim 0 ![1]) ∈
            LinearMap.range (Matrix.fromCols A B).mulVecLin := ⟨Sum.elim 0 ![1], rfl⟩
        rwa [hbot, Submodule.mem_bot] at hmem
      have hAC0 : Matrix.fromRows A C = 0 := by ext (i | i) j <;> simp [A, C]
      simp [blockBorderRank_def, hAB_rank, hAC0, A]
    have hS : (compressedSchur A B C D).rank = 0 := by
      have hS0 : compressedSchur A B C D = 0 := by
        ext i j; fin_cases i; fin_cases j
        simp [compressedSchur_def, colDefect_def, rowDefect_def, A, B, C, D]
      rw [hS0, Matrix.rank_zero]
    omega

open scoped Matrix.Norms.L2Operator in
/-- **Erratum 2 counterexample (Theorem 2.2 `\label{mainrank3}`, line 149):**
On `A = 0`, `B = 0`, `C = 0`, `D = !![1]`, `X = 0` (`1 × 1`, `r = 0`, `ρ = 0 < 1`), the matrix `X`
achieves the minimum rank-constrained perturbation distance `‖X - D‖ = 1 = s_0(S(D))`, whereas
evaluating the right-hand side at the bound variable `S(X)` yields `s_0(S(X)) = 0 ≠ 1`. -/
theorem erratum_theorem2_2_schur_arg_counterexample :
    ∃ (A B C D X : Matrix (Fin 1) (Fin 1) ℂ),
      blockBorderRank A B C = 0 ∧
      0 < (seBlockPerturb A B C D).rank ∧
      (seBlockPerturb A B C X).rank ≤ 0 ∧
      IsLeast { t : ℝ | ∃ Y : Matrix (Fin 1) (Fin 1) ℂ,
          (seBlockPerturb A B C Y).rank ≤ 0 ∧ ‖Y - D‖ = t } ‖X - D‖ ∧
      ‖X - D‖ = (toEuclideanLin (compressedSchur A B C D)).singularValues 0 ∧
      (toEuclideanLin (compressedSchur A B C X)).singularValues 0 ≠ ‖X - D‖ := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := 0
  let B : Matrix (Fin 1) (Fin 1) ℂ := 0
  let C : Matrix (Fin 1) (Fin 1) ℂ := 0
  let D : Matrix (Fin 1) (Fin 1) ℂ := !![1]
  let X : Matrix (Fin 1) (Fin 1) ℂ := 0
  have hρ : blockBorderRank A B C = 0 := by
    have h1 : Matrix.fromCols A B = 0 := by ext i (j | j) <;> simp [A, B]
    have h2 : Matrix.fromRows A C = 0 := by ext (i | i) j <;> simp [A, C]
    simp [blockBorderRank_def, h1, h2, A]
  have hKD : 0 < (seBlockPerturb A B C D).rank := by
    have h1 : (seBlockPerturb A B C D).mulVec (Sum.elim 0 ![1]) ≠ 0 := by
      intro h; have h0 := congrFun h (Sum.inr 0)
      simp [seBlockPerturb_def, A, B, C, D, mulVec, dotProduct] at h0
    refine Nat.pos_of_ne_zero fun hr ↦ h1 ?_
    have hbot : LinearMap.range (seBlockPerturb A B C D).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr
    have hmem : (seBlockPerturb A B C D).mulVec (Sum.elim 0 ![1]) ∈
        LinearMap.range (seBlockPerturb A B C D).mulVecLin := ⟨Sum.elim 0 ![1], rfl⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  have hKX : (seBlockPerturb A B C X).rank ≤ 0 := by
    have h0 : seBlockPerturb A B C X = 0 := by ext (i | i) (j | j) <;> simp [A, B, C, X]
    rw [h0, Matrix.rank_zero]
  have hnorm : ‖X - D‖ = 1 := by
    have hsub : X - D = -Matrix.diagonal ![1] := by
      ext i j; fin_cases i; fin_cases j; simp [X, D]
    rw [hsub, norm_neg, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i; simp
    · simpa using (norm_le_pi_norm (![(1 : ℂ)]) 0)
  have hSD : (toEuclideanLin (compressedSchur A B C D)).singularValues 0 = 1 := by
    have hS_eq : compressedSchur A B C D = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j
      simp [compressedSchur_def, colDefect_def, rowDefect_def, A, B, C, D]
    rw [hS_eq]
    let T := toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let b1 := EuclideanSpace.basisFun (Fin 1) ℂ
    have hadj : LinearMap.adjoint T ∘ₗ T = LinearMap.id := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change toLpLin 2 2 (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ ∘ₗ
          toLpLin 2 2 (1 : Matrix (Fin 1) (Fin 1) ℂ) = LinearMap.id
      rw [← Matrix.toLpLin_mul_same, Matrix.conjTranspose_one, Matrix.one_mul]
      ext x i; simp
    have he : ∀ r : Fin 1, (LinearMap.adjoint T ∘ₗ T) (b1 r) = ((1 : ℝ) : ℂ) • b1 r := by
      intro r; simp [hadj]
    have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      b1 antitone_const he ⟨0, by decide⟩
    change T.singularValues 0 ^ 2 = 1 at hsq
    nlinarith [T.singularValues_nonneg 0]
  have hSX : (toEuclideanLin (compressedSchur A B C X)).singularValues 0 = 0 := by
    have hS0 : compressedSchur A B C X = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [compressedSchur_def, colDefect_def, rowDefect_def, A, B, C, X]
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range, hS0]
    simp
  have hleast : IsLeast { t : ℝ | ∃ Y : Matrix (Fin 1) (Fin 1) ℂ,
      (seBlockPerturb A B C Y).rank ≤ 0 ∧ ‖Y - D‖ = t } ‖X - D‖ := by
    have hbase := isLeast_l2_opNorm_sub_of_rank_seBlockPerturb_le A B C D (by rw [hρ])
    simpa [hρ, hSD, hnorm] using hbase
  refine ⟨A, B, C, D, X, hρ, hKD, hKX, hleast, hnorm.trans hSD.symm, ?_⟩
  rw [hSX, hnorm]; norm_num

private lemma le_singularValues_of_subspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {idx : ℕ} (hidx : idx < Fintype.card ι)
    (V : Submodule ℂ (EuclideanSpace ℂ ι)) (hV : idx + 1 ≤ Module.finrank ℂ V)
    {c : ℝ} (_hc : 0 ≤ c) (hle : ∀ x ∈ V, c ^ 2 * ‖x‖ ^ 2 ≤ ‖M.toEuclideanLin x‖ ^ 2) :
    c ≤ (toEuclideanLin M).singularValues idx := by
  let T := toEuclideanLin M
  let H := LinearMap.adjoint T ∘ₗ T
  have hH : H.IsSymmetric := T.isSymmetric_adjoint_comp_self
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  obtain ⟨x, hxV, hxnorm, hxle⟩ :=
    hH.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hn ⟨idx, hidx⟩ V hV
  have hinner : RCLike.re ⟪H x, x⟫_ℂ = ‖T x‖ ^ 2 := by
    change (⟪(LinearMap.adjoint T) (T x), x⟫_ℂ).re = ‖T x‖ ^ 2
    rw [LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    simp [sq]
  have hsq_le : c ^ 2 ≤ T.singularValues idx ^ 2 := by
    rw [T.sq_singularValues_of_lt hn hidx]
    have hcx := hle x hxV
    rw [hxnorm, one_pow, mul_one] at hcx
    exact hcx.trans (hinner ▸ hxle)
  nlinarith [T.singularValues_nonneg idx]

/-- **Erratum 3 counterexample (Lemma 3.3 `\label{tend20}`, lines 503–505):**
For `k = 2`, `ι₁ = Fin 3`, `ι₂ = Fin 2` (`2 < 6 = Fintype.card (Fin 2 × Fin 3)`, active regime),
`A = 2 • 1`, `B = 0`, `C = 0`, `D = 3 • 1`, `lam = ![0, 1]`, and `γ₀ i j = if i < j then 1 else 0`,
the lower-triangular `(1, 0)` block of `S₂(D, γ₀)` (`i = 1 > 0 = j`) has rank `0 < 2` and
`1 ≤ s_2(Q_A(t • γ₀))` for all `t : ℝ` (so `¬ Tendsto ... (nhds 0)`), whereas
`s_2(S₂(D, t • γ₀)) → 0` as `t → ∞` (with `0`-based index `2` corresponding to `s_3`). -/
theorem erratum_lemma3_3_lower_triangle_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 3) (Fin 2) ℂ)
      (C : Matrix (Fin 2) (Fin 3) ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ)
      (lam : Fin 2 → ℂ) (γ₀ : Fin 2 → Fin 2 → ℂ),
      2 < Fintype.card (Fin 2 × Fin 3) ∧
      γ₀ 0 1 ≠ 0 ∧
      lam 0 ≠ lam 1 ∧
      (∀ i : Fin 2, IsUnit (A - lam i • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∧
      2 ≤ (schurBlockCoupling A B C lam 0 1).rank ∧
      (Matrix.of (fun r s : Fin 2 ↦ reducedPencil A B C D lam γ₀ (1, r) (0, s))).rank < 2 ∧
      (∀ t : ℝ, 1 ≤ (toEuclideanLin (shiftedPencil A lam ((t : ℂ) • γ₀))).singularValues 2) ∧
      ¬ Filter.Tendsto
          (fun t : ℝ ↦ (toEuclideanLin (shiftedPencil A lam ((t : ℂ) • γ₀))).singularValues 2)
          Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun t : ℝ ↦ (toEuclideanLin (reducedPencil A B C D lam ((t : ℂ) • γ₀))).singularValues 2)
        Filter.atTop (nhds 0) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • 1
  let B : Matrix (Fin 3) (Fin 2) ℂ := 0
  let C : Matrix (Fin 2) (Fin 3) ℂ := 0
  let D : Matrix (Fin 2) (Fin 2) ℂ := (3 : ℂ) • 1
  let lam : Fin 2 → ℂ := ![0, 1]
  let γ₀ : Fin 2 → Fin 2 → ℂ := fun i j ↦ if i < j then 1 else 0
  have hA : ∀ i : Fin 2, IsUnit (A - lam i • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    intro i; fin_cases i
    · refine ⟨⟨(2 : ℂ) • 1, (2 : ℂ)⁻¹ • 1, ?_, ?_⟩, ?_⟩ <;>
        ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [A, lam, Matrix.mul_apply, Fin.sum_univ_three]
    · refine ⟨⟨1, 1, mul_one _, mul_one _⟩, ?_⟩
      ext a b; fin_cases a <;> fin_cases b <;> simp [A, lam] <;> norm_num
  have hN : ∀ i j : Fin 2, i < j → 2 ≤ (schurBlockCoupling A B C lam i j).rank := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
    have h1 : schurBlockCoupling A B C lam 0 1 = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [schurBlockCoupling_def, B, C]
    change 2 ≤ (schurBlockCoupling A B C lam 0 1).rank
    rw [h1, Matrix.rank_one, Fintype.card_fin]
  have hge1 : ∀ t : ℝ,
      1 ≤ (toEuclideanLin (shiftedPencil A lam ((t : ℂ) • γ₀))).singularValues 2 := by
    intro t
    let L : (Fin 3 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 3) :=
      { toFun := fun c ↦ WithLp.toLp 2 (fun p ↦ if p.1 = 1 then c p.2 else 0)
        map_add' := fun _ _ ↦ by ext ⟨i, r⟩; fin_cases i <;> simp
        map_smul' := fun _ _ ↦ by ext ⟨i, r⟩; fin_cases i <;> simp }
    have hL_inj : Function.Injective L := fun c₁ c₂ h ↦ funext fun r ↦ by
      have hr := congrArg (fun z : EuclideanSpace ℂ (Fin 2 × Fin 3) ↦ z (1, r)) h
      simpa [L] using hr
    have hV_dim : 3 ≤ Module.finrank ℂ (LinearMap.range L) := by
      rw [LinearMap.finrank_range_of_inj hL_inj,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    refine le_singularValues_of_subspace _ (by simp) (LinearMap.range L) hV_dim zero_le_one
      fun x hx ↦ ?_
    rcases hx with ⟨c, rfl⟩
    have hx_norm : ‖L c‖ ^ 2 = ∑ r : Fin 3, ‖c r‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [L]
    have hL0 (s : Fin 3) : (L c).ofLp (0, s) = 0 := by simp [L]
    have hL1 (s : Fin 3) : (L c).ofLp (1, s) = c s := by simp [L]
    have hTx_eq :
        (shiftedPencil A lam ((t : ℂ) • γ₀)).toEuclideanLin (L c) =
          WithLp.toLp 2 (fun p : Fin 2 × Fin 3 ↦ if p.1 = 0 then (t : ℂ) * c p.2 else c p.2) := by
      apply WithLp.ofLp_injective 2; ext ⟨i, r⟩
      simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, hL0, hL1, mul_zero, Finset.sum_const_zero, zero_add,
        WithLp.ofLp_toLp]
      fin_cases i
      · rw [Finset.sum_eq_single r]
        · simp [A, lam, γ₀]
        · intro b _ hb
          simp [A, lam, γ₀, hb.symm]
        · simp
      · rw [Finset.sum_eq_single r]
        · simp [A, lam, γ₀]; ring
        · intro b _ hb
          simp [A, lam, γ₀, hb.symm]
        · simp
    have hTx_norm :
        ‖(shiftedPencil A lam ((t : ℂ) • γ₀)).toEuclideanLin (L c)‖ ^ 2 =
          ∑ r : Fin 3, (‖(t : ℂ) * c r‖ ^ 2 + ‖c r‖ ^ 2) := by
      rw [hTx_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [Finset.sum_add_distrib]
    rw [one_pow, one_mul, hx_norm, hTx_norm]
    exact Finset.sum_le_sum fun r _ ↦ le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨A, B, C, D, lam, γ₀, by simp, by simp [γ₀], by simp [lam], hA,
    hN 0 1 (by decide), ?_, hge1, ?_, ?_⟩
  · have hzero :
        Matrix.of (fun r s : Fin 2 ↦ reducedPencil A B C D lam γ₀ (1, r) (0, s)) = 0 := by
      ext r s
      rw [Matrix.of_apply, reducedPencil_block_apply A B C D lam γ₀ hA 1 0 r s]
      simp
    rw [hzero, Matrix.rank_zero]
    decide
  · intro htend
    have hle := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hge1
    linarith
  · have hres := tendsto_singularValues_reducedPencil_ray_zero
      (hk := by omega) (hkm := by simp) A B C D lam γ₀ hA hN
      ⟨0, 1, by decide, by simp [γ₀]⟩
    simpa using hres

open scoped ComplexOrder Matrix.Norms.L2Operator in
/-- **Erratum 4 counterexample (Section 2.2 lines 354–374 and Section 3.2 lines 554–559):**
On `A = !![2]`, `B = 0`, `C = 0`, `D = !![1, 0; -1, 2]`, `lam = ![0, 1]`,
`γ_star i j = if i < j then 1 else 0`, `α = 1 > 0`, and
`u = v = fun p ↦ if p.1 = p.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0`, `γ_star` is a global
maximizer of `s₂(S₂(D, γ))` with simple singular value `s₂(S₂(D, γ_star)) = 1 > 0`,
`IsUnitSingularPair S 1 u v`, `(blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v`,
`Function.Injective (blockCols v).mulVec`, and `X_* = !![0, 0; -1, 1] ≠ D`. Here
`K_{X_*} * W = W * seUpperTriangularTarget lam γ_star` (with reversed diagonal `(lam 1, lam 0)`),
whereas keeping the forward diagonal `(lam 0, lam 1)` inside `E` breaks `K_{X_*} * W = W * E`. -/
theorem erratum_section2_2_column_order_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℂ) (B : Matrix (Fin 1) (Fin 2) ℂ)
      (C : Matrix (Fin 2) (Fin 1) ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ)
      (lam : Fin 2 → ℂ) (γ_star : Fin 2 → Fin 2 → ℂ) (α : ℝ)
      (u v : Fin 2 × Fin 2 → ℂ),
      let S := reducedPencil A B C D lam γ_star
      let X_star := D + optimalBlockDelta α (blockCols u) (blockCols v)
      let W := seInvariantBasisMatrix A B lam γ_star v
      lam 0 ≠ lam 1 ∧
      0 < α ∧
      (∀ i : Fin 2, IsUnit (A - lam i • 1)) ∧
      (toEuclideanLin S).singularValues 2 = α ∧
      IsSimpleSingularValue S 2 ∧
      IsMaxOn (fun γ ↦ (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues 2)
        Set.univ γ_star ∧
      IsUnitSingularPair S α u v ∧
      (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v ∧
      Function.Injective (blockCols v).mulVec ∧
      X_star ≠ D ∧
      seBlockPerturb A B C X_star * W = W * seUpperTriangularTarget lam γ_star ∧
      seBlockPerturb A B C X_star * W ≠
        W * seUpperTriangularTarget (fun i : Fin 2 ↦ lam i.rev) γ_star := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := !![2]
  let B : Matrix (Fin 1) (Fin 2) ℂ := 0
  let C : Matrix (Fin 2) (Fin 1) ℂ := 0
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -1, 2]
  let lam : Fin 2 → ℂ := ![0, 1]
  let γ_star : Fin 2 → Fin 2 → ℂ := fun i j ↦ if i < j then 1 else 0
  let c₀ : ℝ := (Real.sqrt 2)⁻¹
  let c : ℂ := (c₀ : ℂ)
  let u : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then c else 0
  let v : Fin 2 × Fin 2 → ℂ := u
  have hlam_ne : lam 0 ≠ lam 1 := by simp [lam]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hc₀_ne : c₀ ≠ 0 := inv_ne_zero hsqrt2_ne
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀_ne
  have hc₀_sq : c₀ * c₀ = 2⁻¹ := by
    dsimp only [c₀]
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  have hc_sq : c * c = (2⁻¹ : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, hc₀_sq, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hc_star_mul : starRingEnd ℂ c * c = (2⁻¹ : ℂ) := by
    rw [show starRingEnd ℂ c = c from Complex.conj_ofReal c₀, hc_sq]
  have hA : ∀ i : Fin 2, IsUnit (A - lam i • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    intro i; fin_cases i
    · refine ⟨⟨!![2], !![(2 : ℂ)⁻¹], ?_, ?_⟩, ?_⟩ <;>
        ext a b <;> fin_cases a <;> fin_cases b <;> norm_num [A, lam]
    · refine ⟨⟨!![1], !![1], ?_, ?_⟩, ?_⟩ <;>
        ext a b <;> fin_cases a <;> fin_cases b <;> norm_num [A, lam]
  let S := reducedPencil A B C D lam γ_star
  have hS_entry (p q : Fin 2 × Fin 2) :
      S p q = !![(1 : ℂ), 0, 1, 0; -1, 2, 0, 1; 0, 0, 0, 0; 0, 0, -1, 1]
        (finProdFinEquiv p) (finProdFinEquiv q) := by
    rcases p with ⟨i, r⟩; rcases q with ⟨j, s⟩
    rw [show S (i, r) (j, s) = reducedPencil A B C D lam γ_star (i, r) (j, s) from rfl]
    rw [reducedPencil_block_apply A B C D lam γ_star hA i j r s]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp [schurBlockDiag_def, schurBlockCoupling_def, B, C, D, lam, γ_star,
        finProdFinEquiv]; norm_num
  have huv : IsUnitSingularPair S 1 u v := by
    rw [isUnitSingularPair_def]
    have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [u, c, Complex.norm_real]
      have hc₀_norm : ‖c₀‖ ^ 2 = (2⁻¹ : ℝ) := by
        rw [Real.norm_eq_abs, sq_abs, sq, hc₀_sq]
      linarith
    refine ⟨hu_norm, hu_norm, ?_, ?_⟩
    · ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
        simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hS_entry, u, v,
          finProdFinEquiv]
    · ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
        simp [mulVec, dotProduct, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, hS_entry, u, v, finProdFinEquiv, c]
  have hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v := rfl
  have hV : Function.Injective (blockCols v).mulVec := by
    intro x y hxy; ext i
    have hi : c * x i = c * y i := by
      have hi' := congrFun hxy i
      fin_cases i <;>
        simpa [mulVec, dotProduct, Fin.sum_univ_two, blockCols_apply, v, u] using hi'
    exact mul_left_cancel₀ hc_ne hi
  have hKW := seBlockPerturb_mul_seInvariantBasisMatrix A B C D lam γ_star 1 u v
    hA huv.mulVec_right hV
  have hdvd : (∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i))) ∣
      (seBlockPerturb A B C (D + optimalBlockDelta 1 (blockCols u) (blockCols v))).charpoly :=
    prod_X_sub_C_dvd_charpoly_seBlockPerturb_optimal A B C D lam γ_star 1 u v
      hA huv.mulVec_right hV
  have hDelta : optimalBlockDelta 1 (blockCols u) (blockCols v) = -1 := by
    have hVgram : (blockCols v)ᴴ * blockCols v = (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, blockCols_apply,
          v, u, hc_star_mul]
    have hVinv : ((blockCols v)ᴴ * blockCols v)⁻¹ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hVgram, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    rw [optimalBlockDelta_def, Matrix.pinv_eq_of_mulVec_injective hV, hVinv]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, blockCols_apply,
        u, v, show c * starRingEnd ℂ c = (2⁻¹ : ℂ) by rw [mul_comm, hc_star_mul]]
  have hX_eq : D + optimalBlockDelta 1 (blockCols u) (blockCols v) = !![0, 0; -1, 1] := by
    rw [hDelta]; ext a b; fin_cases a <;> fin_cases b <;> norm_num [D]
  have hX_norm : ‖(D + optimalBlockDelta 1 (blockCols u) (blockCols v)) - D‖ = 1 := by
    rw [add_sub_cancel_left, hDelta, norm_neg,
      show (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun _ ↦ 1) from
        Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal]
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp) ?_
    simp
  have hupper_all : ∀ γ : Fin 2 → Fin 2 → ℂ,
      (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues 2 ≤ 1 := fun γ ↦ by
    have hle := singularValues_reducedPencil_le_l2_opNorm_sub (by decide : 1 ≤ 2)
      (by decide) A B C D (D + optimalBlockDelta 1 (blockCols u) (blockCols v)) lam γ hA hdvd
    exact hle.trans_eq hX_norm
  have hge1 : 1 ≤ (toEuclideanLin S).singularValues 2 := by
    let L3 : (Fin 3 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      { toFun := fun a ↦ WithLp.toLp 2 fun p ↦ match p with
          | (0, 0) => a 0 | (0, 1) => a 1 | (1, 0) => a 2 | (1, 1) => a 0 + a 1 - a 2
        map_add' := fun _ _ ↦ by ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;> simp; ring
        map_smul' := fun _ _ ↦ by ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;> simp; ring }
    have hL3_inj : Function.Injective L3 := fun a₁ a₂ h ↦ funext fun i ↦ by
      fin_cases i
      · exact congrArg (fun z : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ z (0, 0)) h
      · exact congrArg (fun z : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ z (0, 1)) h
      · exact congrArg (fun z : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ z (1, 0)) h
    have hV3_dim : 3 ≤ Module.finrank ℂ (LinearMap.range L3) := by
      rw [LinearMap.finrank_range_of_inj hL3_inj,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    refine le_singularValues_of_subspace S (by simp) (LinearMap.range L3) hV3_dim zero_le_one
      fun x hx ↦ ?_
    rcases hx with ⟨a, rfl⟩
    have hS_L3 : S.toEuclideanLin (L3 a) = WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ match p with
        | (0, 0) => a 0 + a 2 | (0, 1) => 3 * a 1 - a 2 | (1, 0) => 0
        | (1, 1) => a 0 + a 1 - 2 * a 2 := by
      apply WithLp.ofLp_injective 2; ext ⟨i, r⟩
      fin_cases i <;> fin_cases r <;>
        simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two, hS_entry, finProdFinEquiv, L3] <;> ring
    have hquad :
        ‖S.toEuclideanLin (L3 a)‖ ^ 2 - 1 ^ 2 * ‖L3 a‖ ^ 2 =
          4 * ‖a 1‖ ^ 2 + 4 * ‖a 1 - a 2‖ ^ 2 := by
      rw [hS_L3, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [one_pow, one_mul, Fintype.sum_prod_type, Fin.sum_univ_two, L3,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.zero_re,
        Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    nlinarith [sq_nonneg ‖a 1‖, sq_nonneg ‖a 1 - a 2‖]
  have hsv2 : (toEuclideanLin S).singularValues 2 = 1 := le_antisymm (hupper_all γ_star) hge1
  have hmax : IsMaxOn
      (fun γ ↦ (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues 2)
      Set.univ γ_star := fun γ _ ↦ by
    dsimp only; change _ ≤ (toEuclideanLin S).singularValues 2; rw [hsv2]; exact hupper_all γ
  have hsimple : IsSimpleSingularValue S 2 := by
    have hsv1_gt : 1 < (toEuclideanLin S).singularValues 1 := by
      let L2 : (Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
        { toFun := fun a ↦ WithLp.toLp 2 fun p ↦ match p with
            | (0, 0) => a 0 | (0, 1) => a 1 | (1, 0) => 2 * a 0 + a 1 | (1, 1) => -a 0
          map_add' := fun _ _ ↦ by ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;> simp <;> ring
          map_smul' := fun _ _ ↦ by ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;> simp; ring }
      have hL2_inj : Function.Injective L2 := fun a₁ a₂ h ↦ funext fun i ↦ by
        fin_cases i
        · exact congrArg (fun z : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ z (0, 0)) h
        · exact congrArg (fun z : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ z (0, 1)) h
      have hV2_dim : 2 ≤ Module.finrank ℂ (LinearMap.range L2) := by
        rw [LinearMap.finrank_range_of_inj hL2_inj, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin]
      have hge_sqrt2 : Real.sqrt 2 ≤ (toEuclideanLin S).singularValues 1 := by
        refine le_singularValues_of_subspace S (by simp) (LinearMap.range L2) hV2_dim
          (Real.sqrt_nonneg 2) fun x hx ↦ ?_
        rcases hx with ⟨a, rfl⟩
        have hS_L2 : S.toEuclideanLin (L2 a) = WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ match p with
            | (0, 0) => 3 * a 0 + a 1 | (0, 1) => -2 * a 0 + 2 * a 1
            | (1, 0) => 0 | (1, 1) => -3 * a 0 - a 1 := by
          apply WithLp.ofLp_injective 2; ext ⟨i, r⟩
          fin_cases i <;> fin_cases r <;>
            simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type,
              Fin.sum_univ_two, hS_entry, finProdFinEquiv, L2] <;> ring
        have hquad :
            ‖S.toEuclideanLin (L2 a)‖ ^ 2 - Real.sqrt 2 ^ 2 * ‖L2 a‖ ^ 2 =
              2 * ‖a 1 - a 0‖ ^ 2 + 8 * ‖a 0‖ ^ 2 := by
          rw [hS_L2, Real.sq_sqrt (by norm_num),
            EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fintype.sum_prod_type, Fin.sum_univ_two, L2,
            LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.zero_re, Complex.zero_im, Complex.neg_re,
            Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
          ring
        nlinarith [sq_nonneg ‖a 1 - a 0‖, sq_nonneg ‖a 0‖]
      have h1_lt : (1 : ℝ) < Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      exact h1_lt.trans_le hge_sqrt2
    have hsv3_eq : (toEuclideanLin S).singularValues 3 = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin]
      let kvec : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) ∨ p = (0, 1) then -1 else 1
      have hkvec_ne : kvec ≠ 0 := by
        intro h; have h0 := congrFun h (1, 1); simp [kvec] at h0
      have hkvec_ker : kvec ∈ LinearMap.ker S.mulVecLin := by
        rw [LinearMap.mem_ker]
        ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
          simp [mulVec, dotProduct, Fintype.sum_prod_type,
            Fin.sum_univ_two, hS_entry, finProdFinEquiv, kvec]; ring
      have hker_pos : 1 ≤ Module.finrank ℂ (LinearMap.ker S.mulVecLin) :=
        Nat.succ_le_of_lt
          (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨kvec, hkvec_ker⟩, by simpa using hkvec_ne⟩)
      have hrn := S.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at hrn
      change S.rank + Module.finrank ℂ (LinearMap.ker S.mulVecLin) = 4 at hrn
      omega
    refine Set.ncard_eq_one.mpr ⟨2, Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, fun j hj ↦ ?_⟩⟩
    change (toEuclideanLin S).singularValues j = (toEuclideanLin S).singularValues 2 at hj
    rw [hsv2] at hj
    rcases lt_trichotomy j 2 with hlt | rfl | hgt
    · have := (toEuclideanLin S).singularValues_antitone (by omega : j ≤ 1); linarith
    · rfl
    · have := (toEuclideanLin S).singularValues_antitone (by omega : 3 ≤ j); linarith
  have hX_ne : D + optimalBlockDelta 1 (blockCols u) (blockCols v) ≠ D := by
    rw [hX_eq]; intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    norm_num [D] at h00
  refine ⟨A, B, C, D, lam, γ_star, 1, u, v, hlam_ne, zero_lt_one, hA, hsv2, hsimple, hmax,
    huv, hUV, hV, hX_ne, hKW, fun heq ↦ ?_⟩
  have h1 := congrFun (congrFun heq (Sum.inr 1)) 0
  rw [hX_eq] at h1
  have h1' : c = 0 := by
    simpa [seBlockPerturb_def, seInvariantBasisMatrix_def, seUpperTriangularTarget_def,
      Matrix.mul_apply, Fintype.sum_sum_type, A, B, C, lam, γ_star, v, u, Fin.rev] using h1
  exact hc_ne h1'

private lemma re_star_dotProduct_mulVec_pos_of_sdd {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    (hG_symm : G.IsSymm)
    (hG_sdd : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, |G i j| < G i i)
    {c : Fin d → ℂ} (hc : c ≠ 0) :
    0 < (star c ⬝ᵥ ((G.map Complex.ofReal) *ᵥ c)).re := by
  have hexp :
      (star c ⬝ᵥ ((G.map Complex.ofReal) *ᵥ c)).re =
        ∑ i : Fin d, (G i i * ‖c i‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase i, G i j * (star (c i) * c j).re) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · have hst : star (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      have hmul : star (c i) * ((G i i : ℂ) * c i) = (G i i : ℂ) * (star (c i) * c i) := by ring
      rw [hmul, hst, Complex.re_ofReal_mul, Complex.ofReal_re]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : star (c i) * ((G i j : ℂ) * c j) = (G i j : ℂ) * (star (c i) * c j) := by ring
      rw [hmul, Complex.re_ofReal_mul]
  have hoff_le (i j : Fin d) :
      -(|G i j| * ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2)) ≤ G i j * (star (c i) * c j).re := by
    have h1 : |G i j * (star (c i) * c j).re| ≤ |G i j| * (‖c i‖ * ‖c j‖) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
    have h2 : ‖c i‖ * ‖c j‖ ≤ (‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]
    exact (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))).1
  have herase_ite (f : Fin d → Fin d → ℝ) (i : Fin d) :
      ∑ j ∈ Finset.univ.erase i, f i j = ∑ j : Fin d, if j = i then 0 else f i j := by
    rw [← Finset.add_sum_erase _ (fun j ↦ if j = i then 0 else f i j) (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.ne_of_mem_erase hj)).symm
  have hsymm_sum :
      (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |G i j| * ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2)) =
        ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, |G i j|) * ‖c i‖ ^ 2 := by
    have hsplit : ∀ i : Fin d,
        (∑ j ∈ Finset.univ.erase i, |G i j| * ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2)) =
          (∑ j ∈ Finset.univ.erase i, |G i j| * (‖c i‖ ^ 2 / 2)) +
          (∑ j ∈ Finset.univ.erase i, |G i j| * (‖c j‖ ^ 2 / 2)) := fun i ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |G i j| * (‖c j‖ ^ 2 / 2)) =
          ∑ j : Fin d, ∑ i ∈ Finset.univ.erase j, |G j i| * (‖c j‖ ^ 2 / 2) := by
      have h1 :
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |G i j| * (‖c j‖ ^ 2 / 2)) =
            ∑ i : Fin d, ∑ j : Fin d, if j = i then 0 else |G i j| * (‖c j‖ ^ 2 / 2) :=
        Finset.sum_congr rfl fun i _ ↦ herase_ite (fun x y ↦ |G x y| * (‖c y‖ ^ 2 / 2)) i
      have h2 :
          (∑ j : Fin d, ∑ i ∈ Finset.univ.erase j, |G j i| * (‖c j‖ ^ 2 / 2)) =
            ∑ j : Fin d, ∑ i : Fin d, if i = j then 0 else |G j i| * (‖c j‖ ^ 2 / 2) :=
        Finset.sum_congr rfl fun j _ ↦ herase_ite (fun x y ↦ |G x y| * (‖c x‖ ^ 2 / 2)) j
      rw [h1, h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, hG_symm.apply j i]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    ring
  have hbound :
      ∑ i : Fin d, (G i i - ∑ j ∈ Finset.univ.erase i, |G i j|) * ‖c i‖ ^ 2 ≤
        (star c ⬝ᵥ ((G.map Complex.ofReal) *ᵥ c)).re := by
    rw [hexp, Finset.sum_add_distrib]
    have hsum_off :
        -(∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |G i j| * ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2)) ≤
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, G i j * (star (c i) * c j).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hoff_le i j
    rw [hsymm_sum] at hsum_off
    have hlin :
        ∑ i : Fin d, (G i i - ∑ j ∈ Finset.univ.erase i, |G i j|) * ‖c i‖ ^ 2 =
          (∑ i : Fin d, G i i * ‖c i‖ ^ 2) -
            ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, |G i j|) * ‖c i‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, c i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  have hi₀_pos : 0 < (G i₀ i₀ - ∑ j ∈ Finset.univ.erase i₀, |G i₀ j|) * ‖c i₀‖ ^ 2 :=
    mul_pos (sub_pos.mpr (hG_sdd i₀)) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
  have hsingle :
      (G i₀ i₀ - ∑ j ∈ Finset.univ.erase i₀, |G i₀ j|) * ‖c i₀‖ ^ 2 ≤
        ∑ i : Fin d, (G i i - ∑ j ∈ Finset.univ.erase i, |G i j|) * ‖c i‖ ^ 2 :=
    Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hG_sdd i).le) (sq_nonneg ‖c i‖))
      (Finset.mem_univ i₀)
  exact (lt_of_lt_of_le hi₀_pos hsingle).trans_le hbound

open scoped Matrix.Norms.L2Operator

private def ceA_q : Matrix (Fin 3) (Fin 3) ℚ := !![-3, -2, 2; 1, -4, 1; 1, -2, -1]
private def ceC_q : Matrix (Fin 3) (Fin 3) ℚ := !![-29, 56, 4; 24, -120, 0; 0, 0, 0]
private def ceD_q : Matrix (Fin 3) (Fin 3) ℚ := !![4, -11, -9; 0, 21, 6; 0, 0, 20]
private def ceLam_q : Fin 3 → ℚ := ![0, 1, 2]

private def ceAinv0_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1 / 3, 1 / 3, -1 / 3; -1 / 9, -1 / 18, -5 / 18; -1 / 9, 4 / 9, -7 / 9]
private def ceAinv1_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1 / 4, 1 / 6, -1 / 6; -1 / 16, -1 / 8, -1 / 8; -1 / 16, 5 / 24, -11 / 24]
private def ceAinv2_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1 / 5, 1 / 10, -1 / 10; -1 / 25, -13 / 100, -7 / 100; -1 / 25, 3 / 25, -8 / 25]
private def ceAinv_q : Fin 3 → Matrix (Fin 3) (Fin 3) ℚ := ![ceAinv0_q, ceAinv1_q, ceAinv2_q]

private def ceM0_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0; -16 / 3, 19 / 3, -58 / 3; 0, 0, 20]
private def ceM1_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1 / 2, 0, -5; -3 / 2, 1, -5; 0, 0, 19]
private def ceM2_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-7 / 5, -13 / 10, -67 / 10; 0, 1, 0; 0, 0, 18]
private def ceM_q : Fin 3 → Matrix (Fin 3) (Fin 3) ℚ := ![ceM0_q, ceM1_q, ceM2_q]

private def ceM0inv_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0; 16 / 19, 3 / 19, 29 / 190; 0, 0, 1 / 20]
private def ceM1inv_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-2, 0, -10 / 19; -3, 1, -10 / 19; 0, 0, 1 / 19]
private def ceM2inv_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-5 / 7, -13 / 14, -67 / 252; 0, 1, 0; 0, 0, 1 / 18]

private def ceN01_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![3 / 2, 0, 5; -23 / 6, 16 / 3, -43 / 3; 0, 0, 1]
private def ceN02_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![6 / 5, 13 / 20, 67 / 20; -8 / 3, 8 / 3, -29 / 3; 0, 0, 1]
private def ceN12_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![9 / 10, 13 / 10, 17 / 10; -3 / 2, 0, -5; 0, 0, 1]

private def ceN01inv_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2 / 3, 0, -10 / 3; 23 / 48, 3 / 16, 7 / 24; 0, 0, 1]
private def ceN02inv_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![20 / 37, -39 / 296, -913 / 296; 20 / 37, 9 / 37, 20 / 37; 0, 0, 1]
private def ceN12inv_q : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, -2 / 3, -10 / 3; 10 / 13, 6 / 13, 1; 0, 0, 1]

private def ceS_q : Matrix (Fin 9) (Fin 9) ℚ :=
  !![1, 0, 0, 3 / 2, 0, 5, 3 / 2, 0, 5;
     -16 / 3, 19 / 3, -58 / 3, -23 / 6, 16 / 3, -43 / 3, -23 / 6, 16 / 3, -43 / 3;
     0, 0, 20, 0, 0, 1, 0, 0, 1;
     0, 0, 0, -1 / 2, 0, -5, 9 / 10, 13 / 10, 17 / 10;
     0, 0, 0, -3 / 2, 1, -5, -3 / 2, 0, -5;
     0, 0, 0, 0, 0, 19, 0, 0, 1;
     0, 0, 0, 0, 0, 0, -7 / 5, -13 / 10, -67 / 10;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 18]

private def ceP_pos_q : Matrix (Fin 9) (Fin 6) ℚ :=
  !![0, 0, 0, 0, 0, 0;
     3, 3, 7, -1, -11, 5;
     0, 1, 0, 0, 0, 0;
     0, 0, 11, -5, 0, -4;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 12, -6;
     0, 0, 0, 0, 0, 1]

private def ceSP_pos_q : Matrix (Fin 9) (Fin 6) ℚ :=
  !![0, 0, 33 / 2, -5 / 2, 0, -1;
     19, -1 / 3, 13 / 6, -3 / 2, -17 / 3, 2 / 3;
     0, 20, 0, 1, 0, 1;
     0, 0, -11 / 2, -5 / 2, 78 / 5, -41 / 10;
     0, 0, -33 / 2, 5 / 2, 0, 1;
     0, 0, 0, 19, 0, 1;
     0, 0, 0, 0, -78 / 5, 11 / 10;
     0, 0, 0, 0, 12, -6;
     0, 0, 0, 0, 0, 18]

private def ceG_pos_q : Matrix (Fin 6) (Fin 6) ℚ :=
  !![352, -46 / 3, 121 / 6, -51 / 2, -224 / 3, -7 / 3;
     -46 / 3, 3511 / 9, -391 / 18, 47 / 2, 314 / 9, 43 / 9;
     121 / 6, -391 / 18, 3685 / 9, -10, -1897 / 90, -1 / 180;
     -51 / 2, 47 / 2, -10, 356, -83 / 2, 77 / 4;
     -224 / 3, 314 / 9, -1897 / 90, -83 / 2, 89512 / 225, -6727 / 225;
     -7 / 3, 43 / 9, -1 / 180, 77 / 4, -6727 / 225, 137009 / 450]

private def ceP_neg_q : Matrix (Fin 9) (Fin 2) ℚ :=
  !![2, 1; 3, -1; 0, 0; -1, 2; -2, -1; 0, 0; 0, -3; 0, 3; 0, 0]

private def ceSP_neg_q : Matrix (Fin 9) (Fin 2) ℚ :=
  !![1 / 2, -1 / 2; 3 / 2, 17 / 6; 0, 0; 1 / 2, 1 / 5; -1 / 2, 1 / 2; 0, 0;
     0, 3 / 10; 0, 3; 0, 0]

private def ceG_neg_q : Matrix (Fin 2) (Fin 2) ℚ :=
  !![15, -97 / 20; -97 / 20, 1652 / 225]

private def ceA : Matrix (Fin 3) (Fin 3) ℂ := ceA_q.map Rat.cast
private def ceB : Matrix (Fin 3) (Fin 3) ℂ := 1
private def ceC : Matrix (Fin 3) (Fin 3) ℂ := ceC_q.map Rat.cast
private def ceD : Matrix (Fin 3) (Fin 3) ℂ := ceD_q.map Rat.cast
private def ceLam : Fin 3 → ℂ := ![0, 1, 2]
private def ceGammaStar : Fin 3 → Fin 3 → ℂ := fun i j ↦ if i < j then 1 else 0
private def ceS_ℂ : Matrix (Fin 9) (Fin 9) ℂ := ceS_q.map Rat.cast

private lemma ceMap_mul {m n p : Type} [Fintype n] (X : Matrix m n ℚ) (Y : Matrix n p ℚ) :
    (X * Y).map (Rat.cast : ℚ → ℂ) = X.map Rat.cast * Y.map Rat.cast := by
  ext i j; simp [Matrix.mul_apply]

private lemma ceMap_add {m n : Type} (X Y : Matrix m n ℚ) :
    (X + Y).map (Rat.cast : ℚ → ℂ) = X.map Rat.cast + Y.map Rat.cast := by
  ext i j; simp

private lemma ceMap_sub {m n : Type} (X Y : Matrix m n ℚ) :
    (X - Y).map (Rat.cast : ℚ → ℂ) = X.map Rat.cast - Y.map Rat.cast := by
  ext i j; simp

private lemma ceMap_smul {m n : Type} (c : ℚ) (X : Matrix m n ℚ) :
    (c • X).map (Rat.cast : ℚ → ℂ) = (c : ℂ) • X.map Rat.cast := by
  ext i j; simp

private lemma ceMap_one : (1 : Matrix (Fin 3) (Fin 3) ℚ).map (Rat.cast : ℚ → ℂ) = 1 := by
  ext r s; by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]

private lemma ceB_map : ceB = (1 : Matrix (Fin 3) (Fin 3) ℚ).map (Rat.cast : ℚ → ℂ) :=
  ceMap_one.symm

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin_sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma ceA_mul_q (i : Fin 3) :
    (ceA_q - ceLam_q i • (1 : Matrix (Fin 3) (Fin 3) ℚ)) * ceAinv_q i = 1 ∧
      ceAinv_q i * (ceA_q - ceLam_q i • (1 : Matrix (Fin 3) (Fin 3) ℚ)) = 1 := by
  fin_cases i
  · constructor <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [ceA_q, ceLam_q, ceAinv_q, ceAinv0_q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · constructor <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [ceA_q, ceLam_q, ceAinv_q, ceAinv1_q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · constructor <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [ceA_q, ceLam_q, ceAinv_q, ceAinv2_q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma ce_hA : ∀ i : Fin 3, IsUnit (ceA - ceLam i • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  intro i
  have hlam : ceLam i = (ceLam_q i : ℂ) := by fin_cases i <;> simp [ceLam, ceLam_q]
  have hAe : ceA - ceLam i • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      (ceA_q - ceLam_q i • (1 : Matrix (Fin 3) (Fin 3) ℚ)).map Rat.cast := by
    rw [hlam, ceA, ← ceMap_one, ← ceMap_smul, ← ceMap_sub]
  refine ⟨⟨ceA - ceLam i • 1, (ceAinv_q i).map Rat.cast, ?_, ?_⟩, rfl⟩
  · rw [hAe, ← ceMap_mul, (ceA_mul_q i).1, ceMap_one]
  · rw [hAe, ← ceMap_mul, (ceA_mul_q i).2, ceMap_one]

private lemma ce_hAinv_eq (i : Fin 3) :
    (ceA - ceLam i • (1 : Matrix (Fin 3) (Fin 3) ℂ))⁻¹ = (ceAinv_q i).map Rat.cast := by
  have hlam : ceLam i = (ceLam_q i : ℂ) := by fin_cases i <;> simp [ceLam, ceLam_q]
  have hAe : ceA - ceLam i • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      (ceA_q - ceLam_q i • (1 : Matrix (Fin 3) (Fin 3) ℚ)).map Rat.cast := by
    rw [hlam, ceA, ← ceMap_one, ← ceMap_smul, ← ceMap_sub]
  refine Matrix.inv_eq_right_inv ?_
  rw [hAe, ← ceMap_mul, (ceA_mul_q i).1, ceMap_one]

private lemma ceM_q_eq (i : Fin 3) :
    ceD_q - ceLam_q i • (1 : Matrix (Fin 3) (Fin 3) ℚ) - ceC_q * ceAinv_q i * 1 = ceM_q i := by
  rw [Matrix.mul_one]
  rcases fin3_eq i with rfl | rfl | rfl <;> ext r s <;> fin_cases r <;> fin_cases s <;>
    simp [ceD_q, ceC_q, ceLam_q, ceAinv_q, ceAinv0_q, ceAinv1_q, ceAinv2_q, ceM_q, ceM0_q,
      ceM1_q, ceM2_q] <;> norm_num

private lemma ceM_eq (i : Fin 3) :
    schurBlockDiag ceA ceB ceC ceD ceLam i = (ceM_q i).map Rat.cast := by
  have hlam : ceLam i = (ceLam_q i : ℂ) := by fin_cases i <;> simp [ceLam, ceLam_q]
  rw [schurBlockDiag_def, ce_hAinv_eq i, ceB_map, ceD, ceC, hlam, ← ceMap_one, ← ceMap_smul,
    ← ceMap_mul, ← ceMap_mul, ← ceMap_sub, ← ceMap_sub, ceM_q_eq i]

private lemma ce_hM : ∀ i : Fin 3, IsUnit (schurBlockDiag ceA ceB ceC ceD ceLam i) := by
  intro i
  rw [ceM_eq i]
  let Minv : Fin 3 → Matrix (Fin 3) (Fin 3) ℚ := ![ceM0inv_q, ceM1inv_q, ceM2inv_q]
  have hmul : ceM_q i * Minv i = 1 ∧ Minv i * ceM_q i = 1 := by
    rcases fin3_eq i with rfl | rfl | rfl
    · constructor <;> ext r s <;> fin_cases r <;> fin_cases s <;>
        simp [ceM_q, Minv, ceM0_q, ceM0inv_q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · constructor <;> ext r s <;> fin_cases r <;> fin_cases s <;>
        simp [ceM_q, Minv, ceM1_q, ceM1inv_q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · constructor <;> ext r s <;> fin_cases r <;> fin_cases s <;>
        simp [ceM_q, Minv, ceM2_q, ceM2inv_q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  refine ⟨⟨(ceM_q i).map Rat.cast, (Minv i).map Rat.cast, ?_, ?_⟩, rfl⟩
  · rw [← ceMap_mul, hmul.1, ceMap_one]
  · rw [← ceMap_mul, hmul.2, ceMap_one]

private lemma ceN01_q_eq : 1 + ceC_q * ceAinv0_q * ceAinv1_q * 1 = ceN01_q := by
  rw [Matrix.mul_one]
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [ceC_q, ceAinv0_q, ceAinv1_q, ceN01_q] <;> norm_num

private lemma ceN02_q_eq : 1 + ceC_q * ceAinv0_q * ceAinv2_q * 1 = ceN02_q := by
  rw [Matrix.mul_one]
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [ceC_q, ceAinv0_q, ceAinv2_q, ceN02_q] <;> norm_num

private lemma ceN12_q_eq : 1 + ceC_q * ceAinv1_q * ceAinv2_q * 1 = ceN12_q := by
  rw [Matrix.mul_one]
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [ceC_q, ceAinv1_q, ceAinv2_q, ceN12_q] <;> norm_num

private lemma ceN01_eq : schurBlockCoupling ceA ceB ceC ceLam 0 1 = ceN01_q.map Rat.cast := by
  rw [schurBlockCoupling_def, ce_hAinv_eq 0, ce_hAinv_eq 1, ceB_map, ceC, ← ceMap_one,
    ← ceMap_mul, ← ceMap_mul, ← ceMap_mul, ← ceMap_add]
  simpa [ceAinv_q] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M.map (Rat.cast : ℚ → ℂ))
    ceN01_q_eq

private lemma ceN02_eq : schurBlockCoupling ceA ceB ceC ceLam 0 2 = ceN02_q.map Rat.cast := by
  rw [schurBlockCoupling_def, ce_hAinv_eq 0, ce_hAinv_eq 2, ceB_map, ceC, ← ceMap_one,
    ← ceMap_mul, ← ceMap_mul, ← ceMap_mul, ← ceMap_add]
  simpa [ceAinv_q] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M.map (Rat.cast : ℚ → ℂ))
    ceN02_q_eq

private lemma ceN12_eq : schurBlockCoupling ceA ceB ceC ceLam 1 2 = ceN12_q.map Rat.cast := by
  rw [schurBlockCoupling_def, ce_hAinv_eq 1, ce_hAinv_eq 2, ceB_map, ceC, ← ceMap_one,
    ← ceMap_mul, ← ceMap_mul, ← ceMap_mul, ← ceMap_add]
  simpa [ceAinv_q] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M.map (Rat.cast : ℚ → ℂ))
    ceN12_q_eq

private lemma ce_hN :
    ∀ i j : Fin 3, i < j → IsUnit (schurBlockCoupling ceA ceB ceC ceLam i j) := by
  have isUnit_of_inv {X : Matrix (Fin 3) (Fin 3) ℚ} (Y : Matrix (Fin 3) (Fin 3) ℚ)
      (h1 : X * Y = 1) (h2 : Y * X = 1) : IsUnit (X.map (Rat.cast : ℚ → ℂ)) := by
    refine ⟨⟨X.map Rat.cast, Y.map Rat.cast, ?_, ?_⟩, rfl⟩
    · rw [← ceMap_mul, h1, ceMap_one]
    · rw [← ceMap_mul, h2, ceMap_one]
  intro i j hij
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;> simp at hij
  · rw [ceN01_eq]
    refine isUnit_of_inv ceN01inv_q ?_ ?_ <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [ceN01_q, ceN01inv_q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [ceN02_eq]
    refine isUnit_of_inv ceN02inv_q ?_ ?_ <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [ceN02_q, ceN02inv_q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [ceN12_eq]
    refine isUnit_of_inv ceN12inv_q ?_ ?_ <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [ceN12_q, ceN12inv_q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma ce_hupper_all : ∀ γ : Fin 3 → Fin 3 → ℂ,
    (toEuclideanLin (reducedPencil ceA ceB ceC ceD ceLam γ)).singularValues 6 ≤ 1 := by
  let X₀ : Matrix (Fin 3) (Fin 3) ℂ := ceD - Matrix.diagonal ![1, 1, 0]
  let K₀ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := seBlockPerturb ceA ceB ceC X₀
  have hspec_K₀ : ∀ i : Fin 3, ceLam i ∈ spectrum ℂ K₀ := by
    let w : Fin 3 → (Fin 3 ⊕ Fin 3 → ℂ) :=
      ![Sum.elim ![0, 1, -2] ![6, 6, 0],
        Sum.elim ![-4, 3, -5] ![0, 24, 0],
        Sum.elim ![-25, 13, -17] ![-65, 120, 0]]
    have hw_ne (i : Fin 3) : w i ≠ 0 := by
      fin_cases i
      · intro h; have h0 := congrFun h (Sum.inr 0); simp [w] at h0
      · intro h; have h0 := congrFun h (Sum.inr 1); simp [w] at h0
      · intro h; have h0 := congrFun h (Sum.inr 1); simp [w] at h0
    have hw_eig (i : Fin 3) :
        (algebraMap ℂ (Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (ceLam i) - K₀) *ᵥ w i = 0 := by
      rcases fin3_eq i with rfl | rfl | rfl <;> ext (r | r) <;> fin_cases r <;>
        simp [K₀, seBlockPerturb_def, X₀, ceA, ceA_q, ceB, ceC, ceC_q, ceD, ceD_q, ceLam, w,
          mulVec, dotProduct, Algebra.algebraMap_eq_smul_one, Fintype.sum_sum_type,
          Fin.sum_univ_three] <;> norm_num
    intro i hu
    obtain ⟨U, hU⟩ := hu
    have hmul : (↑(U⁻¹) : Matrix _ _ ℂ) * (algebraMap ℂ _ (ceLam i) - K₀) = 1 := by
      rw [← hU]; exact U.inv_mul
    have hw0 : w i = 0 := by
      have h1 := congrArg (· *ᵥ w i) hmul
      rw [← Matrix.mulVec_mulVec, hw_eig i, Matrix.mulVec_zero, Matrix.one_mulVec] at h1
      exact h1.symm
    exact hw_ne i hw0
  have hX₀_norm : ‖X₀ - ceD‖ = 1 := by
    have hsub : X₀ - ceD = -Matrix.diagonal ![1, 1, 0] := by simp [X₀]
    rw [hsub, norm_neg, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp
    · simpa using (norm_le_pi_norm (![(1 : ℂ), 1, 0]) 0)
  intro γ
  have hbd := singularValues_reducedPencil_le_l2_opNorm_sub_of_injective_mem_spectrum
    (by decide : 1 ≤ 3) (by decide : 1 ≤ Fintype.card (Fin 3)) ceA ceB ceC ceD X₀ γ ce_hA
    (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [ceLam] at h ⊢) hspec_K₀
  simpa [hX₀_norm] using hbd

private lemma ce02_q_eq : ceN02_q - ceC_q * ceAinv0_q * ceAinv1_q * ceAinv2_q * 1 = ceN01_q := by
  rw [Matrix.mul_one]
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [ceN02_q, ceN01_q, ceC_q, ceAinv0_q, ceAinv1_q, ceAinv2_q] <;> norm_num

private lemma ce_hS_block (i j r s : Fin 3) :
    reducedPencil ceA ceB ceC ceD ceLam ceGammaStar (i, r) (j, s) =
      if i = j then (ceM_q i).map Rat.cast r s
      else if i = 0 ∧ j = 1 then ceN01_q.map Rat.cast r s
      else if i = 1 ∧ j = 2 then ceN12_q.map Rat.cast r s
      else if i = 0 ∧ j = 2 then ceN01_q.map Rat.cast r s
      else 0 := by
  have ha0 : ceAinv_q 0 = ceAinv0_q := rfl
  have ha1 : ceAinv_q 1 = ceAinv1_q := rfl
  have ha2 : ceAinv_q 2 = ceAinv2_q := by simp [ceAinv_q]
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
  · rw [reducedPencil_block_self ceA ceB ceC ceD ceLam ceGammaStar ce_hA 0 r s, ceM_eq 0]; simp
  · have h3 := (reducedPencil_three_blocks ceA ceB ceC ceD ceLam ceGammaStar ce_hA r s).1
    have hg : ceGammaStar 0 1 = 1 := by simp [ceGammaStar]
    simpa [hg, ceN01_eq] using h3
  · have h3 := (reducedPencil_three_blocks ceA ceB ceC ceD ceLam ceGammaStar ce_hA r s).2.2
    have hg : ceGammaStar 0 2 = 1 ∧ ceGammaStar 0 1 = 1 ∧ ceGammaStar 1 2 = 1 := by
      simp [ceGammaStar]
    rw [h3, ceN02_eq, ce_hAinv_eq 0, ce_hAinv_eq 1, ce_hAinv_eq 2, ceB_map, ceC, hg.1, hg.2.1,
      hg.2.2, one_smul, one_mul, one_smul, ha0, ha1, ha2,
      ← ceMap_mul, ← ceMap_mul, ← ceMap_mul, ← ceMap_mul, ← ceMap_sub, ce02_q_eq]; simp
  · simp [reducedPencil_block_of_gt ceA ceB ceC ceD ceLam ceGammaStar ce_hA
      (by decide : (0 : Fin 3) < 1)]
  · rw [reducedPencil_block_self ceA ceB ceC ceD ceLam ceGammaStar ce_hA 1 r s, ceM_eq 1]; simp
  · have h3 := (reducedPencil_three_blocks ceA ceB ceC ceD ceLam ceGammaStar ce_hA r s).2.1
    have hg : ceGammaStar 1 2 = 1 := by simp [ceGammaStar]
    simpa [hg, ceN12_eq] using h3
  · simp [reducedPencil_block_of_gt ceA ceB ceC ceD ceLam ceGammaStar ce_hA
      (by decide : (0 : Fin 3) < 2)]
  · simp [reducedPencil_block_of_gt ceA ceB ceC ceD ceLam ceGammaStar ce_hA
      (by decide : (1 : Fin 3) < 2)]
  · rw [reducedPencil_block_self ceA ceB ceC ceD ceLam ceGammaStar ce_hA 2 r s, ceM_eq 2]; simp

private lemma ceS_q_apply (i j r s : Fin 3) :
    ceS_q (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s)) =
      if i = j then ceM_q i r s
      else if i = 0 ∧ j = 1 then ceN01_q r s
      else if i = 1 ∧ j = 2 then ceN12_q r s
      else if i = 0 ∧ j = 2 then ceN01_q r s
      else 0 := by
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    fin_cases r <;> fin_cases s <;>
    simp [finProdFinEquiv, ceS_q, ceM_q, ceM0_q, ceM1_q, ceM2_q, ceN01_q, ceN12_q]

private lemma ce_hS_reindex :
    Matrix.reindex (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9) finProdFinEquiv
      (reducedPencil ceA ceB ceC ceD ceLam ceGammaStar) = ceS_ℂ := by
  ext p q
  rw [Matrix.reindex_apply]
  rcases hp : (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm p with ⟨i, r⟩
  rcases hq : (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm q with ⟨j, s⟩
  have hp_eq : p = finProdFinEquiv (i, r) := finProdFinEquiv.symm_apply_eq.mp hp
  have hq_eq : q = finProdFinEquiv (j, s) := finProdFinEquiv.symm_apply_eq.mp hq
  subst hp_eq; subst hq_eq
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [ce_hS_block i j r s]
  change _ = ((ceS_q (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s)) : ℚ) : ℂ)
  rw [ceS_q_apply i j r s]
  split_ifs <;> simp

private lemma ce_hsv_reindex (idx : ℕ) :
    (toEuclideanLin (reducedPencil ceA ceB ceC ceD ceLam ceGammaStar)).singularValues idx =
      (toEuclideanLin ceS_ℂ).singularValues idx := by
  let e9 : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv
  let U : EuclideanSpace ℂ (Fin 9) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3) :=
    { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ e9)
      invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ e9.symm)
      left_inv := fun x ↦ by ext a; simp
      right_inv := fun y ↦ by ext a; simp
      map_add' := fun _ _ ↦ by ext a; simp
      map_smul' := fun _ _ ↦ by ext a; simp
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp e9 fun a ↦ ‖x.ofLp a‖ ^ 2 }
  have hU (x : EuclideanSpace ℂ (Fin 9)) (a : Fin 3 × Fin 3) : (U x).ofLp a = x.ofLp (e9 a) := rfl
  have hUs (y : EuclideanSpace ℂ (Fin 3 × Fin 3)) (a : Fin 9) :
      (U.symm y).ofLp a = y.ofLp (e9.symm a) := rfl
  have hconj :
      toEuclideanLin ceS_ℂ =
        (U.symm : EuclideanSpace ℂ (Fin 3 × Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 9)) ∘ₗ
          toEuclideanLin (reducedPencil ceA ceB ceC ceD ceLam ceGammaStar) ∘ₗ
          (U : EuclideanSpace ℂ (Fin 9) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3)) := by
    rw [← ce_hS_reindex]
    refine LinearMap.ext fun x ↦ ?_; ext a
    simp only [LinearMap.coe_comp, Function.comp_apply, toEuclideanLin, toLpLin_apply, mulVec,
      dotProduct, Matrix.reindex_apply]
    change (∑ b : Fin 9,
        reducedPencil ceA ceB ceC ceD ceLam ceGammaStar (e9.symm a) (e9.symm b) * x.ofLp b) =
      (U.symm (WithLp.toLp 2
        (reducedPencil ceA ceB ceC ceD ceLam ceGammaStar *ᵥ (U x).ofLp))).ofLp a
    rw [hUs]; simp only [mulVec, dotProduct, hU]
    simpa [Equiv.symm_apply_apply] using
      (Equiv.sum_comp e9 fun b : Fin 9 ↦
        reducedPencil ceA ceB ceC ceD ceLam ceGammaStar (e9.symm a) (e9.symm b) * x.ofLp b).symm
  rw [hconj, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private lemma ceQuad_mat {d : ℕ} (M : Matrix (Fin 9) (Fin d) ℂ) (c : EuclideanSpace ℂ (Fin d)) :
    ‖toEuclideanLin M c‖ ^ 2 = (star c.ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ c.ofLp)).re := by
  have h1 : ‖toEuclideanLin M c‖ ^ 2 = RCLike.re ⟪toEuclideanLin M c, toEuclideanLin M c⟫_ℂ := by
    rw [inner_self_eq_norm_sq]
  have h2 : ⟪toEuclideanLin M c, toEuclideanLin M c⟫_ℂ =
      star c.ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ c.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (M *ᵥ c.ofLp) ⬝ᵥ (M *ᵥ c.ofLp) = star c.ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ c.ofLp)
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [h1, h2]; rfl

private lemma ceSP_pos_q_eq : ceS_q * ceP_pos_q = ceSP_pos_q := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [ceS_q, ceP_pos_q, ceSP_pos_q, Matrix.mul_apply, fin_sum_univ_nine] <;> norm_num

private lemma ceG_pos_q_eq : ceSP_pos_qᵀ * ceSP_pos_q - ceP_pos_qᵀ * ceP_pos_q = ceG_pos_q := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [ceSP_pos_q, ceP_pos_q, ceG_pos_q, Matrix.mul_apply, fin_sum_univ_nine] <;> norm_num

private lemma ceSP_neg_q_eq : ceS_q * ceP_neg_q = ceSP_neg_q := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [ceS_q, ceP_neg_q, ceSP_neg_q, Matrix.mul_apply, fin_sum_univ_nine] <;> norm_num

private lemma ceG_neg_q_eq : ceP_neg_qᵀ * ceP_neg_q - ceSP_neg_qᵀ * ceSP_neg_q = ceG_neg_q := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [ceP_neg_q, ceSP_neg_q, ceG_neg_q, Matrix.mul_apply, fin_sum_univ_nine] <;> norm_num

private lemma ce_hsv5_gt : 1 < (toEuclideanLin ceS_ℂ).singularValues 5 := by
  let T_lin := toEuclideanLin ceS_ℂ
  let H_lin := LinearMap.adjoint T_lin ∘ₗ T_lin
  have hH_symm : H_lin.IsSymmetric := T_lin.isSymmetric_adjoint_comp_self
  have h9 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 9)) = 9 := by simp [finrank_euclideanSpace]
  have hH_norm_sq (z : EuclideanSpace ℂ (Fin 9)) :
      RCLike.re ⟪H_lin z, z⟫_ℂ = ‖T_lin z‖ ^ 2 := by
    dsimp only [H_lin]
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  have hP_pos_inj : Function.Injective (toEuclideanLin (ceP_pos_q.map (Rat.cast : ℚ → ℂ))) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hmul : ceP_pos_q.map (Rat.cast : ℚ → ℂ) *ᵥ c.ofLp = 0 := congrArg WithLp.ofLp hc
    have h8 : c.ofLp 5 = 0 := by
      simpa [ceP_pos_q, mulVec, dotProduct, Fin.sum_univ_six] using congrFun hmul 8
    have h7 : 12 * c.ofLp 4 + (-6) * c.ofLp 5 = 0 := by
      simpa [ceP_pos_q, mulVec, dotProduct, Fin.sum_univ_six] using congrFun hmul 7
    have h5 : c.ofLp 3 = 0 := by
      simpa [ceP_pos_q, mulVec, dotProduct, Fin.sum_univ_six] using congrFun hmul 5
    have h3 : 11 * c.ofLp 2 + (-5) * c.ofLp 3 + (-4) * c.ofLp 5 = 0 := by
      simpa [ceP_pos_q, mulVec, dotProduct, Fin.sum_univ_six] using congrFun hmul 3
    have h2 : c.ofLp 1 = 0 := by
      simpa [ceP_pos_q, mulVec, dotProduct, Fin.sum_univ_six] using congrFun hmul 2
    have h1 : 3 * c.ofLp 0 + 3 * c.ofLp 1 + 7 * c.ofLp 2 + (-1) * c.ofLp 3 +
        (-11) * c.ofLp 4 + 5 * c.ofLp 5 = 0 := by
      simpa [ceP_pos_q, mulVec, dotProduct, Fin.sum_univ_six] using congrFun hmul 1
    have hc4 : c.ofLp 4 = 0 := by rw [h8] at h7; linear_combination h7 / 12
    have hc2 : c.ofLp 2 = 0 := by rw [h5, h8] at h3; linear_combination h3 / 11
    have hc0 : c.ofLp 0 = 0 := by rw [h2, hc2, h5, hc4, h8] at h1; linear_combination h1 / 3
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> assumption
  let W_pos := LinearMap.range (toEuclideanLin (ceP_pos_q.map (Rat.cast : ℚ → ℂ)))
  have hW_pos_dim : Module.finrank ℂ W_pos = 6 := by
    rw [LinearMap.finrank_range_of_inj hP_pos_inj, finrank_euclideanSpace, Fintype.card_fin]
  have hW_pos_gt : ∀ y ∈ W_pos, y ≠ 0 → ‖y‖ ^ 2 < ‖T_lin y‖ ^ 2 := by
    rintro y ⟨c, rfl⟩ hy_ne
    have hc_ne : c.ofLp ≠ 0 := fun hc0 ↦ hy_ne (by
      have hc : c = 0 := WithLp.ofLp_injective 2 hc0
      subst hc; simp)
    have hT_eq : T_lin (toEuclideanLin (ceP_pos_q.map (Rat.cast : ℚ → ℂ)) c) =
        toEuclideanLin (ceSP_pos_q.map (Rat.cast : ℚ → ℂ)) c := by
      apply WithLp.ofLp_injective 2
      dsimp only [ceS_ℂ]
      change (ceS_q.map Rat.cast *ᵥ (ceP_pos_q.map Rat.cast *ᵥ c.ofLp)) =
        ceSP_pos_q.map Rat.cast *ᵥ c.ofLp
      rw [Matrix.mulVec_mulVec, ← ceMap_mul, ceSP_pos_q_eq]
    have hmat :
        (ceSP_pos_q.map (Rat.cast : ℚ → ℂ))ᴴ * ceSP_pos_q.map Rat.cast -
          (ceP_pos_q.map (Rat.cast : ℚ → ℂ))ᴴ * ceP_pos_q.map Rat.cast =
          (ceG_pos_q.map (Rat.cast : ℚ → ℝ)).map Complex.ofReal := by
      have hconj_map (M : Matrix (Fin 9) (Fin 6) ℚ) :
          (M.map (Rat.cast : ℚ → ℂ))ᴴ = Mᵀ.map Rat.cast := by
        ext a b; simp
      rw [hconj_map ceSP_pos_q, hconj_map ceP_pos_q, ← ceMap_mul, ← ceMap_mul]
      ext r s
      have hent := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℚ ↦ (M r s : ℂ)) ceG_pos_q_eq
      simpa using hent
    have hdiff_eq :
        ‖T_lin (toEuclideanLin (ceP_pos_q.map (Rat.cast : ℚ → ℂ)) c)‖ ^ 2 -
            ‖toEuclideanLin (ceP_pos_q.map (Rat.cast : ℚ → ℂ)) c‖ ^ 2 =
          (star c.ofLp ⬝ᵥ
            (((ceG_pos_q.map (Rat.cast : ℚ → ℝ)).map Complex.ofReal) *ᵥ c.ofLp)).re := by
      rw [hT_eq, ceQuad_mat, ceQuad_mat, ← Complex.sub_re, ← dotProduct_sub,
        ← Matrix.sub_mulVec, hmat]
    have hG_symm : (ceG_pos_q.map (Rat.cast : ℚ → ℝ)).IsSymm := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [ceG_pos_q]
    have hG_sdd : ∀ i : Fin 6,
        ∑ j ∈ Finset.univ.erase i, |(ceG_pos_q.map (Rat.cast : ℚ → ℝ)) i j| <
          (ceG_pos_q.map (Rat.cast : ℚ → ℝ)) i i := by
      intro i
      fin_cases i <;>
        simp [Finset.sum_erase_eq_sub, Fin.sum_univ_six, ceG_pos_q] <;> norm_num
    have hpos := re_star_dotProduct_mulVec_pos_of_sdd _ hG_symm hG_sdd hc_ne
    linarith
  obtain ⟨y, hyW, hy1, hy_le⟩ :=
    hH_symm.exists_unit_vector_re_inner_le_eigenvalue h9 5 W_pos hW_pos_dim
  have hy_ne : y ≠ 0 := fun h ↦ by rw [h, norm_zero] at hy1; exact zero_ne_one hy1
  have hgt := hW_pos_gt y hyW hy_ne
  rw [hy1, one_pow, ← hH_norm_sq y] at hgt
  have hsq := T_lin.sq_singularValues_fin h9 5
  change T_lin.singularValues 5 ^ 2 = hH_symm.eigenvalues h9 5 at hsq
  nlinarith [T_lin.singularValues_nonneg 5]

private lemma ce_hsv7_lt : (toEuclideanLin ceS_ℂ).singularValues 7 < 1 := by
  let T_lin := toEuclideanLin ceS_ℂ
  let H_lin := LinearMap.adjoint T_lin ∘ₗ T_lin
  have hH_symm : H_lin.IsSymmetric := T_lin.isSymmetric_adjoint_comp_self
  have h9 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 9)) = 9 := by simp [finrank_euclideanSpace]
  have hH_norm_sq (z : EuclideanSpace ℂ (Fin 9)) :
      RCLike.re ⟪H_lin z, z⟫_ℂ = ‖T_lin z‖ ^ 2 := by
    dsimp only [H_lin]
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  have hP_neg_inj : Function.Injective (toEuclideanLin (ceP_neg_q.map (Rat.cast : ℚ → ℂ))) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hmul : ceP_neg_q.map (Rat.cast : ℚ → ℂ) *ᵥ c.ofLp = 0 := congrArg WithLp.ofLp hc
    have h6 : (-3 : ℂ) * c.ofLp 1 = 0 := by
      simpa [ceP_neg_q, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hmul 6
    have h0 : 2 * c.ofLp 0 + c.ofLp 1 = 0 := by
      simpa [ceP_neg_q, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hmul 0
    have hc1 : c.ofLp 1 = 0 := by linear_combination h6 / (-3)
    have hc0 : c.ofLp 0 = 0 := by rw [hc1] at h0; linear_combination h0 / 2
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> assumption
  let W_neg := LinearMap.range (toEuclideanLin (ceP_neg_q.map (Rat.cast : ℚ → ℂ)))
  have hW_neg_dim : Module.finrank ℂ W_neg = 2 := by
    rw [LinearMap.finrank_range_of_inj hP_neg_inj, finrank_euclideanSpace, Fintype.card_fin]
  have hW_neg_lt : ∀ y ∈ W_neg, y ≠ 0 → ‖T_lin y‖ ^ 2 < ‖y‖ ^ 2 := by
    rintro y ⟨c, rfl⟩ hy_ne
    have hc_ne : c.ofLp ≠ 0 := fun hc0 ↦ hy_ne (by
      have hc : c = 0 := WithLp.ofLp_injective 2 hc0
      subst hc; simp)
    have hT_eq : T_lin (toEuclideanLin (ceP_neg_q.map (Rat.cast : ℚ → ℂ)) c) =
        toEuclideanLin (ceSP_neg_q.map (Rat.cast : ℚ → ℂ)) c := by
      apply WithLp.ofLp_injective 2
      dsimp only [ceS_ℂ]
      change (ceS_q.map Rat.cast *ᵥ (ceP_neg_q.map Rat.cast *ᵥ c.ofLp)) =
        ceSP_neg_q.map Rat.cast *ᵥ c.ofLp
      rw [Matrix.mulVec_mulVec, ← ceMap_mul, ceSP_neg_q_eq]
    have hmat :
        (ceP_neg_q.map (Rat.cast : ℚ → ℂ))ᴴ * ceP_neg_q.map Rat.cast -
          (ceSP_neg_q.map (Rat.cast : ℚ → ℂ))ᴴ * ceSP_neg_q.map Rat.cast =
          (ceG_neg_q.map (Rat.cast : ℚ → ℝ)).map Complex.ofReal := by
      have hconj_map (M : Matrix (Fin 9) (Fin 2) ℚ) :
          (M.map (Rat.cast : ℚ → ℂ))ᴴ = Mᵀ.map Rat.cast := by
        ext a b; simp
      rw [hconj_map ceP_neg_q, hconj_map ceSP_neg_q, ← ceMap_mul, ← ceMap_mul]
      ext r s
      have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ (M r s : ℂ)) ceG_neg_q_eq
      simpa using hent
    have hdiff_eq :
        ‖toEuclideanLin (ceP_neg_q.map (Rat.cast : ℚ → ℂ)) c‖ ^ 2 -
            ‖T_lin (toEuclideanLin (ceP_neg_q.map (Rat.cast : ℚ → ℂ)) c)‖ ^ 2 =
          (star c.ofLp ⬝ᵥ
            (((ceG_neg_q.map (Rat.cast : ℚ → ℝ)).map Complex.ofReal) *ᵥ c.ofLp)).re := by
      rw [hT_eq, ceQuad_mat, ceQuad_mat, ← Complex.sub_re, ← dotProduct_sub,
        ← Matrix.sub_mulVec, hmat]
    have hG_symm : (ceG_neg_q.map (Rat.cast : ℚ → ℝ)).IsSymm := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [ceG_neg_q]
    have hG_sdd : ∀ i : Fin 2,
        ∑ j ∈ Finset.univ.erase i, |(ceG_neg_q.map (Rat.cast : ℚ → ℝ)) i j| <
          (ceG_neg_q.map (Rat.cast : ℚ → ℝ)) i i := by
      intro i
      fin_cases i <;>
        simp [Finset.sum_erase_eq_sub, Fin.sum_univ_two, ceG_neg_q] <;> norm_num
    have hpos := re_star_dotProduct_mulVec_pos_of_sdd _ hG_symm hG_sdd hc_ne
    linarith
  let bH := hH_symm.eigenvectorBasis h9
  let U_top := bH.spanIndices (↑(Finset.Iic (7 : Fin 9)) : Set (Fin 9))
  have hU_dim : Module.finrank ℂ U_top = 8 := by
    rw [bH.finrank_spanIndices, Fin.card_Iic]; simp
  have hinf : U_top ⊓ W_neg ≠ ⊥ :=
    Submodule.inf_ne_bot_of_finrank_lt (by rw [hU_dim, hW_neg_dim, h9]; decide)
  obtain ⟨y, hy, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hyU, hyW⟩ := Submodule.mem_inf.mp hy
  have hle := hH_symm.le_re_inner_apply_self_of_mem_spanIndices h9
    (fun j hj ↦ hH_symm.eigenvalues_antitone h9 (by simpa using hj)) hyU
  have hlt := hW_neg_lt y hyW hy_ne
  rw [← hH_norm_sq y] at hlt
  have hyn : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
  have heig_lt : hH_symm.eigenvalues h9 7 < 1 := by nlinarith
  have hsq := T_lin.sq_singularValues_fin h9 7
  change T_lin.singularValues 7 ^ 2 = hH_symm.eigenvalues h9 7 at hsq
  nlinarith [T_lin.singularValues_nonneg 7]

private lemma ce_hsv6_and_bad :
    (toEuclideanLin (reducedPencil ceA ceB ceC ceD ceLam ceGammaStar)).singularValues 6 = 1 ∧
      IsSimpleSingularValue (reducedPencil ceA ceB ceC ceD ceLam ceGammaStar) 6 ∧
      ∀ u v : Fin 3 × Fin 3 → ℂ,
        IsUnitSingularPair (reducedPencil ceA ceB ceC ceD ceLam ceGammaStar)
          ((toEuclideanLin (reducedPencil ceA ceB ceC ceD ceLam ceGammaStar)).singularValues 6)
          u v →
          ¬ Function.Injective (blockCols u).mulVec ∧
            ¬ Function.Injective (blockCols v).mulVec := by
  let S_complex := reducedPencil ceA ceB ceC ceD ceLam ceGammaStar
  let e9 : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv
  let T_lin := toEuclideanLin ceS_ℂ
  let H_lin := LinearMap.adjoint T_lin ∘ₗ T_lin
  have hH_symm : H_lin.IsSymmetric := T_lin.isSymmetric_adjoint_comp_self
  have h9 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 9)) = 9 := by simp [finrank_euclideanSpace]
  let v0_9 : Fin 9 → ℂ := fun i ↦ if i = 0 ∨ i = 4 then ((Real.sqrt 2)⁻¹ : ℂ) else 0
  let v0_vec : EuclideanSpace ℂ (Fin 9) := WithLp.toLp 2 v0_9
  have hv0_norm : ‖v0_vec‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq, fin_sum_univ_nine]
    simp only [v0_vec, v0_9]
    norm_num [norm_inv, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt]
  have hS_v0 : ceS_ℂ *ᵥ v0_9 = v0_9 := by
    ext i; fin_cases i <;>
      simp [ceS_ℂ, ceS_q, v0_9, mulVec, dotProduct, fin_sum_univ_nine]; ring
  have hSh_v0 : ceS_ℂᴴ *ᵥ v0_9 = v0_9 := by
    ext i; fin_cases i <;>
      simp [ceS_ℂ, ceS_q, v0_9, mulVec, dotProduct, fin_sum_univ_nine] <;> ring
  have hH_v0 : H_lin v0_vec = v0_vec := by
    have hT1 : T_lin v0_vec = v0_vec := by
      apply WithLp.ofLp_injective 2; simpa [T_lin, toLpLin_apply] using hS_v0
    have hT2 : LinearMap.adjoint T_lin v0_vec = v0_vec := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      apply WithLp.ofLp_injective 2; simpa [toLpLin_apply] using hSh_v0
    dsimp only [H_lin]
    rw [LinearMap.comp_apply, hT1, hT2]
  let bH := hH_symm.eigenvectorBasis h9
  have hrepr_zero : ∀ j : Fin 9, j ≠ 6 → bH.repr v0_vec j = 0 := fun j hj ↦ by
    have heig_j : H_lin (bH j) = (hH_symm.eigenvalues h9 j : ℂ) • bH j := by
      dsimp only [bH]; exact hH_symm.apply_eigenvectorBasis h9 j
    have heq : (bH.repr v0_vec j) = (hH_symm.eigenvalues h9 j : ℂ) * bH.repr v0_vec j := by
      rw [bH.repr_apply_apply]
      calc ⟪bH j, v0_vec⟫_ℂ
          = ⟪bH j, H_lin v0_vec⟫_ℂ := by rw [hH_v0]
        _ = ⟪H_lin (bH j), v0_vec⟫_ℂ := (hH_symm (bH j) v0_vec).symm
        _ = ⟪(hH_symm.eigenvalues h9 j : ℂ) • bH j, v0_vec⟫_ℂ := by rw [heig_j]
        _ = (hH_symm.eigenvalues h9 j : ℂ) * ⟪bH j, v0_vec⟫_ℂ := by
            rw [inner_smul_left, Complex.conj_ofReal]
    have hne : hH_symm.eigenvalues h9 j ≠ 1 := by
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hle : j ≤ 5 := Fin.le_def.mpr (by
          change j.1 ≤ 5
          have : j.1 < 6 := hlt
          omega)
        have h1 : hH_symm.eigenvalues h9 5 ≤ hH_symm.eigenvalues h9 j :=
          hH_symm.eigenvalues_antitone h9 hle
        have hsq5 := T_lin.sq_singularValues_fin h9 5
        have hsq_gt : 1 < T_lin.singularValues 5 ^ 2 := by
          have := ce_hsv5_gt
          nlinarith [T_lin.singularValues_nonneg 5]
        change T_lin.singularValues 5 ^ 2 = hH_symm.eigenvalues h9 5 at hsq5
        linarith
      · have hle : 7 ≤ j := Fin.le_def.mpr (by
          change 7 ≤ j.1
          have : 6 < j.1 := hgt
          omega)
        have h1 : hH_symm.eigenvalues h9 j ≤ hH_symm.eigenvalues h9 7 :=
          hH_symm.eigenvalues_antitone h9 hle
        have hsq7 := T_lin.sq_singularValues_fin h9 7
        have hsq_lt : T_lin.singularValues 7 ^ 2 < 1 := by
          have := ce_hsv7_lt
          nlinarith [T_lin.singularValues_nonneg 7]
        change T_lin.singularValues 7 ^ 2 = hH_symm.eigenvalues h9 7 at hsq7
        linarith
    have hdiff_ne : (1 : ℂ) - (hH_symm.eigenvalues h9 j : ℂ) ≠ 0 := by
      rw [sub_ne_zero]; exact Ne.symm (by simpa using Complex.ofReal_ne_one.mpr hne)
    have hmul0 : (1 - (hH_symm.eigenvalues h9 j : ℂ)) * bH.repr v0_vec j = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp hmul0).resolve_left hdiff_ne
  have hrepr6_ne : bH.repr v0_vec 6 ≠ 0 := fun hz ↦ by
    have hsum : ∑ j : Fin 9, ‖bH.repr v0_vec j‖ ^ 2 = 1 := by
      have hp : ∑ j : Fin 9, ‖bH.repr v0_vec j‖ ^ 2 = ‖bH.repr v0_vec‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hp, bH.repr.norm_map, hv0_norm, one_pow]
    have h0 : ∑ j : Fin 9, ‖bH.repr v0_vec j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j = 6
        · subst hj; simp [hz]
        · simp [hrepr_zero j hj]
    linarith
  have heig6 : hH_symm.eigenvalues h9 6 = 1 := by
    have heig_6 : H_lin (bH 6) = (hH_symm.eigenvalues h9 6 : ℂ) • bH 6 := by
      dsimp only [bH]; exact hH_symm.apply_eigenvectorBasis h9 6
    have heq : bH.repr v0_vec 6 = (hH_symm.eigenvalues h9 6 : ℂ) * bH.repr v0_vec 6 := by
      rw [bH.repr_apply_apply]
      calc ⟪bH 6, v0_vec⟫_ℂ
          = ⟪bH 6, H_lin v0_vec⟫_ℂ := by rw [hH_v0]
        _ = ⟪H_lin (bH 6), v0_vec⟫_ℂ := (hH_symm (bH 6) v0_vec).symm
        _ = ⟪(hH_symm.eigenvalues h9 6 : ℂ) • bH 6, v0_vec⟫_ℂ := by rw [heig_6]
        _ = (hH_symm.eigenvalues h9 6 : ℂ) * ⟪bH 6, v0_vec⟫_ℂ := by
            rw [inner_smul_left, Complex.conj_ofReal]
    have hc_eq : (hH_symm.eigenvalues h9 6 : ℂ) = 1 :=
      mul_right_cancel₀ hrepr6_ne (heq.symm.trans (one_mul _).symm)
    exact Complex.ofReal_eq_one.mp hc_eq
  have hsv6_T : T_lin.singularValues 6 = 1 := by
    have hsq6 := T_lin.sq_singularValues_fin h9 6
    change T_lin.singularValues 6 ^ 2 = hH_symm.eigenvalues h9 6 at hsq6
    rw [heig6] at hsq6
    nlinarith [T_lin.singularValues_nonneg 6]
  have hsv6_S : (toEuclideanLin S_complex).singularValues 6 = 1 := by
    rw [ce_hsv_reindex 6]; exact hsv6_T
  have hsimple : IsSimpleSingularValue S_complex 6 := by
    refine Set.ncard_eq_one.mpr ⟨6, Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, fun j hj ↦ ?_⟩⟩
    change (toEuclideanLin S_complex).singularValues j =
      (toEuclideanLin S_complex).singularValues 6 at hj
    rw [ce_hsv_reindex j, hsv6_S] at hj
    rcases lt_trichotomy j 6 with hlt | rfl | hgt
    · have hle : T_lin.singularValues 5 ≤ T_lin.singularValues j :=
        T_lin.singularValues_antitone (by omega)
      have := ce_hsv5_gt
      linarith
    · rfl
    · have hle : T_lin.singularValues j ≤ T_lin.singularValues 7 :=
        T_lin.singularValues_antitone (by omega)
      have := ce_hsv7_lt
      linarith
  refine ⟨hsv6_S, hsimple, fun u v huv ↦ ?_⟩
  let u₀ : Fin 3 × Fin 3 → ℂ := v0_9 ∘ e9
  have hpair₀ :
      IsUnitSingularPair S_complex ((toEuclideanLin S_complex).singularValues 6) u₀ u₀ := by
    rw [hsv6_S, isUnitSingularPair_def]
    have hu₀_norm : ‖WithLp.toLp 2 u₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [← hv0_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e9 fun a ↦ ‖v0_9 a‖ ^ 2
    have hmul_eq : ∀ p : Fin 3 × Fin 3,
        (S_complex *ᵥ u₀) p = (ceS_ℂ *ᵥ v0_9) (e9 p) ∧
          (S_complexᴴ *ᵥ u₀) p = (ceS_ℂᴴ *ᵥ v0_9) (e9 p) := fun p ↦ by
      have hent (a b : Fin 3 × Fin 3) : S_complex a b = ceS_ℂ (e9 a) (e9 b) := by
        have := congrArg (fun M : Matrix (Fin 9) (Fin 9) ℂ ↦ M (e9 a) (e9 b)) ce_hS_reindex
        simpa [Matrix.reindex_apply, e9] using this
      refine ⟨?_, ?_⟩
      · simp only [mulVec, dotProduct, hent, u₀, Function.comp_apply]
        exact Equiv.sum_comp e9 fun x : Fin 9 ↦ ceS_ℂ (e9 p) x * v0_9 x
      · simp only [mulVec, dotProduct, Matrix.conjTranspose_apply, hent, u₀, Function.comp_apply]
        exact Equiv.sum_comp e9 fun x : Fin 9 ↦ star (ceS_ℂ x (e9 p)) * v0_9 x
    refine ⟨hu₀_norm, hu₀_norm, ?_, ?_⟩
    · ext p; rw [(hmul_eq p).1, hS_v0]; simp [u₀]
    · ext p; rw [(hmul_eq p).2, hSh_v0]; simp [u₀]
  obtain ⟨c, _, rfl, rfl⟩ := hsimple.exists_norm_eq_one_smul_eq hpair₀ huv
  have hcol2_zero : ∀ r : Fin 3, u₀ (2, r) = 0 := fun r ↦ by
    fin_cases r <;> simp [u₀, e9, finProdFinEquiv, v0_9]
  let e2 : Fin 3 → ℂ := ![0, 0, 1]
  have he2_ne : e2 ≠ 0 := by intro h; have := congrFun h 2; simp [e2] at this
  have hkill : (blockCols (c • u₀)) *ᵥ e2 = 0 := by
    ext r
    simp [mulVec, dotProduct, Fin.sum_univ_three, e2, hcol2_zero r]
  refine ⟨fun hinj ↦ he2_ne (hinj (hkill.trans (Matrix.mulVec_zero _).symm)),
    fun hinj ↦ he2_ne (hinj (hkill.trans (Matrix.mulVec_zero _).symm))⟩

/-- **Erratum 5 counterexample (Lemma 3.4 `\label{lem3k}`, lines 508–511):**
For `k = 3`, `ι₁ = Fin 3`, `ι₂ = Fin 3`, there exist explicit rational/complex matrices
`A, B, C, D` and `lam = ![0, 1, 2]` with `γ_star i j = 1` for `i < j` (strictly positive!) such
that `A - lam i • 1`, every `M_i = schurBlockDiag A B C D lam i`, and every
`N_{ij} = schurBlockCoupling A B C lam i j` (`i < j`) are invertible, `γ_star` is a global
maximizer of `s_6(S_3(D, γ))` with simple singular value `s_6(S_3(D, γ_star)) = 1 > 0`, yet
**every** unit singular pair `(u, v)` at `s_6(S_3(D, γ_star))` has zero third block-row and hence
both `U(γ_star) = blockCols u` and `V(γ_star) = blockCols v` fail full column rank. -/
theorem erratum_lemma3_4_full_rank_counterexample :
    ∃ (A B C D : Matrix (Fin 3) (Fin 3) ℂ) (lam : Fin 3 → ℂ) (γ_star : Fin 3 → Fin 3 → ℂ),
      Function.Injective lam ∧
      (∀ i : Fin 3, IsUnit (A - lam i • 1)) ∧
      (∀ i : Fin 3, IsUnit (schurBlockDiag A B C D lam i)) ∧
      (∀ i j : Fin 3, i < j → IsUnit (schurBlockCoupling A B C lam i j)) ∧
      (∀ i j : Fin 3, i < j → 0 < (γ_star i j).re ∧ (γ_star i j).im = 0) ∧
      IsMaxOn (fun γ : Fin 3 → Fin 3 → ℂ ↦
        (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues 6) Set.univ γ_star ∧
      (toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues 6 = 1 ∧
      IsSimpleSingularValue (reducedPencil A B C D lam γ_star) 6 ∧
      ∀ u v : Fin 3 × Fin 3 → ℂ,
        IsUnitSingularPair (reducedPencil A B C D lam γ_star)
          ((toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues 6) u v →
          ¬ Function.Injective (blockCols u).mulVec ∧
            ¬ Function.Injective (blockCols v).mulVec := by
  have hlam_inj : Function.Injective ceLam := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp [ceLam] at h ⊢
  have hγ_pos : ∀ i j : Fin 3, i < j → 0 < (ceGammaStar i j).re ∧ (ceGammaStar i j).im = 0 := by
    intro i j hij; simp [ceGammaStar, hij]
  have hmax : IsMaxOn (fun γ : Fin 3 → Fin 3 → ℂ ↦
      (toEuclideanLin (reducedPencil ceA ceB ceC ceD ceLam γ)).singularValues 6)
      Set.univ ceGammaStar := by
    intro γ _; dsimp only; rw [ce_hsv6_and_bad.1]; exact ce_hupper_all γ
  exact ⟨ceA, ceB, ceC, ceD, ceLam, ceGammaStar, hlam_inj, ce_hA, ce_hM, ce_hN, hγ_pos, hmax,
    ce_hsv6_and_bad.1, ce_hsv6_and_bad.2.1, ce_hsv6_and_bad.2.2⟩

end ErrataCounterexamples

end Papers.arxiv_2510_18486
