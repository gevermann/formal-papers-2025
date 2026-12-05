module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09432.SpectralMethods
import Papers.arxiv_2502_09432.GSTD
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Spectral Exactness and Spectral Reformulations

This module formalizes the remaining claims of Appendix G (`main.tex:1436–1517`): rank-2
second-order spectral exactness (with signed combinations and a counterexample to the literal
positive-only formula), the orthogonal and squared-projection reformulations, and the
refutation of the claimed convexity of `B` for `n ≥ 3` (alongside its positive `n = 2` counterpart).

## Main definitions

* `secondOrderLiteral`, `secondOrderSigned`: literal positive-only and repaired signed
  second-order spectral approximations.
* `orthDomain`, `sqProjBall`, `sqProjSphere`: orthogonal and squared eigen-projection domains.

## Main results

* `secondOrder_signed_rankTwo_exact`, `secondOrder_literal_counterexample`: repaired rank-2
  exactness (`main.tex:1436–1437`) and counterexample to the literal positive-only formula.
* `nonnegMatrixNormSq_eq_sSup_orth`, `convex_orthDomain`, `convexOn_weightedSq`: orthogonal
  reformulation (`main.tex:1477–1492`).
* `nonnegMatrixNormSq_eq_sSup_sqProj`, `sqProj_unbounded_counterexample`: squared-projection
  reformulation (`main.tex:1495–1507`) with repaired unit-ball constraint and counterexample without
  it.
* `sqProjSphere_not_convex_three`, `sqProjSphere_convex_two`: refutation of Proposition
  `main.tex:1509–1517` for `n = 3` (even under `‖vᵢ⁺‖₂ ≥ ‖vᵢ⁻‖₂`) and positive convexity for
  `n = 2`.
-/

open scoped Matrix ENNReal BigOperators

namespace Papers.arxiv_2502_09432

public section

private lemma holder_two_two' : ENNReal.HolderConjugate 2 2 := by
  refine ⟨?_⟩
  rw [← two_mul, inv_one]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-! ### Rank-two second-order exactness and literal counterexample (`main.tex:1436–1437`) -/

/-- Literal positive-only second-order spectral value `f₂` (`main.tex:1374`). -/
noncomputable def secondOrderLiteral {m : Type*} [Fintype m] {n : ℕ}
    (A : Matrix m (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup { y : ℝ | ∃ (i j : Fin n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧
    y = lpNorm 2 (A *ᵥ projUnit (t • Vᵀ i + (1 - t) • Vᵀ j)) }

/-- Repaired signed second-order spectral value `f₂^±` allowing signs `s₁, s₂ ∈ {-1, 1}`. -/
noncomputable def secondOrderSigned {m : Type*} [Fintype m] {n : ℕ}
    (A : Matrix m (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup { y : ℝ | ∃ (i j : Fin n) (t s₁ s₂ : ℝ),
    t ∈ Set.Icc (0 : ℝ) 1 ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
    y = lpNorm 2 (A *ᵥ projUnit ((s₁ * t) • Vᵀ i + (s₂ * (1 - t)) • Vᵀ j)) }

/-- **Repaired Rank-2 Second-Order Exactness** (`main.tex:1436–1437`): when `A` has rank at most 2
(`∀ i, 2 ≤ i.val → λᵢ = 0`, with `2 ≤ n`), the signed second-order spectral value `f₂^±` equals
`max_{‖x‖₂ ≤ 1, x ≥ 0} ‖A x‖₂`. -/
theorem secondOrder_signed_rankTwo_exact {m : Type*} [Fintype m] {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A)
    (hrank : ∀ i : Fin n, 2 ≤ i.val → D.lam i = 0) :
    secondOrderSigned A D.V = nonnegMatrixNorm A := by
  let S := { y : ℝ | ∃ (i j : Fin n) (t s₁ s₂ : ℝ),
    t ∈ Set.Icc (0 : ℝ) 1 ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
    y = lpNorm 2 (A *ᵥ projUnit ((s₁ * t) • D.Vᵀ i + (s₂ * (1 - t)) • D.Vᵀ j)) }
  have hbdd : BddAbove S := ⟨nonnegMatrixNorm A, by
    rintro _ ⟨i, j, t, s₁, s₂, _, _, _, rfl⟩
    exact lpNorm_mulVec_le_nonnegMatrixNorm A (projUnit_mem_nonnegUnitBall _)⟩
  have hne : S.Nonempty := by
    refine ⟨_, ⟨⟨0, by omega⟩, ⟨1, by omega⟩, 1, 1, 1, ⟨by norm_num, le_rfl⟩,
      Or.inl rfl, Or.inl rfl, rfl⟩⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨i, j, t, s₁, s₂, _, _, _, rfl⟩
    exact lpNorm_mulVec_le_nonnegMatrixNorm A (projUnit_mem_nonnegUnitBall _)
  · obtain ⟨x, hx, heq⟩ := exists_maximizer_nonnegMatrixNorm A
    by_cases h0 : nonnegMatrixNorm A = 0
    · rw [h0]
      obtain ⟨y, hy⟩ := hne
      rcases hy with ⟨i, j, t, s₁, s₂, ht, hs1, hs2, rfl⟩
      exact le_trans (lpNorm_nonneg 2 _) (le_csSup hbdd ⟨i, j, t, s₁, s₂, ht, hs1, hs2, rfl⟩)
    · have hpos : 0 < nonnegMatrixNorm A := lt_of_le_of_ne (nonnegMatrixNorm_nonneg A) (Ne.symm h0)
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let y : Fin n → ℝ := (Aᵀ * A) *ᵥ x
      let a0 : ℝ := D.lam i0 * (D.Vᵀ i0 ⬝ᵥ x)
      let a1 : ℝ := D.lam i1 * (D.Vᵀ i1 ⬝ᵥ x)
      have hy_expand : y = a0 • D.Vᵀ i0 + a1 • D.Vᵀ i1 := by
        ext r
        have hspec_x : y r = ∑ k : Fin n, D.V r k * (D.lam k * (D.Vᵀ k ⬝ᵥ x)) := by
          dsimp only [y]
          rw [D.spectral, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          change ∑ k : Fin n, D.V r k * (Matrix.diagonal D.lam *ᵥ (D.Vᵀ *ᵥ x)) k = _
          simp_rw [Matrix.mulVec_diagonal, transpose_mulVec_apply]
        rw [hspec_x]
        have hsum2 : ∑ k : Fin n, D.V r k * (D.lam k * (D.Vᵀ k ⬝ᵥ x)) =
            ∑ k ∈ ({i0, i1} : Finset (Fin n)), D.V r k * (D.lam k * (D.Vᵀ k ⬝ᵥ x)) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
          have hk2 : 2 ≤ k.val := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have h0' : k.val ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
            have h1' : k.val ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
            omega
          rw [hrank k hk2, zero_mul, mul_zero]
        rw [hsum2, Finset.sum_pair (by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, a0, a1]
        ring
      have hxy : x ⬝ᵥ y = nonnegMatrixNorm A ^ 2 := by
        rw [← heq, lpNorm_two_mulVec_sq]
      have hnorm_ab : 0 < |a0| + |a1| := by
        by_contra h
        have hle : |a0| + |a1| ≤ 0 := le_of_not_gt h
        have ha0 : a0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a0, abs_nonneg a1])
        have ha1 : a1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a0, abs_nonneg a1])
        rw [hy_expand, ha0, ha1, zero_smul, zero_smul, add_zero, dotProduct_zero] at hxy
        nlinarith [sq_pos_of_pos hpos]
      let c : ℝ := |a0| + |a1|
      let t : ℝ := |a0| / c
      let s₁ : ℝ := if 0 ≤ a0 then 1 else -1
      let s₂ : ℝ := if 0 ≤ a1 then 1 else -1
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (abs_nonneg _) hnorm_ab.le, ?_⟩
        rw [div_le_one hnorm_ab]
        linarith [abs_nonneg a1]
      have hs1_mem : s₁ = 1 ∨ s₁ = -1 := by dsimp only [s₁]; split_ifs <;> simp
      have hs2_mem : s₂ = 1 ∨ s₂ = -1 := by dsimp only [s₂]; split_ifs <;> simp
      have h1mt : 1 - t = |a1| / c := by
        dsimp only [t, c]; field_simp [hnorm_ab.ne']; ring
      have hscaled : c⁻¹ • y = (s₁ * t) • D.Vᵀ i0 + (s₂ * (1 - t)) • D.Vᵀ i1 := by
        rw [hy_expand, smul_add, smul_smul, smul_smul, h1mt]
        have h0_eq : c⁻¹ * a0 = s₁ * t := by
          dsimp only [s₁, t]; split_ifs with h
          · rw [abs_of_nonneg h]; ring
          · rw [abs_of_neg (lt_of_not_ge h)]; ring
        have h1_eq : c⁻¹ * a1 = s₂ * (|a1| / c) := by
          dsimp only [s₂]; split_ifs with h
          · rw [abs_of_nonneg h]; ring
          · rw [abs_of_neg (lt_of_not_ge h)]; ring
        rw [h0_eq, h1_eq]
      have hu_eq : projUnit ((s₁ * t) • D.Vᵀ i0 + (s₂ * (1 - t)) • D.Vᵀ i1) = projUnit y := by
        rw [← hscaled, projUnit_smul_pos (inv_pos.mpr hnorm_ab)]
      have hcs1 : nonnegMatrixNorm A ^ 2 ≤ lpNorm 2 (posPart y) := by
        have hx' := mem_nonnegUnitBall.mp hx
        calc nonnegMatrixNorm A ^ 2 = x ⬝ᵥ y := hxy.symm
          _ ≤ x ⬝ᵥ posPart y := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (by rw [posPart_apply]; exact le_max_left _ _) (hx'.2 k)
          _ ≤ lpNorm 2 x * lpNorm 2 (posPart y) := dotProduct_le_lpNorm_mul holder_two_two' _ _
          _ ≤ 1 * lpNorm 2 (posPart y) :=
              mul_le_mul_of_nonneg_right hx'.1 (lpNorm_nonneg 2 _)
          _ = lpNorm 2 (posPart y) := one_mul _
      have hcs2 : lpNorm 2 (posPart y) ≤ nonnegMatrixNorm A * lpNorm 2 (A *ᵥ projUnit y) := by
        calc lpNorm 2 (posPart y) = y ⬝ᵥ projUnit y := (dotProduct_projUnit y).symm
          _ = (A *ᵥ x) ⬝ᵥ (A *ᵥ projUnit y) := by
              dsimp only [y]
              rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
          _ ≤ lpNorm 2 (A *ᵥ x) * lpNorm 2 (A *ᵥ projUnit y) :=
              dotProduct_le_lpNorm_mul holder_two_two' _ _
          _ = nonnegMatrixNorm A * lpNorm 2 (A *ᵥ projUnit y) := by rw [heq]
      have hge : nonnegMatrixNorm A ≤ lpNorm 2 (A *ᵥ projUnit y) := by
        nlinarith [hcs1, hcs2, hpos]
      rw [← hu_eq] at hge
      exact le_trans hge (le_csSup hbdd ⟨i0, i1, t, s₁, s₂, ht_mem, hs1_mem, hs2_mem, rfl⟩)

/-- **Counterexample to literal positive-only `f₂`** (`main.tex:1436–1437`): for the rank-2
3×3 matrix with orthonormal eigenvectors `v₀ = (2, -2, 1)/3`, `v₁ = (-19, -2, 34)/39`,
`v₂ = (22, 29, 14)/39` and eigenvalues `λ = (16, 9, 0)`, all columns satisfy `‖vᵢ⁺‖₂ ≥ ‖vᵢ⁻‖₂`,
yet `f₂ ≤ 3 < √(14065 / 1521) = ‖A e₀‖₂ ≤ max_{‖x‖₂ ≤ 1, x ≥ 0} ‖A x‖₂`. -/
theorem secondOrder_literal_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (D : OrientedSpectralDecomp A),
      (∀ i : Fin 3, 2 ≤ i.val → D.lam i = 0) ∧
      secondOrderLiteral A D.V < nonnegMatrixNorm A := by
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(2 : ℝ) / 3, -19 / 39, 22 / 39;
       -2 / 3, -2 / 39, 29 / 39;
       1 / 3, 34 / 39, 14 / 39]
  let lam : Fin 3 → ℝ := ![16, 9, 0]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 3, 0]
  let A : Matrix (Fin 3) (Fin 3) ℝ := M * Vᵀ
  have horth_l : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have horth_r : V * Vᵀ = 1 := mul_eq_one_comm.mp horth_l
  have hspec : Aᵀ * A = V * Matrix.diagonal lam * Vᵀ := by
    have hdiag : Mᵀ * M = Matrix.diagonal lam := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, lam, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    calc Aᵀ * A = (V * Mᵀ) * (M * Vᵀ) := by
          simp [A, Matrix.transpose_mul]
      _ = V * (Mᵀ * M) * Vᵀ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ]
      _ = V * Matrix.diagonal lam * Vᵀ := by rw [hdiag]
  have horient : ∀ i : Fin 3, lpNorm 2 (negPart (Vᵀ i)) ≤ lpNorm 2 (posPart (Vᵀ i)) := fun i ↦ by
    rw [lpNorm_two_eq_sqrt, lpNorm_two_eq_sqrt]
    apply Real.sqrt_le_sqrt
    fin_cases i <;> simp [Fin.sum_univ_three, V] <;> norm_num
  let D : OrientedSpectralDecomp A := {
    V := V
    lam := lam
    orth_left := horth_l
    orth_right := horth_r
    spectral := hspec
    lam_antitone := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢; norm_num
    lam_nonneg := fun i ↦ by fin_cases i <;> simp [lam]
    oriented := horient
  }
  refine ⟨A, D, fun i hi ↦ by fin_cases i <;> simp [D, lam] at hi ⊢, ?_⟩
  have hcol_ineq : ∀ k : Fin 3, 0 ≤ V 2 k ∧ V 0 k ≤ 2 * V 2 k := fun k ↦ by
    fin_cases k <;> simp [V] <;> norm_num
  have hf2_le_three : secondOrderLiteral A D.V ≤ 3 := by
    refine csSup_le ⟨_, ⟨0, 0, 1, ⟨by norm_num, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨i, j, t, ht, rfl⟩
    let w : Fin 3 → ℝ := t • Vᵀ i + (1 - t) • Vᵀ j
    let u : Fin 3 → ℝ := posPart w
    have hw2_nn : 0 ≤ w 2 :=
      add_nonneg (mul_nonneg ht.1 (hcol_ineq i).1)
        (mul_nonneg (sub_nonneg.mpr ht.2) (hcol_ineq j).1)
    have hw0_le : w 0 ≤ 2 * w 2 := by
      have hi := (hcol_ineq i).2
      have hj := (hcol_ineq j).2
      change t * V 0 i + (1 - t) * V 0 j ≤ 2 * (t * V 2 i + (1 - t) * V 2 j)
      nlinarith [ht.1, ht.2]
    have hu0_nn : 0 ≤ u 0 := posPart_nonneg w 0
    have hu1_nn : 0 ≤ u 1 := posPart_nonneg w 1
    have hu2_eq : u 2 = w 2 := by dsimp only [u]; rw [posPart_apply]; exact max_eq_left hw2_nn
    have hu0_le : u 0 ≤ 2 * u 2 := by
      rw [hu2_eq]; dsimp only [u]; rw [posPart_apply]; exact max_le hw0_le (by linarith)
    have hquad : 7 * (Vᵀ 0 ⬝ᵥ u) ^ 2 ≤ 9 * (Vᵀ 2 ⬝ᵥ u) ^ 2 := by
      have hv0 : Vᵀ 0 ⬝ᵥ u = (26 * u 0 - 26 * u 1 + 13 * u 2) / 39 := by
        simp [dotProduct, Fin.sum_univ_three, V]; ring
      have hv2 : Vᵀ 2 ⬝ᵥ u = (22 * u 0 + 29 * u 1 + 14 * u 2) / 39 := by
        simp [dotProduct, Fin.sum_univ_three, V]; ring
      rw [hv0, hv2]
      set d : ℝ := 2 * u 2 - u 0
      have hd : 0 ≤ d := sub_nonneg.mpr hu0_le
      have hu2 : u 2 = (u 0 + d) / 2 := by dsimp only [d]; ring
      rw [hu2]
      have hpoly : 9 * ((22 * u 0 + 29 * u 1 + 14 * ((u 0 + d) / 2)) / 39) ^ 2 -
          7 * ((26 * u 0 - 26 * u 1 + 13 * ((u 0 + d) / 2)) / 39) ^ 2 =
          (701 * u 0 ^ 2 + 11348 * u 1 ^ 2 + 581 * d ^ 2 +
           107872 * u 0 * u 1 + 24080 * u 1 * d + 2786 * u 0 * d) / (4 * 39 ^ 2) := by ring
      have hnn : 0 ≤ (701 * u 0 ^ 2 + 11348 * u 1 ^ 2 + 581 * d ^ 2 +
          107872 * u 0 * u 1 + 24080 * u 1 * d + 2786 * u 0 * d) / (4 * 39 ^ 2) := by positivity
      linarith
    have hAu_sq : lpNorm 2 (A *ᵥ u) ^ 2 ≤ 9 * lpNorm 2 u ^ 2 := by
      have horth_u : lpNorm 2 u ^ 2 =
          (Vᵀ 0 ⬝ᵥ u) ^ 2 + (Vᵀ 1 ⬝ᵥ u) ^ 2 + (Vᵀ 2 ⬝ᵥ u) ^ 2 := by
        rw [← lpNorm_transpose_mulVec horth_r u, lpNorm_two_sq, Fin.sum_univ_three]
        simp_rw [transpose_mulVec_apply]
      rw [D.mulVec_norm_sq, Fin.sum_univ_three, horth_u]
      change 16 * (Vᵀ 0 ⬝ᵥ u) ^ 2 + 9 * (Vᵀ 1 ⬝ᵥ u) ^ 2 + 0 * (Vᵀ 2 ⬝ᵥ u) ^ 2 ≤ _
      linarith
    have hproj_sq : lpNorm 2 (A *ᵥ projUnit w) ^ 2 ≤ 9 := by
      rw [projUnit_eq_smul, Matrix.mulVec_smul, lpNorm_smul,
        abs_of_nonneg (inv_nonneg.mpr (lpNorm_nonneg 2 u)), mul_pow, inv_pow]
      by_cases h0 : lpNorm 2 u = 0
      · simp [h0]
      · have hpos : 0 < lpNorm 2 u ^ 2 := sq_pos_of_ne_zero h0
        rw [inv_mul_le_iff₀ hpos, mul_comm]
        exact hAu_sq
    nlinarith [lpNorm_nonneg 2 (A *ᵥ projUnit w)]
  let e0 : Fin 3 → ℝ := ![1, 0, 0]
  have he0 : e0 ∈ nonnegUnitBall (Fin 3) := by
    rw [mem_nonnegUnitBall]
    refine ⟨?_, fun k ↦ by fin_cases k <;> simp [e0]⟩
    rw [lpNorm_two_eq_sqrt, Fin.sum_univ_three]; simp [e0]
  have hAe0_sq : lpNorm 2 (A *ᵥ e0) ^ 2 = 14065 / 1521 := by
    rw [D.mulVec_norm_sq, Fin.sum_univ_three]
    change 16 * (Vᵀ 0 ⬝ᵥ e0) ^ 2 + 9 * (Vᵀ 1 ⬝ᵥ e0) ^ 2 + 0 * (Vᵀ 2 ⬝ᵥ e0) ^ 2 = 14065 / 1521
    simp [dotProduct, Fin.sum_univ_three, V, e0]
    norm_num
  have hgt3 : 3 < lpNorm 2 (A *ᵥ e0) := by
    nlinarith [lpNorm_nonneg 2 (A *ᵥ e0), hAe0_sq]
  exact lt_of_le_of_lt hf2_le_three (lt_of_lt_of_le hgt3 (lpNorm_mulVec_le_nonnegMatrixNorm A he0))

/-! ### Orthogonal and squared-projection reformulations (`main.tex:1477–1517`) -/

/-- Orthogonal-coordinate feasible set `{σ | ‖σ‖₂ ≤ 1 ∧ V σ ≥ 0}` (`main.tex:1478`). -/
def orthDomain {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  { σ | lpNorm 2 σ ≤ 1 ∧ ∀ j, 0 ≤ (V *ᵥ σ) j }

/-- Squared eigen-projection set over the nonnegative unit ball (`main.tex:1497` repaired with
`‖x‖₂ ≤ 1`). -/
def sqProjBall {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  { b | ∃ x ∈ nonnegUnitBall (Fin n), ∀ i, b i = (Vᵀ i ⬝ᵥ x) ^ 2 }

/-- Squared eigen-projection set over the nonnegative unit sphere (`main.tex:1511`). -/
def sqProjSphere {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  { b | ∃ x ∈ nonnegUnitSphere (Fin n), ∀ i, b i = (Vᵀ i ⬝ᵥ x) ^ 2 }

/-- **Proposition `main.tex:1477–1487`**: Orthogonal reformulation
`max_{‖x‖₂ ≤ 1, x ≥ 0} xᵀ Aᵀ A x = max_{V σ ≥ 0, ‖σ‖₂ ≤ 1} ∑ i, λᵢ σᵢ²`. -/
theorem nonnegMatrixNormSq_eq_sSup_orth {m : Type*} [Fintype m] {n : ℕ}
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A) :
    nonnegMatrixNormSq A =
      sSup ((fun σ : Fin n → ℝ ↦ ∑ i, D.lam i * σ i ^ 2) '' orthDomain D.V) := by
  have himg : (fun x ↦ x ⬝ᵥ ((Aᵀ * A) *ᵥ x)) '' nonnegUnitBall (Fin n) =
      (fun σ : Fin n → ℝ ↦ ∑ i, D.lam i * σ i ^ 2) '' orthDomain D.V := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_nonnegUnitBall] at hx
      refine ⟨D.Vᵀ *ᵥ x, ⟨?_, ?_⟩, ?_⟩
      · rw [lpNorm_transpose_mulVec D.orth_right]; exact hx.1
      · intro j; rw [Matrix.mulVec_mulVec, D.orth_right, Matrix.one_mulVec]; exact hx.2 j
      · dsimp only
        rw [← lpNorm_two_mulVec_sq, D.mulVec_norm_sq]
        simp_rw [transpose_mulVec_apply]
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨D.V *ᵥ σ, mem_nonnegUnitBall.mpr ⟨?_, hσ.2⟩, ?_⟩
      · rw [lpNorm_orth_mulVec D.orth_left]; exact hσ.1
      · dsimp only
        rw [← lpNorm_two_mulVec_sq, D.mulVec_norm_sq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : D.Vᵀ i ⬝ᵥ (D.V *ᵥ σ) = σ i := by
          rw [← transpose_mulVec_apply, Matrix.mulVec_mulVec, D.orth_left, Matrix.one_mulVec]
        rw [hi]
  rw [nonnegMatrixNormSq_eq_sSup, himg]

/-- Convexity of the orthogonal feasible domain `orthDomain V` (`main.tex:1490`). -/
theorem convex_orthDomain {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ (orthDomain V) := by
  intro σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab
  refine ⟨?_, fun j ↦ ?_⟩
  · calc lpNorm 2 (a • σ₁ + b • σ₂)
        ≤ lpNorm 2 (a • σ₁) + lpNorm 2 (b • σ₂) := lpNorm_add_le (p := 2) _ _
      _ = a * lpNorm 2 σ₁ + b * lpNorm 2 σ₂ := by
          rw [lpNorm_smul, lpNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hσ₁.1 ha)
          (mul_le_mul_of_nonneg_left hσ₂.1 hb)
      _ = 1 := by linarith
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact add_nonneg (mul_nonneg ha (hσ₁.2 j)) (mul_nonneg hb (hσ₂.2 j))

/-- Convexity of the weighted quadratic objective `σ ↦ ∑ i, λᵢ σᵢ²` (`main.tex:1490`). -/
theorem convexOn_weightedSq {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    ConvexOn ℝ Set.univ (fun σ : Fin n → ℝ ↦ ∑ i, lam i * σ i ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : (a * x i + b * y i) ^ 2 ≤ a * x i ^ 2 + b * y i ^ 2 := by
    have : a * x i ^ 2 + b * y i ^ 2 - (a * x i + b * y i) ^ 2 =
        a * b * (x i - y i) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x i - y i)]
  have hmul := mul_le_mul_of_nonneg_left hsq (hlam i)
  change lam i * (a * x i + b * y i) ^ 2 ≤ a * (lam i * x i ^ 2) + b * (lam i * y i ^ 2)
  linarith

/-- **Repaired Proposition `main.tex:1495–1507`**: with the unit-ball constraint `‖x‖₂ ≤ 1` included
in `sqProjBall V`, `max_{‖x‖₂ ≤ 1, x ≥ 0} xᵀ Aᵀ A x = max_{b ∈ sqProjBall V} ∑ i, λᵢ bᵢ`. -/
theorem nonnegMatrixNormSq_eq_sSup_sqProj {m : Type*} [Fintype m] {n : ℕ}
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A) :
    nonnegMatrixNormSq A =
      sSup ((fun b : Fin n → ℝ ↦ ∑ i, D.lam i * b i) '' sqProjBall D.V) := by
  have himg : (fun x ↦ x ⬝ᵥ ((Aᵀ * A) *ᵥ x)) '' nonnegUnitBall (Fin n) =
      (fun b : Fin n → ℝ ↦ ∑ i, D.lam i * b i) '' sqProjBall D.V := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun i ↦ (D.Vᵀ i ⬝ᵥ x) ^ 2, ⟨x, hx, fun _ ↦ rfl⟩, ?_⟩
      dsimp only
      rw [← lpNorm_two_mulVec_sq, D.mulVec_norm_sq]
    · rintro ⟨b, ⟨x, hx, hb⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      dsimp only
      rw [← lpNorm_two_mulVec_sq, D.mulVec_norm_sq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hb i]
  rw [nonnegMatrixNormSq_eq_sSup, himg]

/-- **Counterexample to literal `main.tex:1497` omitting `‖x‖₂ ≤ 1`**: without the norm bound on
`x ≥ 0`, the linear objective `∑ λᵢ bᵢ` is unbounded above for `A = I₁`. -/
theorem sqProj_unbounded_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (D : OrientedSpectralDecomp A),
      ∀ M : ℝ, ∃ x : Fin 1 → ℝ, (∀ j, 0 ≤ x j) ∧
        M < ∑ i, D.lam i * (D.Vᵀ i ⬝ᵥ x) ^ 2 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let D : OrientedSpectralDecomp A := {
    V := 1
    lam := fun _ ↦ 1
    orth_left := by simp
    orth_right := by simp
    spectral := by simp [A]
    lam_antitone := fun _ _ _ ↦ le_rfl
    lam_nonneg := fun _ ↦ by norm_num
    oriented := fun i ↦ by
      fin_cases i
      have hpos : lpNorm 2 (posPart ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ 0)) = 1 := by
        rw [lpNorm_two_eq_sqrt]; simp
      have hneg : lpNorm 2 (negPart ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ 0)) = 0 := by
        rw [lpNorm_two_eq_sqrt]; simp
      change lpNorm 2 (negPart ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ 0)) ≤
        lpNorm 2 (posPart ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ 0))
      linarith
  }
  refine ⟨A, D, fun M ↦ ⟨fun _ ↦ max M 0 + 1, fun _ ↦ by positivity, ?_⟩⟩
  simp only [D, Fin.sum_univ_one, one_mul, Matrix.transpose_one, dotProduct, Matrix.one_apply_eq]
  nlinarith [le_max_left M 0, le_max_right M 0]

/-! ### Refutation of Proposition `main.tex:1509–1517` (Convexity of `B`) -/

/-- **Refutation of Proposition `main.tex:1509–1517`**: For `n = 3`, there exists an orthogonal
matrix `V` (even satisfying all standing orientation hypotheses `‖vᵢ⁺‖₂ ≥ ‖vᵢ⁻‖₂`) such that the
squared-projection set `B = { b | ∃ x ≥ 0, ‖x‖₂ = 1, bᵢ = ⟨vᵢ, x⟩² }` is **not** convex.
Specifically, for `v₀ = (1, 1, 1)/√3`, `v₁ = (1, -1, 0)/√2`, `v₂ = (-1, -1, 2)/√6`, both
`b₁ = Φ(e₀) = (1/3, 1/2, 1/6)` and `b₂ = Φ(e₂) = (1/3, 0, 2/3)` lie in `B`, yet their midpoint
`(1/3, 1/4, 5/12)` does not lie in `B`. -/
theorem sqProjSphere_not_convex_three :
    ∃ (V : Matrix (Fin 3) (Fin 3) ℝ),
      Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      (∀ i : Fin 3, lpNorm 2 (negPart (Vᵀ i)) ≤ lpNorm 2 (posPart (Vᵀ i))) ∧
      ¬ Convex ℝ (sqProjSphere V) := by
  let a : ℝ := 1 / Real.sqrt 3
  let b : ℝ := 1 / Real.sqrt 2
  let c : ℝ := 1 / Real.sqrt 6
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hc_pos : 0 < c := by positivity
  have ha_sq : a * a = 1 / 3 := by
    dsimp only [a]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hb_sq : b * b = 1 / 2 := by
    dsimp only [b]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hc_sq : c * c = 1 / 6 := by
    dsimp only [c]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    !![a, b, -c;
       a, -b, -c;
       a, 0, 2 * c]
  have horth_l : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [ha_sq, hb_sq, hc_sq]
  have horth_r : V * Vᵀ = 1 := mul_eq_one_comm.mp horth_l
  have horient : ∀ i : Fin 3, lpNorm 2 (negPart (Vᵀ i)) ≤ lpNorm 2 (posPart (Vᵀ i)) := fun i ↦ by
    rw [lpNorm_two_eq_sqrt, lpNorm_two_eq_sqrt]
    apply Real.sqrt_le_sqrt
    fin_cases i
    · simp only [Fin.sum_univ_three, posPart_apply, negPart_apply]
      have h0 : V 0 0 = a := by simp [V]
      have h1 : V 1 0 = a := by simp [V]
      have h2 : V 2 0 = a := by simp [V]
      simp [h0, h1, h2, max_eq_right (by linarith : -a ≤ 0), max_eq_left ha_pos.le]
      nlinarith [ha_sq]
    · simp only [Fin.sum_univ_three, posPart_apply, negPart_apply]
      have h0 : V 0 1 = b := by simp [V]
      have h1 : V 1 1 = -b := by simp [V]
      have h2 : V 2 1 = 0 := by simp [V]
      simp [h0, h1, h2, max_eq_right (by linarith : -b ≤ 0), max_eq_left hb_pos.le]
    · simp only [Fin.sum_univ_three, posPart_apply, negPart_apply]
      have h0 : V 0 2 = -c := by simp [V]
      have h1 : V 1 2 = -c := by simp [V]
      have h2 : V 2 2 = 2 * c := by simp [V]
      simp [h0, h1, h2, max_eq_left hc_pos.le, max_eq_right (by linarith : -c ≤ 0),
        max_eq_right (by linarith : -(2 * c) ≤ 0), max_eq_left (by linarith : 0 ≤ 2 * c)]
      nlinarith [hc_sq]
  refine ⟨V, horth_l, horth_r, horient, fun hconv ↦ ?_⟩
  let e0 : Fin 3 → ℝ := ![1, 0, 0]
  let e2 : Fin 3 → ℝ := ![0, 0, 1]
  have he0 : e0 ∈ nonnegUnitSphere (Fin 3) := by
    rw [mem_nonnegUnitSphere]
    refine ⟨?_, fun k ↦ by fin_cases k <;> simp [e0]⟩
    rw [lpNorm_two_eq_sqrt, Fin.sum_univ_three]; simp [e0]
  have he2 : e2 ∈ nonnegUnitSphere (Fin 3) := by
    rw [mem_nonnegUnitSphere]
    refine ⟨?_, fun k ↦ by fin_cases k <;> simp [e2]⟩
    rw [lpNorm_two_eq_sqrt, Fin.sum_univ_three]; simp [e2]
  let b1 : Fin 3 → ℝ := fun i ↦ (Vᵀ i ⬝ᵥ e0) ^ 2
  let b2 : Fin 3 → ℝ := fun i ↦ (Vᵀ i ⬝ᵥ e2) ^ 2
  have hb1 : b1 ∈ sqProjSphere V := ⟨e0, he0, fun _ ↦ rfl⟩
  have hb2 : b2 ∈ sqProjSphere V := ⟨e2, he2, fun _ ↦ rfl⟩
  have hmid : (1 / 2 : ℝ) • b1 + (1 / 2 : ℝ) • b2 ∈ sqProjSphere V :=
    hconv hb1 hb2 (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with ⟨x, hx, hxb⟩
  rw [mem_nonnegUnitSphere] at hx
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have := lpNorm_two_sq x
    rw [hx.1, one_pow] at this
    simpa [Fin.sum_univ_three] using this.symm
  have hmid0 : ((1 / 2 : ℝ) • b1 + (1 / 2 : ℝ) • b2) 0 = 1 / 3 := by
    simp [b1, b2, dotProduct, Fin.sum_univ_three, V, e0, e2]
    nlinarith [ha_sq]
  have hmid1 : ((1 / 2 : ℝ) • b1 + (1 / 2 : ℝ) • b2) 1 = 1 / 4 := by
    simp [b1, b2, dotProduct, Fin.sum_univ_three, V, e0, e2]
    nlinarith [hb_sq]
  have h0 := hxb 0
  rw [hmid0] at h0
  have h1 := hxb 1
  rw [hmid1] at h1
  have hv0x : (Vᵀ 0 ⬝ᵥ x) ^ 2 = (x 0 + x 1 + x 2) ^ 2 / 3 := by
    have hdot : Vᵀ 0 ⬝ᵥ x = a * (x 0 + x 1 + x 2) := by
      simp [dotProduct, Fin.sum_univ_three, V]; ring
    rw [hdot, mul_pow]
    have : a ^ 2 = 1 / 3 := by nlinarith [ha_sq]
    rw [this]; ring
  have hv1x : (Vᵀ 1 ⬝ᵥ x) ^ 2 = (x 0 - x 1) ^ 2 / 2 := by
    have hdot : Vᵀ 1 ⬝ᵥ x = b * (x 0 - x 1) := by
      simp [dotProduct, Fin.sum_univ_three, V]; ring
    rw [hdot, mul_pow]
    have : b ^ 2 = 1 / 2 := by nlinarith [hb_sq]
    rw [this]; ring
  rw [hv0x] at h0
  rw [hv1x] at h1
  have hsum_sq : (x 0 + x 1 + x 2) ^ 2 = 1 := by linarith
  have hcross : x 0 * x 1 + x 1 * x 2 + x 2 * x 0 = 0 := by
    have hid : (x 0 + x 1 + x 2) ^ 2 =
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 2 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 0) := by ring
    linarith
  have hx0 := hx.2 0
  have hx1 := hx.2 1
  have hx2 := hx.2 2
  have hp01 : 0 ≤ x 0 * x 1 := mul_nonneg hx0 hx1
  have hp12 : 0 ≤ x 1 * x 2 := mul_nonneg hx1 hx2
  have hp20 : 0 ≤ x 2 * x 0 := mul_nonneg hx2 hx0
  have h01 : x 0 * x 1 = 0 := by linarith
  have h12 : x 1 * x 2 = 0 := by linarith
  have h20 : x 2 * x 0 = 0 := by linarith
  have hx_sub : (x 0 - x 1) ^ 2 = 1 / 2 := by linarith
  rcases mul_eq_zero.mp h01 with h0z | h1z
  · rcases mul_eq_zero.mp h12 with h1z' | h2z
    · rw [h0z, h1z'] at hx_sub; norm_num at hx_sub
    · rw [h0z, h2z] at hx_sq; rw [h0z] at hx_sub
      have hx1_sq : x 1 ^ 2 = 1 := by linarith
      have hx1_sub : x 1 ^ 2 = 1 / 2 := by linarith [show (0 - x 1) ^ 2 = x 1 ^ 2 by ring]
      linarith
  · rcases mul_eq_zero.mp h20 with h2z | h0z
    · rw [h1z, h2z] at hx_sq; rw [h1z] at hx_sub
      have hx0_sq : x 0 ^ 2 = 1 := by linarith
      have hx0_sub : x 0 ^ 2 = 1 / 2 := by linarith [show (x 0 - 0) ^ 2 = x 0 ^ 2 by ring]
      linarith
    · rw [h0z, h1z] at hx_sub; norm_num at hx_sub

/-- Positive low-dimensional companion to `sqProjSphere_not_convex_three`: for `n = 2`, the
squared-projection set `sqProjSphere V` IS convex for every orthogonal `2 × 2` matrix `V`. -/
theorem sqProjSphere_convex_two {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V * Vᵀ = 1) :
    Convex ℝ (sqProjSphere V) := by
  let φ : ℝ → Fin 2 → ℝ := fun θ ↦ ![Real.cos θ, Real.sin θ]
  have hφ_mem : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), φ θ ∈ nonnegUnitSphere (Fin 2) := by
    intro θ hθ
    rw [mem_nonnegUnitSphere]
    refine ⟨?_, fun i ↦ by
      fin_cases i
      · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      · exact Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩⟩
    rw [lpNorm_two_eq_sqrt, Fin.sum_univ_two]
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hsum_one : ∀ b ∈ sqProjSphere V, b 0 + b 1 = 1 := by
    rintro b ⟨x, hx, hb⟩
    rw [mem_nonnegUnitSphere] at hx
    have h := lpNorm_transpose_mulVec hV x
    rw [hx.1] at h
    have hsq : lpNorm 2 (Vᵀ *ᵥ x) ^ 2 = 1 := by rw [h]; norm_num
    rw [lpNorm_two_sq, Fin.sum_univ_two] at hsq
    simp_rw [transpose_mulVec_apply] at hsq
    simpa [hb] using hsq
  have hmem_of_θ : ∀ {x : Fin 2 → ℝ}, x ∈ nonnegUnitSphere (Fin 2) →
      ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), φ θ = x := by
    intro x hx
    rw [mem_nonnegUnitSphere] at hx
    have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have := lpNorm_two_sq x
      rw [hx.1, one_pow] at this
      simpa [Fin.sum_univ_two] using this.symm
    have hx0_le : x 0 ≤ 1 := by nlinarith [hx.2 0, sq_nonneg (x 1)]
    refine ⟨Real.arccos (x 0), ⟨Real.arccos_nonneg _, ?_⟩, ?_⟩
    · rw [Real.arccos_le_pi_div_two]; exact hx.2 0
    · ext i; fin_cases i
      · simp [φ, Real.cos_arccos (by linarith [hx.2 0]) hx0_le]
      · change Real.sin (Real.arccos (x 0)) = x 1
        rw [Real.sin_arccos]
        have h1 : 1 - x 0 ^ 2 = x 1 ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (hx.2 1)]
  intro b1 hb1 b2 hb2 t1 t2 ht1 ht2 ht12
  rcases hb1 with ⟨x1, hx1, hb1_eq⟩
  rcases hb2 with ⟨x2, hx2, hb2_eq⟩
  obtain ⟨θ1, hθ1, hx1_eq⟩ := hmem_of_θ hx1
  obtain ⟨θ2, hθ2, hx2_eq⟩ := hmem_of_θ hx2
  let g : ℝ → ℝ := fun θ ↦ (Vᵀ 0 ⬝ᵥ φ θ) ^ 2
  have hg_cont : Continuous g := by
    refine Continuous.pow ?_ 2
    simp only [dotProduct, Fin.sum_univ_two, φ, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have htarget_between : t1 * b1 0 + t2 * b2 0 ∈ Set.uIcc (g θ1) (g θ2) := by
    have hg1 : g θ1 = b1 0 := by rw [hb1_eq 0, ← hx1_eq]
    have hg2 : g θ2 = b2 0 := by rw [hb2_eq 0, ← hx2_eq]
    rw [hg1, hg2, Set.mem_uIcc]
    rcases le_total (b1 0) (b2 0) with h | h
    · refine Or.inl ⟨?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left h ht2
        have : t1 * b1 0 + t2 * b1 0 = b1 0 := by rw [← add_mul, ht12, one_mul]
        linarith
      · have h1 := mul_le_mul_of_nonneg_left h ht1
        have : t1 * b2 0 + t2 * b2 0 = b2 0 := by rw [← add_mul, ht12, one_mul]
        linarith
    · refine Or.inr ⟨?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left h ht1
        have : t1 * b2 0 + t2 * b2 0 = b2 0 := by rw [← add_mul, ht12, one_mul]
        linarith
      · have h1 := mul_le_mul_of_nonneg_left h ht2
        have : t1 * b1 0 + t2 * b1 0 = b1 0 := by rw [← add_mul, ht12, one_mul]
        linarith
  have hIcc : Set.uIcc θ1 θ2 ⊆ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    Set.uIcc_subset_Icc hθ1 hθ2
  obtain ⟨θ, hθ_uIcc, hθ_eq⟩ := intermediate_value_uIcc hg_cont.continuousOn htarget_between
  refine ⟨φ θ, hφ_mem θ (hIcc hθ_uIcc), fun i ↦ ?_⟩
  have h1_sum := hsum_one b1 ⟨x1, hx1, hb1_eq⟩
  have h2_sum := hsum_one b2 ⟨x2, hx2, hb2_eq⟩
  have hφ_sum := hsum_one (fun j ↦ (Vᵀ j ⬝ᵥ φ θ) ^ 2) ⟨φ θ, hφ_mem θ (hIcc hθ_uIcc), fun _ ↦ rfl⟩
  fin_cases i
  · simpa [g] using hθ_eq.symm
  · change t1 * b1 1 + t2 * b2 1 = (Vᵀ 1 ⬝ᵥ φ θ) ^ 2
    have h0 : (Vᵀ 0 ⬝ᵥ φ θ) ^ 2 = t1 * b1 0 + t2 * b2 0 := hθ_eq
    have hsum_t : t1 * (b1 0 + b1 1) + t2 * (b2 0 + b2 1) = 1 := by
      rw [h1_sum, h2_sum, mul_one, mul_one, ht12]
    linarith

end

end Papers.arxiv_2502_09432
