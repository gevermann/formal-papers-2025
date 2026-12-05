module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_22633.Behrend
import Papers.arxiv_2503_22633.BorderSubrank
import Papers.arxiv_2503_22633.Minrank
import Papers.arxiv_2503_22633.PolytopeProps
import Papers.arxiv_2503_22633.Semistability

/-!
# Characterization of `M_{a,1,b}` and Matrix Multiplication Asymptotic Restriction

This module formalizes Proposition 4.4, Corollaries 4.5, and Example 4.3 from Section 4.3 of
`arXiv:2503.22633`:
- `proposition_mm_ab1_res_deg` (Prop 4.4): `closure (GL · M_{a,1,b}) = ℂ^a ⊗ ℂ^b ⊗ ℂ^{ab}` and
  `GL · M_{a,1,b}` equals the set of `SL`-semistable tensors;
- `corollary_mm_ab1_moment_polytope`: `Δ(M_{a,1,b}) = Δ(ℂ^a ⊗ ℂ^b ⊗ ℂ^{ab})`;
- `corollary_mm_ab1_point_inclusion` (Cor 4.5): equivalence of `M_{a,1,b} ≤ T`,
  `M_{a,1,b} ◁eq T`, `Δ(M_{a,1,b}) ⊆ Δ(T)`, and `(u_a, u_b, u_{ab}) ∈ Δ(T)`;
- `example_asymp_restrict_matmul` (Ex 4.3): `U_{m^2} ≲ M_m` for all `m`, while
  `Δ(U_{m^2}) ⊈ Δ(M_m)` for `m ≥ 2`.
-/

public section

namespace Papers.arxiv_2503_22633

open scoped Matrix ComplexOrder
open Filter Topology

/-! ### Orbit Characterization and Inclusion Criterion for `M_{a,1,b}` (Prop 4.4, Cor 4.5) -/

private theorem restrictsTo3_mm_ab1_univ {a b : ℕ} (S : Tensor3 (a * 1) (1 * b) (b * a)) :
    RestrictsTo3 (matmulTensor3 a 1 b) S := by
  let C : Matrix (Fin (b * a)) (Fin (b * a)) ℂ := Matrix.of fun k k' =>
    let q := finProdFinEquiv.symm k'
    S (finProdFinEquiv (q.2, ⟨0, by decide⟩)) (finProdFinEquiv (⟨0, by decide⟩, q.1)) k
  refine ⟨1, 1, C, ?_⟩
  ext i j k
  simp only [map3_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i _ (fun h => absurd (Finset.mem_univ _) h)]
  · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single j _ (fun h => absurd (Finset.mem_univ _) h)]
    · simp only [↓reduceIte, one_mul]
      let qi : Fin a × Fin 1 := finProdFinEquiv.symm i
      let qj : Fin 1 × Fin b := finProdFinEquiv.symm j
      let k₀ : Fin (b * a) := finProdFinEquiv (qj.2, qi.1)
      rw [Finset.sum_eq_single k₀]
      · have hq1 : qi.2 = ⟨0, by decide⟩ := Fin.ext (by omega)
        have hq2 : qj.1 = ⟨0, by decide⟩ := Fin.ext (by omega)
        have hmm : matmulTensor3 a 1 b i j k₀ = 1 := by
          simp only [matmulTensor3_apply, k₀, Equiv.symm_apply_apply]
          change (if qi.2 = qj.1 ∧ qj.2 = qj.2 ∧ qi.1 = qi.1 then 1 else 0) = 1
          simp [hq1, hq2]
        rw [hmm, mul_one]
        simp only [C, Matrix.of_apply, k₀, Equiv.symm_apply_apply]
        have hi_eq : finProdFinEquiv (qi.1, ⟨0, by decide⟩) = i := by
          rw [← hq1]; exact Equiv.apply_symm_apply finProdFinEquiv i
        have hj_eq : finProdFinEquiv (⟨0, by decide⟩, qj.2) = j := by
          rw [← hq2]; exact Equiv.apply_symm_apply finProdFinEquiv j
        rw [hi_eq, hj_eq]
      · intro k' _ hk'
        have h0 : matmulTensor3 a 1 b i j k' = 0 := by
          simp only [matmulTensor3_apply]
          by_cases hc : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).1 ∧
              (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm k').1 ∧
              (finProdFinEquiv.symm k').2 = (finProdFinEquiv.symm i).1
          · exfalso
            apply hk'
            apply finProdFinEquiv.symm.injective
            rw [Equiv.symm_apply_apply finProdFinEquiv (qj.2, qi.1)]
            exact Prod.ext hc.2.1.symm hc.2.2
          · exact ite_eq_right_iff.mpr fun h => False.elim (hc h)
        rw [h0, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun _ _ => ?_
      simp [Ne.symm hj']
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    simp [Ne.symm hi']

private theorem isSLSemistable3_mm_ab1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsSLSemistable3 (matmulTensor3 a 1 b) := by
  let T := matmulTensor3 a 1 b
  have hnorm : normSq3 T = (a * b : ℝ) := by
    rw [normSq3_eq]
    unfold T
    simp_rw [matmulTensor3_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hterm : ∀ (i1 : Fin a) (i2 : Fin 1) (j1 : Fin 1) (j2 : Fin b)
        (k1 : Fin b) (k2 : Fin a),
        ‖if (finProdFinEquiv.symm (finProdFinEquiv (i1, i2))).2 =
              (finProdFinEquiv.symm (finProdFinEquiv (j1, j2))).1 ∧
            (finProdFinEquiv.symm (finProdFinEquiv (j1, j2))).2 =
              (finProdFinEquiv.symm (finProdFinEquiv (k1, k2))).1 ∧
            (finProdFinEquiv.symm (finProdFinEquiv (k1, k2))).2 =
              (finProdFinEquiv.symm (finProdFinEquiv (i1, i2))).1
         then (1 : ℂ) else 0‖ ^ 2 =
        if k1 = j2 ∧ k2 = i1 then (1 : ℝ) else 0 := fun i1 i2 j1 j2 k1 k2 => by
      simp only [Equiv.symm_apply_apply, Subsingleton.elim i2 j1, true_and]
      by_cases h1 : j2 = k1 <;> by_cases h2 : i1 = k2
      · subst h1; subst h2; simp
      · simp [h1, Ne.symm h2]
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, Ne.symm h1]
    have hinner : ∀ (i1 : Fin a) (j2 : Fin b),
        (∑ k1 : Fin b, ∑ k2 : Fin a, if k1 = j2 ∧ k2 = i1 then (1 : ℝ) else 0) = 1 :=
      fun i1 j2 => by
      rw [Finset.sum_eq_single j2]
      · rw [Finset.sum_eq_single i1]
        · simp
        · intro k2 _ hk2; simp [hk2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k1 _ hk1
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp [hk1]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hterm, hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hnorm_ne : (a * b : ℝ) ≠ 0 := by
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero ha0 hb0
  have hm1 :
      momentMarginal1 T =
        ((a * 1 : ℕ) : ℂ)⁻¹ • (1 : Matrix (Fin (a * 1)) (Fin (a * 1)) ℂ) := by
    ext i i'
    simp only [momentMarginal1_eq, hnorm, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, flattening1_apply, Fintype.sum_prod_type, Complex.real_smul,
      Matrix.one_apply, smul_eq_mul]
    let qi := finProdFinEquiv.symm i
    let qi' := finProdFinEquiv.symm i'
    have hsum :
        (∑ x : Fin (1 * b), ∑ y : Fin (b * a), star (T i x y) * T i' x y) =
          if i = i' then (b : ℂ) else 0 := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hsub1 : (∑ x1 : Fin 1, ∑ x2 : Fin b, ∑ y1 : Fin b, ∑ y2 : Fin a,
          star (T i (finProdFinEquiv (x1, x2)) (finProdFinEquiv (y1, y2))) *
            T i' (finProdFinEquiv (x1, x2)) (finProdFinEquiv (y1, y2))) =
          ∑ x2 : Fin b, ∑ y1 : Fin b, ∑ y2 : Fin a,
            (if x2 = y1 ∧ y2 = qi.1 then (1 : ℂ) else 0) *
              (if x2 = y1 ∧ y2 = qi'.1 then (1 : ℂ) else 0) := by
        rw [Finset.sum_eq_single ⟨0, zero_lt_one⟩]
        · refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y1 _ =>
            Finset.sum_congr rfl fun y2 _ => ?_
          simp only [T, matmulTensor3_apply, Equiv.symm_apply_apply]
          have hqi2 : qi.2 = ⟨0, zero_lt_one⟩ := Fin.ext (by omega)
          have hqi2' : qi'.2 = ⟨0, zero_lt_one⟩ := Fin.ext (by omega)
          have hqi1 : (finProdFinEquiv.symm i).1 = qi.1 := rfl
          have hqi1' : (finProdFinEquiv.symm i').1 = qi'.1 := rfl
          change star (if (finProdFinEquiv.symm i).2 = (⟨0, zero_lt_one⟩ : Fin 1) ∧
              x2 = y1 ∧ y2 = (finProdFinEquiv.symm i).1 then (1 : ℂ) else 0) *
            (if (finProdFinEquiv.symm i').2 = (⟨0, zero_lt_one⟩ : Fin 1) ∧
              x2 = y1 ∧ y2 = (finProdFinEquiv.symm i').1 then (1 : ℂ) else 0) = _
          rw [show (finProdFinEquiv.symm i).2 = ⟨0, zero_lt_one⟩ from hqi2,
            show (finProdFinEquiv.symm i').2 = ⟨0, zero_lt_one⟩ from hqi2', hqi1, hqi1']
          by_cases h1 : x2 = y1 ∧ y2 = qi.1 <;> by_cases h2 : x2 = y1 ∧ y2 = qi'.1 <;>
            simp [h1, h2]
        · intro x1 _ hx1; exact False.elim (hx1 (Fin.ext (by omega)))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsub1]
      by_cases hii' : i = i'
      · have hqi_eq : qi' = qi := by simp [qi, qi', hii']
        simp only [hii', ↓reduceIte, hqi_eq]
        have heach : ∀ x2 : Fin b, (∑ y1 : Fin b, ∑ y2 : Fin a,
            (if x2 = y1 ∧ y2 = qi.1 then (1 : ℂ) else 0) *
              (if x2 = y1 ∧ y2 = qi.1 then (1 : ℂ) else 0)) = 1 := fun x2 => by
          rw [Finset.sum_eq_single x2]
          · rw [Finset.sum_eq_single qi.1]
            · simp
            · intro y2 _ hy2; simp [hy2]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro y1 _ hy1
            refine Finset.sum_eq_zero fun _ _ => ?_
            simp [hy1.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [heach]
        simp
      · simp only [ite_eq_right_iff.mpr fun h => False.elim (hii' h)]
        have hqne : qi.1 ≠ qi'.1 := fun h => hii' <| by
          apply finProdFinEquiv.symm.injective
          exact Prod.ext h (Fin.ext (by omega))
        refine Finset.sum_eq_zero fun x2 _ => Finset.sum_eq_zero fun y1 _ =>
          Finset.sum_eq_zero fun y2 _ => ?_
        by_cases h : y2 = qi.1
        · subst h; simp [hqne]
        · simp [h]
    rw [hsum]
    by_cases hii' : i = i'
    · subst hii'
      simp only [↓reduceIte, mul_one]
      have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [ha0, hb0]
    · simp [hii']
  have hm2 :
      momentMarginal2 T =
        ((1 * b : ℕ) : ℂ)⁻¹ • (1 : Matrix (Fin (1 * b)) (Fin (1 * b)) ℂ) := by
    ext j j'
    simp only [momentMarginal2_eq, hnorm, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, flattening2_apply, Fintype.sum_prod_type, Complex.real_smul,
      Matrix.one_apply, smul_eq_mul]
    let qj := finProdFinEquiv.symm j
    let qj' := finProdFinEquiv.symm j'
    have hsum :
        (∑ x : Fin (a * 1), ∑ y : Fin (b * a), star (T x j y) * T x j' y) =
          if j = j' then (a : ℂ) else 0 := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hsub1 : (∑ x1 : Fin a, ∑ x2 : Fin 1, ∑ y1 : Fin b, ∑ y2 : Fin a,
          star (T (finProdFinEquiv (x1, x2)) j (finProdFinEquiv (y1, y2))) *
            T (finProdFinEquiv (x1, x2)) j' (finProdFinEquiv (y1, y2))) =
          ∑ x1 : Fin a, ∑ y1 : Fin b, ∑ y2 : Fin a,
            (if qj.2 = y1 ∧ y2 = x1 then (1 : ℂ) else 0) *
              (if qj'.2 = y1 ∧ y2 = x1 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_eq_single ⟨0, zero_lt_one⟩]
        · refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
          simp only [T, matmulTensor3_apply, Equiv.symm_apply_apply]
          have hqj1 : qj.1 = ⟨0, zero_lt_one⟩ := Fin.ext (by omega)
          have hqj1' : qj'.1 = ⟨0, zero_lt_one⟩ := Fin.ext (by omega)
          have hqj2 : (finProdFinEquiv.symm j).2 = qj.2 := rfl
          have hqj2' : (finProdFinEquiv.symm j').2 = qj'.2 := rfl
          change star (if (⟨0, zero_lt_one⟩ : Fin 1) = (finProdFinEquiv.symm j).1 ∧
              (finProdFinEquiv.symm j).2 = y1 ∧ y2 = x1 then (1 : ℂ) else 0) *
            (if (⟨0, zero_lt_one⟩ : Fin 1) = (finProdFinEquiv.symm j').1 ∧
              (finProdFinEquiv.symm j').2 = y1 ∧ y2 = x1 then (1 : ℂ) else 0) = _
          rw [show (finProdFinEquiv.symm j).1 = ⟨0, zero_lt_one⟩ from hqj1,
            show (finProdFinEquiv.symm j').1 = ⟨0, zero_lt_one⟩ from hqj1', hqj2, hqj2']
          by_cases h1 : qj.2 = y1 ∧ y2 = x1 <;> by_cases h2 : qj'.2 = y1 ∧ y2 = x1 <;>
            simp [h1, h2]
        · intro x2 _ hx2; exact False.elim (hx2 (Fin.ext (by omega)))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsub1]
      by_cases hjj' : j = j'
      · have hqj_eq : qj' = qj := by simp [qj, qj', hjj']
        simp only [hjj', ↓reduceIte, hqj_eq]
        have heach : ∀ x1 : Fin a, (∑ y1 : Fin b, ∑ y2 : Fin a,
            (if qj.2 = y1 ∧ y2 = x1 then (1 : ℂ) else 0) *
              (if qj.2 = y1 ∧ y2 = x1 then (1 : ℂ) else 0)) = 1 := fun x1 => by
          rw [Finset.sum_eq_single qj.2]
          · rw [Finset.sum_eq_single x1]
            · simp
            · intro y2 _ hy2; simp [hy2]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro y1 _ hy1
            refine Finset.sum_eq_zero fun _ _ => ?_
            simp [hy1.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [heach]
        simp
      · simp only [ite_eq_right_iff.mpr fun h => False.elim (hjj' h)]
        have hqne : qj.2 ≠ qj'.2 := fun h => hjj' <| by
          apply finProdFinEquiv.symm.injective
          exact Prod.ext (Fin.ext (by omega)) h
        refine Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun y1 _ =>
          Finset.sum_eq_zero fun y2 _ => ?_
        by_cases h : y1 = qj.2
        · subst h; simp [hqne.symm]
        · simp [Ne.symm h]
    rw [hsum]
    by_cases hjj' : j = j'
    · subst hjj'
      simp only [↓reduceIte, mul_one]
      have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [ha0, hb0]
    · simp [hjj']
  have hm3 :
      momentMarginal3 T =
        ((b * a : ℕ) : ℂ)⁻¹ • (1 : Matrix (Fin (b * a)) (Fin (b * a)) ℂ) := by
    ext k k'
    simp only [momentMarginal3_eq, hnorm, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, flattening3_apply, Fintype.sum_prod_type, Complex.real_smul,
      Matrix.one_apply, smul_eq_mul]
    let qk := finProdFinEquiv.symm k
    let qk' := finProdFinEquiv.symm k'
    have hsum :
        (∑ x : Fin (a * 1), ∑ y : Fin (1 * b), star (T x y k) * T x y k') =
          if k = k' then (1 : ℂ) else 0 := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hsub1 : (∑ x1 : Fin a, ∑ x2 : Fin 1, ∑ y1 : Fin 1, ∑ y2 : Fin b,
          star (T (finProdFinEquiv (x1, x2)) (finProdFinEquiv (y1, y2)) k) *
            T (finProdFinEquiv (x1, x2)) (finProdFinEquiv (y1, y2)) k') =
          ∑ x1 : Fin a, ∑ y2 : Fin b,
            (if y2 = qk.1 ∧ qk.2 = x1 then (1 : ℂ) else 0) *
              (if y2 = qk'.1 ∧ qk'.2 = x1 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_eq_single ⟨0, zero_lt_one⟩]
        · rw [Finset.sum_eq_single ⟨0, zero_lt_one⟩]
          · refine Finset.sum_congr rfl fun y2 _ => ?_
            simp only [T, matmulTensor3_apply, Equiv.symm_apply_apply]
            have hqk1 : (finProdFinEquiv.symm k).1 = qk.1 := rfl
            have hqk2 : (finProdFinEquiv.symm k).2 = qk.2 := rfl
            have hqk1' : (finProdFinEquiv.symm k').1 = qk'.1 := rfl
            have hqk2' : (finProdFinEquiv.symm k').2 = qk'.2 := rfl
            rw [hqk1, hqk2, hqk1', hqk2']
            by_cases h1 : y2 = qk.1 ∧ qk.2 = x1 <;>
              by_cases h2 : y2 = qk'.1 ∧ qk'.2 = x1 <;> simp [h1, h2]
          · intro y1 _ hy1; exact False.elim (hy1 (Fin.ext (by omega)))
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x2 _ hx2
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          exact False.elim (hx2 (Fin.ext (by omega)))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsub1]
      by_cases hkk' : k = k'
      · have hqk_eq : qk' = qk := by simp [qk, qk', hkk']
        simp only [hkk', ↓reduceIte, hqk_eq]
        rw [Finset.sum_eq_single qk.2]
        · rw [Finset.sum_eq_single qk.1]
          · simp
          · intro y2 _ hy2; simp [hy2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x1 _ hx1
          refine Finset.sum_eq_zero fun _ _ => ?_
          simp [hx1.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [ite_eq_right_iff.mpr fun h => False.elim (hkk' h)]
        have hqne : qk.1 ≠ qk'.1 ∨ qk.2 ≠ qk'.2 := by
          by_contra h
          push Not at h
          apply hkk'
          apply finProdFinEquiv.symm.injective
          exact Prod.ext h.1 h.2
        refine Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun y2 _ => ?_
        rcases hqne with h1 | h2
        · by_cases hy : y2 = qk.1
          · subst hy; simp [h1]
          · simp [hy]
        · by_cases hx : qk.2 = x1
          · subst hx; simp [h2.symm]
          · simp [hx]
    rw [hsum]
    by_cases hkk' : k = k'
    · subst hkk'
      simp only [↓reduceIte, mul_one]
      push_cast; ring
    · simp [hkk']
  have hT_ne : T ≠ 0 := by
    intro h0
    have hn0 : normSq3 T = 0 := by rw [h0, normSq3_eq_zero_iff]
    rw [hnorm] at hn0
    exact hnorm_ne hn0
  exact (theorem_uniform_marginals T).mpr
    ⟨T, subset_closure (self_mem_glOrbit3 T), hT_ne,
      (hasUniformMarginals3_iff_specMoment3 T).mp ⟨hm1, hm2, hm3⟩⟩

/-- Orbit density and semistable characterization for `M_{a,1,b}` (Proposition 4.4 of
`arXiv:2503.22633`): `closure (GL · M_{a,1,b}) = ℂ^a ⊗ ℂ^b ⊗ ℂ^{ab}`, and `GL · M_{a,1,b}` equals
the set of `SL`-semistable tensors. -/
theorem proposition_mm_ab1_res_deg {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    closure (glOrbit3 (matmulTensor3 a 1 b)) = Set.univ ∧
    glOrbit3 (matmulTensor3 a 1 b) =
      {S : Tensor3 (a * 1) (1 * b) (b * a) | IsSLSemistable3 S} := by
  have hdense : closure (glOrbit3 (matmulTensor3 a 1 b)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun S => ?_
    exact restrictsTo3_subset_closure_glOrbit3 (restrictsTo3_mm_ab1_univ S)
  refine ⟨hdense, Set.Subset.antisymm ?_ ?_⟩
  · rintro S ⟨g, rfl⟩
    exact (isSLSemistable3_glAction3_iff g (matmulTensor3 a 1 b)).mpr
      (isSLSemistable3_mm_ab1 ha hb)
  · intro S hS
    have hconc := isConcise3_of_isSLSemistable3 hS
    have hrk : (flattening3 S).rank = b * a := hconc.2.2
    let C : Matrix (Fin (b * a)) (Fin (b * a)) ℂ := Matrix.of fun k k' =>
      let q := finProdFinEquiv.symm k'
      S (finProdFinEquiv (q.2, ⟨0, by decide⟩)) (finProdFinEquiv (⟨0, by decide⟩, q.1)) k
    have hmap : map3 (1 : Matrix (Fin (a * 1)) (Fin (a * 1)) ℂ)
        (1 : Matrix (Fin (1 * b)) (Fin (1 * b)) ℂ) C (matmulTensor3 a 1 b) = S := by
      ext i j k
      simp only [map3_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i _ (fun h => absurd (Finset.mem_univ _) h)]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single j _ (fun h => absurd (Finset.mem_univ _) h)]
        · simp only [↓reduceIte, one_mul]
          let qi : Fin a × Fin 1 := finProdFinEquiv.symm i
          let qj : Fin 1 × Fin b := finProdFinEquiv.symm j
          let k₀ : Fin (b * a) := finProdFinEquiv (qj.2, qi.1)
          rw [Finset.sum_eq_single k₀]
          · have hq1 : qi.2 = ⟨0, by decide⟩ := Fin.ext (by omega)
            have hq2 : qj.1 = ⟨0, by decide⟩ := Fin.ext (by omega)
            have hmm : matmulTensor3 a 1 b i j k₀ = 1 := by
              simp only [matmulTensor3_apply, k₀, Equiv.symm_apply_apply]
              change (if qi.2 = qj.1 ∧ qj.2 = qj.2 ∧ qi.1 = qi.1 then 1 else 0) = 1
              simp [hq1, hq2]
            rw [hmm, mul_one]
            simp only [C, Matrix.of_apply, k₀, Equiv.symm_apply_apply]
            have hi_eq : finProdFinEquiv (qi.1, ⟨0, by decide⟩) = i := by
              rw [← hq1]; exact Equiv.apply_symm_apply finProdFinEquiv i
            have hj_eq : finProdFinEquiv (⟨0, by decide⟩, qj.2) = j := by
              rw [← hq2]; exact Equiv.apply_symm_apply finProdFinEquiv j
            rw [hi_eq, hj_eq]
          · intro k' _ hk'
            have h0 : matmulTensor3 a 1 b i j k' = 0 := by
              simp only [matmulTensor3_apply]
              by_cases hc : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).1 ∧
                  (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm k').1 ∧
                  (finProdFinEquiv.symm k').2 = (finProdFinEquiv.symm i).1
              · exfalso
                apply hk'
                apply finProdFinEquiv.symm.injective
                rw [Equiv.symm_apply_apply finProdFinEquiv (qj.2, qi.1)]
                exact Prod.ext hc.2.1.symm hc.2.2
              · exact ite_eq_right_iff.mpr fun h => False.elim (hc h)
            rw [h0, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro j' _ hj'
          refine Finset.sum_eq_zero fun _ _ => ?_
          simp [Ne.symm hj']
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        simp [Ne.symm hi']
    have hflat : flattening3 S = flattening3 (matmulTensor3 a 1 b) * Cᵀ := by
      rw [← hmap]
      ext p k
      simp only [flattening3_apply, map3_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single p.1 _ (fun h => absurd (Finset.mem_univ _) h)]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single p.2 _ (fun h => absurd (Finset.mem_univ _) h)]
        · simp only [↓reduceIte, one_mul]
          refine Finset.sum_congr rfl fun k' _ => mul_comm _ _
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hj']
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        simp [Ne.symm hi']
    have hrk_C_le : Cᵀ.rank ≤ b * a := by
      simpa [Matrix.rank] using Matrix.rank_le_card_width Cᵀ
    have hrk_le_C : b * a ≤ Cᵀ.rank := by
      calc
        b * a = (flattening3 S).rank := hrk.symm
        _ = (flattening3 (matmulTensor3 a 1 b) * Cᵀ).rank := by rw [hflat]
        _ ≤ Cᵀ.rank := Matrix.rank_mul_le_right _ _
    have hrk_CT : Cᵀ.rank = b * a := le_antisymm hrk_C_le hrk_le_C
    have hinj : Function.Injective Cᵀ.mulVecLin := by
      rw [← LinearMap.ker_eq_bot]
      have hdim := LinearMap.finrank_range_add_finrank_ker Cᵀ.mulVecLin
      have hrg : Module.finrank ℂ (LinearMap.range Cᵀ.mulVecLin) = b * a := hrk_CT
      rw [hrg, Module.finrank_fin_fun] at hdim
      have hker0 : Module.finrank ℂ (LinearMap.ker Cᵀ.mulVecLin) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hker0
    have hCT_unit : IsUnit Cᵀ := (Matrix.mulVec_injective_iff_isUnit).mp (fun u v h => hinj h)
    have hCT_det : Cᵀ.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det Cᵀ).mp hCT_unit |>.ne_zero
    have hC_det : C.det ≠ 0 := by rwa [Matrix.det_transpose] at hCT_det
    exact ⟨(1, 1, Matrix.GeneralLinearGroup.mkOfDetNeZero C hC_det), hmap⟩

/-- Corollary (after Proposition 4.4): `Δ(M_{a,1,b}) = Δ(ℂ^a ⊗ ℂ^b ⊗ ℂ^{ab})` for `a, b ≥ 1`. -/
theorem corollary_mm_ab1_moment_polytope {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    momentPolytope3 (matmulTensor3 a 1 b) = kroneckerPolytope3 (a * 1) (1 * b) (b * a) := by
  simp only [momentPolytope3_eq, kroneckerPolytope3_eq, (proposition_mm_ab1_res_deg ha hb).1]

/-- Equivalence of restriction, degeneration, polytope inclusion, and uniform-point membership for
`M_{a,1,b}` (Corollary 4.5 of `arXiv:2503.22633`). -/
theorem corollary_mm_ab1_point_inclusion {a b a' b' c' : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a * 1 ≤ a') (hb' : 1 * b ≤ b') (hc' : b * a ≤ c')
    (T : Tensor3 a' b' c') :
    (RestrictsTo3 T (matmulTensor3 a 1 b) ↔ DegeneratesTo3 T (matmulTensor3 a 1 b)) ∧
    (DegeneratesTo3 T (matmulTensor3 a 1 b) ↔
      padPoint3 a' b' c' '' momentPolytope3 (matmulTensor3 a 1 b) ⊆ momentPolytope3 T) ∧
    (padPoint3 a' b' c' '' momentPolytope3 (matmulTensor3 a 1 b) ⊆ momentPolytope3 T ↔
      padPoint3 a' b' c' (uniformVec (a * 1), uniformVec (1 * b), uniformVec (b * a)) ∈
        momentPolytope3 T) := by
  have h12 : RestrictsTo3 T (matmulTensor3 a 1 b) → DegeneratesTo3 T (matmulTensor3 a 1 b) :=
    DegeneratesTo3.of_restrictsTo3
  have h23 : DegeneratesTo3 T (matmulTensor3 a 1 b) →
      padPoint3 a' b' c' '' momentPolytope3 (matmulTensor3 a 1 b) ⊆ momentPolytope3 T :=
    proposition_degeneration_monotone ha' hb' hc'
  have h34 : (padPoint3 a' b' c' '' momentPolytope3 (matmulTensor3 a 1 b) ⊆ momentPolytope3 T) →
      padPoint3 a' b' c' (uniformVec (a * 1), uniformVec (1 * b), uniformVec (b * a)) ∈
        momentPolytope3 T := by
    intro hsub
    refine hsub ⟨(uniformVec (a * 1), uniformVec (1 * b), uniformVec (b * a)), ?_, rfl⟩
    exact (theorem_uniform_marginals (matmulTensor3 a 1 b)).mp (isSLSemistable3_mm_ab1 ha hb)
  have h41 : padPoint3 a' b' c' (uniformVec (a * 1), uniformVec (1 * b), uniformVec (b * a)) ∈
      momentPolytope3 T → RestrictsTo3 T (matmulTensor3 a 1 b) := by
    intro hmem
    rcases (lemma_tensor_semistability ha' hb' hc' T).1.mp hmem with ⟨S, hS_ss, hTS⟩
    have hS_orb : S ∈ glOrbit3 (matmulTensor3 a 1 b) := by
      rw [(proposition_mm_ab1_res_deg ha hb).2]
      exact hS_ss
    rcases hS_orb with ⟨g, hg⟩
    have hSM : RestrictsTo3 S (matmulTensor3 a 1 b) := by
      refine ⟨g⁻¹.1.1, g⁻¹.2.1.1, g⁻¹.2.2.1, ?_⟩
      change glAction3 g⁻¹ S = matmulTensor3 a 1 b
      rw [← hg, ← glAction3_mul, inv_mul_cancel, glAction3_one]
    exact hTS.trans hSM
  exact ⟨⟨h12, fun h2 => h41 (h34 (h23 h2))⟩,
    ⟨h23, fun h3 => h12 (h41 (h34 h3))⟩,
    ⟨h34, fun h4 => h23 (h12 (h41 h4))⟩⟩

/-! ### Example 4.3: `U_{m^2} ≲ M_m` and Non-Monotonicity of `Δ` -/

private theorem root_unity_sum_eq {M : ℕ} (hM : 0 < M) (k : ℤ) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
    (∑ x : Fin M, ζ ^ (k * (x.1 : ℤ))) = if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  intro ζ
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζM : ζ ^ (M : ℤ) = 1 := by
    rw [← Complex.exp_int_mul]
    have harg : ((M : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) =
        2 * Real.pi * Complex.I := by
      push_cast; field_simp [hMc]
    rw [harg, Complex.exp_two_pi_mul_I]
  by_cases hd : (M : ℤ) ∣ k
  · rw [ite_eq_left_iff.mpr fun h => absurd hd h]
    rcases hd with ⟨q, rfl⟩
    have hterm : ∀ x : Fin M, ζ ^ ((M : ℤ) * q * (x.1 : ℤ)) = 1 := fun x => by
      rw [show (M : ℤ) * q * (x.1 : ℤ) = (M : ℤ) * (q * (x.1 : ℤ)) by ring, zpow_mul, hζM,
        one_zpow]
    simp [hterm]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hd]
    have hζk_ne : ζ ^ k ≠ 1 := by
      intro h1
      rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Complex.I_ne_zero, Real.pi_ne_zero]
      have hdiv : ((k : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        calc
          ((k : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I) =
              (k : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      have hkm : (k : ℂ) / (M : ℂ) = (n : ℂ) := mul_right_cancel₀ hpiI hdiv
      have hkc : (k : ℂ) = ((M : ℤ) * n : ℤ) := by
        push_cast
        exact (div_eq_iff hMc).mp hkm |>.trans (mul_comm _ _)
      have hki : k = (M : ℤ) * n := Int.cast_injective hkc
      exact hd ⟨n, hki⟩
    have hsum_rng : (∑ x : Fin M, ζ ^ (k * (x.1 : ℤ))) = ∑ x ∈ Finset.range M, (ζ ^ k) ^ x := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      simp [hx, ← zpow_natCast, ← zpow_mul]
    rw [hsum_rng]
    have hgeom : (∑ x ∈ Finset.range M, (ζ ^ k) ^ x) * (ζ ^ k - 1) = (ζ ^ k) ^ M - 1 :=
      geom_sum_mul (ζ ^ k) M
    have hpowM : (ζ ^ k) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hζM, one_zpow]
    rw [hpowM, sub_self, mul_eq_zero] at hgeom
    exact hgeom.resolve_right (sub_ne_zero.mpr hζk_ne)

private theorem restrictsTo3_matmulTensorSq_of_apFree {M : ℕ} (hM : 0 < M)
    (B : Finset ℕ) (hB_lt : ∀ x ∈ B, 2 * x < M)
    (hB_ap : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + b = 2 * c → a = b ∧ b = c) :
    RestrictsTo3 (matmulTensorSq M) (unitTensor3 (B.card ^ 2)) := by
  let valB : Fin B.card → ℕ := fun i => B.orderEmbOfFin rfl i
  have hvalB_mem : ∀ i : Fin B.card, valB i ∈ B := fun i => Finset.orderEmbOfFin_mem B rfl i
  have hvalB_inj : Function.Injective valB := (B.orderEmbOfFin rfl).injective
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  let matA : Matrix (Fin (B.card ^ 2)) (Fin (M * M)) ℂ := Matrix.of fun pq rs =>
    let qpq : Fin B.card × Fin B.card :=
      finProdFinEquiv.symm (Fin.cast (by ring : B.card ^ 2 = B.card * B.card) pq)
    let qrs := finProdFinEquiv.symm rs
    let u := valB qpq.1
    let v := valB qpq.2
    if qrs.2.1 = (qrs.1.1 + u) % M then ζ ^ ((v : ℤ) * (qrs.1.1 : ℤ)) else 0
  let matC : Matrix (Fin (B.card ^ 2)) (Fin (M * M)) ℂ := Matrix.of fun pq rs =>
    let qpq : Fin B.card × Fin B.card :=
      finProdFinEquiv.symm (Fin.cast (by ring : B.card ^ 2 = B.card * B.card) pq)
    let qrs := finProdFinEquiv.symm rs
    let u := valB qpq.1
    let v := valB qpq.2
    if qrs.1.1 = (qrs.2.1 + 2 * u) % M then
      ((M : ℂ)⁻¹) * ζ ^ (-((2 * (v : ℤ)) * (qrs.2.1 : ℤ) + (v : ℤ) * (u : ℤ)))
    else 0
  refine ⟨matA, matA, matC, ?_⟩
  ext pq₁ pq₂ pq₃
  simp only [map3_apply, unitTensor3_apply, matA, matC, Matrix.of_apply, matmulTensorSq_eq,
    matmulTensor3_apply]
  have hcast : ∀ i j : Fin (B.card ^ 2),
      finProdFinEquiv.symm (Fin.cast (by ring : B.card ^ 2 = B.card * B.card) i) =
      finProdFinEquiv.symm (Fin.cast (by ring : B.card ^ 2 = B.card * B.card) j) ↔ i = j := by
    intro i j
    constructor
    · intro h
      have h' : Fin.cast (by ring : B.card ^ 2 = B.card * B.card) i =
          Fin.cast (by ring : B.card ^ 2 = B.card * B.card) j :=
        finProdFinEquiv.symm.injective h
      exact Fin.ext (by simpa using congrArg Fin.val h')
    · intro h; subst h; rfl
  let q1 := finProdFinEquiv.symm (Fin.cast (by ring : B.card ^ 2 = B.card * B.card) pq₁)
  let q2 := finProdFinEquiv.symm (Fin.cast (by ring : B.card ^ 2 = B.card * B.card) pq₂)
  let q3 := finProdFinEquiv.symm (Fin.cast (by ring : B.card ^ 2 = B.card * B.card) pq₃)
  let u₁ := valB q1.1; let v₁ := valB q1.2
  let u₂ := valB q2.1; let v₂ := valB q2.2
  let u₃ := valB q3.1; let v₃ := valB q3.2
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Equiv.symm_apply_apply]
  have hred : ∀ x1 : Fin M,
      (∑ x2 : Fin M, ∑ y1 : Fin M, ∑ y2 : Fin M, ∑ z1 : Fin M, ∑ z2 : Fin M,
        (if x2.1 = (x1.1 + u₁) % M then ζ ^ ((v₁ : ℤ) * (x1.1 : ℤ)) else 0) *
          (if y2.1 = (y1.1 + u₂) % M then ζ ^ ((v₂ : ℤ) * (y1.1 : ℤ)) else 0) *
          (if z1.1 = (z2.1 + 2 * u₃) % M then
            ((M : ℂ)⁻¹) * ζ ^ (-((2 * (v₃ : ℤ)) * (z2.1 : ℤ) + (v₃ : ℤ) * (u₃ : ℤ))) else 0) *
          (if x2 = y1 ∧ y2 = z1 ∧ z2 = x1 then (1 : ℂ) else 0)) =
      if ((x1.1 + u₁) % M + u₂) % M = (x1.1 + 2 * u₃) % M then
        ((M : ℂ)⁻¹) *
          (ζ ^ ((v₁ : ℤ) * (x1.1 : ℤ)) * ζ ^ ((v₂ : ℤ) * (((x1.1 + u₁) % M : ℕ) : ℤ)) *
            ζ ^ (-((2 * (v₃ : ℤ)) * (x1.1 : ℤ) + (v₃ : ℤ) * (u₃ : ℤ))))
      else 0 := fun x1 => by
    let x2₀ : Fin M := ⟨(x1.1 + u₁) % M, Nat.mod_lt _ hM⟩
    let z1₀ : Fin M := ⟨(x2₀.1 + u₂) % M, Nat.mod_lt _ hM⟩
    rw [Finset.sum_eq_single x2₀]
    · rw [Finset.sum_eq_single x2₀]
      · rw [Finset.sum_eq_single z1₀]
        · rw [Finset.sum_eq_single z1₀]
          · rw [Finset.sum_eq_single x1]
            · simp only [x2₀, z1₀, ↓reduceIte, and_self]
              split_ifs <;> ring
            · intro z2 _ hz2; simp [hz2]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro z1 _ hz1
            refine Finset.sum_eq_zero fun _ _ => ?_
            simp [hz1.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y2 _ hy2
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          have hne : y2.1 ≠ (x2₀.1 + u₂) % M := fun hc => hy2 (Fin.ext hc)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro y1 _ hy1
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => ?_
        simp [hy1.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x2 _ hx2
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      have hne : x2.1 ≠ (x1.1 + u₁) % M := fun hc => hx2 (Fin.ext hc)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsum_eq :
      (∑ x1 : Fin M, ∑ x2 : Fin M, ∑ y1 : Fin M, ∑ y2 : Fin M, ∑ z1 : Fin M, ∑ z2 : Fin M,
        (if x2.1 = (x1.1 + u₁) % M then ζ ^ ((v₁ : ℤ) * (x1.1 : ℤ)) else 0) *
          (if y2.1 = (y1.1 + u₂) % M then ζ ^ ((v₂ : ℤ) * (y1.1 : ℤ)) else 0) *
          (if z1.1 = (z2.1 + 2 * u₃) % M then
            ((M : ℂ)⁻¹) * ζ ^ (-((2 * (v₃ : ℤ)) * (z2.1 : ℤ) + (v₃ : ℤ) * (u₃ : ℤ))) else 0) *
          (if x2 = y1 ∧ y2 = z1 ∧ z2 = x1 then (1 : ℂ) else 0)) =
      ∑ x1 : Fin M,
        if ((x1.1 + u₁) % M + u₂) % M = (x1.1 + 2 * u₃) % M then
          ((M : ℂ)⁻¹) *
            (ζ ^ ((v₁ : ℤ) * (x1.1 : ℤ)) * ζ ^ ((v₂ : ℤ) * (((x1.1 + u₁) % M : ℕ) : ℤ)) *
              ζ ^ (-((2 * (v₃ : ℤ)) * (x1.1 : ℤ) + (v₃ : ℤ) * (u₃ : ℤ))))
        else 0 :=
    Finset.sum_congr rfl fun x1 _ => hred x1
  rw [hsum_eq]
  have hmod_u : ∀ x1 : Fin M,
      (((x1.1 + u₁) % M + u₂) % M = (x1.1 + 2 * u₃) % M) ↔ u₁ = u₂ ∧ u₂ = u₃ := fun x1 => by
    have hadd : ((x1.1 + u₁) % M + u₂) % M = (x1.1 + u₁ + u₂) % M := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    rw [hadd]
    constructor
    · intro heq
      have hdiv : (M : ℤ) ∣ ((u₁ : ℤ) + (u₂ : ℤ) - 2 * (u₃ : ℤ)) := by
        have hcong : ((x1.1 + u₁ + u₂ : ℕ) : ℤ) % (M : ℤ) =
            ((x1.1 + 2 * u₃ : ℕ) : ℤ) % (M : ℤ) := by exact_mod_cast heq
        have hdvd : (M : ℤ) ∣ (((x1.1 + u₁ + u₂ : ℕ) : ℤ) - ((x1.1 + 2 * u₃ : ℕ) : ℤ)) :=
          Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hcong, sub_self, Int.zero_emod])
        have heq_sub : ((x1.1 + u₁ + u₂ : ℕ) : ℤ) - ((x1.1 + 2 * u₃ : ℕ) : ℤ) =
            (u₁ : ℤ) + (u₂ : ℤ) - 2 * (u₃ : ℤ) := by
          push_cast; ring
        rwa [← heq_sub]
      have hlt1 : 2 * u₁ < M := hB_lt u₁ (hvalB_mem q1.1)
      have hlt2 : 2 * u₂ < M := hB_lt u₂ (hvalB_mem q2.1)
      have hlt3 : 2 * u₃ < M := hB_lt u₃ (hvalB_mem q3.1)
      have hzero : (u₁ : ℤ) + (u₂ : ℤ) - 2 * (u₃ : ℤ) = 0 := by
        rcases hdiv with ⟨q, hq⟩
        have hq0 : q = 0 := by nlinarith
        subst hq0; simp only [mul_zero] at hq; exact hq
      have hnat : u₁ + u₂ = 2 * u₃ := by omega
      exact hB_ap u₁ (hvalB_mem q1.1) u₂ (hvalB_mem q2.1) u₃ (hvalB_mem q3.1) hnat
    · rintro ⟨hu12, hu23⟩
      rw [hu12, hu23, two_mul, ← add_assoc]
  have hζM : ζ ^ (M : ℤ) = 1 := by
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Complex.exp_int_mul]
    have harg : ((M : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) =
        2 * Real.pi * Complex.I := by
      push_cast; field_simp [hMc]
    rw [harg, Complex.exp_two_pi_mul_I]
  by_cases hpq : pq₁ = pq₂ ∧ pq₂ = pq₃
  · rcases hpq with ⟨hp12, hp23⟩
    have hq12 : q1 = q2 := by simp only [q1, q2, hp12]
    have hq23 : q2 = q3 := by simp only [q2, q3, hp23]
    have hu12 : u₁ = u₂ := congrArg (fun p => valB p.1) hq12
    have hu23 : u₂ = u₃ := congrArg (fun p => valB p.1) hq23
    have hv12 : v₁ = v₂ := congrArg (fun p => valB p.2) hq12
    have hv23 : v₂ = v₃ := congrArg (fun p => valB p.2) hq23
    rw [ite_eq_left_iff.mpr fun h => absurd ⟨hp12, hp23⟩ h]
    have hsum_one : ∀ x1 : Fin M,
        (if ((x1.1 + u₁) % M + u₂) % M = (x1.1 + 2 * u₃) % M then
          ((M : ℂ)⁻¹) *
            (ζ ^ ((v₁ : ℤ) * (x1.1 : ℤ)) * ζ ^ ((v₂ : ℤ) * (((x1.1 + u₁) % M : ℕ) : ℤ)) *
              ζ ^ (-((2 * (v₃ : ℤ)) * (x1.1 : ℤ) + (v₃ : ℤ) * (u₃ : ℤ))))
        else 0) = (M : ℂ)⁻¹ := fun x1 => by
      rw [ite_eq_left_iff.mpr fun h => absurd ((hmod_u x1).mpr ⟨hu12, hu23⟩) h]
      rw [hu12, hu23, hv12, hv23, ← zpow_add₀ (Complex.exp_ne_zero _),
        ← zpow_add₀ (Complex.exp_ne_zero _)]
      have hexp_eq : (v₃ : ℤ) * (x1.1 : ℤ) + (v₃ : ℤ) * (((x1.1 + u₃) % M : ℕ) : ℤ) +
          -((2 * (v₃ : ℤ)) * (x1.1 : ℤ) + (v₃ : ℤ) * (u₃ : ℤ)) =
          (M : ℤ) * (-((v₃ : ℤ) * (((x1.1 + u₃) / M : ℕ) : ℤ))) := by
        have hdv := Nat.div_add_mod (x1.1 + u₃) M
        have hdvz : (((x1.1 + u₃) % M : ℕ) : ℤ) =
            (x1.1 : ℤ) + (u₃ : ℤ) - (M : ℤ) * (((x1.1 + u₃) / M : ℕ) : ℤ) := by omega
        rw [hdvz]
        ring
      rw [hexp_eq, zpow_mul, hζM, one_zpow, mul_one]
    simp only [hsum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_inv_cancel₀ hMc
  · rw [ite_eq_right_iff.mpr fun h => absurd h hpq]
    by_cases hu : u₁ = u₂ ∧ u₂ = u₃
    · rcases hu with ⟨hu12, hu23⟩
      have hq1_eq2 : q1.1 = q2.1 := hvalB_inj hu12
      have hq2_eq3 : q2.1 = q3.1 := hvalB_inj hu23
      have hv_not : ¬ (v₁ = v₂ ∧ v₂ = v₃) := by
        intro ⟨hv12, hv23⟩
        apply hpq
        have hq12 : q1 = q2 := Prod.ext hq1_eq2 (hvalB_inj hv12)
        have hq23 : q2 = q3 := Prod.ext hq2_eq3 (hvalB_inj hv23)
        exact ⟨(hcast pq₁ pq₂).mp hq12, (hcast pq₂ pq₃).mp hq23⟩
      have hcond_true : ∀ x1 : Fin M,
          ((x1.1 + u₁) % M + u₂) % M = (x1.1 + 2 * u₃) % M := fun x1 =>
        (hmod_u x1).mpr ⟨hu12, hu23⟩
      have hrew : ∀ x1 : Fin M,
          (if ((x1.1 + u₁) % M + u₂) % M = (x1.1 + 2 * u₃) % M then
            ((M : ℂ)⁻¹) *
              (ζ ^ ((v₁ : ℤ) * (x1.1 : ℤ)) * ζ ^ ((v₂ : ℤ) * (((x1.1 + u₁) % M : ℕ) : ℤ)) *
                ζ ^ (-((2 * (v₃ : ℤ)) * (x1.1 : ℤ) + (v₃ : ℤ) * (u₃ : ℤ))))
          else 0) =
          ((M : ℂ)⁻¹ * ζ ^ ((v₂ : ℤ) * (u₁ : ℤ) - (v₃ : ℤ) * (u₃ : ℤ))) *
            ζ ^ (((v₁ : ℤ) + (v₂ : ℤ) - 2 * (v₃ : ℤ)) * (x1.1 : ℤ)) := fun x1 => by
        rw [ite_eq_left_iff.mpr fun h => absurd (hcond_true x1) h]
        have hdv := Nat.div_add_mod (x1.1 + u₁) M
        have hdvz : (((x1.1 + u₁) % M : ℕ) : ℤ) =
            (x1.1 : ℤ) + (u₁ : ℤ) - (M : ℤ) * (((x1.1 + u₁) / M : ℕ) : ℤ) := by omega
        have hmodp : ζ ^ ((v₂ : ℤ) * (((x1.1 + u₁) % M : ℕ) : ℤ)) =
            ζ ^ ((v₂ : ℤ) * ((x1.1 : ℤ) + (u₁ : ℤ))) := by
          rw [hdvz, show (v₂ : ℤ) * ((x1.1 : ℤ) + (u₁ : ℤ) -
              (M : ℤ) * (((x1.1 + u₁) / M : ℕ) : ℤ)) =
              (v₂ : ℤ) * ((x1.1 : ℤ) + (u₁ : ℤ)) +
              (M : ℤ) * (-((v₂ : ℤ) * (((x1.1 + u₁) / M : ℕ) : ℤ))) by ring,
            zpow_add₀ (Complex.exp_ne_zero _), zpow_mul ζ (M : ℤ), hζM, one_zpow, mul_one]
        rw [hmodp, mul_assoc ((M : ℂ)⁻¹), ← zpow_add₀ (Complex.exp_ne_zero _),
          ← zpow_add₀ (Complex.exp_ne_zero _), ← zpow_add₀ (Complex.exp_ne_zero _)]
        congr 2
        ring
      simp_rw [hrew, ← Finset.mul_sum]
      rw [root_unity_sum_eq hM ((v₁ : ℤ) + (v₂ : ℤ) - 2 * (v₃ : ℤ))]
      have hndiv : ¬ ((M : ℤ) ∣ ((v₁ : ℤ) + (v₂ : ℤ) - 2 * (v₃ : ℤ))) := by
        intro hdiv
        have hlt1 : 2 * v₁ < M := hB_lt v₁ (hvalB_mem q1.2)
        have hlt2 : 2 * v₂ < M := hB_lt v₂ (hvalB_mem q2.2)
        have hlt3 : 2 * v₃ < M := hB_lt v₃ (hvalB_mem q3.2)
        have hzero : (v₁ : ℤ) + (v₂ : ℤ) - 2 * (v₃ : ℤ) = 0 := by
          rcases hdiv with ⟨q, hq⟩
          have hq0 : q = 0 := by nlinarith
          subst hq0; simp only [mul_zero] at hq; exact hq
        exact hv_not (hB_ap v₁ (hvalB_mem q1.2) v₂ (hvalB_mem q2.2) v₃ (hvalB_mem q3.2)
          (by omega))
      rw [ite_eq_right_iff.mpr fun h => absurd h hndiv, mul_zero]
    · refine Finset.sum_eq_zero fun x1 _ => ?_
      have hfalse : ¬ (((x1.1 + u₁) % M + u₂) % M = (x1.1 + 2 * u₃) % M) :=
        fun h => hu ((hmod_u x1).mp h)
      rw [ite_eq_right_iff.mpr fun h => absurd h hfalse]

/-- Example 4.3 (`arXiv:2503.22633`): `U_{m²} ≲ M_m` for every `m : ℕ`, whereas
`Δ(U_{m²}) ⊈ Δ(M_m)` for `m ≥ 2`. -/
theorem example_asymp_restrict_matmul (m : ℕ) :
    AsympLe3 (unitTensor3 (m * m)) (matmulTensorSq m) ∧
    (2 ≤ m → ¬ (momentPolytope3 (unitTensor3 (m * m)) ⊆
      momentPolytope3 (matmulTensorSq m))) := by
  refine ⟨?_, fun hm => theorem_matrix_multiplication_sq hm⟩
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨fun _ => 0, by simp, fun n => ?_⟩
    cases n with
    | zero => exact RestrictsTo3.refl _
    | succ n' =>
      refine ⟨0, 0, 0, ?_⟩
      ext i; exact Fin.elim0 (Fin.cast (by simp [zero_pow (Nat.succ_ne_zero n')]) i)
  · by_cases hm1 : m = 1
    · subst hm1
      refine ⟨fun _ => 0, by simp, fun n => ?_⟩
      have hbase : matmulTensorSq 1 = unitTensor3 (1 * 1) := by
        ext i j k
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        have hk : k = 0 := Fin.ext (by omega)
        subst hi; subst hj; subst hk
        have hfin : (finProdFinEquiv.symm (0 : Fin (1 * 1))).2 =
            (finProdFinEquiv.symm (0 : Fin (1 * 1))).1 := Subsingleton.elim _ _
        simp [matmulTensorSq_eq, matmulTensor3_apply, unitTensor3_apply, hfin]
      rw [add_zero, hbase]
      exact RestrictsTo3.refl _
    · have hm2 : 2 ≤ m := by omega
      let s : ℕ → ℕ := fun n => Nat.sqrt n + 1
      let t : ℕ → ℕ := fun n => s n + 1
      let d : ℕ → ℕ := fun n => n / s n + 4
      let N : ℕ → ℕ := fun n => t n * d n + d n + 1
      have hNn : ∀ n, n ≤ N n := fun n => by
        have hmod : n % s n < s n := Nat.mod_lt n (by dsimp only [s]; omega)
        have hdiv : s n * (n / s n) + n % s n = n := Nat.div_add_mod n (s n)
        have hmul : t n * d n = s n * (n / s n) + 4 * s n + (n / s n + 4) := by
          dsimp only [t, d]; ring
        have hN_eq : N n = s n * (n / s n) + 4 * s n + 2 * (n / s n) + 9 := by
          dsimp only [N, d]; rw [hmul]; ring
        omega
      let f : ℕ → ℕ := fun n => N n - n
      refine ⟨f, ?_, fun n => ?_⟩
      · have hf_le : ∀ n : ℕ, f n ≤ 6 * Nat.sqrt n + 13 := fun n => by
          have hs_lt : n < s n * s n := Nat.lt_succ_sqrt n
          have hdiv_lt : n / s n < s n := Nat.div_lt_of_lt_mul hs_lt
          have hdiv : s n * (n / s n) + n % s n = n := Nat.div_add_mod n (s n)
          have hmul : t n * d n = s n * (n / s n) + 4 * s n + (n / s n + 4) := by
            dsimp only [t, d]; ring
          have hN_eq : N n = s n * (n / s n) + 4 * s n + 2 * (n / s n) + 9 := by
            dsimp only [N, d]; rw [hmul]; ring
          have hs_def : s n = Nat.sqrt n + 1 := rfl
          dsimp only [f]
          omega
        have h_top : Tendsto (fun n : ℕ => (6 * (Nat.sqrt n : ℝ) + 13) / (n : ℝ)) atTop (𝓝 0) := by
          have hinv_sqrt : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ)⁻¹) atTop (𝓝 0) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
            refine ⟨K * K, fun n hn => ?_⟩
            have hKn : K ≤ Nat.sqrt n := Nat.le_sqrt.mpr hn
            have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (inv_pos.mpr hε) hK.le
            have hsqrt_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) :=
              lt_of_lt_of_le hKpos (by exact_mod_cast hKn)
            rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hsqrt_pos)]
            calc
              ((Nat.sqrt n : ℝ)⁻¹) ≤ (K : ℝ)⁻¹ := inv_anti₀ hKpos (by exact_mod_cast hKn)
              _ < ε := (inv_lt_comm₀ hε hKpos).mp hK
          have hle_dom : ∀ n : ℕ, 1 ≤ n →
              (6 * (Nat.sqrt n : ℝ) + 13) / (n : ℝ) ≤ 19 * (Nat.sqrt n : ℝ)⁻¹ := fun n hn1 => by
            have hs_ge1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
            have hs_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by
              exact_mod_cast (by omega : 0 < Nat.sqrt n)
            have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
              rw [sq]; exact_mod_cast Nat.sqrt_le n
            calc
              (6 * (Nat.sqrt n : ℝ) + 13) / (n : ℝ)
                  ≤ (19 * (Nat.sqrt n : ℝ)) / (n : ℝ) := by
                    gcongr
                    have : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hs_ge1
                    linarith
              _ ≤ (19 * (Nat.sqrt n : ℝ)) / ((Nat.sqrt n : ℝ) ^ 2) := by
                    gcongr
              _ = 19 * (Nat.sqrt n : ℝ)⁻¹ := by field_simp [hs_pos.ne']
          have h_rhs : Tendsto (fun n : ℕ => 19 * (Nat.sqrt n : ℝ)⁻¹) atTop (𝓝 0) := by
            simpa using hinv_sqrt.const_mul 19
          exact squeeze_zero' (Eventually.of_forall fun n => by positivity)
            (eventually_atTop.mpr ⟨1, hle_dom⟩) h_rhs
        refine squeeze_zero (fun n => by positivity) (fun n => ?_) h_top
        gcongr
        exact_mod_cast hf_le n
      · rw [show n + f n = N n from Nat.add_sub_of_le (hNn n)]
        let K := m ^ t n
        have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
        have hd4 : 4 ≤ d n := Nat.le_add_left 4 (n / s n)
        rcases exists_behrend_apFree (d n) K (by omega) hK1 with ⟨B, hB_lt, hB_ap, hB_card⟩
        have h2x_lt : ∀ x ∈ B, 2 * x < m ^ N n := fun x hx => by
          have hx1 := hB_lt x hx
          have h2K : 2 * K ≤ m ^ (t n + 1) := by
            calc
              2 * K ≤ m * K := Nat.mul_le_mul_right K hm2
              _ = m ^ (t n + 1) := (pow_succ' m (t n)).symm
          have hpow_d : (2 * K) ^ d n ≤ m ^ ((t n + 1) * d n) := by
            calc
              (2 * K) ^ d n ≤ (m ^ (t n + 1)) ^ d n := Nat.pow_le_pow_left h2K _
              _ = m ^ ((t n + 1) * d n) := by rw [← pow_mul]
          have hpowN : 2 * (2 * K) ^ d n ≤ m ^ N n := by
            calc
              2 * (2 * K) ^ d n ≤ m * m ^ ((t n + 1) * d n) := Nat.mul_le_mul hm2 hpow_d
              _ = m ^ ((t n + 1) * d n + 1) := by rw [pow_succ']
              _ = m ^ N n := by congr 1; dsimp only [N]; ring
          omega
        have hcard_ge : m ^ n ≤ B.card := by
          have ht2 : 2 ≤ t n := by dsimp only [t, s]; omega
          have hdiv : s n * (n / s n) + n % s n = n := Nat.div_add_mod n (s n)
          have hmod : n % s n < s n := Nat.mod_lt n (by dsimp only [s]; omega)
          have hmul : t n * d n = s n * (n / s n) + 4 * s n + (n / s n + 4) := by
            dsimp only [t, d]; ring
          have hexp_ge : n + 2 * t n + (t n + d n - 3) ≤ t n * d n := by
            set sn := s n
            set q := n / sn
            set r := n % sn
            have ht_eq : t n = sn + 1 := rfl
            have hd_eq : d n = q + 4 := rfl
            rw [ht_eq, hd_eq]
            have hmul' : (sn + 1) * (q + 4) = sn * q + 4 * sn + q + 4 := by ring
            omega
          have hpow_d_bound : d n + 1 ≤ m ^ (t n + d n - 3) := by
            have hle_exp : d n - 1 ≤ t n + d n - 3 := by omega
            have h2pow : ∀ k : ℕ, 4 ≤ k → k + 1 ≤ 2 ^ (k - 1) := fun k hk => by
              induction k with
              | zero => omega
              | succ k ih =>
                by_cases hk4 : k = 3
                · subst hk4; decide
                · have ih' := ih (by omega)
                  rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
                  omega
            calc
              d n + 1 ≤ 2 ^ (d n - 1) := h2pow (d n) hd4
              _ ≤ 2 ^ (t n + d n - 3) := Nat.pow_le_pow_right (by omega) hle_exp
              _ ≤ m ^ (t n + d n - 3) := Nat.pow_le_pow_left hm2 _
          have hRHS_le : m ^ n * (d n * K ^ 2 + 1) ≤ K ^ d n := by
            have hdk : d n * K ^ 2 + 1 ≤ (d n + 1) * m ^ (2 * t n) := by
              dsimp only [K]
              rw [← pow_mul, mul_comm (t n) 2]
              have hpos : 1 ≤ m ^ (2 * t n) := Nat.one_le_pow _ _ (by omega)
              nlinarith
            calc
              m ^ n * (d n * K ^ 2 + 1)
                  ≤ m ^ n * ((d n + 1) * m ^ (2 * t n)) := Nat.mul_le_mul_left _ hdk
              _ ≤ m ^ n * (m ^ (t n + d n - 3) * m ^ (2 * t n)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_d_bound)
              _ = m ^ (n + 2 * t n + (t n + d n - 3)) := by
                    simp only [pow_add]; ring
              _ ≤ m ^ (t n * d n) := Nat.pow_le_pow_right (by omega) hexp_ge
              _ = K ^ d n := by dsimp only [K]; rw [← pow_mul]
          have hmul_card : m ^ n * (d n * K ^ 2 + 1) ≤ B.card * (d n * K ^ 2 + 1) :=
            hRHS_le.trans hB_card
          exact Nat.le_of_mul_le_mul_right hmul_card (by positivity)
        have hsq_le : (m * m) ^ n ≤ B.card ^ 2 := by
          rw [mul_pow, ← sq]
          exact Nat.pow_le_pow_left hcard_ge 2
        have hM_pos : 0 < m ^ N n := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
        have h1 : RestrictsTo3 (kronPow3 (matmulTensorSq m) (N n)) (matmulTensorSq (m ^ N n)) :=
          (equiv3_kronPow3_matmulTensorSq m (N n)).1
        have h2 : RestrictsTo3 (matmulTensorSq (m ^ N n)) (unitTensor3 (B.card ^ 2)) :=
          restrictsTo3_matmulTensorSq_of_apFree hM_pos B h2x_lt hB_ap
        have h3 : RestrictsTo3 (unitTensor3 (B.card ^ 2)) (unitTensor3 ((m * m) ^ n)) :=
          restrictsTo3_unitTensor3_of_le hsq_le
        have h4 : RestrictsTo3 (unitTensor3 ((m * m) ^ n)) (kronPow3 (unitTensor3 (m * m)) n) :=
          (equiv3_kronPow3_unitTensor3 (m * m) n).2
        exact h1.trans (h2.trans (h3.trans h4))

end Papers.arxiv_2503_22633
