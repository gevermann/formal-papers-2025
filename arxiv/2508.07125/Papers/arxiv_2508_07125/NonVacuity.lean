module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Pechan, John Golden, Daniel
   O'Malley, "Block encoding the 3D heterogeneous Poisson equation with application to fracture
   flow", arXiv:2508.07125, https://arxiv.org/abs/2508.07125, DOI:
   https://doi.org/10.1103/mx5c-8vqk. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07125.BlockEncodingPrecond
public import Papers.arxiv_2508_07125.InfoExtraction
public import Papers.arxiv_2508_07125.Laplacian2D
public import Papers.arxiv_2508_07125.PoissonBlockEncoding
public import Papers.arxiv_2508_07125.PoissonGrid
public import Papers.arxiv_2508_07125.PoissonOracles
public import Papers.arxiv_2508_07125.PoissonPoincare

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Vacuity Witnesses for `arXiv:2508.07125`

Provides concrete, non-degenerate, intended-domain joint-hypothesis witnesses confirming that
every structure and headline theorem in `Papers.arxiv_2508_07125` is satisfied on nontrivial
physical and linear-algebraic instances:

* A genuinely heterogeneous `2 × 2 × 2` fracture-flow permeability grid (`k ∈ {1, 10}`,
  high-permeability fracture plane `i = 0` inside a unit-permeability rock matrix) with both
  geometric-mean and harmonic-mean interface rules, simultaneously witnessing positive
  definiteness, spectral norm and inverse bounds, distinct-entry bounds, and the Hermitian
  unitary block encoding `poissonBlockEncoding`.
* A `2 × 2` ill-conditioned diagonal system `A = diag(1, 10)` and exact inverse preconditioner
  `M = diag(1, 1/10)` equipped with explicit unitary `BlockEncoding` witnesses, demonstrating
  classical preconditioning `K(MA) = 1 < 10 = K(A)` alongside the quantum no-go bound
  `κ_eff(MA, α_M α_A) ≥ 10 = K(A)`.
* Concrete `n = 2` witness for `rescaledLaplacian2D_inv_l2_opNorm` and `ℓ = 2` (`4³ → 8³`)
  cell `(1, 2, 3)` witness for `refinedExtractionCircuit_run`.
-/

public section

namespace Papers.arxiv_2508_07125

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### 1. Heterogeneous 3D Fracture-Flow Grid Witness (`n = 2`, `k ∈ {1, 10}`) -/

/-- Permeability field on a `2 × 2 × 2` cube modeling a planar fracture (`i = 0`, `k = 10`)
embedded in low-permeability host rock (`i = 1`, `k = 1`). -/
def fracturePerm2 (p : Fin 2 × Fin 2 × Fin 2) : ℝ :=
  if p.1.val = 0 then 10 else 1

/-- Concrete `2 × 2 × 2` heterogeneous fracture-flow parameters with geometric-mean interfaces. -/
noncomputable def fractureGeomParams : Poisson3DParams 2 where
  L := 1
  hL := zero_lt_one
  k := fracturePerm2
  kMin := 1
  kMax := 10
  hkMin_pos := zero_lt_one
  hk_ge p := by unfold fracturePerm2; split_ifs <;> norm_num
  hk_le p := by unfold fracturePerm2; split_ifs <;> norm_num
  iface := geometricMean
  iface_symm := geometricMean_symm
  iface_ge _ _ hx _ hy _ := geometricMean_ge zero_le_one hx hy
  iface_le _ _ _ hx' hy hy' := geometricMean_le (by norm_num) hx' hy' (by linarith)
  iface_self _ hx _ := geometricMean_self (by linarith)

/-- Concrete `2 × 2 × 2` heterogeneous fracture-flow parameters with harmonic-mean interfaces. -/
noncomputable def fractureHarmParams : Poisson3DParams 2 where
  L := 1
  hL := zero_lt_one
  k := fracturePerm2
  kMin := 1
  kMax := 10
  hkMin_pos := zero_lt_one
  hk_ge p := by unfold fracturePerm2; split_ifs <;> norm_num
  hk_le p := by unfold fracturePerm2; split_ifs <;> norm_num
  iface := harmonicMean
  iface_symm := harmonicMean_symm
  iface_ge _ _ hx _ hy _ := harmonicMean_ge zero_lt_one hx hy
  iface_le _ _ hx hx' hy hy' := harmonicMean_le (by linarith) (by linarith) hx' hy'
  iface_self _ hx _ := harmonicMean_self (by linarith)

/-- Joint non-vacuity witness on the heterogeneous `2 × 2 × 2` fracture grid: proves genuine
spatial heterogeneity, positive definiteness, spectral-norm and inverse bounds, distinct-entry
bound `D ≤ 2¹² + 2²`, and existence of a Hermitian unitary `BlockEncoding` of `G'`. -/
theorem fracture_poisson_joint_witness (useHarmonic : Bool) :
    let P := if useHarmonic then fractureHarmParams else fractureGeomParams
    (∃ p q, P.k p ≠ P.k q) ∧
    (poissonMatrix P).PosDef ∧
    ‖poissonMatrix P‖ ≤ 480 ∧
    (IsUnit (poissonMatrix P) ∧ ‖(poissonMatrix P)⁻¹‖ ≤ 1 / 3) ∧
    (IsUnit (normalizedPoissonMatrix P) ∧ ‖(normalizedPoissonMatrix P)⁻¹‖ ≤ 160) ∧
    (distinctNonzeroEntries (poissonMatrix P)).card ≤ 2 ^ 12 + 2 ^ 2 ∧
    ∃ U : BlockEncoding ((normalizedPoissonMatrix P).map Complex.ofReal)
        ((2 ^ (15 + 3) : ℕ) : ℝ) (beAncZero 15),
      U.unitary.val.IsHermitian := by
  intro P
  have hL : P.L = 1 := by cases useHarmonic <;> rfl
  have hkMin : P.kMin = 1 := by cases useHarmonic <;> rfl
  have hkMax : P.kMax = 10 := by cases useHarmonic <;> rfl
  have hk_eq : P.k = fracturePerm2 := by cases useHarmonic <;> rfl
  have hhet : ∃ p q, P.k p ≠ P.k q := by
    refine ⟨(0, 0, 0), (1, 0, 0), ?_⟩
    rw [hk_eq]
    norm_num [fracturePerm2]
  have hpos : (poissonMatrix P).PosDef := poissonMatrix_posDef P
  have hnorm : ‖poissonMatrix P‖ ≤ 480 := by
    have h := poissonMatrix_l2_opNorm_le P (by norm_num)
    rw [hkMax, hL] at h
    norm_num at h
    exact h
  have hinv : IsUnit (poissonMatrix P) ∧ ‖(poissonMatrix P)⁻¹‖ ≤ 1 / 3 := by
    have h := poissonMatrix_inv_l2_opNorm_le P
    rw [hL, hkMin] at h
    norm_num at h
    exact h
  have hinv' : IsUnit (normalizedPoissonMatrix P) ∧ ‖(normalizedPoissonMatrix P)⁻¹‖ ≤ 160 := by
    have h := normalizedPoissonMatrix_inv_l2_opNorm_le P (by norm_num)
    rw [hkMax, hkMin] at h
    norm_num at h
    exact h
  let S : Finset ℝ := {1, 10}
  have hScard : S.card = 2 := by
    rw [Finset.card_pair (by norm_num)]
  have hSmem : ∀ p, P.k p ∈ S := fun p ↦ by
    rw [hk_eq]
    unfold fracturePerm2
    split_ifs <;> simp [S]
  have hdist : (distinctNonzeroEntries (poissonMatrix P)).card ≤ 2 ^ 12 + 2 ^ 2 := by
    simpa [hScard] using distinct_nonzero_entries_le P S hSmem
  have hdist' : (distinctNonzeroEntries (normalizedPoissonMatrix P)).card ≤ 2 ^ 12 + 2 ^ 2 := by
    simpa [hScard] using distinct_nonzero_entries_normalized_le P S hSmem
  have hq : ∀ s : SectionInd, (sectionValues P s).card ≤ 2 ^ 15 := fun s ↦ by
    have hsum := (relabeled_distinct_bounds P (by norm_num)).2
    have hle : (sectionValues P s).card ≤ ∑ t : SectionInd, (sectionValues P t).card :=
      Finset.single_le_sum (f := fun t ↦ (sectionValues P t).card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
    omega
  exact ⟨hhet, hpos, hnorm, hinv, hinv', hdist,
    ⟨poissonBlockEncoding P (by norm_num) 15 hq,
      poissonBlockEncoding_isHermitian P (by norm_num) 15 hq⟩⟩

/-! ### 2. Concrete Preconditioning No-Go Witness (`A = diag(1, 10)`, `M = diag(1, 1/10)`) -/

/-- Explicit unitary block encoding of a real diagonal matrix `diag(d)` with subnormalization
`α > 0` satisfying `|d i| ≤ α` for all `i`, using one ancilla qubit (`dataRotZ (d i / α)`). -/
noncomputable def diagonalBlockEncoding {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (α : ℝ) (hα : 0 < α) (hd : ∀ i, |d i| ≤ α) :
    BlockEncoding (Matrix.diagonal fun i ↦ (d i : ℂ)) α false where
  unitary :=
    ⟨Matrix.of fun p q : Bool × ι ↦ if p.2 = q.2 then dataRotZ (d p.2 / α) p.1 q.1 else 0, by
      have hH : (Matrix.of fun p q : Bool × ι ↦
          if p.2 = q.2 then dataRotZ (d p.2 / α) p.1 q.1 else 0).IsHermitian := by
        ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
        by_cases hi : i₁ = i₂
        · subst hi
          simp only [↓reduceIte]
          simpa [Matrix.conjTranspose_apply] using
            congrFun (congrFun (dataRotZ_isHermitian (d i₁ / α)).eq b₁) b₂
        · have hi' : i₂ ≠ i₁ := Ne.symm hi
          simp [hi, hi']
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hH.eq]
      ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
      by_cases hi : i₁ = i₂
      · subst hi
        have hstep :
            (∑ b : Bool, ∑ j : ι,
              (if i₁ = j then dataRotZ (d i₁ / α) b₁ b else 0) *
              (if j = i₁ then dataRotZ (d j / α) b b₂ else 0)) =
            ∑ b : Bool, dataRotZ (d i₁ / α) b₁ b * dataRotZ (d i₁ / α) b b₂ := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          trans ∑ j : ι,
              if j = i₁ then dataRotZ (d i₁ / α) b₁ b * dataRotZ (d i₁ / α) b b₂ else 0
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j = i₁
            · subst hj; simp
            · have hj' : i₁ ≠ j := Ne.symm hj; simp [hj, hj']
          · simp
        rw [hstep]
        have hrot := congrFun (congrFun (dataRotZ_mul_self (d i₁ / α)) b₁) b₂
        simp only [Matrix.mul_apply, Matrix.one_apply] at hrot
        rw [hrot]
        simp [Prod.ext_iff]
      · have hzero :
            (∑ b : Bool, ∑ j : ι,
              (if i₁ = j then dataRotZ (d i₁ / α) b₁ b else 0) *
              (if j = i₂ then dataRotZ (d j / α) b b₂ else 0)) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj : i₁ = j
          · subst hj; simp [hi]
          · simp [hj]
        rw [hzero]
        have hne : (b₁, i₁) ≠ (b₂, i₂) := fun h ↦ hi (congrArg Prod.snd h)
        simp [hne]⟩
  α_pos := hα
  is_block i j := by
    simp only [Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have habs : |d i / α| ≤ 1 := by
        rw [abs_div, abs_of_pos hα, div_le_one hα]
        exact hd i
      rw [dataRotZ_apply_false_false habs, Complex.ofReal_div, div_eq_inv_mul]
    · simp [hij]

/-- Concrete `2 × 2` witness for the Section 5.1 preconditioning no-go theorem:
`A = diag(1, 10)` and `M = diag(1, 1/10)` satisfy `M * A = I` (classical condition number drops
from `K(A) = 10` to `K(MA) = 1`), yet composing their separate block encodings `U_M` (`α_M = 1`)
and `U_A` (`α_A = 10`) yields `effConditionNumber (M * A) (1 * 10) = 10 ≥ K(A)`. -/
theorem precond_nogo_concrete_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ ((![(1 : ℝ), 10] i) : ℂ)
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ ((![(1 : ℝ), (10 : ℝ)⁻¹] i) : ℂ)
    IsUnit A ∧ IsUnit M ∧ M * A = 1 ∧
      TauCeti.conditionNumber (M * A) = 1 ∧
      TauCeti.conditionNumber A = 10 ∧
      ∃ (UM : BlockEncoding M 1 false) (UA : BlockEncoding A 10 false),
        TauCeti.conditionNumber A ≤ effConditionNumber (M * A) (1 * 10) ∧
        effConditionNumber (M * A) (1 * 10) = 10 ∧
        ((UM.mul UA).unitary.val ((false, false), 0) ((false, false), 0) =
          (((1 * 10 : ℝ) : ℂ)⁻¹) * (M * A) 0 0) := by
  intro A M
  have hMA : M * A = 1 := by
    simp only [A, M, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    fin_cases i <;> norm_num
  have hAM : A * M = 1 := by
    simp only [A, M, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    fin_cases i <;> norm_num
  have hA_unit : IsUnit A := ⟨⟨A, M, hAM, hMA⟩, rfl⟩
  have hM_unit : IsUnit M := ⟨⟨M, A, hMA, hAM⟩, rfl⟩
  have hAinv : Ring.inverse A = M := by
    apply hA_unit.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hA_unit, hAM]
  have hnormA : ‖A‖ = 10 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; fin_cases i <;> norm_num
    · have h1 := norm_le_pi_norm (fun i : Fin 2 ↦ ((![(1 : ℝ), 10] i) : ℂ)) 1
      norm_num at h1; exact h1
  have hnormM : ‖M‖ = 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> norm_num
    · have h0 := norm_le_pi_norm (fun i : Fin 2 ↦ ((![(1 : ℝ), (10 : ℝ)⁻¹] i) : ℂ)) 0
      simpa using h0
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    have h1eq : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun _ ↦ (1 : ℂ)) :=
      Matrix.diagonal_one.symm
    rw [h1eq, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro _; norm_num
    · simp
  have hKMA : TauCeti.conditionNumber (M * A) = 1 := by
    rw [hMA, TauCeti.conditionNumber_def, Ring.inverse_one, hnorm1, mul_one]
  have hKA : TauCeti.conditionNumber A = 10 := by
    rw [TauCeti.conditionNumber_def, hAinv, hnormA, hnormM, mul_one]
  let UM : BlockEncoding M 1 false :=
    diagonalBlockEncoding ![1, (10 : ℝ)⁻¹] 1 zero_lt_one fun i ↦ by fin_cases i <;> norm_num
  let UA : BlockEncoding A 10 false :=
    diagonalBlockEncoding ![1, 10] 10 (by norm_num) fun i ↦ by fin_cases i <;> norm_num
  have hge := BlockEncoding.precond_effConditionNumber_ge hA_unit hM_unit UM UA
  have heff : effConditionNumber (M * A) (1 * 10) = 10 := by
    rw [hMA, one_mul, effConditionNumber_eq_norm_inv_scaled isUnit_one (by norm_num)]
    have h10ne : (((10 : ℝ) : ℂ)⁻¹) ≠ 0 := by norm_num
    have hinv10 : Ring.inverse (((10 : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (10 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hu : IsUnit (((10 : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
        isUnit_one.smul (Units.mk0 _ h10ne)
      apply hu.mul_left_cancel
      rw [Ring.mul_inverse_cancel _ hu, smul_mul_smul_comm, mul_one]
      norm_num
    change ‖Ring.inverse (((10 : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ))‖ = 10
    rw [hinv10, norm_smul, hnorm1]
    norm_num
  exact ⟨hA_unit, hM_unit, hMA, hKMA, hKA, UM, UA, hge, heff, (UM.mul UA).is_block 0 0⟩

/-! ### 3. Concrete Witnesses for Appendix C (`n = 2`) and Section 6 (`ℓ = 2`) -/

/-- Concrete `n = 2` witness for Appendix C: the rescaled 2D Dirichlet Laplacian is invertible
with `‖Δ⁻¹‖ = 1` and largest (least negative) eigenvalue `-1`. -/
theorem rescaledLaplacian2D_concrete_witness :
    IsUnit (rescaledLaplacian2D 2) ∧ ‖(rescaledLaplacian2D 2)⁻¹‖ = 1 ∧
      laplacian2DEigVal 2 (0, 0) = -1 :=
  ⟨(rescaledLaplacian2D_inv_l2_opNorm (n := 2) (by norm_num)).1,
   (rescaledLaplacian2D_inv_l2_opNorm (n := 2) (by norm_num)).2,
   laplacian2DEigVal_zero (n := 2) (by norm_num)⟩

/-- Concrete `ℓ = 2` (`4 × 4 × 4 → 8 × 8 × 8`) witness for Section 6 information extraction on
interior cell `(1, 2, 3)`. -/
theorem infoExtraction_concrete_witness :
    let i : Fin (2 ^ 2) := ⟨1, by norm_num⟩
    let j : Fin (2 ^ 2) := ⟨2, by norm_num⟩
    let k : Fin (2 ^ 2) := ⟨3, by norm_num⟩
    Cslib.Quantum.Circuit.run (refinedExtractionCircuit 2 (origIndex 2 i j k)) (fun _ ↦ false) =
      refinedExtractionState 2 i j k ∧
    (refinedExtractionCircuit 2 (origIndex 2 i j k)).length =
      (xPrepCircuit 2 (origIndex 2 i j k)).length + 3 :=
  ⟨refinedExtractionCircuit_run 2 ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ ⟨3, by norm_num⟩,
   (refinedExtractionCircuit_gate_overhead 2
     (origIndex 2 ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ ⟨3, by norm_num⟩)).2⟩

end Papers.arxiv_2508_07125
