module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin K. Edmondson, "Quantum Resource
   Complementarity in Finite-Dimensional Systems", arXiv:2506.11741 (v1),
   https://arxiv.org/abs/2506.11741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11741.Channels
public import Papers.arxiv_2506_11741.Geometry

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Resource Dynamics, Symmetry Groups, and Complementarity Principle

This module formalizes the general two-qubit bound (`Fintype.card d = 2`), the coherence symmetry
group `coherenceSymmetryGroup` and local symmetry subgroup `localSymmetryGroup`, subsystem `B ↔ C`
swap redistribution, Quantum Information Resource Invariance (QIRI), and the Principle of Quantum
Resource Complementarity from Justin K. Edmondson's *Quantum Resource Complementarity in
Finite-Dimensional Systems* (`arXiv:2506.11741v1`) under standard Lean axioms.

## Main declarations

- **General two-qubit bound**: `resourceNorm_le_one_of_card_two` (`resourceNorm H ρ ≤ 1` for every
  finite index type `d` with `Fintype.card d = 2`, Hermitian `H`, and tripartite density matrix
  `ρ`).
- **Coherence symmetry subgroup and QIRI**: `localUnitABC`, `coherenceSymmetryGroup`,
  `localSymmetryGroup`, `localSymmetryGroup_le_coherenceSymmetryGroup`, `swapBCUnitary`,
  `resourceProfile_conj_swapBCUnitary`, `resourceNorm_conj_swapBCUnitary`, `qiri_invariance`, and
  `deriv_qiri_invariance`.
- **Principle of Quantum Resource Complementarity**: `QuantumResourceComplementarity`,
  `quantumResourceComplementarity_of_isHermitian`, and
  `quantumResourceComplementarity_fin2_saturation`.

## Source correspondence

Corresponds to `QRC_Finite_Dimensional_Case.tex`:
- Section 3 (`\label{S3}`, Theorem `\ref{T1}`): `resourceNorm_le_one_of_card_two`.
- Section 5 (`\label{S5}`, Theorem `\ref{T2}`, Eq. `\eqref{InfoConserved}`, Eq.
  `\eqref{InfoSymGroup}`, Principle `\ref{P1}`): `coherenceSymmetryGroup`, `localSymmetryGroup`,
  `swapBCUnitary`, `qiri_invariance`, `deriv_qiri_invariance`,
  `quantumResourceComplementarity_of_isHermitian`, and
  `quantumResourceComplementarity_fin2_saturation`.

## Formalization Notes

See `README.md#formalization-notes` for the scope of Theorem `\ref{T2}` (`localSymmetryGroup`
and `swapBCUnitary` rather than entangling unitaries in `coherenceSymmetryGroup`) and Principle
`\ref{P1}` (covariant mixed-unitary monotonicity and non-uniqueness of norm-preserving channels).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2506_11741

section Helpers

private lemma unitary_conjTranspose_mul_self {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) :
    (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma marginalAB_sum {dA dB dC ι : Type*} [Fintype dC] (s : Finset ι)
    (f : ι → Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAB (∑ i ∈ s, f i) = ∑ i ∈ s, marginalAB (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert, ha, ih]

private lemma marginalAC_sum {dA dB dC ι : Type*} [Fintype dB] (s : Finset ι)
    (f : ι → Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAC (∑ i ∈ s, f i) = ∑ i ∈ s, marginalAC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert, ha, ih]

private lemma marginalA_sum {dA dB dC ι : Type*} [Fintype dB] [Fintype dC] (s : Finset ι)
    (f : ι → Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalA (∑ i ∈ s, f i) = ∑ i ∈ s, marginalA (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert, ha, ih]

private lemma sq_sum_smul_le_sum_smul_sq {ι : Type*} {s : Finset ι} {w : ι → ℝ} (f : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * f i) ^ 2 ≤ ∑ i ∈ s, w i * f i ^ 2 := by
  set μ : ℝ := ∑ i ∈ s, w i * f i
  have hnn : 0 ≤ ∑ i ∈ s, w i * (f i - μ) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (sq_nonneg _)
  have hid : ∑ i ∈ s, w i * (f i - μ) ^ 2 = (∑ i ∈ s, w i * f i ^ 2) - μ ^ 2 := by
    have hterm : ∀ i ∈ s, w i * (f i - μ) ^ 2 =
        w i * f i ^ 2 - 2 * μ * (w i * f i) + μ ^ 2 * w i := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [μ]
    rw [hw1]
    ring
  linarith

private lemma norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    ‖∑ i ∈ s, f i * g i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖ ^ 2) * (∑ i ∈ s, ‖g i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ s, f i * g i‖ ≤ ∑ i ∈ s, ‖f i‖ * ‖g i‖ :=
    (norm_sum_le s _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_mul (f i) (g i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖f i‖) (fun i ↦ ‖g i‖))

private lemma exists_pair_univ_of_card_two {d : Type*} [Fintype d] [DecidableEq d]
    (hd : Fintype.card d = 2) :
    ∃ d₀ d₁ : d, d₀ ≠ d₁ ∧ (Finset.univ : Finset d) = {d₀, d₁} := by
  let e := Fintype.equivFinOfCardEq hd
  refine ⟨e.symm 0, e.symm 1, e.symm.injective.ne (by decide), ?_⟩
  ext x
  obtain ⟨k, rfl⟩ := e.symm.surjective x
  fin_cases k <;> simp

end Helpers

/-! ### Section 1: Two-Qubit Bound for Arbitrary Two-Element Types (`Fintype.card d = 2`) -/

section TwoQubitBound

private lemma norm_add_sq_add_norm_sub_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

private lemma pure_twoQubit_c8_ineq (x₀ x₁ y₀ y₁ u₀ u₁ v₀ v₁ : ℂ)
    (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖y₀‖ ^ 2 + ‖y₁‖ ^ 2 +
      ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 = 1) :
    max 0 (‖x₀ + y₀‖ ^ 2 + ‖x₁ + y₁‖ ^ 2 - 1) ^ 2 ≤
      4 * ‖x₀ * y₀ - u₀ * v₀‖ ^ 2 + 4 * ‖x₁ * y₁ - u₁ * v₁‖ ^ 2 +
        2 * ‖x₀ * y₁ + x₁ * y₀ - u₀ * v₁ - u₁ * v₀‖ ^ 2 := by
  set s₀ := x₀ + y₀; set s₁ := x₁ + y₁; set t₀ := x₀ - y₀; set t₁ := x₁ - y₁
  set NS := ‖s₀‖ ^ 2 + ‖s₁‖ ^ 2; set NT := ‖t₀‖ ^ 2 + ‖t₁‖ ^ 2
  set NU := ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2; set NV := ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2
  have hpara : (1 / 2 : ℝ) * NS + (1 / 2 : ℝ) * NT + NU + NV = 1 := by
    have h0 := norm_add_sq_add_norm_sub_sq x₀ y₀
    have h1 := norm_add_sq_add_norm_sub_sq x₁ y₁
    dsimp only [NS, NT, NU, NV, s₀, s₁, t₀, t₁]
    linarith
  rcases le_or_gt (NS - 1) 0 with hle | hgt
  · rw [max_eq_left hle, zero_pow two_ne_zero]; positivity
  · rw [max_eq_right hgt.le]
    have hNS_pos : 0 < NS := by linarith
    set D₀ := x₀ * y₀ - u₀ * v₀; set D₁ := x₁ * y₁ - u₁ * v₁
    set Dp := x₀ * y₁ + x₁ * y₀ - u₀ * v₁ - u₁ * v₀
    let f : Fin 4 → ℂ := ![star s₀ * star s₀, star s₀ * star s₁, star s₁ * star s₀,
      star s₁ * star s₁]
    let g : Fin 4 → ℂ := ![2 * D₀, Dp, Dp, 2 * D₁]
    set Z : ℂ := ∑ i : Fin 4, f i * g i
    have hZ_cs : ‖Z‖ ^ 2 ≤ NS ^ 2 * (4 * ‖D₀‖ ^ 2 + 4 * ‖D₁‖ ^ 2 + 2 * ‖Dp‖ ^ 2) := by
      have hcs := norm_sum_mul_sq_le Finset.univ f g
      have ha : (∑ i : Fin 4, ‖f i‖ ^ 2) = NS ^ 2 := by
        simp [Fin.sum_univ_four, f, NS]; ring
      have hb : (∑ i : Fin 4, ‖g i‖ ^ 2) = 4 * ‖D₀‖ ^ 2 + 4 * ‖D₁‖ ^ 2 + 2 * ‖Dp‖ ^ 2 := by
        simp [Fin.sum_univ_four, g]; ring
      rwa [ha, hb] at hcs
    have hZ_alg : Z =
        (1 / 2 : ℂ) * ((star s₀ * s₀ + star s₁ * s₁) * (star s₀ * s₀ + star s₁ * s₁)) -
        (1 / 2 : ℂ) * ((star s₀ * t₀ + star s₁ * t₁) * (star s₀ * t₀ + star s₁ * t₁)) -
        2 * ((star s₀ * u₀ + star s₁ * u₁) * (star s₀ * v₀ + star s₁ * v₁)) := by
      simp only [Z, Fin.sum_univ_four, f, g, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      dsimp only [D₀, D₁, Dp, s₀, s₁, t₀, t₁]; ring
    have hcs2 : ∀ a b c d : ℂ,
        ‖star a * c + star b * d‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2) :=
      fun a b c d ↦ by
        simpa [Fin.sum_univ_two] using norm_sum_mul_sq_le Finset.univ ![star a, star b] ![c, d]
    have hZ_re : NS * (NS - 1) ≤ Z.re := by
      set wt := star s₀ * t₀ + star s₁ * t₁; set wu := star s₀ * u₀ + star s₁ * u₁
      set wv := star s₀ * v₀ + star s₁ * v₁
      have hss : star s₀ * s₀ + star s₁ * s₁ = (NS : ℂ) := by
        have hs : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        rw [hs s₀, hs s₁, ← Complex.ofReal_add]
      have hre_eq : Z.re = (1 / 2 : ℝ) * NS ^ 2 - (1 / 2 : ℝ) * (wt * wt).re -
          2 * (wu * wv).re := by
        rw [hZ_alg, hss]
        simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
          Complex.div_ofNat_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat]
        ring
      have hwt : (wt * wt).re ≤ NS * NT :=
        (Complex.re_le_norm _).trans ((by rw [norm_mul, sq] : ‖wt * wt‖ = ‖wt‖ ^ 2) ▸
          hcs2 s₀ s₁ t₀ t₁)
      have hwuv : 2 * (wu * wv).re ≤ NS * (NU + NV) := by
        have h1 : (wu * wv).re ≤ ‖wu‖ * ‖wv‖ := (Complex.re_le_norm _).trans_eq (norm_mul _ _)
        have h5 : (2 * (‖wu‖ * ‖wv‖)) ^ 2 ≤ (NS * (NU + NV)) ^ 2 := by
          have hsq : 4 * (‖wu‖ ^ 2 * ‖wv‖ ^ 2) ≤ 4 * ((NS * NU) * (NS * NV)) := by
            gcongr; exacts [hcs2 s₀ s₁ u₀ u₁, hcs2 s₀ s₁ v₀ v₁]
          nlinarith [sq_nonneg (NS * (NU - NV))]
        have h6 := le_of_sq_le_sq h5
          (mul_nonneg hNS_pos.le (add_nonneg (by positivity) (by positivity)))
        linarith
      have hNS_sub : NS - 1 = (1 / 2 : ℝ) * NS - (1 / 2 : ℝ) * NT - (NU + NV) := by linarith
      rw [hNS_sub, hre_eq]; nlinarith
    have hsq_le : NS ^ 2 * (NS - 1) ^ 2 ≤ ‖Z‖ ^ 2 := by
      calc NS ^ 2 * (NS - 1) ^ 2 = (NS * (NS - 1)) ^ 2 := by ring
        _ ≤ ‖Z‖ ^ 2 := pow_le_pow_left₀ (mul_pos hNS_pos hgt).le
            (hZ_re.trans (Complex.re_le_norm Z)) 2
    exact le_of_mul_le_mul_left (hsq_le.trans hZ_cs) (sq_pos_of_pos hNS_pos)

private lemma unitary_two_det_norm_sq {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (d₀ d₁ : d) (hne : d₀ ≠ d₁)
    (huniv : (Finset.univ : Finset d) = {d₀, d₁}) :
    ‖(U : Matrix d d ℂ) d₀ d₀ * (U : Matrix d d ℂ) d₁ d₁ -
      (U : Matrix d d ℂ) d₀ d₁ * (U : Matrix d d ℂ) d₁ d₀‖ ^ 2 = 1 := by
  have hUU : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := unitary_conjTranspose_mul_self U
  have hsum : ∀ i j : d,
      star ((U : Matrix d d ℂ) d₀ i) * (U : Matrix d d ℂ) d₀ j +
        star ((U : Matrix d d ℂ) d₁ i) * (U : Matrix d d ℂ) d₁ j =
        if i = j then 1 else 0 := fun i j ↦ by
    have hij := congr_fun₂ hUU i j
    rw [Matrix.mul_apply, Matrix.one_apply, huniv, Finset.sum_pair hne] at hij
    simpa [Matrix.conjTranspose_apply] using hij
  have h00 := hsum d₀ d₀; have h11 := hsum d₁ d₁; have h01 := hsum d₀ d₁
  simp only [↓reduceIte, hne] at h00 h11 h01
  set u₀₀ := (U : Matrix d d ℂ) d₀ d₀; set u₀₁ := (U : Matrix d d ℂ) d₀ d₁
  set u₁₀ := (U : Matrix d d ℂ) d₁ d₀; set u₁₁ := (U : Matrix d d ℂ) d₁ d₁
  have hnorm0 : ‖u₀₀‖ ^ 2 + ‖u₁₀‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h00
    simp only [RCLike.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hre ⊢
    linarith
  have hnorm1 : ‖u₀₁‖ ^ 2 + ‖u₁₁‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h11
    simp only [RCLike.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hre ⊢
    linarith
  have hlag : ‖u₀₀ * u₁₁ - u₀₁ * u₁₀‖ ^ 2 =
      (‖u₀₀‖ ^ 2 + ‖u₁₀‖ ^ 2) * (‖u₀₁‖ ^ 2 + ‖u₁₁‖ ^ 2) -
        ‖star u₀₀ * u₀₁ + star u₁₀ * u₁₁‖ ^ 2 := by
    simp only [RCLike.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hlag, hnorm0, hnorm1, h01, norm_zero, sq, mul_zero, sub_zero, mul_one]

private lemma unitary_mulVec_sq_norm_sum {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (v : d → ℂ) :
    ∑ i : d, ‖((U : Matrix d d ℂ) *ᵥ v) i‖ ^ 2 = ∑ a : d, ‖v a‖ ^ 2 := by
  have hdot : star ((U : Matrix d d ℂ) *ᵥ v) ⬝ᵥ ((U : Matrix d d ℂ) *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      unitary_conjTranspose_mul_self U, Matrix.vecMul_one]
  have hre := congrArg Complex.re hdot
  have hnorm_sum : ∀ w : d → ℂ, (star w ⬝ᵥ w).re = ∑ i : d, ‖w i‖ ^ 2 := fun w ↦ by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [hnorm_sum, hnorm_sum] at hre

private lemma singletOverlap_marginalAB_ketVec {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (ψ : (d × d) × d → ℂ) :
    (Fintype.card d : ℝ) * singletOverlap U (marginalAB (ketVec ψ)) =
      ∑ c : d, ‖∑ j : d, ∑ a : d, U j a * ψ ((a, j), c)‖ ^ 2 := by
  rw [singletOverlap_def]
  set M : Matrix (d × d) (d × d) ℂ :=
    (U ⊗ₖ (1 : Matrix d d ℂ)) * marginalAB (ketVec ψ) * (U ⊗ₖ (1 : Matrix d d ℂ))ᴴ
  have htr : (maxEntangledState d * M).trace =
      ((Fintype.card d : ℝ) : ℂ)⁻¹ * ∑ i : d, ∑ j : d, M (j, j) (i, i) := by
    rw [Matrix.trace, Finset.mul_sum]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun i' _ hi' ↦ ?_).trans ?_
    · refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
      rw [maxEntangledState_apply]
      simp [hi'.symm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun j' _ hj' ↦ ?_).trans ?_
      · rw [maxEntangledState_apply]
        simp [hj'.symm]
      · rw [maxEntangledState_apply]
        simp
  have hM (j i : d) : M (j, j) (i, i) =
      ∑ c : d, (∑ a : d, U j a * ψ ((a, j), c)) * star (∑ b : d, U i b * ψ ((b, i), c)) := by
    let X : Matrix (d × d) (d × d) ℂ := (U ⊗ₖ (1 : Matrix d d ℂ)) * marginalAB (ketVec ψ)
    have hX (a' b' : d) : X (j, j) (a', b') =
        ∑ a : d, U j a * ∑ c : d, ψ ((a, j), c) * star (ψ ((a', b'), c)) := by
      simp only [X, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, marginalAB_apply, ketVec_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun b _ hb ↦ ?_).trans (by simp)
      simp [hb.symm]
    change (X * (U ⊗ₖ (1 : Matrix d d ℂ))ᴴ) (j, j) (i, i) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hrow (a' : d) :
        (∑ b' : d, X (j, j) (a', b') * ((U ⊗ₖ (1 : Matrix d d ℂ))ᴴ) (a', b') (i, i)) =
          (∑ a : d, U j a * ∑ c : d, ψ ((a, j), c) * star (ψ ((a', i), c))) *
            star (U i a') := by
      refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun b' _ hb' ↦ ?_).trans ?_
      · rw [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        simp [hb'.symm]
      · rw [hX a' i, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        simp
    calc (∑ a' : d, ∑ b' : d, X (j, j) (a', b') * ((U ⊗ₖ (1 : Matrix d d ℂ))ᴴ) (a', b') (i, i))
        = ∑ a' : d, ∑ c : d, ∑ a : d,
            (U j a * ψ ((a, j), c)) * (star (U i a') * star (ψ ((a', i), c))) := by
          refine Finset.sum_congr rfl fun a' _ ↦ (hrow a').trans ?_
          rw [Finset.sum_mul]
          calc (∑ a : d, (U j a * ∑ c : d, ψ ((a, j), c) * star (ψ ((a', i), c))) *
                star (U i a'))
              = ∑ a : d, ∑ c : d,
                  (U j a * ψ ((a, j), c)) * (star (U i a') * star (ψ ((a', i), c))) := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun c _ ↦ by ring
            _ = ∑ c : d, ∑ a : d,
                  (U j a * ψ ((a, j), c)) * (star (U i a') * star (ψ ((a', i), c))) :=
                Finset.sum_comm
      _ = ∑ c : d, ∑ a' : d, ∑ a : d,
            (U j a * ψ ((a, j), c)) * (star (U i a') * star (ψ ((a', i), c))) := Finset.sum_comm
      _ = ∑ c : d, (∑ a : d, U j a * ψ ((a, j), c)) * star (∑ b : d, U i b * ψ ((b, i), c)) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [star_mul, ← Finset.sum_mul]; ring
  have hsumM : (∑ i : d, ∑ j : d, M (j, j) (i, i)) =
      ∑ c : d, (∑ j : d, ∑ a : d, U j a * ψ ((a, j), c)) *
        star (∑ i : d, ∑ b : d, U i b * ψ ((b, i), c)) := by
    calc (∑ i : d, ∑ j : d, M (j, j) (i, i))
        = ∑ i : d, ∑ j : d, ∑ c : d,
            (∑ a : d, U j a * ψ ((a, j), c)) * star (∑ b : d, U i b * ψ ((b, i), c)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hM j i
      _ = ∑ i : d, ∑ c : d, ∑ j : d,
            (∑ a : d, U j a * ψ ((a, j), c)) * star (∑ b : d, U i b * ψ ((b, i), c)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ c : d, ∑ i : d, ∑ j : d,
            (∑ a : d, U j a * ψ ((a, j), c)) * star (∑ b : d, U i b * ψ ((b, i), c)) :=
          Finset.sum_comm
      _ = ∑ c : d, (∑ j : d, ∑ a : d, U j a * ψ ((a, j), c)) *
            star (∑ i : d, ∑ b : d, U i b * ψ ((b, i), c)) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [star_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
  rw [htr, hsumM]
  rw [← Complex.ofReal_inv, ← Complex.coe_algebraMap, RCLike.re_ofReal_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card d) with h0 | hpos
  · have : IsEmpty d := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [RCLike.re_to_complex, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]

private lemma pure_twoQubit_q1_sq_le {d : Type*} [Fintype d] [DecidableEq d]
    (d₀ d₁ : d) (hne : d₀ ≠ d₁) (huniv : (Finset.univ : Finset d) = {d₀, d₁})
    (ψ : (d × d) × d → ℂ) (hψ : ∑ x : (d × d) × d, ‖ψ x‖ ^ 2 = 1) :
    let dC₀ := ψ ((d₀, d₀), d₀) * ψ ((d₁, d₁), d₀) - ψ ((d₀, d₁), d₀) * ψ ((d₁, d₀), d₀)
    let dC₁ := ψ ((d₀, d₀), d₁) * ψ ((d₁, d₁), d₁) - ψ ((d₀, d₁), d₁) * ψ ((d₁, d₀), d₁)
    let dX₀ := ψ ((d₀, d₀), d₀) * ψ ((d₁, d₁), d₁) - ψ ((d₀, d₁), d₁) * ψ ((d₁, d₀), d₀)
    let dX₁ := ψ ((d₀, d₀), d₁) * ψ ((d₁, d₁), d₀) - ψ ((d₀, d₁), d₀) * ψ ((d₁, d₀), d₁)
    q1TeleAdvantage (marginalAB (ketVec ψ)) ^ 2 ≤
      4 * (‖dC₀‖ ^ 2 + ‖dC₁‖ ^ 2 + (1 / 2 : ℝ) * ‖dX₀ + dX₁‖ ^ 2) := by
  intro dC₀ dC₁ dX₀ dX₁
  have hcard : Fintype.card d = 2 := by
    rw [← Finset.card_univ, huniv, Finset.card_pair hne]
  have hsum2 : ∀ {α : Type} [AddCommMonoid α] (f : d → α), (∑ x : d, f x) = f d₀ + f d₁ :=
    fun f ↦ by rw [huniv, Finset.sum_pair hne]
  obtain ⟨U, hU⟩ := exists_unitaryGroup_singletOverlap_eq_maxSingletFraction (marginalAB (ketVec ψ))
  have hq1_eq : q1TeleAdvantage (marginalAB (ketVec ψ)) =
      max 0 (2 * singletOverlap (U : Matrix d d ℂ) (marginalAB (ketVec ψ)) - 1) := by
    rw [q1TeleAdvantage_def, hcard, hU]
    norm_num
  rw [hq1_eq]
  set A : d → d → d → ℂ := fun c i k ↦ ∑ a : d, (U : Matrix d d ℂ) i a * ψ ((a, k), c)
  have hov : 2 * singletOverlap (U : Matrix d d ℂ) (marginalAB (ketVec ψ)) =
      ‖A d₀ d₀ d₀ + A d₀ d₁ d₁‖ ^ 2 + ‖A d₁ d₀ d₀ + A d₁ d₁ d₁‖ ^ 2 := by
    have hs := singletOverlap_marginalAB_ketVec (U : Matrix d d ℂ) ψ
    rw [hcard] at hs
    norm_num at hs
    rw [hs]
    change ∑ c : d, ‖∑ j : d, A c j j‖ ^ 2 = _
    simp_rw [hsum2]
  have hnormA :
      ‖A d₀ d₀ d₀‖ ^ 2 + ‖A d₁ d₀ d₀‖ ^ 2 + ‖A d₀ d₁ d₁‖ ^ 2 + ‖A d₁ d₁ d₁‖ ^ 2 +
        ‖A d₀ d₀ d₁‖ ^ 2 + ‖A d₁ d₀ d₁‖ ^ 2 + ‖A d₀ d₁ d₀‖ ^ 2 + ‖A d₁ d₁ d₀‖ ^ 2 = 1 := by
    have hk : ∀ c k : d, ‖A c d₀ k‖ ^ 2 + ‖A c d₁ k‖ ^ 2 =
        ‖ψ ((d₀, k), c)‖ ^ 2 + ‖ψ ((d₁, k), c)‖ ^ 2 := fun c k ↦ by
      have hvec := unitary_mulVec_sq_norm_sum U (fun a ↦ ψ ((a, k), c))
      simp_rw [hsum2] at hvec
      exact hvec
    have hψ' :
        ‖ψ ((d₀, d₀), d₀)‖ ^ 2 + ‖ψ ((d₁, d₀), d₀)‖ ^ 2 +
          ‖ψ ((d₀, d₁), d₀)‖ ^ 2 + ‖ψ ((d₁, d₁), d₀)‖ ^ 2 +
          ‖ψ ((d₀, d₀), d₁)‖ ^ 2 + ‖ψ ((d₁, d₀), d₁)‖ ^ 2 +
          ‖ψ ((d₀, d₁), d₁)‖ ^ 2 + ‖ψ ((d₁, d₁), d₁)‖ ^ 2 = 1 := by
      rw [← hψ, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hsum2]
      ring
    linarith [hk d₀ d₀, hk d₀ d₁, hk d₁ d₀, hk d₁ d₁]
  have hineq := pure_twoQubit_c8_ineq (A d₀ d₀ d₀) (A d₁ d₀ d₀) (A d₀ d₁ d₁) (A d₁ d₁ d₁)
    (A d₀ d₀ d₁) (A d₁ d₀ d₁) (A d₀ d₁ d₀) (A d₁ d₁ d₀) hnormA
  set detU : ℂ := (U : Matrix d d ℂ) d₀ d₀ * (U : Matrix d d ℂ) d₁ d₁ -
    (U : Matrix d d ℂ) d₀ d₁ * (U : Matrix d d ℂ) d₁ d₀
  have hdetU : ‖detU‖ ^ 2 = 1 := unitary_two_det_norm_sq U d₀ d₁ hne huniv
  have hD0 : A d₀ d₀ d₀ * A d₀ d₁ d₁ - A d₀ d₀ d₁ * A d₀ d₁ d₀ = detU * dC₀ := by
    simp only [A, hsum2, detU, dC₀]; ring
  have hD1 : A d₁ d₀ d₀ * A d₁ d₁ d₁ - A d₁ d₀ d₁ * A d₁ d₁ d₀ = detU * dC₁ := by
    simp only [A, hsum2, detU, dC₁]; ring
  have hDp : A d₀ d₀ d₀ * A d₁ d₁ d₁ + A d₁ d₀ d₀ * A d₀ d₁ d₁ -
      A d₀ d₀ d₁ * A d₁ d₁ d₀ - A d₁ d₀ d₁ * A d₀ d₁ d₀ = detU * (dX₀ + dX₁) := by
    simp only [A, hsum2, detU, dX₀, dX₁]; ring
  rw [hov]
  rw [hD0, hD1, hDp] at hineq
  simp only [norm_mul, mul_pow, hdetU, one_mul] at hineq
  linarith

private lemma pure_twoQubit_q1_add_q2_sq_le {d : Type*} [Fintype d] [DecidableEq d]
    (d₀ d₁ : d) (hne : d₀ ≠ d₁) (huniv : (Finset.univ : Finset d) = {d₀, d₁})
    (ψ : (d × d) × d → ℂ) (hψ : ∑ x : (d × d) × d, ‖ψ x‖ ^ 2 = 1) :
    q1TeleAdvantage (marginalAB (ketVec ψ)) ^ 2 +
      q2CloneAdvantage (marginalAC (ketVec ψ)) ^ 2 ≤
      1 - (2 * (marginalA (ketVec ψ) * marginalA (ketVec ψ)).trace.re - 1) := by
  have hsum2 : ∀ {α : Type} [AddCommMonoid α] (f : d → α), (∑ x : d, f x) = f d₀ + f d₁ :=
    fun f ↦ by rw [huniv, Finset.sum_pair hne]
  let ψSwap : (d × d) × d → ℂ := fun x ↦ ψ ((x.1.1, x.2), x.1.2)
  have hψSwap : ∑ x : (d × d) × d, ‖ψSwap x‖ ^ 2 = 1 := by
    simpa only [ψSwap, swapBCequiv_symm_apply] using
      (Equiv.sum_comp (swapBCequiv d d d).symm fun x ↦ ‖ψ x‖ ^ 2).trans hψ
  have hAC_eq : marginalAC (ketVec ψ) = marginalAB (ketVec ψSwap) := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [marginalAC_apply, marginalAB_apply, ketVec_apply, ψSwap]
  have h1 := pure_twoQubit_q1_sq_le d₀ d₁ hne huniv ψ hψ
  have h2 := pure_twoQubit_q1_sq_le d₀ d₁ hne huniv ψSwap hψSwap
  rw [q2CloneAdvantage_def, hAC_eq]
  let dC₀ := ψ ((d₀, d₀), d₀) * ψ ((d₁, d₁), d₀) - ψ ((d₀, d₁), d₀) * ψ ((d₁, d₀), d₀)
  let dC₁ := ψ ((d₀, d₀), d₁) * ψ ((d₁, d₁), d₁) - ψ ((d₀, d₁), d₁) * ψ ((d₁, d₀), d₁)
  let dB₀ := ψ ((d₀, d₀), d₀) * ψ ((d₁, d₀), d₁) - ψ ((d₀, d₀), d₁) * ψ ((d₁, d₀), d₀)
  let dB₁ := ψ ((d₀, d₁), d₀) * ψ ((d₁, d₁), d₁) - ψ ((d₀, d₁), d₁) * ψ ((d₁, d₁), d₀)
  let dX₀ := ψ ((d₀, d₀), d₀) * ψ ((d₁, d₁), d₁) - ψ ((d₀, d₁), d₁) * ψ ((d₁, d₀), d₀)
  let dX₁ := ψ ((d₀, d₀), d₁) * ψ ((d₁, d₁), d₀) - ψ ((d₀, d₁), d₀) * ψ ((d₁, d₀), d₁)
  have hdX1 : ψSwap ((d₀, d₀), d₁) * ψSwap ((d₁, d₁), d₀) -
      ψSwap ((d₀, d₁), d₀) * ψSwap ((d₁, d₀), d₁) = -dX₁ := by
    dsimp only [ψSwap, dX₁]; ring
  have h2' : q1TeleAdvantage (marginalAB (ketVec ψSwap)) ^ 2 ≤
      4 * (‖dB₀‖ ^ 2 + ‖dB₁‖ ^ 2 + (1 / 2 : ℝ) * ‖dX₀ + -dX₁‖ ^ 2) := by
    simpa only [← hdX1] using h2
  have hpara : (1 / 2 : ℝ) * ‖dX₀ + dX₁‖ ^ 2 + (1 / 2 : ℝ) * ‖dX₀ + -dX₁‖ ^ 2 =
      ‖dX₀‖ ^ 2 + ‖dX₁‖ ^ 2 := by
    rw [← sub_eq_add_neg, ← mul_add, norm_add_sq_add_norm_sub_sq]; ring
  have hlag : 1 - (2 * (marginalA (ketVec ψ) * marginalA (ketVec ψ)).trace.re - 1) =
      4 * (‖dC₀‖ ^ 2 + ‖dC₁‖ ^ 2 + ‖dB₀‖ ^ 2 + ‖dB₁‖ ^ 2 + ‖dX₀‖ ^ 2 + ‖dX₁‖ ^ 2) := by
    have htr : (marginalA (ketVec ψ) * marginalA (ketVec ψ)).trace =
        ∑ a₁ : d, ∑ a₂ : d,
          (∑ b₁ : d, ∑ c₁ : d, ψ ((a₁, b₁), c₁) * star (ψ ((a₂, b₁), c₁))) *
            (∑ b₂ : d, ∑ c₂ : d, ψ ((a₂, b₂), c₂) * star (ψ ((a₁, b₂), c₂))) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, marginalA_apply, ketVec_apply]
    have hnorm_exp : ∑ a : d, ∑ b : d, ∑ c : d, ‖ψ ((a, b), c)‖ ^ 2 = 1 := by
      rw [← hψ, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
    have hrewrite :
        1 - (2 * (marginalA (ketVec ψ) * marginalA (ketVec ψ)).trace.re - 1) =
          2 * (∑ a : d, ∑ b : d, ∑ c : d, ‖ψ ((a, b), c)‖ ^ 2) ^ 2 -
            2 * (marginalA (ketVec ψ) * marginalA (ketVec ψ)).trace.re := by
      rw [hnorm_exp]; ring
    rw [hrewrite, htr]
    simp_rw [hsum2]
    dsimp only [dC₀, dC₁, dB₀, dB₁, dX₀, dX₁]
    simp only [RCLike.star_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  linarith

private lemma q3Coherence_sq_le_twoQubit {d : Type*} [Fintype d] [DecidableEq d]
    (d₀ d₁ : d) (hne : d₀ ≠ d₁) (huniv : (Finset.univ : Finset d) = {d₀, d₁})
    {σ H : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) (hH : H.IsHermitian) :
    q3Coherence σ H ^ 2 ≤ 2 * (σ * σ).trace.re - 1 := by
  have hsum2 : ∀ {α : Type} [AddCommMonoid α] (f : d → α), (∑ x : d, f x) = f d₀ + f d₁ :=
    fun f ↦ by rw [huniv, Finset.sum_pair hne]
  have hσH : σ.IsHermitian := hσ.isHermitian
  set u := hσH.eigenvectorBasis
  set lam := hσH.eigenvalues
  have hlam0 : 0 ≤ lam d₀ := hσ.posSemidef.eigenvalues_nonneg d₀
  have hlam1 : 0 ≤ lam d₁ := hσ.posSemidef.eigenvalues_nonneg d₁
  have htr1 : lam d₀ + lam d₁ = 1 := by
    have htr := congrArg Complex.re hσH.trace_eq_sum_eigenvalues
    rw [hσ.trace, Complex.one_re, Complex.re_sum, hsum2] at htr
    simpa using htr.symm
  have htr2 : 2 * (σ * σ).trace.re - 1 = (lam d₀ - lam d₁) ^ 2 := by
    obtain ⟨U, hU⟩ : ∃ U : Matrix d d ℂ, U = hσH.eigenvectorUnitary := ⟨_, rfl⟩
    have hUU : Uᴴ * U = 1 := by
      rw [hU, ← Matrix.star_eq_conjTranspose]
      exact Unitary.coe_star_mul_self hσH.eigenvectorUnitary
    have hspec : σ = U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ := by
      have hs := hσH.spectral_theorem
      rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, ← hU] at hs
    have hsq_tr : (σ * σ).trace = (lam d₀ : ℂ) ^ 2 + (lam d₁ : ℂ) ^ 2 := by
      have hconj : σ * σ =
          U * (Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
            Matrix.diagonal (fun i ↦ (lam i : ℂ))) * Uᴴ := by
        rw [hspec]
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc Uᴴ U _, hUU, Matrix.one_mul]
      rw [hconj, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, hsum2]
      simp [sq]
    rw [hsq_tr]
    simp only [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    nlinarith
  rw [htr2]
  set z : ℂ := ⟪u d₀, H.toEuclideanLin (u d₁)⟫_ℂ
  have hF_eq : quantumFisherInfo σ H = (lam d₀ - lam d₁) ^ 2 * (4 * ‖z‖ ^ 2) := by
    rw [quantumFisherInfo_of_isHermitian hσH]
    change 2 * ∑ i : d, ∑ j : d,
        (if lam i + lam j = 0 then 0 else (lam i - lam j) ^ 2 / (lam i + lam j)) *
          ‖⟪u i, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2 = _
    simp_rw [hsum2]
    have h01 : ‖⟪u d₀, H.toEuclideanLin (u d₁)⟫_ℂ‖ = ‖z‖ := rfl
    have hsymm : ‖⟪u d₁, H.toEuclideanLin (u d₀)⟫_ℂ‖ = ‖z‖ := by
      rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hH (u d₁) (u d₀), norm_inner_symm]
    have h01_ne : lam d₀ + lam d₁ ≠ 0 := by linarith
    have h10_ne : lam d₁ + lam d₀ ≠ 0 := by linarith
    simp only [h01_ne, h10_ne, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, ite_self, zero_mul, add_zero, zero_add, h01, hsymm]
    have h10 : lam d₁ + lam d₀ = 1 := by linarith
    rw [htr1, h10]; ring
  have h4z_le : 4 * ‖z‖ ^ 2 ≤ maxQuantumFisherInfo H := by
    let ψ₀ : d → ℂ := fun x ↦ (u d₀).ofLp x
    have hψ₀_norm : ∑ x : d, ‖ψ₀ x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq (u d₀), u.orthonormal.norm_eq_one d₀, one_pow]
    have heig : ∀ x : d,
        (ketVec ψ₀).toEuclideanLin (u x) = ((if x = d₀ then (1 : ℝ) else 0 : ℝ) : ℂ) • u x := by
      intro x
      ext r
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ketVec_apply, ψ₀,
        PiLp.smul_apply, smul_eq_mul]
      have hsum : (∑ j : d, (u d₀).ofLp r * star ((u d₀).ofLp j) * (u x).ofLp j) =
          (u d₀).ofLp r * ⟪u d₀, u x⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.star_apply]; ring
      rw [hsum, u.inner_eq_ite]
      by_cases hx : x = d₀ <;> simp [hx, Ne.symm]
    have hF0 : quantumFisherInfo (ketVec ψ₀) H = 4 * ‖z‖ ^ 2 := by
      rw [quantumFisherInfo_eq_sum_of_orthonormalBasis u _ heig, hsum2]
      simp_rw [hsum2]
      have hsymm : ‖⟪u d₁, H.toEuclideanLin (u d₀)⟫_ℂ‖ = ‖z‖ := by
        rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hH (u d₁) (u d₀), norm_inner_symm]
      simp [hne.symm, hsymm]
      ring
    exact hF0 ▸ quantumFisherInfo_le_maxQuantumFisherInfo (isDensityMatrix_ketVec hψ₀_norm) hH
  have hq3_le : q3Coherence σ H ≤ (lam d₀ - lam d₁) ^ 2 := by
    rw [q3Coherence_def]
    split_ifs with h0
    · exact sq_nonneg _
    · have hpos : 0 < maxQuantumFisherInfo H :=
        lt_of_le_of_ne (maxQuantumFisherInfo_nonneg hH) (Ne.symm h0)
      rw [div_le_iff₀ hpos, hF_eq]
      exact mul_le_mul_of_nonneg_left h4z_le (sq_nonneg _)
  have hsq_le1 : (lam d₀ - lam d₁) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hlam0 hlam1]
  have h1 : q3Coherence σ H ^ 2 ≤ ((lam d₀ - lam d₁) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (q3Coherence_nonneg hσ.posSemidef hH) hq3_le 2
  have h2 : ((lam d₀ - lam d₁) ^ 2) ^ 2 ≤ (lam d₀ - lam d₁) ^ 2 := by
    nlinarith [sq_nonneg (lam d₀ - lam d₁)]
  exact h1.trans h2

/-- **Two-qubit Quantum Information Resource Constraint**: for any finite index type `d` of
cardinality `2`, any Hermitian observable `H`, and any tripartite density matrix `ρ`, the squared
resource norm satisfies `resourceNorm H ρ ≤ 1`. -/
theorem resourceNorm_le_one_of_card_two {d : Type*} [Fintype d] [DecidableEq d]
    (hd : Fintype.card d = 2) {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ} (hρ : ρ.IsDensityMatrix) :
    resourceNorm H ρ ≤ 1 := by
  obtain ⟨d₀, d₁, hne, huniv⟩ := exists_pair_univ_of_card_two hd
  let m := (d × d) × d
  have hρH : ρ.IsHermitian := hρ.isHermitian
  set u := hρH.eigenvectorBasis
  set lam := hρH.eigenvalues
  have hpure_norm : ∀ i : m, ∑ x : m, ‖(u i).ofLp x‖ ^ 2 = 1 := fun i ↦ by
    rw [← EuclideanSpace.norm_sq_eq (u i), u.orthonormal.norm_eq_one i, one_pow]
  have hdecomp : ρ = ∑ i : m, lam i • ketVec (fun x ↦ (u i).ofLp x) := by
    ext r c
    conv_lhs => rw [hρH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [Matrix.sum_apply, Matrix.smul_apply, ketVec_apply,
      RCLike.real_smul_eq_coe_mul, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hur : (hρH.eigenvectorUnitary : Matrix m m ℂ) r i = (u i).ofLp r := rfl
    have huc : (star (hρH.eigenvectorUnitary : Matrix m m ℂ)) i c = star ((u i).ofLp c) := rfl
    rw [hur, huc]; ring
  have hsum_lam : ∑ i : m, lam i = 1 := by
    have htr : ρ.trace = ∑ i : m, (lam i : ℂ) := by
      conv_lhs => rw [hρH.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
        Matrix.one_mul, Matrix.trace_diagonal]
      rfl
    have hre := congrArg RCLike.re (hρ.trace.symm.trans htr)
    simpa only [RCLike.one_re, map_sum, RCLike.re_to_complex, Complex.ofReal_re] using hre.symm
  have hlam0 : ∀ i ∈ (Finset.univ : Finset m), 0 ≤ lam i := fun i _ ↦
    hρ.posSemidef.eigenvalues_nonneg i
  have hpure_dm : ∀ i : m, (ketVec (fun x ↦ (u i).ofLp x)).IsDensityMatrix := fun i ↦
    isDensityMatrix_ketVec (hpure_norm i)
  have hAB_eq : marginalAB ρ = ∑ i : m, lam i • marginalAB (ketVec (fun x ↦ (u i).ofLp x)) := by
    rw [hdecomp, marginalAB_sum]; simp_rw [marginalAB_smul]
  have hAC_eq : marginalAC ρ = ∑ i : m, lam i • marginalAC (ketVec (fun x ↦ (u i).ofLp x)) := by
    rw [hdecomp, marginalAC_sum]; simp_rw [marginalAC_smul]
  have hA_eq : marginalA ρ = ∑ i : m, lam i • marginalA (ketVec (fun x ↦ (u i).ofLp x)) := by
    rw [hdecomp, marginalA_sum]; simp_rw [marginalA_smul]
  have hq1_sq :
      q1TeleAdvantage (marginalAB ρ) ^ 2 ≤
        ∑ i : m, lam i * q1TeleAdvantage (marginalAB (ketVec (fun x ↦ (u i).ofLp x))) ^ 2 :=
    (pow_le_pow_left₀ (q1TeleAdvantage_nonneg _)
      (hAB_eq ▸ q1TeleAdvantage_sum_smul_le hlam0 hsum_lam
        fun i _ ↦ IsDensityMatrix.marginalAB (hpure_dm i)) 2).trans
      (sq_sum_smul_le_sum_smul_sq _ hlam0 hsum_lam)
  have hq2_sq :
      q2CloneAdvantage (marginalAC ρ) ^ 2 ≤
        ∑ i : m, lam i * q2CloneAdvantage (marginalAC (ketVec (fun x ↦ (u i).ofLp x))) ^ 2 :=
    (pow_le_pow_left₀ (q2CloneAdvantage_nonneg _)
      (hAC_eq ▸ q2CloneAdvantage_sum_smul_le hlam0 hsum_lam
        fun i _ ↦ IsDensityMatrix.marginalAC (hpure_dm i)) 2).trans
      (sq_sum_smul_le_sum_smul_sq _ hlam0 hsum_lam)
  have hq3_sq :
      q3Coherence (marginalA ρ) H ^ 2 ≤
        ∑ i : m, lam i * q3Coherence (marginalA (ketVec (fun x ↦ (u i).ofLp x))) H ^ 2 :=
    (pow_le_pow_left₀ (q3Coherence_nonneg (IsDensityMatrix.marginalA hρ).posSemidef hH)
      (hA_eq ▸ (convexOn_q3Coherence hH).map_sum_le hlam0 hsum_lam
        fun i _ ↦ (IsDensityMatrix.marginalA (hpure_dm i)).posSemidef) 2).trans
      (sq_sum_smul_le_sum_smul_sq _ hlam0 hsum_lam)
  have hpure_le1 : ∀ i : m, resourceNorm H (ketVec (fun x ↦ (u i).ofLp x)) ≤ 1 := fun i ↦ by
    rw [resourceNorm_def]
    have h12 := pure_twoQubit_q1_add_q2_sq_le d₀ d₁ hne huniv (fun x ↦ (u i).ofLp x) (hpure_norm i)
    have h3 :=
      q3Coherence_sq_le_twoQubit d₀ d₁ hne huniv (IsDensityMatrix.marginalA (hpure_dm i)) hH
    linarith
  rw [resourceNorm_def]
  calc q1TeleAdvantage (marginalAB ρ) ^ 2 + q2CloneAdvantage (marginalAC ρ) ^ 2 +
        q3Coherence (marginalA ρ) H ^ 2
      ≤ ∑ i : m, lam i * resourceNorm H (ketVec (fun x ↦ (u i).ofLp x)) := by
          simp_rw [resourceNorm_def, mul_add, Finset.sum_add_distrib]; linarith
    _ ≤ ∑ i : m, lam i * 1 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hpure_le1 i) (hρ.posSemidef.eigenvalues_nonneg i)
    _ = 1 := by simp [hsum_lam]

end TwoQubitBound

/-! ### Section 2: Coherence Symmetry Subgroup and Quantum Information Resource Invariance -/

section SymmetryAndInvariance

/-- Tripartite local product operator `(UA ⊗ UB) ⊗ UC` acting on `(dA × dB) × dC`. -/
def localUnitABC {dA dB dC : Type*} (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ)
    (UC : Matrix dC dC ℂ) : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ :=
  (UA ⊗ₖ UB) ⊗ₖ UC

theorem localUnitABC_def {dA dB dC : Type*} (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ)
    (UC : Matrix dC dC ℂ) :
    localUnitABC UA UB UC = (UA ⊗ₖ UB) ⊗ₖ UC := by rfl

@[simp, grind =]
theorem localUnitABC_apply {dA dB dC : Type*} (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ)
    (UC : Matrix dC dC ℂ) (i j : (dA × dB) × dC) :
    localUnitABC UA UB UC i j = UA i.1.1 j.1.1 * UB i.1.2 j.1.2 * UC i.2 j.2 := by
  simp [localUnitABC_def]

@[simp]
theorem localUnitABC_one {dA dB dC : Type*} [DecidableEq dA] [DecidableEq dB] [DecidableEq dC] :
    localUnitABC (1 : Matrix dA dA ℂ) (1 : Matrix dB dB ℂ) (1 : Matrix dC dC ℂ) = 1 := by
  rw [localUnitABC_def, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

@[simp]
theorem localUnitABC_mul {dA dB dC : Type*} [Fintype dA] [Fintype dB] [Fintype dC]
    (UA VA : Matrix dA dA ℂ) (UB VB : Matrix dB dB ℂ) (UC VC : Matrix dC dC ℂ) :
    localUnitABC (UA * VA) (UB * VB) (UC * VC) =
      localUnitABC UA UB UC * localUnitABC VA VB VC := by
  rw [localUnitABC_def, localUnitABC_def, localUnitABC_def, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]

@[simp]
theorem localUnitABC_conjTranspose {dA dB dC : Type*}
    (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ) :
    (localUnitABC UA UB UC)ᴴ = localUnitABC UAᴴ UBᴴ UCᴴ := by
  rw [localUnitABC_def, localUnitABC_def, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker]

/-- The coherence symmetry subgroup `G = { U ∈ U(H_ABC) | [U, H ⊗ I_BC] = 0 }` of global
unitaries commuting with the coherence generator on subsystem `A`. -/
def coherenceSymmetryGroup (dA dB dC : Type*) [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    (H : Matrix dA dA ℂ) : Subgroup (Matrix.unitaryGroup ((dA × dB) × dC) ℂ) where
  carrier := { U | Commute (U : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ)
    (localUnitA (dB := dB) (dC := dC) H) }
  mul_mem' {U V} hU hV := by
    change Commute ((U : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) *
      (V : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ)) (localUnitA (dB := dB) (dC := dC) H)
    exact hU.mul_left hV
  one_mem' := by
    change Commute (1 : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ)
      (localUnitA (dB := dB) (dC := dC) H)
    exact Commute.one_left _
  inv_mem' {U} hU := by
    let M : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ := U
    change Commute Mᴴ (localUnitA (dB := dB) (dC := dC) H)
    have hUU : M * Mᴴ = 1 := by
      simpa only [M, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    have hUU' : Mᴴ * M = 1 := unitary_conjTranspose_mul_self U
    calc
      Mᴴ * localUnitA H
        = Mᴴ * localUnitA H * (M * Mᴴ) := by rw [hUU, Matrix.mul_one]
      _ = Mᴴ * (localUnitA H * M) * Mᴴ := by simp only [Matrix.mul_assoc]
      _ = Mᴴ * (M * localUnitA H) * Mᴴ := by rw [hU.eq]
      _ = localUnitA H * Mᴴ := by rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]

@[simp]
theorem mem_coherenceSymmetryGroup_iff (dA dB dC : Type*) [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    (H : Matrix dA dA ℂ) (U : Matrix.unitaryGroup ((dA × dB) × dC) ℂ) :
    U ∈ coherenceSymmetryGroup dA dB dC H ↔
      Commute (U : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ)
        (localUnitA (dB := dB) (dC := dC) H) := by
  rfl

/-- The local coherence symmetry subgroup `G_loc` consisting of tripartite local unitaries
`(UA ⊗ UB) ⊗ UC` with `[UA, H] = 0`. -/
def localSymmetryGroup (dA dB dC : Type*) [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    (H : Matrix dA dA ℂ) : Subgroup (Matrix.unitaryGroup ((dA × dB) × dC) ℂ) where
  carrier := { U | ∃ (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ)
    (UC : Matrix.unitaryGroup dC ℂ),
    Commute (UA : Matrix dA dA ℂ) H ∧
    (U : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) =
      localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ) }
  mul_mem' := by
    rintro U V ⟨UA, UB, UC, hcommA, hU⟩ ⟨VA, VB, VC, hcommVA, hV⟩
    refine ⟨UA * VA, UB * VB, UC * VC, ?_, ?_⟩
    · change Commute ((UA : Matrix dA dA ℂ) * (VA : Matrix dA dA ℂ)) H
      exact hcommA.mul_left hcommVA
    · change (U : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) *
          (V : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) =
        localUnitABC ((UA : Matrix dA dA ℂ) * (VA : Matrix dA dA ℂ))
          ((UB : Matrix dB dB ℂ) * (VB : Matrix dB dB ℂ))
          ((UC : Matrix dC dC ℂ) * (VC : Matrix dC dC ℂ))
      rw [hU, hV, localUnitABC_mul]
  one_mem' := by
    refine ⟨1, 1, 1, Commute.one_left H, ?_⟩
    change (1 : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) =
      localUnitABC (1 : Matrix dA dA ℂ) (1 : Matrix dB dB ℂ) (1 : Matrix dC dC ℂ)
    exact localUnitABC_one.symm
  inv_mem' := by
    rintro U ⟨UA, UB, UC, hcommA, hU⟩
    refine ⟨UA⁻¹, UB⁻¹, UC⁻¹, ?_, ?_⟩
    · change Commute (UA : Matrix dA dA ℂ)ᴴ H
      have h1 : (UA : Matrix dA dA ℂ) * (UA : Matrix dA dA ℂ)ᴴ = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UA.2
      have h2 := unitary_conjTranspose_mul_self UA
      calc
        (UA : Matrix dA dA ℂ)ᴴ * H
          = (UA : Matrix dA dA ℂ)ᴴ * H * ((UA : Matrix dA dA ℂ) * (UA : Matrix dA dA ℂ)ᴴ) := by
              rw [h1, Matrix.mul_one]
        _ = (UA : Matrix dA dA ℂ)ᴴ * (H * (UA : Matrix dA dA ℂ)) * (UA : Matrix dA dA ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = (UA : Matrix dA dA ℂ)ᴴ * ((UA : Matrix dA dA ℂ) * H) * (UA : Matrix dA dA ℂ)ᴴ := by
              rw [hcommA.eq]
        _ = H * (UA : Matrix dA dA ℂ)ᴴ := by
              rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    · change (U : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ)ᴴ =
        localUnitABC (UA : Matrix dA dA ℂ)ᴴ (UB : Matrix dB dB ℂ)ᴴ (UC : Matrix dC dC ℂ)ᴴ
      rw [hU, localUnitABC_conjTranspose]

theorem mem_localSymmetryGroup_iff (dA dB dC : Type*) [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    (H : Matrix dA dA ℂ) (U : Matrix.unitaryGroup ((dA × dB) × dC) ℂ) :
    U ∈ localSymmetryGroup dA dB dC H ↔
      ∃ (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ)
        (UC : Matrix.unitaryGroup dC ℂ),
        Commute (UA : Matrix dA dA ℂ) H ∧
        (U : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) =
          localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ) := by
  rfl

/-- Every local symmetry unitary in `localSymmetryGroup` belongs to `coherenceSymmetryGroup`. -/
theorem localSymmetryGroup_le_coherenceSymmetryGroup (dA dB dC : Type*) [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    (H : Matrix dA dA ℂ) :
    localSymmetryGroup dA dB dC H ≤ coherenceSymmetryGroup dA dB dC H := by
  rintro U ⟨UA, UB, UC, hcommA, hU⟩
  rw [mem_coherenceSymmetryGroup_iff, hU, localUnitABC_def, localUnitA_def]
  simp only [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    hcommA.eq]

private lemma partialTraceRight_conj_one_kronecker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (W : Matrix.unitaryGroup n ℂ) (Y : Matrix (m × n) (m × n) ℂ) :
    (((1 : Matrix m m ℂ) ⊗ₖ (W : Matrix n n ℂ)) * Y *
      ((1 : Matrix m m ℂ) ⊗ₖ (W : Matrix n n ℂ))ᴴ).partialTraceRight =
      Y.partialTraceRight := by
  have hW := unitary_conjTranspose_mul_self W
  let X : Matrix (m × n) (m × n) ℂ := ((1 : Matrix m m ℂ) ⊗ₖ (W : Matrix n n ℂ)) * Y
  have hX (i : m) (c : n) (a' : m) (c' : n) :
      X (i, c) (a', c') = ∑ c'' : n, (W : Matrix n n ℂ) c c'' * Y (i, c'') (a', c') := by
    simp only [X, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun a _ ha ↦
      Finset.sum_eq_zero fun c'' _ ↦ by simp [ha.symm]).trans (by simp)
  ext i j
  change (X * ((1 : Matrix m m ℂ) ⊗ₖ (W : Matrix n n ℂ))ᴴ).partialTraceRight i j = _
  rw [Matrix.partialTraceRight_apply, Matrix.partialTraceRight_apply]
  have hrow (c : n) :
      (X * ((1 : Matrix m m ℂ) ⊗ₖ (W : Matrix n n ℂ))ᴴ) (i, c) (j, c) =
        ∑ c' : n, ∑ c'' : n,
          (W : Matrix n n ℂ) c c'' * Y (i, c'') (j, c') * star ((W : Matrix n n ℂ) c c') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun a' _ ha' ↦ ?_).trans ?_
    · refine Finset.sum_eq_zero fun c' _ ↦ ?_
      rw [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      simp [ha'.symm]
    · refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [hX i c j c', Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        ite_eq_left rfl, one_mul, Finset.sum_mul]
  calc (∑ c : n, (X * ((1 : Matrix m m ℂ) ⊗ₖ (W : Matrix n n ℂ))ᴴ) (i, c) (j, c))
      = ∑ c : n, ∑ c' : n, ∑ c'' : n,
          (W : Matrix n n ℂ) c c'' * Y (i, c'') (j, c') * star ((W : Matrix n n ℂ) c c') :=
        Finset.sum_congr rfl fun c _ ↦ hrow c
    _ = ∑ c' : n, ∑ c : n, ∑ c'' : n,
          (W : Matrix n n ℂ) c c'' * Y (i, c'') (j, c') * star ((W : Matrix n n ℂ) c c') :=
        Finset.sum_comm
    _ = ∑ c' : n, ∑ c'' : n, ∑ c : n,
          (W : Matrix n n ℂ) c c'' * Y (i, c'') (j, c') * star ((W : Matrix n n ℂ) c c') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c' : n, ∑ c'' : n,
          ((W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)) c' c'' * Y (i, c'') (j, c') := by
        refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun c'' _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Matrix.conjTranspose_apply]; ring
    _ = ∑ c' : n, Y (i, c') (j, c') := by
        rw [hW]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        exact (Finset.sum_eq_single_of_mem c' (Finset.mem_univ _) fun c'' _ hc'' ↦ by
          simp [hc''.symm]).trans (by simp)

private lemma marginalAB_conj_localUnitABC {dA dB dC : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ)
    (UC : Matrix.unitaryGroup dC ℂ) (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAB (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ) *
      ρ * (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ))ᴴ) =
      ((UA : Matrix dA dA ℂ) ⊗ₖ (UB : Matrix dB dB ℂ)) * marginalAB ρ *
        ((UA : Matrix dA dA ℂ) ⊗ₖ (UB : Matrix dB dB ℂ))ᴴ := by
  set UAB : Matrix (dA × dB) (dA × dB) ℂ := (UA : Matrix dA dA ℂ) ⊗ₖ (UB : Matrix dB dB ℂ)
  have hfac :
      localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ) =
        (UAB ⊗ₖ (1 : Matrix dC dC ℂ)) *
          ((1 : Matrix (dA × dB) (dA × dB) ℂ) ⊗ₖ (UC : Matrix dC dC ℂ)) := by
    rw [localUnitABC_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc marginalAB (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ)
        (UC : Matrix dC dC ℂ) * ρ *
        (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ))ᴴ)
      = ((UAB ⊗ₖ (1 : Matrix dC dC ℂ)) *
          (((1 : Matrix (dA × dB) (dA × dB) ℂ) ⊗ₖ (UC : Matrix dC dC ℂ)) * ρ *
            ((1 : Matrix (dA × dB) (dA × dB) ℂ) ⊗ₖ (UC : Matrix dC dC ℂ))ᴴ) *
          (UABᴴ ⊗ₖ (1 : Matrix dC dC ℂ))).partialTraceRight := by
          rw [marginalAB_def, hfac, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_kronecker UAB (1 : Matrix dC dC ℂ), Matrix.conjTranspose_one]
          simp only [Matrix.mul_assoc]
    _ = UAB *
          (((1 : Matrix (dA × dB) (dA × dB) ℂ) ⊗ₖ (UC : Matrix dC dC ℂ)) * ρ *
            ((1 : Matrix (dA × dB) (dA × dB) ℂ) ⊗ₖ (UC : Matrix dC dC ℂ))ᴴ).partialTraceRight *
          UABᴴ := by
          rw [Matrix.partialTraceRight_mul_kronecker_one,
            Matrix.partialTraceRight_kronecker_one_mul]
    _ = UAB * marginalAB ρ * UABᴴ := by
          rw [partialTraceRight_conj_one_kronecker, ← marginalAB_def]

private lemma marginalA_conj_localUnitABC {dA dB dC : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ)
    (UC : Matrix.unitaryGroup dC ℂ) (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalA (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ) *
      ρ * (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ))ᴴ) =
      (UA : Matrix dA dA ℂ) * marginalA ρ * (UA : Matrix dA dA ℂ)ᴴ := by
  have hfac :
      (UA : Matrix dA dA ℂ) ⊗ₖ (UB : Matrix dB dB ℂ) =
        ((UA : Matrix dA dA ℂ) ⊗ₖ (1 : Matrix dB dB ℂ)) *
          ((1 : Matrix dA dA ℂ) ⊗ₖ (UB : Matrix dB dB ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc marginalA (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ)
        (UC : Matrix dC dC ℂ) * ρ *
        (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ))ᴴ)
      = (((UA : Matrix dA dA ℂ) ⊗ₖ (1 : Matrix dB dB ℂ)) *
          (((1 : Matrix dA dA ℂ) ⊗ₖ (UB : Matrix dB dB ℂ)) * marginalAB ρ *
            ((1 : Matrix dA dA ℂ) ⊗ₖ (UB : Matrix dB dB ℂ))ᴴ) *
          ((UA : Matrix dA dA ℂ)ᴴ ⊗ₖ (1 : Matrix dB dB ℂ))).partialTraceRight := by
          rw [marginalA_def, marginalAB_conj_localUnitABC UA UB UC ρ, hfac,
            Matrix.conjTranspose_mul,
            Matrix.conjTranspose_kronecker (UA : Matrix dA dA ℂ) (1 : Matrix dB dB ℂ),
            Matrix.conjTranspose_one]
          simp only [Matrix.mul_assoc]
    _ = (UA : Matrix dA dA ℂ) *
          (((1 : Matrix dA dA ℂ) ⊗ₖ (UB : Matrix dB dB ℂ)) * marginalAB ρ *
            ((1 : Matrix dA dA ℂ) ⊗ₖ (UB : Matrix dB dB ℂ))ᴴ).partialTraceRight *
          (UA : Matrix dA dA ℂ)ᴴ := by
          rw [Matrix.partialTraceRight_mul_kronecker_one,
            Matrix.partialTraceRight_kronecker_one_mul]
    _ = (UA : Matrix dA dA ℂ) * marginalA ρ * (UA : Matrix dA dA ℂ)ᴴ := by
          rw [partialTraceRight_conj_one_kronecker, ← marginalA_def]

private lemma marginalAC_conj_localUnitABC {dA dB dC : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ)
    (UC : Matrix.unitaryGroup dC ℂ) (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAC (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ) *
      ρ * (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ) (UC : Matrix dC dC ℂ))ᴴ) =
      ((UA : Matrix dA dA ℂ) ⊗ₖ (UC : Matrix dC dC ℂ)) * marginalAC ρ *
        ((UA : Matrix dA dA ℂ) ⊗ₖ (UC : Matrix dC dC ℂ))ᴴ := by
  let e := (swapBCequiv dA dB dC).symm
  have hsub_mul (P Q : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
      (P * Q).submatrix e e = P.submatrix e e * Q.submatrix e e := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e fun k ↦ P (e i) k * Q k (e j)).symm
  have hsub_loc :
      (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ)
        (UC : Matrix dC dC ℂ)).submatrix e e =
        localUnitABC (UA : Matrix dA dA ℂ) (UC : Matrix dC dC ℂ) (UB : Matrix dB dB ℂ) := by
    ext x y
    simp only [Matrix.submatrix_apply, localUnitABC_apply, e, swapBCequiv_symm_apply]
    ring
  change marginalAB ((localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ)
    (UC : Matrix dC dC ℂ) * ρ *
    (localUnitABC (UA : Matrix dA dA ℂ) (UB : Matrix dB dB ℂ)
      (UC : Matrix dC dC ℂ))ᴴ).submatrix e e) = _
  rw [hsub_mul, hsub_mul, ← Matrix.conjTranspose_submatrix, hsub_loc]
  exact marginalAB_conj_localUnitABC UA UC UB (ρ.submatrix e e)

/-- **Quantum Information Resource Invariance (QIRI)**: for any local coherence-preserving unitary
`U ∈ localSymmetryGroup d d d H` and positive semidefinite `ρ`, the squared resource norm
`resourceNorm H (U ρ U†)` is strictly conserved. -/
theorem qiri_invariance {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ}
    {U : Matrix.unitaryGroup ((d × d) × d) ℂ} (hU : U ∈ localSymmetryGroup d d d H)
    {ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ} (hρ : ρ.PosSemidef) :
    resourceNorm H ((U : Matrix ((d × d) × d) ((d × d) × d) ℂ) * ρ *
      (U : Matrix ((d × d) × d) ((d × d) × d) ℂ)ᴴ) = resourceNorm H ρ := by
  obtain ⟨UA, UB, UC, hcommA, hUeq⟩ := hU
  have hA : (marginalA ρ).PosSemidef := by
    rw [marginalA_def]
    exact hρ.partialTraceRight.partialTraceRight
  rw [resourceNorm_def, hUeq, marginalAB_conj_localUnitABC, marginalAC_conj_localUnitABC,
    marginalA_conj_localUnitABC, q1TeleAdvantage_conj_unitary UA UB (marginalAB ρ),
    q2CloneAdvantage_conj_unitary UA UC (marginalAC ρ),
    q3Coherence_conj_unitary_of_commute UA hA hcommA, ← resourceNorm_def]

/-- **Dynamical differential conservation law**: along any trajectory `t ↦ U t` taking values in
`localSymmetryGroup d d d H`, the time derivative `d/dt resourceNorm H (U(t) ρ U(t)†)` vanishes
identically. -/
theorem deriv_qiri_invariance {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ}
    (U : ℝ → Matrix.unitaryGroup ((d × d) × d) ℂ)
    (hU : ∀ t : ℝ, U t ∈ localSymmetryGroup d d d H)
    {ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ} (hρ : ρ.PosSemidef) (t : ℝ) :
    deriv (fun s ↦ resourceNorm H ((U s : Matrix ((d × d) × d) ((d × d) × d) ℂ) * ρ *
      (U s : Matrix ((d × d) × d) ((d × d) × d) ℂ)ᴴ)) t = 0 := by
  have hconst :
      (fun s ↦ resourceNorm H ((U s : Matrix ((d × d) × d) ((d × d) × d) ℂ) * ρ *
        (U s : Matrix ((d × d) × d) ((d × d) × d) ℂ)ᴴ)) =
        fun _ ↦ resourceNorm H ρ :=
    funext fun s ↦ qiri_invariance (hU s) hρ
  rw [hconst, deriv_const]

/-- Permutation matrix on `(d × d) × d` exchanging subsystems `B` and `C`
(`((a, b), c) ↦ ((a, c), b)`). -/
def swapBCMatrix (d : Type*) [DecidableEq d] : Matrix ((d × d) × d) ((d × d) × d) ℂ :=
  Matrix.of fun i j ↦ if i = ((j.1.1, j.2), j.1.2) then 1 else 0

theorem swapBCMatrix_def (d : Type*) [DecidableEq d] :
    swapBCMatrix d = Matrix.of fun i j ↦ if i = ((j.1.1, j.2), j.1.2) then 1 else 0 := by rfl

@[simp, grind =]
theorem swapBCMatrix_apply (d : Type*) [DecidableEq d] (i j : (d × d) × d) :
    swapBCMatrix d i j = if i = ((j.1.1, j.2), j.1.2) then 1 else 0 := by rfl

@[simp]
theorem swapBCMatrix_conjTranspose (d : Type*) [DecidableEq d] :
    (swapBCMatrix d)ᴴ = swapBCMatrix d := by
  ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
  simp only [Matrix.conjTranspose_apply, swapBCMatrix_apply, Prod.mk.injEq, apply_ite star,
    star_one, star_zero]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = c₂ <;> by_cases hc : c₁ = b₂ <;>
    simp [ha, hb, hc, eq_comm]

@[simp]
theorem swapBCMatrix_mul_self (d : Type*) [Fintype d] [DecidableEq d] :
    swapBCMatrix d * swapBCMatrix d = 1 := by
  ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
  simp only [Matrix.mul_apply, swapBCMatrix_apply, Matrix.one_apply]
  refine (Finset.sum_eq_single_of_mem ((a₂, c₂), b₂) (Finset.mem_univ _)
    fun k _ hk ↦ ?_).trans ?_
  · simp [hk]
  · simp [Prod.mk.injEq]

/-- Global unitary operator exchanging subsystems `B` and `C` on `(d × d) × d`. -/
def swapBCUnitary (d : Type*) [Fintype d] [DecidableEq d] :
    Matrix.unitaryGroup ((d × d) × d) ℂ :=
  ⟨swapBCMatrix d, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, swapBCMatrix_conjTranspose,
      swapBCMatrix_mul_self]⟩

@[simp]
theorem coe_swapBCUnitary (d : Type*) [Fintype d] [DecidableEq d] :
    ((swapBCUnitary d : Matrix.unitaryGroup ((d × d) × d) ℂ) :
      Matrix ((d × d) × d) ((d × d) × d) ℂ) = swapBCMatrix d := by rfl

/-- The subsystem `B ↔ C` swap unitary belongs to `coherenceSymmetryGroup d d d H` for every `H`.
-/
theorem swapBCUnitary_mem_coherenceSymmetryGroup (d : Type*) [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) :
    swapBCUnitary d ∈ coherenceSymmetryGroup d d d H := by
  rw [mem_coherenceSymmetryGroup_iff, coe_swapBCUnitary]
  ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
  simp only [Matrix.mul_apply, swapBCMatrix_apply, localUnitA_apply]
  have hL :
      (∑ k : (d × d) × d,
        (if ((a₁, b₁), c₁) = ((k.1.1, k.2), k.1.2) then (1 : ℂ) else 0) *
          if k.1.2 = b₂ ∧ k.2 = c₂ then H k.1.1 a₂ else 0) =
        if c₁ = b₂ ∧ b₁ = c₂ then H a₁ a₂ else 0 := by
    refine (Finset.sum_eq_single_of_mem ((a₁, c₁), b₁) (Finset.mem_univ _)
      fun k _ hk ↦ ?_).trans ?_
    · have hne : ((a₁, b₁), c₁) ≠ ((k.1.1, k.2), k.1.2) := by
        rcases k with ⟨⟨a', b'⟩, c'⟩
        intro h
        simp only [Prod.mk.injEq] at h
        exact hk (by simp [h.1.1, h.1.2, h.2])
      simp [hne]
    · simp
  have hR :
      (∑ k : (d × d) × d,
        (if b₁ = k.1.2 ∧ c₁ = k.2 then H a₁ k.1.1 else 0) *
          if k = ((a₂, c₂), b₂) then (1 : ℂ) else 0) =
        if b₁ = c₂ ∧ c₁ = b₂ then H a₁ a₂ else 0 := by
    refine (Finset.sum_eq_single_of_mem ((a₂, c₂), b₂) (Finset.mem_univ _)
      fun k _ hk ↦ ?_).trans ?_
    · simp [hk]
    · simp
  rw [hL, hR]
  by_cases h1 : c₁ = b₂ <;> by_cases h2 : b₁ = c₂ <;> simp [h1, h2]

private lemma swapBCMatrix_conj_apply {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ) (i j : (d × d) × d) :
    (swapBCMatrix d * ρ * (swapBCMatrix d)ᴴ) i j =
      ρ ((i.1.1, i.2), i.1.2) ((j.1.1, j.2), j.1.2) := by
  rw [swapBCMatrix_conjTranspose]
  simp only [Matrix.mul_apply, swapBCMatrix_apply]
  refine (Finset.sum_eq_single_of_mem ((j.1.1, j.2), j.1.2) (Finset.mem_univ _)
    fun k _ hk ↦ ?_).trans ?_
  · simp [hk]
  · simp only [↓reduceIte, mul_one]
    refine (Finset.sum_eq_single_of_mem ((i.1.1, i.2), i.1.2) (Finset.mem_univ _)
      fun k _ hk ↦ ?_).trans ?_
    · have hne : i ≠ ((k.1.1, k.2), k.1.2) := by
        rcases i with ⟨⟨ai, bi⟩, ci⟩
        rcases k with ⟨⟨ak, bk⟩, ck⟩
        intro h
        simp only [Prod.mk.injEq] at h
        exact hk (by simp [h.1.1, h.1.2, h.2])
      simp [hne]
    · rcases i with ⟨⟨ai, bi⟩, ci⟩; simp

/-- Conjugating a tripartite state `ρ` by `swapBCUnitary d` exchanges its `q₁` and `q₂` resource
coordinates while keeping `q₃` unchanged. -/
theorem resourceProfile_conj_swapBCUnitary {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ) :
    resourceProfile H
      ((swapBCUnitary d : Matrix ((d × d) × d) ((d × d) × d) ℂ) * ρ *
        (swapBCUnitary d : Matrix ((d × d) × d) ((d × d) × d) ℂ)ᴴ) =
      ((resourceProfile H ρ).2.1, (resourceProfile H ρ).1, (resourceProfile H ρ).2.2) := by
  rw [coe_swapBCUnitary]
  have hmAB : marginalAB (swapBCMatrix d * ρ * (swapBCMatrix d)ᴴ) = marginalAC ρ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [marginalAB_apply, marginalAC_apply, swapBCMatrix_conj_apply]
  have hmAC : marginalAC (swapBCMatrix d * ρ * (swapBCMatrix d)ᴴ) = marginalAB ρ := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [marginalAC_apply, marginalAB_apply, swapBCMatrix_conj_apply]
  have hmA : marginalA (swapBCMatrix d * ρ * (swapBCMatrix d)ᴴ) = marginalA ρ := by
    ext a₁ a₂
    simp only [marginalA_apply, swapBCMatrix_conj_apply]
    exact Finset.sum_comm
  rw [resourceProfile_def, resourceProfile_def, hmAB, hmAC, hmA, q2CloneAdvantage_def,
    q2CloneAdvantage_def]

/-- Conjugating a tripartite state `ρ` by `swapBCUnitary d` conserves `resourceNorm H ρ` while
redistributing teleportation and cloning capacities (`q₁ ↔ q₂`). -/
theorem resourceNorm_conj_swapBCUnitary {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ) :
    resourceNorm H
      ((swapBCUnitary d : Matrix ((d × d) × d) ((d × d) × d) ℂ) * ρ *
        (swapBCUnitary d : Matrix ((d × d) × d) ((d × d) × d) ℂ)ᴴ) =
      resourceNorm H ρ := by
  have hp := resourceProfile_conj_swapBCUnitary H ρ
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hp
  have h3 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) hp
  simp only [resourceProfile_fst, resourceProfile_snd_fst, resourceProfile_snd_snd] at h1 h2 h3
  rw [resourceNorm_def, resourceNorm_def, h1, h2, h3]
  ring

end SymmetryAndInvariance

/-! ### Section 3: Principle of Quantum Resource Complementarity -/

section ComplementarityPrinciple

/-- Bundle of the three operational and dynamical pillars of the Quantum Resource Complementarity
Principle for a finite-dimensional subsystem `d` with coherence generator `H`:
1. Kinematic resource bounds (`0 ≤ I`, general bound `I ≤ 3`, and two-qubit bound `I ≤ 1`);
2. Dynamical conservation (`I(U ρ U†) = I(ρ)`) under the local symmetry group
   `localSymmetryGroup d d d H` and subsystem `B ↔ C` swap `swapBCUnitary d`;
3. Irreversible contraction (`I((E_A ⊗ I_BC)(ρ)) ≤ I(ρ)`) under `H`-covariant local mixed-unitary
   CPTP superoperators on subsystem `A`. -/
def QuantumResourceComplementarity.{u} (d : Type u) [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) : Prop :=
  (∀ ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ,
    0 ≤ resourceNorm H ρ ∧
    (ρ.IsDensityMatrix → resourceNorm H ρ ≤ 3) ∧
    (Fintype.card d = 2 → ρ.IsDensityMatrix → resourceNorm H ρ ≤ 1)) ∧
  (∀ (U : Matrix.unitaryGroup ((d × d) × d) ℂ), U ∈ localSymmetryGroup d d d H →
    ∀ (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ), ρ.PosSemidef →
      resourceNorm H ((U : Matrix ((d × d) × d) ((d × d) × d) ℂ) * ρ *
        (U : Matrix ((d × d) × d) ((d × d) × d) ℂ)ᴴ) = resourceNorm H ρ) ∧
  (∀ {r : Type u} [Fintype r] (U : r → Matrix.unitaryGroup d ℂ) (p : r → ℝ),
    (∀ k, 0 ≤ p k) → (∑ k, p k = 1) →
    (∀ k, Commute (U k : Matrix d d ℂ) H) →
    ∀ (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ), ρ.IsDensityMatrix →
      resourceNorm H (localSuperopA d d (mixedUnitarySuperop U p) ρ) ≤ resourceNorm H ρ)

theorem quantumResourceComplementarity_def.{u} (d : Type u) [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) :
    QuantumResourceComplementarity.{u} d H ↔
      (∀ ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ,
        0 ≤ resourceNorm H ρ ∧
        (ρ.IsDensityMatrix → resourceNorm H ρ ≤ 3) ∧
        (Fintype.card d = 2 → ρ.IsDensityMatrix → resourceNorm H ρ ≤ 1)) ∧
      (∀ (U : Matrix.unitaryGroup ((d × d) × d) ℂ), U ∈ localSymmetryGroup d d d H →
        ∀ (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ), ρ.PosSemidef →
          resourceNorm H ((U : Matrix ((d × d) × d) ((d × d) × d) ℂ) * ρ *
            (U : Matrix ((d × d) × d) ((d × d) × d) ℂ)ᴴ) = resourceNorm H ρ) ∧
      (∀ {r : Type u} [Fintype r] (U : r → Matrix.unitaryGroup d ℂ) (p : r → ℝ),
        (∀ k, 0 ≤ p k) → (∑ k, p k = 1) →
        (∀ k, Commute (U k : Matrix d d ℂ) H) →
        ∀ (ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ), ρ.IsDensityMatrix →
          resourceNorm H (localSuperopA d d (mixedUnitarySuperop U p) ρ) ≤ resourceNorm H ρ) := by
  rfl

/-- **Principle of Quantum Resource Complementarity**: every Hermitian coherence observable `H` on
a finite-dimensional Hilbert space `d` satisfies all three kinematic, dynamical-symmetry, and
irreversible-monotonicity pillars of `QuantumResourceComplementarity`. -/
theorem quantumResourceComplementarity_of_isHermitian.{u}
    {d : Type u} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    QuantumResourceComplementarity.{u} d H :=
  ⟨fun ρ ↦ ⟨resourceNorm_nonneg H ρ, fun hρ ↦ resourceNorm_le_three hH hρ,
      fun hd hρ ↦ resourceNorm_le_one_of_card_two hd hH hρ⟩,
    fun _ hU _ hρ ↦ qiri_invariance hU hρ,
    fun U p hp0 hp1 hcomm _ hρ ↦
      resourceNorm_localSuperopA_mixedUnitary_le U p hp0 hp1 hH hcomm hρ⟩

/-- **Three-qubit Quantum Resource Complementarity with exact corner saturation**: for any
Hermitian qubit observable `H` on `Fin 2`, `QuantumResourceComplementarity (Fin 2) H` holds together
with the exact boundary characterization `resourceNorm H ρ = 1 ↔ resourceProfile H ρ ∈ {(1,0,0),
(0,1,0), (0,0,1)}`. -/
theorem quantumResourceComplementarity_fin2_saturation
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    QuantumResourceComplementarity (Fin 2) H ∧
      ∀ ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ, ρ.IsDensityMatrix →
        (resourceNorm H ρ = 1 ↔
          resourceProfile H ρ = (1, 0, 0) ∨
            resourceProfile H ρ = (0, 1, 0) ∨
            resourceProfile H ρ = (0, 0, 1)) :=
  ⟨quantumResourceComplementarity_of_isHermitian hH, fun _ hρ ↦
    resourceNorm_eq_one_iff_axis_corner hρ hH⟩

end ComplementarityPrinciple

end Papers.arxiv_2506_11741
