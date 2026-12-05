module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatriz Dias, Robert Koenig, "On the
   sampling complexity of coherent superpositions", arXiv:2501.17071,
   https://arxiv.org/abs/2501.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17071.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count

/-!
# Pinching Inequality and Uniform Radon-Nikodym Bound

This module formalizes Claim 4 (`lem:upperboundm`, `main.tex:244-250`), its proof in
Appendix E (`sec:appendixpinching`, `main.tex:533-577`), the orthogonalization and Fourier-basis
lifting (`main.tex:260-291`), and Lemma 3 (`lem:upperbound-dist`, `main.tex:234-242`).

## Main results

* `Papers.arxiv_2501_17071.sum_fourierPinchingOp_conj`: the Fourier averaging identity
  `∑_j V_j ρ V_j† = χ ∑_k P_k ρ P_k†` (Appendix E, `main.tex:539-542`).
* `Papers.arxiv_2501_17071.pinching_inequality_general`: the general operator pinching
  inequality `V_0 ρ V_0† ≤ χ ∑_k P_k ρ P_k†` for positive `ρ` (Appendix E, `main.tex:552-554`).
* `Papers.arxiv_2501_17071.pinching_inequality_pure_state`: Claim 4 (`lem:upperboundm`),
  `|Ψ⟩⟨Ψ| ≤ χ ∑_j P_j |Ψ⟩⟨Ψ| P_j = χ ∑_j p(j) |ψ_j⟩⟨ψ_j|` for pairwise orthogonal unit states.
* `Papers.arxiv_2501_17071.outcomeDensity_le_mul_mixtureDensity`: Eq. (`eq:pdensityfncts`,
  `main.tex:254`) proved via the orthogonalized state `|Ψ'⟩` and Fourier-basis POVM `M'` on
  `H ⊗ ℂ^χ`.
* `Papers.arxiv_2501_17071.rnDeriv_outcomeMeasure_mixtureMeasure_le` and
  `Papers.arxiv_2501_17071.outcomeDensity_div_mixtureDensity_le`: Lemma 3
  (`lem:upperbound-dist`, `eq:ineqaux`, `main.tex:234-242`).
-/

public section

namespace Papers.arxiv_2501_17071

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace ENNReal

section RootOfUnity

/-- Orthogonality of discrete Fourier characters on `Fin χ`:
`∑_{j=0}^{χ-1} exp(2πi j (k - ℓ) / χ) = χ δ_{k, ℓ}`. -/
lemma sum_exp_two_pi_I_mul_sub_div {χ : ℕ} (k ℓ : Fin χ) :
    ∑ j : Fin χ,
      Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * ((k.1 : ℂ) - (ℓ.1 : ℂ)) / (χ : ℂ)) =
      if k = ℓ then (χ : ℂ) else 0 := by
  have hχ_pos : 0 < χ := Fin.pos k
  have hχ_ne : (χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hχ_pos.ne'
  split_ifs with hkl
  · subst hkl
    simp
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) - (ℓ.1 : ℂ)) / (χ : ℂ))
    have hpow : ∀ j : Fin χ,
        Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * ((k.1 : ℂ) - (ℓ.1 : ℂ)) / (χ : ℂ)) =
          z ^ j.1 := by
      intro j
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hpow]
    have hsum : ∑ j : Fin χ, z ^ j.1 = ∑ j ∈ Finset.range χ, z ^ j := Fin.sum_univ_eq_sum_range _ _
    rw [hsum]
    have hz_pow : z ^ χ = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (χ : ℂ) * (2 * Real.pi * Complex.I * ((k.1 : ℂ) - (ℓ.1 : ℂ)) / (χ : ℂ)) =
          (((k.1 : ℤ) - (ℓ.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hχ_ne]
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨m, hm⟩ := hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((k.1 : ℂ) - (ℓ.1 : ℂ)) / (χ : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I) * (((k.1 : ℂ) - (ℓ.1 : ℂ)) / (χ : ℂ))
            = 2 * Real.pi * Complex.I * ((k.1 : ℂ) - (ℓ.1 : ℂ)) / (χ : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have hmul : ((k.1 : ℂ) - (ℓ.1 : ℂ)) = (m : ℂ) * (χ : ℂ) := by
        rwa [div_eq_iff hχ_ne] at hdiv
      have hint : ((k.1 : ℤ) - (ℓ.1 : ℤ)) = m * (χ : ℤ) := by
        exact_mod_cast hmul
      have hlt1 : (k.1 : ℤ) < χ := Int.ofNat_lt.mpr k.2
      have hlt2 : (ℓ.1 : ℤ) < χ := Int.ofNat_lt.mpr ℓ.2
      have hk0 : (0 : ℤ) ≤ k.1 := Int.natCast_nonneg _
      have hℓ0 : (0 : ℤ) ≤ ℓ.1 := Int.natCast_nonneg _
      have hm0 : m = 0 := by
        by_contra hm_ne
        rcases lt_or_gt_of_ne hm_ne with hm_lt | hm_gt
        · have : m * (χ : ℤ) ≤ -(χ : ℤ) := by nlinarith
          omega
        · have : (χ : ℤ) ≤ m * (χ : ℤ) := by nlinarith
          omega
      rw [hm0, zero_mul] at hint
      have : k.1 = ℓ.1 := by omega
      exact hkl (Fin.ext this)
    have hmul := geom_sum_mul z χ
    rw [hz_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hz_ne)

/-- Complex conjugation of a discrete Fourier phase `exp(2πi j k / χ)`. -/
lemma star_exp_two_pi_I_mul_div (χ : ℕ) (a b : ℕ) :
    star (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (χ : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (χ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

end RootOfUnity

section OperatorPinching

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Fourier-weighted operator `V_j = ∑_{k=0}^{χ-1} exp(2πi j k / χ) P_k` from Appendix E
(`main.tex:536`). -/
noncomputable def fourierPinchingOp {χ : ℕ} (P : Fin χ → (H →L[ℂ] H)) (j : Fin χ) : H →L[ℂ] H :=
  ∑ k : Fin χ, Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)) • P k

omit [CompleteSpace H] in
/-- At `j = 0`, `V_0 = ∑_k P_k` (`main.tex:563`). -/
lemma fourierPinchingOp_zero {χ : ℕ} (hχ : 0 < χ) (P : Fin χ → (H →L[ℂ] H)) :
    fourierPinchingOp P ⟨0, hχ⟩ = ∑ k : Fin χ, P k := by
  simp [fourierPinchingOp]

/-- Adjoint of `fourierPinchingOp P j`. -/
lemma adjoint_fourierPinchingOp {χ : ℕ} (P : Fin χ → (H →L[ℂ] H)) (j : Fin χ) :
    ContinuousLinearMap.adjoint (fourierPinchingOp P j) =
      ∑ k : Fin χ,
        Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ))) •
          ContinuousLinearMap.adjoint (P k) := by
  simp only [fourierPinchingOp, map_sum, map_smulₛₗ, ← Complex.star_def, star_exp_two_pi_I_mul_div]

/-- Fourier averaging identity (Appendix E, `main.tex:539-542`):
`∑_{j=0}^{χ-1} V_j ρ V_j† = χ ∑_{k=0}^{χ-1} P_k ρ P_k†`. -/
theorem sum_fourierPinchingOp_conj {χ : ℕ} (P : Fin χ → (H →L[ℂ] H)) (ρ : H →L[ℂ] H) :
    ∑ j : Fin χ,
        fourierPinchingOp P j ∘L ρ ∘L ContinuousLinearMap.adjoint (fourierPinchingOp P j) =
      (χ : ℂ) • ∑ k : Fin χ, P k ∘L ρ ∘L ContinuousLinearMap.adjoint (P k) := by
  change ∑ j : Fin χ,
      fourierPinchingOp P j * ρ * ContinuousLinearMap.adjoint (fourierPinchingOp P j) =
    (χ : ℂ) • ∑ k : Fin χ, P k * ρ * ContinuousLinearMap.adjoint (P k)
  simp_rw [adjoint_fourierPinchingOp, fourierPinchingOp, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∀ ℓ : Fin χ,
      ∑ j : Fin χ,
        (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (ℓ.1 : ℂ) / (χ : ℂ)))) •
          (P k * ρ * ContinuousLinearMap.adjoint (P ℓ)) =
        (if k = ℓ then (χ : ℂ) else 0) • (P k * ρ * ContinuousLinearMap.adjoint (P ℓ)) := by
    intro ℓ
    rw [← Finset.sum_smul]
    congr 1
    have hexp : ∀ j : Fin χ,
        Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (ℓ.1 : ℂ) / (χ : ℂ))) =
          Complex.exp
            (2 * Real.pi * Complex.I * (j.1 : ℂ) * ((k.1 : ℂ) - (ℓ.1 : ℂ)) / (χ : ℂ)) := by
      intro j
      rw [← Complex.exp_add]
      congr 1
      ring
    simp_rw [hexp]
    exact sum_exp_two_pi_I_mul_sub_div k ℓ
  simp_rw [hinner]
  rw [Finset.sum_eq_single k]
  · simp
  · intro ℓ _ hℓk
    simp [Ne.symm hℓk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- General operator pinching inequality (Appendix E, `main.tex:552-554`):
for any positive operator `ρ ≥ 0` and any finite family `P : Fin χ → B(H)`,
`(∑_k P_k) ρ (∑_k P_k)† ≤ χ ∑_k P_k ρ P_k†`. -/
theorem pinching_inequality_general {χ : ℕ} (P : Fin χ → (H →L[ℂ] H)) {ρ : H →L[ℂ] H}
    (hρ : ρ.IsPositive) :
    (∑ k : Fin χ, P k) ∘L ρ ∘L ContinuousLinearMap.adjoint (∑ k : Fin χ, P k) ≤
      (χ : ℂ) • ∑ k : Fin χ, P k ∘L ρ ∘L ContinuousLinearMap.adjoint (P k) := by
  by_cases hχ : χ = 0
  · subst hχ
    simp
  · have hχ_pos : 0 < χ := Nat.pos_of_ne_zero hχ
    let j0 : Fin χ := ⟨0, hχ_pos⟩
    have hV0 : fourierPinchingOp P j0 = ∑ k : Fin χ, P k := fourierPinchingOp_zero hχ_pos P
    rw [← hV0, ← sum_fourierPinchingOp_conj P ρ, ContinuousLinearMap.le_def]
    have hsplit : ∑ j : Fin χ,
          fourierPinchingOp P j ∘L ρ ∘L ContinuousLinearMap.adjoint (fourierPinchingOp P j) -
          fourierPinchingOp P j0 ∘L ρ ∘L ContinuousLinearMap.adjoint (fourierPinchingOp P j0) =
        ∑ j ∈ Finset.univ.erase j0,
          fourierPinchingOp P j ∘L ρ ∘L ContinuousLinearMap.adjoint (fourierPinchingOp P j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), add_sub_cancel_left]
    rw [hsplit]
    exact ContinuousLinearMap.isPositive_sum _ fun j _ ↦ hρ.conj_adjoint (fourierPinchingOp P j)

/-- Adjoint of the rank-one operator `|x⟩⟨y|` is `|y⟩⟨x|`. -/
lemma adjoint_rankOne (x y : H) :
    ContinuousLinearMap.adjoint (rankOne ℂ x y) = rankOne ℂ y x := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply, rankOne_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

/-- Left/right composition of `rankOne` with continuous linear maps:
`A ∘L |x⟩⟨y| ∘L B† = |A x⟩⟨B y|`. -/
lemma comp_rankOne_comp_adjoint (A B : H →L[ℂ] H) (x y : H) :
    A ∘L rankOne ℂ x y ∘L ContinuousLinearMap.adjoint B = rankOne ℂ (A x) (B y) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, rankOne_apply, map_smul,
    ContinuousLinearMap.adjoint_inner_right]

/-- Claim 4 (`lem:upperboundm`, `main.tex:244-250`, proof in Appendix E `main.tex:556-576`):
for a normalized superposition `|Ψ⟩ = ∑_j c_j |ψ_j⟩` of pairwise orthogonal unit states
`{|ψ_j⟩}` and projections `P_j = |ψ_j⟩⟨ψ_j|`,
`|Ψ⟩⟨Ψ| ≤ χ ∑_j P_j |Ψ⟩⟨Ψ| P_j = χ ∑_j p(j) |ψ_j⟩⟨ψ_j|`. -/
theorem pinching_inequality_pure_state {χ : ℕ} {c : Fin χ → ℂ} {ψ : Fin χ → H}
    (horth : Orthonormal ℂ ψ) (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) :
    let Ψ : H := ∑ j : Fin χ, c j • ψ j
    let P : Fin χ → (H →L[ℂ] H) := fun j ↦ rankOne ℂ (ψ j) (ψ j)
    rankOne ℂ Ψ Ψ ≤ (χ : ℂ) • ∑ j : Fin χ, P j ∘L rankOne ℂ Ψ Ψ ∘L P j ∧
      (χ : ℂ) • ∑ j : Fin χ, P j ∘L rankOne ℂ Ψ Ψ ∘L P j =
        (χ : ℂ) • ∑ j : Fin χ, (amplitudeWeight c j : ℂ) • P j := by
  intro Ψ P
  -- Step 1: Show `P_j` is self-adjoint and `∑_k P_k Ψ = Ψ` (i.e., `|Θ⟩ = 0`, `main.tex:563-575`).
  have hP_adj : ∀ j : Fin χ, ContinuousLinearMap.adjoint (P j) = P j :=
    fun j ↦ adjoint_rankOne (ψ j) (ψ j)
  have hinner_j : ∀ j : Fin χ, ⟪ψ j, Ψ⟫_ℂ = c j := by
    intro j
    simp only [Ψ, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single j]
    · simp [inner_self_eq_norm_sq_to_K, horth.1 j]
    · intro k _ hkj
      rw [horth.2 (Ne.symm hkj), mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hV0_Psi : (∑ k : Fin χ, P k) Ψ = Ψ := by
    simp only [FunLike.coe_sum, Finset.sum_apply, P, rankOne_apply, hinner_j, Ψ]
  -- Step 2: Apply the general pinching inequality to `ρ = |Ψ⟩⟨Ψ|`.
  have hpinch := pinching_inequality_general P (isPositive_rankOne_self Ψ)
  rw [comp_rankOne_comp_adjoint, hV0_Psi] at hpinch
  simp_rw [hP_adj] at hpinch
  -- Step 3: Evaluate `‖c‖₂^2 = ‖Ψ‖^2 = 1` and `P_j |Ψ⟩⟨Ψ| P_j = p(j) |ψ_j⟩⟨ψ_j|`.
  have hc_norm : coeffNormSq c = 1 := by
    have hsq : ⟪Ψ, Ψ⟫_ℂ = ∑ j : Fin χ, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [show Ψ = ∑ j : Fin χ, c j • ψ j from rfl]
      simp only [sum_inner, inner_smul_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hinner_j j, Complex.conj_mul', ← Complex.ofReal_pow]
    have hsq_real : ‖Ψ‖ ^ 2 = coeffNormSq c := by
      rw [coeffNormSq_eq_sum]
      have hψ_re : (⟪Ψ, Ψ⟫_ℂ).re = ‖Ψ‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) Ψ
      have hre := congrArg Complex.re hsq
      simpa [hψ_re, Complex.re_sum, ← Complex.ofReal_pow] using hre
    rw [← hsq_real, hΨ, one_pow]
  have hP_proj : ∀ j : Fin χ,
      P j ∘L rankOne ℂ Ψ Ψ ∘L P j = (amplitudeWeight c j : ℂ) • P j := by
    intro j
    rw [← hP_adj j, comp_rankOne_comp_adjoint, hP_adj j]
    simp only [P, rankOne_apply, hinner_j j]
    apply ContinuousLinearMap.ext
    intro v
    simp only [rankOne_apply, smul_apply, inner_smul_left, smul_smul, amplitudeWeight_eq_div,
      hc_norm, div_one]
    rw [mul_right_comm, Complex.conj_mul', ← Complex.ofReal_pow]
  refine ⟨hpinch, ?_⟩
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hP_proj j

end OperatorPinching

section OrthogonalizationAndRNBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω} [SigmaFinite lam]

/-- The lifted Hilbert space `H ⊗ ℂ^χ`, realized canonically as `PiLp 2 (fun _ : Fin χ ↦ H)`. -/
abbrev LiftedHilbert (H : Type*) (χ : ℕ) : Type _ :=
  PiLp 2 (fun _ : Fin χ ↦ H)

/-- The orthogonalized basis states `|ψ'_j⟩ = |ψ_j⟩ ⊗ |j⟩ ∈ H ⊗ ℂ^χ` (`main.tex:268`). -/
def liftedBasisState {χ : ℕ} (ψ : Fin χ → H) (j : Fin χ) : LiftedHilbert H χ :=
  WithLp.toLp 2 (Pi.single j (ψ j))

omit [CompleteSpace H] in
/-- The lifted basis states `{|ψ'_j⟩}` are orthonormal whenever each `|ψ_j⟩` has unit norm
(`main.tex:268`). -/
lemma orthonormal_liftedBasisState {χ : ℕ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1) :
    Orthonormal ℂ (liftedBasisState ψ) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  simp only [liftedBasisState, PiLp.inner_apply, Pi.single_apply]
  split_ifs with hjk
  · subst hjk
    rw [Finset.sum_eq_single j]
    · simp [inner_self_eq_norm_sq_to_K, hψ j]
    · intro i _ hij; simp [hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hjk]
    · simp [hij]

/-- The normalized lifted superposition `|Ψ'⟩ = (1 / ‖c‖₂) ∑_j c_j |ψ'_j⟩` (`main.tex:266`). -/
noncomputable def liftedSuperposition {χ : ℕ} (c : Fin χ → ℂ) (ψ : Fin χ → H) :
    LiftedHilbert H χ :=
  ∑ j : Fin χ, (c j / (Real.sqrt (coeffNormSq c) : ℂ)) • liftedBasisState ψ j

omit [CompleteSpace H] in
/-- The lifted superposition `|Ψ'⟩` has unit norm whenever `c ≠ 0` and each `|ψ_j⟩` has unit
norm. -/
lemma norm_liftedSuperposition {χ : ℕ} {c : Fin χ → ℂ} {ψ : Fin χ → H}
    (hc : c ≠ 0) (hψ : ∀ j, ‖ψ j‖ = 1) :
    ‖liftedSuperposition c ψ‖ = 1 := by
  have hpos : 0 < coeffNormSq c := coeffNormSq_pos_of_ne_zero hc
  have hsq : ‖liftedSuperposition c ψ‖ ^ 2 = 1 := by
    have horth := orthonormal_liftedBasisState hψ
    have hinner : ⟪liftedSuperposition c ψ, liftedSuperposition c ψ⟫_ℂ = 1 := by
      simp_rw [liftedSuperposition, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      have hdiag : ∀ j : Fin χ,
          ∑ k : Fin χ,
            (starRingEnd ℂ) (c j / (Real.sqrt (coeffNormSq c) : ℂ)) *
              (c k / (Real.sqrt (coeffNormSq c) : ℂ) *
                ⟪liftedBasisState ψ j, liftedBasisState ψ k⟫_ℂ) =
            ((‖c j‖ ^ 2 / coeffNormSq c : ℝ) : ℂ) := by
        intro j
        rw [Finset.sum_eq_single j]
        · have h1 : ⟪liftedBasisState ψ j, liftedBasisState ψ j⟫_ℂ = 1 := by
            simp [inner_self_eq_norm_sq_to_K, horth.1 j]
          rw [h1, mul_one, map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.conj_mul',
            ← Complex.ofReal_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le,
            Complex.ofReal_div]
        · intro k _ hkj
          rw [horth.2 (Ne.symm hkj), mul_zero, mul_zero]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      simp_rw [hdiag, ← Complex.ofReal_sum, ← Finset.sum_div]
      rw [← coeffNormSq_eq_sum c, div_self hpos.ne', Complex.ofReal_one]
    have hre : (⟪liftedSuperposition c ψ, liftedSuperposition c ψ⟫_ℂ).re =
        ‖liftedSuperposition c ψ‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (liftedSuperposition c ψ)
    rw [← hre, hinner, Complex.one_re]
  nlinarith [norm_nonneg (liftedSuperposition c ψ)]

omit [CompleteSpace H] in
/-- Eq. (`eq:qjprime`, `main.tex:271`): the lifted amplitude weights `p'(j) = |⟨ψ'_j, Ψ'⟩|^2`
agree with `p(j) = |c_j|^2 / ‖c‖₂^2`. -/
theorem lifted_amplitude_eq {χ : ℕ} {c : Fin χ → ℂ} {ψ : Fin χ → H}
    (hc : c ≠ 0) (hψ : ∀ j, ‖ψ j‖ = 1) (j : Fin χ) :
    ‖⟪liftedBasisState ψ j, liftedSuperposition c ψ⟫_ℂ‖ ^ 2 = amplitudeWeight c j := by
  have hpos : 0 < coeffNormSq c := coeffNormSq_pos_of_ne_zero hc
  have horth := orthonormal_liftedBasisState hψ
  have hval : ⟪liftedBasisState ψ j, liftedSuperposition c ψ⟫_ℂ =
      c j / (Real.sqrt (coeffNormSq c) : ℂ) := by
    simp only [liftedSuperposition, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single j]
    · simp [inner_self_eq_norm_sq_to_K, horth.1 j]
    · intro k _ hkj; rw [horth.2 (Ne.symm hkj), mul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hval, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt hpos.le, amplitudeWeight_eq_div]

/-- The bounded linear projection `v ↦ (1 / √χ) ∑_j exp(-2πi j k / χ) v_j` from `H ⊗ ℂ^χ` to `H`,
representing contraction with the `k`-th Fourier basis vector `⟨k̂|` (`main.tex:264`). -/
noncomputable def fourierContract {χ : ℕ} (k : Fin χ) : LiftedHilbert H χ →L[ℂ] H :=
  ∑ j : Fin χ,
    ((Real.sqrt (χ : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)))) •
      (PiLp.proj 2 (fun _ : Fin χ ↦ H) j)

omit [CompleteSpace H] in
lemma fourierContract_apply {χ : ℕ} (k : Fin χ) (v : LiftedHilbert H χ) :
    fourierContract k v =
      ∑ j : Fin χ,
        ((Real.sqrt (χ : ℝ) : ℂ)⁻¹ *
          Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)))) • v j := by
  simp [fourierContract]

omit [CompleteSpace H] in
/-- Evaluating `fourierContract k` on a lifted basis vector `|ψ'_j⟩`. -/
lemma fourierContract_liftedBasisState {χ : ℕ} (ψ : Fin χ → H) (k j : Fin χ) :
    fourierContract k (liftedBasisState ψ j) =
      ((Real.sqrt (χ : ℝ) : ℂ)⁻¹ *
        Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)))) • ψ j := by
  classical
  rw [fourierContract_apply]
  rw [Finset.sum_eq_single j]
  · simp [liftedBasisState]
  · intro i _ hij
    have h0 : liftedBasisState ψ j i = 0 := by
      simp [liftedBasisState, hij]
    rw [h0, smul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

omit [CompleteSpace H] in
/-- Evaluating `fourierContract 0` on the lifted superposition `|Ψ'⟩` recovers
`(χ ‖c‖₂^2)^{-1/2} |Ψ⟩` (`main.tex:283`). -/
lemma fourierContract_zero_liftedSuperposition {χ : ℕ} (hχ : 0 < χ) (c : Fin χ → ℂ)
    (ψ : Fin χ → H) :
    fourierContract ⟨0, hχ⟩ (liftedSuperposition c ψ) =
      ((Real.sqrt (χ : ℝ) : ℂ)⁻¹ * (Real.sqrt (coeffNormSq c) : ℂ)⁻¹) •
        (∑ j : Fin χ, c j • ψ j) := by
  simp only [liftedSuperposition, map_sum, map_smul, fourierContract_liftedBasisState,
    Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

/-- The lifted positive operator `Q'(x, k) = Q(x) ⊗ |k̂⟩⟨k̂|` on `H ⊗ ℂ^χ`, realized as
`fourierContract k† ∘L Q(x) ∘L fourierContract k` (`main.tex:277`). -/
noncomputable def liftedDensityOp {χ : ℕ} (T : H →L[ℂ] H) (k : Fin χ) :
    LiftedHilbert H χ →L[ℂ] LiftedHilbert H χ :=
  ContinuousLinearMap.adjoint (fourierContract k) ∘L T ∘L fourierContract k

lemma liftedDensityOp_isPositive {χ : ℕ} {T : H →L[ℂ] H} (hT : T.IsPositive) (k : Fin χ) :
    (liftedDensityOp T k).IsPositive :=
  hT.adjoint_conj (fourierContract k)

lemma inner_liftedDensityOp {χ : ℕ} (T : H →L[ℂ] H) (k : Fin χ) (u v : LiftedHilbert H χ) :
    ⟪u, liftedDensityOp T k v⟫_ℂ = ⟪fourierContract k u, T (fourierContract k v)⟫_ℂ := by
  simp only [liftedDensityOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- Summing `liftedDensityOp T k` over all `k : Fin χ` yields the diagonal operator `T ⊗ I`. -/
lemma sum_liftedDensityOp_inner {χ : ℕ} (T : H →L[ℂ] H) (u v : LiftedHilbert H χ) :
    ∑ k : Fin χ, ⟪u, liftedDensityOp T k v⟫_ℂ = ∑ j : Fin χ, ⟪u j, T (v j)⟫_ℂ := by
  by_cases hχ : χ = 0
  · subst hχ; simp
  have hχ_pos : 0 < χ := Nat.pos_of_ne_zero hχ
  have hχ_ne : (χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hχ
  simp_rw [inner_liftedDensityOp, fourierContract_apply, map_sum, map_smul, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, map_mul, map_inv₀, Complex.conj_ofReal]
  have hconj : ∀ (j k : Fin χ),
      (starRingEnd ℂ)
        (Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)))) =
      Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)) := by
    intro j k
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast]
    ring
  simp_rw [hconj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ ℓ : Fin χ,
      ∑ k : Fin χ,
        ((Real.sqrt (χ : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ))) *
          (((Real.sqrt (χ : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (ℓ.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)))) *
            ⟪u j, T (v ℓ)⟫_ℂ) =
        (if j = ℓ then (1 : ℂ) else 0) * ⟪u j, T (v ℓ)⟫_ℂ := by
    intro ℓ
    have hfac : ∀ k : Fin χ,
        ((Real.sqrt (χ : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ))) *
          (((Real.sqrt (χ : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (ℓ.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)))) *
            ⟪u j, T (v ℓ)⟫_ℂ) =
          ((χ : ℂ)⁻¹ *
            Complex.exp
              (2 * Real.pi * Complex.I * (k.1 : ℂ) * ((j.1 : ℂ) - (ℓ.1 : ℂ)) / (χ : ℂ))) *
            ⟪u j, T (v ℓ)⟫_ℂ := by
      intro k
      have hsq : (Real.sqrt (χ : ℝ) : ℂ)⁻¹ * (Real.sqrt (χ : ℝ) : ℂ)⁻¹ = (χ : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg χ),
          Complex.ofReal_natCast]
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (ℓ.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ))) =
          Complex.exp
            (2 * Real.pi * Complex.I * (k.1 : ℂ) * ((j.1 : ℂ) - (ℓ.1 : ℂ)) / (χ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc ((Real.sqrt (χ : ℝ) : ℂ)⁻¹ *
              Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ))) *
            (((Real.sqrt (χ : ℝ) : ℂ)⁻¹ *
              Complex.exp (-(2 * Real.pi * Complex.I * (ℓ.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)))) *
              ⟪u j, T (v ℓ)⟫_ℂ)
          = (((Real.sqrt (χ : ℝ) : ℂ)⁻¹ * (Real.sqrt (χ : ℝ) : ℂ)⁻¹) *
              (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (ℓ.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ))))) *
              ⟪u j, T (v ℓ)⟫_ℂ := by ring
        _ = _ := by rw [hsq, hexp]
    simp_rw [hfac, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_exp_two_pi_I_mul_sub_div j ℓ]
    split_ifs <;> simp [hχ_ne]
  simp_rw [hinner]
  rw [Finset.sum_eq_single j]
  · simp
  · intro ℓ _ hℓj; simp [Ne.symm hℓj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Decomposition of `(lam.prod Measure.count).restrict S` as a finite sum over `k : Fin χ` of
pushforwards of slice restrictions. -/
private lemma prod_count_restrict_eq_sum {χ : ℕ} (lam : Measure Ω)
    {S : Set (Ω × Fin χ)} (hS : MeasurableSet S) :
    (lam.prod (Measure.count : Measure (Fin χ))).restrict S =
      ∑ k : Fin χ, (lam.restrict ((Prod.mk · k) ⁻¹' S)).map (fun x ↦ (x, k)) := by
  ext T hT
  rw [Measure.restrict_apply hT, finset_sum_measure_apply _ _ hT,
    Measure.prod_apply (hT.inter hS)]
  have hslice : ∀ x : Ω,
      (Measure.count : Measure (Fin χ)) (Prod.mk x ⁻¹' (T ∩ S)) =
        ∑ k : Fin χ, ((Prod.mk · k) ⁻¹' (T ∩ S)).indicator (1 : Ω → ℝ≥0∞) x := by
    intro x
    classical
    rw [Measure.count_apply MeasurableSet.of_discrete]
    have hfin : (Prod.mk x ⁻¹' (T ∩ S)).encard =
        ((Finset.univ.filter (fun k : Fin χ ↦ (x, k) ∈ T ∩ S)).card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      congr 1
      ext k
      simp
    rw [hfin, ENat.toENNReal_coe, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : (x, k) ∈ T ∧ (x, k) ∈ S <;> simp [Set.indicator, hk]
  simp_rw [hslice]
  have hsum_lint : ∀ (s : Finset (Fin χ)),
      ∫⁻ x, ∑ k ∈ s, ((Prod.mk · k) ⁻¹' (T ∩ S)).indicator (1 : Ω → ℝ≥0∞) x ∂lam =
        ∑ k ∈ s, ∫⁻ x, ((Prod.mk · k) ⁻¹' (T ∩ S)).indicator (1 : Ω → ℝ≥0∞) x ∂lam := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hma : Measurable (fun x : Ω ↦
          ((Prod.mk · a) ⁻¹' (T ∩ S)).indicator (1 : Ω → ℝ≥0∞) x) :=
        measurable_const.indicator ((hT.inter hS).preimage measurable_prodMk_right)
      rw [lintegral_add_left hma, ih]
  rw [hsum_lint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.map_apply measurable_prodMk_right hT,
    Measure.restrict_apply (hT.preimage measurable_prodMk_right),
    lintegral_indicator ((hT.inter hS).preimage measurable_prodMk_right)]
  simp [Set.preimage_inter]

private lemma integrable_finset_sum_measure_of {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {f : α → E} {s : Finset ι} {μ : ι → Measure α}
    (h : ∀ i ∈ s, Integrable f (μ i)) : Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact integrable_add_measure.mpr
      ⟨h a (Finset.mem_insert_self a s), ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩

private lemma integral_finset_sum_measure_of {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {s : Finset ι} {μ : ι → Measure α}
    (h : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hrest : Integrable f (∑ i ∈ s, μ i) :=
      integrable_finset_sum_measure_of fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [integral_add_measure (h a (Finset.mem_insert_self a s)) hrest,
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- The product decomposable POVM `M'` on `(Ω × Fin χ, λ × count)` acting on `H ⊗ ℂ^χ` with
operator density `Q'(x, k) = Q(x) ⊗ |k̂⟩⟨k̂|` (`main.tex:275-278`). -/
noncomputable def liftedDecomposablePOVM (M : DecomposablePOVM H Ω lam) (χ : ℕ) :
    DecomposablePOVM (LiftedHilbert H χ) (Ω × Fin χ) (lam.prod Measure.count) where
  effect S := ∑ k : Fin χ, liftedDensityOp (M.effect ((Prod.mk · k) ⁻¹' S)) k
  effect_isPositive S hS := by
    refine ContinuousLinearMap.isPositive_sum _ fun k _ ↦ ?_
    exact liftedDensityOp_isPositive (M.effect_isPositive _ (hS.preimage measurable_prodMk_right)) k
  effect_empty := by
    simp [liftedDensityOp, M.effect_empty]
  effect_univ := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Set.preimage_univ,
      M.effect_univ, one_apply_eq_self]
    rw [sum_liftedDensityOp_inner 1 u v]
    simp [PiLp.inner_apply]
  effect_iUnion f hf hdisj u v := by
    have hpre_meas : ∀ (k : Fin χ) (n : ℕ), MeasurableSet ((Prod.mk · k) ⁻¹' f n) :=
      fun k n ↦ (hf n).preimage measurable_prodMk_right
    have hpre_disj : ∀ k : Fin χ,
        Pairwise (Function.onFun Disjoint fun n ↦ (Prod.mk · k) ⁻¹' f n) := by
      intro k i j hij
      exact (hdisj hij).preimage (Prod.mk · k)
    have hterm : ∀ k : Fin χ,
        HasSum (fun n ↦ ⟪u, liftedDensityOp (M.effect ((Prod.mk · k) ⁻¹' f n)) k v⟫_ℂ)
          ⟪u, liftedDensityOp (M.effect ((Prod.mk · k) ⁻¹' (⋃ n, f n))) k v⟫_ℂ := by
      intro k
      simp_rw [inner_liftedDensityOp]
      rw [Set.preimage_iUnion]
      exact M.effect_iUnion _ (hpre_meas k) (hpre_disj k)
        (fourierContract k u) (fourierContract k v)
    simpa only [FunLike.coe_sum, Finset.sum_apply, inner_sum] using
      hasSum_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  density p := liftedDensityOp (M.density p.1) p.2
  density_isPositive p := liftedDensityOp_isPositive (M.density_isPositive p.1) p.2
  density_weaklyMeasurable u v := by
    classical
    have hfun : (fun p : Ω × Fin χ ↦ ⟪u, liftedDensityOp (M.density p.1) p.2 v⟫_ℂ) =
        fun p ↦ ∑ k : Fin χ,
          if p.2 = k then ⟪fourierContract k u, M.density p.1 (fourierContract k v)⟫_ℂ else 0 := by
      ext ⟨x, k⟩
      rw [inner_liftedDensityOp, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rw [hfun]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        ((M.density_weaklyMeasurable (fourierContract k u) (fourierContract k v)).comp
          measurable_fst)
        measurable_const
  effect_eq_integral S hS u v := by
    set g : Ω × Fin χ → ℂ := fun p ↦ ⟪u, liftedDensityOp (M.density p.1) p.2 v⟫_ℂ
    have hg_meas : Measurable g := by
      classical
      have hfun : g = fun p ↦ ∑ k : Fin χ,
            if p.2 = k then
              ⟪fourierContract k u, M.density p.1 (fourierContract k v)⟫_ℂ
            else 0 := by
        ext ⟨x, k⟩
        simp only [g, inner_liftedDensityOp]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      rw [hfun]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
          ((M.density_weaklyMeasurable (fourierContract k u) (fourierContract k v)).comp
            measurable_fst)
          measurable_const
    have hterm_int : ∀ k : Fin χ,
        Integrable g ((lam.restrict ((Prod.mk · k) ⁻¹' S)).map (fun x ↦ (x, k))) := by
      intro k
      rw [integrable_map_measure hg_meas.aestronglyMeasurable measurable_prodMk_right.aemeasurable]
      have hcomp : g ∘ (fun x ↦ (x, k)) =
          fun x ↦ ⟪fourierContract k u, M.density x (fourierContract k v)⟫_ℂ := by
        ext x
        exact inner_liftedDensityOp (M.density x) k u v
      rw [hcomp]
      exact (M.effect_eq_integral _ (hS.preimage measurable_prodMk_right)
        (fourierContract k u) (fourierContract k v)).1
    have hint : IntegrableOn g S (lam.prod Measure.count) := by
      rw [IntegrableOn, prod_count_restrict_eq_sum lam hS]
      exact integrable_finset_sum_measure_of fun k _ ↦ hterm_int k
    refine ⟨hint, ?_⟩
    rw [prod_count_restrict_eq_sum lam hS,
      integral_finset_sum_measure_of (fun k _ ↦ hterm_int k)]
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_map measurable_prodMk_right.aemeasurable hg_meas.aestronglyMeasurable,
      inner_liftedDensityOp]
    simp_rw [g, inner_liftedDensityOp]
    exact (M.effect_eq_integral _ (hS.preimage measurable_prodMk_right)
      (fourierContract k u) (fourierContract k v)).2

/-- Eq. (`eq:pjprime`, `main.tex:279`):
`f^{M'}_{ψ'_j}(x, k) = (1 / χ) f^M_{ψ_j}(x)` for all `j, k : Fin χ` and `x ∈ Ω`. -/
theorem lifted_outcomeDensity_basis (M : DecomposablePOVM H Ω lam) {χ : ℕ} (ψ : Fin χ → H)
    (j k : Fin χ) (x : Ω) :
    (liftedDecomposablePOVM M χ).outcomeDensity (liftedBasisState ψ j) (x, k) =
      (χ : ℝ)⁻¹ * M.outcomeDensity (ψ j) x := by
  simp only [DecomposablePOVM.outcomeDensity_eq, liftedDecomposablePOVM, inner_liftedDensityOp,
    fourierContract_liftedBasisState, map_smul, inner_smul_left, inner_smul_right]
  set z : ℂ :=
    (Real.sqrt (χ : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)))
  have hnorm : (starRingEnd ℂ) z * z = (((χ : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    congr 1
    simp only [z, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hexp_norm :
        ‖Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ))).re = 0 := by
        have : -(2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)) =
            ((-2 * Real.pi * (j.1 : ℝ) * (k.1 : ℝ) / (χ : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this]
        simp
      rw [hre, Real.exp_zero]
    rw [hexp_norm, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg χ)]
  rw [← mul_assoc, mul_comm z ((starRingEnd ℂ) z), hnorm, Complex.re_ofReal_mul]

/-- Eq. (`main.tex:283`):
`f^{M'}_{Ψ'}(x, 0) = f^M_Ψ(x) / (χ ‖c‖₂^2)`. -/
theorem lifted_outcomeDensity_superposition (M : DecomposablePOVM H Ω lam) {χ : ℕ} (hχ : 0 < χ)
    {c : Fin χ → ℂ} (hc : c ≠ 0) (ψ : Fin χ → H) (x : Ω) :
    (liftedDecomposablePOVM M χ).outcomeDensity (liftedSuperposition c ψ) (x, ⟨0, hχ⟩) =
      M.outcomeDensity (∑ j : Fin χ, c j • ψ j) x / ((χ : ℝ) * coeffNormSq c) := by
  have hpos : 0 < coeffNormSq c := coeffNormSq_pos_of_ne_zero hc
  simp only [DecomposablePOVM.outcomeDensity_eq, liftedDecomposablePOVM, inner_liftedDensityOp,
    fourierContract_zero_liftedSuperposition, map_smul, inner_smul_left, inner_smul_right]
  set r : ℝ := (Real.sqrt (χ : ℝ))⁻¹ * (Real.sqrt (coeffNormSq c))⁻¹
  have hr : ((Real.sqrt (χ : ℝ) : ℂ)⁻¹ * (Real.sqrt (coeffNormSq c) : ℂ)⁻¹) = (r : ℂ) := by
    simp [r]
  rw [hr, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have hsq : r * r = ((χ : ℝ) * coeffNormSq c)⁻¹ := by
    simp only [r]
    rw [mul_mul_mul_comm, ← mul_inv, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg χ), Real.mul_self_sqrt hpos.le, mul_inv]
  rw [hsq, div_eq_inv_mul]

/-- Pointwise density inequality (`eq:pdensityfncts`, `main.tex:254`):
for any decomposable POVM `M` and normalized superposition `Ψ = ∑_j c_j ψ_j` of unit states
(not necessarily pairwise orthogonal),
`f^M_Ψ(x) ≤ χ ‖c‖₂^2 ∑_{j=0}^{χ-1} p(j) f^M_{ψ_j}(x)` for every `x ∈ Ω`. -/
theorem outcomeDensity_le_mul_mixtureDensity (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) (x : Ω) :
    M.outcomeDensity (∑ j : Fin χ, c j • ψ j) x ≤
      (χ : ℝ) * coeffNormSq c * mixtureDensity M c ψ x := by
  have hc : c ≠ 0 := coeff_ne_zero_of_norm_superposition_eq_one hΨ
  have hχ_pos : 0 < χ := by
    by_contra h0
    have hχ0 : χ = 0 := by omega
    subst hχ0
    exact hc (Subsingleton.elim _ _)
  have hc_pos : 0 < coeffNormSq c := coeffNormSq_pos_of_ne_zero hc
  have hK_pos : 0 < (χ : ℝ) * coeffNormSq c := mul_pos (Nat.cast_pos.mpr hχ_pos) hc_pos
  let c' : Fin χ → ℂ := fun j ↦ c j / (Real.sqrt (coeffNormSq c) : ℂ)
  have hQ0_pos : ((liftedDecomposablePOVM M χ).density (x, ⟨0, hχ_pos⟩)).IsPositive :=
    (liftedDecomposablePOVM M χ).density_isPositive (x, ⟨0, hχ_pos⟩)
  set T := (liftedDecomposablePOVM M χ).density (x, ⟨0, hχ_pos⟩)
  let w : Fin χ → LiftedHilbert H χ := fun k ↦ c' k • liftedBasisState ψ k
  let s : Fin χ → LiftedHilbert H χ := fun j ↦
    ∑ k : Fin χ,
      Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)) • w k
  have hsum_s : ∑ j : Fin χ, ⟪s j, T (s j)⟫_ℂ = (χ : ℂ) * ∑ k : Fin χ, ⟪w k, T (w k)⟫_ℂ := by
    simp only [s, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      ← Complex.star_def, star_exp_two_pi_I_mul_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkl : ∀ ℓ : Fin χ,
        ∑ j : Fin χ,
          Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (ℓ.1 : ℂ) / (χ : ℂ))) *
              ⟪w ℓ, T (w k)⟫_ℂ) =
          (if k = ℓ then (χ : ℂ) else 0) * ⟪w ℓ, T (w k)⟫_ℂ := by
      intro ℓ
      have hmul : ∀ j : Fin χ,
          Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (χ : ℂ)) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (ℓ.1 : ℂ) / (χ : ℂ))) *
              ⟪w ℓ, T (w k)⟫_ℂ) =
            Complex.exp
              (2 * Real.pi * Complex.I * (j.1 : ℂ) * ((k.1 : ℂ) - (ℓ.1 : ℂ)) / (χ : ℂ)) *
              ⟪w ℓ, T (w k)⟫_ℂ := by
        intro j
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; ring
      simp_rw [hmul, ← Finset.sum_mul, sum_exp_two_pi_I_mul_sub_div k ℓ]
    simp_rw [hkl]
    rw [Finset.sum_eq_single k]
    · simp
    · intro ℓ _ hℓk; simp [Ne.symm hℓk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hs0 : s ⟨0, hχ_pos⟩ = liftedSuperposition c ψ := by
    simp [s, w, c', liftedSuperposition]
  have hle_re : (⟪liftedSuperposition c ψ, T (liftedSuperposition c ψ)⟫_ℂ).re ≤
      (χ : ℝ) * ∑ k : Fin χ, amplitudeWeight c k *
        (⟪liftedBasisState ψ k, T (liftedBasisState ψ k)⟫_ℂ).re := by
    have hre_sum : ∑ j : Fin χ, (⟪s j, T (s j)⟫_ℂ).re =
        (χ : ℝ) * ∑ k : Fin χ, (⟪w k, T (w k)⟫_ℂ).re := by
      have h := congrArg Complex.re hsum_s
      simpa [Complex.re_sum, Complex.re_ofReal_mul] using h
    have hterm_le : (⟪s ⟨0, hχ_pos⟩, T (s ⟨0, hχ_pos⟩)⟫_ℂ).re ≤
        ∑ j : Fin χ, (⟪s j, T (s j)⟫_ℂ).re :=
      Finset.single_le_sum (fun j _ ↦ hQ0_pos.re_inner_nonneg_right (s j))
        (Finset.mem_univ (⟨0, hχ_pos⟩ : Fin χ))
    rw [hs0, hre_sum] at hterm_le
    refine hterm_le.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    rw [mul_comm (c' k), Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    congr 1
    simp only [c', norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt hc_pos.le, amplitudeWeight_eq_div]
  -- Now translate via Eqs. (283) and (279) (`lifted_outcomeDensity_superposition` & `_basis`).
  have hstep1 :
      M.outcomeDensity (∑ j : Fin χ, c j • ψ j) x / ((χ : ℝ) * coeffNormSq c) ≤
        (χ : ℝ) * ∑ k : Fin χ, amplitudeWeight c k * ((χ : ℝ)⁻¹ * M.outcomeDensity (ψ k) x) := by
    rw [← lifted_outcomeDensity_superposition M hχ_pos hc ψ x]
    have hbas : ∀ k : Fin χ,
        (χ : ℝ)⁻¹ * M.outcomeDensity (ψ k) x =
          (liftedDecomposablePOVM M χ).outcomeDensity (liftedBasisState ψ k) (x, ⟨0, hχ_pos⟩) :=
      fun k ↦ (lifted_outcomeDensity_basis M ψ k ⟨0, hχ_pos⟩ x).symm
    simp_rw [hbas, DecomposablePOVM.outcomeDensity_eq]
    exact hle_re
  have hrhs : (χ : ℝ) * ∑ k : Fin χ, amplitudeWeight c k * ((χ : ℝ)⁻¹ * M.outcomeDensity (ψ k) x) =
      mixtureDensity M c ψ x := by
    rw [mixtureDensity_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hχ_ne_r : (χ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hχ_pos.ne'
    field_simp [hχ_ne_r]
  rw [hrhs, div_le_iff₀ hK_pos] at hstep1
  linarith [mul_comm (mixtureDensity M c ψ x) ((χ : ℝ) * coeffNormSq c)]

/-- Pointwise Radon-Nikodym density ratio bound (Lemma 3 / `lem:upperbound-dist`, `eq:ineqaux`,
`main.tex:234-242`): for every `x ∈ Ω`, `f^M_Ψ(x) / f_{μ̄}(x) ≤ χ ‖c‖₂^2`. -/
theorem outcomeDensity_div_mixtureDensity_le (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) (x : Ω) :
    M.outcomeDensity (∑ j : Fin χ, c j • ψ j) x / mixtureDensity M c ψ x ≤
      (χ : ℝ) * coeffNormSq c := by
  have hle := outcomeDensity_le_mul_mixtureDensity M hψ hΨ x
  have hnonneg := mixtureDensity_nonneg M c ψ x
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [← h0, div_zero]
    exact mul_nonneg (Nat.cast_nonneg χ) (coeffNormSq_nonneg c)
  · exact (div_le_iff₀ hpos).mpr
      (by linarith [mul_comm ((χ : ℝ) * coeffNormSq c) (mixtureDensity M c ψ x)])

/-- Measure domination `μ^M_Ψ ≤ (χ ‖c‖₂^2) • μ̄` (Lemma 3 / `lem:upperbound-dist`). -/
theorem outcomeMeasure_le_mul_mixtureMeasure (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) :
    M.toPOVM.outcomeMeasure (∑ j : Fin χ, c j • ψ j) ≤
      ENNReal.ofReal ((χ : ℝ) * coeffNormSq c) • mixtureMeasure M.toPOVM c ψ := by
  rw [Measure.le_iff]
  intro X hX
  rw [M.outcomeMeasure_eq_withDensity, mixtureMeasure_eq_withDensity,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, withDensity_apply _ hX, withDensity_apply _ hX,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono_ae' hX (ae_of_all _ fun x _ ↦ ?_)
  rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg χ) (coeffNormSq_nonneg c))]
  exact ENNReal.ofReal_le_ofReal (outcomeDensity_le_mul_mixtureDensity M hψ hΨ x)

/-- Absolute continuity `μ^M_Ψ ≪ μ̄`. -/
theorem outcomeMeasure_absolutelyContinuous_mixtureMeasure (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) :
    M.toPOVM.outcomeMeasure (∑ j : Fin χ, c j • ψ j) ≪ mixtureMeasure M.toPOVM c ψ :=
  Measure.absolutelyContinuous_of_le_smul (outcomeMeasure_le_mul_mixtureMeasure M hψ hΨ)

/-- Lemma 3 (`lem:upperbound-dist`, `eq:ineqaux`, `main.tex:234-242`):
the Radon-Nikodym derivative `dμ^M_Ψ / dμ̄` is bounded by `χ ‖c‖₂^2` `μ̄`-almost everywhere. -/
theorem rnDeriv_outcomeMeasure_mixtureMeasure_le (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) :
    ∀ᵐ x ∂(mixtureMeasure M.toPOVM c ψ),
      (M.toPOVM.outcomeMeasure (∑ j : Fin χ, c j • ψ j)).rnDeriv (mixtureMeasure M.toPOVM c ψ) x ≤
        ENNReal.ofReal ((χ : ℝ) * coeffNormSq c) := by
  have hc : c ≠ 0 := coeff_ne_zero_of_norm_superposition_eq_one hΨ
  have : IsProbabilityMeasure (mixtureMeasure M.toPOVM c ψ) :=
    mixtureMeasure_isProbabilityMeasure M.toPOVM hc hψ
  exact rnDeriv_le_of_le_smul (outcomeMeasure_le_mul_mixtureMeasure M hψ hΨ)

end OrthogonalizationAndRNBound

end Papers.arxiv_2501_17071
