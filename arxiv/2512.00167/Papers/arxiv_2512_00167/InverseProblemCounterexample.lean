module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Residual-Weighted
   Decomposition of Positive Operators", arXiv:2512.00167, https://arxiv.org/abs/2512.00167v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00167.InverseProblem
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import PaperLib.Analysis.PositiveTrace
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Infinite-Dimensional Non-Closed-Range Counterexample for Theorem 3.5

Constructs an explicit injective trace-class positive diagonal operator `R₀` on `ℓ²(ℕ, ℂ)` and a
unit-vector sequence `u` satisfying `u n ∈ supportSubspace (residualSeq R₀ u n)` and
`residualSeq R₀ u n ≠ 0` for all `n`, while `residualVec R₀ u 0 ∉ (moorePenrosePMap R₀).domain`
and `R₀.range` is not closed, under standard Lean axioms.

Corresponds to `residual-1.tex`, Section 3.1,
and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_00167

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace lp ComplexOrder

section NonClosedRangeCounterexample

private lemma posSqrt_comm_of_isStarProjection_comm {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {T Q : H →L[𝕜] H} (hT : 0 ≤ T) (hQ : IsStarProjection Q) (hcomm : T ∘L Q = Q ∘L T) :
    T.posSqrt ∘L Q = Q ∘L T.posSqrt := by
  let U : H →L[𝕜] H := (2 : 𝕜) • Q - 1
  have hQQ : Q ∘L Q = Q := hQ.isIdempotentElem.eq
  have hU_sq : U ∘L U = 1 := by
    ext x
    have hQQx : Q (Q x) = Q x := congr($hQQ x)
    simp only [U, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      one_apply_eq_self, map_sub, map_smul, hQQx]
    module
  have hU_pow : U ^ 2 = 1 := by rw [sq]; exact hU_sq
  have hU_sa : IsSelfAdjoint U := by simp [IsSelfAdjoint, U, hQ.isSelfAdjoint.star_eq]
  have hU_iso : Isometry U := by
    rw [U.isometry_iff_adjoint_comp_self, hU_sa.adjoint_eq]; exact hU_sq
  let e : H ≃ₗᵢ[𝕜] H := U.linearIsometryEquivOfPowEqOne hU_iso (by decide : 1 ≤ 2) hU_pow
  have he : (e : H →L[𝕜] H) = U := by ext x; rfl
  have he_symm : (e.symm : H →L[𝕜] H) = U := by
    ext x; change (U ^ (2 - 1)) x = U x; simp
  have hTU : T ∘L U = U ∘L T := by
    ext x; have hcx : T (Q x) = Q (T x) := congr($hcomm x)
    simp only [U, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      one_apply_eq_self, map_sub, map_smul, hcx]
  have hconjT : (e : H →L[𝕜] H) ∘L T ∘L (e.symm : H →L[𝕜] H) = T := by
    rw [he, he_symm, ← ContinuousLinearMap.comp_assoc, ← hTU, ContinuousLinearMap.comp_assoc,
      hU_sq]
    ext x; simp
  have hsqrt_conj := ContinuousLinearMap.posSqrt_conj e hT
  rw [hconjT, he, he_symm] at hsqrt_conj
  have hsqrt_U : T.posSqrt ∘L U = U ∘L T.posSqrt := by
    calc T.posSqrt ∘L U = (U ∘L T.posSqrt ∘L U) ∘L U := by rw [← hsqrt_conj]
      _ = U ∘L T.posSqrt ∘L (U ∘L U) := by simp only [ContinuousLinearMap.comp_assoc]
      _ = U ∘L T.posSqrt := by rw [hU_sq]; ext x; simp
  ext x
  have hx := congr($hsqrt_U x)
  simp only [U, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    one_apply_eq_self, map_sub, map_smul] at hx
  exact smul_right_injective H (two_ne_zero : (2 : 𝕜) ≠ 0) (sub_left_injective hx)

private lemma nat_sq_le_two_mul_pow (k : ℕ) : (k + 1) ^ 2 ≤ 2 * 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | m
    · decide
    · decide
    · have hid : (m + 4) ^ 2 + (m ^ 2 + 4 * m + 2) = 2 * (m + 3) ^ 2 := by ring
      have hstep : (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := by omega
      calc (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := hstep
        _ ≤ 2 * (2 * 2 ^ (m + 3)) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (m + 4) := by ring

private noncomputable def erratumDiagReal (i : ℕ) : ℝ :=
  if i % 2 = 0 then (((i / 2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ else (2⁻¹ : ℝ) ^ (i / 2 + 1)

private noncomputable def erratumDiagSqrtReal (i : ℕ) : ℝ :=
  if i % 2 = 0 then ((i / 2 + 1 : ℕ) : ℝ)⁻¹ else Real.sqrt ((2⁻¹ : ℝ) ^ (i / 2 + 1))

private lemma erratumDiagReal_pos (i : ℕ) : 0 < erratumDiagReal i := by
  unfold erratumDiagReal; split_ifs <;> positivity

private lemma erratumDiagReal_le_one (i : ℕ) : erratumDiagReal i ≤ 1 := by
  unfold erratumDiagReal; split_ifs
  · have hge : (1 : ℝ) ≤ ((i / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (i / 2)
    exact inv_le_one_of_one_le₀ (by nlinarith)
  · exact pow_le_one₀ (by positivity) (by norm_num)

private lemma erratumDiagSqrtReal_nonneg (i : ℕ) : 0 ≤ erratumDiagSqrtReal i := by
  unfold erratumDiagSqrtReal; split_ifs
  · positivity
  · exact Real.sqrt_nonneg _

private lemma erratumDiagSqrtReal_le_one (i : ℕ) : erratumDiagSqrtReal i ≤ 1 := by
  unfold erratumDiagSqrtReal; split_ifs
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos (i / 2))
  · exact Real.sqrt_le_one.mpr (pow_le_one₀ (by positivity) (by norm_num))

private lemma erratumDiagSqrtReal_mul_self (i : ℕ) :
    erratumDiagSqrtReal i * erratumDiagSqrtReal i = erratumDiagReal i := by
  unfold erratumDiagSqrtReal erratumDiagReal; split_ifs
  · rw [← sq, inv_pow]
  · exact Real.mul_self_sqrt (by positivity)

private lemma erratumDiagReal_le_inv_sq (i : ℕ) :
    erratumDiagReal i ≤ 8 * (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  have hdiv : ((i + 1 : ℕ) : ℝ) ≤ 2 * ((i / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : i + 1 ≤ 2 * (i / 2 + 1))
  have hdiv_sq : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((i / 2 + 1 : ℕ) : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hpos_i : 0 < ((i + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hpos_k : 0 < ((i / 2 + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hinv_le : (((i / 2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 4 * (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hpos_k]
    have h1 : 1 ≤ 4 * ((i / 2 + 1 : ℕ) : ℝ) ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 2 :=
      (one_le_div hpos_i).mpr hdiv_sq
    linarith [show 4 * (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((i / 2 + 1 : ℕ) : ℝ) ^ 2 =
        4 * ((i / 2 + 1 : ℕ) : ℝ) ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 2 by ring]
  unfold erratumDiagReal
  split_ifs
  · have hnonneg : 0 ≤ (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
    linarith
  · have hpow_r : ((i / 2 + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ (i / 2 + 1) := by
      exact_mod_cast nat_sq_le_two_mul_pow (i / 2)
    have hpow_pos : 0 < (2 : ℝ) ^ (i / 2 + 1) := by positivity
    have h2_le : (2⁻¹ : ℝ) ^ (i / 2 + 1) ≤ 2 * (((i / 2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [inv_pow, inv_le_iff_one_le_mul₀ hpow_pos]
      have h1 : 1 ≤ 2 * (2 : ℝ) ^ (i / 2 + 1) / ((i / 2 + 1 : ℕ) : ℝ) ^ 2 :=
        (one_le_div hpos_k).mpr hpow_r
      linarith [show 2 * (((i / 2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (2 : ℝ) ^ (i / 2 + 1) =
          2 * (2 : ℝ) ^ (i / 2 + 1) / ((i / 2 + 1 : ℕ) : ℝ) ^ 2 by ring]
    linarith

private noncomputable def erratumDiagCoeff : ℓ^∞(ℕ, ℂ) :=
  ⟨fun i ↦ (erratumDiagReal i : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩; dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (erratumDiagReal_pos i).le]
    exact erratumDiagReal_le_one i⟩⟩

private noncomputable def erratumDiagSqrtCoeff : ℓ^∞(ℕ, ℂ) :=
  ⟨fun i ↦ (erratumDiagSqrtReal i : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩; dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (erratumDiagSqrtReal_nonneg i)]
    exact erratumDiagSqrtReal_le_one i⟩⟩

private lemma summable_inv_nat_succ_sq : Summable (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [inv_pow] using Real.summable_nat_pow_inv.mpr one_lt_two
  exact (summable_nat_add_iff 1).mpr hp

private theorem majorantNNSeq_antitone :
    Antitone (fun i : ℕ ↦ (8 : ℝ≥0) * (((i + 1 : ℕ) : ℝ≥0) ^ 2)⁻¹) := by
  intro i j hij; dsimp only
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact inv_anti₀ (by positivity)
    (pow_le_pow_left' (by exact_mod_cast Nat.add_le_add_right hij 1) 2)

private noncomputable def erratumVec0Real (i : ℕ) : ℝ :=
  if i % 2 = 0 then ((i / 2 + 1 : ℕ) : ℝ)⁻¹ else 0

private lemma erratumVec0Real_nonneg (i : ℕ) : 0 ≤ erratumVec0Real i := by
  unfold erratumVec0Real; split_ifs <;> positivity

private lemma erratumVec0Real_sq_le (i : ℕ) :
    erratumVec0Real i ^ 2 ≤ 8 * (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  unfold erratumVec0Real
  split_ifs with hmod
  · rw [inv_pow]
    have hdiag : erratumDiagReal i = (((i / 2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      simp [erratumDiagReal, hmod]
    rw [← hdiag]; exact erratumDiagReal_le_inv_sq i
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity

private noncomputable def erratumVec0 : ℓ^2(ℕ, ℂ) :=
  ⟨fun i ↦ (erratumVec0Real i : ℂ), memℓp_gen (by
    have hdom : Summable (fun i : ℕ ↦ 8 * (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      summable_inv_nat_succ_sq.mul_left 8
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) hdom
    have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [hto, Real.rpow_two, Complex.norm_real, Real.norm_of_nonneg (erratumVec0Real_nonneg i)]
    exact erratumVec0Real_sq_le i)⟩

/-- Explicit infinite-dimensional witness on `ℓ²(ℕ, ℂ)` demonstrating the Moore–Penrose domain
obstruction when `R₀.range` is not closed: there exist a positive, injective, trace-class diagonal
operator `R₀` on `ℓ²(ℕ, ℂ)` (`R₀.ker = ⊥`, `supportSubspace R₀ = ⊤`) and a sequence of unit
vectors `u : ℕ → ℓ²(ℕ, ℂ)` such that every iterate `residualSeq R₀ u n` is nonzero and satisfies
`u n ∈ supportSubspace (residualSeq R₀ u n)`, yet `residualVec R₀ u 0` does not belong to the
domain of `moorePenrosePMap R₀` and `R₀.range` is not closed in `ℓ²(ℕ, ℂ)`. -/
theorem exists_converse_thm_c5_notMem_moorePenrose_domain_l2 :
    ∃ (R₀ : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) (u : ℕ → ℓ^2(ℕ, ℂ)),
      0 ≤ R₀ ∧
      R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
      R₀.ker = ⊥ ∧
      supportSubspace R₀ = ⊤ ∧
      (∀ n : ℕ, ‖u n‖ = 1) ∧
      (∀ n : ℕ, residualSeq R₀ u n ≠ 0) ∧
      (∀ n : ℕ, u n ∈ supportSubspace (residualSeq R₀ u n)) ∧
      residualVec R₀ u 0 ∉ (moorePenrosePMap R₀).domain ∧
      ¬ IsClosed (R₀.range : Set ℓ^2(ℕ, ℂ)) := by
  let R₀ : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) erratumDiagCoeff
  have hR₀_pos : 0 ≤ R₀ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, lp.isPositive_diagonalCLM_iff]
    intro i; change 0 ≤ (erratumDiagReal i : ℂ); exact_mod_cast (erratumDiagReal_pos i).le
  have hR₀_sqrt : R₀.posSqrt = lp.diagonalCLM (p := 2) erratumDiagSqrtCoeff := by
    refine ((R₀.eq_posSqrt_iff hR₀_pos).mpr ⟨?_, ?_⟩).symm
    · rw [ContinuousLinearMap.nonneg_iff_isPositive, lp.isPositive_diagonalCLM_iff]
      intro i; change 0 ≤ (erratumDiagSqrtReal i : ℂ)
      exact_mod_cast erratumDiagSqrtReal_nonneg i
    · ext x i
      simp only [R₀, ContinuousLinearMap.comp_apply, lp.diagonalCLM_apply, erratumDiagCoeff,
        erratumDiagSqrtCoeff]
      change (erratumDiagSqrtReal i : ℂ) * ((erratumDiagSqrtReal i : ℂ) * x i) =
        (erratumDiagReal i : ℂ) * x i
      rw [← mul_assoc]; congr 1; exact_mod_cast erratumDiagSqrtReal_mul_self i
  have hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule := by
    let dmaj : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ majorantNNSeq_antitone
    let Dmaj : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) dmaj
    have hle_maj : R₀ ≤ Dmaj := by
      rw [lp.diagonalCLM_le_diagonalCLM_iff]; intro i
      simp only [dmaj, lp.ofAntitone_apply]
      change (erratumDiagReal i : ℂ) ≤
        ((((8 : ℝ≥0) * (((i + 1 : ℕ) : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : ℂ)
      exact_mod_cast (by simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_inv,
        NNReal.coe_pow, NNReal.coe_natCast] using erratumDiagReal_le_inv_sq i :
        erratumDiagReal i ≤ (((8 : ℝ≥0) * (((i + 1 : ℕ) : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ))
    have hmaj_nn : Summable (fun i : ℕ ↦ (8 : ℝ≥0) * (((i + 1 : ℕ) : ℝ≥0) ^ 2)⁻¹) := by
      rw [← NNReal.summable_coe]
      refine (summable_inv_nat_succ_sq.mul_left 8).congr fun i ↦ ?_
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_inv, NNReal.coe_pow,
        NNReal.coe_natCast]
    have hmaj_tc : Dmaj ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule := by
      rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff]
      exact hmaj_nn.congr fun i ↦
        (lp.singularValue_diagonalCLM_ofAntitone majorantNNSeq_antitone i).symm
    exact ContinuousLinearMap.mem_traceClass_of_nonneg_of_le hR₀_pos hle_maj hmaj_tc
  have hR₀_ker : R₀.ker = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    ext i; have hi := congr(($hx : ℕ → ℂ) i)
    simp only [R₀, lp.diagonalCLM_apply, erratumDiagCoeff, lp.coeFn_zero, Pi.zero_apply] at hi
    change (erratumDiagReal i : ℂ) * x i = 0 at hi
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast (erratumDiagReal_pos i).ne')
  have hR₀_supp : supportSubspace R₀ = ⊤ := by
    rw [supportSubspace_def, hR₀_ker, eq_top_iff]
    intro x _ y hy; rw [(Submodule.mem_bot ℂ).mp hy, inner_zero_left]
  have hv₀_ne : erratumVec0 ≠ 0 := fun h0 ↦ by
    have hval := congr(($h0 : ℕ → ℂ) 0)
    simp [erratumVec0, erratumVec0Real] at hval
  have hv₀_norm_pos : 0 < ‖erratumVec0‖ := norm_pos_iff.mpr hv₀_ne
  let eOdd : ℕ → ℓ^2(ℕ, ℂ) := fun k ↦ lp.single 2 (2 * k + 1) (1 : ℂ)
  let u : ℕ → ℓ^2(ℕ, ℂ) := fun n ↦ match n with
    | 0 => ((‖erratumVec0‖⁻¹ : ℝ) : ℂ) • erratumVec0
    | k + 1 => eOdd k
  have heOdd_norm : ∀ k, ‖eOdd k‖ = 1 := fun k ↦ by simp [eOdd]
  have hu_norm : ∀ n, ‖u n‖ = 1 := by
    intro n; cases n with
    | zero =>
      change ‖((‖erratumVec0‖⁻¹ : ℝ) : ℂ) • erratumVec0‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hv₀_norm_pos.ne']
    | succ k => exact heOdd_norm k
  let Q : ℕ → ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := fun k ↦
    InnerProductSpace.rankOne ℂ (eOdd k) (eOdd k)
  let lam : ℕ → ℂ := fun k ↦ (((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : ℂ)
  have hQ_proj : ∀ k, IsStarProjection (Q k) := fun k ↦
    InnerProductSpace.isStarProjection_rankOne_self (heOdd_norm k)
  have hR₀_eOdd : ∀ k, R₀ (eOdd k) = lam k • eOdd k := fun k ↦ by
    rw [lp.diagonalCLM_single]
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hcoeff : erratumDiagCoeff (2 * k + 1) = lam k := by
      change (erratumDiagReal (2 * k + 1) : ℂ) = lam k
      simp [erratumDiagReal, hdiv, lam]
    rw [hcoeff, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  have hQ_u_zero : ∀ m k, m ≤ k → Q k (u m) = 0 := by
    intro m k hmk; cases m with
    | zero =>
      change InnerProductSpace.rankOne ℂ (eOdd k) (eOdd k)
        (((‖erratumVec0‖⁻¹ : ℝ) : ℂ) • erratumVec0) = 0
      rw [InnerProductSpace.rankOne_apply, inner_smul_right, lp.inner_single_left]
      have hv_odd : erratumVec0 (2 * k + 1) = 0 := by
        change (erratumVec0Real (2 * k + 1) : ℂ) = 0
        simp [erratumVec0Real]
      simp [hv_odd]
    | succ r =>
      have hne : 2 * k + 1 ≠ 2 * r + 1 := by omega
      change InnerProductSpace.rankOne ℂ (eOdd k) (eOdd k) (eOdd r) = 0
      rw [InnerProductSpace.rankOne_apply]
      have hinner : ⟪eOdd k, eOdd r⟫_ℂ = 0 := by
        simp [eOdd, lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hne]
      rw [hinner, zero_smul]
  have hseq_Q : ∀ m k, m ≤ k + 1 →
      residualSeq R₀ u m ∘L Q k = lam k • Q k ∧
        Q k ∘L residualSeq R₀ u m = lam k • Q k := by
    intro m; induction m with
    | zero =>
      intro k _; rw [residualSeq_zero]; constructor
      · ext x; simp only [Q, ContinuousLinearMap.comp_apply, smul_apply,
          InnerProductSpace.rankOne_apply, map_smul, hR₀_eOdd k]; rw [smul_comm]
      · ext x; simp only [Q, ContinuousLinearMap.comp_apply, smul_apply,
          InnerProductSpace.rankOne_apply]
        have hsym :=
          (ContinuousLinearMap.nonneg_iff_isPositive.mp hR₀_pos).inner_left_eq_inner_right
            (eOdd k) x
        rw [← hsym, hR₀_eOdd k, inner_smul_left]
        have hconj : starRingEnd ℂ (lam k) = lam k := Complex.conj_ofReal _
        rw [hconj, smul_smul, mul_comm]
    | succ m ih =>
      intro k hmk
      have hle_m : m ≤ k := Nat.le_of_succ_le_succ hmk
      obtain ⟨hL, hR⟩ := ih k (Nat.le_succ_of_le hle_m)
      have hsqrt_comm := posSqrt_comm_of_isStarProjection_comm
        (residualSeq_nonneg hR₀_pos hu_norm m) (hQ_proj k) (hL.trans hR.symm)
      have hQE : Q k (residualVec R₀ u m) = 0 := by
        rw [residualVec_def]
        have hcx := congr($hsqrt_comm (u m))
        simp only [ContinuousLinearMap.comp_apply] at hcx
        rw [← hcx, hQ_u_zero m k hle_m, map_zero]
      have hinner_E : ⟪eOdd k, residualVec R₀ u m⟫_ℂ = 0 := by
        simp only [Q, InnerProductSpace.rankOne_apply, smul_eq_zero] at hQE
        refine hQE.resolve_right fun he0 ↦ ?_
        have h1 := heOdd_norm k; rw [he0, norm_zero] at h1; exact zero_ne_one h1
      have hrank_L :
          InnerProductSpace.rankOne ℂ (residualVec R₀ u m) (residualVec R₀ u m) ∘L Q k = 0 := by
        ext x; simp only [Q, ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
          inner_smul_right, zero_apply]
        have hconj0 : ⟪residualVec R₀ u m, eOdd k⟫_ℂ = 0 := by
          rw [← inner_conj_symm, hinner_E, map_zero]
        rw [hconj0, mul_zero, zero_smul]
      have hrank_R :
          Q k ∘L InnerProductSpace.rankOne ℂ (residualVec R₀ u m) (residualVec R₀ u m) = 0 := by
        ext x; simp [Q, ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, hinner_E]
      rw [residualSeq_succ_eq_sub_rankOne hR₀_pos hu_norm m]
      exact ⟨by rw [ContinuousLinearMap.sub_comp, hL, hrank_L, sub_zero],
        by rw [ContinuousLinearMap.comp_sub, hR, hrank_R, sub_zero]⟩
  have hseq_eOdd : ∀ m k, m ≤ k + 1 → residualSeq R₀ u m (eOdd k) = lam k • eOdd k := by
    intro m k hmk
    have hQe : Q k (eOdd k) = eOdd k := by
      simp [Q, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, heOdd_norm k]
    have hL := congr($((hseq_Q m k hmk).1) (eOdd k))
    simpa only [ContinuousLinearMap.comp_apply, smul_apply, hQe] using hL
  have hlam_ne : ∀ k, lam k ≠ 0 := fun k ↦ by
    change (((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1)).ne'
  have hseq_ne : ∀ n, residualSeq R₀ u n ≠ 0 := fun n h0 ↦ by
    have hev := hseq_eOdd n n (Nat.le_succ n)
    rw [h0, zero_apply] at hev
    rcases smul_eq_zero.mp hev.symm with hlam0 | he0
    · exact hlam_ne n hlam0
    · have h1 := heOdd_norm n; rw [he0, norm_zero] at h1; exact zero_ne_one h1
  have hu_supp : ∀ n, u n ∈ supportSubspace (residualSeq R₀ u n) := by
    intro n; cases n with
    | zero => rw [residualSeq_zero, hR₀_supp]; exact Submodule.mem_top
    | succ k =>
      change eOdd k ∈ supportSubspace (residualSeq R₀ u (k + 1))
      rw [supportSubspace_eq_topologicalClosure_range
        (residualSeq_nonneg hR₀_pos hu_norm (k + 1))]
      refine Submodule.le_topologicalClosure _ ⟨(lam k)⁻¹ • eOdd k, ?_⟩
      rw [ContinuousLinearMap.coe_coe, map_smul, hseq_eOdd (k + 1) k le_rfl, smul_smul,
        inv_mul_cancel₀ (hlam_ne k), one_smul]
  have hnot_dom : residualVec R₀ u 0 ∉ (moorePenrosePMap R₀).domain := by
    have hiff :=
      (inverse_problem_converse_moorePenrosePMap hR₀_pos hu_norm hu_supp).2.2.2.1 0
    rw [residualSeq_zero] at hiff; rw [hiff]
    rintro ⟨w, hw⟩
    have hw_even : ∀ k : ℕ, w (2 * k) = ((‖erratumVec0‖⁻¹ : ℝ) : ℂ) := fun k ↦ by
      have hk := congr(($hw : ℕ → ℂ) (2 * k))
      simp only [ContinuousLinearMap.coe_coe, hR₀_sqrt, lp.diagonalCLM_apply,
        erratumDiagSqrtCoeff, u, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, erratumVec0] at hk
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      have hsqrt_even : erratumDiagSqrtReal (2 * k) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
        simp [erratumDiagSqrtReal, hmod, hdiv]
      have hv_even : erratumVec0Real (2 * k) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
        simp [erratumVec0Real, hmod, hdiv]
      change (erratumDiagSqrtReal (2 * k) : ℂ) * w (2 * k) =
        ((‖erratumVec0‖⁻¹ : ℝ) : ℂ) * (erratumVec0Real (2 * k) : ℂ) at hk
      rw [hsqrt_even, hv_even] at hk
      have hkne : ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      exact mul_left_cancel₀ hkne (hk.trans (mul_comm _ _))
    have htend0 : Tendsto (fun i : ℕ ↦ ‖w i‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
      ((lp.memℓp w).summable (by norm_num)).tendsto_atTop_zero
    have hmono2 : StrictMono (fun k : ℕ ↦ 2 * k) := fun a b hab ↦ by dsimp only; omega
    have htend_even : Tendsto (fun k : ℕ ↦ ‖w (2 * k)‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
      htend0.comp hmono2.tendsto_atTop
    have hconst : (fun k : ℕ ↦ ‖w (2 * k)‖ ^ (2 : ℝ)) =
        fun _ : ℕ ↦ (‖erratumVec0‖⁻¹) ^ (2 : ℝ) := by
      funext k; rw [hw_even k, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hconst] at htend_even
    have hzero : (‖erratumVec0‖⁻¹) ^ (2 : ℝ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds htend_even
    have hpos : 0 < (‖erratumVec0‖⁻¹) ^ (2 : ℝ) := by positivity
    linarith
  have hnot_closed : ¬ IsClosed (R₀.range : Set ℓ^2(ℕ, ℂ)) := fun hcl ↦
    hnot_dom (mem_moorePenrosePMap_domain_of_isClosed_range R₀ hcl (residualVec R₀ u 0))
  exact ⟨R₀, u, hR₀_pos, hR₀_tc, hR₀_ker, hR₀_supp, hu_norm, hseq_ne, hu_supp, hnot_dom,
    hnot_closed⟩

end NonClosedRangeCounterexample

end Papers.arxiv_2512_00167
