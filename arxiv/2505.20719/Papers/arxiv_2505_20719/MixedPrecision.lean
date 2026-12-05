module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kengo Suzuki and Takeshi Iwashita, "A Nested Krylov Method Using Half-Precision Arithmetic",
arXiv:2505.20719 (2025-05-27), https://arxiv.org/abs/2505.20719v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning

/-!
# IEEE-754 Mixed-Precision Hierarchy and SpMV Error Analysis

Formalization of the IEEE-754 `fp64`/`fp32`/`fp16` precision hierarchy, lossless upcasting,
Table 1 precision assignments, and mixed-precision SpMV forward rounding error bounds from
Kengo Suzuki and Takeshi Iwashita, *A Nested Krylov Method Using Half-Precision Arithmetic*
(`arXiv:2505.20719v1`).

## Main declarations

- **IEEE-754 `fp32`/`fp16` constants & F3R table**: `Papers.arxiv_2505_20719.binary32Precision`,
  `Papers.arxiv_2505_20719.binary32UnitRoundoff`, `Papers.arxiv_2505_20719.binary32MachineEps`,
  `Papers.arxiv_2505_20719.binary32UnitRoundoff_bounds`,
  `Papers.arxiv_2505_20719.binary16Precision`, `Papers.arxiv_2505_20719.binary16UnitRoundoff`,
  `Papers.arxiv_2505_20719.binary16MachineEps`,
  `Papers.arxiv_2505_20719.binary16UnitRoundoff_bounds`,
  `Papers.arxiv_2505_20719.binary64UnitRoundoff_lt_binary32UnitRoundoff_lt_binary16UnitRoundoff`,
  `Papers.arxiv_2505_20719.isBinaryFloat_mono`,
  `Papers.arxiv_2505_20719.rnBinade_rnBinade_of_le`,
  `Papers.arxiv_2505_20719.f3rMatrixPrecision`, `Papers.arxiv_2505_20719.f3rVectorPrecision`,
  `Papers.arxiv_2505_20719.f3rPrecondPrecision`,
  `Papers.arxiv_2505_20719.f3rAdaptiveWeightPrecision`,
  `Papers.arxiv_2505_20719.f3rSpmvPrecision`.
- **Mixed-precision SpMV**: `Papers.arxiv_2505_20719.mixedSpmvDot`,
  `Papers.arxiv_2505_20719.mixedSpmvErrorCoeff`,
  `Papers.arxiv_2505_20719.abs_mulVec_sub_mixedSpmvDot_le`,
  `Papers.arxiv_2505_20719.norm_toLp_mulVec_sub_mixedSpmvDot_le`,
  `Papers.arxiv_2505_20719.norm_toLp_mulVec_sub_mixedSpmvDot_le_frobenius`.

## Source correspondence

- `fxr.tex` (`\label{subsec:fxr}`, `lines 217–269`,
  `Table \label{tab:precision}`, and `line 333`): IEEE-754 `fp32` / `fp16` constants, lossless
  upcasting (`line 247`), and mixed-precision SpMV error (`lines 244, 248`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2505_20719

/-! ### 1. IEEE-754 `fp32` and `fp16` constants, lossless upcasting, and Table 1 -/

section PrecisionHierarchy

/-- Significand precision `p = 24` of IEEE-754 binary32 (single precision). -/
def binary32Precision : ℕ := 24
theorem binary32Precision_def : binary32Precision = 24 := rfl
/-- Unit roundoff `u = 2 ^ (-24)` of IEEE-754 binary32. -/
noncomputable def binary32UnitRoundoff : ℝ := FloatingPoint.unitRoundoff binary32Precision
theorem binary32UnitRoundoff_def : binary32UnitRoundoff = FloatingPoint.unitRoundoff 24 := rfl
/-- Machine epsilon `ε_mach = 2 ^ (-23)` of IEEE-754 binary32. -/
noncomputable def binary32MachineEps : ℝ := FloatingPoint.machineEps binary32Precision
theorem binary32MachineEps_def : binary32MachineEps = FloatingPoint.machineEps 24 := rfl
/-- Exact value `binary32UnitRoundoff = 2 ^ (-24)`. -/
theorem binary32UnitRoundoff_eq : binary32UnitRoundoff = (2 : ℝ) ^ (-24 : ℤ) := by
  rw [binary32UnitRoundoff_def, FloatingPoint.unitRoundoff_def]; norm_num
/-- Exact value `binary32MachineEps = 2 ^ (-23)`. -/
theorem binary32MachineEps_eq : binary32MachineEps = (2 : ℝ) ^ (-23 : ℤ) := by
  rw [binary32MachineEps_def, FloatingPoint.machineEps_def]; norm_num
/-- Relation `binary32MachineEps = 2 * binary32UnitRoundoff`. -/
theorem binary32MachineEps_eq_two_mul : binary32MachineEps = 2 * binary32UnitRoundoff :=
  FloatingPoint.machineEps_eq_two_mul_unitRoundoff 24
/-- Strict positivity of `binary32UnitRoundoff`. -/
theorem binary32UnitRoundoff_pos : 0 < binary32UnitRoundoff := by
  rw [binary32UnitRoundoff_def]; exact FloatingPoint.unitRoundoff_pos 24
/-- Tight decimal enclosure `5.96 * 10 ^ (-8) < binary32UnitRoundoff < 5.97 * 10 ^ (-8)`. -/
theorem binary32UnitRoundoff_bounds :
    (5.96 : ℝ) * 10 ^ (-8 : ℤ) < binary32UnitRoundoff ∧
      binary32UnitRoundoff < (5.97 : ℝ) * 10 ^ (-8 : ℤ) := by
  rw [binary32UnitRoundoff_eq]; norm_num

/-- Significand precision `p = 11` of IEEE-754 binary16 (half precision). -/
def binary16Precision : ℕ := 11
theorem binary16Precision_def : binary16Precision = 11 := rfl
/-- Unit roundoff `u = 2 ^ (-11)` of IEEE-754 binary16. -/
noncomputable def binary16UnitRoundoff : ℝ := FloatingPoint.unitRoundoff binary16Precision
theorem binary16UnitRoundoff_def : binary16UnitRoundoff = FloatingPoint.unitRoundoff 11 := rfl
/-- Machine epsilon `ε_mach = 2 ^ (-10)` of IEEE-754 binary16. -/
noncomputable def binary16MachineEps : ℝ := FloatingPoint.machineEps binary16Precision
theorem binary16MachineEps_def : binary16MachineEps = FloatingPoint.machineEps 11 := rfl
/-- Exact value `binary16UnitRoundoff = 1 / 2048` (`= 2 ^ (-11)`). -/
theorem binary16UnitRoundoff_eq : binary16UnitRoundoff = 1 / 2048 := by
  rw [binary16UnitRoundoff_def, FloatingPoint.unitRoundoff_def]; norm_num
/-- Exact value `binary16MachineEps = 1 / 1024` (`= 2 ^ (-10)`). -/
theorem binary16MachineEps_eq : binary16MachineEps = 1 / 1024 := by
  rw [binary16MachineEps_def, FloatingPoint.machineEps_def]; norm_num
/-- Relation `binary16MachineEps = 2 * binary16UnitRoundoff`. -/
theorem binary16MachineEps_eq_two_mul : binary16MachineEps = 2 * binary16UnitRoundoff :=
  FloatingPoint.machineEps_eq_two_mul_unitRoundoff 11
/-- Strict positivity of `binary16UnitRoundoff`. -/
theorem binary16UnitRoundoff_pos : 0 < binary16UnitRoundoff := by
  rw [binary16UnitRoundoff_def]; exact FloatingPoint.unitRoundoff_pos 11
/-- Tight decimal enclosure `4.88 * 10 ^ (-4) < binary16UnitRoundoff < 4.89 * 10 ^ (-4)`. -/
theorem binary16UnitRoundoff_bounds :
    (4.88 : ℝ) * 10 ^ (-4 : ℤ) < binary16UnitRoundoff ∧
      binary16UnitRoundoff < (4.89 : ℝ) * 10 ^ (-4 : ℤ) := by
  rw [binary16UnitRoundoff_eq]; norm_num

/-- Unit roundoff is strictly decreasing in the significand precision `p`. -/
theorem unitRoundoff_strictAnti : StrictAnti FloatingPoint.unitRoundoff := by
  intro p q hpq
  rw [FloatingPoint.unitRoundoff_def, FloatingPoint.unitRoundoff_def]
  exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)

/-- Strict three-precision unit-roundoff hierarchy `u64 < u32 < u16`. -/
theorem binary64UnitRoundoff_lt_binary32UnitRoundoff_lt_binary16UnitRoundoff :
    FloatingPoint.binary64UnitRoundoff < binary32UnitRoundoff ∧
      binary32UnitRoundoff < binary16UnitRoundoff := by
  rw [FloatingPoint.binary64UnitRoundoff_def, binary32UnitRoundoff_def, binary16UnitRoundoff_def]
  exact ⟨unitRoundoff_strictAnti (by norm_num), unitRoundoff_strictAnti (by norm_num)⟩

/-- Lossless grid inclusion under precision upcasting: every precision-`p` binary float (`1 ≤ p`)
is also a precision-`q` binary float whenever `p ≤ q`. -/
theorem isBinaryFloat_mono {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) {x : ℝ}
    (hx : FloatingPoint.IsBinaryFloat p x) : FloatingPoint.IsBinaryFloat q x := by
  rw [FloatingPoint.isBinaryFloat_iff] at hx ⊢
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨e, m * (2 ^ (q - p) : ℤ), ?_, ?_, ?_⟩
    · have hpow : 2 ^ (q - 1) = 2 ^ (p - 1) * 2 ^ (q - p) := by
        rw [← pow_add, show p - 1 + (q - p) = q - 1 by omega]
      rw [Int.natAbs_mul, show ((2 ^ (q - p) : ℤ)).natAbs = 2 ^ (q - p) by
        exact_mod_cast Int.natAbs_natCast (2 ^ (q - p)), hpow]
      exact Nat.mul_le_mul_right _ hlo
    · have hpow : 2 ^ q = 2 ^ p * 2 ^ (q - p) := by rw [← pow_add, show p + (q - p) = q by omega]
      rw [Int.natAbs_mul, show ((2 ^ (q - p) : ℤ)).natAbs = 2 ^ (q - p) by
        exact_mod_cast Int.natAbs_natCast (2 ^ (q - p)), hpow]
      exact Nat.mul_lt_mul_of_pos_right hhi (by positivity)
    · push_cast; rw [mul_assoc, ← zpow_natCast (2 : ℝ) (q - p),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; omega

/-- Lossless upcasting under round-to-nearest-even: if `1 ≤ p ≤ q`, rounding a precision-`p`
rounded real to precision `q` leaves it unchanged. -/
theorem rnBinade_rnBinade_of_le {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (x : ℝ) :
    FloatingPoint.rnBinade q (FloatingPoint.rnBinade p x) = FloatingPoint.rnBinade p x :=
  FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (le_trans hp hpq)
    (isBinaryFloat_mono hp hpq (FloatingPoint.isBinaryFloat_rnBinade hp x))

/-- Lossless upcasting across `fp16 → fp32 → fp64`. -/
theorem rnBinade_upcast_hierarchy (x : ℝ) :
    FloatingPoint.rnBinade binary32Precision (FloatingPoint.rnBinade binary16Precision x) =
        FloatingPoint.rnBinade binary16Precision x ∧
      FloatingPoint.rnBinade FloatingPoint.binary64Precision
          (FloatingPoint.rnBinade binary32Precision x) =
        FloatingPoint.rnBinade binary32Precision x ∧
      FloatingPoint.rnBinade FloatingPoint.binary64Precision
          (FloatingPoint.rnBinade binary16Precision x) =
        FloatingPoint.rnBinade binary16Precision x :=
  ⟨rnBinade_rnBinade_of_le (by norm_num [binary16Precision_def])
      (by norm_num [binary16Precision_def, binary32Precision_def]) x,
   rnBinade_rnBinade_of_le (by norm_num [binary32Precision_def])
      (by norm_num [binary32Precision_def, FloatingPoint.binary64Precision_def]) x,
   rnBinade_rnBinade_of_le (by norm_num [binary16Precision_def])
      (by norm_num [binary16Precision_def, FloatingPoint.binary64Precision_def]) x⟩

/-- Matrix storage precision (`53, 24, 11, 11`) across levels `0..3` of F3R. -/
def f3rMatrixPrecision : Fin 4 → ℕ
  | 0 => FloatingPoint.binary64Precision | 1 => binary32Precision | _ => binary16Precision
@[simp, grind =] theorem f3rMatrixPrecision_zero : f3rMatrixPrecision 0 = 53 :=
  FloatingPoint.binary64Precision_def
@[simp, grind =] theorem f3rMatrixPrecision_one : f3rMatrixPrecision 1 = 24 := binary32Precision_def
@[simp, grind =] theorem f3rMatrixPrecision_two : f3rMatrixPrecision 2 = 11 := binary16Precision_def
@[simp, grind =] theorem f3rMatrixPrecision_three : f3rMatrixPrecision 3 = 11 :=
  binary16Precision_def

/-- Vector storage precision (`53, 24, 24, 11`) across levels `0..3` of F3R. -/
def f3rVectorPrecision : Fin 4 → ℕ
  | 0 => FloatingPoint.binary64Precision | 1 => binary32Precision
  | 2 => binary32Precision | _ => binary16Precision
@[simp, grind =] theorem f3rVectorPrecision_zero : f3rVectorPrecision 0 = 53 :=
  FloatingPoint.binary64Precision_def
@[simp, grind =] theorem f3rVectorPrecision_one : f3rVectorPrecision 1 = 24 := binary32Precision_def
@[simp, grind =] theorem f3rVectorPrecision_two : f3rVectorPrecision 2 = 24 := binary32Precision_def
@[simp, grind =] theorem f3rVectorPrecision_three : f3rVectorPrecision 3 = 11 :=
  binary16Precision_def

/-- Precision of the primary preconditioner `M` in the innermost Richardson solver (`fp16`). -/
def f3rPrecondPrecision : ℕ := binary16Precision
theorem f3rPrecondPrecision_def : f3rPrecondPrecision = 11 := rfl
/-- Arithmetic precision for adaptive Richardson weight computation `ω'_k` (`fp32`). -/
def f3rAdaptiveWeightPrecision : ℕ := binary32Precision
theorem f3rAdaptiveWeightPrecision_def : f3rAdaptiveWeightPrecision = 24 := rfl
/-- Instruction precision `max (f3rMatrixPrecision d) (f3rVectorPrecision d)` for SpMV. -/
def f3rSpmvPrecision (d : Fin 4) : ℕ := max (f3rMatrixPrecision d) (f3rVectorPrecision d)
theorem f3rSpmvPrecision_def (d : Fin 4) :
    f3rSpmvPrecision d = max (f3rMatrixPrecision d) (f3rVectorPrecision d) := rfl
theorem f3rSpmvPrecision_zero : f3rSpmvPrecision 0 = 53 := by
  simp [f3rSpmvPrecision_def]
theorem f3rSpmvPrecision_one : f3rSpmvPrecision 1 = 24 := by
  simp [f3rSpmvPrecision_def]
theorem f3rSpmvPrecision_two : f3rSpmvPrecision 2 = 24 := by
  simp [f3rSpmvPrecision_def]
theorem f3rSpmvPrecision_three : f3rSpmvPrecision 3 = 11 := by
  simp [f3rSpmvPrecision_def]

/-- At every level `d : Fin 4`, matrix storage precision is at most vector storage precision. -/
theorem f3rMatrixPrecision_le_f3rVectorPrecision (d : Fin 4) :
    f3rMatrixPrecision d ≤ f3rVectorPrecision d := by fin_cases d <;> norm_num
@[simp, grind =] theorem f3rSpmvPrecision_eq_f3rVectorPrecision (d : Fin 4) :
    f3rSpmvPrecision d = f3rVectorPrecision d := by
  rw [f3rSpmvPrecision_def, max_eq_right (f3rMatrixPrecision_le_f3rVectorPrecision d)]
/-- Matrix precision decreases monotonically (weakly) toward the innermost solver. -/
theorem f3rMatrixPrecision_antitone : Antitone f3rMatrixPrecision := by
  intro d e hde; fin_cases d <;> fin_cases e <;> simp_all
/-- Vector precision decreases monotonically (weakly) toward the innermost solver. -/
theorem f3rVectorPrecision_antitone : Antitone f3rVectorPrecision := by
  intro d e hde; fin_cases d <;> fin_cases e <;> simp_all
/-- Matrix entries rounded at `f3rMatrixPrecision d` upcast losslessly into `f3rSpmvPrecision d`. -/
theorem rnBinade_f3rSpmvPrecision_matrix (d : Fin 4) (x : ℝ) :
    FloatingPoint.rnBinade (f3rSpmvPrecision d)
        (FloatingPoint.rnBinade (f3rMatrixPrecision d) x) =
      FloatingPoint.rnBinade (f3rMatrixPrecision d) x := by
  refine rnBinade_rnBinade_of_le ?_ ?_ x
  · fin_cases d <;> norm_num
  · rw [f3rSpmvPrecision_eq_f3rVectorPrecision]; exact f3rMatrixPrecision_le_f3rVectorPrecision d

end PrecisionHierarchy

/-! ### 2. Mixed-precision `fp16`-matrix × `fp32`-vector SpMV error -/

section MixedPrecisionSpmv

private lemma norm_toLp_le_of_abs_le {I : Type*} [Fintype I] {f g : I → ℝ}
    (hfg : ∀ i, |f i| ≤ g i) : ‖WithLp.toLp 2 f‖ ≤ ‖WithLp.toLp 2 g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : |f i| ≤ g i := hfg i; have hgnn : 0 ≤ g i := le_trans (abs_nonneg _) hi
  simp only [Real.norm_eq_abs, sq_abs]; nlinarith [abs_nonneg (f i), sq_abs (f i)]

private lemma norm_toLp_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (fun i ↦ |v.ofLp i|)‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]

private lemma norm_toLp_const_mul {I : Type*} [Fintype I] {c : ℝ} (hc : 0 ≤ c) (g : I → ℝ) :
    ‖WithLp.toLp 2 (fun i ↦ c * g i)‖ = c * ‖WithLp.toLp 2 g‖ := by
  rw [show WithLp.toLp 2 (fun i ↦ c * g i) = c • WithLp.toLp 2 g from
    WithLp.ofLp_injective 2 (by ext i; rfl), norm_smul, Real.norm_of_nonneg hc]

section L2Helper
open scoped Matrix.Norms.L2Operator
private lemma norm_toLp_mulVec_entryAbs_le {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (Matrix.entryAbs A *ᵥ fun k ↦ |v.ofLp k|)‖ ≤ ‖Matrix.entryAbs A‖ * ‖v‖ := by
  have h := (Matrix.entryAbs A).l2_opNorm_mulVec (WithLp.toLp 2 (fun k ↦ |v.ofLp k|))
  rwa [norm_toLp_abs v] at h

/-- Spectral operator norm monotonicity for entrywise absolute values:
`‖A‖ ≤ ‖Matrix.entryAbs A‖`. -/
theorem l2_opNorm_le_l2_opNorm_entryAbs {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) : ‖A‖ ≤ ‖Matrix.entryAbs A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Matrix.entryAbs A)) fun v ↦ ?_
  change ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖Matrix.entryAbs A‖ * ‖v‖
  refine (norm_toLp_le_of_abs_le fun i ↦ ?_).trans (norm_toLp_mulVec_entryAbs_le A v)
  simp only [Matrix.mulVec, dotProduct, Matrix.entryAbs_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
end L2Helper

/-- Mixed-precision matrix-vector product `(Ahat *ᵥ v)_i` computed via `FloatingPoint.flDot`. -/
def mixedSpmvDot {I : Type*} {n : ℕ} (Ahat : Matrix I (Fin n) ℝ) (v : Fin n → ℝ)
    (δ η : I → Fin n → ℝ) : I → ℝ :=
  fun i ↦ FloatingPoint.flDot (fun k ↦ Ahat i k) v (δ i) (η i)
theorem mixedSpmvDot_def {I : Type*} {n : ℕ} (Ahat : Matrix I (Fin n) ℝ) (v : Fin n → ℝ)
    (δ η : I → Fin n → ℝ) :
    mixedSpmvDot Ahat v δ η = fun i ↦ FloatingPoint.flDot (fun k ↦ Ahat i k) v (δ i) (η i) := rfl
@[simp, grind =] theorem mixedSpmvDot_apply {I : Type*} {n : ℕ} (Ahat : Matrix I (Fin n) ℝ)
    (v : Fin n → ℝ) (δ η : I → Fin n → ℝ) (i : I) :
    mixedSpmvDot Ahat v δ η i = FloatingPoint.flDot (fun k ↦ Ahat i k) v (δ i) (η i) := rfl
@[simp, grind =] theorem mixedSpmvDot_zero_pert {I : Type*} {n : ℕ} (Ahat : Matrix I (Fin n) ℝ)
    (v : Fin n → ℝ) : mixedSpmvDot Ahat v 0 0 = Ahat *ᵥ v := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Mixed-precision SpMV amplification factor `uA + (1 + uA) * ((1 + uV)^n - 1)`. -/
def mixedSpmvErrorCoeff (uA uV : ℝ) (n : ℕ) : ℝ := uA + (1 + uA) * ((1 + uV) ^ n - 1)
theorem mixedSpmvErrorCoeff_def (uA uV : ℝ) (n : ℕ) :
    mixedSpmvErrorCoeff uA uV n = uA + (1 + uA) * ((1 + uV) ^ n - 1) := rfl
theorem one_add_mixedSpmvErrorCoeff (uA uV : ℝ) (n : ℕ) :
    1 + mixedSpmvErrorCoeff uA uV n = (1 + uA) * (1 + uV) ^ n := by
  rw [mixedSpmvErrorCoeff_def]; ring
theorem mixedSpmvErrorCoeff_nonneg {uA uV : ℝ} (huA : 0 ≤ uA) (huV : 0 ≤ uV) (n : ℕ) :
    0 ≤ mixedSpmvErrorCoeff uA uV n := by
  rw [mixedSpmvErrorCoeff_def]
  have hpow : 0 ≤ (1 + uV) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith)); positivity

/-- **Componentwise mixed-precision SpMV forward error bound**:
`|(A *ᵥ v) i - mixedSpmvDot Ahat v δ η i|` is bounded by
`(uA + (1 + uA) * ((1 + uV)^n - 1)) * ∑ k, |A i k| * |v k|`. -/
theorem abs_mulVec_sub_mixedSpmvDot_le {I : Type*} {n : ℕ}
    (A Ahat : Matrix I (Fin n) ℝ) (v : Fin n → ℝ) (δ η : I → Fin n → ℝ) {uA uV : ℝ}
    (hA : ∀ i k, FloatingPoint.IsFloatRound uA (A i k) (Ahat i k))
    (hδ : ∀ i k, |δ i k| ≤ uV) (hη : ∀ i k, |η i k| ≤ uV) (i : I) :
    |(A *ᵥ v) i - mixedSpmvDot Ahat v δ η i| ≤
      (uA + (1 + uA) * ((1 + uV) ^ n - 1)) * ∑ k : Fin n, |A i k| * |v k| := by
  cases n with
  | zero => simp [Matrix.mulVec]
  | succ m =>
    have huV : 0 ≤ uV := le_trans (abs_nonneg _) (hδ i 0)
    have hsplit : (A *ᵥ v) i - mixedSpmvDot Ahat v δ η i = ((A *ᵥ v) i - (Ahat *ᵥ v) i) +
        ((Ahat *ᵥ v) i - FloatingPoint.flDot (fun k ↦ Ahat i k) v (δ i) (η i)) := by
      rw [mixedSpmvDot_apply]; ring
    have h1 : |(A *ᵥ v) i - (Ahat *ᵥ v) i| ≤ uA * ∑ k : Fin (m + 1), |A i k| * |v k| := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
        (Finset.mul_sum _ _ _).symm)
      rw [abs_mul, abs_sub_comm, show uA * (|A i k| * |v k|) = (uA * |A i k|) * |v k| by ring]
      exact mul_le_mul_of_nonneg_right (hA i k).abs_sub_le (abs_nonneg _)
    have h2 : |(Ahat *ᵥ v) i - FloatingPoint.flDot (fun k ↦ Ahat i k) v (δ i) (η i)| ≤
        ((1 + uV) ^ (m + 1) - 1) * ∑ k : Fin (m + 1), |Ahat i k| * |v k| := by
      simpa only [Matrix.mulVec, dotProduct] using
        FloatingPoint.abs_dot_sub_flDot_le_mul (fun k ↦ Ahat i k) v (δ i) (η i) huV (hδ i) (hη i)
    have hsum_hat : ∑ k : Fin (m + 1), |Ahat i k| * |v k| ≤
        (1 + uA) * ∑ k : Fin (m + 1), |A i k| * |v k| := by
      refine (Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (hA i k).abs_le (abs_nonneg _)).trans_eq ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2' := le_trans h2 (mul_le_mul_of_nonneg_left hsum_hat
      (sub_nonneg.mpr (one_le_pow₀ (by linarith))))
    linarith [show |(A *ᵥ v) i - mixedSpmvDot Ahat v δ η i| ≤ |(A *ᵥ v) i - (Ahat *ᵥ v) i| +
      |(Ahat *ᵥ v) i - FloatingPoint.flDot (fun k ↦ Ahat i k) v (δ i) (η i)| from
      by rw [hsplit]; exact abs_add_le _ _]

/-- Componentwise magnitude propagation for `mixedSpmvDot`. -/
theorem abs_mixedSpmvDot_le {I : Type*} {n : ℕ}
    (A Ahat : Matrix I (Fin n) ℝ) (v : Fin n → ℝ) (δ η : I → Fin n → ℝ) {uA uV : ℝ}
    (hA : ∀ i k, FloatingPoint.IsFloatRound uA (A i k) (Ahat i k))
    (hδ : ∀ i k, |δ i k| ≤ uV) (hη : ∀ i k, |η i k| ≤ uV) (i : I) :
    |mixedSpmvDot Ahat v δ η i| ≤ (1 + uA) * (1 + uV) ^ n * ∑ k : Fin n, |A i k| * |v k| := by
  have herr := abs_mulVec_sub_mixedSpmvDot_le A Ahat v δ η hA hδ hη i
  have hmv : |(A *ᵥ v) i| ≤ ∑ k : Fin n, |A i k| * |v k| := by
    simp only [Matrix.mulVec, dotProduct]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
  have htri : |mixedSpmvDot Ahat v δ η i| - |(A *ᵥ v) i| ≤
      |(A *ᵥ v) i - mixedSpmvDot Ahat v δ η i| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  linarith

/-- Specialization of `abs_mulVec_sub_mixedSpmvDot_le` to `fp16` matrix storage (`rnBinade 11`)
and `fp32` dot-product arithmetic (`binary32UnitRoundoff`). -/
theorem abs_mulVec_sub_mixedSpmvDot_fp16_fp32_le {I : Type*} {n : ℕ}
    (A : Matrix I (Fin n) ℝ) (v : Fin n → ℝ) (δ η : I → Fin n → ℝ)
    (hδ : ∀ i k, |δ i k| ≤ binary32UnitRoundoff) (hη : ∀ i k, |η i k| ≤ binary32UnitRoundoff)
    (i : I) :
    |(A *ᵥ v) i - mixedSpmvDot (Matrix.of fun i k ↦ FloatingPoint.rnBinade binary16Precision
      (A i k)) v δ η i| ≤
      (binary16UnitRoundoff +
        (1 + binary16UnitRoundoff) * ((1 + binary32UnitRoundoff) ^ n - 1)) *
        ∑ k : Fin n, |A i k| * |v k| := by
  refine abs_mulVec_sub_mixedSpmvDot_le A _ v δ η (fun i k ↦ ?_) hδ hη i
  rw [Matrix.of_apply, binary16UnitRoundoff_def, binary16Precision_def]
  exact FloatingPoint.isFloatRound_rnBinade 11 (A i k)

section L2MixedSpmv
open scoped Matrix.Norms.L2Operator

private lemma mixedSpmv_coeff_nonneg_of_nonempty {I : Type*} {m : ℕ} (i₀ : I)
    (A Ahat : Matrix I (Fin (m + 1)) ℝ) (δ : I → Fin (m + 1) → ℝ) {uA uV : ℝ}
    (hA : ∀ i k, FloatingPoint.IsFloatRound uA (A i k) (Ahat i k))
    (hδ : ∀ i k, |δ i k| ≤ uV) : 0 ≤ uA + (1 + uA) * ((1 + uV) ^ (m + 1) - 1) := by
  have huA : 0 ≤ uA := by
    obtain ⟨δ₀, hδ₀, _⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp (hA i₀ 0)
    exact le_trans (abs_nonneg _) hδ₀
  rw [← mixedSpmvErrorCoeff_def]
  exact mixedSpmvErrorCoeff_nonneg huA (le_trans (abs_nonneg _) (hδ i₀ 0)) (m + 1)

private lemma norm_toLp_mixedSpmv_zero_fin {I : Type*} (A Ahat : Matrix I (Fin 0) ℝ)
    (v : EuclideanSpace ℝ (Fin 0)) (δ η : I → Fin 0 → ℝ) :
    WithLp.toLp 2 (A *ᵥ v.ofLp - mixedSpmvDot Ahat v.ofLp δ η) = 0 := by
  apply WithLp.ofLp_injective 2; ext i; simp

/-- **Euclidean `ℓ₂` normwise mixed-precision SpMV error bound** in terms of `‖Matrix.entryAbs A‖`
and `‖v‖`. -/
theorem norm_toLp_mulVec_sub_mixedSpmvDot_le {I : Type*} [Fintype I] {n : ℕ}
    (A Ahat : Matrix I (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) (δ η : I → Fin n → ℝ)
    {uA uV : ℝ} (hA : ∀ i k, FloatingPoint.IsFloatRound uA (A i k) (Ahat i k))
    (hδ : ∀ i k, |δ i k| ≤ uV) (hη : ∀ i k, |η i k| ≤ uV) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp - mixedSpmvDot Ahat v.ofLp δ η)‖ ≤
      (uA + (1 + uA) * ((1 + uV) ^ n - 1)) * ‖Matrix.entryAbs A‖ * ‖v‖ := by
  rcases isEmpty_or_nonempty I with hEmpty | hNon
  · have hz : WithLp.toLp 2 (A *ᵥ v.ofLp - mixedSpmvDot Ahat v.ofLp δ η) = 0 :=
      Subsingleton.elim _ _
    have hAz : Matrix.entryAbs A = 0 := Subsingleton.elim _ _
    rw [hz, hAz, norm_zero, norm_zero, mul_zero, zero_mul]
  · obtain ⟨i₀⟩ := hNon; cases n with
    | zero =>
      rw [norm_toLp_mixedSpmv_zero_fin, Subsingleton.elim v 0, norm_zero, norm_zero, mul_zero]
    | succ m =>
      have hγ := mixedSpmv_coeff_nonneg_of_nonempty i₀ A Ahat δ hA hδ
      have hpt : ∀ i : I, |(A *ᵥ v.ofLp - mixedSpmvDot Ahat v.ofLp δ η) i| ≤
          (uA + (1 + uA) * ((1 + uV) ^ (m + 1) - 1)) *
            (Matrix.entryAbs A *ᵥ fun k ↦ |v.ofLp k|) i := fun i ↦ by
        simpa [Matrix.mulVec, dotProduct, Matrix.entryAbs_apply] using
          abs_mulVec_sub_mixedSpmvDot_le A Ahat v.ofLp δ η hA hδ hη i
      calc ‖WithLp.toLp 2 (A *ᵥ v.ofLp - mixedSpmvDot Ahat v.ofLp δ η)‖
          ≤ ‖WithLp.toLp 2 (fun i ↦ (uA + (1 + uA) * ((1 + uV) ^ (m + 1) - 1)) *
              (Matrix.entryAbs A *ᵥ fun k ↦ |v.ofLp k|) i)‖ := norm_toLp_le_of_abs_le hpt
        _ = (uA + (1 + uA) * ((1 + uV) ^ (m + 1) - 1)) *
              ‖WithLp.toLp 2 (Matrix.entryAbs A *ᵥ fun k ↦ |v.ofLp k|)‖ :=
            norm_toLp_const_mul hγ _
        _ ≤ (uA + (1 + uA) * ((1 + uV) ^ (m + 1) - 1)) * (‖Matrix.entryAbs A‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_toLp_mulVec_entryAbs_le A v) hγ
        _ = (uA + (1 + uA) * ((1 + uV) ^ (m + 1) - 1)) * ‖Matrix.entryAbs A‖ * ‖v‖ := by ring
/-- **Frobenius-norm mixed-precision SpMV bound** bounding `‖Matrix.entryAbs A‖` by
`Real.sqrt (∑ i, ∑ k, (A i k)^2)`. -/
theorem norm_toLp_mulVec_sub_mixedSpmvDot_le_frobenius {I : Type*} [Fintype I] {n : ℕ}
    (A Ahat : Matrix I (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) (δ η : I → Fin n → ℝ)
    {uA uV : ℝ} (hA : ∀ i k, FloatingPoint.IsFloatRound uA (A i k) (Ahat i k))
    (hδ : ∀ i k, |δ i k| ≤ uV) (hη : ∀ i k, |η i k| ≤ uV) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp - mixedSpmvDot Ahat v.ofLp δ η)‖ ≤
      (uA + (1 + uA) * ((1 + uV) ^ n - 1)) *
        Real.sqrt (∑ i : I, ∑ k : Fin n, (A i k) ^ 2) * ‖v‖ := by
  have hbase := norm_toLp_mulVec_sub_mixedSpmvDot_le A Ahat v δ η hA hδ hη
  rcases isEmpty_or_nonempty I with hEmpty | hNon
  · have hz : WithLp.toLp 2 (A *ᵥ v.ofLp - mixedSpmvDot Ahat v.ofLp δ η) = 0 :=
      Subsingleton.elim _ _
    have hsum : (∑ i : I, ∑ k : Fin n, (A i k) ^ 2) = 0 := by simp
    rw [hz, norm_zero, hsum, Real.sqrt_zero, mul_zero, zero_mul]
  · obtain ⟨i₀⟩ := hNon; cases n with
    | zero =>
      rw [norm_toLp_mixedSpmv_zero_fin, Subsingleton.elim v 0, norm_zero, norm_zero, mul_zero]
    | succ m =>
      have hγ := mixedSpmv_coeff_nonneg_of_nonempty i₀ A Ahat δ hA hδ
      have hfrob : ‖Matrix.entryAbs A‖ ≤ Real.sqrt (∑ i : I, ∑ k : Fin (m + 1), (A i k) ^ 2) := by
        simpa [Matrix.entryAbs_apply, Real.norm_eq_abs, sq_abs] using
          (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul (Matrix.entryAbs A)).1
      exact le_trans hbase (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfrob hγ) (norm_nonneg v))

/-- Specialization of the Euclidean `ℓ₂` mixed-precision SpMV bound to `fp16` matrix storage
(`rnBinade 11`) and `fp32` dot-product arithmetic (`binary32UnitRoundoff`). -/
theorem norm_toLp_mulVec_sub_mixedSpmvDot_fp16_fp32_le {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) (δ η : I → Fin n → ℝ)
    (hδ : ∀ i k, |δ i k| ≤ binary32UnitRoundoff) (hη : ∀ i k, |η i k| ≤ binary32UnitRoundoff) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp -
        mixedSpmvDot (Matrix.of fun i k ↦ FloatingPoint.rnBinade binary16Precision (A i k))
          v.ofLp δ η)‖ ≤
      (binary16UnitRoundoff +
        (1 + binary16UnitRoundoff) * ((1 + binary32UnitRoundoff) ^ n - 1)) *
        ‖Matrix.entryAbs A‖ * ‖v‖ := by
  refine norm_toLp_mulVec_sub_mixedSpmvDot_le A _ v δ η (fun i k ↦ ?_) hδ hη
  rw [Matrix.of_apply, binary16UnitRoundoff_def, binary16Precision_def]
  exact FloatingPoint.isFloatRound_rnBinade 11 (A i k)

end L2MixedSpmv
end MixedPrecisionSpmv

end Papers.arxiv_2505_20719
