module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris, "Ergodic Mutual Information and Outage
   Probability for SIM-Assisted Holographic MIMO Communications", arXiv:2510.20307 (v1),
   https://arxiv.org/abs/2510.20307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20307.Defs
public import Papers.arxiv_2510_20307.MutualInformation
public import Papers.arxiv_2510_20307.OutageOptimization
public import Papers.arxiv_2510_20307.FiniteSNRDMT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Counterexamples for `arXiv:2510.20307v1`

Formalizes compiling, canonical-carrier counterexamples under standard Lean axioms backing
`README.md#formalization-notes` (with gradient and finite-SNR DMT counterexamples in
`Papers/arxiv_2510_20307/GradientDMTCounterexamples.lean`):

1. Sufficiency gaps of Assumptions 1–3 (`\label{as1}`–`\label{as3}`) for the asymptotic CLT and
   regular Kronecker schedules.
2. Theorem 1 (`\label{Th1,MeanMI,solution}`, eqs. `(281)–(299)`) sign/scaling errors and negative
   definiteness of the unnegated resolvent.
3. Theorem 2 (`\label{th2}`, `\eqref{CLT}`, Appendix A) missing `ρ ^ 2` variance factor.
4. Propositions 1 & 2 isotropic mismatches, `ρ → 0⁺` blowup, and
   impossibility of truncated-SVD wide-unitary dimensions.
5. Algorithm 1 ascent vs. descent sign defect.
6. Proposition 3 missing Gaussian PDF factor.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20307

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Assumptions 1–3 Sufficiency Gaps -/

/-- Under a valid dual-SIM architecture with `W₁ = 0` (`P k = 0`), `RR = RT = 1`, `D = 1`, and
`Nr = Nt = M = N = k + 1`, Assumptions 1–3, PSD correlation hypotheses, and SIM unit-modulus
feasibility all hold, yet for every `ρ > 0`, `β > 0`, and any sequences `c, s : ℕ → ℝ`, the
standardized mutual information fails to converge in distribution to `gaussianReal 0 1`. -/
theorem assumptions123_zero_precoder_not_clt :
    let n : ℕ → ℕ := fun k ↦ k + 1
    let arch : ∀ k, SIMArchitecture (n k) (n k) (n k) (n k) 1 1 :=
      fun _ ↦ ⟨0, fun _ ↦ 1, 1, fun _ ↦ 1⟩
    let φ : ∀ k, Fin 1 → Fin (n k) → ℂ := fun _ _ ↦ 1
    let ψ : ∀ k, Fin 1 → Fin (n k) → ℂ := fun _ _ ↦ 1
    let D : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ (arch k).rxMatrix (ψ k)
    let P : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ (arch k).txMatrix (φ k)
    let RR : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun _ ↦ 1
    let RT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun _ ↦ 1
    SatisfiesAssumption1 n n n n ∧
    SatisfiesAssumption2 RR RT ∧
    SatisfiesAssumption3 RR RT ∧
    (∀ k, (RR k).PosSemidef ∧ (RT k).PosSemidef) ∧
    (∀ k, IsFeasibleSIMPhases (φ k) (ψ k)) ∧
    (∀ k, D k = 1 ∧ P k = 0) ∧
    (∀ ρ β : ℝ, 0 < ρ → 0 < β → ∀ c s : ℕ → ℝ,
      ¬ TendstoInDistribution
        (fun k G_tilde ↦
          (mutualInfo ρ (totalChannel (D k) (RR k) (RT k) (P k) G_tilde) - c k) / s k)
        atTop id (fun k ↦ rayleighChannelLaw (n k) (n k) β) (gaussianReal 0 1)) := by
  dsimp only
  let n : ℕ → ℕ := fun k ↦ k + 1
  let arch : ∀ k, SIMArchitecture (n k) (n k) (n k) (n k) 1 1 :=
    fun _ ↦ ⟨0, fun _ ↦ 1, 1, fun _ ↦ 1⟩
  let φ : ∀ k, Fin 1 → Fin (n k) → ℂ := fun _ _ ↦ 1
  let ψ : ∀ k, Fin 1 → Fin (n k) → ℂ := fun _ _ ↦ 1
  let D : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ (arch k).rxMatrix (ψ k)
  let P : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ (arch k).txMatrix (φ k)
  have hD_one : ∀ k, D k = 1 := fun k ↦ by simp [D, arch, SIMArchitecture.rxMatrix_def, ψ]
  have hP_zero : ∀ k, P k = 0 := fun k ↦ by simp [P, arch, SIMArchitecture.txMatrix_def]
  refine ⟨?_, ?_, ?_, fun _ ↦ ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one⟩, ?_, ?_, ?_⟩
  · rw [SatisfiesAssumption1_iff]
    refine ⟨1, 1, 1, 1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, le_rfl,
      zero_lt_one, le_rfl, fun k ↦ ?_⟩
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp [div_self hk]
  · rw [SatisfiesAssumption2_iff]
    exact ⟨⟨1, zero_lt_one, fun _ ↦ Matrix.l2_opNorm_one_le⟩,
      ⟨1, zero_lt_one, fun _ ↦ Matrix.l2_opNorm_one_le⟩⟩
  · rw [SatisfiesAssumption3_iff]
    refine ⟨⟨1, zero_lt_one, fun k ↦ ?_⟩, ⟨1, zero_lt_one, fun k ↦ ?_⟩⟩
    · have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp [Matrix.trace_one, div_self hk]
    · have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp [Matrix.trace_one, div_self hk]
  · intro k
    rw [isFeasibleSIMPhases_iff]
    exact ⟨fun _ ↦ one_mem_unitModulusSet (n k), fun _ ↦ one_mem_unitModulusSet (n k)⟩
  · exact fun k ↦ ⟨hD_one k, hP_zero k⟩
  · intro ρ β _ _ c s hclt
    have hnull : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    have hcont0 : ContinuousAt (cdf ((gaussianReal 0 1).map id)) 0 := by
      rw [Measure.map_id]; exact (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).continuousAt
    have hcdf0 := hclt.tendsto_cdf_of_continuousAt hcont0
    simp only [Measure.map_id, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hcdf0
    have h01 : ∀ k : ℕ,
        cdf ((rayleighChannelLaw (n k) (n k) β).map (fun G_tilde ↦
          (mutualInfo ρ (totalChannel (D k) 1 1 (P k) G_tilde) - c k) / s k)) 0 ∈
          ({(0 : ℝ), 1} : Set ℝ) := by
      intro k
      have hconst : (fun G_tilde : Matrix (Fin (n k)) (Fin (n k)) ℂ ↦
          (mutualInfo ρ (totalChannel (D k) 1 1 (P k) G_tilde) - c k) / s k) =
          fun _ ↦ (-c k) / s k := by
        funext G_tilde
        simp [totalChannel_def, hP_zero k]
      rw [hconst, Measure.map_const, measure_univ, one_smul, cdf_eq_real, measureReal_def,
        Measure.dirac_apply' _ measurableSet_Iic]
      by_cases hmem : (-c k) / s k ∈ Set.Iic (0 : ℝ)
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    have hhalf : (1 / 2 : ℝ) ∈ ({(0 : ℝ), 1} : Set ℝ) :=
      (isClosed_singleton.union isClosed_singleton).mem_of_tendsto hcdf0 (Eventually.of_forall h01)
    norm_num at hhalf

/-- Assumptions 1–3 do not control the deterministic shaping matrices `D k` and `P k`: taking
`Nr = Nt = M = N = k + 1`, `RR = RT = 1`, `P k = 1`, and unbounded `D k = (k + 1) • 1` satisfies
Assumptions 1–3, yet violates `IsKroneckerAsymptoticSchedule`. -/
theorem assumptions123_unbounded_combiner_not_schedule :
    let n : ℕ → ℕ := fun k ↦ k + 1
    let D : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ (((n k : ℝ) : ℂ) • 1)
    let P : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun _ ↦ 1
    let RR : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun _ ↦ 1
    let RT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun _ ↦ 1
    SatisfiesAssumption1 n n n n ∧
    SatisfiesAssumption2 RR RT ∧
    SatisfiesAssumption3 RR RT ∧
    (∀ k, (RR k).PosSemidef ∧ (RT k).PosSemidef) ∧
    ¬ IsKroneckerAsymptoticSchedule (K := n)
      (fun k ↦ D k * CFC.sqrt (RR k)) (fun k ↦ CFC.sqrt (RT k) * P k) := by
  dsimp only
  let n : ℕ → ℕ := fun k ↦ k + 1
  let D : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ (((n k : ℝ) : ℂ) • 1)
  refine ⟨?_, ?_, ?_, fun _ ↦ ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one⟩, ?_⟩
  · rw [SatisfiesAssumption1_iff]
    refine ⟨1, 1, 1, 1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, le_rfl,
      zero_lt_one, le_rfl, fun k ↦ ?_⟩
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp [div_self hk]
  · rw [SatisfiesAssumption2_iff]
    exact ⟨⟨1, zero_lt_one, fun _ ↦ Matrix.l2_opNorm_one_le⟩,
      ⟨1, zero_lt_one, fun _ ↦ Matrix.l2_opNorm_one_le⟩⟩
  · rw [SatisfiesAssumption3_iff]
    refine ⟨⟨1, zero_lt_one, fun k ↦ ?_⟩, ⟨1, zero_lt_one, fun k ↦ ?_⟩⟩
    · have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp [Matrix.trace_one, div_self hk]
    · have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp [Matrix.trace_one, div_self hk]
  · intro hSched
    rw [isKroneckerAsymptoticSchedule_iff] at hSched
    rcases hSched with ⟨_, _, ⟨C_R, _, hCR_pos, _, hnorm⟩, _⟩
    let k : ℕ := Nat.ceil C_R
    have hk_norm := (hnorm k).1
    rw [mul_sqrt_mul_conjTranspose_self_eq_equivRxCorr Matrix.PosSemidef.one (D k),
      equivRxCorr_def, Matrix.mul_one] at hk_norm
    have hD_prod : D k * (D k)ᴴ = ((((n k : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (n k))
        (Fin (n k)) ℂ)) := by
      simp only [D, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.ofReal_mul, sq]
    rw [hD_prod] at hk_norm
    have htr : ‖((((n k : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ)).trace‖ =
        (n k : ℝ) * (n k : ℝ) ^ 2 := by
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    have htr_le := Matrix.norm_trace_le_card_mul_l2_opNorm
      ((((n k : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ))
    rw [htr, Fintype.card_fin] at htr_le
    have hn_pos : (0 : ℝ) < (n k : ℝ) := by positivity
    have hsq_le : (n k : ℝ) ^ 2 ≤ C_R := (le_of_mul_le_mul_left htr_le hn_pos).trans hk_norm
    have hk_ge : C_R ≤ (k : ℝ) := Nat.le_ceil C_R
    have hn_ge : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (Nat.succ_pos k)
    have hcontra : (n k : ℝ) ≤ (n k : ℝ) ^ 2 := by nlinarith
    have hnk : (n k : ℝ) = (k : ℝ) + 1 := by simp [n]
    linarith

/-! ### 2. Theorem 1 Counterexamples -/

/-- Literal `(-ρ)` isotropic fixed-point parameter `e = (-1 + √(1 + 4/ρ)) / 2` solving
`e = 1 / (ρ * (1 + e))` in eqs. `(290)–(299)`. -/
noncomputable def paperThm1Factor (ρ : ℝ) : ℝ :=
  (-1 + Real.sqrt (1 + 4 / ρ)) / 2

/-- Explicit formula for `paperThm1Factor`. -/
theorem paperThm1Factor_def (ρ : ℝ) :
    paperThm1Factor ρ = (-1 + Real.sqrt (1 + 4 / ρ)) / 2 := by rfl

/-- Literal evaluation of Theorem 1 eqs. `(281)–(299)` in the equal-dimension isotropic unitary
regime (`Nr = Nt = M = N = n`, `RR = RT = D = P = 1`, `β = 1`). -/
noncomputable def paperThm1DetEquivIsotropic (n : ℕ) (ρ : ℝ) : ℝ :=
  let e := paperThm1Factor ρ
  2 * (n : ℝ) * Real.log (1 + e) - ρ * e ^ 2

/-- Explicit formula for `paperThm1DetEquivIsotropic`. -/
theorem paperThm1DetEquivIsotropic_def (n : ℕ) (ρ : ℝ) :
    paperThm1DetEquivIsotropic n ρ =
      2 * (n : ℝ) * Real.log (1 + paperThm1Factor ρ) - ρ * paperThm1Factor ρ ^ 2 := by rfl

/-- For `ρ > 0`, `paperThm1Factor ρ` is the positive solution to `e = 1 / (ρ * (1 + e))`. -/
theorem paperThm1Factor_spec {ρ : ℝ} (hρ : 0 < ρ) :
    0 < paperThm1Factor ρ ∧ paperThm1Factor ρ = 1 / (ρ * (1 + paperThm1Factor ρ)) := by
  rw [paperThm1Factor_def]
  have h4 : 0 < 4 / ρ := by positivity
  have hsqrt_gt : 1 < Real.sqrt (1 + 4 / ρ) := by
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by linarith : (1 : ℝ) < 1 + 4 / ρ)
  have hpos : 0 < (-1 + Real.sqrt (1 + 4 / ρ)) / 2 := by linarith
  refine ⟨hpos, ?_⟩
  have hden : ρ * (1 + (-1 + Real.sqrt (1 + 4 / ρ)) / 2) ≠ 0 := by positivity
  have hsq : Real.sqrt (1 + 4 / ρ) ^ 2 = 1 + 4 / ρ := Real.sq_sqrt (by positivity)
  rw [eq_div_iff hden]
  calc
    ((-1 + Real.sqrt (1 + 4 / ρ)) / 2) * (ρ * (1 + (-1 + Real.sqrt (1 + 4 / ρ)) / 2))
        = (ρ / 4) * (Real.sqrt (1 + 4 / ρ) ^ 2 - 1) := by ring
    _ = (ρ / 4) * (4 / ρ) := by rw [hsq]; ring_nf
    _ = 1 := by field_simp [hρ.ne']

/-- At `ρ = 2`, the paper's Theorem 1 formula `(281)–(299)` differs from `kroneckerDetEquiv` for
every `n ≥ 1`, and the normalized gap remains bounded below by `1 / 5`. -/
theorem theorem1_isotropic_mismatch {n : ℕ} (hn : 1 ≤ n) :
    paperThm1DetEquivIsotropic n 2 ≠
      kroneckerDetEquiv (1 : Matrix (Fin n) (Fin n) ℂ)
        (1 : Matrix (Fin n) (Fin n) ℂ) (1 / (n : ℝ)) 2 ∧
    |(1 / (n : ℝ)) * paperThm1DetEquivIsotropic n 2 -
      (1 / (n : ℝ)) *
        kroneckerDetEquiv (1 : Matrix (Fin n) (Fin n) ℂ)
          (1 : Matrix (Fin n) (Fin n) ℂ) (1 / (n : ℝ)) 2| > 1 / 5 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf2 : isotropicKroneckerFactor 2 = 1 / 2 := by
    rw [isotropicKroneckerFactor_def]
    have h9 : Real.sqrt (1 + 4 * 2) = 3 := by
      rw [show (1 + 4 * (2 : ℝ)) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]; norm_num
  have htrue : (1 / (n : ℝ)) *
      kroneckerDetEquiv (1 : Matrix (Fin n) (Fin n) ℂ)
        (1 : Matrix (Fin n) (Fin n) ℂ) (1 / (n : ℝ)) 2 =
      2 * Real.log 2 - 1 / 2 := by
    rw [kroneckerDetEquiv_one_one (Fintype.card_fin n) (Fintype.card_fin n) hn (by norm_num :
      (0 : ℝ) < 2), hf2, show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num]
    field_simp [hn_pos.ne']
  have he_pos : 0 < paperThm1Factor 2 := (paperThm1Factor_spec (by norm_num : (0 : ℝ) < 2)).1
  have hsqrt3 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1e_lt : 1 + paperThm1Factor 2 < 11 / 8 := by
    rw [paperThm1Factor_def, show (1 + 4 / (2 : ℝ)) = 3 by norm_num]
    linarith
  have hlog_lt : Real.log (1 + paperThm1Factor 2) < Real.log (11 / 8) :=
    Real.log_lt_log (by linarith) h1e_lt
  have h11_8 : Real.log (11 / 8) ≤ 2 * Real.log 2 - Real.log 3 + 1 / 32 := by
    have hmul : (11 / 8 : ℝ) = (4 / 3) * (33 / 32) := by norm_num
    have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h33 : Real.log (33 / 32) ≤ 1 / 32 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33 / 32)]
    rw [hmul, Real.log_mul (by norm_num) (by norm_num), h43]
    linarith
  have hpaper_lt : (1 / (n : ℝ)) * paperThm1DetEquivIsotropic n 2 <
      4 * Real.log 2 - 2 * Real.log 3 + 1 / 16 := by
    rw [paperThm1DetEquivIsotropic_def]
    have hneg : 0 < 2 * paperThm1Factor 2 ^ 2 / (n : ℝ) := by positivity
    have hdiv : (1 / (n : ℝ)) * (2 * (n : ℝ) * Real.log (1 + paperThm1Factor 2) -
        2 * paperThm1Factor 2 ^ 2) =
        2 * Real.log (1 + paperThm1Factor 2) - 2 * paperThm1Factor 2 ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hdiv]
    linarith
  have hgap : 1 / 5 < (1 / (n : ℝ)) *
      kroneckerDetEquiv (1 : Matrix (Fin n) (Fin n) ℂ)
        (1 : Matrix (Fin n) (Fin n) ℂ) (1 / (n : ℝ)) 2 -
      (1 / (n : ℝ)) * paperThm1DetEquivIsotropic n 2 := by
    have hlog2 := Real.log_two_lt_d9
    have hlog3 := Real.log_three_gt_d9
    linarith
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hnorm_eq : (1 / (n : ℝ)) * paperThm1DetEquivIsotropic n 2 =
        (1 / (n : ℝ)) * kroneckerDetEquiv (1 : Matrix (Fin n) (Fin n) ℂ)
          (1 : Matrix (Fin n) (Fin n) ℂ) (1 / (n : ℝ)) 2 :=
      congrArg ((1 / (n : ℝ)) * ·) heq
    linarith
  · rw [abs_sub_comm, abs_of_pos (by linarith)]
    exact hgap

/-- For any positive-semidefinite matrix `RbarR` on a nonempty finite index set and `ρ > 0`,
`δ > 0`, the paper's unnegated `(296)` resolvent `Q_r = (-ρ (I + δ RbarR))⁻¹` has negative
definite negation (equivalently, strictly negative quadratic form on nonzero vectors and failure of
positive semidefiniteness). -/
theorem theorem1_unnegated_resolvent_negDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {RbarR : Matrix ι ι ℂ} (hR : RbarR.PosSemidef) {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) :
    let Qr := (-((ρ : ℂ) • (1 + (δ : ℂ) • RbarR)))⁻¹
    (-Qr).PosDef ∧ ¬ Qr.PosSemidef ∧
      ∀ x : ι → ℂ, x ≠ 0 → (star x ⬝ᵥ (Qr *ᵥ x)).re < 0 := by
  dsimp only
  set A : Matrix ι ι ℂ := (ρ : ℂ) • (1 + (δ : ℂ) • RbarR)
  have h1d : (1 + (δ : ℂ) • RbarR).PosDef := posDef_one_add_smul_of_posSemidef hR hδ
  have hsmul : (ρ : ℂ) • (1 + (δ : ℂ) • RbarR) = ρ • (1 + (δ : ℂ) • RbarR) := by
    ext i j; simp [Complex.real_smul, mul_add]
  have hA_pos : A.PosDef := by
    dsimp only [A]; rw [hsmul]; exact h1d.smul hρ
  have hneg_inv : (-A)⁻¹ = -(A⁻¹) := Matrix.inv_eq_right_inv (by
    have hinv : A * A⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA_pos.isUnit)
    rw [neg_mul_neg, hinv])
  have hneg_neg_inv : -((-A)⁻¹) = A⁻¹ := by rw [hneg_inv, neg_neg]
  have hPosDef : (-((-A)⁻¹)).PosDef := by rw [hneg_neg_inv]; exact hA_pos.inv
  have hquad : ∀ x : ι → ℂ, x ≠ 0 → (star x ⬝ᵥ (((-A)⁻¹) *ᵥ x)).re < 0 := by
    intro x hx
    have hpos : 0 < RCLike.re (star x ⬝ᵥ ((-((-A)⁻¹)) *ᵥ x)) := hPosDef.re_dotProduct_pos hx
    have hdot : star x ⬝ᵥ ((-((-A)⁻¹)) *ᵥ x) = -(star x ⬝ᵥ (((-A)⁻¹) *ᵥ x)) := by
      simp [Matrix.neg_mulVec, dotProduct_neg]
    rw [hdot, map_neg] at hpos
    change 0 < -(star x ⬝ᵥ (((-A)⁻¹) *ᵥ x)).re at hpos
    linarith
  refine ⟨hPosDef, fun hpsd ↦ ?_, hquad⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : ι → ℂ := Pi.single i₀ 1
  have he_ne : e ≠ 0 := fun h0 ↦ by have := congrFun h0 i₀; simp [e] at this
  have hlt := hquad e he_ne
  have hge : 0 ≤ RCLike.re (star e ⬝ᵥ (((-A)⁻¹) *ᵥ e)) := hpsd.re_dotProduct_nonneg e
  change 0 ≤ (star e ⬝ᵥ (((-A)⁻¹) *ᵥ e)).re at hge
  linarith

/-! ### Private 1 × 1 Scalar-Identity Kronecker Helpers -/

private lemma posSemidef_smul_one_fin1 {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
  have h : (r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = r • 1 := by
    ext i j; simp [Complex.real_smul]
  rw [h]
  exact Matrix.PosSemidef.one.smul hr

private lemma smul_one_fin1_ne_zero {r : ℝ} (hr : r ≠ 0) :
    ((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ≠ 0 := by
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  simp [hr] at h00

private lemma one_fin1_ne_zero : (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠ 0 := by
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  simp at h00

private lemma kroneckerResolventR_smul_one_fin1 {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    kroneckerResolventR ((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) c =
      (((1 + c * r)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [kroneckerResolventR_def]
  refine Matrix.inv_eq_right_inv ?_
  have hne : (1 : ℂ) + (c : ℂ) * (r : ℂ) ≠ 0 := by
    exact_mod_cast (by nlinarith : 0 < 1 + c * r).ne'
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, hne]

private abbrev M1C := Matrix (Fin 1) (Fin 1) ℂ

private lemma trace_smul_one_mul_resolvent_fin1 {a r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    (((a : ℂ) • (1 : M1C)) * kroneckerResolventR ((r : ℂ) • (1 : M1C)) c).trace.re =
      a / (1 + c * r) := by
  rw [kroneckerResolventR_smul_one_fin1 hr hc]
  simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_one, mul_one, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]
  ring

private lemma trace_smul_one_mul_resolvent_sq_fin1 {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    ((((r : ℂ) • (1 : M1C)) * kroneckerResolventR ((r : ℂ) • (1 : M1C)) c) ^ 2).trace.re =
      (r / (1 + c * r)) ^ 2 := by
  rw [kroneckerResolventR_smul_one_fin1 hr hc, sq]
  simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_one, mul_one, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]
  ring

private lemma trace_resolvent_sq_mul_one_fin1 {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    (kroneckerResolventR ((r : ℂ) • (1 : M1C)) c ^ 2 * (1 : M1C)).trace.re =
      1 / (1 + c * r) ^ 2 := by
  rw [kroneckerResolventR_smul_one_fin1 hr hc, Matrix.mul_one, sq]
  simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_one, mul_one, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, one_div]
  rw [← sq, inv_pow]

private lemma det_one_add_smul_one_fin1 (r c : ℝ) :
    ((1 : M1C) + (c : ℂ) • ((r : ℂ) • (1 : M1C))).det.re = 1 + c * r := by
  rw [Matrix.det_unique]
  simp [Complex.mul_re]

private lemma kroneckerFixedPoint_fin1_eqs {a b α ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hρ : 0 < ρ) :
    let R1 : M1C := (a : ℂ) • 1
    let R2 : M1C := (b : ℂ) • 1
    let p := kroneckerFixedPoint R1 R2 α ρ
    0 < p.1 ∧ 0 < p.2 ∧
      p.1 = α * a / (1 + ρ * p.2 * a) ∧
      p.2 = α * b / (1 + ρ * p.1 * b) ∧
      kroneckerGammaR R1 R2 α ρ = p.1 ^ 2 / α ∧
      kroneckerGammaT R1 R2 α ρ = p.2 ^ 2 / α := by
  dsimp only
  set R1 : M1C := (a : ℂ) • 1; set R2 : M1C := (b : ℂ) • 1
  have hR1 : R1.PosSemidef := posSemidef_smul_one_fin1 ha.le
  have hR2 : R2.PosSemidef := posSemidef_smul_one_fin1 hb.le
  have hR1_ne : R1 ≠ 0 := smul_one_fin1_ne_zero ha.ne'
  have hR2_ne : R2 ≠ 0 := smul_one_fin1_ne_zero hb.ne'
  have hp1_pos := kroneckerFixedPoint_fst_pos hR1 hR1_ne hR2 hR2_ne hα hρ
  have hp2_pos := kroneckerFixedPoint_snd_pos hR1 hR1_ne hR2 hR2_ne hα hρ
  have hp1_eq := kroneckerFixedPoint_fst_eq hR1 hR1_ne hR2 hR2_ne hα hρ
  have hp2_eq := kroneckerFixedPoint_snd_eq hR1 hR1_ne hR2 hR2_ne hα hρ
  rw [trace_smul_one_mul_resolvent_fin1 ha.le (mul_pos hρ hp2_pos).le, ← mul_div_assoc] at hp1_eq
  rw [trace_smul_one_mul_resolvent_fin1 hb.le (mul_pos hρ hp1_pos).le, ← mul_div_assoc] at hp2_eq
  have hγR : kroneckerGammaR R1 R2 α ρ = (kroneckerFixedPoint R1 R2 α ρ).1 ^ 2 / α := by
    rw [kroneckerGammaR_def,
      trace_smul_one_mul_resolvent_sq_fin1 ha.le (mul_pos hρ hp2_pos).le, hp1_eq]
    field_simp [hα.ne']
  have hγT : kroneckerGammaT R1 R2 α ρ = (kroneckerFixedPoint R1 R2 α ρ).2 ^ 2 / α := by
    rw [kroneckerGammaT_def,
      trace_smul_one_mul_resolvent_sq_fin1 hb.le (mul_pos hρ hp1_pos).le, hp2_eq]
    field_simp [hα.ne']
  exact ⟨hp1_pos, hp2_pos, hp1_eq, hp2_eq, hγR, hγT⟩

private lemma hasDerivAt_kroneckerFixedPoint_right_fin1 {α ρ r₀ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hr₀ : 0 < r₀) :
    let p := kroneckerFixedPoint (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
    let γ := kroneckerGammaR (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
    let γt := kroneckerGammaT (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
    let Δ := 1 - ρ ^ 2 * γ * γt
    let b₂ := α / (1 + ρ * p.1 * r₀) ^ 2
    HasDerivAt (fun r : ℝ ↦ kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ)
      (-ρ * γ * b₂ / Δ, b₂ / Δ) r₀ := by
  dsimp only
  let R1 : ℝ → M1C := fun _ ↦ 1
  let R2 : ℝ → M1C := fun r ↦ ((max r (r₀ / 2) : ℝ) : ℂ) • (1 : M1C)
  have hPos : ∀ r, (R1 r).PosSemidef ∧ (R2 r).PosSemidef := fun r ↦
    ⟨Matrix.PosSemidef.one, posSemidef_smul_one_fin1 (le_trans (by positivity) (le_max_right _ _))⟩
  have hR1 : HasStrictFDerivAt R1 (0 : ℝ →L[ℝ] M1C) r₀ := hasStrictFDerivAt_const _ _
  let dR2 : ℝ →L[ℝ] M1C := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : M1C)
  have hEvR2 : R2 =ᶠ[𝓝 r₀] fun r : ℝ ↦ (r : ℂ) • (1 : M1C) := by
    filter_upwards [Ioi_mem_nhds (by linarith : r₀ / 2 < r₀)] with r hr
    simp only [R2, max_eq_left hr.le]
  have hR2_id : HasStrictFDerivAt (fun r : ℝ ↦ (r : ℂ) • (1 : M1C)) dR2 r₀ := by
    have h := (hasStrictFDerivAt_id (𝕜 := ℝ) (E := ℝ) r₀).smul_const (1 : M1C)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    ext i j; simp [Complex.real_smul]
  have hR2 : HasStrictFDerivAt R2 dR2 r₀ := hR2_id.congr_of_eventuallyEq hEvR2.symm
  have hmax : R2 r₀ = (r₀ : ℂ) • (1 : M1C) := by
    simp [R2, max_eq_left (by linarith : r₀ / 2 ≤ r₀)]
  have hFP := hasStrictFDerivAt_kroneckerFixedPoint_of_posSemidef hPos hR1 hR2
    one_fin1_ne_zero (by rw [hmax]; exact smul_one_fin1_ne_zero hr₀.ne') hα hρ
  have hEvFP : (fun r ↦ kroneckerFixedPoint (R1 r) (R2 r) α ρ) =ᶠ[𝓝 r₀]
      (fun r ↦ kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ) :=
    hEvR2.mono fun r hr ↦ by dsimp only; rw [hr]
  refine (hFP.hasFDerivAt.hasDerivAt.congr_of_eventuallyEq hEvFP.symm).congr_deriv ?_
  rw [hmax, kroneckerFixedPointFDeriv_apply]
  dsimp only [R1]
  have hp1_pos : 0 < (kroneckerFixedPoint (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ).1 := by
    simpa using (kroneckerFixedPoint_fin1_eqs one_pos hr₀ hα hρ).1
  have hdR2 : dR2 1 = (1 : M1C) := by simp [dR2]
  rw [hdR2, zero_apply, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, mul_zero,
    trace_resolvent_sq_mul_one_fin1 hr₀.le (mul_pos hρ hp1_pos).le]
  ext <;> simp <;> ring

private lemma hasDerivAt_kroneckerDetEquiv_right_fin1 {α ρ r₀ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hr₀ : 0 < r₀) :
    let p := kroneckerFixedPoint (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
    HasDerivAt (fun r : ℝ ↦ kroneckerDetEquiv (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ)
      (ρ * p.1 * p.2 / (α * r₀)) r₀ := by
  dsimp only
  obtain ⟨hp1_pos, hp2_pos, hp1_eq, hp2_eq, _, _⟩ :=
    kroneckerFixedPoint_fin1_eqs (a := 1) (b := r₀) one_pos hr₀ hα hρ
  simp only [Complex.ofReal_one, one_smul] at hp1_pos hp2_pos hp1_eq hp2_eq
  rw [mul_one, mul_one] at hp1_eq
  set p := kroneckerFixedPoint (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
  set γ := kroneckerGammaR (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
  set γt := kroneckerGammaT (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
  set Δ := 1 - ρ ^ 2 * γ * γt
  set b₂ := α / (1 + ρ * p.1 * r₀) ^ 2
  set fp := -ρ * γ * b₂ / Δ; set ftp := b₂ / Δ
  have hFP := hasDerivAt_kroneckerFixedPoint_right_fin1 hα hρ hr₀
  dsimp only at hFP
  have hfst : HasDerivAt (fun r : ℝ ↦
      (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).1) fp r₀ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r₀ hFP).congr_deriv
      (by dsimp only [fp, γ, γt, b₂, Δ, p]; rfl)
  have hsnd : HasDerivAt (fun r : ℝ ↦
      (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).2) ftp r₀ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r₀ hFP).congr_deriv
      (by dsimp only [ftp, γ, γt, b₂, Δ, p]; rfl)
  have hden1 : 0 < 1 + ρ * p.1 * r₀ := by positivity
  have hden2 : 0 < 1 + ρ * p.2 := by positivity
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + ρ *
      (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).1 * r))
      ((ρ * fp * r₀ + ρ * p.1) / (1 + ρ * p.1 * r₀)) r₀ :=
    ((((hfst.const_mul ρ).fun_mul (hasDerivAt_id r₀)).const_add 1).log hden1.ne').congr_deriv
      (by dsimp only [id_eq, p]; ring)
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + ρ *
      (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).2))
      ((ρ * ftp) / (1 + ρ * p.2)) r₀ :=
    (((hsnd.const_mul ρ).const_add 1).log hden2.ne').congr_deriv (by dsimp only [p])
  have h3 : HasDerivAt (fun r : ℝ ↦ (ρ / α) *
      (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).1 *
      (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).2)
      ((ρ / α) * (fp * p.2 + p.1 * ftp)) r₀ :=
    ((hfst.const_mul (ρ / α)).fun_mul hsnd).congr_deriv (by ring)
  have hEv : (fun r : ℝ ↦ kroneckerDetEquiv (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ) =
      fun r : ℝ ↦ Real.log (1 + ρ *
          (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).1 * r) +
        Real.log (1 + ρ * (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).2) -
        (ρ / α) * (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).1 *
          (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).2 := by
    funext r
    rw [kroneckerDetEquiv_def, det_one_add_smul_one_fin1,
      show (1 : M1C) + ((ρ * (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).2 : ℝ) :
        ℂ) • (1 : M1C) = (1 : M1C) + ((ρ * (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C))
        α ρ).2 : ℝ) : ℂ) • ((1 : ℝ) : ℂ) • (1 : M1C) by simp, det_one_add_smul_one_fin1,
      mul_one]
  rw [hEv]; refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
  have hinv1 : (1 + ρ * p.1 * r₀)⁻¹ = p.2 / (α * r₀) := by
    rw [hp2_eq]; field_simp [hα.ne', hr₀.ne', hden1.ne']
  have hinv2 : (1 + ρ * p.2)⁻¹ = p.1 / α := by
    rw [hp1_eq]; field_simp [hα.ne', hden2.ne']
  calc
    (ρ * fp * r₀ + ρ * p.1) / (1 + ρ * p.1 * r₀) + ρ * ftp / (1 + ρ * p.2) -
        (ρ / α) * (fp * p.2 + p.1 * ftp)
        = (ρ * fp * r₀ + ρ * p.1) * (1 + ρ * p.1 * r₀)⁻¹ + ρ * ftp * (1 + ρ * p.2)⁻¹ -
          (ρ / α) * (fp * p.2 + p.1 * ftp) := by simp only [div_eq_mul_inv]
    _ = (ρ * fp * r₀ + ρ * p.1) * (p.2 / (α * r₀)) + ρ * ftp * (p.1 / α) -
          (ρ / α) * (fp * p.2 + p.1 * ftp) := by rw [hinv1, hinv2]
    _ = ρ * p.1 * p.2 / (α * r₀) := by field_simp [hα.ne', hr₀.ne']; ring

private lemma strictMonoOn_kroneckerDetEquiv_right_fin1 {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    StrictMonoOn
      (fun r : ℝ ↦ kroneckerDetEquiv (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · exact (hasDerivAt_kroneckerDetEquiv_right_fin1 hα hρ hr).continuousAt.continuousWithinAt
  · have hr' : 0 < r := by simpa [interior_Ioi] using hr
    rw [(hasDerivAt_kroneckerDetEquiv_right_fin1 hα hρ hr').deriv]
    obtain ⟨hp1, hp2, _⟩ := kroneckerFixedPoint_fin1_eqs (a := 1) (b := r) one_pos hr' hα hρ
    simp only [Complex.ofReal_one, one_smul] at hp1 hp2; positivity

private lemma hasDerivAt_kroneckerVariance_right_fin1 {α ρ r₀ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hr₀ : 0 < r₀) :
    let p := kroneckerFixedPoint (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
    let γ := kroneckerGammaR (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
    let γt := kroneckerGammaT (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
    let Δ := 1 - ρ ^ 2 * γ * γt
    let b₂ := α / (1 + ρ * p.1 * r₀) ^ 2
    let fp := -ρ * γ * b₂ / Δ; let ftp := b₂ / Δ
    let γ' := 2 * p.1 * fp / α; let γt' := 2 * p.2 * ftp / α
    HasDerivAt (fun r : ℝ ↦ kroneckerGammaR (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ) γ' r₀ ∧
      HasDerivAt (fun r : ℝ ↦ kroneckerGammaT (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ) γt' r₀ ∧
      HasDerivAt (fun r : ℝ ↦ kroneckerVariance (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ)
        (ρ ^ 2 * (γ' * γt + γ * γt') / Δ) r₀ := by
  dsimp only
  set p := kroneckerFixedPoint (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
  set γ := kroneckerGammaR (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
  set γt := kroneckerGammaT (1 : M1C) ((r₀ : ℂ) • (1 : M1C)) α ρ
  set Δ := 1 - ρ ^ 2 * γ * γt; set b₂ := α / (1 + ρ * p.1 * r₀) ^ 2
  set fp := -ρ * γ * b₂ / Δ; set ftp := b₂ / Δ
  have hFP := hasDerivAt_kroneckerFixedPoint_right_fin1 hα hρ hr₀
  dsimp only at hFP
  have hfst : HasDerivAt (fun r : ℝ ↦
      (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).1) fp r₀ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r₀ hFP).congr_deriv
      (by dsimp only [fp, γ, γt, b₂, Δ, p]; rfl)
  have hsnd : HasDerivAt (fun r : ℝ ↦
      (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).2) ftp r₀ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r₀ hFP).congr_deriv
      (by dsimp only [ftp, γ, γt, b₂, Δ, p]; rfl)
  have hγ_ev : (fun r : ℝ ↦ kroneckerGammaR (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ) =ᶠ[𝓝 r₀]
      fun r : ℝ ↦ (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).1 ^ 2 / α := by
    filter_upwards [Ioi_mem_nhds hr₀] with r hr
    simpa using (kroneckerFixedPoint_fin1_eqs (a := 1) (b := r) one_pos hr hα hρ).2.2.2.2.1
  have hγt_ev : (fun r : ℝ ↦ kroneckerGammaT (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ) =ᶠ[𝓝 r₀]
      fun r : ℝ ↦ (kroneckerFixedPoint (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ).2 ^ 2 / α := by
    filter_upwards [Ioi_mem_nhds hr₀] with r hr
    simpa using (kroneckerFixedPoint_fin1_eqs (a := 1) (b := r) one_pos hr hα hρ).2.2.2.2.2
  have hγ : HasDerivAt (fun r : ℝ ↦ kroneckerGammaR (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ)
      (2 * p.1 * fp / α) r₀ :=
    (((hfst.pow 2).div_const α).congr_deriv (by ring)).congr_of_eventuallyEq hγ_ev
  have hγt : HasDerivAt (fun r : ℝ ↦ kroneckerGammaT (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ)
      (2 * p.2 * ftp / α) r₀ :=
    (((hsnd.pow 2).div_const α).congr_deriv (by ring)).congr_of_eventuallyEq hγt_ev
  have hΔ_pos : 0 < Δ := by
    have hlt := sq_mul_kroneckerGamma_lt_one Matrix.PosSemidef.one one_fin1_ne_zero
      (posSemidef_smul_one_fin1 hr₀.le) (smul_one_fin1_ne_zero hr₀.ne') hα hρ
    dsimp only [Δ, γ, γt]; linarith
  have hvar : HasDerivAt (fun r : ℝ ↦ kroneckerVariance (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ)
      (ρ ^ 2 * ((2 * p.1 * fp / α) * γt + γ * (2 * p.2 * ftp / α)) / Δ) r₀ := by
    have hlog := ((((hγ.const_mul (ρ ^ 2)).fun_mul hγt).const_sub 1).log hΔ_pos.ne').neg
    refine (hlog.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
      kroneckerVariance_def (1 : M1C) ((r : ℂ) • (1 : M1C)) α ρ)).congr_deriv ?_
    dsimp only [Δ]; field_simp [hΔ_pos.ne']; ring
  exact ⟨hγ, hγt, hvar⟩

/-! ### 3. Theorem 2 Missing `ρ ^ 2` Variance Factor -/

/-- For `1 × 1` channels with `D = P = 1`, `RR = RT = 100 • 1`, `α = 1`, and `ρ = 1 / 10`, all
standing covariance positivity and non-nullity hypotheses hold, yet the paper's variance argument
`1 - γ * γ̃` (missing `ρ ^ 2`) is strictly negative while `kroneckerVariance` is strictly positive.
-/
theorem theorem2_variance_arg_nonpos_without_rho_sq :
    let RR : Matrix (Fin 1) (Fin 1) ℂ := (100 : ℂ) • 1
    let RT : Matrix (Fin 1) (Fin 1) ℂ := (100 : ℂ) • 1
    let D : Matrix (Fin 1) (Fin 1) ℂ := 1
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    let RbarR := equivRxCorr RR D
    let RbarT := equivTxCorr RT P
    RR.PosSemidef ∧ RT.PosSemidef ∧ RbarR ≠ 0 ∧ RbarT ≠ 0 ∧
      1 - kroneckerGammaR RbarR RbarT 1 (1 / 10) * kroneckerGammaT RbarR RbarT 1 (1 / 10) < 0 ∧
      0 < kroneckerVariance RbarR RbarT 1 (1 / 10) := by
  dsimp only
  set R : Matrix (Fin 1) (Fin 1) ℂ := (100 : ℂ) • 1
  have hR_psd : R.PosSemidef := posSemidef_smul_one_fin1 (by norm_num)
  have hR_ne : R ≠ 0 := smul_one_fin1_ne_zero (by norm_num)
  have hRx : equivRxCorr R (1 : Matrix (Fin 1) (Fin 1) ℂ) = R := by simp [equivRxCorr_def]
  have hTx : equivTxCorr R (1 : Matrix (Fin 1) (Fin 1) ℂ) = R := by simp [equivTxCorr_def]
  rw [hRx, hTx]
  change R.PosSemidef ∧ R.PosSemidef ∧ R ≠ 0 ∧ R ≠ 0 ∧
    1 - kroneckerGammaR R R 1 (1 / 10) * kroneckerGammaT R R 1 (1 / 10) < 0 ∧
    0 < kroneckerVariance R R 1 (1 / 10)
  have h10 : (0 : ℝ) < 1 / 10 := by norm_num
  obtain ⟨hf_pos, hft_pos, hf_eq, hft_eq, hγR, hγT⟩ :=
    kroneckerFixedPoint_fin1_eqs (a := 100) (b := 100) (by norm_num) (by norm_num) zero_lt_one h10
  have h100 : ((100 : ℝ) : ℂ) • (1 : M1C) = R := by simp [R]
  rw [h100] at hf_pos hft_pos hf_eq hft_eq hγR hγT
  set p := kroneckerFixedPoint R R 1 (1 / 10)
  have hp1_mul : p.1 * (1 + 10 * p.2) = 100 := by
    have h1 : p.1 = 100 / (1 + 10 * p.2) := by
      change p.1 = _ at hf_eq; rw [hf_eq]; ring_nf
    exact (eq_div_iff (by positivity)).mp h1
  have hp2_mul : p.2 * (1 + 10 * p.1) = 100 := by
    have h2 : p.2 = 100 / (1 + 10 * p.1) := by
      change p.2 = _ at hft_eq; rw [hft_eq]; ring_nf
    exact (eq_div_iff (by positivity)).mp h2
  have hp_eq : p.1 = p.2 := calc
    p.1 = p.1 * (1 + 10 * p.2) - 10 * (p.1 * p.2) := by ring
    _ = p.2 * (1 + 10 * p.1) - 10 * (p.1 * p.2) := by rw [hp1_mul, hp2_mul]
    _ = p.2 := by ring
  have hquad : p.1 * (1 + 10 * p.1) = 100 := by rw [← hp_eq] at hp1_mul; exact hp1_mul
  have hf_gt2 : 2 < p.1 := by
    by_contra hle
    have : p.1 * (1 + 10 * p.1) ≤ 2 * (1 + 10 * 2) := by nlinarith [not_lt.mp hle, hf_pos]
    linarith
  refine ⟨hR_psd, hR_psd, hR_ne, hR_ne, ?_,
    kroneckerVariance_pos hR_psd hR_ne hR_psd hR_ne zero_lt_one h10⟩
  rw [hγR, hγT, div_one, div_one, ← hp_eq]
  nlinarith [sq_nonneg p.1]

/-- At `n = 1`, `RR = RT = 1`, `α = 1`, and `ρ = 2`, the paper's variance expression
`-log (1 - γ * γ̃)` (missing `ρ ^ 2`) strictly disagrees with `kroneckerVariance 1 1 1 2`. -/
theorem theorem2_variance_missing_rho_sq_ne :
    -Real.log (1 - kroneckerGammaR (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 2 *
        kroneckerGammaT (1 : Matrix (Fin 1) (Fin 1) ℂ)
          (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 2) ≠
      kroneckerVariance (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 2 := by
  have hf2 : isotropicKroneckerFactor 2 = 1 / 2 := by
    rw [isotropicKroneckerFactor_def]
    have h9 : Real.sqrt (1 + 4 * 2) = 3 := by
      rw [show (1 + 4 * (2 : ℝ)) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]; norm_num
  have hγR : kroneckerGammaR (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 2 = 1 / 4 := by
    have h := kroneckerGammaR_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl
      (by norm_num : (0 : ℝ) < 2)
    simp only [Nat.cast_one, div_one, hf2] at h
    rw [h]; norm_num
  have hγT : kroneckerGammaT (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 2 = 1 / 4 := by
    have h := kroneckerGammaT_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl
      (by norm_num : (0 : ℝ) < 2)
    simp only [Nat.cast_one, div_one, hf2] at h
    rw [h]; norm_num
  have hvar : kroneckerVariance (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 2 = -Real.log (3 / 4) := by
    have h := kroneckerVariance_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl
      (by norm_num : (0 : ℝ) < 2)
    simp only [Nat.cast_one, div_one, hf2] at h
    rw [h]; norm_num
  rw [hγR, hγT, hvar]
  have hlt : Real.log (3 / 4) < Real.log (1 - 1 / 4 * (1 / 4)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-! ### 4. Propositions 1 & 2 and Truncated-SVD Unitary Dimension Counterexamples -/

/-- Proposition 1 auxiliary scalar `δ(ρ)` from `arXiv:2510.20307v1`. -/
noncomputable def paperProp1Delta (ρ : ℝ) : ℝ :=
  (-ρ - 2 + Real.sqrt (ρ ^ 2 + 8 * ρ + 4)) / (2 * ρ)

/-- Explicit formula for `paperProp1Delta`. -/
theorem paperProp1Delta_def (ρ : ℝ) :
    paperProp1Delta ρ = (-ρ - 2 + Real.sqrt (ρ ^ 2 + 8 * ρ + 4)) / (2 * ρ) := by rfl

/-- Proposition 1 closed-form mean mutual information expression from `\eqref{MeanMIspecial}`. -/
noncomputable def paperProp1MI (M N : ℕ) (ρ : ℝ) : ℝ :=
  (M : ℝ) * Real.log (1 + 1 / (ρ * (1 + paperProp1Delta ρ))) +
    (N : ℝ) * Real.log (1 + paperProp1Delta ρ) -
    paperProp1Delta ρ / (1 + paperProp1Delta ρ)

/-- Explicit formula for `paperProp1MI`. -/
theorem paperProp1MI_def (M N : ℕ) (ρ : ℝ) :
    paperProp1MI M N ρ =
      (M : ℝ) * Real.log (1 + 1 / (ρ * (1 + paperProp1Delta ρ))) +
        (N : ℝ) * Real.log (1 + paperProp1Delta ρ) -
        paperProp1Delta ρ / (1 + paperProp1Delta ρ) := by rfl

/-- At `M = N = 1, ρ = 1`, Proposition 1 differs from `kroneckerDetEquiv 1 1 1 1`; moreover,
`paperProp1MI 1 1 ρ → +∞` as `ρ → 0⁺` whereas `kroneckerDetEquiv 1 1 1 ρ → 0`. -/
theorem prop1_isotropic_mean_counterexample :
    paperProp1MI 1 1 1 ≠
      kroneckerDetEquiv (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 ∧
    Tendsto (paperProp1MI 1 1) (𝓝[>] 0) atTop ∧
    Tendsto (fun ρ ↦
      kroneckerDetEquiv (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ρ)
      (𝓝[>] 0) (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsqrt13_gt : 3.6055 < Real.sqrt 13 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt13_lt : Real.sqrt 13 < 3.6056 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hδ_gt : 0.30275 < paperProp1Delta 1 := by
      rw [paperProp1Delta_def]; norm_num at *; linarith
    have hδ_lt : paperProp1Delta 1 < 0.3028 := by
      rw [paperProp1Delta_def]; norm_num at *; linarith
    have hsqrt5_gt : 2.236 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt5_lt : Real.sqrt 5 < 2.24 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have htrue : kroneckerDetEquiv (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 =
        2 * Real.log (1 + isotropicKroneckerFactor 1) - isotropicKroneckerFactor 1 ^ 2 := by
      simpa using kroneckerDetEquiv_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl
        zero_lt_one
    have hf1_eq : isotropicKroneckerFactor 1 = (-1 + Real.sqrt 5) / 2 := by
      rw [isotropicKroneckerFactor_def]; norm_num
    have hf1_pos : 0 < isotropicKroneckerFactor 1 := isotropicKroneckerFactor_pos zero_lt_one
    have hf1_sq : isotropicKroneckerFactor 1 ^ 2 = 1 - isotropicKroneckerFactor 1 := by
      linarith [isotropicKroneckerFactor_quadratic zero_lt_one]
    have h1f_sq : (1 + isotropicKroneckerFactor 1) ^ 2 = (3 + Real.sqrt 5) / 2 := by
      rw [hf1_eq]; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); ring_nf; linarith
    have hlog_true : 2 * Real.log (1 + isotropicKroneckerFactor 1) =
        Real.log ((3 + Real.sqrt 5) / 2) := by
      rw [show (2 : ℝ) * Real.log (1 + isotropicKroneckerFactor 1) =
          ((2 : ℕ) : ℝ) * Real.log (1 + isotropicKroneckerFactor 1) by norm_num,
        ← Real.log_pow, h1f_sq]
    have h5_2 : Real.log ((3 + Real.sqrt 5) / 2) ≤
        Real.log 5 - Real.log 2 + ((3 + Real.sqrt 5) / 5 - 1) := by
      have heq : (3 + Real.sqrt 5) / 2 = (5 / 2) * ((3 + Real.sqrt 5) / 5) := by ring
      rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num)]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (3 + Real.sqrt 5) / 5)]
    have htrue_lt : kroneckerDetEquiv (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 < 59 / 100 := by
      rw [htrue, hlog_true, hf1_sq, hf1_eq]
      have h5 := Real.log_five_lt_d9
      have h2 := Real.log_two_gt_d9
      linarith
    have hprop_eq : paperProp1MI 1 1 1 =
        Real.log (2 + paperProp1Delta 1) - paperProp1Delta 1 / (1 + paperProp1Delta 1) := by
      rw [paperProp1MI_def]
      have h1d : 0 < 1 + paperProp1Delta 1 := by linarith
      have hmul : (1 + 1 / (1 * (1 + paperProp1Delta 1))) * (1 + paperProp1Delta 1) =
          2 + paperProp1Delta 1 := by field_simp [h1d.ne']; ring
      simp only [Nat.cast_one, one_mul]
      rw [← Real.log_mul (by positivity) h1d.ne']
      have hmul' : (1 + 1 / (1 + paperProp1Delta 1)) * (1 + paperProp1Delta 1) =
          2 + paperProp1Delta 1 := by field_simp [h1d.ne']; ring
      rw [hmul']
    have h94 : Real.log (9 / 4) = 2 * Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = 3 ^ 2 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow, Real.log_pow]
      norm_num
    have h2d_eq : 2 + paperProp1Delta 1 = (9 / 4) * ((8 + 4 * paperProp1Delta 1) / 9) := by ring
    have hlog_sub : (4 * paperProp1Delta 1 - 1) / (8 + 4 * paperProp1Delta 1) ≤
        Real.log ((8 + 4 * paperProp1Delta 1) / 9) := by
      have hpos : 0 < (8 + 4 * paperProp1Delta 1) / 9 := by linarith
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      have hrew : 1 - ((8 + 4 * paperProp1Delta 1) / 9)⁻¹ =
          (4 * paperProp1Delta 1 - 1) / (8 + 4 * paperProp1Delta 1) := by
        field_simp [(by linarith : 8 + 4 * paperProp1Delta 1 ≠ 0)]; ring
      linarith
    have hsub1 : (21 / 1000 : ℝ) < (4 * paperProp1Delta 1 - 1) / (8 + 4 * paperProp1Delta 1) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    have hfrac : paperProp1Delta 1 / (1 + paperProp1Delta 1) < 235 / 1000 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have hprop_gt : 59 / 100 < paperProp1MI 1 1 1 := by
      rw [hprop_eq, h2d_eq, Real.log_mul (by norm_num) (by linarith), h94]
      have h3 := Real.log_three_gt_d9
      have h2 := Real.log_two_lt_d9
      linarith
    linarith
  · have hδ_eq : ∀ {ρ : ℝ}, 0 < ρ →
        paperProp1Delta ρ = 2 / (ρ + 2 + Real.sqrt (ρ ^ 2 + 8 * ρ + 4)) := by
      intro ρ hρ
      rw [paperProp1Delta_def]
      have hrad : 0 ≤ ρ ^ 2 + 8 * ρ + 4 := by positivity
      have hden : 0 < ρ + 2 + Real.sqrt (ρ ^ 2 + 8 * ρ + 4) := by positivity
      have hsq : Real.sqrt (ρ ^ 2 + 8 * ρ + 4) ^ 2 = ρ ^ 2 + 8 * ρ + 4 := Real.sq_sqrt hrad
      rw [div_eq_div_iff (by positivity) hden.ne']
      calc
        (-ρ - 2 + Real.sqrt (ρ ^ 2 + 8 * ρ + 4)) * (ρ + 2 + Real.sqrt (ρ ^ 2 + 8 * ρ + 4))
            = Real.sqrt (ρ ^ 2 + 8 * ρ + 4) ^ 2 - (ρ + 2) ^ 2 := by ring
        _ = (ρ ^ 2 + 8 * ρ + 4) - (ρ + 2) ^ 2 := by rw [hsq]
        _ = 2 * (2 * ρ) := by ring
    have hbound : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        Real.log (2 / (3 * ρ)) - 1 ≤ paperProp1MI 1 1 ρ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ρ hρ
      have hρ0 : 0 < ρ := hρ.1
      have hδ_pos : 0 < paperProp1Delta ρ := by
        rw [hδ_eq hρ0]; positivity
      have hsqrt_ge : 2 < Real.sqrt (ρ ^ 2 + 8 * ρ + 4) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      have hδ_lt : paperProp1Delta ρ < 1 / 2 := by
        rw [hδ_eq hρ0, div_lt_iff₀ (by positivity)]; linarith
      have hlog1 : Real.log (2 / (3 * ρ)) ≤ Real.log (1 + 1 / (ρ * (1 + paperProp1Delta ρ))) := by
        apply Real.log_le_log (by positivity)
        have h1 : 2 / (3 * ρ) ≤ 1 / (ρ * (1 + paperProp1Delta ρ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have hlog2 : 0 ≤ Real.log (1 + paperProp1Delta ρ) := Real.log_nonneg (by linarith)
      have hfrac : paperProp1Delta ρ / (1 + paperProp1Delta ρ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      rw [paperProp1MI_def, Nat.cast_one, one_mul, one_mul]
      linarith
    have hlog_top : Tendsto (fun ρ : ℝ ↦ Real.log (2 / (3 * ρ)) - 1) (𝓝[>] 0) atTop := by
      have hdiv : Tendsto (fun ρ : ℝ ↦ (2 / 3 : ℝ) * ρ⁻¹) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero
      have hdiv' : Tendsto (fun ρ : ℝ ↦ 2 / (3 * ρ)) (𝓝[>] 0) atTop :=
        hdiv.congr fun ρ ↦ by ring
      simp_rw [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right _ (-1) (Real.tendsto_log_atTop.comp hdiv')
    exact tendsto_atTop_mono' (𝓝[>] 0) hbound hlog_top
  · have h_ev : (fun ρ : ℝ ↦
        kroneckerDetEquiv (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ρ) =ᶠ[
          𝓝[>] 0]
        fun ρ ↦ 2 * Real.log (1 + ρ * isotropicKroneckerFactor ρ) -
          ρ * isotropicKroneckerFactor ρ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      simpa using kroneckerDetEquiv_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl hρ
    refine Tendsto.congr' h_ev.symm ?_
    have hf_eq : ∀ {ρ : ℝ}, 0 < ρ →
        isotropicKroneckerFactor ρ = 2 / (1 + Real.sqrt (1 + 4 * ρ)) := by
      intro ρ hρ
      rw [isotropicKroneckerFactor_def]
      have hden : 0 < 1 + Real.sqrt (1 + 4 * ρ) := by positivity
      have hsq : Real.sqrt (1 + 4 * ρ) ^ 2 = 1 + 4 * ρ := Real.sq_sqrt (by positivity)
      rw [div_eq_div_iff (by positivity) hden.ne']
      calc
        (-1 + Real.sqrt (1 + 4 * ρ)) * (1 + Real.sqrt (1 + 4 * ρ))
            = Real.sqrt (1 + 4 * ρ) ^ 2 - 1 := by ring
        _ = (1 + 4 * ρ) - 1 := by rw [hsq]
        _ = 2 * (2 * ρ) := by ring
    have hf_bd : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, 0 < isotropicKroneckerFactor ρ ∧
        isotropicKroneckerFactor ρ < 1 := by
      intro ρ hρ
      refine ⟨isotropicKroneckerFactor_pos hρ.1, ?_⟩
      rw [hf_eq hρ.1, div_lt_one (by positivity)]
      have h1 : 1 < Real.sqrt (1 + 4 * ρ) := by
        simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by linarith [hρ.1])
      linarith
    have hid_within : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hprod1 : Tendsto (fun ρ : ℝ ↦ ρ * isotropicKroneckerFactor ρ) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hid_within)
      · exact Eventually.of_forall fun _ ↦ norm_nonneg _
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ρ hρ
        rcases hf_bd ρ hρ with ⟨hpos, hlt⟩
        rw [Real.norm_of_nonneg (mul_nonneg hρ.1.le hpos.le)]
        nlinarith [hρ.1]
    have hprod2 : Tendsto (fun ρ : ℝ ↦ ρ * isotropicKroneckerFactor ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hid_within)
      · exact Eventually.of_forall fun _ ↦ norm_nonneg _
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ρ hρ
        rcases hf_bd ρ hρ with ⟨hpos, hlt⟩
        rw [Real.norm_of_nonneg (mul_nonneg hρ.1.le (sq_nonneg _))]
        have hsq_lt : isotropicKroneckerFactor ρ ^ 2 < 1 := by nlinarith
        nlinarith [hρ.1]
    have hlog : Tendsto (fun ρ : ℝ ↦ 2 * Real.log (1 + ρ * isotropicKroneckerFactor ρ))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ρ : ℝ ↦ 1 + ρ * isotropicKroneckerFactor ρ) (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_const_nhds.add hprod1
      have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      simpa [Real.log_one] using h2.const_mul 2
    simpa using hlog.sub hprod2

/-- At `n = 1, ρ = 1`, the Proposition 2 variance formula differs from `kroneckerVariance 1 1 1 1`.
-/
theorem prop2_isotropic_variance_counterexample :
    let f₀ := isotropicKroneckerFactor 1;
    -Real.log (1 - (1 / (1 + 1 * f₀)) * (1 / (1 + f₀))) ≠
      kroneckerVariance (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 := by
  dsimp only
  set f₀ := isotropicKroneckerFactor 1
  have hf₀_pos : 0 < f₀ := isotropicKroneckerFactor_pos zero_lt_one
  have hf₀_eq : f₀ = 1 / (1 + 1 * f₀) := isotropicKroneckerFactor_eq_one_div zero_lt_one
  have h1f : 1 / (1 + f₀) = f₀ := by simpa [one_mul] using hf₀_eq.symm
  have hvar : kroneckerVariance (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 =
      -Real.log (1 - f₀ ^ 4) := by
    have h := kroneckerVariance_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl
      zero_lt_one
    simpa using h
  have hf₀_lt1 : f₀ < 1 := by
    nlinarith [isotropicKroneckerFactor_quadratic zero_lt_one, sq_pos_of_pos hf₀_pos]
  have hpow : f₀ ^ 4 < f₀ ^ 2 := by
    have hsq : f₀ ^ 2 < 1 := by nlinarith
    have h4 : f₀ ^ 4 = f₀ ^ 2 * f₀ ^ 2 := by ring
    nlinarith [sq_pos_of_pos hf₀_pos]
  have harg_pos : 0 < 1 - f₀ ^ 2 := by nlinarith
  have hlt : Real.log (1 - f₀ ^ 2) < Real.log (1 - f₀ ^ 4) :=
    Real.log_lt_log harg_pos (by linarith)
  rw [← hf₀_eq, h1f, hvar]
  have hsq : f₀ * f₀ = f₀ ^ 2 := by ring
  rw [hsq]
  linarith

/-- For `S = 1 < 2 = M`, there is no `2 × 1` matrix `P` with `P * Pᴴ = 1` (nor `1 × 2` matrix `D`
with `Dᴴ * D = 1`), refuting the truncated-SVD unitary identities claimed in `arXiv:2510.20307v1`.
-/
theorem truncated_svd_unitary_impossible_of_lt :
    (¬ ∃ P : Matrix (Fin 2) (Fin 1) ℂ, P * Pᴴ = 1) ∧
    (¬ ∃ D : Matrix (Fin 1) (Fin 2) ℂ, Dᴴ * D = 1) := by
  have hP : ¬ ∃ P : Matrix (Fin 2) (Fin 1) ℂ, P * Pᴴ = 1 := by
    rintro ⟨P, hPP⟩
    have h00 : P 0 0 * star (P 0 0) = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hPP 0) 0
    have h11 : P 1 0 * star (P 1 0) = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hPP 1) 1
    have h01 : P 0 0 * star (P 1 0) = 0 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hPP 0) 1
    rcases mul_eq_zero.mp h01 with h0 | h1
    · simp [h0] at h00
    · have h1' : P 1 0 = 0 := by simpa using congrArg star h1
      simp [h1'] at h11
  refine ⟨hP, ?_⟩
  rintro ⟨D, hDD⟩
  apply hP
  refine ⟨Dᴴ, ?_⟩
  simpa using hDD

/-! ### Private Complex-Coordinate Gradient & Unit-Circle Helpers -/

private lemma hasFDerivAt_normSq_coord {d : ℕ} (m : Fin d) (z : Fin d → ℂ) :
    HasFDerivAt (fun v : Fin d → ℂ ↦ ‖v m‖ ^ 2)
      (((2 : ℕ) • (z m).re ^ 1) • (Complex.reCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) m)) +
        ((2 : ℕ) • (z m).im ^ 1) • (Complex.imCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) m))) z := by
  let rC : (Fin d → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj m)
  let iC : (Fin d → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj m)
  have heq : (fun v : Fin d → ℂ ↦ ‖v m‖ ^ 2) = fun v ↦ (v m).re ^ 2 + (v m).im ^ 2 := by
    funext v; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [heq]
  exact ((rC.hasFDerivAt (x := z)).pow 2).fun_add ((iC.hasFDerivAt (x := z)).pow 2)

private lemma hasFDerivAt_re_mul_conj_01 (z : Fin 2 → ℂ) :
    HasFDerivAt (fun v : Fin 2 → ℂ ↦ (v 0 * star (v 1)).re)
      (((z 1).re • Complex.reCLM.comp (ContinuousLinearMap.proj 0) +
          (z 0).re • Complex.reCLM.comp (ContinuousLinearMap.proj 1)) +
        ((z 1).im • Complex.imCLM.comp (ContinuousLinearMap.proj 0) +
          (z 0).im • Complex.imCLM.comp (ContinuousLinearMap.proj 1))) z := by
  let rC (m : Fin 2) : (Fin 2 → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj m)
  let iC (m : Fin 2) : (Fin 2 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj m)
  have heq : (fun v : Fin 2 → ℂ ↦ (v 0 * star (v 1)).re) =
      fun v ↦ (v 0).re * (v 1).re + (v 0).im * (v 1).im := by
    funext v; simp [Complex.mul_re]
  rw [heq]
  have h1 := ((rC 0).hasFDerivAt (x := z)).fun_mul ((rC 1).hasFDerivAt (x := z))
  have h2 := ((iC 0).hasFDerivAt (x := z)).fun_mul ((iC 1).hasFDerivAt (x := z))
  refine (h1.fun_add h2).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp [rC, iC]; ring

private lemma re_unitCircleProj_mul_conj (u₀ u₁ : ℂ) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0) :
    let p : Fin 2 → ℂ := fun i ↦ Complex.unitCircleProj ((![u₀, u₁]) i)
    ‖p 0‖ = 1 ∧ ‖p 1‖ = 1 ∧
      (p 0 * star (p 1)).re = (u₀ * star u₁).re / (‖u₀‖ * ‖u₁‖) := by
  dsimp only
  set p : Fin 2 → ℂ := fun i ↦ Complex.unitCircleProj ((![u₀, u₁]) i)
  have hn0 : ‖p 0‖ = 1 := Complex.norm_unitCircleProj _
  have hn1 : ‖p 1‖ = 1 := Complex.norm_unitCircleProj _
  have h0 : p 0 = u₀ / (‖u₀‖ : ℂ) := Complex.unitCircleProj_eq_div_norm hu₀
  have h1 : p 1 = u₁ / (‖u₁‖ : ℂ) := Complex.unitCircleProj_eq_div_norm hu₁
  refine ⟨hn0, hn1, ?_⟩
  change (p 0 * star (p 1)).re = _
  rw [h0, h1, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
    ← Complex.ofReal_mul, div_eq_mul_inv, ← Complex.ofReal_inv,
    mul_comm _ (((‖u₀‖ * ‖u₁‖ : ℝ)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul]
  ring

/-! ### 5. Algorithm 1 Ascent vs. Descent Counterexample -/

/-- For a valid `M = 2`, `Nt = Nr = N = L = K = 1` SIM architecture with PSD transmit correlation
`RT = !![2, 1; 1, 2]` and feasible phases `(φ₀, ψ₀)`, a projected gradient **ascent** step
strictly worsens (increases) the Gaussian-approximated outage probability `approxOutageObj`, while a
projected gradient **descent** step strictly improves (decreases) it. -/
theorem algorithm1_ascent_worsens_outage :
    let arch : SIMArchitecture 1 1 2 1 1 1 := ⟨!![1; 1], fun _ ↦ 1, 1, fun _ ↦ 1⟩
    let RR : Matrix (Fin 1) (Fin 1) ℂ := 1
    let RT : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 2]
    let φ₀ : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, Complex.I]
    let ψ₀ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let R : ℝ := simMeanMI arch RR RT (1 / 2) 1 φ₀ ψ₀
    RT.PosSemidef ∧ IsFeasibleSIMPhases φ₀ ψ₀ ∧ ∃ μ₁ > 0,
      let pD := projGradDescentStep arch RR RT (1 / 2) 1 R μ₁ 1 φ₀ ψ₀
      let pA := projGradAscentStep arch RR RT (1 / 2) 1 R μ₁ 1 φ₀ ψ₀
      approxOutageObj arch RR RT (1 / 2) 1 R pD.1 pD.2 <
        approxOutageObj arch RR RT (1 / 2) 1 R φ₀ ψ₀ ∧
      approxOutageObj arch RR RT (1 / 2) 1 R φ₀ ψ₀ <
        approxOutageObj arch RR RT (1 / 2) 1 R pA.1 pA.2 := by
  dsimp only
  let arch : SIMArchitecture 1 1 2 1 1 1 := ⟨!![1; 1], fun _ ↦ 1, 1, fun _ ↦ 1⟩
  let RR : Matrix (Fin 1) (Fin 1) ℂ := 1
  let RT : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 2]
  let φ₀ : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, Complex.I]
  let ψ₀ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
  let R : ℝ := simMeanMI arch RR RT (1 / 2) 1 φ₀ ψ₀
  have hRT_psd : RT.PosSemidef := by
    have hdecomp : RT = (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        !![(1 : ℂ), 1]ᴴ * !![(1 : ℂ), 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [RT, Matrix.mul_apply] <;> norm_num
    rw [hdecomp]
    exact Matrix.PosSemidef.one.add (Matrix.posSemidef_conjTranspose_mul_self _)
  have hFeas : IsFeasibleSIMPhases φ₀ ψ₀ := by
    rw [isFeasibleSIMPhases_iff]
    refine ⟨fun _ ↦ mem_unitModulusSet_iff.mpr fun i ↦ ?_,
      fun _ ↦ mem_unitModulusSet_iff.mpr fun _ ↦ by simp [ψ₀]⟩
    fin_cases i <;> simp [φ₀]
  let g : (Fin 2 → ℂ) → ℝ := fun v ↦
    2 * ‖v 0‖ ^ 2 + 2 * ‖v 1‖ ^ 2 + 2 * (v 0 * star (v 1)).re
  have hTx_eq : ∀ v : Fin 2 → ℂ,
      equivTxCorr RT (arch.txMatrix (Function.update φ₀ 0 v)) =
        (g v : ℂ) • (1 : M1C) := by
    intro v
    ext i j; fin_cases i; fin_cases j
    simp only [equivTxCorr_def, SIMArchitecture.txMatrix_def, txSIMMatrix_one_layer,
      Function.update_self, arch, RT, Matrix.mul_apply, Matrix.conjTranspose_apply,
      layerPhaseMatrix_def, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    apply Complex.ext
    · simp [g, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
    · simp [Complex.mul_im]; ring
  have hRx_eq : ∀ {ψ : Fin 1 → Fin 1 → ℂ}, (ψ 0 ∈ unitModulusSet 1) →
      equivRxCorr RR (arch.rxMatrix ψ) = (1 : M1C) := by
    intro ψ hψ
    rw [equivRxCorr_def, SIMArchitecture.rxMatrix_def, rxSIMMatrix_one_layer,
      show arch.U₁ = (1 : M1C) from rfl, Matrix.one_mul, Matrix.mul_one,
      layerPhaseMatrix_mul_conjTranspose hψ]
  have hφ₀_upd : Function.update φ₀ 0 (φ₀ 0) = φ₀ := Function.update_eq_self 0 φ₀
  have hg0 : g (φ₀ 0) = 4 := by simp [g, φ₀]; norm_num
  have hRx₀ : equivRxCorr RR (arch.rxMatrix ψ₀) = 1 :=
    hRx_eq ((isFeasibleSIMPhases_iff φ₀ ψ₀).mp hFeas |>.2 0)
  have hTx₀ : equivTxCorr RT (arch.txMatrix φ₀) = ((4 : ℝ) : ℂ) • (1 : M1C) := by
    have h := hTx_eq (φ₀ 0)
    rwa [hφ₀_upd, hg0] at h
  have hg_fderiv := (((hasFDerivAt_normSq_coord (0 : Fin 2) (φ₀ 0)).const_mul 2).fun_add
      ((hasFDerivAt_normSq_coord (1 : Fin 2) (φ₀ 0)).const_mul 2)).fun_add
    ((hasFDerivAt_re_mul_conj_01 (φ₀ 0)).const_mul 2)
  have hg_diff : DifferentiableAt ℝ g (φ₀ 0) := hg_fderiv.differentiableAt
  have hg_grad : Matrix.conjWirtingerGrad g (φ₀ 0) = ![2 + Complex.I, 1 + 2 * Complex.I] := by
    ext m
    rw [Matrix.conjWirtingerGrad_of_hasFDerivAt_real hg_fderiv m]
    fin_cases m
    · simp [φ₀]; ring
    · simp [φ₀]; ring
  let C : ℝ → ℝ := fun r ↦ kroneckerDetEquiv (1 : M1C) ((r : ℂ) • (1 : M1C)) (1 / 2) 1
  let V : ℝ → ℝ := fun r ↦ kroneckerVariance (1 : M1C) ((r : ℂ) • (1 : M1C)) (1 / 2) 1
  let hObj : ℝ → ℝ := fun r ↦ cdf (gaussianReal 0 1) ((R - C r) / Real.sqrt (V r))
  have hR_eq : R = C 4 := by dsimp only [R, C]; rw [simMeanMI_def, hRx₀, hTx₀]
  have hC4 := hasDerivAt_kroneckerDetEquiv_right_fin1 (α := 1 / 2) (ρ := 1) (r₀ := 4)
    (by norm_num) one_pos (by norm_num)
  obtain ⟨_, _, hV4⟩ := hasDerivAt_kroneckerVariance_right_fin1 (α := 1 / 2) (ρ := 1) (r₀ := 4)
    (by norm_num) one_pos (by norm_num)
  have hV4_pos : 0 < V 4 := kroneckerVariance_pos Matrix.PosSemidef.one one_fin1_ne_zero
    (posSemidef_smul_one_fin1 (by norm_num)) (smul_one_fin1_ne_zero (by norm_num))
    (by norm_num) one_pos
  set p4 := kroneckerFixedPoint (1 : M1C) (((4 : ℝ) : ℂ) • (1 : M1C)) (1 / 2) 1
  set C' : ℝ := 1 * p4.1 * p4.2 / ((1 / 2 : ℝ) * 4)
  have hp4_pos := kroneckerFixedPoint_fin1_eqs (a := 1) (b := 4) (α := 1 / 2) (ρ := 1)
    one_pos (by norm_num) (by norm_num) one_pos
  have hC'_pos : 0 < C' := by
    have hp4' := hp4_pos
    simp only [Complex.ofReal_one, one_smul] at hp4'
    have h1 : 0 < p4.1 := hp4'.1
    have h2 : 0 < p4.2 := hp4'.2.1
    dsimp only [C']; positivity
  have hZ4 : HasDerivAt (fun r ↦ (R - C r) / Real.sqrt (V r)) (-C' / Real.sqrt (V 4)) 4 := by
    have hnum : HasDerivAt (fun r ↦ R - C r) (-C') 4 :=
      ((hasDerivAt_const 4 R).sub hC4).congr_deriv (by dsimp only [C', p4]; ring)
    have hden : HasDerivAt (fun r ↦ Real.sqrt (V r)) _ 4 :=
      (Real.hasDerivAt_sqrt hV4_pos.ne').comp 4 hV4
    have hsq_ne : Real.sqrt (V 4) ≠ 0 := (Real.sqrt_pos.mpr hV4_pos).ne'
    refine (hnum.fun_div hden hsq_ne).congr_deriv ?_
    rw [sub_eq_zero.mpr hR_eq, zero_mul, sub_zero]
    field_simp [hsq_ne]
  have hhObj4 : HasDerivAt hObj (gaussianPDFReal 0 1 0 * (-C' / Real.sqrt (V 4))) 4 := by
    have hcdf := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      ((R - C 4) / Real.sqrt (V 4))
    have h0 : (R - C 4) / Real.sqrt (V 4) = 0 := by rw [sub_eq_zero.mpr hR_eq, zero_div]
    exact (hcdf.comp 4 hZ4).congr_deriv (by rw [h0])
  set d : ℝ := -(gaussianPDFReal 0 1 0 * (-C' / Real.sqrt (V 4)))
  have hpdf_pos : 0 < gaussianPDFReal 0 1 0 := by rw [gaussianPDFReal_def]; positivity
  have hd_pos : 0 < d := by
    have hd_eq : d = gaussianPDFReal 0 1 0 * (C' / Real.sqrt (V 4)) := by dsimp only [d]; ring
    rw [hd_eq]; positivity
  have hObj_eq : (fun v ↦ approxOutageObj arch RR RT (1 / 2) 1 R (Function.update φ₀ 0 v) ψ₀) =
      fun v ↦ hObj (g v) := by
    funext v
    simp only [approxOutageObj_def, outageZScore_def, simMeanMI_def, simVarMI_def, hRx₀,
      hTx_eq v, hObj, C, V]
  have hgrad_obj : Matrix.conjWirtingerGrad
      (fun v ↦ approxOutageObj arch RR RT (1 / 2) 1 R (Function.update φ₀ 0 v) ψ₀) (φ₀ 0) =
      (-d : ℂ) • ![2 + Complex.I, 1 + 2 * Complex.I] := by
    rw [hObj_eq, conjWirtingerGrad_comp_real (by rw [hg0]; exact hhObj4) hg_diff, hg_grad]
    congr 1; simp [d]
  refine ⟨hRT_psd, hFeas, 1 / (4 * d), by positivity, ?_⟩
  set μ₁ : ℝ := 1 / (4 * d)
  set pD := projGradDescentStep arch RR RT (1 / 2) 1 R μ₁ 1 φ₀ ψ₀
  set pA := projGradAscentStep arch RR RT (1 / 2) 1 R μ₁ 1 φ₀ ψ₀
  have hμd : μ₁ * d = 1 / 4 := by dsimp only [μ₁]; field_simp [hd_pos.ne']
  have hpD0 : pD.1 0 = fun i ↦
      Complex.unitCircleProj ((![3 / 2 + Complex.I / 4, 1 / 4 + 3 / 2 * Complex.I]) i) := by
    dsimp only [pD]; rw [projGradDescentStep_def]; dsimp only
    rw [hgrad_obj]
    have hμdC : (μ₁ : ℂ) * (d : ℂ) = (1 / 4 : ℂ) := by
      rw [← Complex.ofReal_mul, hμd]; norm_num
    ext m
    refine congrArg Complex.unitCircleProj ?_
    fin_cases m
    · simp only [φ₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc (1 : ℂ) - (μ₁ : ℂ) * (-(d : ℂ) * (2 + Complex.I))
          = 1 + ((μ₁ : ℂ) * (d : ℂ)) * (2 + Complex.I) := by ring
        _ = 3 / 2 + Complex.I / 4 := by rw [hμdC]; ring
    · simp only [φ₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc Complex.I - (μ₁ : ℂ) * (-(d : ℂ) * (1 + 2 * Complex.I))
          = Complex.I + ((μ₁ : ℂ) * (d : ℂ)) * (1 + 2 * Complex.I) := by ring
        _ = 1 / 4 + 3 / 2 * Complex.I := by rw [hμdC]; ring
  have hpA0 : pA.1 0 = fun i ↦
      Complex.unitCircleProj ((![1 / 2 - Complex.I / 4, -1 / 4 + 1 / 2 * Complex.I]) i) := by
    dsimp only [pA]; rw [projGradAscentStep_def]; dsimp only
    rw [hgrad_obj]
    have hμdC : (μ₁ : ℂ) * (d : ℂ) = (1 / 4 : ℂ) := by
      rw [← Complex.ofReal_mul, hμd]; norm_num
    ext m
    refine congrArg Complex.unitCircleProj ?_
    fin_cases m
    · simp only [φ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc (1 : ℂ) + (μ₁ : ℂ) * (-(d : ℂ) * (2 + Complex.I))
          = 1 - ((μ₁ : ℂ) * (d : ℂ)) * (2 + Complex.I) := by ring
        _ = 1 / 2 - Complex.I / 4 := by rw [hμdC]; ring
    · simp only [φ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc Complex.I + (μ₁ : ℂ) * (-(d : ℂ) * (1 + 2 * Complex.I))
          = Complex.I - ((μ₁ : ℂ) * (d : ℂ)) * (1 + 2 * Complex.I) := by ring
        _ = -1 / 4 + 1 / 2 * Complex.I := by rw [hμdC]; ring
  have hpD_feas := isFeasibleSIMPhases_projGradDescentStep arch RR RT (1 / 2) 1 R μ₁ 1 φ₀ ψ₀
  have hpA_feas := isFeasibleSIMPhases_projGradAscentStep arch RR RT (1 / 2) 1 R μ₁ 1 φ₀ ψ₀
  have hgt_four : 4 < g (pD.1 0) := by
    set u₀ : ℂ := 3 / 2 + Complex.I / 4; set u₁ : ℂ := 1 / 4 + 3 / 2 * Complex.I
    have hu₀ : u₀ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; norm_num [u₀] at this
    have hu₁ : u₁ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; norm_num [u₁] at this
    obtain ⟨hn0, hn1, hre⟩ := re_unitCircleProj_mul_conj u₀ u₁ hu₀ hu₁
    rw [← hpD0] at hn0 hn1 hre
    have hre_u : (u₀ * star u₁).re = 3 / 4 := by simp [u₀, u₁, Complex.mul_re]; norm_num
    have hnu : 0 < ‖u₀‖ * ‖u₁‖ := mul_pos (norm_pos_iff.mpr hu₀) (norm_pos_iff.mpr hu₁)
    have hre_pos : 0 < (pD.1 0 0 * star (pD.1 0 1)).re := by rw [hre, hre_u]; positivity
    dsimp only [g]; rw [hn0, hn1]; linarith
  have hpA_pos_and_lt : 0 < g (pA.1 0) ∧ g (pA.1 0) < 4 := by
    set w₀ : ℂ := 1 / 2 - Complex.I / 4; set w₁ : ℂ := -1 / 4 + 1 / 2 * Complex.I
    have hw₀ : w₀ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; norm_num [w₀] at this
    have hw₁ : w₁ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; norm_num [w₁] at this
    obtain ⟨hn0, hn1, hre⟩ := re_unitCircleProj_mul_conj w₀ w₁ hw₀ hw₁
    rw [← hpA0] at hn0 hn1 hre
    have hre_w : (w₀ * star w₁).re = -1 / 4 := by simp [w₀, w₁, Complex.mul_re]; norm_num
    have hnw : 0 < ‖w₀‖ * ‖w₁‖ := mul_pos (norm_pos_iff.mpr hw₀) (norm_pos_iff.mpr hw₁)
    have hre_neg : (pA.1 0 0 * star (pA.1 0 1)).re < 0 := by
      rw [hre, hre_w]; exact div_neg_of_neg_of_pos (by norm_num) hnw
    have hbd : -1 ≤ (pA.1 0 0 * star (pA.1 0 1)).re := neg_le_of_abs_le (by
      calc
        |(pA.1 0 0 * star (pA.1 0 1)).re| ≤ ‖pA.1 0 0 * star (pA.1 0 1)‖ :=
          Complex.abs_re_le_norm _
        _ = 1 := by simp [hn0, hn1])
    dsimp only [g]; rw [hn0, hn1]; exact ⟨by linarith, by linarith⟩
  have hmono := strictMonoOn_kroneckerDetEquiv_right_fin1 (α := 1 / 2) (ρ := 1)
    (by norm_num) one_pos
  have hpD_upd : Function.update φ₀ 0 (pD.1 0) = pD.1 := by ext l m; fin_cases l; simp
  have hpA_upd : Function.update φ₀ 0 (pA.1 0) = pA.1 := by ext l m; fin_cases l; simp
  have hRxD : equivRxCorr RR (arch.rxMatrix pD.2) = 1 :=
    hRx_eq (((isFeasibleSIMPhases_iff pD.1 pD.2).mp hpD_feas).2 0)
  have hRxA : equivRxCorr RR (arch.rxMatrix pA.2) = 1 :=
    hRx_eq (((isFeasibleSIMPhases_iff pA.1 pA.2).mp hpA_feas).2 0)
  have hTxD : equivTxCorr RT (arch.txMatrix pD.1) = (g (pD.1 0) : ℂ) • 1 := by
    rw [← hpD_upd]; exact hTx_eq (pD.1 0)
  have hTxA : equivTxCorr RT (arch.txMatrix pA.1) = (g (pA.1 0) : ℂ) • 1 := by
    rw [← hpA_upd]; exact hTx_eq (pA.1 0)
  have hZ0 : outageZScore arch RR RT (1 / 2) 1 R φ₀ ψ₀ = 0 := by
    rw [outageZScore_def, show simMeanMI arch RR RT (1 / 2) 1 φ₀ ψ₀ = R from rfl, sub_self,
      zero_div]
  have hZD : outageZScore arch RR RT (1 / 2) 1 R pD.1 pD.2 < 0 := by
    rw [outageZScore_def, simMeanMI_def, simVarMI_def, hRxD, hTxD]
    have hltC : R < C (g (pD.1 0)) := by
      rw [hR_eq]
      exact hmono (by norm_num) (show (0 : ℝ) < g (pD.1 0) by linarith) hgt_four
    have hVD_pos : 0 < V (g (pD.1 0)) := kroneckerVariance_pos Matrix.PosSemidef.one
      one_fin1_ne_zero (posSemidef_smul_one_fin1 (by linarith))
      (smul_one_fin1_ne_zero (by linarith)) (by norm_num) one_pos
    exact div_neg_of_neg_of_pos (sub_neg.mpr hltC) (Real.sqrt_pos.mpr hVD_pos)
  have hZA : 0 < outageZScore arch RR RT (1 / 2) 1 R pA.1 pA.2 := by
    rw [outageZScore_def, simMeanMI_def, simVarMI_def, hRxA, hTxA]
    have hltC : C (g (pA.1 0)) < R := by
      rw [hR_eq]; exact hmono hpA_pos_and_lt.1 (by norm_num) hpA_pos_and_lt.2
    have hVA_pos : 0 < V (g (pA.1 0)) := kroneckerVariance_pos Matrix.PosSemidef.one
      one_fin1_ne_zero (posSemidef_smul_one_fin1 hpA_pos_and_lt.1.le)
      (smul_one_fin1_ne_zero hpA_pos_and_lt.1.ne') (by norm_num) one_pos
    exact div_pos (sub_pos.mpr hltC) (Real.sqrt_pos.mpr hVA_pos)
  have hstrict := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  refine ⟨?_, ?_⟩
  · rw [approxOutageObj_def, approxOutageObj_def, hZ0]; exact hstrict hZD
  · rw [approxOutageObj_def, approxOutageObj_def, hZ0]; exact hstrict hZA

/-! ### Private Shared 1 × 1 Dual-SIM Setup for Proposition 3 and Lemmas 1–2 -/

private lemma equivTxCorr_arch11_update (v : Fin 1 → ℂ) :
    let arch : SIMArchitecture 1 1 1 1 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
    let φ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    equivTxCorr (1 : M1C) (arch.txMatrix (Function.update φ 0 v)) =
      ((‖v 0‖ ^ 2 : ℝ) : ℂ) • (1 : M1C) := by
  ext i j; fin_cases i; fin_cases j
  simp only [equivTxCorr_def, SIMArchitecture.txMatrix_def, txSIMMatrix_one_layer,
    Function.update_self, Matrix.mul_apply, Matrix.conjTranspose_apply, layerPhaseMatrix_def,
    Matrix.diagonal_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  apply Complex.ext
  · simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

private lemma equivRxCorr_arch11 :
    let arch : SIMArchitecture 1 1 1 1 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
    let ψ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    equivRxCorr (1 : M1C) (arch.rxMatrix ψ) = (1 : M1C) := by
  dsimp only
  rw [equivRxCorr_def, SIMArchitecture.rxMatrix_def, rxSIMMatrix_one_layer,
    show (⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩ : SIMArchitecture 1 1 1 1 1 1).U₁ = 1 from rfl,
    Matrix.one_mul, Matrix.mul_one,
    show (fun _ : Fin 1 ↦ (1 : ℂ)) = (1 : Fin 1 → ℂ) from rfl,
    layerPhaseMatrix_mul_conjTranspose (one_mem_unitModulusSet 1)]

private lemma normSq_fin1_diff_and_grad :
    DifferentiableAt ℝ (fun v : Fin 1 → ℂ ↦ ‖v 0‖ ^ 2) (fun _ ↦ 1) ∧
    Matrix.conjWirtingerGrad (fun v : Fin 1 → ℂ ↦ ‖v 0‖ ^ 2) (fun _ ↦ 1) 0 = 1 := by
  have hfd := hasFDerivAt_normSq_coord (0 : Fin 1) (fun _ ↦ 1)
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [Matrix.conjWirtingerGrad_of_hasFDerivAt_real hfd 0]
  simp

/-! ### 6. Proposition 3 Missing Gaussian PDF Factor -/

/-- On the `1 × 1` single-layer SIM architecture with `φ = ψ = 1`, `α = ρ = 1`, and `R = C̄(φ, ψ)`,
the Wirtinger gradient of `approxOutageObj` differs from the Wirtinger gradient of `outageZScore`
(which is the right-hand side of Proposition 3, missing the Gaussian PDF factor `(2π)^(-1/2)`). -/
theorem prop3_missing_gaussian_pdf_counterexample :
    let arch : SIMArchitecture 1 1 1 1 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
    let φ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let ψ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let R : ℝ := simMeanMI arch 1 1 1 1 φ ψ
    Matrix.conjWirtingerGrad
        (fun v ↦ approxOutageObj arch 1 1 1 1 R (Function.update φ 0 v) ψ) (φ 0) ≠
      Matrix.conjWirtingerGrad
        (fun v ↦ outageZScore arch 1 1 1 1 R (Function.update φ 0 v) ψ) (φ 0) := by
  dsimp only
  let arch : SIMArchitecture 1 1 1 1 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
  let φ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
  let ψ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
  let R : ℝ := simMeanMI arch 1 1 1 1 φ ψ
  let C : ℝ → ℝ := fun r ↦ kroneckerDetEquiv (1 : M1C) ((r : ℂ) • (1 : M1C)) 1 1
  let V : ℝ → ℝ := fun r ↦ kroneckerVariance (1 : M1C) ((r : ℂ) • (1 : M1C)) 1 1
  let Z : ℝ → ℝ := fun r ↦ (R - C r) / Real.sqrt (V r)
  have hC1 := hasDerivAt_kroneckerDetEquiv_right_fin1 (α := 1) (ρ := 1) (r₀ := 1)
    one_pos one_pos one_pos
  obtain ⟨_, _, hV1⟩ := hasDerivAt_kroneckerVariance_right_fin1 (α := 1) (ρ := 1) (r₀ := 1)
    one_pos one_pos one_pos
  have hV1_pos : 0 < V 1 := by
    dsimp only [V]
    simp only [Complex.ofReal_one, one_smul]
    exact kroneckerVariance_pos Matrix.PosSemidef.one one_fin1_ne_zero
      Matrix.PosSemidef.one one_fin1_ne_zero one_pos one_pos
  have hR_eq : R = C 1 := by
    dsimp only [R, C]; rw [simMeanMI_def, equivRxCorr_arch11]
    have htx : equivTxCorr (1 : M1C) (arch.txMatrix (Function.update φ 0 (φ 0))) =
        ((‖φ 0 0‖ ^ 2 : ℝ) : ℂ) • (1 : M1C) := equivTxCorr_arch11_update (φ 0)
    rw [Function.update_eq_self] at htx
    have hnorm : ‖φ 0 0‖ ^ 2 = (1 : ℝ) := by simp [φ]
    rw [htx, hnorm]
  set p1 := kroneckerFixedPoint (1 : M1C) (1 : M1C) 1 1
  set C' : ℝ := 1 * p1.1 * p1.2 / (1 * 1)
  have hp1_pos := kroneckerFixedPoint_fin1_eqs (a := 1) (b := 1) one_pos one_pos one_pos one_pos
  have hC'_pos : 0 < C' := by
    have h1 : 0 < p1.1 := by simpa only [Complex.ofReal_one, one_smul] using hp1_pos.1
    have h2 : 0 < p1.2 := by simpa only [Complex.ofReal_one, one_smul] using hp1_pos.2.1
    dsimp only [C']; positivity
  have hZ_deriv : HasDerivAt Z (-C' / Real.sqrt (V 1)) 1 := by
    have hnum : HasDerivAt (fun r ↦ R - C r) (-C') 1 := by
      refine ((hasDerivAt_const 1 R).fun_sub hC1).congr_deriv ?_
      dsimp only [C', p1]; simp only [Complex.ofReal_one, one_smul]; ring
    have hden : HasDerivAt (fun r ↦ Real.sqrt (V r)) _ 1 :=
      (Real.hasDerivAt_sqrt hV1_pos.ne').comp 1 hV1
    have hsq_ne : Real.sqrt (V 1) ≠ 0 := (Real.sqrt_pos.mpr hV1_pos).ne'
    refine (hnum.fun_div hden hsq_ne).congr_deriv ?_
    have hRC : R - C 1 = 0 := sub_eq_zero.mpr hR_eq
    rw [hRC, zero_mul, sub_zero]
    field_simp [hsq_ne]
  have hZ_eq : (fun v ↦ outageZScore arch 1 1 1 1 R (Function.update φ 0 v) ψ) =
      fun v ↦ Z (‖v 0‖ ^ 2) := by
    funext v; dsimp only [Z, C, V]
    rw [outageZScore_def, simMeanMI_def, simVarMI_def, equivRxCorr_arch11,
      equivTxCorr_arch11_update v]
  have hObj_eq : (fun v ↦ approxOutageObj arch 1 1 1 1 R (Function.update φ 0 v) ψ) =
      fun v ↦ cdf (gaussianReal 0 1) (outageZScore arch 1 1 1 1 R (Function.update φ 0 v) ψ) := by
    funext v; rw [approxOutageObj_def]
  obtain ⟨hg_diff, hg_grad⟩ := normSq_fin1_diff_and_grad
  have hg1 : ‖φ 0 0‖ ^ 2 = (1 : ℝ) := by simp [φ]
  have hZ_at : HasDerivAt Z (-C' / Real.sqrt (V 1)) (‖φ 0 0‖ ^ 2) := by
    rw [hg1]; exact hZ_deriv
  have hZ_diff : DifferentiableAt ℝ
      (fun v ↦ outageZScore arch 1 1 1 1 R (Function.update φ 0 v) ψ) (φ 0) := by
    rw [hZ_eq]; exact hZ_at.differentiableAt.comp (φ 0) hg_diff
  have hZ_grad0 : Matrix.conjWirtingerGrad
      (fun v ↦ outageZScore arch 1 1 1 1 R (Function.update φ 0 v) ψ) (φ 0) 0 ≠ 0 := by
    rw [hZ_eq, conjWirtingerGrad_comp_real hZ_at hg_diff, Pi.smul_apply,
      smul_eq_mul, hg_grad, mul_one, Ne, Complex.ofReal_eq_zero]
    exact (div_neg_of_neg_of_pos (neg_lt_zero.mpr hC'_pos) (Real.sqrt_pos.mpr hV1_pos)).ne
  have hZ0 : outageZScore arch 1 1 1 1 R (Function.update φ 0 (φ 0)) ψ = 0 := by
    rw [congrFun hZ_eq (φ 0), hg1]; dsimp only [Z]; rw [sub_eq_zero.mpr hR_eq, zero_div]
  have hcdf0 := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0
  have hpdf_ne : (gaussianPDFReal 0 1 0 : ℂ) ≠ 1 := by
    rw [Ne, Complex.ofReal_eq_one, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    norm_num
    rw [← mul_inv, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi), mul_comm Real.pi 2]
    have h2pi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hsqrt : 1 < Real.sqrt (2 * Real.pi) := by
      simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one h2pi
    exact (inv_lt_one_of_one_lt₀ hsqrt).ne
  intro heq
  have h0 := congrFun heq 0
  rw [hObj_eq, conjWirtingerGrad_comp_real (by rw [hZ0]; exact hcdf0) hZ_diff, Pi.smul_apply,
    smul_eq_mul] at h0
  have h0' : ((gaussianPDFReal 0 1 0 : ℂ) - 1) * Matrix.conjWirtingerGrad
      (fun v ↦ outageZScore arch 1 1 1 1 R (Function.update φ 0 v) ψ) (φ 0) 0 = 0 := by
    linear_combination h0
  rcases mul_eq_zero.mp h0' with hc | hg
  · exact hpdf_ne (sub_eq_zero.mp hc)
  · exact hZ_grad0 hg

end Papers.arxiv_2510_20307
