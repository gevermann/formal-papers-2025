module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Juhwan Lee,
   Jungwoo Lee, Jung-Bin Kim, Wonjae Shin, H. Vincent Poor, "Rate-Matching Framework for
   RSMA-Enabled Multibeam LEO Satellite Communications", arXiv:2502.05535 (v1),
   https://arxiv.org/abs/2502.05535v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05535/README.md.
-/

public import Papers.arxiv_2502_05535.PhaseExpectations
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# RSMA Precoder Space, Signal Decompositions, and Closed-Form GMI Rates for Multibeam LEO SATCOM

This module formalizes the rate-splitting multiple access (RSMA) precoding matrix space,
transmit/received/post-SIC signal decompositions, closed-form expectation-ratio generalized mutual
information (GMI) achievable rates, single-beam power-scaling monotonicity and continuity, and
zero-variance CSI specializations for multibeam low Earth orbit (LEO) satellite communications.
Entrywise channel modulus preservation, conditional-on-feedback-error GMI SINRs, and true
stochastic expectation-level ergodic GMI rate theorems live in
`Papers.arxiv_2502_05535.ErgodicGMIRates`.

## Main declarations

* `Papers.arxiv_2502_05535.RSMAPrecoder`: RSMA precoding matrix carrier `P = [p_c, p_1, ..., p_K]`
  with real inner product, Frobenius norm squared `‖P‖ ^ 2 = ‖P.common‖ ^ 2 + ∑ k, ‖P.priv k‖ ^ 2`,
  and continuous coordinate projections `continuous_common` and `continuous_priv`.
* `Papers.arxiv_2502_05535.perFeedPower`: per-antenna-feed transmit power `(P P^H)_{m,m}`, with
  `perFeedPower_nonneg`, `perFeedPower_smul_real`, `sum_perFeedPower_eq_norm_sq`, and
  `norm_sq_le_of_perFeedPower_le`.
* `Papers.arxiv_2502_05535.transmitSignal`, `Papers.arxiv_2502_05535.receivedSignal`,
  `Papers.arxiv_2502_05535.postSicSignal`: RSMA transmit/received/post-SIC signals and exact
  algebraic decompositions `receivedSignal_eq_decomp` and `postSicSignal_eq_decomp`.
* `Papers.arxiv_2502_05535.commonInterference`, `Papers.arxiv_2502_05535.privateInterference`,
  `Papers.arxiv_2502_05535.commonRate`, `Papers.arxiv_2502_05535.privateRate`,
  `Papers.arxiv_2502_05535.totalUserRate`: closed-form GMI interference powers and
  expectation-ratio achievable rates under feedback and estimation phase perturbations, with
  nonnegativity, zero-precoder identities, and Gaussian expectation-ratio bridges
  (`commonRate_eq_logb_integral_ratio`, `privateRate_eq_logb_integral_ratio`).
* `Papers.arxiv_2502_05535.scalePriv`: scaling a single private precoding beam `P.priv k` by
  `t : ℝ`, with per-feed power bound `perFeedPower_scalePriv_le`, strict total-power reduction
  `norm_sq_scalePriv_lt`, rate monotonicity `commonRate_scalePriv_ge` and
  `privateRate_scalePriv_ge_of_ne`, and continuity `continuous_privateRate_scalePriv`.
* `Papers.arxiv_2502_05535.commonRate_perfectCSIR`,
  `Papers.arxiv_2502_05535.privateRate_perfectCSIR`,
  `Papers.arxiv_2502_05535.commonRate_perfectCSI`,
  `Papers.arxiv_2502_05535.privateRate_perfectCSI`:
  specializations under perfect CSIR (`δce = 0`) and perfect CSIT/CSIR (`δfb = 0`, `δce = 0`).

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2502.05535v1`):
* Section II-C: `RSMAPrecoder`,
  `transmitSignal`, `receivedSignal`, `receivedSignal_eq_decomp`.
* Section II-C: `commonInterference`, `commonRate`,
  `commonRate_eq_logb_integral_ratio`.
* Section II-C: `postSicSignal`,
  `postSicSignal_eq_decomp`, `privateInterference`, `privateRate`,
  `privateRate_eq_logb_integral_ratio`.
* Section II-C (`Remark 1`): `commonRate_perfectCSIR`, `privateRate_perfectCSIR`,
  `commonRate_perfectCSI`, `privateRate_perfectCSI`.
* Section II-D (`\label{PF1CST3}` and total rate definition): `perFeedPower`,
  `sum_perFeedPower_eq_norm_sq`, `norm_sq_le_of_perFeedPower_le`, `totalUserRate`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2502_05535

/-! ### RSMA Precoding Matrix Space and Per-Feed Power -/

/-- RSMA precoding matrix `P = [p_c, p_1, ..., p_K]` with transmit antenna feeds indexed by `ι`
and users indexed by `κ`. -/
@[ext]
structure RSMAPrecoder (ι κ : Type*) where
  /-- Common-stream precoding vector `p_c ∈ ℂ^ι`. -/
  common : EuclideanSpace ℂ ι
  /-- Family of user-specific private precoding vectors `p_k ∈ ℂ^ι` for `k : κ`. -/
  priv : κ → EuclideanSpace ℂ ι

namespace RSMAPrecoder

section Algebraic

variable {ι κ : Type*}

/-- Zero RSMA precoding matrix. -/
instance instZero : Zero (RSMAPrecoder ι κ) :=
  ⟨⟨0, 0⟩⟩

/-- Entrywise addition of RSMA precoding matrices. -/
instance instAdd : Add (RSMAPrecoder ι κ) :=
  ⟨fun P Q ↦ ⟨P.common + Q.common, P.priv + Q.priv⟩⟩

/-- Entrywise negation of an RSMA precoding matrix. -/
instance instNeg : Neg (RSMAPrecoder ι κ) :=
  ⟨fun P ↦ ⟨-P.common, -P.priv⟩⟩

/-- Entrywise subtraction of RSMA precoding matrices. -/
instance instSub : Sub (RSMAPrecoder ι κ) :=
  ⟨fun P Q ↦ ⟨P.common - Q.common, P.priv - Q.priv⟩⟩

/-- Natural-number scalar multiplication on RSMA precoding matrices. -/
noncomputable instance instSMulNat : SMul ℕ (RSMAPrecoder ι κ) :=
  ⟨fun n P ↦ ⟨n • P.common, n • P.priv⟩⟩

/-- Integer scalar multiplication on RSMA precoding matrices. -/
noncomputable instance instSMulInt : SMul ℤ (RSMAPrecoder ι κ) :=
  ⟨fun z P ↦ ⟨z • P.common, z • P.priv⟩⟩

/-- Real scalar multiplication on RSMA precoding matrices. -/
noncomputable instance instSMulReal : SMul ℝ (RSMAPrecoder ι κ) :=
  ⟨fun r P ↦ ⟨r • P.common, r • P.priv⟩⟩

@[simp, grind =]
theorem zero_common : (0 : RSMAPrecoder ι κ).common = 0 :=
  rfl

@[simp, grind =]
theorem zero_priv (k : κ) : (0 : RSMAPrecoder ι κ).priv k = 0 :=
  rfl

@[simp, grind =]
theorem add_common (P Q : RSMAPrecoder ι κ) : (P + Q).common = P.common + Q.common :=
  rfl

@[simp, grind =]
theorem add_priv (P Q : RSMAPrecoder ι κ) (k : κ) : (P + Q).priv k = P.priv k + Q.priv k :=
  rfl

@[simp, grind =]
theorem neg_common (P : RSMAPrecoder ι κ) : (-P).common = -P.common :=
  rfl

@[simp, grind =]
theorem neg_priv (P : RSMAPrecoder ι κ) (k : κ) : (-P).priv k = -P.priv k :=
  rfl

@[simp, grind =]
theorem sub_common (P Q : RSMAPrecoder ι κ) : (P - Q).common = P.common - Q.common :=
  rfl

@[simp, grind =]
theorem sub_priv (P Q : RSMAPrecoder ι κ) (k : κ) : (P - Q).priv k = P.priv k - Q.priv k :=
  rfl

@[simp, grind =]
theorem nsmul_common (n : ℕ) (P : RSMAPrecoder ι κ) : (n • P).common = n • P.common :=
  rfl

@[simp, grind =]
theorem nsmul_priv (n : ℕ) (P : RSMAPrecoder ι κ) (k : κ) : (n • P).priv k = n • P.priv k :=
  rfl

@[simp, grind =]
theorem zsmul_common (z : ℤ) (P : RSMAPrecoder ι κ) : (z • P).common = z • P.common :=
  rfl

@[simp, grind =]
theorem zsmul_priv (z : ℤ) (P : RSMAPrecoder ι κ) (k : κ) : (z • P).priv k = z • P.priv k :=
  rfl

@[simp, grind =]
theorem smul_common (r : ℝ) (P : RSMAPrecoder ι κ) : (r • P).common = r • P.common :=
  rfl

@[simp, grind =]
theorem smul_priv (r : ℝ) (P : RSMAPrecoder ι κ) (k : κ) : (r • P).priv k = r • P.priv k :=
  rfl

/-- Additive commutative group structure on `RSMAPrecoder ι κ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (RSMAPrecoder ι κ) where
  add_assoc P Q R := by ext <;> simp [add_assoc]
  zero_add P := by ext <;> simp
  add_zero P := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero P := by ext <;> simp
  nsmul_succ n P := by ext <;> simp [succ_nsmul]
  neg_add_cancel P := by ext <;> simp
  sub_eq_add_neg P Q := by ext <;> simp [sub_eq_add_neg]
  zsmul := (· • ·)
  zsmul_zero' P := by ext <;> simp
  zsmul_succ' n P := by ext <;> simp [add_smul, add_comm]
  zsmul_neg' n P := by ext <;> simp [← neg_smul, Int.negSucc_eq]
  add_comm P Q := by ext <;> simp [add_comm]

/-- Real vector space structure on `RSMAPrecoder ι κ`. -/
noncomputable instance instModuleReal : Module ℝ (RSMAPrecoder ι κ) where
  one_smul P := by ext <;> simp
  mul_smul r s P := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r P Q := by ext <;> simp [smul_add]
  add_smul r s P := by ext <;> simp [add_smul]
  zero_smul P := by ext <;> simp

end Algebraic

section InnerProduct

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Normed additive commutative group structure on `RSMAPrecoder ι κ` induced by the Frobenius
inner product. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RSMAPrecoder ι κ) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (RSMAPrecoder ι κ) _
    instAddCommGroup instModuleReal
    { inner := fun P Q ↦ ⟪P.common, Q.common⟫_ℝ + ∑ k : κ, ⟪P.priv k, Q.priv k⟫_ℝ
      conj_inner_symm := fun P Q ↦ by
        simp only [starRingEnd_apply, star_trivial, real_inner_comm]
      re_inner_nonneg := fun P ↦ by
        simp only [RCLike.re_to_real]
        exact add_nonneg real_inner_self_nonneg
          (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
      add_left := fun P Q R ↦ by
        simp only [add_common, add_priv, inner_add_left, Finset.sum_add_distrib]
        ring
      smul_left := fun P Q r ↦ by
        simp only [smul_common, smul_priv, starRingEnd_apply, star_trivial, real_inner_smul_left]
        rw [← Finset.mul_sum]
        ring
      definite := fun P hP ↦ by
        have hcomm_nonneg : 0 ≤ ⟪P.common, P.common⟫_ℝ := real_inner_self_nonneg
        have hpriv_nonneg : 0 ≤ ∑ k : κ, ⟪P.priv k, P.priv k⟫_ℝ :=
          Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
        have hcomm : ⟪P.common, P.common⟫_ℝ = 0 := by linarith
        have hpriv_sum : ∑ k : κ, ⟪P.priv k, P.priv k⟫_ℝ = 0 := by linarith
        have hpriv : ∀ k ∈ (Finset.univ : Finset κ), ⟪P.priv k, P.priv k⟫_ℝ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ real_inner_self_nonneg).mp hpriv_sum
        ext m
        · rw [inner_self_eq_zero.mp hcomm, zero_common]
        · rw [inner_self_eq_zero.mp (hpriv _ (Finset.mem_univ _)), zero_priv] }

/-- Real inner product space structure on `RSMAPrecoder ι κ` with inner product
`⟪P, Q⟫_ℝ = ⟪P.common, Q.common⟫_ℝ + ∑ k : κ, ⟪P.priv k, Q.priv k⟫_ℝ`. -/
noncomputable instance instInnerProductSpaceReal : InnerProductSpace ℝ (RSMAPrecoder ι κ) where
  toModule := instModuleReal
  inner P Q := ⟪P.common, Q.common⟫_ℝ + ∑ k : κ, ⟪P.priv k, Q.priv k⟫_ℝ
  norm_sq_eq_re_inner P := by
    change (√(⟪P.common, P.common⟫_ℝ + ∑ k : κ, ⟪P.priv k, P.priv k⟫_ℝ)) ^ 2 =
      ⟪P.common, P.common⟫_ℝ + ∑ k : κ, ⟪P.priv k, P.priv k⟫_ℝ
    exact Real.sq_sqrt (add_nonneg real_inner_self_nonneg
      (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg))
  norm_smul_le r P := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    change (√(⟪(r • P).common, (r • P).common⟫_ℝ +
        ∑ k : κ, ⟪(r • P).priv k, (r • P).priv k⟫_ℝ)) ^ 2 ≤
      (‖r‖ * √(⟪P.common, P.common⟫_ℝ + ∑ k : κ, ⟪P.priv k, P.priv k⟫_ℝ)) ^ 2
    rw [Real.sq_sqrt (add_nonneg real_inner_self_nonneg
      (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg))]
    rw [mul_pow, Real.sq_sqrt (add_nonneg real_inner_self_nonneg
      (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg))]
    simp only [smul_common, smul_priv, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    ring_nf
    exact le_rfl
  conj_inner_symm P Q := by
    simp only [starRingEnd_apply, star_trivial, real_inner_comm]
  add_left P Q R := by
    simp only [add_common, add_priv, inner_add_left, Finset.sum_add_distrib]
    ring
  smul_left P Q r := by
    simp only [smul_common, smul_priv, starRingEnd_apply, star_trivial, real_inner_smul_left]
    rw [← Finset.mul_sum]
    ring

/-- Unfolds the real inner product on `RSMAPrecoder ι κ`. -/
theorem inner_def (P Q : RSMAPrecoder ι κ) :
    ⟪P, Q⟫_ℝ = ⟪P.common, Q.common⟫_ℝ + ∑ k : κ, ⟪P.priv k, Q.priv k⟫_ℝ :=
  rfl

/-- Frobenius norm squared identity `‖P‖ ^ 2 = ‖P.common‖ ^ 2 + ∑ k : κ, ‖P.priv k‖ ^ 2` for an
RSMA precoding matrix `P`. -/
theorem norm_sq_eq (P : RSMAPrecoder ι κ) :
    ‖P‖ ^ 2 = ‖P.common‖ ^ 2 + ∑ k : κ, ‖P.priv k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  simp only [real_inner_self_eq_norm_sq]

end InnerProduct

end RSMAPrecoder

/-- Continuity of the common-beam projection `P ↦ P.common` on `RSMAPrecoder ι κ`. -/
@[fun_prop]
theorem continuous_common {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (RSMAPrecoder.common : RSMAPrecoder ι κ → EuclideanSpace ℂ ι) := by
  have hlip :
      LipschitzWith 1 (RSMAPrecoder.common : RSMAPrecoder ι κ → EuclideanSpace ℂ ι) := by
    refine LipschitzWith.of_dist_le_mul fun P Q ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← RSMAPrecoder.sub_common]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [RSMAPrecoder.norm_sq_eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact hlip.continuous

/-- Continuity of the `k`-th private-beam projection `P ↦ P.priv k` on `RSMAPrecoder ι κ`. -/
@[fun_prop]
theorem continuous_priv_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    Continuous (fun P : RSMAPrecoder ι κ ↦ P.priv k) := by
  have hlip : LipschitzWith 1 (fun P : RSMAPrecoder ι κ ↦ P.priv k) := by
    refine LipschitzWith.of_dist_le_mul fun P Q ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← RSMAPrecoder.sub_priv]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [RSMAPrecoder.norm_sq_eq]
    have hle : ‖(P - Q).priv k‖ ^ 2 ≤ ∑ j : κ, ‖(P - Q).priv j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : κ ↦ ‖(P - Q).priv j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    linarith [sq_nonneg ‖(P - Q).common‖]
  exact hlip.continuous

/-- Continuity of the private-beam family projection `P ↦ P.priv` on `RSMAPrecoder ι κ`. -/
@[fun_prop]
theorem continuous_priv {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (RSMAPrecoder.priv : RSMAPrecoder ι κ → κ → EuclideanSpace ℂ ι) :=
  continuous_pi continuous_priv_apply

/-- Per-feed transmit power `(P P^H)_{m,m} = ‖P.common m‖ ^ 2 + ∑ k, ‖P.priv k m‖ ^ 2` at
antenna feed `m : ι`. -/
noncomputable def perFeedPower {ι κ : Type*} [Fintype κ] (P : RSMAPrecoder ι κ) (m : ι) : ℝ :=
  ‖P.common.ofLp m‖ ^ 2 + ∑ k : κ, ‖(P.priv k).ofLp m‖ ^ 2

/-- Definitional unfolding lemma for `perFeedPower`. -/
theorem perFeedPower_def {ι κ : Type*} [Fintype κ] (P : RSMAPrecoder ι κ) (m : ι) :
    perFeedPower P m = ‖P.common.ofLp m‖ ^ 2 + ∑ k : κ, ‖(P.priv k).ofLp m‖ ^ 2 :=
  rfl

/-- Nonnegativity of `perFeedPower P m`. -/
theorem perFeedPower_nonneg {ι κ : Type*} [Fintype κ] (P : RSMAPrecoder ι κ) (m : ι) :
    0 ≤ perFeedPower P m := by
  rw [perFeedPower_def]
  positivity

/-- Per-feed power of the zero precoding matrix vanishes. -/
@[simp, grind =]
theorem perFeedPower_zero {ι κ : Type*} [Fintype κ] (m : ι) :
    perFeedPower (0 : RSMAPrecoder ι κ) m = 0 := by
  simp [perFeedPower_def]

/-- Scaling an RSMA precoding matrix by `r : ℝ` scales `perFeedPower P m` by `r ^ 2`. -/
@[simp, grind =]
theorem perFeedPower_smul_real {ι κ : Type*} [Fintype κ] (r : ℝ) (P : RSMAPrecoder ι κ)
    (m : ι) :
    perFeedPower (r • P) m = r ^ 2 * perFeedPower P m := by
  rw [perFeedPower_def, perFeedPower_def]
  simp only [RSMAPrecoder.smul_common, RSMAPrecoder.smul_priv, PiLp.smul_apply, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  ring

/-- Summing per-feed transmit power over all feeds `m : ι` yields the Frobenius norm squared
`‖P‖ ^ 2`. -/
theorem sum_perFeedPower_eq_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : RSMAPrecoder ι κ) :
    ∑ m : ι, perFeedPower P m = ‖P‖ ^ 2 := by
  simp only [perFeedPower_def, Finset.sum_add_distrib, ← EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  simp_rw [← EuclideanSpace.norm_sq_eq, RSMAPrecoder.norm_sq_eq]

/-- If every antenna feed satisfies the per-feed power constraint `perFeedPower P m ≤ Pt / card ι`
for a nonempty feed set `ι`, then the total transmit power satisfies `‖P‖ ^ 2 ≤ Pt`. -/
theorem norm_sq_le_of_perFeedPower_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {P : RSMAPrecoder ι κ} {Pt : ℝ} (hP : ∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι) :
    ‖P‖ ^ 2 ≤ Pt := by
  rw [← sum_perFeedPower_eq_norm_sq]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    ∑ m : ι, perFeedPower P m ≤ ∑ _m : ι, Pt / Fintype.card ι :=
      Finset.sum_le_sum fun m _ ↦ hP m
    _ = Fintype.card ι * (Pt / Fintype.card ι) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = Pt := mul_div_cancel₀ Pt hcard

/-- If `0 ≤ Pt` and every antenna feed satisfies `perFeedPower P m ≤ Pt / card ι`, then the total
transmit power satisfies `‖P‖ ^ 2 ≤ Pt`. -/
theorem norm_sq_le_of_perFeedPower_le_of_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : RSMAPrecoder ι κ} {Pt : ℝ} (hPt : 0 ≤ Pt)
    (hP : ∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι) :
    ‖P‖ ^ 2 ≤ Pt := by
  by_cases hne : Nonempty ι
  · exact norm_sq_le_of_perFeedPower_le hP
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hne
    rw [← sum_perFeedPower_eq_norm_sq, Finset.univ_eq_empty, Finset.sum_empty]
    exact hPt

/-! ### RSMA Signal Decompositions -/

/-- Transmitted RSMA baseband vector `x = s_c p_c + ∑ j, s_j p_j` for precoder `P`, common symbol
`sc`, and private symbol vector `sp`. -/
noncomputable def transmitSignal {ι κ : Type*} [Fintype κ] (P : RSMAPrecoder ι κ) (sc : ℂ)
    (sp : κ → ℂ) : EuclideanSpace ℂ ι :=
  sc • P.common + ∑ j : κ, sp j • P.priv j

/-- Definitional unfolding lemma for `transmitSignal`. -/
theorem transmitSignal_def {ι κ : Type*} [Fintype κ] (P : RSMAPrecoder ι κ) (sc : ℂ)
    (sp : κ → ℂ) :
    transmitSignal P sc sp = sc • P.common + ∑ j : κ, sp j • P.priv j :=
  rfl

/-- Coordinate evaluation of `transmitSignal`. -/
@[simp, grind =]
theorem transmitSignal_apply {ι κ : Type*} [Fintype κ] (P : RSMAPrecoder ι κ) (sc : ℂ)
    (sp : κ → ℂ) (m : ι) :
    transmitSignal P sc sp m = sc * P.common.ofLp m + ∑ j : κ, sp j * (P.priv j).ofLp m := by
  simp [transmitSignal_def, PiLp.add_apply, PiLp.smul_apply]

/-- Transmitted signal for the zero precoding matrix vanishes. -/
@[simp, grind =]
theorem transmitSignal_zero_precoder {ι κ : Type*} [Fintype κ] (sc : ℂ) (sp : κ → ℂ) :
    transmitSignal (0 : RSMAPrecoder ι κ) sc sp = 0 := by
  simp [transmitSignal_def]

/-- Transmitted signal for zero symbols vanishes. -/
@[simp, grind =]
theorem transmitSignal_zero_stream {ι κ : Type*} [Fintype κ] (P : RSMAPrecoder ι κ) :
    transmitSignal P 0 0 = 0 := by
  simp [transmitSignal_def]

/-- Baseband signal `y = ⟪h, x⟫_ℂ + n` received over channel `h` with AWGN sample `n`. -/
noncomputable def receivedSignal {ι κ : Type*} [Fintype ι] [Fintype κ] (h : EuclideanSpace ℂ ι)
    (P : RSMAPrecoder ι κ) (sc : ℂ) (sp : κ → ℂ) (n : ℂ) : ℂ :=
  ⟪h, transmitSignal P sc sp⟫_ℂ + n

/-- Definitional unfolding lemma for `receivedSignal`. -/
theorem receivedSignal_def {ι κ : Type*} [Fintype ι] [Fintype κ] (h : EuclideanSpace ℂ ι)
    (P : RSMAPrecoder ι κ) (sc : ℂ) (sp : κ → ℂ) (n : ℂ) :
    receivedSignal h P sc sp n = ⟪h, transmitSignal P sc sp⟫_ℂ + n :=
  rfl

/-- Received signal under the zero precoding matrix equals the noise sample `n`. -/
@[simp, grind =]
theorem receivedSignal_zero_precoder {ι κ : Type*} [Fintype ι] [Fintype κ]
    (h : EuclideanSpace ℂ ι) (sc : ℂ) (sp : κ → ℂ) (n : ℂ) :
    receivedSignal h (0 : RSMAPrecoder ι κ) sc sp n = n := by
  simp [receivedSignal_def]

/-- Received signal under zero transmitted symbols equals the noise sample `n`. -/
@[simp, grind =]
theorem receivedSignal_zero_stream {ι κ : Type*} [Fintype ι] [Fintype κ]
    (h : EuclideanSpace ℂ ι) (P : RSMAPrecoder ι κ) (n : ℂ) :
    receivedSignal h P 0 0 n = n := by
  simp [receivedSignal_def]

/-- Decomposition of the received signal under feedback phase error `θfb` and estimation phase
error `θce` into desired common signal, estimation-error self-interference, private-stream
interference, and noise. -/
theorem receivedSignal_eq_decomp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (θfb θce : ι → ℝ) (P : RSMAPrecoder ι κ)
    (sc : ℂ) (sp : κ → ℂ) (n : ℂ) :
    receivedSignal (channelVector hHat θfb θce) P sc sp n =
      sc * ⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ +
        sc * ⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ +
        ∑ j : κ, sp j * ⟪channelVector hHat θfb θce, P.priv j⟫_ℂ + n := by
  rw [receivedSignal_def, transmitSignal_def, inner_add_right, inner_smul_right, inner_sum]
  simp_rw [inner_smul_right]
  rw [channelVector_eq_add hHat θfb θce, inner_add_left]
  ring

/-- Post-SIC signal `y_{k,SIC} = y_k - s_c ⟪hHat ⊙ e_fb, p_c⟫_ℂ` at user `k` after cancelling the
estimated common stream. -/
noncomputable def postSicSignal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (θfb θce : ι → ℝ) (P : RSMAPrecoder ι κ)
    (sc : ℂ) (sp : κ → ℂ) (n : ℂ) : ℂ :=
  receivedSignal (channelVector hHat θfb θce) P sc sp n -
    sc * ⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ

/-- Definitional unfolding lemma for `postSicSignal`. -/
theorem postSicSignal_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (θfb θce : ι → ℝ) (P : RSMAPrecoder ι κ)
    (sc : ℂ) (sp : κ → ℂ) (n : ℂ) :
    postSicSignal hHat θfb θce P sc sp n =
      receivedSignal (channelVector hHat θfb θce) P sc sp n -
        sc * ⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ :=
  rfl

/-- Post-SIC signal under the zero precoding matrix equals the noise sample `n`. -/
@[simp, grind =]
theorem postSicSignal_zero_precoder {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (θfb θce : ι → ℝ) (sc : ℂ) (sp : κ → ℂ) (n : ℂ) :
    postSicSignal hHat θfb θce (0 : RSMAPrecoder ι κ) sc sp n = n := by
  simp [postSicSignal_def]

/-- Post-SIC signal under zero transmitted symbols equals the noise sample `n`. -/
@[simp, grind =]
theorem postSicSignal_zero_stream {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (θfb θce : ι → ℝ) (P : RSMAPrecoder ι κ) (n : ℂ) :
    postSicSignal hHat θfb θce P 0 0 n = n := by
  simp [postSicSignal_def]

/-- Decomposition of the post-SIC signal at user `k` into desired private signal, private
self-interference, residual common-stream SIC error, inter-user private interference, and noise. -/
theorem postSicSignal_eq_decomp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (θfb θce : ι → ℝ) (P : RSMAPrecoder ι κ)
    (k : κ) (sc : ℂ) (sp : κ → ℂ) (n : ℂ) :
    postSicSignal hHat θfb θce P sc sp n =
      sp k * ⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ +
        sp k * ⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv k⟫_ℂ +
        sc * ⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ +
        ∑ j ∈ Finset.univ.erase k, sp j * ⟪channelVector hHat θfb θce, P.priv j⟫_ℂ + n := by
  rw [postSicSignal_def, receivedSignal_eq_decomp]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ sp j * ⟪channelVector hHat θfb θce, P.priv j⟫_ℂ) (Finset.mem_univ k)]
  conv_lhs =>
    arg 1
    arg 1
    arg 2
    arg 1
    arg 2
    rw [channelVector_eq_add hHat θfb θce, inner_add_left]
  ring

/-! ### GMI Ergodic Interference and Rate Expressions -/

private theorem quadForm_vec_smul_real {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (t : ℝ) (p : EuclideanSpace ℂ ι) :
    quadForm M (t • p) = t ^ 2 * quadForm M p := by
  rw [quadForm_def, quadForm_def]
  have hdot : star (t • p).ofLp ⬝ᵥ M.mulVec (t • p).ofLp =
      ((t ^ 2 : ℝ) : ℂ) * (star p.ofLp ⬝ᵥ M.mulVec p.ofLp) := by
    change star (t • p.ofLp) ⬝ᵥ M.mulVec (t • p.ofLp) = _
    rw [star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rw [hdot, Complex.re_ofReal_mul]

/-- Ergodic GMI common-stream interference power `l_{c,k}` at user `k` with channel estimate
`hHat`, feedback phase-error std `δfb`, and estimation phase-error std `δce`. -/
noncomputable def commonInterference {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (P : RSMAPrecoder ι κ) : ℝ :=
  quadForm (effectiveSelfInterfMatrix hHat δfb δce) P.common +
    ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) (P.priv j) +
    ∑ j : κ, quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv j)

/-- Definitional unfolding lemma for `commonInterference`. -/
theorem commonInterference_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (P : RSMAPrecoder ι κ) :
    commonInterference hHat δfb δce P =
      quadForm (effectiveSelfInterfMatrix hHat δfb δce) P.common +
        ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) (P.priv j) +
        ∑ j : κ, quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv j) :=
  rfl

/-- Ergodic common-stream interference vanishes for the zero precoding matrix. -/
@[simp, grind =]
theorem commonInterference_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) :
    commonInterference hHat δfb δce (0 : RSMAPrecoder ι κ) = 0 := by
  simp [commonInterference_def]

/-- Nonnegativity of `commonInterference`. -/
theorem commonInterference_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (P : RSMAPrecoder ι κ) :
    0 ≤ commonInterference hHat δfb δce P := by
  rw [commonInterference_def]
  exact add_nonneg
    (add_nonneg (quadForm_effectiveSelfInterfMatrix_nonneg hHat δfb δce P.common)
      (Finset.sum_nonneg fun j _ ↦
        quadForm_effectiveSelfInterfMatrix_nonneg hHat δfb δce (P.priv j)))
    (Finset.sum_nonneg fun j _ ↦ quadForm_effectiveFeedbackMatrix_nonneg hHat δfb (P.priv j))

/-- Real scalar scaling of `commonInterference`. -/
@[simp, grind =]
theorem commonInterference_smul_real {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce r : ℝ) (P : RSMAPrecoder ι κ) :
    commonInterference hHat δfb δce (r • P) = r ^ 2 * commonInterference hHat δfb δce P := by
  simp only [commonInterference_def, RSMAPrecoder.smul_common, RSMAPrecoder.smul_priv,
    quadForm_vec_smul_real, ← Finset.mul_sum]
  ring

/-- Ergodic GMI private-stream interference power `l_{p,k}` at user `k` with channel estimate
`hHat`, feedback phase-error std `δfb`, and estimation phase-error std `δce`. -/
noncomputable def privateInterference {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ)
    (P : RSMAPrecoder ι κ) : ℝ :=
  quadForm (effectiveSelfInterfMatrix hHat δfb δce) P.common +
    ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) (P.priv j) +
    ∑ j ∈ Finset.univ.erase k, quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv j)

/-- Definitional unfolding lemma for `privateInterference`. -/
theorem privateInterference_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ)
    (P : RSMAPrecoder ι κ) :
    privateInterference hHat δfb δce k P =
      quadForm (effectiveSelfInterfMatrix hHat δfb δce) P.common +
        ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) (P.priv j) +
        ∑ j ∈ Finset.univ.erase k, quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv j) :=
  rfl

/-- Ergodic private-stream interference vanishes for the zero precoding matrix. -/
@[simp, grind =]
theorem privateInterference_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) :
    privateInterference hHat δfb δce k (0 : RSMAPrecoder ι κ) = 0 := by
  simp [privateInterference_def]

/-- Nonnegativity of `privateInterference`. -/
theorem privateInterference_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ)
    (P : RSMAPrecoder ι κ) :
    0 ≤ privateInterference hHat δfb δce k P := by
  rw [privateInterference_def]
  exact add_nonneg
    (add_nonneg (quadForm_effectiveSelfInterfMatrix_nonneg hHat δfb δce P.common)
      (Finset.sum_nonneg fun j _ ↦
        quadForm_effectiveSelfInterfMatrix_nonneg hHat δfb δce (P.priv j)))
    (Finset.sum_nonneg fun j _ ↦ quadForm_effectiveFeedbackMatrix_nonneg hHat δfb (P.priv j))

/-- Real scalar scaling of `privateInterference`. -/
@[simp, grind =]
theorem privateInterference_smul_real {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) (r : ℝ)
    (P : RSMAPrecoder ι κ) :
    privateInterference hHat δfb δce k (r • P) =
      r ^ 2 * privateInterference hHat δfb δce k P := by
  simp only [privateInterference_def, RSMAPrecoder.smul_common, RSMAPrecoder.smul_priv,
    quadForm_vec_smul_real, ← Finset.mul_sum]
  ring

/-- Relationship between common-stream and private-stream interference powers at user `k`:
`commonInterference = privateInterference + quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv k)`.
-/
theorem commonInterference_eq_privateInterference_add {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ)
    (P : RSMAPrecoder ι κ) :
    commonInterference hHat δfb δce P =
      privateInterference hHat δfb δce k P +
        quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv k) := by
  rw [commonInterference_def, privateInterference_def]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv j)) (Finset.mem_univ k)]
  ring

/-- Ergodic GMI common achievable rate `R_{c,k}` at user `k` with noise variance `σnSq`. -/
noncomputable def commonRate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce σnSq : ℝ) (P : RSMAPrecoder ι κ) : ℝ :=
  Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) P.common /
    (commonInterference hHat δfb δce P + σnSq))

/-- Definitional unfolding lemma for `commonRate`. -/
theorem commonRate_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    commonRate hHat δfb δce σnSq P =
      Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) P.common /
        (commonInterference hHat δfb δce P + σnSq)) :=
  rfl

/-- Ergodic common rate vanishes for the zero precoding matrix. -/
@[simp, grind =]
theorem commonRate_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce σnSq : ℝ) :
    commonRate hHat δfb δce σnSq (0 : RSMAPrecoder ι κ) = 0 := by
  simp [commonRate_def]

private lemma logb_one_add_div_nonneg {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    0 ≤ Real.logb 2 (1 + a / d) :=
  Real.logb_nonneg (by norm_num) (by have : 0 ≤ a / d := div_nonneg ha hd.le; linarith)

/-- Nonnegativity of `commonRate` for positive noise variance `0 < σnSq`. -/
theorem commonRate_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) :
    0 ≤ commonRate hHat δfb δce σnSq P := by
  rw [commonRate_def]
  exact logb_one_add_div_nonneg (quadForm_effectiveFeedbackMatrix_nonneg hHat δfb P.common)
    (add_pos_of_nonneg_of_pos (commonInterference_nonneg hHat δfb δce P) hσ)

/-- Ergodic GMI private achievable rate `R_{p,k}` at user `k` with noise variance `σnSq`. -/
noncomputable def privateRate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) (σnSq : ℝ)
    (P : RSMAPrecoder ι κ) : ℝ :=
  Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv k) /
    (privateInterference hHat δfb δce k P + σnSq))

/-- Definitional unfolding lemma for `privateRate`. -/
theorem privateRate_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) (σnSq : ℝ)
    (P : RSMAPrecoder ι κ) :
    privateRate hHat δfb δce k σnSq P =
      Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv k) /
        (privateInterference hHat δfb δce k P + σnSq)) :=
  rfl

/-- Ergodic private rate vanishes for the zero precoding matrix. -/
@[simp, grind =]
theorem privateRate_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) (σnSq : ℝ) :
    privateRate hHat δfb δce k σnSq (0 : RSMAPrecoder ι κ) = 0 := by
  simp [privateRate_def]

/-- Nonnegativity of `privateRate` for positive noise variance `0 < σnSq`. -/
theorem privateRate_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) :
    0 ≤ privateRate hHat δfb δce k σnSq P := by
  rw [privateRate_def]
  exact logb_one_add_div_nonneg (quadForm_effectiveFeedbackMatrix_nonneg hHat δfb (P.priv k))
    (add_pos_of_nonneg_of_pos (privateInterference_nonneg hHat δfb δce k P) hσ)

/-- Total achievable rate `R_k = R_{p,k} + C_k` of a user with private rate `rp` and common rate
portion `c`. -/
def totalUserRate (rp c : ℝ) : ℝ :=
  rp + c

/-- Definitional unfolding lemma for `totalUserRate`. -/
theorem totalUserRate_def (rp c : ℝ) :
    totalUserRate rp c = rp + c :=
  rfl

/-- Total user rate with zero private rate reduces to the common rate portion `c`. -/
@[simp, grind =]
theorem totalUserRate_zero_left (c : ℝ) :
    totalUserRate 0 c = c := by
  simp [totalUserRate_def]

/-- Total user rate with zero common rate portion reduces to the private rate `rp`. -/
@[simp, grind =]
theorem totalUserRate_zero_right (rp : ℝ) :
    totalUserRate rp 0 = rp := by
  simp [totalUserRate_def]

/-! ### Single-Beam Private Power Scaling: Monotonicity and Continuity -/

/-- Scales the `k`-th private precoding vector `P.priv k` by the real factor `t` while keeping
the common precoding vector and all other private precoding vectors fixed. -/
noncomputable def scalePriv {ι κ : Type*} [DecidableEq κ] (P : RSMAPrecoder ι κ) (k : κ)
    (t : ℝ) : RSMAPrecoder ι κ where
  common := P.common
  priv := fun j ↦ if j = k then t • P.priv k else P.priv j

/-- Definitional unfolding lemma for `scalePriv`. -/
theorem scalePriv_def {ι κ : Type*} [DecidableEq κ] (P : RSMAPrecoder ι κ) (k : κ) (t : ℝ) :
    scalePriv P k t = ⟨P.common, fun j ↦ if j = k then t • P.priv k else P.priv j⟩ :=
  rfl

@[simp, grind =]
theorem scalePriv_common {ι κ : Type*} [DecidableEq κ] (P : RSMAPrecoder ι κ) (k : κ)
    (t : ℝ) :
    (scalePriv P k t).common = P.common :=
  rfl

@[simp, grind =]
theorem scalePriv_priv_self {ι κ : Type*} [DecidableEq κ] (P : RSMAPrecoder ι κ) (k : κ)
    (t : ℝ) :
    (scalePriv P k t).priv k = t • P.priv k := by
  simp [scalePriv_def]

@[simp, grind =]
theorem scalePriv_priv_of_ne {ι κ : Type*} [DecidableEq κ] (P : RSMAPrecoder ι κ) {j k : κ}
    (hjk : j ≠ k) (t : ℝ) :
    (scalePriv P k t).priv j = P.priv j := by
  simp [scalePriv_def, hjk]

@[simp, grind =]
theorem scalePriv_one {ι κ : Type*} [DecidableEq κ] (P : RSMAPrecoder ι κ) (k : κ) :
    scalePriv P k 1 = P := by
  refine RSMAPrecoder.ext rfl (funext fun j ↦ ?_)
  by_cases hjk : j = k <;> simp [scalePriv_def, hjk]

private lemma quadForm_scalePriv_priv {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (M : Matrix ι ι ℂ) (P : RSMAPrecoder ι κ) (k j : κ) (t : ℝ) :
    quadForm M ((scalePriv P k t).priv j) =
      if j = k then t ^ 2 * quadForm M (P.priv k) else quadForm M (P.priv j) := by
  by_cases hjk : j = k
  · subst hjk
    simp [quadForm_vec_smul_real]
  · simp [hjk]

private lemma quadForm_scalePriv_priv_le {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (M : Matrix ι ι ℂ) (hM : ∀ p : EuclideanSpace ℂ ι, 0 ≤ quadForm M p)
    (P : RSMAPrecoder ι κ) (k j : κ) {t : ℝ} (ht : |t| ≤ 1) :
    quadForm M ((scalePriv P k t).priv j) ≤ quadForm M (P.priv j) := by
  rw [quadForm_scalePriv_priv]
  split_ifs with hjk
  · subst hjk
    have ht2 : t ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg t) ht
    nlinarith [hM (P.priv j)]
  · exact le_rfl

/-- Scaling a single private beam by `t` with `|t| ≤ 1` does not increase any per-feed transmit
power `perFeedPower P m`. -/
theorem perFeedPower_scalePriv_le {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : RSMAPrecoder ι κ) (k : κ) {t : ℝ} (ht : |t| ≤ 1) (m : ι) :
    perFeedPower (scalePriv P k t) m ≤ perFeedPower P m := by
  rw [perFeedPower_def, perFeedPower_def, scalePriv_common]
  refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
  by_cases hjk : j = k
  · subst hjk
    simp only [scalePriv_priv_self, PiLp.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have ht2 : t ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg t) ht
    nlinarith [sq_nonneg ‖(P.priv j).ofLp m‖]
  · simp [hjk]

/-- Scaling a nonzero private beam `P.priv k ≠ 0` by `t` with `|t| < 1` strictly decreases the
total transmit power `‖P‖ ^ 2`. -/
theorem norm_sq_scalePriv_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {P : RSMAPrecoder ι κ} {k : κ} {t : ℝ} (ht : |t| < 1) (hk : P.priv k ≠ 0) :
    ‖scalePriv P k t‖ ^ 2 < ‖P‖ ^ 2 := by
  rw [RSMAPrecoder.norm_sq_eq, RSMAPrecoder.norm_sq_eq, scalePriv_common]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖(scalePriv P k t).priv j‖ ^ 2)
    (Finset.mem_univ k)]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖P.priv j‖ ^ 2) (Finset.mem_univ k)]
  have herase :
      ∑ j ∈ Finset.univ.erase k, ‖(scalePriv P k t).priv j‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase k, ‖P.priv j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [scalePriv_priv_of_ne P (Finset.ne_of_mem_erase hj)]
  rw [herase, scalePriv_priv_self, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have ht2 : t ^ 2 < 1 := by
    rw [← sq_abs]
    exact pow_lt_one₀ (abs_nonneg t) ht two_ne_zero
  have hkpos : 0 < ‖P.priv k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  nlinarith

private lemma commonInterference_scalePriv_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ)
    (P : RSMAPrecoder ι κ) (k : κ) {t : ℝ} (ht : |t| ≤ 1) :
    commonInterference hHat δfb δce (scalePriv P k t) ≤ commonInterference hHat δfb δce P := by
  rw [commonInterference_def, commonInterference_def, scalePriv_common]
  refine add_le_add
    (add_le_add_right
      (Finset.sum_le_sum fun j _ ↦
        quadForm_scalePriv_priv_le (effectiveSelfInterfMatrix hHat δfb δce)
          (quadForm_effectiveSelfInterfMatrix_nonneg hHat δfb δce) P k j ht) _)
    (Finset.sum_le_sum fun j _ ↦
      quadForm_scalePriv_priv_le (effectiveFeedbackMatrix hHat δfb)
        (quadForm_effectiveFeedbackMatrix_nonneg hHat δfb) P k j ht)

private lemma privateInterference_scalePriv_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ)
    (j k : κ) (P : RSMAPrecoder ι κ) {t : ℝ} (ht : |t| ≤ 1) :
    privateInterference hHat δfb δce j (scalePriv P k t) ≤
      privateInterference hHat δfb δce j P := by
  rw [privateInterference_def, privateInterference_def, scalePriv_common]
  refine add_le_add
    (add_le_add_right
      (Finset.sum_le_sum fun i _ ↦
        quadForm_scalePriv_priv_le (effectiveSelfInterfMatrix hHat δfb δce)
          (quadForm_effectiveSelfInterfMatrix_nonneg hHat δfb δce) P k i ht) _)
    (Finset.sum_le_sum fun i _ ↦
      quadForm_scalePriv_priv_le (effectiveFeedbackMatrix hHat δfb)
        (quadForm_effectiveFeedbackMatrix_nonneg hHat δfb) P k i ht)

private lemma logb_one_add_div_le_of_le {a d₁ d₂ : ℝ} (ha : 0 ≤ a) (hd₁ : 0 < d₁)
    (hd : d₁ ≤ d₂) :
    Real.logb 2 (1 + a / d₂) ≤ Real.logb 2 (1 + a / d₁) := by
  have hd₂ : 0 < d₂ := hd₁.trans_le hd
  have hdiv : a / d₂ ≤ a / d₁ := div_le_div_of_nonneg_left ha hd₁ hd
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)

/-- Scaling any private beam `P.priv k` by `t` with `|t| ≤ 1` does not decrease the common
achievable rate. -/
theorem commonRate_scalePriv_ge {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) (k : κ) {t : ℝ} (ht : |t| ≤ 1) :
    commonRate hHat δfb δce σnSq P ≤ commonRate hHat δfb δce σnSq (scalePriv P k t) := by
  rw [commonRate_def, commonRate_def, scalePriv_common]
  have hd₁ : 0 < commonInterference hHat δfb δce (scalePriv P k t) + σnSq :=
    add_pos_of_nonneg_of_pos (commonInterference_nonneg hHat δfb δce (scalePriv P k t)) hσ
  have hd :
      commonInterference hHat δfb δce (scalePriv P k t) + σnSq ≤
        commonInterference hHat δfb δce P + σnSq := by
    gcongr
    exact commonInterference_scalePriv_le hHat δfb δce P k ht
  exact logb_one_add_div_le_of_le
    (quadForm_effectiveFeedbackMatrix_nonneg hHat δfb P.common) hd₁ hd

/-- Scaling private beam `P.priv k` by `t` with `|t| ≤ 1` does not decrease the private
achievable rate of any other user `j ≠ k`. -/
theorem privateRate_scalePriv_ge_of_ne {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) {j k : κ} (hjk : j ≠ k)
    {σnSq : ℝ} (hσ : 0 < σnSq) (P : RSMAPrecoder ι κ) {t : ℝ} (ht : |t| ≤ 1) :
    privateRate hHat δfb δce j σnSq P ≤ privateRate hHat δfb δce j σnSq (scalePriv P k t) := by
  rw [privateRate_def, privateRate_def, scalePriv_priv_of_ne P hjk]
  have hd₁ : 0 < privateInterference hHat δfb δce j (scalePriv P k t) + σnSq :=
    add_pos_of_nonneg_of_pos (privateInterference_nonneg hHat δfb δce j (scalePriv P k t)) hσ
  have hd :
      privateInterference hHat δfb δce j (scalePriv P k t) + σnSq ≤
        privateInterference hHat δfb δce j P + σnSq := by
    gcongr
    exact privateInterference_scalePriv_le hHat δfb δce j k P ht
  exact logb_one_add_div_le_of_le
    (quadForm_effectiveFeedbackMatrix_nonneg hHat δfb (P.priv j)) hd₁ hd

/-- Setting the scaling factor on private beam `k` to `0` reduces user `k`'s private rate to `0`. -/
@[simp, grind =]
theorem privateRate_scalePriv_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) (σnSq : ℝ)
    (P : RSMAPrecoder ι κ) :
    privateRate hHat δfb δce k σnSq (scalePriv P k 0) = 0 := by
  simp [privateRate_def]

private lemma continuous_quadForm_scalePriv_priv {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (M : Matrix ι ι ℂ) (P : RSMAPrecoder ι κ) (k j : κ) :
    Continuous fun t : ℝ ↦ quadForm M ((scalePriv P k t).priv j) := by
  have hfun :
      (fun t : ℝ ↦ quadForm M ((scalePriv P k t).priv j)) =
        fun t : ℝ ↦ if j = k then t ^ 2 * quadForm M (P.priv k) else quadForm M (P.priv j) :=
    funext fun t ↦ quadForm_scalePriv_priv M P k j t
  rw [hfun]
  by_cases hjk : j = k
  · simp only [hjk, ↓reduceIte]
    fun_prop
  · simp only [hjk, ↓reduceIte]
    fun_prop

private lemma continuous_finset_sum_real {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
    (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous fun t : ℝ ↦ ∑ j ∈ s, f j t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `t ↦ privateRate hHat δfb δce k σnSq (scalePriv P k t)` on `ℝ` for positive
noise variance `0 < σnSq`. -/
@[fun_prop]
theorem continuous_privateRate_scalePriv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) {σnSq : ℝ}
    (hσ : 0 < σnSq) (P : RSMAPrecoder ι κ) :
    Continuous fun t : ℝ ↦ privateRate hHat δfb δce k σnSq (scalePriv P k t) := by
  simp only [privateRate_def, privateInterference_def, scalePriv_common]
  have hnum : Continuous fun t : ℝ ↦
      quadForm (effectiveFeedbackMatrix hHat δfb) ((scalePriv P k t).priv k) :=
    continuous_quadForm_scalePriv_priv _ P k k
  have hden : Continuous fun t : ℝ ↦
      quadForm (effectiveSelfInterfMatrix hHat δfb δce) P.common +
        ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) ((scalePriv P k t).priv j) +
        ∑ j ∈ Finset.univ.erase k,
          quadForm (effectiveFeedbackMatrix hHat δfb) ((scalePriv P k t).priv j) + σnSq := by
    refine Continuous.add (Continuous.add (Continuous.add continuous_const ?_) ?_) continuous_const
    · exact continuous_finset_sum_real Finset.univ _ fun j _ ↦
        continuous_quadForm_scalePriv_priv _ P k j
    · exact continuous_finset_sum_real (Finset.univ.erase k) _ fun j _ ↦
        continuous_quadForm_scalePriv_priv _ P k j
  have hden_pos : ∀ t : ℝ,
      0 < quadForm (effectiveSelfInterfMatrix hHat δfb δce) P.common +
        ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) ((scalePriv P k t).priv j) +
        ∑ j ∈ Finset.univ.erase k,
          quadForm (effectiveFeedbackMatrix hHat δfb) ((scalePriv P k t).priv j) + σnSq := by
    intro t
    have hpi : 0 ≤ privateInterference hHat δfb δce k (scalePriv P k t) :=
      privateInterference_nonneg hHat δfb δce k (scalePriv P k t)
    rw [privateInterference_def, scalePriv_common] at hpi
    linarith
  have harg_cont : Continuous fun t : ℝ ↦
      1 + quadForm (effectiveFeedbackMatrix hHat δfb) ((scalePriv P k t).priv k) /
        (quadForm (effectiveSelfInterfMatrix hHat δfb δce) P.common +
          ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) ((scalePriv P k t).priv j) +
          ∑ j ∈ Finset.univ.erase k,
            quadForm (effectiveFeedbackMatrix hHat δfb) ((scalePriv P k t).priv j) + σnSq) :=
    continuous_const.add (hnum.div hden fun t ↦ (hden_pos t).ne')
  refine Continuous.logb harg_cont fun t ↦ ne_of_gt ?_
  have hnum_nn : 0 ≤ quadForm (effectiveFeedbackMatrix hHat δfb) ((scalePriv P k t).priv k) :=
    quadForm_effectiveFeedbackMatrix_nonneg hHat δfb _
  have hdiv_nn : 0 ≤ quadForm (effectiveFeedbackMatrix hHat δfb) ((scalePriv P k t).priv k) /
      (quadForm (effectiveSelfInterfMatrix hHat δfb δce) P.common +
        ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) ((scalePriv P k t).priv j) +
        ∑ j ∈ Finset.univ.erase k,
          quadForm (effectiveFeedbackMatrix hHat δfb) ((scalePriv P k t).priv j) + σnSq) :=
    div_nonneg hnum_nn (hden_pos t).le
  linarith

/-! ### Zero-Variance Specializations (Perfect CSIR and Perfect CSIT/CSIR) -/

/-- Under perfect CSIR (`δce = 0`), the common-stream interference reduces to the feedback-weighted
private-stream interference. -/
@[simp, grind =]
theorem commonInterference_zero_right {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) (P : RSMAPrecoder ι κ) :
    commonInterference hHat δfb 0 P =
      ∑ j : κ, quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv j) := by
  simp [commonInterference_def]

/-- Under perfect CSIR (`δce = 0`), the private-stream interference at user `k` reduces to the
feedback-weighted interference from other users `j ≠ k`. -/
@[simp, grind =]
theorem privateInterference_zero_right {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) (k : κ) (P : RSMAPrecoder ι κ) :
    privateInterference hHat δfb 0 k P =
      ∑ j ∈ Finset.univ.erase k, quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv j) := by
  simp [privateInterference_def]

/-- Under imperfect CSIT and perfect CSIR (`δce = 0`), the ergodic common rate reduces to the
residual-self-interference-free expression. -/
@[simp, grind =]
theorem commonRate_perfectCSIR {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    commonRate hHat δfb 0 σnSq P =
      Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) P.common /
        (∑ j : κ, quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv j) + σnSq)) := by
  simp [commonRate_def]

/-- Under imperfect CSIT and perfect CSIR (`δce = 0`), the ergodic private rate at user `k`
reduces to the residual-self-interference-free expression. -/
@[simp, grind =]
theorem privateRate_perfectCSIR {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) (k : κ) (σnSq : ℝ)
    (P : RSMAPrecoder ι κ) :
    privateRate hHat δfb 0 k σnSq P =
      Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv k) /
        (∑ j ∈ Finset.univ.erase k, quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv j) +
          σnSq)) := by
  simp [privateRate_def]

/-- Under perfect CSIT and perfect CSIR (`δfb = 0`, `δce = 0`), the common rate reduces to the
deterministic inner-product rate formula. -/
theorem commonRate_perfectCSI {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    commonRate hHat 0 0 σnSq P =
      Real.logb 2 (1 + ‖⟪hHat, P.common⟫_ℂ‖ ^ 2 /
        (∑ j : κ, ‖⟪hHat, P.priv j⟫_ℂ‖ ^ 2 + σnSq)) := by
  simp

/-- Under perfect CSIT and perfect CSIR (`δfb = 0`, `δce = 0`), the private rate at user `k`
reduces to the deterministic inner-product rate formula. -/
theorem privateRate_perfectCSI {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (k : κ) (σnSq : ℝ)
    (P : RSMAPrecoder ι κ) :
    privateRate hHat 0 0 k σnSq P =
      Real.logb 2 (1 + ‖⟪hHat, P.priv k⟫_ℂ‖ ^ 2 /
        (∑ j ∈ Finset.univ.erase k, ‖⟪hHat, P.priv j⟫_ℂ‖ ^ 2 + σnSq)) := by
  simp

/-- Under perfect CSIT and perfect CSIR (`δfb = 0`, `δce = 0`), the common rate matches the
rate computed directly from the unperturbed channel vector `channelVector hHat 0 0`. -/
theorem commonRate_perfectCSI_channelVector {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (hHat : EuclideanSpace ℂ ι) (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    commonRate hHat 0 0 σnSq P =
      Real.logb 2 (1 + ‖⟪channelVector hHat 0 0, P.common⟫_ℂ‖ ^ 2 /
        (∑ j : κ, ‖⟪channelVector hHat 0 0, P.priv j⟫_ℂ‖ ^ 2 + σnSq)) := by
  simp

/-- Under perfect CSIT and perfect CSIR (`δfb = 0`, `δce = 0`), the private rate at user `k`
matches the rate computed directly from the unperturbed channel vector `channelVector hHat 0 0`. -/
theorem privateRate_perfectCSI_channelVector {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (k : κ) (σnSq : ℝ)
    (P : RSMAPrecoder ι κ) :
    privateRate hHat 0 0 k σnSq P =
      Real.logb 2 (1 + ‖⟪channelVector hHat 0 0, P.priv k⟫_ℂ‖ ^ 2 /
        (∑ j ∈ Finset.univ.erase k, ‖⟪channelVector hHat 0 0, P.priv j⟫_ℂ‖ ^ 2 + σnSq)) := by
  simp

/-- Equivalence between `commonRate` and the logarithmic ratio of i.i.d. Gaussian phase
expectations over `iidGaussianPhaseMeasure`. -/
theorem commonRate_eq_logb_integral_ratio {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    commonRate hHat δfb δce σnSq P =
      Real.logb 2
        (1 +
          (∫ θfb : ι → ℝ, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ‖ ^ 2
            ∂iidGaussianPhaseMeasure ι δfb) /
          ((∫ θfb : ι → ℝ, ∫ θce : ι → ℝ,
              ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
                  (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ‖ ^ 2
              ∂iidGaussianPhaseMeasure ι δce ∂iidGaussianPhaseMeasure ι δfb) +
            (∑ j : κ, ∫ θfb : ι → ℝ, ∫ θce : ι → ℝ,
              ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
                  (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv j⟫_ℂ‖ ^ 2
              ∂iidGaussianPhaseMeasure ι δce ∂iidGaussianPhaseMeasure ι δfb) +
            (∑ j : κ, ∫ θfb : ι → ℝ,
              ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2
              ∂iidGaussianPhaseMeasure ι δfb) +
            σnSq)) := by
  simp only [commonRate_def, commonInterference_def, integral_sq_inner_feedback,
    integral_sq_inner_feedback_estimation]

/-- Equivalence between `privateRate` and the logarithmic ratio of i.i.d. Gaussian phase
expectations over `iidGaussianPhaseMeasure`. -/
theorem privateRate_eq_logb_integral_ratio {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (k : κ) (σnSq : ℝ)
    (P : RSMAPrecoder ι κ) :
    privateRate hHat δfb δce k σnSq P =
      Real.logb 2
        (1 +
          (∫ θfb : ι → ℝ, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ‖ ^ 2
            ∂iidGaussianPhaseMeasure ι δfb) /
          ((∫ θfb : ι → ℝ, ∫ θce : ι → ℝ,
              ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
                  (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ‖ ^ 2
              ∂iidGaussianPhaseMeasure ι δce ∂iidGaussianPhaseMeasure ι δfb) +
            (∑ j : κ, ∫ θfb : ι → ℝ, ∫ θce : ι → ℝ,
              ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
                  (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv j⟫_ℂ‖ ^ 2
              ∂iidGaussianPhaseMeasure ι δce ∂iidGaussianPhaseMeasure ι δfb) +
            (∑ j ∈ Finset.univ.erase k, ∫ θfb : ι → ℝ,
              ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2
              ∂iidGaussianPhaseMeasure ι δfb) +
            σnSq)) := by
  simp only [privateRate_def, privateInterference_def, integral_sq_inner_feedback,
    integral_sq_inner_feedback_estimation]

end Papers.arxiv_2502_05535
