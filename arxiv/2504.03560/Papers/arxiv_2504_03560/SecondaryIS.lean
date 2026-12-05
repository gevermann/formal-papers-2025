module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.CoupledDualAveraging

/-!
# Secondary Importance Sampling and Mirrored Exponential Tilting

Secondary importance-sampled variance gradient `secondaryISStochGrad`, unbiasedness under
any secondary importance-sampling family `ℙ_sec ν`, extended coupled single-loop dual averaging
`extCoupledNDA*` (reducing to `coupledNDA*` when `κ = 1`), and Lemaire–Pagès mirrored
exponential tilting (`ν = -μ`, `arXiv:2504.03560`, Section 4.1) under standard Lean axioms.
-/

public section
open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2504_03560
attribute [local simp] activeMatrix_apply toEuclideanLin_activeMatrix_apply activeRhs_apply
  inactiveMatrix_apply inactiveRhs_apply mem_polyhedron_iff mem_activeFinset_iff
  mem_inactiveFinset_iff mem_activeNullspace_iff activeProjector_comp_self
  activeProjector_apply_idem activeProjector_comp_adjoint_activeMatrix
  toEuclideanLin_activeProjectorMatrix expectedObj_apply stochGrad_apply hessianLin_apply
  toEuclideanLin_hessianMatrix rmSAIter_zero rmSAIter_succ prSAIter_zero prSAIter_succ
  ndaAvg_apply ndaProxObj_apply ndaStep_univ ndaIter_zero ndaIter_succ projHessian_apply
  toEuclideanLin_projHessianPseudoInvMatrix rnISStochGrad_apply paramISStochGrad_apply
  expTiltCgf_apply expTiltRatio_apply expTiltMeasure_apply_eq nqeObj_apply isVarLoss_apply
  isVarObj_apply isVarStochGrad_apply ofLp_jointVec jointFst_apply jointSnd_apply
  jointFst_jointVec jointSnd_jointVec jointVec_jointFst_jointSnd jointVec_zero jointVec_add
  jointVec_neg jointVec_sub jointVec_smul inner_jointVec norm_jointVec_sq jointEquiv_apply
  jointEquiv_symm_apply mem_jointSet_iff jointVec_mem_jointSet_iff coupledGSeq_apply
  coupledHSeq_apply coupledNDATheta_zero coupledNDAMu_zero coupledNDATheta_succ
  coupledNDAMu_succ
local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ

variable {p s r q m l : ℕ}

/-! ### 1. Secondary Importance Sampling and Extended Coupled Dual Averaging -/

section SecondaryIS
variable (A : Mat p s) (b : Fin p → ℝ) (G : EucV s → EucV r → EucV s)
  (ℓ : EucV r → EucV m → ℝ) (κ : EucV r → EucV l → ℝ)
  (ν : EucV l) (θ : EucV s) (μ : EucV m) (x : EucV r)

/-- Secondary importance-sampled variance gradient
`H_ν(θ, μ, x) = (‖P_{A_a^θ} G(θ, x)‖² κ(x, ν)) • ∇_μ ℓ(x, μ)`. -/
noncomputable def secondaryISStochGrad : EucV m :=
  (‖activeProjector A b θ (G θ x)‖ ^ 2 * κ x ν) • gradient (fun μ' ↦ ℓ x μ') μ

theorem secondaryISStochGrad_def : secondaryISStochGrad A b G ℓ κ =
    fun ν θ μ x ↦ (‖activeProjector A b θ (G θ x)‖ ^ 2 * κ x ν) •
      gradient (fun μ' ↦ ℓ x μ') μ := by rfl

@[local simp] theorem secondaryISStochGrad_apply :
    secondaryISStochGrad A b G ℓ κ ν θ μ x =
      (‖activeProjector A b θ (G θ x)‖ ^ 2 * κ x ν) • gradient (fun μ' ↦ ℓ x μ') μ := by rfl

theorem secondaryISStochGrad_eq_smul_isVarStochGrad :
    secondaryISStochGrad A b G ℓ κ ν θ μ x = κ x ν • isVarStochGrad A b G ℓ θ μ x := by
  rw [secondaryISStochGrad_apply, isVarStochGrad_apply, smul_smul, mul_comm]
end SecondaryIS
attribute [local simp] secondaryISStochGrad_apply

/-- Unbiasedness of `secondaryISStochGrad` under any valid secondary IS law `ℙ_sec ν`. -/
theorem integral_secondaryISStochGrad_eq_gradient_isVarObj {𝒩 : Set (EucV l)}
    {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)} [SigmaFinite ℙ₀]
    {ℙ_sec : EucV l → Measure (EucV r)} {κ : EucV r → EucV l → ℝ}
    (hSec : IsParametricISFamily 𝒩 ℙ₀ ℙ_sec κ) {ν : EucV l} (hν : ν ∈ 𝒩)
    (A : Mat p s) (b : Fin p → ℝ) (G : EucV s → EucV r → EucV s) {ℓ : EucV r → EucV m → ℝ}
    (θ : EucV s) (hU_open : IsOpen U_ℳ) (hClass : AssumptionISClass U_ℳ ℓ)
    (hV_int : ∀ μ ∈ U_ℳ, Integrable (isVarLoss A b G ℓ θ μ) ℙ₀) {μ : EucV m} (hμ : μ ∈ U_ℳ) :
    ∫ x, secondaryISStochGrad A b G ℓ κ ν θ μ x ∂(ℙ_sec ν) =
      gradient (isVarObj A b ℙ₀ G ℓ θ) μ := by
  have := hSec.isProb ν hν
  rw [gradient_isVarObj A b G θ hU_open hClass hV_int hμ,
    ← Measure.withDensity_rnDeriv_eq ℙ₀ (ℙ_sec ν) (hSec.absCont ν hν),
    integral_withDensity_eq_integral_toReal_smul (ℙ₀.measurable_rnDeriv (ℙ_sec ν))
      (ℙ₀.rnDeriv_lt_top (ℙ_sec ν))]
  exact integral_congr_ae ((hSec.rnDeriv_ae_eq ν hν).mono fun x hx ↦ by
    simp only [secondaryISStochGrad_eq_smul_isVarStochGrad, hx])

section ExtCoupledNDA
variable {Ω : Type*} (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
  (G : EucV s → EucV r → EucV s) (ℓ : EucV r → EucV m → ℝ) (κ : EucV r → EucV l → ℝ)
  (ν : EucV l) (α_seq : ℕ → ℝ) (X_IS X_sec : ℕ → Ω → EucV r) (θ₀ : EucV s) (μ₀ : EucV m)

private noncomputable def extCoupledNDAState : ℕ → Ω → EucV s × EucV m × EucV s × EucV m
  | 0, _ => (θ₀, μ₀, 0, 0)
  | n + 1, ω =>
    let st := extCoupledNDAState n ω
    let Sθ := st.2.2.1 + α_seq n • paramISStochGrad G ℓ st.2.1 st.1 (X_IS n ω)
    let Sμ := st.2.2.2 + α_seq n • secondaryISStochGrad A b G ℓ κ ν st.1 st.2.1 (X_sec n ω)
    (ndaStep (polyhedron A b) θ₀ Sθ, ndaStep (polyhedron C d) μ₀ Sμ, Sθ, Sμ)

/-- Decision-parameter iterate `θ_n(ω)` of the extended secondary-IS coupled NDA recursion. -/
noncomputable def extCoupledNDATheta (n : ℕ) (ω : Ω) : EucV s :=
  (extCoupledNDAState A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω).1

/-- IS-parameter iterate `μ_n(ω)` of the extended secondary-IS coupled NDA recursion. -/
noncomputable def extCoupledNDAMu (n : ℕ) (ω : Ω) : EucV m :=
  (extCoupledNDAState A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω).2.1

/-- Primary IS gradient sequence along the extended secondary-IS coupled NDA recursion. -/
noncomputable def extCoupledGSeq (k : ℕ) (ω : Ω) : EucV s :=
  paramISStochGrad G ℓ (extCoupledNDAMu A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω)
    (extCoupledNDATheta A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω) (X_IS k ω)

/-- Secondary IS variance-gradient sequence along the extended coupled NDA recursion. -/
noncomputable def extCoupledHSeq (k : ℕ) (ω : Ω) : EucV m :=
  secondaryISStochGrad A b G ℓ κ ν
    (extCoupledNDATheta A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω)
    (extCoupledNDAMu A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω) (X_sec k ω)

theorem extCoupledGSeq_def : extCoupledGSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ = fun k ω ↦
    paramISStochGrad G ℓ (extCoupledNDAMu A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω)
      (extCoupledNDATheta A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω) (X_IS k ω) := by rfl

theorem extCoupledHSeq_def : extCoupledHSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ = fun k ω ↦
    secondaryISStochGrad A b G ℓ κ ν
      (extCoupledNDATheta A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω)
      (extCoupledNDAMu A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω) (X_sec k ω) := by rfl

@[local simp] theorem extCoupledGSeq_apply (k : ℕ) (ω : Ω) :
    extCoupledGSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω =
      paramISStochGrad G ℓ (extCoupledNDAMu A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω)
        (extCoupledNDATheta A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω) (X_IS k ω) := by rfl

@[local simp] theorem extCoupledHSeq_apply (k : ℕ) (ω : Ω) :
    extCoupledHSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω =
      secondaryISStochGrad A b G ℓ κ ν
        (extCoupledNDATheta A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω)
        (extCoupledNDAMu A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω) (X_sec k ω) := by rfl

@[local simp] theorem extCoupledNDATheta_zero (ω : Ω) :
    extCoupledNDATheta A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ 0 ω = θ₀ := by rfl

@[local simp] theorem extCoupledNDAMu_zero (ω : Ω) :
    extCoupledNDAMu A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ 0 ω = μ₀ := by rfl

private lemma extCoupledNDAState_sums (n : ℕ) (ω : Ω) :
    (extCoupledNDAState A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω).2.2.1 =
      ∑ k ∈ Finset.range n, α_seq k •
        extCoupledGSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω ∧
    (extCoupledNDAState A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω).2.2.2 =
      ∑ k ∈ Finset.range n, α_seq k •
        extCoupledHSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω := by
  induction n with
  | zero => simp [extCoupledNDAState]
  | succ n ih =>
    exact ⟨by rw [Finset.sum_range_succ, ← ih.1]; rfl, by rw [Finset.sum_range_succ, ← ih.2]; rfl⟩

@[local simp] theorem extCoupledNDATheta_succ (n : ℕ) (ω : Ω) :
    extCoupledNDATheta A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ (n + 1) ω =
      ndaStep (polyhedron A b) θ₀ (∑ k ∈ Finset.range (n + 1),
        α_seq k • extCoupledGSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω) := by
  change ndaStep (polyhedron A b) θ₀
    ((extCoupledNDAState A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω).2.2.1 +
      α_seq n • extCoupledGSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω) = _
  rw [(extCoupledNDAState_sums A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω).1,
    Finset.sum_range_succ]

@[local simp] theorem extCoupledNDAMu_succ (n : ℕ) (ω : Ω) :
    extCoupledNDAMu A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ (n + 1) ω =
      ndaStep (polyhedron C d) μ₀ (∑ k ∈ Finset.range (n + 1),
        α_seq k • extCoupledHSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω) := by
  change ndaStep (polyhedron C d) μ₀
    ((extCoupledNDAState A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω).2.2.2 +
      α_seq n • extCoupledHSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω) = _
  rw [(extCoupledNDAState_sums A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω).2,
    Finset.sum_range_succ]

/-- When `κ(x, ν) = 1`, extended coupled NDA reduces identically to primary coupled NDA. -/
theorem extCoupledNDA_eq_coupledNDA_of_one (hκ : ∀ x, κ x ν = 1) (n : ℕ) (ω : Ω) :
    extCoupledNDATheta A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω =
      coupledNDATheta A b C d G ℓ α_seq X_IS X_sec θ₀ μ₀ n ω ∧
    extCoupledNDAMu A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ n ω =
      coupledNDAMu A b C d G ℓ α_seq X_IS X_sec θ₀ μ₀ n ω := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨by simp, by simp⟩
    | succ m =>
      have hG : ∀ k ∈ Finset.range (m + 1),
          extCoupledGSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω =
            coupledGSeq A b C d G ℓ α_seq X_IS X_sec θ₀ μ₀ k ω := fun k hk ↦ by
        have hk' := ih k (Finset.mem_range.mp hk)
        simp only [extCoupledGSeq_apply, coupledGSeq_apply, hk'.1, hk'.2]
      have hH : ∀ k ∈ Finset.range (m + 1),
          extCoupledHSeq A b C d G ℓ κ ν α_seq X_IS X_sec θ₀ μ₀ k ω =
            coupledHSeq A b C d G ℓ α_seq X_IS X_sec θ₀ μ₀ k ω := fun k hk ↦ by
        have hk' := ih k (Finset.mem_range.mp hk)
        simp only [extCoupledHSeq_apply, coupledHSeq_apply,
          secondaryISStochGrad_eq_smul_isVarStochGrad, hκ, one_smul, hk'.1, hk'.2]
      refine ⟨?_, ?_⟩
      · rw [extCoupledNDATheta_succ, coupledNDATheta_succ]
        congr 1; exact Finset.sum_congr rfl fun k hk ↦ by rw [hG k hk]
      · rw [extCoupledNDAMu_succ, coupledNDAMu_succ]
        congr 1; exact Finset.sum_congr rfl fun k hk ↦ by rw [hH k hk]
end ExtCoupledNDA
attribute [local simp] extCoupledGSeq_apply extCoupledHSeq_apply extCoupledNDATheta_zero
  extCoupledNDAMu_zero extCoupledNDATheta_succ extCoupledNDAMu_succ

/-- Lemaire–Pagès mirrored exponential tilting (`ν = -μ`): the exponential factors `exp(∓⟪μ, x⟫)`
cancel identically in `secondaryISStochGrad`. -/
theorem secondaryISStochGrad_expTilt_neg {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    (hint : ∀ u : EucV r, Integrable (fun x ↦ Real.exp ⟪u, x⟫) ℙ₀)
    (A : Mat p s) (b : Fin p → ℝ) (G : EucV s → EucV r → EucV s) (θ : EucV s) (μ x : EucV r) :
    secondaryISStochGrad A b G (expTiltRatio ℙ₀) (expTiltRatio ℙ₀) (-μ) θ μ x =
      (‖activeProjector A b θ (G θ x)‖ ^ 2 *
        Real.exp (expTiltCgf ℙ₀ μ + expTiltCgf ℙ₀ (-μ))) •
        (gradient (expTiltCgf ℙ₀) μ - x) := by
  rw [secondaryISStochGrad_apply, gradient_expTiltRatio hint x μ, smul_smul, mul_assoc]
  congr 1; congr 1
  rw [expTiltRatio_apply, expTiltRatio_apply, ← Real.exp_add, inner_neg_left]
  congr 1; ring

end Papers.arxiv_2504_03560
