module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Parilli, Sergi Martinez, Carlos
   Mastalli, "Endpoint-Explicit Differential Dynamic Programming via Exact Resolution",
   arXiv:2503.03897 (v1), https://arxiv.org/abs/2503.03897. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03897.EndpointIndependentRiccati

/-!
# Endpoint-Dependent Riccati Recursion and Total Search Direction Resolution

Formalizes Section III-C (`alg:updatebackwardpass`) and Section III-D (`alg:computeDirection`) of
Parilli, Martinez, and Mastalli (`arXiv:2503.03897v1`): endpoint-dependent Q-function Jacobians,
feed-forward policies across forward dynamics, inverse-dynamics Schur-complement, and
inverse-dynamics nullspace factorizations, the endpoint-dependent backward sweep and linear
rollout solving `A W̌ = Bᵀ`, full-rank and range-space endpoint Lagrange multipliers, the combined
search direction solving the terminal-constrained optimal control KKT system, the corrected total
value-function expansion, and a concrete horizon-2 instantiation witness.

## Main declarations

- `Papers.arxiv_2503_03897.qXC`, `Papers.arxiv_2503_03897.qUC`: endpoint-dependent Q-function
  Jacobians.
- `Papers.arxiv_2503_03897.IsEndpointDepPolicySolver`: exactness predicate for the condensed
  endpoint-dependent policy KKT system.
- `Papers.arxiv_2503_03897.forwardPolicy_isEndpointDepPolicySolver`,
  `Papers.arxiv_2503_03897.invSchurPolicy_isEndpointDepPolicySolver`,
  `Papers.arxiv_2503_03897.invNullPolicy_isEndpointDepPolicySolver`: exactness across all three
  stagewise factorizations.
- `Papers.arxiv_2503_03897.algoUpdateBackwardPass_solves_endpointDepKKT`: soundness of Algorithm 2
  (`alg:updatebackwardpass`) for solving `A W̌ = Bᵀ`.
- `Papers.arxiv_2503_03897.endpointMultiplierFullRank`,
  `Papers.arxiv_2503_03897.endpointMultiplierRangeSpace`: full-rank and rank-deficient endpoint
  Lagrange multipliers.
- `Papers.arxiv_2503_03897.algoComputeDirection_fullRank_solves_terminalConstrainedKKT`,
  `Papers.arxiv_2503_03897.algoComputeDirection_rangeSpace_solves_terminalConstrainedKKT`:
  soundness of Algorithm 3 (`alg:computeDirection`) for solving the full terminal-constrained KKT
  system.

## Source correspondence

- `main.tex` (`eq:replace_b_by_B`, `eq:constrained-qual-system-inv`,
  `eq:constrained-qual-system-inv-condensed`, `eq:nullspace-constrained-kkt-reduced`,
  `eq:constrained_control_policy`, `alg:updatebackwardpass`,
  `eq:schur-detailed-constrained-policy`, `eq:inverse-detailed-constrained-policy_1`,
  `eq:inverse-detailed-constrained-policy_2`, `eq:value-func-approx-constrained`,
  `eq:value-func-cont-constrained`, `eq:constrained-rollout`, `alg:computeDirection`,
  `eq:constraint-multiplier`, `eq:constraint-multiplier-rengespace`, `eq:policy`,
  `eq:value-func-approx-total`, `eq:value-func-cont-total`).
- See `README.md#formalization-notes` for the quadratic cross-term adjustments to
  `eq:value-func-cont-total` (`deltaVTotalApprox_eq` and `paperTotalValueFormula_counterexample`).
-/

namespace Papers.arxiv_2503_03897

open Matrix

@[expose] public section

section Definitions

variable {nx nu nh nr nz ny nyc : Type*} [Fintype nx] [Fintype nu] [Fintype nh] [Fintype nr]

/-- Endpoint-dependent state Q-Jacobian `Q_{xc} = f_xᵀ V̌_{xc}'`
(`eq:constrained-qual-system-inv`). -/
def qXC (fx : Matrix nx nx ℝ) (Vxc' : Matrix nx nr ℝ) : Matrix nx nr ℝ :=
  fxᵀ * Vxc'

/-- Endpoint-dependent control Q-Jacobian `Q_{uc} = f_uᵀ V̌_{xc}'`
(`eq:constrained-qual-system-inv`). -/
def qUC (fu : Matrix nx nu ℝ) (Vxc' : Matrix nx nr ℝ) : Matrix nu nr ℝ :=
  fuᵀ * Vxc'

/-- Exact stagewise endpoint-dependent policy solver specification
(`eq:constrained-qual-system-inv-condensed`, `eq:constrained_control_policy`): for every state
sensitivity matrix `δX_c`, `δU_c = -π̌_c - Π̂ δX_c` and `δΛ_c(δX_c)` solve the condensed
endpoint-dependent KKT system. -/
def IsEndpointDepPolicySolver
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ) (Quc : Matrix nu nr ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ)
    (piCheckC : Matrix nu nr ℝ) (PiHat : Matrix nu nx ℝ)
    (dLambdaMap : Matrix nx nr ℝ → Matrix nh nr ℝ) : Prop :=
  ∀ dXc : Matrix nx nr ℝ,
    let dUc := -piCheckC - PiHat * dXc
    Quu * dUc + huᵀ * dLambdaMap dXc = -(Quc + Qux * dXc) ∧
    hu * dUc = -(hx * dXc)

/-- Forward-dynamics endpoint-dependent feed-forward term `π̌_{u_c} = Q_{uu}⁻¹ Q_{uc}`
(`eq:schur-detailed-constrained-policy`). -/
noncomputable def forwardPiCheckC [DecidableEq nu]
    (Quu : Matrix nu nu ℝ) (Quc : Matrix nu nr ℝ) : Matrix nu nr ℝ :=
  Quu⁻¹ * Quc

/-- Inverse-dynamics Schur-complement endpoint-dependent feed-forward term `π̌_{s_c}`
(`eq:inverse-detailed-constrained-policy_1`). -/
noncomputable def invSchurPiCheckC [DecidableEq nu] [DecidableEq nh]
    (Quu : Matrix nu nu ℝ) (Quc : Matrix nu nr ℝ) (hu : Matrix nh nu ℝ) : Matrix nu nr ℝ :=
  let pic := forwardPiCheckC Quu Quc
  let pisc := -(hu * pic)
  pic + schurAuxMat Quu hu * (schurReducedQuu Quu hu * pisc)

/-- Inverse-dynamics Schur-complement endpoint-dependent multiplier map `δΛ_{s_c}(δX_c)`. -/
noncomputable def invSchurEndpointLambda [DecidableEq nu] [DecidableEq nh]
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ) (Quc : Matrix nu nr ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) (dXc : Matrix nx nr ℝ) : Matrix nh nr ℝ :=
  let pic := forwardPiCheckC Quu Quc
  let Pi := forwardGain Quu Qux
  let pisc := -(hu * pic)
  let PiS := hx - hu * Pi
  schurReducedQuu Quu hu * (pisc + PiS * dXc)

/-- Inverse-dynamics nullspace endpoint-dependent feed-forward term
`π̌_{n_c} = Z Q_{zz}⁻¹ Zᵀ Q_{uc}` (`eq:inverse-detailed-constrained-policy_2`). -/
noncomputable def invNullPiCheckC [Fintype nz] [DecidableEq nz]
    (Z : Matrix nu nz ℝ) (Quu : Matrix nu nu ℝ) (Quc : Matrix nu nr ℝ) : Matrix nu nr ℝ :=
  Z * ((nullspaceQzz Z Quu)⁻¹ * (Zᵀ * Quc))

/-- Inverse-dynamics nullspace endpoint-dependent multiplier map `δΛ_{n_c}(δX_c)`. -/
noncomputable def invNullEndpointLambda [Fintype nz] [DecidableEq nu] [DecidableEq nz]
    [DecidableEq nh]
    (Z : Matrix nu nz ℝ) (Y : Matrix nu nh ℝ)
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ) (Quc : Matrix nu nr ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) (dXc : Matrix nx nr ℝ) : Matrix nh nr ℝ :=
  -(((hu * Y)⁻¹)ᵀ *
    (Yᵀ *
      (Quu * (-invNullPiCheckC Z Quu Quc - invNullGain Z Y Quu Qux hx hu * dXc) +
        Quc + Qux * dXc)))

/-- Endpoint-dependent value-function matrix term `ΔV̌_{c_1} = π̌_cᵀ Q_{uu} π̌_c`
(`eq:value-func-cont-constrained`). -/
def deltaVCheck1 (Quu : Matrix nu nu ℝ) (piCheckC : Matrix nu nr ℝ) : Matrix nr nr ℝ :=
  piCheckCᵀ * Quu * piCheckC

/-- Endpoint-dependent value-function matrix term `ΔV̌_{c_2} = -π̌_cᵀ Q_{uc}`
(`eq:value-func-cont-constrained`). -/
def deltaVCheck2 (Quc : Matrix nu nr ℝ) (piCheckC : Matrix nu nr ℝ) : Matrix nr nr ℝ :=
  -(piCheckCᵀ * Quc)

/-- Endpoint-dependent value-function gradient part `V̌_{xc_1} = Π̂ᵀ Q_{uu} π̌_c - Q_{xu} π̌_c`
(`eq:value-func-cont-constrained`). -/
def vCheckXC1 (Quu : Matrix nu nu ℝ) (Qxu : Matrix nx nu ℝ)
    (piCheckC : Matrix nu nr ℝ) (PiHat : Matrix nu nx ℝ) : Matrix nx nr ℝ :=
  PiHatᵀ * Quu * piCheckC - Qxu * piCheckC

/-- Endpoint-dependent value-function gradient part `V̌_{xc_2} = Q_{xc} - Π̂ᵀ Q_{uc}`
(`eq:value-func-cont-constrained`). -/
def vCheckXC2 (Qxc : Matrix nx nr ℝ) (Quc : Matrix nu nr ℝ)
    (PiHat : Matrix nu nx ℝ) : Matrix nx nr ℝ :=
  Qxc - PiHatᵀ * Quc

/-- Updated endpoint-dependent value-function matrix `V̌_{xc} = V̌_{xc_1} + V̌_{xc_2}`. -/
def vCheckXC (Quu : Matrix nu nu ℝ) (Qxu : Matrix nx nu ℝ)
    (Qxc : Matrix nx nr ℝ) (Quc : Matrix nu nr ℝ)
    (piCheckC : Matrix nu nr ℝ) (PiHat : Matrix nu nx ℝ) : Matrix nx nr ℝ :=
  vCheckXC1 Quu Qxu piCheckC PiHat + vCheckXC2 Qxc Quc PiHat

/-- Endpoint-dependent quadratic value-function matrix `δV̌_c`
(`eq:value-func-approx-constrained`). -/
noncomputable def deltaVCheckApprox (Quu : Matrix nu nu ℝ) (Qxx : Matrix nx nx ℝ)
    (Qxu : Matrix nx nu ℝ) (Qux : Matrix nu nx ℝ)
    (Qxc : Matrix nx nr ℝ) (Quc : Matrix nu nr ℝ)
    (piCheckC : Matrix nu nr ℝ) (PiHat : Matrix nu nx ℝ)
    (dXc : Matrix nx nr ℝ) : Matrix nr nr ℝ :=
  (1 / 2 : ℝ) • (deltaVCheck1 Quu piCheckC + (2 : ℝ) • deltaVCheck2 Quc piCheckC) +
    dXcᵀ * vCheckXC Quu Qxu Qxc Quc piCheckC PiHat +
    (1 / 2 : ℝ) • (dXcᵀ * vHatXX Qxx Qxu Qux Quu PiHat * dXc)

omit [Fintype nx] [Fintype nu] [Fintype nh] [Fintype nr] in
/-- Stagewise endpoint-dependent policy assignment for Algorithm 2 across horizon `N`. -/
structure EndpointDepPolicySchedule (N : ℕ) (nx nu nh nr : Type*) where
  /-- Endpoint-dependent feed-forward matrix `π̌_{c_k}`. -/
  piCheckC : Fin N → Matrix nu nr ℝ
  /-- Endpoint-dependent stagewise multiplier map `δΛ_{c_k}(δX_{c_k})`. -/
  dLambdaMap : Fin N → Matrix nx nr ℝ → Matrix nh nr ℝ

omit [Fintype nh] in
/-- Auxiliary backward sweep computing `V̌_{xc, N - m}` by induction on `m`. -/
def backwardEndpointDepSweepAux {N : ℕ}
    (D : OCLinearizationData N nx nu nh nr)
    (P : StagewisePolicySchedule N nx nu nh)
    (PE : EndpointDepPolicySchedule N nx nu nh nr) :
    (m : ℕ) → m ≤ N → Matrix nx nr ℝ
  | 0, _ => -D.rxNᵀ
  | m + 1, hm =>
    let k := N - (m + 1)
    have hlt : k < N := by omega
    let idx : Fin N := ⟨k, hlt⟩
    let Vxx' := (backwardValueSweep D P idx.succ).1
    let Vxc' := backwardEndpointDepSweepAux D P PE m (Nat.le_of_succ_le hm)
    let Qxu := qXU (D.Lxu idx) (D.fx idx) (D.fu idx) Vxx'
    let Quu := qUU (D.Luu idx) (D.fu idx) Vxx'
    let Qxc := qXC (D.fx idx) Vxc'
    let Quc := qUC (D.fu idx) Vxc'
    vCheckXC Quu Qxu Qxc Quc (PE.piCheckC idx) (P.PiHat idx)

omit [Fintype nh] [Fintype nr] in
@[simp]
theorem backwardEndpointDepSweepAux_zero {N : ℕ}
    (D : OCLinearizationData N nx nu nh nr)
    (P : StagewisePolicySchedule N nx nu nh)
    (PE : EndpointDepPolicySchedule N nx nu nh nr) (h0 : 0 ≤ N) :
    backwardEndpointDepSweepAux D P PE 0 h0 = -D.rxNᵀ :=
  rfl

omit [Fintype nh] in
/-- Endpoint-dependent backward Riccati sweep (`alg:updatebackwardpass`, lines 1–5): returns
`V̌_{xc, k}` for `k = 0, ..., N` initialized at `-r_{x_N}ᵀ`. -/
def backwardEndpointDepSweep {N : ℕ}
    (D : OCLinearizationData N nx nu nh nr)
    (P : StagewisePolicySchedule N nx nu nh)
    (PE : EndpointDepPolicySchedule N nx nu nh nr)
    (t : Fin (N + 1)) : Matrix nx nr ℝ :=
  backwardEndpointDepSweepAux D P PE (N - t.1) (Nat.sub_le N t.1)

omit [Fintype nh] in
/-- Auxiliary `ℕ`-indexed linear rollout computing `δX_{c_m}` for `m < N + 1`. -/
def forwardEndpointDepRolloutAux {N : ℕ}
    (D : OCLinearizationData N nx nu nh nr)
    (P : StagewisePolicySchedule N nx nu nh)
    (PE : EndpointDepPolicySchedule N nx nu nh nr) :
    ∀ m : ℕ, m < N + 1 → Matrix nx nr ℝ
  | 0, _ => 0
  | k + 1, hk =>
    let idx : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    let dXk := forwardEndpointDepRolloutAux D P PE k (Nat.lt_of_succ_lt hk)
    let dUk := -PE.piCheckC idx - P.PiHat idx * dXk
    D.fx idx * dXk + D.fu idx * dUk

omit [Fintype nh] in
/-- Endpoint-dependent linear forward rollout (`eq:constrained-rollout`) computing `δX_{c_k}`
for `k = 0, ..., N` starting from `δX_{c_0} = 0`. -/
def forwardEndpointDepRollout {N : ℕ}
    (D : OCLinearizationData N nx nu nh nr)
    (P : StagewisePolicySchedule N nx nu nh)
    (PE : EndpointDepPolicySchedule N nx nu nh nr)
    (t : Fin (N + 1)) : Matrix nx nr ℝ :=
  forwardEndpointDepRolloutAux D P PE t.1 t.2

omit [Fintype nh] [Fintype nr] in
@[simp]
theorem forwardEndpointDepRollout_zero {N : ℕ}
    (D : OCLinearizationData N nx nu nh nr)
    (P : StagewisePolicySchedule N nx nu nh)
    (PE : EndpointDepPolicySchedule N nx nu nh nr) :
    forwardEndpointDepRollout D P PE 0 = 0 :=
  rfl

omit [Fintype nh] [Fintype nr] in
theorem forwardEndpointDepRollout_succ {N : ℕ}
    (D : OCLinearizationData N nx nu nh nr)
    (P : StagewisePolicySchedule N nx nu nh)
    (PE : EndpointDepPolicySchedule N nx nu nh nr)
    (k : Fin N) :
    forwardEndpointDepRollout D P PE k.succ =
      D.fx k * forwardEndpointDepRollout D P PE k.castSucc +
        D.fu k * (-PE.piCheckC k - P.PiHat k * forwardEndpointDepRollout D P PE k.castSucc) :=
  rfl

omit [Fintype nx] [Fintype nu] [Fintype nh] in
/-- Full-rank endpoint constraint Lagrange multiplier
`β⁺ = (r_{x_N} δX_{c_N})⁻¹ (r̄ + r_{x_N} δx̂_N)` (`eq:constraint-multiplier`). -/
noncomputable def endpointMultiplierFullRank [DecidableEq nr]
    (rxN : Matrix nr nx ℝ) (rBar : nr → ℝ)
    (dxHatN : nx → ℝ) (dXCN : Matrix nx nr ℝ) : nr → ℝ :=
  (rxN * dXCN)⁻¹ *ᵥ (rBar + rxN *ᵥ dxHatN)

omit [Fintype nx] [Fintype nu] [Fintype nh] in
/-- Range-space endpoint constraint Lagrange multiplier
`β⁺ = Y_c (Y_cᵀ r_{x_N} δX_{c_N} Y_c)⁻¹ Y_cᵀ (r̄ + r_{x_N} δx̂_N)`
(`eq:constraint-multiplier-rengespace`). -/
noncomputable def endpointMultiplierRangeSpace [Fintype nyc] [DecidableEq nyc]
    (Yc : Matrix nr nyc ℝ) (rxN : Matrix nr nx ℝ) (rBar : nr → ℝ)
    (dxHatN : nx → ℝ) (dXCN : Matrix nx nr ℝ) : nr → ℝ :=
  Yc *ᵥ ((Ycᵀ * (rxN * dXCN) * Yc)⁻¹ *ᵥ (Ycᵀ *ᵥ (rBar + rxN *ᵥ dxHatN)))

omit [Fintype nx] [Fintype nu] [Fintype nh] in
/-- Combined state trajectory search direction `δx_k = δx̂_k - δX_{c_k} β⁺` (`eq:policy`). -/
def combinedStateDir {N : ℕ}
    (dxHat : Fin (N + 1) → nx → ℝ) (dX : Fin (N + 1) → Matrix nx nr ℝ)
    (betaPlus : nr → ℝ) (t : Fin (N + 1)) : nx → ℝ :=
  dxHat t - dX t *ᵥ betaPlus

omit [Fintype nx] [Fintype nu] [Fintype nh] in
/-- Combined control trajectory search direction `δu_k = δû_k - δU_{c_k} β⁺` (`eq:policy`). -/
def combinedControlDir {N : ℕ}
    (duHat : Fin N → nu → ℝ) (dU : Fin N → Matrix nu nr ℝ)
    (betaPlus : nr → ℝ) (k : Fin N) : nu → ℝ :=
  duHat k - dU k *ᵥ betaPlus

omit [Fintype nx] [Fintype nu] [Fintype nh] in
/-- Combined stagewise equality multiplier `γ⁺_k = γ̂⁺_k - δΛ_{c_k} β⁺`. -/
def combinedStagewiseMultiplier {N : ℕ}
    (gammaHat : Fin N → nh → ℝ) (dLambda : Fin N → Matrix nh nr ℝ)
    (betaPlus : nr → ℝ) (k : Fin N) : nh → ℝ :=
  gammaHat k - dLambda k *ᵥ betaPlus

omit [Fintype nx] [Fintype nu] [Fintype nh] in
/-- Combined dynamics costate `ξ⁺_k = ξ̂⁺_k - δΞ_{c_k} β⁺`. -/
def combinedCostateDir {N : ℕ}
    (xiHat : Fin (N + 1) → nx → ℝ) (dXi : Fin (N + 1) → Matrix nx nr ℝ)
    (betaPlus : nr → ℝ) (t : Fin (N + 1)) : nx → ℝ :=
  xiHat t - dXi t *ᵥ betaPlus

/-- Corrected total value-function constant term `ΔV_1` for `δu = -(π̂ - π̌_c β⁺) - Π̂ δx`. -/
def deltaVTotal1 (Quu : Matrix nu nu ℝ) (piHat : nu → ℝ)
    (piCheckC : Matrix nu nr ℝ) (betaPlus : nr → ℝ) : ℝ :=
  deltaVHat1 Quu piHat - 2 * (betaPlus ⬝ᵥ (piCheckCᵀ *ᵥ (Quu *ᵥ piHat))) +
    betaPlus ⬝ᵥ (deltaVCheck1 Quu piCheckC *ᵥ betaPlus)

/-- Corrected total value-function constant term `ΔV_2` for `δu = -(π̂ - π̌_c β⁺) - Π̂ δx`. -/
def deltaVTotal2 (Qu : nu → ℝ) (Quc : Matrix nu nr ℝ) (piHat : nu → ℝ)
    (piCheckC : Matrix nu nr ℝ) (betaPlus : nr → ℝ) : ℝ :=
  deltaVHat2 Qu piHat + betaPlus ⬝ᵥ (piCheckCᵀ *ᵥ Qu + Qucᵀ *ᵥ piHat) +
    betaPlus ⬝ᵥ (deltaVCheck2 Quc piCheckC *ᵥ betaPlus)

/-- Corrected total value-function gradient part `V_{x_1} = V̂_{x_1} - V̌_{xc_1} β⁺`. -/
def vTotalX1 (Quu : Matrix nu nu ℝ) (Qxu : Matrix nx nu ℝ)
    (piHat : nu → ℝ) (piCheckC : Matrix nu nr ℝ) (PiHat : Matrix nu nx ℝ)
    (betaPlus : nr → ℝ) : nx → ℝ :=
  vHatX1 Quu Qxu piHat PiHat - vCheckXC1 Quu Qxu piCheckC PiHat *ᵥ betaPlus

/-- Corrected total value-function gradient part `V_{x_2} = V̂_{x_2} - V̌_{xc_2} β⁺`. -/
def vTotalX2 (Qx : nx → ℝ) (Qu : nu → ℝ) (Qxc : Matrix nx nr ℝ) (Quc : Matrix nu nr ℝ)
    (PiHat : Matrix nu nx ℝ) (betaPlus : nr → ℝ) : nx → ℝ :=
  vHatX2 Qx Qu PiHat - vCheckXC2 Qxc Quc PiHat *ᵥ betaPlus

end Definitions

end

public section

private lemma mul_inv_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 := by
  rcases hM with ⟨u, rfl⟩
  simp

private lemma inv_mul_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 := by
  rcases hM with ⟨u, rfl⟩
  simp

section EndpointDepPolicy

variable {nx nu nh nr nz : Type*} [Fintype nx] [Fintype nu] [Fintype nh] [Fintype nr]

omit [Fintype nr] in
/-- Forward-dynamics endpoint-dependent policy (`eq:schur-detailed-constrained-policy`) solves
`eq:constrained-qual-system-inv-condensed` when `Q_{uu}` is invertible and `h_x = 0, h_u = 0`. -/
theorem forwardPolicy_isEndpointDepPolicySolver [DecidableEq nu]
    {Quu : Matrix nu nu ℝ} (hQuu : IsUnit Quu) (Qux : Matrix nu nx ℝ) (Quc : Matrix nu nr ℝ)
    {hx : Matrix nh nx ℝ} {hu : Matrix nh nu ℝ}
    (hhx : hx = 0) (hhu : hu = 0) :
    IsEndpointDepPolicySolver Quu Qux Quc hx hu
      (forwardPiCheckC Quu Quc) (forwardGain Quu Qux) (fun _ ↦ 0) := by
  have hQuuInv : Quu * Quu⁻¹ = 1 := mul_inv_isUnit hQuu
  intro dXc
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [forwardPiCheckC, forwardGain_def, hhu, transpose_zero, Matrix.zero_mul, add_zero,
      Matrix.mul_sub, Matrix.mul_neg, ← Matrix.mul_assoc, hQuuInv, Matrix.one_mul,
      ← Matrix.mul_assoc Quu (Quu⁻¹ * Qux) dXc, ← Matrix.mul_assoc Quu Quu⁻¹ Qux, hQuuInv,
      Matrix.one_mul]
    abel
  · rw [hhu, hhx, Matrix.zero_mul, Matrix.zero_mul, neg_zero]

omit [Fintype nr] in
/-- Transpose-form identity `π̌_{s_c} = π_c + (π_{sc}ᵀ Q̃_{uu} Ψ_sᵀ)ᵀ`
(`eq:inverse-detailed-constrained-policy_1`) when `Q_{uu}` is symmetric. -/
theorem invSchurPiCheckC_eq_paper_form [DecidableEq nu] [DecidableEq nh]
    {Quu : Matrix nu nu ℝ} (hQuuSymm : Quuᵀ = Quu)
    (Quc : Matrix nu nr ℝ) (hu : Matrix nh nu ℝ) :
    let pic := forwardPiCheckC Quu Quc
    let pisc := -(hu * pic)
    pic + (piscᵀ * schurReducedQuu Quu hu * (schurAuxMat Quu hu)ᵀ)ᵀ =
      invSchurPiCheckC Quu Quc hu := by
  have hQuuInvSymm : (Quu⁻¹)ᵀ = Quu⁻¹ := by
    calc
      (Quu⁻¹)ᵀ = (Quuᵀ)⁻¹ := by rw [Matrix.transpose_nonsing_inv]
      _ = Quu⁻¹ := by rw [hQuuSymm]
  have hS_symm : (schurComplement1 Quu hu)ᵀ = schurComplement1 Quu hu := by
    simp only [schurComplement1_def, transpose_mul, transpose_transpose, hQuuInvSymm,
      Matrix.mul_assoc]
  have hQtilde_symm : (schurReducedQuu Quu hu)ᵀ = schurReducedQuu Quu hu := by
    calc
      (schurReducedQuu Quu hu)ᵀ = ((schurComplement1 Quu hu)ᵀ)⁻¹ := by
        rw [schurReducedQuu_def, Matrix.transpose_nonsing_inv]
      _ = schurReducedQuu Quu hu := by rw [hS_symm, schurReducedQuu_def]
  dsimp only [invSchurPiCheckC]
  congr 1
  simp only [transpose_mul, transpose_transpose, hQtilde_symm, Matrix.mul_assoc]

omit [Fintype nr] in
/-- Inverse-dynamics Schur-complement endpoint-dependent policy
(`eq:inverse-detailed-constrained-policy_1`) solves `eq:constrained-qual-system-inv-condensed`
whenever `Q_{uu}` and `S_u = h_u Q_{uu}⁻¹ h_uᵀ` are invertible. -/
theorem invSchurPolicy_isEndpointDepPolicySolver [DecidableEq nu] [DecidableEq nh]
    {Quu : Matrix nu nu ℝ} (hQuu : IsUnit Quu) (Qux : Matrix nu nx ℝ) (Quc : Matrix nu nr ℝ)
    (hx : Matrix nh nx ℝ) {hu : Matrix nh nu ℝ}
    (hSu : IsUnit (schurComplement1 Quu hu)) :
    IsEndpointDepPolicySolver Quu Qux Quc hx hu
      (invSchurPiCheckC Quu Quc hu) (invSchurGain Quu Qux hx hu)
      (invSchurEndpointLambda Quu Qux Quc hx hu) := by
  have hQuuInv : Quu * Quu⁻¹ = 1 := mul_inv_isUnit hQuu
  have hSuInv : schurComplement1 Quu hu * schurReducedQuu Quu hu = 1 := mul_inv_isUnit hSu
  intro dXc
  dsimp only
  set pic := forwardPiCheckC Quu Quc
  set Pi := forwardGain Quu Qux
  set pisc := -(hu * pic)
  set PiS := hx - hu * Pi
  set lam := schurReducedQuu Quu hu * (pisc + PiS * dXc)
  have hlam_eq : invSchurEndpointLambda Quu Qux Quc hx hu dXc = lam := rfl
  have hdUc :
      -(invSchurPiCheckC Quu Quc hu) - invSchurGain Quu Qux hx hu * dXc =
        -(pic + Pi * dXc) - Quu⁻¹ * (huᵀ * lam) := by
    simp only [invSchurPiCheckC, invSchurGain_def, schurAuxMat_def, pic, Pi, pisc, PiS, lam,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [hdUc, hlam_eq]
  refine ⟨?_, ?_⟩
  · have hQpi : Quu * (pic + Pi * dXc) = Quc + Qux * dXc := by
      simp only [pic, Pi, forwardPiCheckC, forwardGain_def, Matrix.mul_add, ← Matrix.mul_assoc,
        hQuuInv, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.mul_neg, hQpi, ← Matrix.mul_assoc Quu Quu⁻¹ _, hQuuInv,
      Matrix.one_mul]
    abel
  · have hhu_eq : hu * Quu⁻¹ * huᵀ = schurComplement1 Quu hu := (schurComplement1_def Quu hu).symm
    have hhupi : hu * (pic + Pi * dXc) = hx * dXc - (pisc + PiS * dXc) := by
      simp only [pisc, PiS, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    rw [Matrix.mul_sub, Matrix.mul_neg, hhupi, ← Matrix.mul_assoc hu Quu⁻¹ _,
      ← Matrix.mul_assoc (hu * Quu⁻¹) huᵀ lam, hhu_eq]
    dsimp only [lam]
    rw [← Matrix.mul_assoc (schurComplement1 Quu hu) (schurReducedQuu Quu hu) _, hSuInv,
      Matrix.one_mul]
    abel

omit [Fintype nr] in
/-- Inverse-dynamics nullspace reduced triangular system (`eq:nullspace-constrained-kkt-reduced`):
for `δU_{n_c} = -π_{n_c} - Π_n δX_c` and `δU_{y_c} = -(h_u Y)⁻¹ h_x δX_c`, the reduced block
system holds. -/
theorem invNullReducedSystem_eq [Fintype nz] [DecidableEq nz] [DecidableEq nh]
    {Z : Matrix nu nz ℝ} {Y : Matrix nu nh ℝ}
    {Quu : Matrix nu nu ℝ} (hQzz : IsUnit (nullspaceQzz Z Quu))
    (Qux : Matrix nu nx ℝ) (Quc : Matrix nu nr ℝ)
    (hx : Matrix nh nx ℝ) {hu : Matrix nh nu ℝ} (hhuY : IsUnit (hu * Y))
    (dXc : Matrix nx nr ℝ) :
    let dUzc :=
      -((nullspaceQzz Z Quu)⁻¹ * (Zᵀ * Quc)) -
        ((nullspaceQzz Z Quu)⁻¹ * (Zᵀ * Qux)) * dXc
    let dUyc := -((hu * Y)⁻¹ * (hx * dXc))
    nullspaceQzz Z Quu * dUzc + (Zᵀ * Quu * Y) * dUyc =
        -(Zᵀ * Quc + (Zᵀ * Qux) * dXc) -
          (Zᵀ * Quu * Y) * ((hu * Y)⁻¹ * (hx * dXc)) ∧
      (hu * Y) * dUyc = -(hx * dXc) := by
  have hQzzInv : nullspaceQzz Z Quu * (nullspaceQzz Z Quu)⁻¹ = 1 := mul_inv_isUnit hQzz
  have hhuYInv : (hu * Y) * (hu * Y)⁻¹ = 1 := mul_inv_isUnit hhuY
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_neg, ← Matrix.mul_assoc _ _ (Zᵀ * Quc), hQzzInv,
      Matrix.one_mul, ← Matrix.mul_assoc (nullspaceQzz Z Quu) _ dXc,
      ← Matrix.mul_assoc (nullspaceQzz Z Quu) (nullspaceQzz Z Quu)⁻¹ (Zᵀ * Qux),
      hQzzInv, Matrix.one_mul, Matrix.mul_neg]
    abel
  · rw [Matrix.mul_neg, ← Matrix.mul_assoc (hu * Y) (hu * Y)⁻¹ (hx * dXc), hhuYInv,
      Matrix.one_mul]

omit [Fintype nr] in
/-- Inverse-dynamics nullspace endpoint-dependent policy
(`eq:inverse-detailed-constrained-policy_2`) solves `eq:constrained-qual-system-inv-condensed`
whenever `[Z | Y]` spans `ℝ^{n_u}`, `h_u Z = 0`, `Q_{zz} = Zᵀ Q_{uu} Z` is invertible, and
`h_u Y` is invertible. -/
theorem invNullPolicy_isEndpointDepPolicySolver [Fintype nz]
    [DecidableEq nu] [DecidableEq nz] [DecidableEq nh]
    {Z : Matrix nu nz ℝ} {Y : Matrix nu nh ℝ}
    (hspan : (fromCols Z Y).HasFullRowRank)
    {Quu : Matrix nu nu ℝ} (hQzz : IsUnit (nullspaceQzz Z Quu))
    (Qux : Matrix nu nx ℝ) (Quc : Matrix nu nr ℝ)
    (hx : Matrix nh nx ℝ) {hu : Matrix nh nu ℝ}
    (hZnull : hu * Z = 0) (hhuY : IsUnit (hu * Y)) :
    IsEndpointDepPolicySolver Quu Qux Quc hx hu
      (invNullPiCheckC Z Quu Quc) (invNullGain Z Y Quu Qux hx hu)
      (invNullEndpointLambda Z Y Quu Qux Quc hx hu) := by
  intro dXc
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i c
    have hcol :=
      (invNullPolicy_isStagewisePolicySolver hspan hQzz Qux (fun j ↦ Quc j c) hx hZnull hhuY 0
        (fun r ↦ dXc r c)).1
    have hpi_col :
        invNullPiHat Z Y Quu (fun j ↦ Quc j c) hu 0 = fun j ↦ invNullPiCheckC Z Quu Quc j c := by
      ext j
      rw [invNullPiHat_def]
      dsimp only [invNullPiCheckC]
      rw [mulVec_zero, add_zero]
      rfl
    have hlam_col :
        invNullGamma Z Y Quu Qux (fun j ↦ Quc j c) hx hu 0 (fun r ↦ dXc r c) =
          fun l ↦ invNullEndpointLambda Z Y Quu Qux Quc hx hu dXc l c := by
      ext l
      simp only [invNullGamma_def, invNullEndpointLambda, hpi_col, mulVec_mulVec,
        ← Matrix.mul_assoc, ← transpose_mul]
      rfl
    have hi := congr_fun hcol i
    rw [hpi_col, hlam_col] at hi
    simpa [Matrix.mul_apply, mulVec, dotProduct] using hi
  · ext i c
    have hcol :=
      (invNullPolicy_isStagewisePolicySolver hspan hQzz Qux (fun j ↦ Quc j c) hx hZnull hhuY 0
        (fun r ↦ dXc r c)).2
    have hpi_col :
        invNullPiHat Z Y Quu (fun j ↦ Quc j c) hu 0 = fun j ↦ invNullPiCheckC Z Quu Quc j c := by
      ext j
      rw [invNullPiHat_def]
      dsimp only [invNullPiCheckC]
      rw [mulVec_zero, add_zero]
      rfl
    have hi := congr_fun hcol i
    rw [hpi_col] at hi
    simpa [Matrix.mul_apply, mulVec, dotProduct] using hi

omit [Fintype nr] in
/-- Forward-dynamics simplification `ΔV̌_{c_1} = π̌_{u_c}ᵀ Q_{uc}` when `Q_{uu}` is invertible
(`main.tex:570`). -/
theorem forward_deltaVCheck1_eq [DecidableEq nu]
    {Quu : Matrix nu nu ℝ} (hQuu : IsUnit Quu) (Quc : Matrix nu nr ℝ) :
    deltaVCheck1 Quu (forwardPiCheckC Quu Quc) = (forwardPiCheckC Quu Quc)ᵀ * Quc := by
  rw [deltaVCheck1, forwardPiCheckC, Matrix.mul_assoc _ Quu (Quu⁻¹ * Quc),
    ← Matrix.mul_assoc Quu Quu⁻¹ Quc, mul_inv_isUnit hQuu, Matrix.one_mul]

omit [Fintype nx] [Fintype nr] in
/-- Forward-dynamics simplification `V̌_{xc_1} = 0` when `Q_{uu}` is symmetric invertible and
`Q_{xu}ᵀ = Q_{ux}` (`main.tex:570`). -/
theorem forward_vCheckXC1_eq_zero [DecidableEq nu]
    {Quu : Matrix nu nu ℝ} (hQuu : IsUnit Quu) (hQuuSymm : Quuᵀ = Quu)
    (Qxu : Matrix nx nu ℝ) (Qux : Matrix nu nx ℝ)
    (hQxu : Qxuᵀ = Qux) (Quc : Matrix nu nr ℝ) :
    vCheckXC1 Quu Qxu (forwardPiCheckC Quu Quc) (forwardGain Quu Qux) = 0 := by
  have hQuuInvSymm : Quu⁻¹ᵀ = Quu⁻¹ := by
    calc
      Quu⁻¹ᵀ = (Quuᵀ)⁻¹ := by rw [Matrix.transpose_nonsing_inv]
      _ = Quu⁻¹ := by rw [hQuuSymm]
  rw [vCheckXC1, forwardPiCheckC, forwardGain_def, transpose_mul, Matrix.mul_assoc Quxᵀ Quu⁻¹ᵀ Quu,
    hQuuInvSymm, inv_mul_isUnit hQuu, Matrix.mul_one, ← hQxu, transpose_transpose, sub_self]

omit [Fintype nr] in
/-- Key stagewise endpoint-dependent Riccati stationarity bridge: for any exact policy
`(π̌_c, Π̂, δΛ_c)` solving `eq:constrained-qual-system-inv-condensed`, setting
`δU_c = -π̌_c - Π̂ δX_c` yields
`V_{xx} δX_c + V̌_{xc} = Q_{xx} δX_c + Q_{xu} δU_c + h_xᵀ δΛ_c(δX_c) + Q_{xc}`. -/
theorem vHatXX_mul_add_vCheckXC_eq
    {Quu : Matrix nu nu ℝ} (Qxx : Matrix nx nx ℝ) (Qxu : Matrix nx nu ℝ) (Qux : Matrix nu nx ℝ)
    (Qxc : Matrix nx nr ℝ) (Quc : Matrix nu nr ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ)
    {piCheckC : Matrix nu nr ℝ} {PiHat : Matrix nu nx ℝ}
    {dLambdaMap : Matrix nx nr ℝ → Matrix nh nr ℝ}
    (hpol : IsEndpointDepPolicySolver Quu Qux Quc hx hu piCheckC PiHat dLambdaMap)
    (dXc : Matrix nx nr ℝ) :
    let dUc := -piCheckC - PiHat * dXc
    vHatXX Qxx Qxu Qux Quu PiHat * dXc + vCheckXC Quu Qxu Qxc Quc piCheckC PiHat =
      Qxx * dXc + Qxu * dUc + hxᵀ * dLambdaMap dXc + Qxc := by
  classical
  ext i c
  let replCol (dx : nx → ℝ) : Matrix nx nr ℝ :=
    Matrix.of fun r c' ↦ if c' = c then dx r else dXc r c'
  have hrepl_self : replCol (fun r ↦ dXc r c) = dXc := by
    ext r c'
    by_cases hc : c' = c <;> simp [replCol, hc]
  let piCol : nu → ℝ := fun j ↦ piCheckC j c
  let lamCol : (nx → ℝ) → nh → ℝ := fun dx l ↦ dLambdaMap (replCol dx) l c
  have hcolPol :
      IsStagewisePolicySolver Quu Qux (fun j ↦ Quc j c) hx hu 0 piCol PiHat lamCol := by
    intro dx
    have hmat := hpol (replCol dx)
    dsimp only at hmat ⊢
    refine ⟨?_, ?_⟩
    · ext j
      have hj := congr_fun (congr_fun hmat.1 j) c
      simpa [piCol, lamCol, replCol, Matrix.mul_apply, mulVec, dotProduct] using hj
    · ext l
      have hl := congr_fun (congr_fun hmat.2 l) c
      simpa [piCol, replCol, Matrix.mul_apply, mulVec, dotProduct] using hl
  have hbridge :=
    vHatXX_mulVec_add_vHatX_eq Qxx Qxu Qux (fun r ↦ Qxc r c) (fun j ↦ Quc j c) hx hu 0
      hcolPol (fun r ↦ dXc r c)
  have hlam_eq : lamCol (fun r ↦ dXc r c) = fun l ↦ dLambdaMap dXc l c := by
    ext l
    dsimp only [lamCol]
    rw [hrepl_self]
  have hi := congr_fun hbridge i
  rw [hlam_eq] at hi
  simpa [piCol, vCheckXC, vCheckXC1, vCheckXC2, vHatX_def, vHatX1_def, vHatX2_def,
    Matrix.mul_apply, mulVec, dotProduct] using hi

end EndpointDepPolicy

section UpdateBackwardPass

variable {N : ℕ} {nx nu nh nr : Type*} [Fintype nx] [Fintype nu] [Fintype nh] [Fintype nr]

omit [Fintype nh] [Fintype nr] in
/-- Terminal boundary condition of `backwardEndpointDepSweep` (`alg:updatebackwardpass`, line 1). -/
theorem backwardEndpointDepSweep_last
    (D : OCLinearizationData N nx nu nh nr)
    (P : StagewisePolicySchedule N nx nu nh)
    (PE : EndpointDepPolicySchedule N nx nu nh nr) :
    backwardEndpointDepSweep D P PE (Fin.last N) = -D.rxNᵀ := by
  have haux :
      ∀ (m : ℕ) (hm : m ≤ N), m = 0 → backwardEndpointDepSweepAux D P PE m hm = -D.rxNᵀ := by
    rintro _ hm rfl
    rfl
  exact haux (N - N) (Nat.sub_le N N) (Nat.sub_self N)

omit [Fintype nh] [Fintype nr] in
/-- Backward stage transition of `backwardEndpointDepSweep` from `k + 1` to `k`. -/
theorem backwardEndpointDepSweep_step
    (D : OCLinearizationData N nx nu nh nr)
    (P : StagewisePolicySchedule N nx nu nh)
    (PE : EndpointDepPolicySchedule N nx nu nh nr)
    (k : Fin N) :
    let Vxx' := (backwardValueSweep D P k.succ).1
    let Vxc' := backwardEndpointDepSweep D P PE k.succ
    let Qxu := qXU (D.Lxu k) (D.fx k) (D.fu k) Vxx'
    let Quu := qUU (D.Luu k) (D.fu k) Vxx'
    let Qxc := qXC (D.fx k) Vxc'
    let Quc := qUC (D.fu k) Vxc'
    backwardEndpointDepSweep D P PE k.castSucc =
      vCheckXC Quu Qxu Qxc Quc (PE.piCheckC k) (P.PiHat k) := by
  have hsub : N - k.1 = (N - (k.1 + 1)) + 1 := by omega
  have hle : (N - (k.1 + 1)) + 1 ≤ N := by omega
  have haux :
      backwardEndpointDepSweepAux D P PE (N - k.1) (Nat.sub_le N k.1) =
        backwardEndpointDepSweepAux D P PE ((N - (k.1 + 1)) + 1) hle := by
    congr 1
  simp only [backwardEndpointDepSweep, Fin.val_castSucc, Fin.val_succ]
  rw [haux]
  dsimp only [backwardEndpointDepSweepAux]
  have hidx : (⟨N - (N - (k.1 + 1) + 1), by omega⟩ : Fin N) = k := by
    apply Fin.ext
    simp only
    omega
  simp only [hidx]

omit [Fintype nr] in
/-- Soundness of Algorithm 2 (`alg:updatebackwardpass`, Section III-C): given any exact
endpoint-dependent stagewise policy schedule `PE`, the backward sweep `V̌_{xc}` and linear
forward rollout `δX_c` produce an exact solution `(δX_c, δU_c, δΛ_c, δΞ_c)` to the matrix KKT
system `A W̌ = Bᵀ` (`IsEndpointDepOCKKT`). -/
theorem algoUpdateBackwardPass_solves_endpointDepKKT
    (D : OCLinearizationData N nx nu nh nr)
    (P : StagewisePolicySchedule N nx nu nh)
    (PE : EndpointDepPolicySchedule N nx nu nh nr)
    (hpolE : ∀ k : Fin N,
      let Vxx' := (backwardValueSweep D P k.succ).1
      let Vxc' := backwardEndpointDepSweep D P PE k.succ
      IsEndpointDepPolicySolver
        (qUU (D.Luu k) (D.fu k) Vxx')
        (qUX (D.Lux k) (D.fx k) (D.fu k) Vxx')
        (qUC (D.fu k) Vxc')
        (D.hx k) (D.hu k)
        (PE.piCheckC k) (P.PiHat k) (PE.dLambdaMap k)) :
    let dX := forwardEndpointDepRollout D P PE
    let dU : Fin N → Matrix nu nr ℝ := fun k ↦ -PE.piCheckC k - P.PiHat k * dX k.castSucc
    let dLambda : Fin N → Matrix nh nr ℝ := fun k ↦ PE.dLambdaMap k (dX k.castSucc)
    let dXi : Fin (N + 1) → Matrix nx nr ℝ :=
      fun t ↦ (backwardValueSweep D P t).1 * dX t + backwardEndpointDepSweep D P PE t
    IsEndpointDepOCKKT D dX dU dLambda dXi := by
  dsimp only
  set dX := forwardEndpointDepRollout D P PE
  set dU : Fin N → Matrix nu nr ℝ := fun k ↦ -PE.piCheckC k - P.PiHat k * dX k.castSucc
  set dLambda : Fin N → Matrix nh nr ℝ := fun k ↦ PE.dLambdaMap k (dX k.castSucc)
  set dXi : Fin (N + 1) → Matrix nx nr ℝ :=
    fun t ↦ (backwardValueSweep D P t).1 * dX t + backwardEndpointDepSweep D P PE t
  have hinit : dX 0 = 0 := forwardEndpointDepRollout_zero D P PE
  have hdyn : ∀ k : Fin N,
      D.fx k * dX k.castSucc + D.fu k * dU k - dX k.succ = 0 := by
    intro k
    have hroll : dX k.succ = D.fx k * dX k.castSucc + D.fu k * dU k :=
      forwardEndpointDepRollout_succ D P PE k
    rw [hroll, sub_self]
  have hfeas : ∀ k : Fin N,
      D.hx k * dX k.castSucc + D.hu k * dU k = 0 := by
    intro k
    have hp := (hpolE k (dX k.castSucc)).2
    change D.hu k * dU k = -(D.hx k * dX k.castSucc) at hp
    rw [hp]
    abel
  have hctrl : ∀ k : Fin N,
      D.Lux k * dX k.castSucc + D.Luu k * dU k +
        (D.hu k)ᵀ * dLambda k + (D.fu k)ᵀ * dXi k.succ = 0 := by
    intro k
    have hp := (hpolE k (dX k.castSucc)).1
    change qUU (D.Luu k) (D.fu k) (backwardValueSweep D P k.succ).1 * dU k +
        (D.hu k)ᵀ * dLambda k =
      -(qUC (D.fu k) (backwardEndpointDepSweep D P PE k.succ) +
        qUX (D.Lux k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1 * dX k.castSucc) at hp
    have hroll : dX k.succ = D.fx k * dX k.castSucc + D.fu k * dU k :=
      forwardEndpointDepRollout_succ D P PE k
    have hxi_expand :
        (D.fu k)ᵀ * dXi k.succ =
          ((D.fu k)ᵀ * (backwardValueSweep D P k.succ).1 * D.fx k) * dX k.castSucc +
            ((D.fu k)ᵀ * (backwardValueSweep D P k.succ).1 * D.fu k) * dU k +
            qUC (D.fu k) (backwardEndpointDepSweep D P PE k.succ) := by
      dsimp only [dXi, qUC]
      rw [hroll, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hxi_expand]
    have hregroup :
        D.Lux k * dX k.castSucc + D.Luu k * dU k + (D.hu k)ᵀ * dLambda k +
          (((D.fu k)ᵀ * (backwardValueSweep D P k.succ).1 * D.fx k) * dX k.castSucc +
            ((D.fu k)ᵀ * (backwardValueSweep D P k.succ).1 * D.fu k) * dU k +
            qUC (D.fu k) (backwardEndpointDepSweep D P PE k.succ)) =
          qUX (D.Lux k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1 * dX k.castSucc +
            (qUU (D.Luu k) (D.fu k) (backwardValueSweep D P k.succ).1 * dU k +
              (D.hu k)ᵀ * dLambda k) +
            qUC (D.fu k) (backwardEndpointDepSweep D P PE k.succ) := by
      simp only [qUX_def, qUU_def, Matrix.add_mul]
      abel
    rw [hregroup, hp]
    abel
  have hstate : ∀ k : Fin N,
      -dXi k.castSucc + D.Lxx k * dX k.castSucc + D.Lxu k * dU k +
        (D.hx k)ᵀ * dLambda k + (D.fx k)ᵀ * dXi k.succ = 0 := by
    intro k
    have hstepV := backwardValueSweep_step D P k
    have hstepE := backwardEndpointDepSweep_step D P PE k
    dsimp only at hstepV hstepE
    have hbridge :=
      vHatXX_mul_add_vCheckXC_eq
        (qXX (D.Lxx k) (D.fx k) (backwardValueSweep D P k.succ).1)
        (qXU (D.Lxu k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1)
        (qUX (D.Lux k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1)
        (qXC (D.fx k) (backwardEndpointDepSweep D P PE k.succ))
        (qUC (D.fu k) (backwardEndpointDepSweep D P PE k.succ))
        (D.hx k) (D.hu k) (hpolE k) (dX k.castSucc)
    dsimp only at hbridge
    have hxi_k :
        dXi k.castSucc =
          qXX (D.Lxx k) (D.fx k) (backwardValueSweep D P k.succ).1 * dX k.castSucc +
            qXU (D.Lxu k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1 * dU k +
            (D.hx k)ᵀ * dLambda k +
            qXC (D.fx k) (backwardEndpointDepSweep D P PE k.succ) := by
      dsimp only [dXi, dU, dLambda]
      rw [hstepV, hstepE]
      exact hbridge
    have hroll : dX k.succ = D.fx k * dX k.castSucc + D.fu k * dU k :=
      forwardEndpointDepRollout_succ D P PE k
    have hxi_succ :
        (D.fx k)ᵀ * dXi k.succ =
          ((D.fx k)ᵀ * (backwardValueSweep D P k.succ).1 * D.fx k) * dX k.castSucc +
            ((D.fx k)ᵀ * (backwardValueSweep D P k.succ).1 * D.fu k) * dU k +
            qXC (D.fx k) (backwardEndpointDepSweep D P PE k.succ) := by
      dsimp only [dXi, qXC]
      rw [hroll, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hxi_k, hxi_succ]
    simp only [qXX_def, qXU_def, Matrix.add_mul]
    abel
  have hterm : -dXi (Fin.last N) + D.lxxN * dX (Fin.last N) = D.rxNᵀ := by
    dsimp only [dXi]
    rw [backwardValueSweep_last, backwardEndpointDepSweep_last]
    abel
  exact ⟨hinit, hstate, hctrl, hfeas, hdyn, hterm⟩

end UpdateBackwardPass

section ComputeDirection

variable {N : ℕ} {nx nu nh nr nyc : Type*} [Fintype nx] [Fintype nu] [Fintype nh] [Fintype nr]

/-- General soundness of Algorithm 3 (`alg:computeDirection`, Section III-D): combining any
unconstrained KKT solution `ŵ` (`A ŵ = a`) and endpoint-dependent sensitivity `W̌` (`A W̌ = Bᵀ`)
with any endpoint multiplier `β⁺` satisfying `(r_{x_N} δX_{c_N}) β⁺ = r̄ + r_{x_N} δx̂_N` yields
an exact solution `(δx, δu, γ⁺, ξ⁺, β⁺)` to the full terminal-constrained KKT system. -/
theorem combinedDir_solves_terminalConstrainedKKT_of_endpointEq
    (D : OCLinearizationData N nx nu nh nr)
    {dxHat : Fin (N + 1) → nx → ℝ} {duHat : Fin N → nu → ℝ}
    {gammaHat : Fin N → nh → ℝ} {xiHat : Fin (N + 1) → nx → ℝ}
    (hhat : IsUnconstrainedOCKKT D dxHat duHat gammaHat xiHat)
    {dX : Fin (N + 1) → Matrix nx nr ℝ} {dU : Fin N → Matrix nu nr ℝ}
    {dLambda : Fin N → Matrix nh nr ℝ} {dXi : Fin (N + 1) → Matrix nx nr ℝ}
    (hcheck : IsEndpointDepOCKKT D dX dU dLambda dXi)
    (betaPlus : nr → ℝ)
    (hbeta : (D.rxN * dX (Fin.last N)) *ᵥ betaPlus = D.rBar + D.rxN *ᵥ dxHat (Fin.last N)) :
    IsTerminalConstrainedKKT D
      (combinedStateDir dxHat dX betaPlus)
      (combinedControlDir duHat dU betaPlus)
      (combinedStagewiseMultiplier gammaHat dLambda betaPlus)
      (combinedCostateDir xiHat dXi betaPlus)
      betaPlus := by
  rcases hhat with ⟨h0_hat, h1_hat, h2_hat, h3_hat, h4_hat, h5_hat⟩
  rcases hcheck with ⟨h0_chk, h1_chk, h2_chk, h3_chk, h4_chk, h5_chk⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [combinedStateDir, h0_hat, h0_chk]
  · intro k
    have ha := h1_hat k
    have hc := congr_arg (fun M : Matrix nx nr ℝ ↦ M *ᵥ betaPlus) (h1_chk k)
    simp only [combinedStateDir, combinedControlDir, combinedStagewiseMultiplier,
      combinedCostateDir, add_mulVec, mulVec_sub, neg_mulVec, mulVec_mulVec,
      zero_mulVec] at hc ⊢
    ext i
    have hai := congr_fun ha i
    have hci := congr_fun hc i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hai hci ⊢
    linarith
  · intro k
    have ha := h2_hat k
    have hc := congr_arg (fun M : Matrix nu nr ℝ ↦ M *ᵥ betaPlus) (h2_chk k)
    simp only [combinedStateDir, combinedControlDir, combinedStagewiseMultiplier,
      combinedCostateDir, add_mulVec, mulVec_sub, mulVec_mulVec, zero_mulVec] at hc ⊢
    ext i
    have hai := congr_fun ha i
    have hci := congr_fun hc i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hai hci ⊢
    linarith
  · intro k
    have ha := h3_hat k
    have hc := congr_arg (fun M : Matrix nh nr ℝ ↦ M *ᵥ betaPlus) (h3_chk k)
    simp only [combinedStateDir, combinedControlDir, add_mulVec, mulVec_sub, mulVec_mulVec,
      zero_mulVec] at hc ⊢
    ext i
    have hai := congr_fun ha i
    have hci := congr_fun hc i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hai hci ⊢
    linarith
  · intro k
    have ha := h4_hat k
    have hc := congr_arg (fun M : Matrix nx nr ℝ ↦ M *ᵥ betaPlus) (h4_chk k)
    simp only [combinedStateDir, combinedControlDir, add_mulVec, sub_mulVec, mulVec_sub,
      mulVec_mulVec, zero_mulVec] at hc ⊢
    ext i
    have hai := congr_fun ha i
    have hci := congr_fun hc i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hai hci ⊢
    linarith
  · have hc := congr_arg (fun M : Matrix nx nr ℝ ↦ M *ᵥ betaPlus) h5_chk
    simp only [combinedStateDir, combinedCostateDir, add_mulVec, mulVec_sub, neg_mulVec,
      mulVec_mulVec] at hc ⊢
    ext i
    have hai := congr_fun h5_hat i
    have hci := congr_fun hc i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hai hci ⊢
    linarith
  · simp only [combinedStateDir, mulVec_sub]
    ext i
    have hb : (D.rxN *ᵥ (dX (Fin.last N) *ᵥ betaPlus)) i =
        (D.rBar + D.rxN *ᵥ dxHat (Fin.last N)) i := by
      simpa [mulVec_mulVec] using congr_fun hbeta i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hb ⊢
    linarith

/-- Soundness of Algorithm 3 (`alg:computeDirection`, `eq:constraint-multiplier`) in the
full-rank endpoint case when `r_{x_N} δX_{c_N}` is invertible. -/
theorem algoComputeDirection_fullRank_solves_terminalConstrainedKKT [DecidableEq nr]
    (D : OCLinearizationData N nx nu nh nr)
    {dxHat : Fin (N + 1) → nx → ℝ} {duHat : Fin N → nu → ℝ}
    {gammaHat : Fin N → nh → ℝ} {xiHat : Fin (N + 1) → nx → ℝ}
    (hhat : IsUnconstrainedOCKKT D dxHat duHat gammaHat xiHat)
    {dX : Fin (N + 1) → Matrix nx nr ℝ} {dU : Fin N → Matrix nu nr ℝ}
    {dLambda : Fin N → Matrix nh nr ℝ} {dXi : Fin (N + 1) → Matrix nx nr ℝ}
    (hcheck : IsEndpointDepOCKKT D dX dU dLambda dXi)
    (hS : IsUnit (D.rxN * dX (Fin.last N))) :
    let betaPlus :=
      endpointMultiplierFullRank D.rxN D.rBar (dxHat (Fin.last N)) (dX (Fin.last N))
    IsTerminalConstrainedKKT D
      (combinedStateDir dxHat dX betaPlus)
      (combinedControlDir duHat dU betaPlus)
      (combinedStagewiseMultiplier gammaHat dLambda betaPlus)
      (combinedCostateDir xiHat dXi betaPlus)
      betaPlus := by
  dsimp only
  set betaPlus :=
    endpointMultiplierFullRank D.rxN D.rBar (dxHat (Fin.last N)) (dX (Fin.last N))
  have hbeta :
      (D.rxN * dX (Fin.last N)) *ᵥ betaPlus = D.rBar + D.rxN *ᵥ dxHat (Fin.last N) := by
    dsimp only [betaPlus, endpointMultiplierFullRank]
    rw [mulVec_mulVec, mul_inv_isUnit hS, one_mulVec]
  exact combinedDir_solves_terminalConstrainedKKT_of_endpointEq D hhat hcheck betaPlus hbeta

/-- Soundness of Algorithm 3 (`alg:computeDirection`, `eq:constraint-multiplier-rengespace`) in the
rank-deficient endpoint case when `Y_cᵀ r_{x_N} δX_{c_N} Y_c` is invertible and the endpoint
residual lies in the range of `(r_{x_N} δX_{c_N}) Y_c`. -/
theorem algoComputeDirection_rangeSpace_solves_terminalConstrainedKKT
    [Fintype nyc] [DecidableEq nyc]
    (D : OCLinearizationData N nx nu nh nr)
    {dxHat : Fin (N + 1) → nx → ℝ} {duHat : Fin N → nu → ℝ}
    {gammaHat : Fin N → nh → ℝ} {xiHat : Fin (N + 1) → nx → ℝ}
    (hhat : IsUnconstrainedOCKKT D dxHat duHat gammaHat xiHat)
    {dX : Fin (N + 1) → Matrix nx nr ℝ} {dU : Fin N → Matrix nu nr ℝ}
    {dLambda : Fin N → Matrix nh nr ℝ} {dXi : Fin (N + 1) → Matrix nx nr ℝ}
    (hcheck : IsEndpointDepOCKKT D dX dU dLambda dXi)
    (Yc : Matrix nr nyc ℝ)
    (hSred : IsUnit (Ycᵀ * (D.rxN * dX (Fin.last N)) * Yc))
    (hrange : ∃ v : nyc → ℝ,
      (D.rxN * dX (Fin.last N) * Yc) *ᵥ v = D.rBar + D.rxN *ᵥ dxHat (Fin.last N)) :
    let betaPlus :=
      endpointMultiplierRangeSpace Yc D.rxN D.rBar (dxHat (Fin.last N)) (dX (Fin.last N))
    IsTerminalConstrainedKKT D
      (combinedStateDir dxHat dX betaPlus)
      (combinedControlDir duHat dU betaPlus)
      (combinedStagewiseMultiplier gammaHat dLambda betaPlus)
      (combinedCostateDir xiHat dXi betaPlus)
      betaPlus := by
  dsimp only
  set betaPlus :=
    endpointMultiplierRangeSpace Yc D.rxN D.rBar (dxHat (Fin.last N)) (dX (Fin.last N))
  rcases hrange with ⟨v, hv⟩
  have hbeta :
      (D.rxN * dX (Fin.last N)) *ᵥ betaPlus = D.rBar + D.rxN *ᵥ dxHat (Fin.last N) := by
    dsimp only [betaPlus, endpointMultiplierRangeSpace]
    rw [← hv, mulVec_mulVec _ (D.rxN * dX (Fin.last N)) Yc,
      mulVec_mulVec v Ycᵀ (D.rxN * dX (Fin.last N) * Yc),
      ← Matrix.mul_assoc Ycᵀ (D.rxN * dX (Fin.last N)) Yc,
      mulVec_mulVec v (Ycᵀ * (D.rxN * dX (Fin.last N)) * Yc)⁻¹ _,
      inv_mul_isUnit hSred, one_mulVec]
  exact combinedDir_solves_terminalConstrainedKKT_of_endpointEq D hhat hcheck betaPlus hbeta

/-- Corrected total quadratic value-function identity (`eq:value-func-approx-total`): substituting
`δu = -(π̂ - π̌_c β⁺) - Π̂ δx` into the endpoint-shifted local Q-model with
`Q_x^{\mathrm{tot}} = Q_x - Q_{xc} β⁺` and `Q_u^{\mathrm{tot}} = Q_u - Q_{uc} β⁺` yields
`(ΔV_1 + 2 ΔV_2) / 2 + δxᵀ (V_{x_1} + V_{x_2}) + (1/2) δxᵀ V_{xx} δx`. -/
theorem deltaVTotalApprox_eq
    {Quu : Matrix nu nu ℝ} (hQuuSymm : Quuᵀ = Quu)
    (Qxx : Matrix nx nx ℝ) {Qxu : Matrix nx nu ℝ} {Qux : Matrix nu nx ℝ}
    (hQxu : Qxuᵀ = Qux) (Qx : nx → ℝ) (Qu : nu → ℝ)
    (Qxc : Matrix nx nr ℝ) (Quc : Matrix nu nr ℝ)
    (piHat : nu → ℝ) (piCheckC : Matrix nu nr ℝ) (PiHat : Matrix nu nx ℝ)
    (betaPlus : nr → ℝ) (dx : nx → ℝ) :
    let piTot := piHat - piCheckC *ᵥ betaPlus
    let QxTot := Qx - Qxc *ᵥ betaPlus
    let QuTot := Qu - Quc *ᵥ betaPlus
    let du := -piTot - PiHat *ᵥ dx
    (deltaVTotal1 Quu piHat piCheckC betaPlus +
        2 * deltaVTotal2 Qu Quc piHat piCheckC betaPlus) / 2 +
      dx ⬝ᵥ (vTotalX1 Quu Qxu piHat piCheckC PiHat betaPlus +
        vTotalX2 Qx Qu Qxc Quc PiHat betaPlus) +
      (1 / 2 : ℝ) * (dx ⬝ᵥ (vHatXX Qxx Qxu Qux Quu PiHat *ᵥ dx)) =
      (1 / 2 : ℝ) *
        (dx ⬝ᵥ (Qxx *ᵥ dx) + 2 * (dx ⬝ᵥ (Qxu *ᵥ du)) + du ⬝ᵥ (Quu *ᵥ du)) +
      dx ⬝ᵥ QxTot + du ⬝ᵥ QuTot := by
  dsimp only
  have hbase :=
    deltaVHatApprox_eq hQuuSymm Qxx hQxu (Qx - Qxc *ᵥ betaPlus) (Qu - Quc *ᵥ betaPlus)
      (piHat - piCheckC *ᵥ betaPlus) PiHat dx
  rw [deltaVHatApprox_def, deltaVHat1_def, deltaVHat2_def, vHatX_def, vHatX1_def, vHatX2_def]
    at hbase
  rw [← hbase]
  congr 1
  congr 1
  · congr 1
    dsimp only [deltaVTotal1, deltaVTotal2, deltaVCheck1, deltaVCheck2]
    rw [deltaVHat1_def, deltaVHat2_def]
    have hQuu_symm1 : (piCheckC *ᵥ betaPlus) ⬝ᵥ (Quu *ᵥ piHat) =
        betaPlus ⬝ᵥ (piCheckCᵀ *ᵥ (Quu *ᵥ piHat)) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have hQuu_symm2 : piHat ⬝ᵥ (Quu *ᵥ (piCheckC *ᵥ betaPlus)) =
        betaPlus ⬝ᵥ (piCheckCᵀ *ᵥ (Quu *ᵥ piHat)) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hQuuSymm, hQuu_symm1]
    have hQuu_quad : (piCheckC *ᵥ betaPlus) ⬝ᵥ (Quu *ᵥ (piCheckC *ᵥ betaPlus)) =
        betaPlus ⬝ᵥ ((piCheckCᵀ * Quu * piCheckC) *ᵥ betaPlus) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_comm]
    have hQu_lin1 : (piCheckC *ᵥ betaPlus) ⬝ᵥ Qu = betaPlus ⬝ᵥ (piCheckCᵀ *ᵥ Qu) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have hQu_lin2 : piHat ⬝ᵥ (Quc *ᵥ betaPlus) = betaPlus ⬝ᵥ (Qucᵀ *ᵥ piHat) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have hQu_quad : (piCheckC *ᵥ betaPlus) ⬝ᵥ (Quc *ᵥ betaPlus) =
        betaPlus ⬝ᵥ ((piCheckCᵀ * Quc) *ᵥ betaPlus) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec, dotProduct_comm]
    simp only [mulVec_sub, neg_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_add,
      dotProduct_neg, hQuu_symm1, hQuu_symm2, hQuu_quad, hQu_lin1, hQu_lin2, hQu_quad]
    ring
  · congr 1
    dsimp only [vTotalX1, vTotalX2, vCheckXC1, vCheckXC2]
    rw [vHatX1_def, vHatX2_def]
    simp only [sub_mulVec, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
    abel

/-- Counterexample demonstrating that the paper's quadratic-in-`β⁺` formula
`ΔV̂_1 + β⁺ᵀ ΔV̌_{c_1} β⁺` (`eq:value-func-cont-total`, `main.tex:626`) omits the linear
cross-term `-2 β⁺ᵀ π̌_cᵀ Q_{uu} π̂` when `π̂ = 1`, `π̌_c = 1`, `Q_{uu} = 1`, `β⁺ = 1`
(`0 ≠ 2`). -/
theorem paperTotalValueFormula_counterexample :
    let Quu : Matrix (Fin 1) (Fin 1) ℝ := 1
    let piHat : Fin 1 → ℝ := fun _ ↦ 1
    let piCheckC : Matrix (Fin 1) (Fin 1) ℝ := 1
    let betaPlus : Fin 1 → ℝ := fun _ ↦ 1
    deltaVTotal1 Quu piHat piCheckC betaPlus ≠
      deltaVHat1 Quu piHat + betaPlus ⬝ᵥ (deltaVCheck1 Quu piCheckC *ᵥ betaPlus) := by
  intro Quu piHat piCheckC betaPlus
  have h1 : deltaVTotal1 Quu piHat piCheckC betaPlus = 0 := by
    simp [Quu, piHat, piCheckC, betaPlus, deltaVTotal1, deltaVHat1_def, deltaVCheck1, dotProduct]
    norm_num
  have h2 :
      deltaVHat1 Quu piHat + betaPlus ⬝ᵥ (deltaVCheck1 Quu piCheckC *ᵥ betaPlus) = 2 := by
    simp [Quu, piHat, piCheckC, betaPlus, deltaVHat1_def, deltaVCheck1, dotProduct]
    norm_num
  rw [h1, h2]
  norm_num

end ComputeDirection

section ConcreteWitness

/-- Non-degenerate horizon-2 (`N = 2`), 2-state (`nx = 2`), 1-control (`nu = 1`),
endpoint-constrained (`nr = 1`) discrete-time double-integrator optimal control problem
instantiating `OCLinearizationData` and Algorithm 3 (`alg:computeDirection`). -/
def exampleOCDataN2 : OCLinearizationData 2 (Fin 2) (Fin 1) (Fin 0) (Fin 1) where
  Lxx := fun _ ↦ 1
  Lxu := fun _ ↦ 0
  Lux := fun _ ↦ 0
  Luu := fun _ ↦ 1
  lx := fun _ _ ↦ 0
  lu := fun _ _ ↦ 0
  fx := fun _ ↦ !![1, 1; 0, 1]
  fu := fun _ ↦ !![0; 1]
  fBar0 := ![1, 0]
  fBar := fun _ _ ↦ 0
  hx := fun _ ↦ 0
  hu := fun _ ↦ 0
  hBar := fun _ _ ↦ 0
  lxxN := 1
  lxN := fun _ ↦ 0
  rxN := !![1, 0]
  rBar := ![1]

/-- Stagewise forward-DDP policy schedule for `exampleOCDataN2`. -/
noncomputable def examplePolicyScheduleN2 :
    StagewisePolicySchedule 2 (Fin 2) (Fin 1) (Fin 0) where
  piHat := fun k ↦
    let V := (backwardValueSweepAux exampleOCDataN2
      { piHat := fun _ _ ↦ 0, PiHat := fun _ ↦ 0, gammaMap := fun _ _ _ ↦ 0 }
      (2 - (k.1 + 1)) (by omega)).1
    forwardPiHat (qUU (exampleOCDataN2.Luu k) (exampleOCDataN2.fu k) V)
      (qU (exampleOCDataN2.lu k) (exampleOCDataN2.fu k) V 0 0)
  PiHat := fun k ↦
    let V := (backwardValueSweepAux exampleOCDataN2
      { piHat := fun _ _ ↦ 0, PiHat := fun _ ↦ 0, gammaMap := fun _ _ _ ↦ 0 }
      (2 - (k.1 + 1)) (by omega)).1
    forwardGain (qUU (exampleOCDataN2.Luu k) (exampleOCDataN2.fu k) V)
      (qUX (exampleOCDataN2.Lux k) (exampleOCDataN2.fx k) (exampleOCDataN2.fu k) V)
  gammaMap := fun _ _ ↦ 0

/-- Joint non-vacuity witness: on `exampleOCDataN2` (a 2-step discrete double integrator starting
from `δx_0 = [1, 0]ᵀ` with terminal position target `δx_{2,0} = -1` and unit quadratic cost),
`r_{x_2} δX_{c_2}` is invertible and Algorithm 3 (`alg:computeDirection`) produces an exact
solution to `IsTerminalConstrainedKKT`. -/
theorem exampleOCDataN2_solves_terminalConstrainedKKT :
    ∃ (dx : Fin 3 → Fin 2 → ℝ) (du : Fin 2 → Fin 1 → ℝ)
      (gammaPlus : Fin 2 → Fin 0 → ℝ) (xiPlus : Fin 3 → Fin 2 → ℝ)
      (betaPlus : Fin 1 → ℝ),
      IsTerminalConstrainedKKT exampleOCDataN2 dx du gammaPlus xiPlus betaPlus := by
  let P : StagewisePolicySchedule 2 (Fin 2) (Fin 1) (Fin 0) :=
    { piHat := fun _ ↦ ![0]
      PiHat := fun k ↦
        if k = 0 then !![2 / 7, 1] else !![0, 1 / 2]
      gammaMap := fun _ _ ↦ 0 }
  let PE : EndpointDepPolicySchedule 2 (Fin 2) (Fin 1) (Fin 0) (Fin 1) :=
    { piCheckC := fun k ↦
        if k = 0 then !![-2 / 7] else !![0]
      dLambdaMap := fun _ _ ↦ 0 }
  have hhat : IsUnconstrainedOCKKT exampleOCDataN2
      (forwardUnconstrainedRollout exampleOCDataN2 P)
      (fun k ↦ -P.piHat k - P.PiHat k *ᵥ forwardUnconstrainedRollout exampleOCDataN2 P k.castSucc)
      (fun k ↦ P.gammaMap k (forwardUnconstrainedRollout exampleOCDataN2 P k.castSucc))
      (fun t ↦ (backwardValueSweep exampleOCDataN2 P t).1 *ᵥ
        forwardUnconstrainedRollout exampleOCDataN2 P t +
        (backwardValueSweep exampleOCDataN2 P t).2) := by
    refine algoBackwardPass_solves_unconstrainedKKT exampleOCDataN2 P ?_
    intro k
    fin_cases k
    · dsimp only
      rw [show (⟨0, by decide⟩ : Fin 2).succ = (⟨1, by decide⟩ : Fin 2).castSucc from rfl,
        backwardValueSweep_step,
        show (⟨1, by decide⟩ : Fin 2).succ = Fin.last 2 from rfl,
        backwardValueSweep_last]
      intro dx
      dsimp only
      refine ⟨?_, ?_⟩
      · ext i; fin_cases i
        simp [exampleOCDataN2, P, vHatXX_def, vHatX_def, vHatX1_def, vHatX2_def, qXX_def,
          qXU_def, qUX_def, qUU_def, qX_def, qU_def, vHatXPlus_def, Matrix.mul_apply, mulVec,
          dotProduct, Fin.sum_univ_two]
        ring
      · ext i; fin_cases i
    · dsimp only
      rw [show (⟨1, by decide⟩ : Fin 2).succ = Fin.last 2 from rfl, backwardValueSweep_last]
      intro dx
      dsimp only
      refine ⟨?_, ?_⟩
      · ext i; fin_cases i
        simp [exampleOCDataN2, P, qUU_def, qUX_def, qU_def, vHatXPlus_def, Matrix.mul_apply,
          mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · ext i; fin_cases i
  have hcheck : IsEndpointDepOCKKT exampleOCDataN2
      (forwardEndpointDepRollout exampleOCDataN2 P PE)
      (fun k ↦
        -PE.piCheckC k - P.PiHat k * forwardEndpointDepRollout exampleOCDataN2 P PE k.castSucc)
      (fun k ↦ PE.dLambdaMap k (forwardEndpointDepRollout exampleOCDataN2 P PE k.castSucc))
      (fun t ↦ (backwardValueSweep exampleOCDataN2 P t).1 *
          forwardEndpointDepRollout exampleOCDataN2 P PE t +
        backwardEndpointDepSweep exampleOCDataN2 P PE t) := by
    refine algoUpdateBackwardPass_solves_endpointDepKKT exampleOCDataN2 P PE ?_
    intro k
    fin_cases k
    · dsimp only
      rw [show (⟨0, by decide⟩ : Fin 2).succ = (⟨1, by decide⟩ : Fin 2).castSucc from rfl,
        backwardValueSweep_step, backwardEndpointDepSweep_step,
        show (⟨1, by decide⟩ : Fin 2).succ = Fin.last 2 from rfl,
        backwardValueSweep_last, backwardEndpointDepSweep_last]
      intro dXc
      dsimp only
      refine ⟨?_, ?_⟩
      · ext i c; fin_cases i; fin_cases c
        simp [exampleOCDataN2, P, PE, vHatXX_def, vCheckXC, vCheckXC1, vCheckXC2, qXX_def,
          qXU_def, qUX_def, qUU_def, qXC, qUC, Matrix.mul_apply, Matrix.vecHead, vecMul,
          dotProduct, Fin.sum_univ_two]
        ring
      · ext i c; fin_cases i
    · dsimp only
      rw [show (⟨1, by decide⟩ : Fin 2).succ = Fin.last 2 from rfl, backwardValueSweep_last,
        backwardEndpointDepSweep_last]
      intro dXc
      dsimp only
      refine ⟨?_, ?_⟩
      · ext i c; fin_cases i; fin_cases c
        simp [exampleOCDataN2, P, PE, qUU_def, qUX_def, qUC, Matrix.mul_apply, Matrix.vecHead,
          vecMul, dotProduct, Fin.sum_univ_two]
        ring
      · ext i c; fin_cases i
  have hS : IsUnit
      (exampleOCDataN2.rxN * forwardEndpointDepRollout exampleOCDataN2 P PE (Fin.last 2)) := by
    have hmat :
        exampleOCDataN2.rxN * forwardEndpointDepRollout exampleOCDataN2 P PE (Fin.last 2) =
          !![2 / 7] := by
      rw [show Fin.last 2 = (1 : Fin 2).succ from rfl, forwardEndpointDepRollout_succ,
        show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, forwardEndpointDepRollout_succ,
        show (0 : Fin 2).castSucc = 0 from rfl, forwardEndpointDepRollout_zero]
      ext i c; fin_cases i; fin_cases c
      simp [exampleOCDataN2, P, PE, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hmat, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
    norm_num
  have hmain :=
    algoComputeDirection_fullRank_solves_terminalConstrainedKKT exampleOCDataN2 hhat hcheck hS
  exact ⟨_, _, _, _, _, hmain⟩

end ConcreteWitness

end

end Papers.arxiv_2503_03897
