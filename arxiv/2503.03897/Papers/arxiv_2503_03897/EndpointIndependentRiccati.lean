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

public import Papers.arxiv_2503_03897.OptimalControlKKT

/-!
# Endpoint-Independent Backward Riccati Recursion and Forward Rollout

Formalizes Section III-B and Algorithm 1 (`algo:backwarpass`) of Parilli, Martinez, and Mastalli
(`arXiv:2503.03897v1`): stagewise Riccati condensation, Q-function definitions, local feedback and
feed-forward policies across forward dynamics, inverse dynamics Schur-complement, and inverse
dynamics nullspace factorizations, quadratic value-function updates, and the linear forward
rollout solving the unconstrained optimal control KKT system `A ŵ = a`.

## Main declarations

- `Papers.arxiv_2503_03897.qXX`, `Papers.arxiv_2503_03897.qXU`,
  `Papers.arxiv_2503_03897.qUX`, `Papers.arxiv_2503_03897.qUU`,
  `Papers.arxiv_2503_03897.qX`, `Papers.arxiv_2503_03897.qU`: stagewise Q-function blocks.
- `Papers.arxiv_2503_03897.IsStagewisePolicySolver`: exact resolution predicate for the
  condensed stagewise policy KKT system.
- `Papers.arxiv_2503_03897.forwardPolicy_isStagewisePolicySolver`,
  `Papers.arxiv_2503_03897.invSchurPolicy_isStagewisePolicySolver`,
  `Papers.arxiv_2503_03897.invNullPolicy_isStagewisePolicySolver`: exactness of forward DDP,
  inverse-dynamics Schur-complement, and inverse-dynamics nullspace policies.
- `Papers.arxiv_2503_03897.algoBackwardPass_solves_unconstrainedKKT`: soundness of Algorithm 1
  (`algo:backwarpass`) for solving the unconstrained optimal control KKT system `A ŵ = a`.

## Source correspondence

- `main.tex` (`sec:unconstrained_search_dir`, `eq:Riccati`,
  `eq:qual-system`, `eq:qual-funcs-def`, `eq:unconstrained-policy`, `eq:control-policy`,
  `eq:value-func-approx-unconstrained`, `eq:value-func-cont-unconstrained`, `eq:ddp-policy`,
  `eq:schur-detailed-policy`, `eq:nullspace-detailed-policy`,
  `eq:unconstrained_linear_rollout`, `algo:backwarpass`).
-/

namespace Papers.arxiv_2503_03897

open Matrix

@[expose] public section

section Definitions

variable {nx nu nh nz ny : Type*} [Fintype nx] [Fintype nu] [Fintype nh]

/-- Infeasibility-shifted next-stage value gradient `V̂_x⁺ = V̂_x' + V_{xx}' f̄`. -/
def vHatXPlus (Vxx' : Matrix nx nx ℝ) (vx' fBar : nx → ℝ) : nx → ℝ :=
  vx' + Vxx' *ᵥ fBar

/-- Stagewise state-state Q-matrix `Q_{xx} = ℒ_{xx} + f_xᵀ V_{xx}' f_x`. -/
def qXX (Lxx : Matrix nx nx ℝ) (fx : Matrix nx nx ℝ) (Vxx' : Matrix nx nx ℝ) :
    Matrix nx nx ℝ :=
  Lxx + fxᵀ * Vxx' * fx

/-- Stagewise state-control Q-matrix `Q_{xu} = ℒ_{xu} + f_xᵀ V_{xx}' f_u`. -/
def qXU (Lxu : Matrix nx nu ℝ) (fx : Matrix nx nx ℝ) (fu : Matrix nx nu ℝ)
    (Vxx' : Matrix nx nx ℝ) : Matrix nx nu ℝ :=
  Lxu + fxᵀ * Vxx' * fu

/-- Stagewise control-state Q-matrix `Q_{ux} = ℒ_{ux} + f_uᵀ V_{xx}' f_x`. -/
def qUX (Lux : Matrix nu nx ℝ) (fx : Matrix nx nx ℝ) (fu : Matrix nx nu ℝ)
    (Vxx' : Matrix nx nx ℝ) : Matrix nu nx ℝ :=
  Lux + fuᵀ * Vxx' * fx

/-- Stagewise control-control Q-matrix `Q_{uu} = ℒ_{uu} + f_uᵀ V_{xx}' f_u`. -/
def qUU (Luu : Matrix nu nu ℝ) (fu : Matrix nx nu ℝ) (Vxx' : Matrix nx nx ℝ) :
    Matrix nu nu ℝ :=
  Luu + fuᵀ * Vxx' * fu

/-- Stagewise state Q-gradient `Q_x = ℓ_x + f_xᵀ V̂_x⁺`. -/
def qX (lx : nx → ℝ) (fx : Matrix nx nx ℝ) (Vxx' : Matrix nx nx ℝ) (vx' fBar : nx → ℝ) :
    nx → ℝ :=
  lx + fxᵀ *ᵥ vHatXPlus Vxx' vx' fBar

/-- Stagewise control Q-gradient `Q_u = ℓ_u + f_uᵀ V̂_x⁺`. -/
def qU (lu : nu → ℝ) (fu : Matrix nx nu ℝ) (Vxx' : Matrix nx nx ℝ) (vx' fBar : nx → ℝ) :
    nu → ℝ :=
  lu + fuᵀ *ᵥ vHatXPlus Vxx' vx' fBar

/-- Exact stagewise policy solver specification (`eq:unconstrained-policy`, `eq:control-policy`):
for every state increment `δx`, `δu = -π̂ - Π̂ δx` and `γ⁺(δx)` satisfy the condensed KKT system. -/
def IsStagewisePolicySolver
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ) (Qu : nu → ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) (hBar : nh → ℝ)
    (piHat : nu → ℝ) (PiHat : Matrix nu nx ℝ)
    (gammaMap : (nx → ℝ) → nh → ℝ) : Prop :=
  ∀ dx : nx → ℝ,
    let du := -piHat - PiHat *ᵥ dx
    Quu *ᵥ du + huᵀ *ᵥ gammaMap dx = -(Qu + Qux *ᵥ dx) ∧
    hu *ᵥ du = -(hBar + hx *ᵥ dx)

/-- Forward-dynamics feed-forward policy `π̂_u = Q_{uu}⁻¹ Q_u` (`eq:ddp-policy`). -/
noncomputable def forwardPiHat [DecidableEq nu] (Quu : Matrix nu nu ℝ) (Qu : nu → ℝ) : nu → ℝ :=
  Quu⁻¹ *ᵥ Qu

/-- Forward-dynamics feedback gain `Π_u = Q_{uu}⁻¹ Q_{ux}` (`eq:ddp-policy`). -/
noncomputable def forwardGain [DecidableEq nu] (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ) :
    Matrix nu nx ℝ :=
  Quu⁻¹ * Qux

/-- Inverse-dynamics Schur-complement auxiliary matrix `Ψ_s = Q_{uu}⁻¹ h_uᵀ`. -/
noncomputable def schurAuxMat [DecidableEq nu] (Quu : Matrix nu nu ℝ) (hu : Matrix nh nu ℝ) :
    Matrix nu nh ℝ :=
  Quu⁻¹ * huᵀ

/-- Inverse-dynamics Schur-complement reduced Hessian `Q̃_{uu} = (h_u Q_{uu}⁻¹ h_uᵀ)⁻¹`. -/
noncomputable def schurReducedQuu [DecidableEq nu] [DecidableEq nh]
    (Quu : Matrix nu nu ℝ) (hu : Matrix nh nu ℝ) : Matrix nh nh ℝ :=
  (schurComplement1 Quu hu)⁻¹

/-- Inverse-dynamics Schur-complement feed-forward policy `π̂_s` (`eq:schur-detailed-policy`). -/
noncomputable def invSchurPiHat [DecidableEq nu] [DecidableEq nh]
    (Quu : Matrix nu nu ℝ) (Qu : nu → ℝ) (hu : Matrix nh nu ℝ) (hBar : nh → ℝ) : nu → ℝ :=
  let pi := forwardPiHat Quu Qu
  let piS := hBar - hu *ᵥ pi
  pi + schurAuxMat Quu hu *ᵥ (schurReducedQuu Quu hu *ᵥ piS)

/-- Inverse-dynamics Schur-complement feedback gain `Π̂_s` (`eq:schur-detailed-policy`). -/
noncomputable def invSchurGain [DecidableEq nu] [DecidableEq nh]
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) : Matrix nu nx ℝ :=
  let Pi := forwardGain Quu Qux
  let PiS := hx - hu * Pi
  Pi + schurAuxMat Quu hu * schurReducedQuu Quu hu * PiS

/-- Inverse-dynamics Schur-complement stagewise multiplier `γ̂⁺(δx)`. -/
noncomputable def invSchurGamma [DecidableEq nu] [DecidableEq nh]
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ) (Qu : nu → ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) (hBar : nh → ℝ)
    (dx : nx → ℝ) : nh → ℝ :=
  let pi := forwardPiHat Quu Qu
  let Pi := forwardGain Quu Qux
  let piS := hBar - hu *ᵥ pi
  let PiS := hx - hu * Pi
  schurReducedQuu Quu hu *ᵥ (piS + PiS *ᵥ dx)

/-- Nullspace-projected control Hessian `Q_{zz} = Zᵀ Q_{uu} Z`. -/
def nullspaceQzz (Z : Matrix nu nz ℝ) (Quu : Matrix nu nu ℝ) : Matrix nz nz ℝ :=
  Zᵀ * Quu * Z

/-- Nullspace projection operator
`Q̃_{zz} = I - Z Q_{zz}⁻¹ Zᵀ Q_{uu}` (`eq:nullspace-detailed-policy`). -/
noncomputable def nullspaceProjMat [Fintype nz] [DecidableEq nu] [DecidableEq nz]
    (Z : Matrix nu nz ℝ) (Quu : Matrix nu nu ℝ) : Matrix nu nu ℝ :=
  1 - Z * (nullspaceQzz Z Quu)⁻¹ * Zᵀ * Quu

/-- Range-space right-inverse `Ψ_n = Y (h_u Y)⁻¹` (`eq:nullspace-detailed-policy`). -/
noncomputable def nullspaceRangeRightInv [DecidableEq nh]
    (Y : Matrix nu nh ℝ) (hu : Matrix nh nu ℝ) : Matrix nu nh ℝ :=
  Y * (hu * Y)⁻¹

/-- Inverse-dynamics nullspace feed-forward policy `π̂_n` (`eq:nullspace-detailed-policy`). -/
noncomputable def invNullPiHat [Fintype nz] [DecidableEq nu] [DecidableEq nz] [DecidableEq nh]
    (Z : Matrix nu nz ℝ) (Y : Matrix nu nh ℝ)
    (Quu : Matrix nu nu ℝ) (Qu : nu → ℝ) (hu : Matrix nh nu ℝ) (hBar : nh → ℝ) : nu → ℝ :=
  let pin := (nullspaceQzz Z Quu)⁻¹ *ᵥ (Zᵀ *ᵥ Qu)
  Z *ᵥ pin + (nullspaceProjMat Z Quu * nullspaceRangeRightInv Y hu) *ᵥ hBar

/-- Inverse-dynamics nullspace feedback gain `Π̂_n` (`eq:nullspace-detailed-policy`). -/
noncomputable def invNullGain [Fintype nz] [DecidableEq nu] [DecidableEq nz] [DecidableEq nh]
    (Z : Matrix nu nz ℝ) (Y : Matrix nu nh ℝ)
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) : Matrix nu nx ℝ :=
  let Pin := (nullspaceQzz Z Quu)⁻¹ * (Zᵀ * Qux)
  Z * Pin + nullspaceProjMat Z Quu * nullspaceRangeRightInv Y hu * hx

/-- Inverse-dynamics nullspace stagewise multiplier `γ̂⁺(δx)`. -/
noncomputable def invNullGamma [Fintype nz] [DecidableEq nu] [DecidableEq nz] [DecidableEq nh]
    (Z : Matrix nu nz ℝ) (Y : Matrix nu nh ℝ)
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ) (Qu : nu → ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) (hBar : nh → ℝ)
    (dx : nx → ℝ) : nh → ℝ :=
  -(((hu * Y)⁻¹)ᵀ *ᵥ
    (Yᵀ *ᵥ
      (Quu *ᵥ (-invNullPiHat Z Y Quu Qu hu hBar - invNullGain Z Y Quu Qux hx hu *ᵥ dx) +
        Qu + Qux *ᵥ dx)))

/-- Value-function constant term `ΔV̂_1 = π̂ᵀ Q_{uu} π̂` (`eq:value-func-cont-unconstrained`). -/
def deltaVHat1 (Quu : Matrix nu nu ℝ) (piHat : nu → ℝ) : ℝ :=
  piHat ⬝ᵥ (Quu *ᵥ piHat)

/-- Value-function constant term `ΔV̂_2 = -π̂ᵀ Q_u` (`eq:value-func-cont-unconstrained`). -/
def deltaVHat2 (Qu : nu → ℝ) (piHat : nu → ℝ) : ℝ :=
  -(piHat ⬝ᵥ Qu)

/-- Value-function gradient part `V̂_{x_1} = Π̂ᵀ Q_{uu} π̂ - Q_{xu} π̂`. -/
def vHatX1 (Quu : Matrix nu nu ℝ) (Qxu : Matrix nx nu ℝ)
    (piHat : nu → ℝ) (PiHat : Matrix nu nx ℝ) : nx → ℝ :=
  PiHatᵀ *ᵥ (Quu *ᵥ piHat) - Qxu *ᵥ piHat

/-- Value-function gradient part `V̂_{x_2} = Q_x - Π̂ᵀ Q_u`. -/
def vHatX2 (Qx : nx → ℝ) (Qu : nu → ℝ) (PiHat : Matrix nu nx ℝ) : nx → ℝ :=
  Qx - PiHatᵀ *ᵥ Qu

/-- Updated value-function gradient `V̂_x = V̂_{x_1} + V̂_{x_2}`. -/
def vHatX (Quu : Matrix nu nu ℝ) (Qxu : Matrix nx nu ℝ) (Qx : nx → ℝ) (Qu : nu → ℝ)
    (piHat : nu → ℝ) (PiHat : Matrix nu nx ℝ) : nx → ℝ :=
  vHatX1 Quu Qxu piHat PiHat + vHatX2 Qx Qu PiHat

/-- Updated value-function curvature `V_{xx} = Q_{xx} - Q_{xu} Π̂ - Π̂ᵀ Q_{ux} + Π̂ᵀ Q_{uu} Π̂`
(`eq:value-func-cont-unconstrained`). -/
def vHatXX (Qxx : Matrix nx nx ℝ) (Qxu : Matrix nx nu ℝ) (Qux : Matrix nu nx ℝ)
    (Quu : Matrix nu nu ℝ) (PiHat : Matrix nu nx ℝ) : Matrix nx nx ℝ :=
  Qxx - Qxu * PiHat - PiHatᵀ * Qux + PiHatᵀ * Quu * PiHat

/-- Local quadratic value-function approximation `δV̂(δx)`
(`eq:value-func-approx-unconstrained`). -/
noncomputable def deltaVHatApprox (Quu : Matrix nu nu ℝ) (Qxx : Matrix nx nx ℝ)
    (Qxu : Matrix nx nu ℝ) (Qux : Matrix nu nx ℝ) (Qx : nx → ℝ) (Qu : nu → ℝ)
    (piHat : nu → ℝ) (PiHat : Matrix nu nx ℝ) (dx : nx → ℝ) : ℝ :=
  (deltaVHat1 Quu piHat + 2 * deltaVHat2 Qu piHat) / 2 +
    dx ⬝ᵥ vHatX Quu Qxu Qx Qu piHat PiHat +
    (1 / 2 : ℝ) * (dx ⬝ᵥ (vHatXX Qxx Qxu Qux Quu PiHat *ᵥ dx))

/-- Stagewise policy assignment for Algorithm 1 across horizon `N`. -/
structure StagewisePolicySchedule (N : ℕ) (nx nu nh : Type*) where
  /-- Feed-forward control term `π̂_k`. -/
  piHat : Fin N → nu → ℝ
  /-- Feedback gain matrix `Π̂_k`. -/
  PiHat : Fin N → Matrix nu nx ℝ
  /-- Stagewise equality multiplier map `γ̂⁺_k(δx_k)`. -/
  gammaMap : Fin N → (nx → ℝ) → nh → ℝ

omit [Fintype nh] in
/-- Auxiliary backward recursion computing `(V_{xx, N - m}, V̂_{x, N - m})` by induction on `m`. -/
def backwardValueSweepAux {N : ℕ} {nr : Type*}
    (D : OCLinearizationData N nx nu nh nr) (P : StagewisePolicySchedule N nx nu nh) :
    (m : ℕ) → m ≤ N → Matrix nx nx ℝ × (nx → ℝ)
  | 0, _ => (D.lxxN, D.lxN)
  | m + 1, hm =>
    let k := N - (m + 1)
    have hlt : k < N := by omega
    let idx : Fin N := ⟨k, hlt⟩
    let next := backwardValueSweepAux D P m (Nat.le_of_succ_le hm)
    let Qxx := qXX (D.Lxx idx) (D.fx idx) next.1
    let Qxu := qXU (D.Lxu idx) (D.fx idx) (D.fu idx) next.1
    let Qux := qUX (D.Lux idx) (D.fx idx) (D.fu idx) next.1
    let Quu := qUU (D.Luu idx) (D.fu idx) next.1
    let Qx := qX (D.lx idx) (D.fx idx) next.1 next.2 (D.fBar idx)
    let Qu := qU (D.lu idx) (D.fu idx) next.1 next.2 (D.fBar idx)
    (vHatXX Qxx Qxu Qux Quu (P.PiHat idx),
     vHatX Quu Qxu Qx Qu (P.piHat idx) (P.PiHat idx))

omit [Fintype nh] in
/-- Backward Riccati value-function sweep (`algo:backwarpass`, lines 1–5): returns
`(V_{xx, k}, V̂_{x, k})` for `k = 0, ..., N` starting from `(ℓ_{x_N x_N}, ℓ_{x_N})`. -/
def backwardValueSweep {N : ℕ} {nr : Type*}
    (D : OCLinearizationData N nx nu nh nr) (P : StagewisePolicySchedule N nx nu nh)
    (t : Fin (N + 1)) : Matrix nx nx ℝ × (nx → ℝ) :=
  backwardValueSweepAux D P (N - t.1) (Nat.sub_le N t.1)

omit [Fintype nh] in
/-- Auxiliary `ℕ`-indexed rollout computing `δx̂_m` for `m < N + 1`. -/
def forwardUnconstrainedRolloutAux {N : ℕ} {nr : Type*}
    (D : OCLinearizationData N nx nu nh nr) (P : StagewisePolicySchedule N nx nu nh) :
    ∀ m : ℕ, m < N + 1 → nx → ℝ
  | 0, _ => D.fBar0
  | k + 1, hk =>
    let idx : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    let dxk := forwardUnconstrainedRolloutAux D P k (Nat.lt_of_succ_lt hk)
    let duk := -P.piHat idx - P.PiHat idx *ᵥ dxk
    D.fx idx *ᵥ dxk + D.fu idx *ᵥ duk + D.fBar idx

omit [Fintype nh] in
/-- Linear forward rollout (`eq:unconstrained_linear_rollout`) computing `δx̂_k` for
`k = 0, ..., N`. -/
def forwardUnconstrainedRollout {N : ℕ} {nr : Type*}
    (D : OCLinearizationData N nx nu nh nr) (P : StagewisePolicySchedule N nx nu nh)
    (t : Fin (N + 1)) : nx → ℝ :=
  forwardUnconstrainedRolloutAux D P t.1 t.2

omit [Fintype nh] in
@[simp]
theorem forwardUnconstrainedRollout_zero {N : ℕ} {nr : Type*}
    (D : OCLinearizationData N nx nu nh nr) (P : StagewisePolicySchedule N nx nu nh) :
    forwardUnconstrainedRollout D P 0 = D.fBar0 :=
  rfl

omit [Fintype nh] in
theorem forwardUnconstrainedRollout_succ {N : ℕ} {nr : Type*}
    (D : OCLinearizationData N nx nu nh nr) (P : StagewisePolicySchedule N nx nu nh)
    (k : Fin N) :
    forwardUnconstrainedRollout D P k.succ =
      D.fx k *ᵥ forwardUnconstrainedRollout D P k.castSucc +
        D.fu k *ᵥ (-P.piHat k - P.PiHat k *ᵥ forwardUnconstrainedRollout D P k.castSucc) +
        D.fBar k :=
  rfl

end Definitions

end

public section

section DefLemmas

variable {nx nu nh nz : Type*}

/-- Definitional unfolding of `vHatXPlus`. -/
theorem vHatXPlus_def [Fintype nx] (Vxx' : Matrix nx nx ℝ) (vx' fBar : nx → ℝ) :
    vHatXPlus Vxx' vx' fBar = vx' + Vxx' *ᵥ fBar :=
  rfl

/-- Definitional unfolding of `qXX`. -/
theorem qXX_def [Fintype nx] (Lxx : Matrix nx nx ℝ) (fx : Matrix nx nx ℝ) (Vxx' : Matrix nx nx ℝ) :
    qXX Lxx fx Vxx' = Lxx + fxᵀ * Vxx' * fx :=
  rfl

/-- Definitional unfolding of `qXU`. -/
theorem qXU_def [Fintype nx] (Lxu : Matrix nx nu ℝ) (fx : Matrix nx nx ℝ) (fu : Matrix nx nu ℝ)
    (Vxx' : Matrix nx nx ℝ) :
    qXU Lxu fx fu Vxx' = Lxu + fxᵀ * Vxx' * fu :=
  rfl

/-- Definitional unfolding of `qUX`. -/
theorem qUX_def [Fintype nx] (Lux : Matrix nu nx ℝ) (fx : Matrix nx nx ℝ) (fu : Matrix nx nu ℝ)
    (Vxx' : Matrix nx nx ℝ) :
    qUX Lux fx fu Vxx' = Lux + fuᵀ * Vxx' * fx :=
  rfl

/-- Definitional unfolding of `qUU`. -/
theorem qUU_def [Fintype nx] (Luu : Matrix nu nu ℝ) (fu : Matrix nx nu ℝ) (Vxx' : Matrix nx nx ℝ) :
    qUU Luu fu Vxx' = Luu + fuᵀ * Vxx' * fu :=
  rfl

/-- Definitional unfolding of `qX`. -/
theorem qX_def [Fintype nx] (lx : nx → ℝ) (fx : Matrix nx nx ℝ) (Vxx' : Matrix nx nx ℝ)
    (vx' fBar : nx → ℝ) :
    qX lx fx Vxx' vx' fBar = lx + fxᵀ *ᵥ vHatXPlus Vxx' vx' fBar :=
  rfl

/-- Definitional unfolding of `qU`. -/
theorem qU_def [Fintype nx] (lu : nu → ℝ) (fu : Matrix nx nu ℝ) (Vxx' : Matrix nx nx ℝ)
    (vx' fBar : nx → ℝ) :
    qU lu fu Vxx' vx' fBar = lu + fuᵀ *ᵥ vHatXPlus Vxx' vx' fBar :=
  rfl

/-- Definitional unfolding of `forwardPiHat`. -/
theorem forwardPiHat_def [Fintype nu] [DecidableEq nu] (Quu : Matrix nu nu ℝ) (Qu : nu → ℝ) :
    forwardPiHat Quu Qu = Quu⁻¹ *ᵥ Qu :=
  rfl

/-- Definitional unfolding of `forwardGain`. -/
theorem forwardGain_def [Fintype nu] [DecidableEq nu]
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ) :
    forwardGain Quu Qux = Quu⁻¹ * Qux :=
  rfl

/-- Definitional unfolding of `schurAuxMat`. -/
theorem schurAuxMat_def [Fintype nu] [DecidableEq nu] (Quu : Matrix nu nu ℝ) (hu : Matrix nh nu ℝ) :
    schurAuxMat Quu hu = Quu⁻¹ * huᵀ :=
  rfl

/-- Definitional unfolding of `schurReducedQuu`. -/
theorem schurReducedQuu_def [Fintype nu] [Fintype nh] [DecidableEq nu] [DecidableEq nh]
    (Quu : Matrix nu nu ℝ) (hu : Matrix nh nu ℝ) :
    schurReducedQuu Quu hu = (schurComplement1 Quu hu)⁻¹ :=
  rfl

/-- Definitional unfolding of `invSchurPiHat`. -/
theorem invSchurPiHat_def [Fintype nu] [Fintype nh] [DecidableEq nu] [DecidableEq nh]
    (Quu : Matrix nu nu ℝ) (Qu : nu → ℝ) (hu : Matrix nh nu ℝ) (hBar : nh → ℝ) :
    invSchurPiHat Quu Qu hu hBar =
      let pi := forwardPiHat Quu Qu
      let piS := hBar - hu *ᵥ pi
      pi + schurAuxMat Quu hu *ᵥ (schurReducedQuu Quu hu *ᵥ piS) :=
  rfl

/-- Definitional unfolding of `invSchurGain`. -/
theorem invSchurGain_def [Fintype nu] [Fintype nh] [DecidableEq nu] [DecidableEq nh]
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) :
    invSchurGain Quu Qux hx hu =
      let Pi := forwardGain Quu Qux
      let PiS := hx - hu * Pi
      Pi + schurAuxMat Quu hu * schurReducedQuu Quu hu * PiS :=
  rfl

/-- Definitional unfolding of `invSchurGamma`. -/
theorem invSchurGamma_def [Fintype nx] [Fintype nu] [Fintype nh] [DecidableEq nu] [DecidableEq nh]
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ) (Qu : nu → ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) (hBar : nh → ℝ) (dx : nx → ℝ) :
    invSchurGamma Quu Qux Qu hx hu hBar dx =
      let pi := forwardPiHat Quu Qu
      let Pi := forwardGain Quu Qux
      let piS := hBar - hu *ᵥ pi
      let PiS := hx - hu * Pi
      schurReducedQuu Quu hu *ᵥ (piS + PiS *ᵥ dx) :=
  rfl

/-- Definitional unfolding of `nullspaceQzz`. -/
theorem nullspaceQzz_def [Fintype nu] (Z : Matrix nu nz ℝ) (Quu : Matrix nu nu ℝ) :
    nullspaceQzz Z Quu = Zᵀ * Quu * Z :=
  rfl

/-- Definitional unfolding of `nullspaceProjMat`. -/
theorem nullspaceProjMat_def [Fintype nu] [Fintype nz] [DecidableEq nu] [DecidableEq nz]
    (Z : Matrix nu nz ℝ) (Quu : Matrix nu nu ℝ) :
    nullspaceProjMat Z Quu = 1 - Z * (nullspaceQzz Z Quu)⁻¹ * Zᵀ * Quu :=
  rfl

/-- Definitional unfolding of `nullspaceRangeRightInv`. -/
theorem nullspaceRangeRightInv_def [Fintype nu] [Fintype nh] [DecidableEq nh]
    (Y : Matrix nu nh ℝ) (hu : Matrix nh nu ℝ) :
    nullspaceRangeRightInv Y hu = Y * (hu * Y)⁻¹ :=
  rfl

/-- Definitional unfolding of `invNullPiHat`. -/
theorem invNullPiHat_def [Fintype nu] [Fintype nh] [Fintype nz]
    [DecidableEq nu] [DecidableEq nz] [DecidableEq nh]
    (Z : Matrix nu nz ℝ) (Y : Matrix nu nh ℝ)
    (Quu : Matrix nu nu ℝ) (Qu : nu → ℝ) (hu : Matrix nh nu ℝ) (hBar : nh → ℝ) :
    invNullPiHat Z Y Quu Qu hu hBar =
      let pin := (nullspaceQzz Z Quu)⁻¹ *ᵥ (Zᵀ *ᵥ Qu)
      Z *ᵥ pin + (nullspaceProjMat Z Quu * nullspaceRangeRightInv Y hu) *ᵥ hBar :=
  rfl

/-- Definitional unfolding of `invNullGain`. -/
theorem invNullGain_def [Fintype nu] [Fintype nh] [Fintype nz]
    [DecidableEq nu] [DecidableEq nz] [DecidableEq nh]
    (Z : Matrix nu nz ℝ) (Y : Matrix nu nh ℝ)
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) :
    invNullGain Z Y Quu Qux hx hu =
      let Pin := (nullspaceQzz Z Quu)⁻¹ * (Zᵀ * Qux)
      Z * Pin + nullspaceProjMat Z Quu * nullspaceRangeRightInv Y hu * hx :=
  rfl

/-- Definitional unfolding of `invNullGamma`. -/
theorem invNullGamma_def [Fintype nx] [Fintype nu] [Fintype nh] [Fintype nz]
    [DecidableEq nu] [DecidableEq nz] [DecidableEq nh]
    (Z : Matrix nu nz ℝ) (Y : Matrix nu nh ℝ)
    (Quu : Matrix nu nu ℝ) (Qux : Matrix nu nx ℝ) (Qu : nu → ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) (hBar : nh → ℝ) (dx : nx → ℝ) :
    invNullGamma Z Y Quu Qux Qu hx hu hBar dx =
      -(((hu * Y)⁻¹)ᵀ *ᵥ
        (Yᵀ *ᵥ
          (Quu *ᵥ (-invNullPiHat Z Y Quu Qu hu hBar - invNullGain Z Y Quu Qux hx hu *ᵥ dx) +
            Qu + Qux *ᵥ dx))) :=
  rfl

/-- Definitional unfolding of `deltaVHat1`. -/
theorem deltaVHat1_def [Fintype nu] (Quu : Matrix nu nu ℝ) (piHat : nu → ℝ) :
    deltaVHat1 Quu piHat = piHat ⬝ᵥ (Quu *ᵥ piHat) :=
  rfl

/-- Definitional unfolding of `deltaVHat2`. -/
theorem deltaVHat2_def [Fintype nu] (Qu : nu → ℝ) (piHat : nu → ℝ) :
    deltaVHat2 Qu piHat = -(piHat ⬝ᵥ Qu) :=
  rfl

/-- Definitional unfolding of `vHatX1`. -/
theorem vHatX1_def [Fintype nu] (Quu : Matrix nu nu ℝ) (Qxu : Matrix nx nu ℝ)
    (piHat : nu → ℝ) (PiHat : Matrix nu nx ℝ) :
    vHatX1 Quu Qxu piHat PiHat = PiHatᵀ *ᵥ (Quu *ᵥ piHat) - Qxu *ᵥ piHat :=
  rfl

/-- Definitional unfolding of `vHatX2`. -/
theorem vHatX2_def [Fintype nu] (Qx : nx → ℝ) (Qu : nu → ℝ) (PiHat : Matrix nu nx ℝ) :
    vHatX2 Qx Qu PiHat = Qx - PiHatᵀ *ᵥ Qu :=
  rfl

/-- Definitional unfolding of `vHatX`. -/
theorem vHatX_def [Fintype nu] (Quu : Matrix nu nu ℝ) (Qxu : Matrix nx nu ℝ) (Qx : nx → ℝ)
    (Qu : nu → ℝ) (piHat : nu → ℝ) (PiHat : Matrix nu nx ℝ) :
    vHatX Quu Qxu Qx Qu piHat PiHat = vHatX1 Quu Qxu piHat PiHat + vHatX2 Qx Qu PiHat :=
  rfl

/-- Definitional unfolding of `vHatXX`. -/
theorem vHatXX_def [Fintype nu] (Qxx : Matrix nx nx ℝ) (Qxu : Matrix nx nu ℝ) (Qux : Matrix nu nx ℝ)
    (Quu : Matrix nu nu ℝ) (PiHat : Matrix nu nx ℝ) :
    vHatXX Qxx Qxu Qux Quu PiHat =
      Qxx - Qxu * PiHat - PiHatᵀ * Qux + PiHatᵀ * Quu * PiHat :=
  rfl

/-- Definitional unfolding of `deltaVHatApprox`. -/
theorem deltaVHatApprox_def [Fintype nx] [Fintype nu] (Quu : Matrix nu nu ℝ) (Qxx : Matrix nx nx ℝ)
    (Qxu : Matrix nx nu ℝ) (Qux : Matrix nu nx ℝ) (Qx : nx → ℝ) (Qu : nu → ℝ)
    (piHat : nu → ℝ) (PiHat : Matrix nu nx ℝ) (dx : nx → ℝ) :
    deltaVHatApprox Quu Qxx Qxu Qux Qx Qu piHat PiHat dx =
      (deltaVHat1 Quu piHat + 2 * deltaVHat2 Qu piHat) / 2 +
        dx ⬝ᵥ vHatX Quu Qxu Qx Qu piHat PiHat +
        (1 / 2 : ℝ) * (dx ⬝ᵥ (vHatXX Qxx Qxu Qux Quu PiHat *ᵥ dx)) :=
  rfl

end DefLemmas

private lemma mul_inv_of_isUnit' {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 := by
  rcases hM with ⟨u, rfl⟩
  simp

private lemma inv_mul_of_isUnit' {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 := by
  rcases hM with ⟨u, rfl⟩
  simp

section RiccatiAlgebra

variable {nx nu nh nz ny : Type*} [Fintype nx] [Fintype nu] [Fintype nh]

/-- Stagewise Riccati condensation (`eq:Riccati` ↔ `eq:qual-system`): substituting the linearized
dynamics `δx' = f_x δx + f_u δu + f̄` and next-stage costate `-ξ̂⁺ + V_{xx}' δx' = -V̂_x'` into the
stagewise stationarity equations yields the Q-function system. -/
theorem riccati_condensation_iff
    (Lxx : Matrix nx nx ℝ) (Lxu : Matrix nx nu ℝ) (Lux : Matrix nu nx ℝ) (Luu : Matrix nu nu ℝ)
    (lx : nx → ℝ) (lu : nu → ℝ)
    (fx : Matrix nx nx ℝ) (fu : Matrix nx nu ℝ) (fBar : nx → ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ)
    (Vxx' : Matrix nx nx ℝ) (vx' : nx → ℝ)
    (dx dx' xi xiPlus : nx → ℝ) (du : nu → ℝ) (gammaPlus : nh → ℝ)
    (hdyn : fx *ᵥ dx + fu *ᵥ du - dx' = -fBar)
    (hcostate : -xiPlus + Vxx' *ᵥ dx' = -vx') :
    (-xi + Lxx *ᵥ dx + Lxu *ᵥ du + hxᵀ *ᵥ gammaPlus + fxᵀ *ᵥ xiPlus = -lx ∧
     Lux *ᵥ dx + Luu *ᵥ du + huᵀ *ᵥ gammaPlus + fuᵀ *ᵥ xiPlus = -lu) ↔
    (-xi + qXX Lxx fx Vxx' *ᵥ dx + qXU Lxu fx fu Vxx' *ᵥ du + hxᵀ *ᵥ gammaPlus =
       -(qX lx fx Vxx' vx' fBar) ∧
     qUX Lux fx fu Vxx' *ᵥ dx + qUU Luu fu Vxx' *ᵥ du + huᵀ *ᵥ gammaPlus =
       -(qU lu fu Vxx' vx' fBar)) := by
  have hdx' : dx' = fx *ᵥ dx + fu *ᵥ du + fBar := by
    ext i
    have hi := congr_fun hdyn i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hi ⊢
    linarith
  have hxi' : xiPlus = vHatXPlus Vxx' vx' fBar + Vxx' *ᵥ (fx *ᵥ dx) + Vxx' *ᵥ (fu *ᵥ du) := by
    ext i
    have hi := congr_fun hcostate i
    simp only [vHatXPlus, hdx', mulVec_add, Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith
  simp only [qXX, qXU, qUX, qUU, qX, qU, add_mulVec, ← mulVec_mulVec, hxi', mulVec_add,
    funext_iff, Pi.add_apply, Pi.neg_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := h1 i; linarith
    · have hi := h2 i; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := h1 i; linarith
    · have hi := h2 i; linarith

/-- Forward-dynamics policy (`eq:ddp-policy`) solves `eq:unconstrained-policy` when `Q_{uu}` is
invertible and no stagewise equality constraints `h(x, u) = 0` are present. -/
theorem forwardPolicy_isStagewisePolicySolver [DecidableEq nu]
    {Quu : Matrix nu nu ℝ} (hQuu : IsUnit Quu) (Qux : Matrix nu nx ℝ) (Qu : nu → ℝ)
    {hx : Matrix nh nx ℝ} {hu : Matrix nh nu ℝ} {hBar : nh → ℝ}
    (hhx : hx = 0) (hhu : hu = 0) (hhBar : hBar = 0) :
    IsStagewisePolicySolver Quu Qux Qu hx hu hBar
      (forwardPiHat Quu Qu) (forwardGain Quu Qux) (fun _ ↦ 0) := by
  have hQuuInv : Quu * Quu⁻¹ = 1 := mul_inv_of_isUnit' hQuu
  intro dx
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [forwardPiHat, forwardGain, hhu, transpose_zero, zero_mulVec, add_zero, mulVec_sub,
      mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hQuuInv, one_mulVec,
      Matrix.one_mul]
    abel
  · rw [hhu, hhx, hhBar, zero_mulVec, zero_mulVec, add_zero, neg_zero]

/-- Transpose-form identity `π̂_s = π + (π_sᵀ Q̃_{uu} Ψ_sᵀ)ᵀ` (`eq:schur-detailed-policy`) when
`Q_{uu}` is symmetric. -/
theorem invSchurPiHat_eq_paper_form [DecidableEq nu] [DecidableEq nh]
    {Quu : Matrix nu nu ℝ} (hQuuSymm : Quuᵀ = Quu)
    (Qu : nu → ℝ) (hu : Matrix nh nu ℝ) (hBar : nh → ℝ) :
    let pi := forwardPiHat Quu Qu
    let piS := hBar - hu *ᵥ pi
    pi + (piS ᵥ* (schurReducedQuu Quu hu * (schurAuxMat Quu hu)ᵀ)) =
      invSchurPiHat Quu Qu hu hBar := by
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
        rw [schurReducedQuu, Matrix.transpose_nonsing_inv]
      _ = schurReducedQuu Quu hu := by rw [hS_symm, schurReducedQuu]
  dsimp only [invSchurPiHat]
  congr 1
  rw [← mulVec_transpose, transpose_mul, transpose_transpose, hQtilde_symm, mulVec_mulVec]

/-- Inverse-dynamics Schur-complement policy (`eq:schur-detailed-policy`) solves
`eq:unconstrained-policy` whenever `Q_{uu}` and `S_u = h_u Q_{uu}⁻¹ h_uᵀ` are invertible. -/
theorem invSchurPolicy_isStagewisePolicySolver [DecidableEq nu] [DecidableEq nh]
    {Quu : Matrix nu nu ℝ} (hQuu : IsUnit Quu) (Qux : Matrix nu nx ℝ) (Qu : nu → ℝ)
    (hx : Matrix nh nx ℝ) {hu : Matrix nh nu ℝ}
    (hSu : IsUnit (schurComplement1 Quu hu)) (hBar : nh → ℝ) :
    IsStagewisePolicySolver Quu Qux Qu hx hu hBar
      (invSchurPiHat Quu Qu hu hBar) (invSchurGain Quu Qux hx hu)
      (invSchurGamma Quu Qux Qu hx hu hBar) := by
  have hQuuInv : Quu * Quu⁻¹ = 1 := mul_inv_of_isUnit' hQuu
  have hSuInv : schurComplement1 Quu hu * schurReducedQuu Quu hu = 1 :=
    mul_inv_of_isUnit' hSu
  intro dx
  dsimp only
  set pi := forwardPiHat Quu Qu
  set Pi := forwardGain Quu Qux
  set piS := hBar - hu *ᵥ pi
  set PiS := hx - hu * Pi
  set gam := schurReducedQuu Quu hu *ᵥ (piS + PiS *ᵥ dx)
  have hgam_eq : invSchurGamma Quu Qux Qu hx hu hBar dx = gam := rfl
  have hdu :
      -(invSchurPiHat Quu Qu hu hBar) - invSchurGain Quu Qux hx hu *ᵥ dx =
        -(pi + Pi *ᵥ dx) - Quu⁻¹ *ᵥ (huᵀ *ᵥ gam) := by
    simp only [invSchurPiHat, invSchurGain, schurAuxMat, pi, Pi, piS, PiS, gam,
      add_mulVec, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
    abel
  rw [hdu, hgam_eq]
  refine ⟨?_, ?_⟩
  · have hQpi : Quu *ᵥ (pi + Pi *ᵥ dx) = Qu + Qux *ᵥ dx := by
      simp only [pi, Pi, forwardPiHat, forwardGain, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc,
        hQuuInv, one_mulVec, Matrix.one_mul]
    rw [mulVec_sub, mulVec_neg, hQpi, mulVec_mulVec, hQuuInv, one_mulVec]
    abel
  · have hhu_eq : hu * Quu⁻¹ * huᵀ = schurComplement1 Quu hu := (schurComplement1_def Quu hu).symm
    have hhupi : hu *ᵥ (pi + Pi *ᵥ dx) = hBar + hx *ᵥ dx - (piS + PiS *ᵥ dx) := by
      simp only [piS, PiS, sub_mulVec, mulVec_add, mulVec_mulVec]
      abel
    rw [mulVec_sub, mulVec_neg, hhupi, mulVec_mulVec, mulVec_mulVec, hhu_eq]
    dsimp only [gam]
    rw [mulVec_mulVec, hSuInv, one_mulVec]
    abel

/-- Inverse-dynamics nullspace policy (`eq:nullspace-detailed-policy`) solves
`eq:unconstrained-policy` whenever `[Z | Y]` spans `ℝ^{n_u}`, `h_u Z = 0`, `Q_{zz} = Zᵀ Q_{uu} Z`
is invertible, and `h_u Y` is invertible. -/
theorem invNullPolicy_isStagewisePolicySolver [Fintype nz]
    [DecidableEq nu] [DecidableEq nz] [DecidableEq nh]
    {Z : Matrix nu nz ℝ} {Y : Matrix nu nh ℝ}
    (hspan : (fromCols Z Y).HasFullRowRank)
    {Quu : Matrix nu nu ℝ} (hQzz : IsUnit (nullspaceQzz Z Quu))
    (Qux : Matrix nu nx ℝ) (Qu : nu → ℝ)
    (hx : Matrix nh nx ℝ) {hu : Matrix nh nu ℝ}
    (hZnull : hu * Z = 0) (hhuY : IsUnit (hu * Y)) (hBar : nh → ℝ) :
    IsStagewisePolicySolver Quu Qux Qu hx hu hBar
      (invNullPiHat Z Y Quu Qu hu hBar) (invNullGain Z Y Quu Qux hx hu)
      (invNullGamma Z Y Quu Qux Qu hx hu hBar) := by
  have hQzzInv : nullspaceQzz Z Quu * (nullspaceQzz Z Quu)⁻¹ = 1 := mul_inv_of_isUnit' hQzz
  have hhuYInv : (hu * Y) * (hu * Y)⁻¹ = 1 := mul_inv_of_isUnit' hhuY
  have hhuYTInv : (hu * Y)ᵀ * ((hu * Y)⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, inv_mul_of_isUnit' hhuY, transpose_one]
  have hZT_Quu_proj : Zᵀ * Quu * nullspaceProjMat Z Quu = 0 := by
    simp only [nullspaceProjMat, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [← nullspaceQzz, hQzzInv, Matrix.one_mul, sub_self]
  have hhu_proj : hu * nullspaceProjMat Z Quu = hu := by
    simp only [nullspaceProjMat, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hZnull,
      Matrix.zero_mul, sub_zero]
  intro dx
  dsimp only
  set piHat := invNullPiHat Z Y Quu Qu hu hBar
  set PiHat := invNullGain Z Y Quu Qux hx hu
  set du := -piHat - PiHat *ᵥ dx
  set res := Quu *ᵥ du + Qu + Qux *ᵥ dx
  have hdu_split :
      du = -(Z *ᵥ ((nullspaceQzz Z Quu)⁻¹ *ᵥ (Zᵀ *ᵥ Qu) +
             ((nullspaceQzz Z Quu)⁻¹ * (Zᵀ * Qux)) *ᵥ dx)) -
           (nullspaceProjMat Z Quu * nullspaceRangeRightInv Y hu) *ᵥ (hBar + hx *ᵥ dx) := by
    dsimp only [du, piHat, PiHat, invNullPiHat, invNullGain]
    simp only [add_mulVec, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
    abel
  refine ⟨?_, ?_⟩
  · have hZres : Zᵀ *ᵥ res = 0 := by
      have hZdu :
          Zᵀ *ᵥ (Quu *ᵥ du) = -(Zᵀ *ᵥ Qu + Zᵀ *ᵥ (Qux *ᵥ dx)) := by
        rw [hdu_split, mulVec_sub, mulVec_neg, mulVec_sub, mulVec_neg, mulVec_mulVec _ Quu Z]
        have h1 : Zᵀ * (Quu * Z) = nullspaceQzz Z Quu := by
          rw [← Matrix.mul_assoc, ← nullspaceQzz]
        simp only [mulVec_add, mulVec_mulVec, h1, ← Matrix.mul_assoc, hQzzInv, Matrix.one_mul,
          hZT_Quu_proj, Matrix.zero_mul, zero_mulVec, add_zero, sub_zero]
      dsimp only [res]
      rw [mulVec_add, mulVec_add, hZdu]
      abel
    have htotal : res + huᵀ *ᵥ invNullGamma Z Y Quu Qux Qu hx hu hBar dx = 0 := by
      suffices hspan_res :
          (fromCols Z Y)ᵀ *ᵥ (res + huᵀ *ᵥ invNullGamma Z Y Quu Qux Qu hx hu hBar dx) = 0 from
        hspan.transpose_mulVec_injective (hspan_res.trans (mulVec_zero _).symm)
      ext idx
      cases idx with
      | inl j =>
        have hrow :
            ((fromCols Z Y)ᵀ *ᵥ (res + huᵀ *ᵥ invNullGamma Z Y Quu Qux Qu hx hu hBar dx))
              (Sum.inl j) =
            (Zᵀ *ᵥ (res + huᵀ *ᵥ invNullGamma Z Y Quu Qux Qu hx hu hBar dx)) j := by
          simp [mulVec, dotProduct, fromCols]
        rw [hrow, Pi.zero_apply, mulVec_add, mulVec_mulVec, ← transpose_mul, hZnull,
          transpose_zero, zero_mulVec, add_zero, hZres, Pi.zero_apply]
      | inr l =>
        have hrow :
            ((fromCols Z Y)ᵀ *ᵥ (res + huᵀ *ᵥ invNullGamma Z Y Quu Qux Qu hx hu hBar dx))
              (Sum.inr l) =
            (Yᵀ *ᵥ (res + huᵀ *ᵥ invNullGamma Z Y Quu Qux Qu hx hu hBar dx)) l := by
          simp [mulVec, dotProduct, fromCols]
        rw [hrow, Pi.zero_apply]
        have hY_eq :
            Yᵀ *ᵥ (res + huᵀ *ᵥ invNullGamma Z Y Quu Qux Qu hx hu hBar dx) = 0 := by
          dsimp only [invNullGamma]
          rw [mulVec_add, mulVec_mulVec, ← transpose_mul, mulVec_neg, mulVec_mulVec, hhuYTInv,
            one_mulVec]
          abel
        exact congr_fun hY_eq l
    ext i
    have hi := congr_fun htotal i
    dsimp only [res] at hi
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  · rw [hdu_split, mulVec_sub, mulVec_neg, mulVec_mulVec _ hu Z, hZnull, zero_mulVec, neg_zero,
      zero_sub, mulVec_mulVec _ hu, ← Matrix.mul_assoc hu (nullspaceProjMat Z Quu), hhu_proj,
      nullspaceRangeRightInv, ← Matrix.mul_assoc hu Y, hhuYInv, one_mulVec]

/-- Forward-dynamics simplification `ΔV̂_1 = π̂_uᵀ Q_u` when `Q_{uu}` is invertible
(`sec:forward_policy`). -/
theorem forward_deltaVHat1_eq [DecidableEq nu]
    {Quu : Matrix nu nu ℝ} (hQuu : IsUnit Quu) (Qu : nu → ℝ) :
    deltaVHat1 Quu (forwardPiHat Quu Qu) = forwardPiHat Quu Qu ⬝ᵥ Qu := by
  rw [deltaVHat1, forwardPiHat, mulVec_mulVec, mul_inv_of_isUnit' hQuu, one_mulVec]

omit [Fintype nx] in
/-- Forward-dynamics simplification `V̂_{x_1} = 0` when `Q_{uu}` is symmetric invertible and
`Q_{xu}ᵀ = Q_{ux}`. -/
theorem forward_vHatX1_eq_zero [DecidableEq nu]
    {Quu : Matrix nu nu ℝ} (hQuu : IsUnit Quu) (hQuuSymm : Quuᵀ = Quu)
    (Qxu : Matrix nx nu ℝ) (Qux : Matrix nu nx ℝ)
    (hQxu : Qxuᵀ = Qux) (Qu : nu → ℝ) :
    vHatX1 Quu Qxu (forwardPiHat Quu Qu) (forwardGain Quu Qux) = 0 := by
  have hQuuInvSymm : Quu⁻¹ᵀ = Quu⁻¹ := by
    calc
      Quu⁻¹ᵀ = (Quuᵀ)⁻¹ := by rw [Matrix.transpose_nonsing_inv]
      _ = Quu⁻¹ := by rw [hQuuSymm]
  rw [vHatX1, forwardPiHat, forwardGain, mulVec_mulVec _ Quu Quu⁻¹, mul_inv_of_isUnit' hQuu,
    one_mulVec, transpose_mul, hQuuInvSymm, ← hQxu, transpose_transpose, mulVec_mulVec, sub_self]

omit [Fintype nx] in
/-- Forward-dynamics simplification `V_{xx} = Q_{xx} - Q_{xu} Π_u` when `Q_{uu}` is symmetric
invertible and `Q_{xu}ᵀ = Q_{ux}`. -/
theorem forward_vHatXX_eq [DecidableEq nu]
    {Quu : Matrix nu nu ℝ} (hQuu : IsUnit Quu) (hQuuSymm : Quuᵀ = Quu)
    (Qxx : Matrix nx nx ℝ) (Qxu : Matrix nx nu ℝ) (Qux : Matrix nu nx ℝ)
    (hQxu : Qxuᵀ = Qux) :
    vHatXX Qxx Qxu Qux Quu (forwardGain Quu Qux) = Qxx - Qxu * forwardGain Quu Qux := by
  have hQuuInvT : Quu⁻¹ᵀ * Quu = 1 := by
    calc
      Quu⁻¹ᵀ * Quu = Quu⁻¹ᵀ * Quuᵀ := by rw [hQuuSymm]
      _ = (Quu * Quu⁻¹)ᵀ := (transpose_mul _ _).symm
      _ = 1 := by rw [mul_inv_of_isUnit' hQuu, transpose_one]
  have hQuuInvSymm : Quu⁻¹ᵀ = Quu⁻¹ := by
    calc
      Quu⁻¹ᵀ = (Quuᵀ)⁻¹ := by rw [Matrix.transpose_nonsing_inv]
      _ = Quu⁻¹ := by rw [hQuuSymm]
  rw [vHatXX, forwardGain, transpose_mul, Matrix.mul_assoc Quxᵀ Quu⁻¹ᵀ Quu, hQuuInvT,
    Matrix.mul_one, ← hQxu, hQuuInvSymm, transpose_transpose, Matrix.mul_assoc Qxu Quu⁻¹ Qxuᵀ]
  abel

/-- Quadratic value-function expansion identity (`eq:value-func-approx-unconstrained`,
`eq:value-func-cont-unconstrained`): substituting `δu = -π̂ - Π̂ δx` into the local quadratic
Q-model yields `δV̂(δx)`. -/
theorem deltaVHatApprox_eq
    {Quu : Matrix nu nu ℝ} (hQuuSymm : Quuᵀ = Quu)
    (Qxx : Matrix nx nx ℝ) {Qxu : Matrix nx nu ℝ} {Qux : Matrix nu nx ℝ}
    (hQxu : Qxuᵀ = Qux) (Qx : nx → ℝ) (Qu : nu → ℝ)
    (piHat : nu → ℝ) (PiHat : Matrix nu nx ℝ) (dx : nx → ℝ) :
    let du := -piHat - PiHat *ᵥ dx
    deltaVHatApprox Quu Qxx Qxu Qux Qx Qu piHat PiHat dx =
      (1 / 2 : ℝ) *
        (dx ⬝ᵥ (Qxx *ᵥ dx) + 2 * (dx ⬝ᵥ (Qxu *ᵥ du)) + du ⬝ᵥ (Quu *ᵥ du)) +
      dx ⬝ᵥ Qx + du ⬝ᵥ Qu := by
  dsimp only [deltaVHatApprox, deltaVHat1, deltaVHat2, vHatX, vHatX1, vHatX2, vHatXX]
  set p := PiHat *ᵥ dx
  have h1 : dx ⬝ᵥ (PiHatᵀ *ᵥ (Quu *ᵥ piHat)) = p ⬝ᵥ (Quu *ᵥ piHat) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have h2 : dx ⬝ᵥ (Qxu *ᵥ piHat) = piHat ⬝ᵥ (Qux *ᵥ dx) := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hQxu]
  have h3 : dx ⬝ᵥ (PiHatᵀ *ᵥ Qu) = p ⬝ᵥ Qu := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have h4 : dx ⬝ᵥ (Qxu *ᵥ p) = p ⬝ᵥ (Qux *ᵥ dx) := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hQxu]
  have h4' : dx ⬝ᵥ ((Qxu * PiHat) *ᵥ dx) = p ⬝ᵥ (Qux *ᵥ dx) := by
    rw [← mulVec_mulVec, h4]
  have h5 : dx ⬝ᵥ ((PiHatᵀ * Qux) *ᵥ dx) = p ⬝ᵥ (Qux *ᵥ dx) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h6 : dx ⬝ᵥ ((PiHatᵀ * Quu * PiHat) *ᵥ dx) = p ⬝ᵥ (Quu *ᵥ p) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h7 : p ⬝ᵥ (Quu *ᵥ piHat) = piHat ⬝ᵥ (Quu *ᵥ p) := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hQuuSymm]
  have h8 : dx ⬝ᵥ (Qxu *ᵥ (-piHat - p)) = -(piHat ⬝ᵥ (Qux *ᵥ dx)) - p ⬝ᵥ (Qux *ᵥ dx) := by
    rw [mulVec_sub, mulVec_neg, dotProduct_sub, dotProduct_neg, h2, h4]
  have h9 : (-piHat - p) ⬝ᵥ (Quu *ᵥ (-piHat - p)) =
      piHat ⬝ᵥ (Quu *ᵥ piHat) + 2 * (p ⬝ᵥ (Quu *ᵥ piHat)) + p ⬝ᵥ (Quu *ᵥ p) := by
    rw [mulVec_sub, mulVec_neg, sub_dotProduct, neg_dotProduct, dotProduct_sub, dotProduct_neg,
      dotProduct_sub, dotProduct_neg, h7]
    ring
  have h10 : (-piHat - p) ⬝ᵥ Qu = -(piHat ⬝ᵥ Qu) - p ⬝ᵥ Qu := by
    rw [sub_dotProduct, neg_dotProduct]
  rw [h8, h9, h10]
  simp only [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, h1, h2, h3, h4', h5, h6]
  ring

/-- Key stagewise Riccati stationarity bridge: for any exact policy `(π̂, Π̂, γ̂⁺)` solving
`eq:unconstrained-policy`, setting `δu = -π̂ - Π̂ δx` gives
`V_{xx} δx + V̂_x = Q_{xx} δx + Q_{xu} δu + h_xᵀ γ̂⁺(δx) + Q_x`. -/
theorem vHatXX_mulVec_add_vHatX_eq
    {Quu : Matrix nu nu ℝ} (Qxx : Matrix nx nx ℝ) (Qxu : Matrix nx nu ℝ) (Qux : Matrix nu nx ℝ)
    (Qx : nx → ℝ) (Qu : nu → ℝ)
    (hx : Matrix nh nx ℝ) (hu : Matrix nh nu ℝ) (hBar : nh → ℝ)
    {piHat : nu → ℝ} {PiHat : Matrix nu nx ℝ} {gammaMap : (nx → ℝ) → nh → ℝ}
    (hpol : IsStagewisePolicySolver Quu Qux Qu hx hu hBar piHat PiHat gammaMap)
    (dx : nx → ℝ) :
    let du := -piHat - PiHat *ᵥ dx
    vHatXX Qxx Qxu Qux Quu PiHat *ᵥ dx + vHatX Quu Qxu Qx Qu piHat PiHat =
      Qxx *ᵥ dx + Qxu *ᵥ du + hxᵀ *ᵥ gammaMap dx + Qx := by
  classical
  have h0 := hpol 0
  have hdx := hpol dx
  dsimp only at h0 hdx ⊢
  rcases h0 with ⟨h0_stat, h0_feas⟩
  rcases hdx with ⟨hdx_stat, _⟩
  have hhuPi : hu * PiHat = hx := by
    ext r c
    let ec : nx → ℝ := fun j ↦ if j = c then 1 else 0
    have hec : hu *ᵥ (-piHat - PiHat *ᵥ ec) = -(hBar + hx *ᵥ ec) := (hpol ec).2
    have h2 := congr_fun hec r
    have hmul_ec : ∀ (M : Matrix nh nx ℝ), (M *ᵥ ec) r = M r c := by
      intro M
      simp [mulVec, dotProduct, ec]
    have hPi_ec : (hu *ᵥ (PiHat *ᵥ ec)) r = (hu * PiHat) r c := by
      rw [mulVec_mulVec]
      exact hmul_ec (hu * PiHat)
    rw [mulVec_sub, mulVec_neg, Pi.sub_apply, Pi.neg_apply, Pi.neg_apply, Pi.add_apply,
      hPi_ec, hmul_ec hx] at h2
    have h0_f := congr_fun h0_feas r
    rw [mulVec_zero, sub_zero, mulVec_zero, add_zero, mulVec_neg, Pi.neg_apply,
      Pi.neg_apply] at h0_f
    linarith
  have hQpi0 : Quu *ᵥ piHat - Qu = huᵀ *ᵥ gammaMap 0 := by
    ext i
    have hi := congr_fun h0_stat i
    simp only [mulVec_zero, sub_zero, add_zero, mulVec_neg, Pi.add_apply, Pi.neg_apply,
      Pi.sub_apply] at hi ⊢
    linarith
  have hQPi : Quu *ᵥ (PiHat *ᵥ dx) - Qux *ᵥ dx = huᵀ *ᵥ (gammaMap dx - gammaMap 0) := by
    ext i
    have hi0 := congr_fun h0_stat i
    have hid := congr_fun hdx_stat i
    simp only [mulVec_zero, sub_zero, add_zero, mulVec_sub, mulVec_neg,
      Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hi0 hid ⊢
    linarith
  have hPiT_huT : PiHatᵀ * huᵀ = hxᵀ := by
    rw [← transpose_mul, hhuPi]
  simp only [vHatXX, vHatX, vHatX1, vHatX2, sub_mulVec, add_mulVec, ← mulVec_mulVec]
  have hterm1 : PiHatᵀ *ᵥ (Quu *ᵥ (PiHat *ᵥ dx)) - PiHatᵀ *ᵥ (Qux *ᵥ dx) =
      hxᵀ *ᵥ (gammaMap dx - gammaMap 0) := by
    rw [← mulVec_sub, hQPi, mulVec_mulVec, hPiT_huT]
  have hterm2 : PiHatᵀ *ᵥ (Quu *ᵥ piHat) - PiHatᵀ *ᵥ Qu = hxᵀ *ᵥ gammaMap 0 := by
    rw [← mulVec_sub, hQpi0, mulVec_mulVec, hPiT_huT]
  rw [mulVec_sub, mulVec_neg]
  ext i
  have ht1 := congr_fun hterm1 i
  have ht2 := congr_fun hterm2 i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, mulVec_sub] at ht1 ht2 ⊢
  linarith

section BackwardPassTheorem

variable {N : ℕ} {nr : Type*}

omit [Fintype nh] in
/-- Terminal boundary condition of `backwardValueSweep` (`algo:backwarpass`, line 1). -/
theorem backwardValueSweep_last
    (D : OCLinearizationData N nx nu nh nr) (P : StagewisePolicySchedule N nx nu nh) :
    backwardValueSweep D P (Fin.last N) = (D.lxxN, D.lxN) := by
  simp [backwardValueSweep, backwardValueSweepAux]

omit [Fintype nh] in
/-- Backward stage transition of `backwardValueSweep` from `k + 1` to `k`. -/
theorem backwardValueSweep_step
    (D : OCLinearizationData N nx nu nh nr) (P : StagewisePolicySchedule N nx nu nh)
    (k : Fin N) :
    let next := backwardValueSweep D P k.succ
    let Qxx := qXX (D.Lxx k) (D.fx k) next.1
    let Qxu := qXU (D.Lxu k) (D.fx k) (D.fu k) next.1
    let Qux := qUX (D.Lux k) (D.fx k) (D.fu k) next.1
    let Quu := qUU (D.Luu k) (D.fu k) next.1
    let Qx := qX (D.lx k) (D.fx k) next.1 next.2 (D.fBar k)
    let Qu := qU (D.lu k) (D.fu k) next.1 next.2 (D.fBar k)
    backwardValueSweep D P k.castSucc =
      (vHatXX Qxx Qxu Qux Quu (P.PiHat k),
       vHatX Quu Qxu Qx Qu (P.piHat k) (P.PiHat k)) := by
  have hsub : N - k.1 = (N - (k.1 + 1)) + 1 := by omega
  have hle : (N - (k.1 + 1)) + 1 ≤ N := by omega
  have haux :
      backwardValueSweepAux D P (N - k.1) (Nat.sub_le N k.1) =
        backwardValueSweepAux D P ((N - (k.1 + 1)) + 1) hle := by
    congr 1
  simp only [backwardValueSweep, Fin.val_castSucc, Fin.val_succ]
  rw [haux]
  dsimp only [backwardValueSweepAux]
  have hidx : (⟨N - (N - (k.1 + 1) + 1), by omega⟩ : Fin N) = k := by
    apply Fin.ext
    simp only
    omega
  simp only [hidx]

/-- Soundness of Algorithm 1 (`algo:backwarpass`, Section III-B): given any exact stagewise policy
schedule `P` (forward DDP, inverse-dynamics Schur complement, or inverse-dynamics nullspace), the
backward value sweep and linear forward rollout produce an exact solution `(δx̂, δû, γ̂⁺, ξ̂⁺)` to
the unconstrained optimal control KKT system `A ŵ = a`. -/
theorem algoBackwardPass_solves_unconstrainedKKT
    (D : OCLinearizationData N nx nu nh nr) (P : StagewisePolicySchedule N nx nu nh)
    (hpol : ∀ k : Fin N,
      let next := backwardValueSweep D P k.succ
      IsStagewisePolicySolver
        (qUU (D.Luu k) (D.fu k) next.1)
        (qUX (D.Lux k) (D.fx k) (D.fu k) next.1)
        (qU (D.lu k) (D.fu k) next.1 next.2 (D.fBar k))
        (D.hx k) (D.hu k) (D.hBar k)
        (P.piHat k) (P.PiHat k) (P.gammaMap k)) :
    let dxHat := forwardUnconstrainedRollout D P
    let duHat : Fin N → nu → ℝ := fun k ↦ -P.piHat k - P.PiHat k *ᵥ dxHat k.castSucc
    let gammaHat : Fin N → nh → ℝ := fun k ↦ P.gammaMap k (dxHat k.castSucc)
    let xiHat : Fin (N + 1) → nx → ℝ :=
      fun t ↦ (backwardValueSweep D P t).1 *ᵥ dxHat t + (backwardValueSweep D P t).2
    IsUnconstrainedOCKKT D dxHat duHat gammaHat xiHat := by
  dsimp only
  set dxHat := forwardUnconstrainedRollout D P
  set duHat : Fin N → nu → ℝ := fun k ↦ -P.piHat k - P.PiHat k *ᵥ dxHat k.castSucc
  set gammaHat : Fin N → nh → ℝ := fun k ↦ P.gammaMap k (dxHat k.castSucc)
  set xiHat : Fin (N + 1) → nx → ℝ :=
    fun t ↦ (backwardValueSweep D P t).1 *ᵥ dxHat t + (backwardValueSweep D P t).2
  have hdyn : ∀ k : Fin N,
      D.fx k *ᵥ dxHat k.castSucc + D.fu k *ᵥ duHat k - dxHat k.succ = -(D.fBar k) := by
    intro k
    have hroll :
        dxHat k.succ =
          D.fx k *ᵥ dxHat k.castSucc + D.fu k *ᵥ duHat k + D.fBar k :=
      forwardUnconstrainedRollout_succ D P k
    ext i
    have hi := congr_fun hroll i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hi ⊢
    linarith
  have hcostate : ∀ k : Fin N,
      -xiHat k.succ + (backwardValueSweep D P k.succ).1 *ᵥ dxHat k.succ =
        -(backwardValueSweep D P k.succ).2 := by
    intro k
    dsimp only [xiHat]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply]
    linarith
  have hpol_stat : ∀ k : Fin N,
      qUX (D.Lux k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1 *ᵥ dxHat k.castSucc +
        qUU (D.Luu k) (D.fu k) (backwardValueSweep D P k.succ).1 *ᵥ duHat k +
        (D.hu k)ᵀ *ᵥ gammaHat k =
      -(qU (D.lu k) (D.fu k) (backwardValueSweep D P k.succ).1
          (backwardValueSweep D P k.succ).2 (D.fBar k)) := by
    intro k
    have hp := (hpol k (dxHat k.castSucc)).1
    ext i
    have hi := congr_fun hp i
    simp only [duHat, gammaHat, Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith
  have hpol_feas : ∀ k : Fin N,
      D.hx k *ᵥ dxHat k.castSucc + D.hu k *ᵥ duHat k = -(D.hBar k) := by
    intro k
    have hp := (hpol k (dxHat k.castSucc)).2
    ext i
    have hi := congr_fun hp i
    simp only [duHat, Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith
  have hinit : dxHat 0 = D.fBar0 :=
    forwardUnconstrainedRollout_zero D P
  refine And.intro hinit (And.intro ?_ (And.intro ?_ (And.intro hpol_feas (And.intro hdyn ?_))))
  · intro k
    have hstep := backwardValueSweep_step D P k
    dsimp only at hstep
    have hbridge :=
      vHatXX_mulVec_add_vHatX_eq
        (qXX (D.Lxx k) (D.fx k) (backwardValueSweep D P k.succ).1)
        (qXU (D.Lxu k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1)
        (qUX (D.Lux k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1)
        (qX (D.lx k) (D.fx k) (backwardValueSweep D P k.succ).1
          (backwardValueSweep D P k.succ).2 (D.fBar k))
        (qU (D.lu k) (D.fu k) (backwardValueSweep D P k.succ).1
          (backwardValueSweep D P k.succ).2 (D.fBar k))
        (D.hx k) (D.hu k) (D.hBar k) (hpol k) (dxHat k.castSucc)
    dsimp only at hbridge
    have hxi_k :
        xiHat k.castSucc =
          qXX (D.Lxx k) (D.fx k) (backwardValueSweep D P k.succ).1 *ᵥ dxHat k.castSucc +
            qXU (D.Lxu k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1 *ᵥ duHat k +
            (D.hx k)ᵀ *ᵥ gammaHat k +
            qX (D.lx k) (D.fx k) (backwardValueSweep D P k.succ).1
              (backwardValueSweep D P k.succ).2 (D.fBar k) := by
      dsimp only [xiHat, duHat, gammaHat]
      rw [hstep]
      exact hbridge
    have hcond :=
      (riccati_condensation_iff (D.Lxx k) (D.Lxu k) (D.Lux k) (D.Luu k)
        (D.lx k) (D.lu k) (D.fx k) (D.fu k) (D.fBar k) (D.hx k) (D.hu k)
        (backwardValueSweep D P k.succ).1 (backwardValueSweep D P k.succ).2
        (dxHat k.castSucc) (dxHat k.succ) (xiHat k.castSucc) (xiHat k.succ)
        (duHat k) (gammaHat k) (hdyn k) (hcostate k)).mpr
    refine (hcond ⟨?_, hpol_stat k⟩).1
    ext i
    have hi := congr_fun hxi_k i
    simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith
  · intro k
    have hcond :=
      (riccati_condensation_iff (D.Lxx k) (D.Lxu k) (D.Lux k) (D.Luu k)
        (D.lx k) (D.lu k) (D.fx k) (D.fu k) (D.fBar k) (D.hx k) (D.hu k)
        (backwardValueSweep D P k.succ).1 (backwardValueSweep D P k.succ).2
        (dxHat k.castSucc) (dxHat k.succ) (xiHat k.castSucc) (xiHat k.succ)
        (duHat k) (gammaHat k) (hdyn k) (hcostate k)).mpr
    refine (hcond ⟨?_, hpol_stat k⟩).2
    have hstep := backwardValueSweep_step D P k
    dsimp only at hstep
    have hbridge :=
      vHatXX_mulVec_add_vHatX_eq
        (qXX (D.Lxx k) (D.fx k) (backwardValueSweep D P k.succ).1)
        (qXU (D.Lxu k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1)
        (qUX (D.Lux k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1)
        (qX (D.lx k) (D.fx k) (backwardValueSweep D P k.succ).1
          (backwardValueSweep D P k.succ).2 (D.fBar k))
        (qU (D.lu k) (D.fu k) (backwardValueSweep D P k.succ).1
          (backwardValueSweep D P k.succ).2 (D.fBar k))
        (D.hx k) (D.hu k) (D.hBar k) (hpol k) (dxHat k.castSucc)
    dsimp only at hbridge
    have hxi_k :
        xiHat k.castSucc =
          qXX (D.Lxx k) (D.fx k) (backwardValueSweep D P k.succ).1 *ᵥ dxHat k.castSucc +
            qXU (D.Lxu k) (D.fx k) (D.fu k) (backwardValueSweep D P k.succ).1 *ᵥ duHat k +
            (D.hx k)ᵀ *ᵥ gammaHat k +
            qX (D.lx k) (D.fx k) (backwardValueSweep D P k.succ).1
              (backwardValueSweep D P k.succ).2 (D.fBar k) := by
      dsimp only [xiHat, duHat, gammaHat]
      rw [hstep]
      exact hbridge
    ext i
    have hi := congr_fun hxi_k i
    simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith
  · dsimp only [xiHat]
    rw [backwardValueSweep_last]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply]
    linarith

end BackwardPassTheorem

end RiccatiAlgebra

end

end Papers.arxiv_2503_03897
