module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Shumo Cui, Kailiang Wu, Tao
   Xiong, Baoyue Yu, "Bound-Preserving WENO Schemes for Temple-class systems", arXiv:2510.04123,
   https://arxiv.org/abs/2510.04123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04123.Models

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Bound-Preserving Moving-Mesh Scheme

Formalizes Section 3 of `arXiv:2510.04123`: the first-order curvilinear scheme with mesh velocity
`c = v`, preservation of the convex invariant domain `Ω₁` (Theorem 3.1), and sharp time-step
conditions for preservation of the full invariant domain `Ω` in the ARZ (`γ > 0` and `γ = 0`) and
sedimentation models (Theorem 3.2, Remark 3.1, and Remark 3.2).

## Main declarations

* `Papers.arxiv_2510_04123.firstOrderFlux`, `Papers.arxiv_2510_04123.firstOrderStep`:
  numerical flux and explicit Euler moving-mesh update in curvilinear variables.
* `Papers.arxiv_2510_04123.deltaTauStar`,
  `Papers.arxiv_2510_04123.firstOrderStep_mem_omega1_iff`,
  `Papers.arxiv_2510_04123.firstOrderStep_mem_omega1`: sharp CFL characterization and
  bound-preservation theorem for `Ω₁`.
* `Papers.arxiv_2510_04123.phiCheckARZPos`, `Papers.arxiv_2510_04123.phiHatARZPos`,
  `Papers.arxiv_2510_04123.deltaTauDoubleStarARZPos`,
  `Papers.arxiv_2510_04123.firstOrderStep_arzPos_mem_omega_iff`,
  `Papers.arxiv_2510_04123.firstOrderStep_arzPos_mem_omega`: `Ω`-preservation for ARZ (`γ > 0`).
* `Papers.arxiv_2510_04123.phiCheckSed`, `Papers.arxiv_2510_04123.phiHatSed`,
  `Papers.arxiv_2510_04123.deltaTauDoubleStarSed`,
  `Papers.arxiv_2510_04123.firstOrderStep_sedimentation_mem_omega_iff`,
  `Papers.arxiv_2510_04123.firstOrderStep_sedimentation_mem_omega`: `Ω`-preservation for the
  sedimentation model.
* `Papers.arxiv_2510_04123.phiCheckARZZero`, `Papers.arxiv_2510_04123.phiHatARZZero`,
  `Papers.arxiv_2510_04123.deltaTauDoubleStarARZZero`,
  `Papers.arxiv_2510_04123.firstOrderStep_arzZero_mem_omega_iff`,
  `Papers.arxiv_2510_04123.firstOrderStep_arzZero_mem_omega`: `Ω`-preservation for ARZ (`γ = 0`).

## Source correspondence

* `paper.tex:573-586` (`\eqref{1stscheme}`, `\eqref{g}`): `firstOrderFlux`, `firstOrderStep`.
* `paper.tex:588-621`: `deltaTauStar`, `firstOrderStep_mem_omega1_iff`,
  `firstOrderStep_mem_omega1`.
* `paper.tex:624-676`: `phiCheckARZPos`, `phiHatARZPos`,
  `deltaTauDoubleStarARZPos`, `firstOrderStep_arzPos_mem_omega_iff`,
  `firstOrderStep_arzPos_mem_omega`.
* `paper.tex:678-681` (Remark 3.1): `phiCheckSed`, `phiHatSed`, `deltaTauDoubleStarSed`,
  `firstOrderStep_sedimentation_mem_omega_iff`, `firstOrderStep_sedimentation_mem_omega`.
* `paper.tex:683-695` (Remark 3.2): `phiCheckARZZero`, `phiHatARZZero`,
  `deltaTauDoubleStarARZZero`, `firstOrderStep_arzZero_mem_omega_iff`,
  `firstOrderStep_arzZero_mem_omega`.

## Source notes

* `paper.tex:590, 625, 679, 684` write `0 < Δτ_n < ... provided that U_j^{n+1} ∈ Ω` meaning the
  sufficient condition for bound preservation; we formalize both the forward bound-preservation
  implications (under strict `< min`) and the sharp `iff` characterizations (`< Δτ*` and
  `≤ Δτ**`). In Remark 3.1 (`sedimentationLaw`), `0 ≤ vMin` ensures `0 ≤ curvK U` and covers both
  `0 < curvK U` and the boundary case `curvK U = 0` (`vMin = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04123

open Set

/-! ### 1. First-Order Moving-Mesh Scheme -/

/-- Numerical flux `\widehat{\mathbf{g}}^* = (0, 0, -v)` of the first-order moving-mesh scheme
at `c = v`. -/
def firstOrderFlux (vNext : ℝ) : ℝ × ℝ × ℝ := (0, 0, -vNext)

/-- Definitional expansion of `firstOrderFlux`. -/
theorem firstOrderFlux_def (vNext : ℝ) : firstOrderFlux vNext = (0, 0, -vNext) := by rfl

/-- Component evaluation of `firstOrderFlux`. -/
@[simp, grind =] lemma firstOrderFlux_apply (vNext : ℝ) :
    firstOrderFlux vNext = (0, 0, -vNext) := by rfl

/-- One explicit step of the first-order curvilinear scheme with time step `dτ`, cell size `dξ`,
cell state `U`, and cell velocities `vCurr` and `vNext`. -/
def firstOrderStep (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) : ℝ × ℝ × ℝ :=
  U - (dτ / dξ) • (firstOrderFlux vNext - firstOrderFlux vCurr)

/-- Definitional expansion of `firstOrderStep`. -/
theorem firstOrderStep_def (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) :
    firstOrderStep dτ dξ U vCurr vNext =
      U - (dτ / dξ) • (firstOrderFlux vNext - firstOrderFlux vCurr) := by rfl

/-- Component evaluation of `firstOrderStep`. -/
@[simp, grind =] lemma firstOrderStep_apply (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) :
    firstOrderStep dτ dξ U vCurr vNext =
      (U.1, U.2.1, U.2.2 + (dτ / dξ) * (vNext - vCurr)) := by
  rw [firstOrderStep_def, firstOrderFlux_def, firstOrderFlux_def]
  ext <;> simp
  ring

/-- The first component `(Jφ)` is preserved by `firstOrderStep`. -/
lemma firstOrderStep_fst (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) :
    (firstOrderStep dτ dξ U vCurr vNext).1 = U.1 := by simp

/-- The second component `(Jy)` is preserved by `firstOrderStep`. -/
lemma firstOrderStep_two_one (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) :
    (firstOrderStep dτ dξ U vCurr vNext).2.1 = U.2.1 := by simp

/-- Jacobian determinant update under `firstOrderStep`. -/
lemma curvJ_firstOrderStep (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) :
    curvJ (firstOrderStep dτ dξ U vCurr vNext) =
      curvJ U + (dτ / dξ) * (vNext - vCurr) := by
  rw [firstOrderStep_apply, curvJ_mk, curvJ_def]

/-- The Riemann invariant `k = (Jy) / (Jφ)` is preserved by `firstOrderStep`. -/
lemma curvK_firstOrderStep (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) :
    curvK (firstOrderStep dτ dξ U vCurr vNext) = curvK U := by
  rw [firstOrderStep_apply, curvK_mk, curvK_def]

/-- Updated physical density `φ^{n+1} = (Jφ)^n / J^{n+1}` under `firstOrderStep`. -/
lemma curvPhi_firstOrderStep (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) :
    curvPhi (firstOrderStep dτ dξ U vCurr vNext) =
      U.1 / (curvJ U + (dτ / dξ) * (vNext - vCurr)) := by
  rw [curvPhi_def, firstOrderStep_fst, ← curvJ_def, curvJ_firstOrderStep]

private lemma fst_eq_curvJ_mul_curvPhi {U : ℝ × ℝ × ℝ} (hJ : curvJ U ≠ 0) :
    U.1 = curvJ U * curvPhi U := by
  rw [curvJ_def] at hJ
  rw [curvPhi_def, curvJ_def]
  exact (mul_div_cancel₀ U.1 hJ).symm

/-! ### 2. CFL Condition for `Ω₁` -/

/-- Upper time-step bound `Δτ*` guaranteeing `U^{n+1} ∈ Ω₁`. -/
def deltaTauStar (dξ ε : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) : WithTop ℝ :=
  if vNext < vCurr then
    ↑(dξ / (vCurr - vNext) * min (curvJ U - ε) (curvJ U * (1 - curvPhi U)))
  else ⊤

/-- Definitional expansion of `deltaTauStar`. -/
theorem deltaTauStar_def (dξ ε : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) :
    deltaTauStar dξ ε U vCurr vNext =
      if vNext < vCurr then
        ↑(dξ / (vCurr - vNext) * min (curvJ U - ε) (curvJ U * (1 - curvPhi U)))
      else ⊤ := by rfl

/-- Evaluation of `deltaTauStar`. -/
@[simp, grind =] lemma deltaTauStar_apply (dξ ε : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) :
    deltaTauStar dξ ε U vCurr vNext =
      if vNext < vCurr then
        ↑(dξ / (vCurr - vNext) * min (curvJ U - ε) (curvJ U * (1 - curvPhi U)))
      else ⊤ := by rfl

/-- Value of `deltaTauStar` when `vNext < vCurr`. -/
lemma deltaTauStar_of_lt {dξ ε : ℝ} {U : ℝ × ℝ × ℝ} {vCurr vNext : ℝ}
    (hv : vNext < vCurr) :
    deltaTauStar dξ ε U vCurr vNext =
      ↑(dξ / (vCurr - vNext) * min (curvJ U - ε) (curvJ U * (1 - curvPhi U))) := by
  rw [deltaTauStar_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

/-- Value of `deltaTauStar` when `vCurr ≤ vNext`. -/
lemma deltaTauStar_of_le {dξ ε : ℝ} {U : ℝ × ℝ × ℝ} {vCurr vNext : ℝ}
    (hv : vCurr ≤ vNext) :
    deltaTauStar dξ ε U vCurr vNext = ⊤ := by
  rw [deltaTauStar_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hv)

/-- Sharp necessary and sufficient time-step condition for preserving `Ω₁`. -/
theorem firstOrderStep_mem_omega1_iff {ε kMin kMax dξ dτ : ℝ}
    (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega1 ε kMin kMax) (vCurr vNext : ℝ) :
    firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax ↔
      (dτ : WithTop ℝ) < deltaTauStar dξ ε U vCurr vNext := by
  have hU1pos : 0 < U.1 := fst_pos_of_mem_omega1 hε hU
  rw [mem_omega1_iff] at hU
  rcases hU with ⟨hJε, ⟨_, hφ1⟩, hk⟩
  have hJ : 0 < curvJ U := hε.trans_lt hJε
  have hU1 : U.1 = curvJ U * curvPhi U := fst_eq_curvJ_mul_curvPhi hJ.ne'
  rw [mem_omega1_iff, curvK_firstOrderStep, curvPhi_firstOrderStep, curvJ_firstOrderStep]
  have hmin :
      ε < curvJ U + dτ / dξ * (vNext - vCurr) ∧
        U.1 / (curvJ U + dτ / dξ * (vNext - vCurr)) < 1 ↔
        dτ / dξ * (vCurr - vNext) < min (curvJ U - ε) (curvJ U * (1 - curvPhi U)) := by
    constructor
    · rintro ⟨h1, h2⟩
      have hJ' : 0 < curvJ U + dτ / dξ * (vNext - vCurr) := hε.trans_lt h1
      rw [div_lt_one hJ', hU1] at h2
      exact lt_min (by linarith) (by linarith)
    · intro hlt
      have hlt1 : dτ / dξ * (vCurr - vNext) < curvJ U - ε := lt_of_lt_of_le hlt (min_le_left _ _)
      have hlt2 : dτ / dξ * (vCurr - vNext) < curvJ U * (1 - curvPhi U) :=
        lt_of_lt_of_le hlt (min_le_right _ _)
      have h1 : ε < curvJ U + dτ / dξ * (vNext - vCurr) := by linarith
      have hJ' : 0 < curvJ U + dτ / dξ * (vNext - vCurr) := hε.trans_lt h1
      refine ⟨h1, ?_⟩
      rw [div_lt_one hJ', hU1]
      linarith
  have hcond :
      dτ / dξ * (vCurr - vNext) < min (curvJ U - ε) (curvJ U * (1 - curvPhi U)) ↔
        (dτ : WithTop ℝ) < deltaTauStar dξ ε U vCurr vNext := by
    by_cases hv : vNext < vCurr
    · rw [deltaTauStar_of_lt hv, WithTop.coe_lt_coe]
      have hdv : 0 < vCurr - vNext := sub_pos.mpr hv
      have h1 : dτ / dξ * (vCurr - vNext) = dτ * ((vCurr - vNext) / dξ) := by ring
      have h2 : min (curvJ U - ε) (curvJ U * (1 - curvPhi U)) / ((vCurr - vNext) / dξ) =
          dξ / (vCurr - vNext) * min (curvJ U - ε) (curvJ U * (1 - curvPhi U)) := by
        field_simp [hdξ.ne', hdv.ne']
      rw [h1, ← lt_div_iff₀ (div_pos hdv hdξ), h2]
    · have hvle : vCurr ≤ vNext := not_lt.mp hv
      rw [deltaTauStar_of_le hvle]
      have hlhs : dτ / dξ * (vCurr - vNext) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_pos hdτ hdξ).le (sub_nonpos.mpr hvle)
      have hrhs : 0 < min (curvJ U - ε) (curvJ U * (1 - curvPhi U)) :=
        lt_min (sub_pos.mpr hJε) (mul_pos hJ (sub_pos.mpr hφ1))
      exact ⟨fun _ ↦ WithTop.coe_lt_top dτ, fun _ ↦ hlhs.trans_lt hrhs⟩
  constructor
  · rintro ⟨h1, ⟨_, h2⟩, _⟩
    exact hcond.mp (hmin.mp ⟨h1, h2⟩)
  · intro hlt
    obtain ⟨h1, h2⟩ := hmin.mpr (hcond.mpr hlt)
    have hJ' : 0 < curvJ U + dτ / dξ * (vNext - vCurr) := hε.trans_lt h1
    exact ⟨h1, ⟨div_pos hU1pos hJ', h2⟩, hk⟩

/-- Bound preservation of `Ω₁` under `0 < dτ < deltaTauStar`. -/
theorem firstOrderStep_mem_omega1 {ε kMin kMax dξ dτ : ℝ}
    (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega1 ε kMin kMax) {vCurr vNext : ℝ}
    (hdt : (dτ : WithTop ℝ) < deltaTauStar dξ ε U vCurr vNext) :
    firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax :=
  (firstOrderStep_mem_omega1_iff hε hdξ hdτ hU vCurr vNext).mpr hdt

private lemma div_mul_le_iff_le_mul_div {dτ dξ A B : ℝ} (hdξ : 0 < dξ) (hA : 0 < A) :
    dτ / dξ * A ≤ B ↔ dτ ≤ dξ * B / A := by
  rw [le_div_iff₀ hA]
  constructor <;> intro h
  · calc dτ * A = dξ * (dτ / dξ * A) := by field_simp [hdξ.ne']
      _ ≤ dξ * B := mul_le_mul_of_nonneg_left h hdξ.le
  · calc dτ / dξ * A = dξ⁻¹ * (dτ * A) := by field_simp [hdξ.ne']
      _ ≤ dξ⁻¹ * (dξ * B) := mul_le_mul_of_nonneg_left h (inv_pos.mpr hdξ).le
      _ = B := by field_simp [hdξ.ne']

private lemma le_curvPhi_firstOrderStep_of_le {ε kMin kMax dξ dτ : ℝ}
    (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega1 ε kMin kMax) {vCurr vNext c : ℝ}
    (hU' : firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax)
    (hcpos : 0 < c) (hc : c ≤ curvPhi U) (hv : vNext ≤ vCurr) :
    c ≤ curvPhi (firstOrderStep dτ dξ U vCurr vNext) := by
  have hJ : 0 < curvJ U := curvJ_pos_of_mem_omega1 hε hU
  have hJ' : 0 < curvJ (firstOrderStep dτ dξ U vCurr vNext) := curvJ_pos_of_mem_omega1 hε hU'
  rw [curvJ_firstOrderStep] at hJ'
  rw [curvPhi_firstOrderStep, le_div_iff₀ hJ', fst_eq_curvJ_mul_curvPhi hJ.ne']
  have hle : dτ / dξ * (c * (vNext - vCurr)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_pos hdτ hdξ).le
      (mul_nonpos_of_nonneg_of_nonpos hcpos.le (sub_nonpos.mpr hv))
  nlinarith

private lemma le_curvPhi_firstOrderStep_iff {ε kMin kMax dξ dτ : ℝ}
    (hε : 0 ≤ ε) (hdξ : 0 < dξ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega1 ε kMin kMax) {vCurr vNext c : ℝ}
    (hU' : firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax)
    (hcpos : 0 < c) (hv : vCurr < vNext) :
    c ≤ curvPhi (firstOrderStep dτ dξ U vCurr vNext) ↔
      dτ ≤ dξ * curvJ U * (curvPhi U - c) / (c * (vNext - vCurr)) := by
  have hJ : 0 < curvJ U := curvJ_pos_of_mem_omega1 hε hU
  have hJ' : 0 < curvJ (firstOrderStep dτ dξ U vCurr vNext) := curvJ_pos_of_mem_omega1 hε hU'
  rw [curvJ_firstOrderStep] at hJ'
  rw [curvPhi_firstOrderStep, le_div_iff₀ hJ', fst_eq_curvJ_mul_curvPhi hJ.ne']
  have h1 : c * (curvJ U + dτ / dξ * (vNext - vCurr)) ≤ curvJ U * curvPhi U ↔
      dτ / dξ * (c * (vNext - vCurr)) ≤ curvJ U * (curvPhi U - c) := by
    constructor <;> intro h <;> linarith
  rw [h1, div_mul_le_iff_le_mul_div hdξ (mul_pos hcpos (sub_pos.mpr hv)), mul_assoc]

private lemma curvPhi_firstOrderStep_le_of_le {ε kMin kMax dξ dτ : ℝ}
    (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega1 ε kMin kMax) {vCurr vNext C : ℝ}
    (hU' : firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax)
    (hCpos : 0 < C) (hC : curvPhi U ≤ C) (hv : vCurr ≤ vNext) :
    curvPhi (firstOrderStep dτ dξ U vCurr vNext) ≤ C := by
  have hJ : 0 < curvJ U := curvJ_pos_of_mem_omega1 hε hU
  have hJ' : 0 < curvJ (firstOrderStep dτ dξ U vCurr vNext) := curvJ_pos_of_mem_omega1 hε hU'
  rw [curvJ_firstOrderStep] at hJ'
  rw [curvPhi_firstOrderStep, div_le_iff₀ hJ', fst_eq_curvJ_mul_curvPhi hJ.ne']
  have hge : 0 ≤ dτ / dξ * (C * (vNext - vCurr)) :=
    mul_nonneg (div_pos hdτ hdξ).le (mul_nonneg hCpos.le (sub_nonneg.mpr hv))
  nlinarith

private lemma curvPhi_firstOrderStep_le_iff {ε kMin kMax dξ dτ : ℝ}
    (hε : 0 ≤ ε) (hdξ : 0 < dξ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega1 ε kMin kMax) {vCurr vNext C : ℝ}
    (hU' : firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax)
    (hCpos : 0 < C) (hv : vNext < vCurr) :
    curvPhi (firstOrderStep dτ dξ U vCurr vNext) ≤ C ↔
      dτ ≤ dξ * curvJ U * (C - curvPhi U) / (C * (vCurr - vNext)) := by
  have hJ : 0 < curvJ U := curvJ_pos_of_mem_omega1 hε hU
  have hJ' : 0 < curvJ (firstOrderStep dτ dξ U vCurr vNext) := curvJ_pos_of_mem_omega1 hε hU'
  rw [curvJ_firstOrderStep] at hJ'
  rw [curvPhi_firstOrderStep, div_le_iff₀ hJ', fst_eq_curvJ_mul_curvPhi hJ.ne']
  have h1 : curvJ U * curvPhi U ≤ C * (curvJ U + dτ / dξ * (vNext - vCurr)) ↔
      dτ / dξ * (C * (vCurr - vNext)) ≤ curvJ U * (C - curvPhi U) := by
    constructor <;> intro h <;> linarith
  rw [h1, div_mul_le_iff_le_mul_div hdξ (mul_pos hCpos (sub_pos.mpr hv)), mul_assoc]

private lemma firstOrderStep_mem_omega_iff_of_phiBounds
    {M : TempleLaw} {ε kMin kMax vMin vMax dξ dτ : ℝ}
    (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    {U : ℝ × ℝ × ℝ} (hU1 : U ∈ omega1 ε kMin kMax)
    {vCurr vNext : ℝ} {P : Prop} [Decidable P]
    {phiCheck phiHat : ℝ}
    (hCheck_pos : P → 0 < phiCheck) (hCheck_le : P → phiCheck ≤ curvPhi U)
    (hHat_pos : 0 < phiHat) (h_le_Hat : curvPhi U ≤ phiHat)
    (hUpper_notP : ¬P → firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax →
      curvV M (firstOrderStep dτ dξ U vCurr vNext) ≤ vMax)
    (hUpper_P : P → firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax →
      (curvV M (firstOrderStep dτ dξ U vCurr vNext) ≤ vMax ↔
        phiCheck ≤ curvPhi (firstOrderStep dτ dξ U vCurr vNext)))
    (hLower : firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax →
      (vMin ≤ curvV M (firstOrderStep dτ dξ U vCurr vNext) ↔
        curvPhi (firstOrderStep dτ dξ U vCurr vNext) ≤ phiHat)) :
    firstOrderStep dτ dξ U vCurr vNext ∈ omega M ε kMin kMax vMin vMax ↔
      (dτ : WithTop ℝ) < deltaTauStar dξ ε U vCurr vNext ∧
        (dτ : WithTop ℝ) ≤
          if vCurr < vNext ∧ P then
            ↑(dξ * curvJ U * (curvPhi U - phiCheck) / (phiCheck * (vNext - vCurr)))
          else if vNext < vCurr then
            ↑(dξ * curvJ U * (phiHat - curvPhi U) / (phiHat * (vCurr - vNext)))
          else ⊤ := by
  set U' := firstOrderStep dτ dξ U vCurr vNext
  have hUp (hU'1 : U' ∈ omega1 ε kMin kMax) :
      curvV M U' ≤ vMax ↔
        (vCurr < vNext ∧ P →
          dτ ≤ dξ * curvJ U * (curvPhi U - phiCheck) / (phiCheck * (vNext - vCurr))) := by
    by_cases hP : P
    · rw [hUpper_P hP hU'1]
      by_cases hv : vCurr < vNext
      · simp only [hv, hP, and_self, forall_true_left]
        exact le_curvPhi_firstOrderStep_iff hε hdξ hU1 hU'1 (hCheck_pos hP) hv
      · have hle : vNext ≤ vCurr := not_lt.mp hv
        simp only [hv, false_and, IsEmpty.forall_iff, iff_true]
        exact le_curvPhi_firstOrderStep_of_le hε hdξ hdτ hU1 hU'1
          (hCheck_pos hP) (hCheck_le hP) hle
    · simp only [hP, and_false, IsEmpty.forall_iff, iff_true]
      exact hUpper_notP hP hU'1
  have hLo (hU'1 : U' ∈ omega1 ε kMin kMax) :
      vMin ≤ curvV M U' ↔
        (vNext < vCurr →
          dτ ≤ dξ * curvJ U * (phiHat - curvPhi U) / (phiHat * (vCurr - vNext))) := by
    rw [hLower hU'1]
    by_cases hv : vNext < vCurr
    · simp only [hv, forall_true_left]
      exact curvPhi_firstOrderStep_le_iff hε hdξ hU1 hU'1 hHat_pos hv
    · have hle : vCurr ≤ vNext := not_lt.mp hv
      simp only [hv, IsEmpty.forall_iff, iff_true]
      exact curvPhi_firstOrderStep_le_of_le hε hdξ hdτ hU1 hU'1 hHat_pos h_le_Hat hle
  constructor
  · intro hU'
    have hU'1 : U' ∈ omega1 ε kMin kMax := omega_subset_omega1 M ε kMin kMax vMin vMax hU'
    have hdt1 := (firstOrderStep_mem_omega1_iff hε hdξ hdτ hU1 vCurr vNext).mp hU'1
    refine ⟨hdt1, ?_⟩
    rw [mem_omega_iff] at hU'
    have h1 := (hUp hU'1).mp hU'.2.2.2.2
    have h2 := (hLo hU'1).mp hU'.2.2.2.1
    split_ifs with ha hb
    · rw [WithTop.coe_le_coe]
      exact h1 ha
    · rw [WithTop.coe_le_coe]
      exact h2 hb
    · exact le_top
  · rintro ⟨hdt1, hdt2⟩
    have hU'1 : U' ∈ omega1 ε kMin kMax := firstOrderStep_mem_omega1 hε hdξ hdτ hU1 hdt1
    have h1 : curvV M U' ≤ vMax := (hUp hU'1).mpr fun ha ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, WithTop.coe_le_coe] at hdt2
      exact hdt2
    have h2 : vMin ≤ curvV M U' := (hLo hU'1).mpr fun hb ↦ by
      have ha : ¬(vCurr < vNext ∧ P) := fun h ↦ absurd hb (not_lt.mpr h.1.le)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha,
        ite_eq_left_iff.mpr fun h ↦ absurd hb h, WithTop.coe_le_coe] at hdt2
      exact hdt2
    rw [mem_omega1_iff] at hU'1
    rw [mem_omega_iff]
    exact ⟨hU'1.1, hU'1.2.1, hU'1.2.2, ⟨h2, h1⟩⟩

/-! ### 3. ARZ Model with `γ > 0` -/

/-- Lower density threshold `\check{\phi}` for the ARZ model with `γ > 0`. -/
def phiCheckARZPos (vRef γ k vMax : ℝ) : ℝ := ((γ / vRef) * (k - vMax)) ^ (1 / γ)

/-- Definitional expansion of `phiCheckARZPos`. -/
theorem phiCheckARZPos_def (vRef γ k vMax : ℝ) :
    phiCheckARZPos vRef γ k vMax = ((γ / vRef) * (k - vMax)) ^ (1 / γ) := by rfl

/-- Evaluation of `phiCheckARZPos`. -/
@[simp, grind =] lemma phiCheckARZPos_apply (vRef γ k vMax : ℝ) :
    phiCheckARZPos vRef γ k vMax = ((γ / vRef) * (k - vMax)) ^ (1 / γ) := by rfl

/-- Upper density threshold `\hat{\phi}` for the ARZ model with `γ > 0`. -/
def phiHatARZPos (vRef γ k vMin : ℝ) : ℝ := ((γ / vRef) * (k - vMin)) ^ (1 / γ)

/-- Definitional expansion of `phiHatARZPos`. -/
theorem phiHatARZPos_def (vRef γ k vMin : ℝ) :
    phiHatARZPos vRef γ k vMin = ((γ / vRef) * (k - vMin)) ^ (1 / γ) := by rfl

/-- Evaluation of `phiHatARZPos`. -/
@[simp, grind =] lemma phiHatARZPos_apply (vRef γ k vMin : ℝ) :
    phiHatARZPos vRef γ k vMin = ((γ / vRef) * (k - vMin)) ^ (1 / γ) := by rfl

/-- Velocity time-step bound `Δτ**` for the ARZ model with `γ > 0`. -/
def deltaTauDoubleStarARZPos (vRef γ dξ : ℝ) (U : ℝ × ℝ × ℝ)
    (vMax vMin vCurr vNext : ℝ) : WithTop ℝ :=
  if vCurr < vNext ∧ vMax < curvK U then
    ↑(dξ * curvJ U * (curvPhi U - phiCheckARZPos vRef γ (curvK U) vMax) /
      (phiCheckARZPos vRef γ (curvK U) vMax * (vNext - vCurr)))
  else if vNext < vCurr then
    ↑(dξ * curvJ U * (phiHatARZPos vRef γ (curvK U) vMin - curvPhi U) /
      (phiHatARZPos vRef γ (curvK U) vMin * (vCurr - vNext)))
  else ⊤

/-- Definitional expansion of `deltaTauDoubleStarARZPos`. -/
theorem deltaTauDoubleStarARZPos_def (vRef γ dξ : ℝ) (U : ℝ × ℝ × ℝ)
    (vMax vMin vCurr vNext : ℝ) :
    deltaTauDoubleStarARZPos vRef γ dξ U vMax vMin vCurr vNext =
      if vCurr < vNext ∧ vMax < curvK U then
        ↑(dξ * curvJ U * (curvPhi U - phiCheckARZPos vRef γ (curvK U) vMax) /
          (phiCheckARZPos vRef γ (curvK U) vMax * (vNext - vCurr)))
      else if vNext < vCurr then
        ↑(dξ * curvJ U * (phiHatARZPos vRef γ (curvK U) vMin - curvPhi U) /
          (phiHatARZPos vRef γ (curvK U) vMin * (vCurr - vNext)))
      else ⊤ := by rfl

/-- Evaluation of `deltaTauDoubleStarARZPos`. -/
@[simp, grind =] lemma deltaTauDoubleStarARZPos_apply (vRef γ dξ : ℝ) (U : ℝ × ℝ × ℝ)
    (vMax vMin vCurr vNext : ℝ) :
    deltaTauDoubleStarARZPos vRef γ dξ U vMax vMin vCurr vNext =
      if vCurr < vNext ∧ vMax < curvK U then
        ↑(dξ * curvJ U * (curvPhi U - phiCheckARZPos vRef γ (curvK U) vMax) /
          (phiCheckARZPos vRef γ (curvK U) vMax * (vNext - vCurr)))
      else if vNext < vCurr then
        ↑(dξ * curvJ U * (phiHatARZPos vRef γ (curvK U) vMin - curvPhi U) /
          (phiHatARZPos vRef γ (curvK U) vMin * (vCurr - vNext)))
      else ⊤ := by rfl

private lemma curvV_arzPos_eq {vRef γ : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ)
    {U : ℝ × ℝ × ℝ} (hJ : curvJ U ≠ 0) :
    curvV (arzPosLaw vRef γ hvRef hγ) U =
      curvK U - (vRef / γ) * (curvPhi U) ^ γ := by
  rw [curvV_def, arzPosLaw_vFn, curvY_div_curvPhi hJ]

private lemma rpow_le_rpow_one_div_iff {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 < γ) :
    a ≤ b ^ γ ↔ a ^ (1 / γ) ≤ b := by
  have h1γ : 0 < 1 / γ := one_div_pos.mpr hγ
  constructor <;> intro h
  · calc a ^ (1 / γ) ≤ (b ^ γ) ^ (1 / γ) := Real.rpow_le_rpow ha h h1γ.le
      _ = b := by rw [one_div]; exact Real.rpow_rpow_inv hb hγ.ne'
  · calc a = (a ^ (1 / γ)) ^ γ := by rw [one_div]; exact (Real.rpow_inv_rpow ha hγ.ne').symm
      _ ≤ b ^ γ := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hγ.le

private lemma rpow_one_div_le_rpow_iff {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 < γ) :
    a ^ γ ≤ b ↔ a ≤ b ^ (1 / γ) := by
  have h1γ : 0 < 1 / γ := one_div_pos.mpr hγ
  constructor <;> intro h
  · calc a = (a ^ γ) ^ (1 / γ) := by rw [one_div]; exact (Real.rpow_rpow_inv ha hγ.ne').symm
      _ ≤ b ^ (1 / γ) := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h h1γ.le
  · calc a ^ γ ≤ (b ^ (1 / γ)) ^ γ := Real.rpow_le_rpow ha h hγ.le
      _ = b := by rw [one_div]; exact Real.rpow_inv_rpow hb hγ.ne'

private lemma sub_mul_le_iff_le_div_mul {vRef γ k p v : ℝ}
    (hvRef : 0 < vRef) (hγ : 0 < γ) :
    k - (vRef / γ) * p ≤ v ↔ (γ / vRef) * (k - v) ≤ p := by
  constructor <;> intro h
  · calc (γ / vRef) * (k - v) ≤ (γ / vRef) * ((vRef / γ) * p) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_pos hγ hvRef).le
      _ = p := by field_simp [hvRef.ne', hγ.ne']
  · have h1 : (vRef / γ) * ((γ / vRef) * (k - v)) ≤ (vRef / γ) * p :=
      mul_le_mul_of_nonneg_left h (div_pos hvRef hγ).le
    have h2 : (vRef / γ) * ((γ / vRef) * (k - v)) = k - v := by field_simp [hvRef.ne', hγ.ne']
    linarith

private lemma le_sub_mul_iff_mul_div_le {vRef γ k p v : ℝ}
    (hvRef : 0 < vRef) (hγ : 0 < γ) :
    v ≤ k - (vRef / γ) * p ↔ p ≤ (γ / vRef) * (k - v) := by
  constructor <;> intro h
  · calc p = (γ / vRef) * ((vRef / γ) * p) := by field_simp [hvRef.ne', hγ.ne']
      _ ≤ (γ / vRef) * (k - v) := mul_le_mul_of_nonneg_left (by linarith) (div_pos hγ hvRef).le
  · have h1 : (vRef / γ) * p ≤ (vRef / γ) * ((γ / vRef) * (k - v)) :=
      mul_le_mul_of_nonneg_left h (div_pos hvRef hγ).le
    have h2 : (vRef / γ) * ((γ / vRef) * (k - v)) = k - v := by field_simp [hvRef.ne', hγ.ne']
    linarith

/-- Sharp necessary and sufficient CFL condition for preserving `Ω` in the ARZ model (`γ > 0`). -/
theorem firstOrderStep_arzPos_mem_omega_iff {vRef γ ε kMin kMax vMin vMax dξ dτ : ℝ}
    (hvRef : 0 < vRef) (hγ : 0 < γ) (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega (arzPosLaw vRef γ hvRef hγ) ε kMin kMax vMin vMax)
    {vCurr vNext : ℝ} (hvCurr : vCurr = curvV (arzPosLaw vRef γ hvRef hγ) U) :
    firstOrderStep dτ dξ U vCurr vNext ∈
        omega (arzPosLaw vRef γ hvRef hγ) ε kMin kMax vMin vMax ↔
      (dτ : WithTop ℝ) < deltaTauStar dξ ε U vCurr vNext ∧
        (dτ : WithTop ℝ) ≤ deltaTauDoubleStarARZPos vRef γ dξ U vMax vMin vCurr vNext := by
  set M := arzPosLaw vRef γ hvRef hγ
  have hU1 : U ∈ omega1 ε kMin kMax := omega_subset_omega1 M ε kMin kMax vMin vMax hU
  have hJ : 0 < curvJ U := curvJ_pos_of_mem_omega1 hε hU1
  have hφ0 : 0 < curvPhi U := ((mem_omega1_iff _ _ _ _).mp hU1).2.1.1
  rw [mem_omega_iff] at hU
  have hvBnd : vCurr ∈ Icc vMin vMax := hvCurr ▸ hU.2.2.2
  have hvEq : vCurr = curvK U - (vRef / γ) * (curvPhi U) ^ γ := by
    rw [hvCurr, curvV_arzPos_eq hvRef hγ hJ.ne']
  have hvg : 0 < vRef / γ := div_pos hvRef hγ
  have hgv : 0 < γ / vRef := div_pos hγ hvRef
  have hk_pow : (curvPhi U) ^ γ = (γ / vRef) * (curvK U - vCurr) := by
    rw [hvEq]; field_simp [hvRef.ne', hγ.ne']; ring
  have hvMin_lt_k : vMin < curvK U := by
    have hterm : 0 < (vRef / γ) * (curvPhi U) ^ γ := mul_pos hvg (Real.rpow_pos_of_pos hφ0 γ)
    linarith [hvBnd.1]
  have hhat_arg : 0 < (γ / vRef) * (curvK U - vMin) := mul_pos hgv (sub_pos.mpr hvMin_lt_k)
  have hHat_pos : 0 < phiHatARZPos vRef γ (curvK U) vMin := by
    rw [phiHatARZPos_def]; exact Real.rpow_pos_of_pos hhat_arg _
  have hphi_le_Hat : curvPhi U ≤ phiHatARZPos vRef γ (curvK U) vMin := by
    rw [phiHatARZPos_def, ← rpow_one_div_le_rpow_iff hφ0.le hhat_arg.le hγ, hk_pow]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hvBnd.1 _) hgv.le
  rw [deltaTauDoubleStarARZPos_def]
  refine firstOrderStep_mem_omega_iff_of_phiBounds hε hdξ hdτ hU1
    (fun hk ↦ ?_) (fun hk ↦ ?_) hHat_pos hphi_le_Hat (fun hk hU'1 ↦ ?_)
    (fun hk hU'1 ↦ ?_) (fun hU'1 ↦ ?_)
  · rw [phiCheckARZPos_def]
    exact Real.rpow_pos_of_pos (mul_pos hgv (sub_pos.mpr hk)) _
  · rw [phiCheckARZPos_def, ← rpow_le_rpow_one_div_iff
      (mul_pos hgv (sub_pos.mpr hk)).le hφ0.le hγ, hk_pow]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hvBnd.2 _) hgv.le
  · have hk' : curvK U ≤ vMax := not_lt.mp hk
    have hJ' : 0 < curvJ (firstOrderStep dτ dξ U vCurr vNext) := curvJ_pos_of_mem_omega1 hε hU'1
    have hφ'0 : 0 < curvPhi (firstOrderStep dτ dξ U vCurr vNext) :=
      ((mem_omega1_iff _ _ _ _).mp hU'1).2.1.1
    rw [curvV_arzPos_eq hvRef hγ hJ'.ne', curvK_firstOrderStep]
    have hterm : 0 < (vRef / γ) * (curvPhi (firstOrderStep dτ dξ U vCurr vNext)) ^ γ :=
      mul_pos hvg (Real.rpow_pos_of_pos hφ'0 γ)
    linarith
  · have hJ' : 0 < curvJ (firstOrderStep dτ dξ U vCurr vNext) := curvJ_pos_of_mem_omega1 hε hU'1
    have hφ'0 : 0 < curvPhi (firstOrderStep dτ dξ U vCurr vNext) :=
      ((mem_omega1_iff _ _ _ _).mp hU'1).2.1.1
    rw [curvV_arzPos_eq hvRef hγ hJ'.ne', curvK_firstOrderStep, phiCheckARZPos_def,
      sub_mul_le_iff_le_div_mul hvRef hγ,
      rpow_le_rpow_one_div_iff (mul_pos hgv (sub_pos.mpr hk)).le hφ'0.le hγ]
  · have hJ' : 0 < curvJ (firstOrderStep dτ dξ U vCurr vNext) := curvJ_pos_of_mem_omega1 hε hU'1
    have hφ'0 : 0 < curvPhi (firstOrderStep dτ dξ U vCurr vNext) :=
      ((mem_omega1_iff _ _ _ _).mp hU'1).2.1.1
    rw [curvV_arzPos_eq hvRef hγ hJ'.ne', curvK_firstOrderStep, phiHatARZPos_def,
      le_sub_mul_iff_mul_div_le hvRef hγ, rpow_one_div_le_rpow_iff hφ'0.le hhat_arg.le hγ]

/-- Bound preservation of `Ω` for the ARZ model (`γ > 0`) under
`0 < dτ < min Δτ* Δτ**`. -/
theorem firstOrderStep_arzPos_mem_omega {vRef γ ε kMin kMax vMin vMax dξ dτ : ℝ}
    (hvRef : 0 < vRef) (hγ : 0 < γ) (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega (arzPosLaw vRef γ hvRef hγ) ε kMin kMax vMin vMax)
    {vCurr vNext : ℝ} (hvCurr : vCurr = curvV (arzPosLaw vRef γ hvRef hγ) U)
    (hdt : (dτ : WithTop ℝ) <
      min (deltaTauStar dξ ε U vCurr vNext)
        (deltaTauDoubleStarARZPos vRef γ dξ U vMax vMin vCurr vNext)) :
    firstOrderStep dτ dξ U vCurr vNext ∈
      omega (arzPosLaw vRef γ hvRef hγ) ε kMin kMax vMin vMax := by
  rw [lt_min_iff] at hdt
  exact (firstOrderStep_arzPos_mem_omega_iff hvRef hγ hε hdξ hdτ hU hvCurr).mpr
    ⟨hdt.1, hdt.2.le⟩

/-! ### 4. Sedimentation Model -/

/-- Lower density threshold `\check{\phi}` for the sedimentation model. -/
def phiCheckSed (vMax k : ℝ) : ℝ := 1 - Real.sqrt (vMax / k)

/-- Definitional expansion of `phiCheckSed`. -/
theorem phiCheckSed_def (vMax k : ℝ) :
    phiCheckSed vMax k = 1 - Real.sqrt (vMax / k) := by rfl

/-- Evaluation of `phiCheckSed`. -/
@[simp, grind =] lemma phiCheckSed_apply (vMax k : ℝ) :
    phiCheckSed vMax k = 1 - Real.sqrt (vMax / k) := by rfl

/-- Upper density threshold `\hat{\phi}` for the sedimentation model. -/
def phiHatSed (vMin k : ℝ) : ℝ := 1 - Real.sqrt (vMin / k)

/-- Definitional expansion of `phiHatSed`. -/
theorem phiHatSed_def (vMin k : ℝ) :
    phiHatSed vMin k = 1 - Real.sqrt (vMin / k) := by rfl

/-- Evaluation of `phiHatSed`. -/
@[simp, grind =] lemma phiHatSed_apply (vMin k : ℝ) :
    phiHatSed vMin k = 1 - Real.sqrt (vMin / k) := by rfl

/-- Velocity time-step bound `Δτ**` for the sedimentation model. -/
def deltaTauDoubleStarSed (dξ : ℝ) (U : ℝ × ℝ × ℝ)
    (vMax vMin vCurr vNext : ℝ) : WithTop ℝ :=
  if vCurr < vNext ∧ vMax < curvK U then
    ↑(dξ * curvJ U * (curvPhi U - phiCheckSed vMax (curvK U)) /
      (phiCheckSed vMax (curvK U) * (vNext - vCurr)))
  else if vNext < vCurr then
    ↑(dξ * curvJ U * (phiHatSed vMin (curvK U) - curvPhi U) /
      (phiHatSed vMin (curvK U) * (vCurr - vNext)))
  else ⊤

/-- Definitional expansion of `deltaTauDoubleStarSed`. -/
theorem deltaTauDoubleStarSed_def (dξ : ℝ) (U : ℝ × ℝ × ℝ)
    (vMax vMin vCurr vNext : ℝ) :
    deltaTauDoubleStarSed dξ U vMax vMin vCurr vNext =
      if vCurr < vNext ∧ vMax < curvK U then
        ↑(dξ * curvJ U * (curvPhi U - phiCheckSed vMax (curvK U)) /
          (phiCheckSed vMax (curvK U) * (vNext - vCurr)))
      else if vNext < vCurr then
        ↑(dξ * curvJ U * (phiHatSed vMin (curvK U) - curvPhi U) /
          (phiHatSed vMin (curvK U) * (vCurr - vNext)))
      else ⊤ := by rfl

/-- Evaluation of `deltaTauDoubleStarSed`. -/
@[simp, grind =] lemma deltaTauDoubleStarSed_apply (dξ : ℝ) (U : ℝ × ℝ × ℝ)
    (vMax vMin vCurr vNext : ℝ) :
    deltaTauDoubleStarSed dξ U vMax vMin vCurr vNext =
      if vCurr < vNext ∧ vMax < curvK U then
        ↑(dξ * curvJ U * (curvPhi U - phiCheckSed vMax (curvK U)) /
          (phiCheckSed vMax (curvK U) * (vNext - vCurr)))
      else if vNext < vCurr then
        ↑(dξ * curvJ U * (phiHatSed vMin (curvK U) - curvPhi U) /
          (phiHatSed vMin (curvK U) * (vCurr - vNext)))
      else ⊤ := by rfl

private lemma curvV_sedimentation_eq {U : ℝ × ℝ × ℝ} (hJ : curvJ U ≠ 0) :
    curvV sedimentationLaw U = curvK U * (1 - curvPhi U) ^ 2 := by
  rw [curvV_def, sedimentationLaw_vFn, curvY_div_curvPhi hJ]

/-- Sharp necessary and sufficient CFL condition for preserving `Ω` in the sedimentation model. -/
theorem firstOrderStep_sedimentation_mem_omega_iff {ε kMin kMax vMin vMax dξ dτ : ℝ}
    (hε : 0 ≤ ε) (hvMin : 0 ≤ vMin) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega sedimentationLaw ε kMin kMax vMin vMax)
    {vCurr vNext : ℝ} (hvCurr : vCurr = curvV sedimentationLaw U) :
    firstOrderStep dτ dξ U vCurr vNext ∈ omega sedimentationLaw ε kMin kMax vMin vMax ↔
      (dτ : WithTop ℝ) < deltaTauStar dξ ε U vCurr vNext ∧
        (dτ : WithTop ℝ) ≤ deltaTauDoubleStarSed dξ U vMax vMin vCurr vNext := by
  set U' := firstOrderStep dτ dξ U vCurr vNext
  have hU1 : U ∈ omega1 ε kMin kMax :=
    omega_subset_omega1 sedimentationLaw ε kMin kMax vMin vMax hU
  have hJ : 0 < curvJ U := curvJ_pos_of_mem_omega1 hε hU1
  have hφ0 : 0 < curvPhi U := ((mem_omega1_iff _ _ _ _).mp hU1).2.1.1
  have hφ1 : curvPhi U < 1 := ((mem_omega1_iff _ _ _ _).mp hU1).2.1.2
  rw [mem_omega_iff] at hU
  have hvBnd : vCurr ∈ Icc vMin vMax := hvCurr ▸ hU.2.2.2
  have hvEq : vCurr = curvK U * (1 - curvPhi U) ^ 2 := by
    rw [hvCurr, curvV_sedimentation_eq hJ.ne']
  have h1φ_pos : 0 < 1 - curvPhi U := sub_pos.mpr hφ1
  have hk_nonneg : 0 ≤ curvK U :=
    nonneg_of_mul_nonneg_left (by linarith [hvBnd.1]) (pow_pos h1φ_pos 2)
  rcases hk_nonneg.eq_or_lt with hk0 | hkpos
  · have hvCurr0 : vCurr = 0 := by rw [hvEq, ← hk0, zero_mul]
    have hvMin0 : vMin = 0 := le_antisymm (by linarith [hvBnd.1]) hvMin
    have hvMax0 : 0 ≤ vMax := by linarith [hvBnd.2]
    have hNotLt : ¬(vCurr < vNext ∧ vMax < curvK U) := fun ⟨_, h⟩ ↦ by linarith [hk0, hvMax0]
    have hHat1 : phiHatSed vMin (curvK U) = 1 := by
      rw [phiHatSed_def, hvMin0, zero_div, Real.sqrt_zero, sub_zero]
    constructor
    · intro hU'
      have hU'1 : U' ∈ omega1 ε kMin kMax :=
        omega_subset_omega1 sedimentationLaw ε kMin kMax vMin vMax hU'
      have hdt1 := (firstOrderStep_mem_omega1_iff hε hdξ hdτ hU1 vCurr vNext).mp hU'1
      refine ⟨hdt1, ?_⟩
      rw [deltaTauDoubleStarSed_def, ite_eq_right_iff.mpr fun h ↦ absurd h hNotLt]
      split_ifs with hv
      · rw [WithTop.coe_le_coe, hHat1, one_mul]
        rw [deltaTauStar_of_lt hv, WithTop.coe_lt_coe] at hdt1
        have hle : min (curvJ U - ε) (curvJ U * (1 - curvPhi U)) ≤
            curvJ U * (1 - curvPhi U) := min_le_right _ _
        have hlt2 := hdt1.trans_le
          (mul_le_mul_of_nonneg_left hle (div_pos hdξ (sub_pos.mpr hv)).le)
        calc dτ ≤ dξ / (vCurr - vNext) * (curvJ U * (1 - curvPhi U)) := hlt2.le
          _ = dξ * curvJ U * (1 - curvPhi U) / (vCurr - vNext) := by ring
      · exact le_top
    · rintro ⟨hdt1, _⟩
      have hU'1 : U' ∈ omega1 ε kMin kMax := firstOrderStep_mem_omega1 hε hdξ hdτ hU1 hdt1
      have hJ' : 0 < curvJ U' := curvJ_pos_of_mem_omega1 hε hU'1
      have hv'0 : curvV sedimentationLaw U' = 0 := by
        rw [curvV_sedimentation_eq hJ'.ne', curvK_firstOrderStep, ← hk0, zero_mul]
      rw [mem_omega1_iff] at hU'1
      rw [mem_omega_iff]
      exact ⟨hU'1.1, hU'1.2.1, hU'1.2.2, ⟨by linarith [hvMin0], by linarith [hvMax0]⟩⟩
  · have hvMax_pos : 0 < vMax := by
      have hpos : 0 < curvK U * (1 - curvPhi U) ^ 2 := mul_pos hkpos (pow_pos h1φ_pos 2)
      linarith [hvBnd.2]
    have hvMin_lt_k : vMin < curvK U := by
      have hsq : (1 - curvPhi U) ^ 2 < 1 := by nlinarith
      have hlt : curvK U * (1 - curvPhi U) ^ 2 < curvK U := by nlinarith
      linarith [hvBnd.1]
    have hHat_pos : 0 < phiHatSed vMin (curvK U) := by
      rw [phiHatSed_def, sub_pos, Real.sqrt_lt' one_pos, one_pow, div_lt_one hkpos]
      exact hvMin_lt_k
    have hphi_le_Hat : curvPhi U ≤ phiHatSed vMin (curvK U) := by
      rw [phiHatSed_def]
      have hsq : Real.sqrt (vMin / curvK U) ≤ 1 - curvPhi U := by
        rw [Real.sqrt_le_iff]
        refine ⟨h1φ_pos.le, ?_⟩
        rw [div_le_iff₀ hkpos]
        linarith [hvBnd.1, mul_comm (curvK U) ((1 - curvPhi U) ^ 2)]
      linarith
    rw [deltaTauDoubleStarSed_def]
    refine firstOrderStep_mem_omega_iff_of_phiBounds hε hdξ hdτ hU1
      (fun hk ↦ ?_) (fun hk ↦ ?_) hHat_pos hphi_le_Hat (fun hk hU'1 ↦ ?_)
      (fun hk hU'1 ↦ ?_) (fun hU'1 ↦ ?_)
    · rw [phiCheckSed_def, sub_pos, Real.sqrt_lt' one_pos, one_pow, div_lt_one hkpos]
      exact hk
    · rw [phiCheckSed_def]
      have hsq : 1 - curvPhi U ≤ Real.sqrt (vMax / curvK U) := by
        rw [Real.le_sqrt h1φ_pos.le (div_pos hvMax_pos hkpos).le, le_div_iff₀ hkpos]
        linarith [hvBnd.2, mul_comm (curvK U) ((1 - curvPhi U) ^ 2)]
      linarith
    · have hk' : curvK U ≤ vMax := not_lt.mp hk
      have hJ' : 0 < curvJ U' := curvJ_pos_of_mem_omega1 hε hU'1
      have hφ'0 : 0 < curvPhi U' := ((mem_omega1_iff _ _ _ _).mp hU'1).2.1.1
      have hφ'1 : curvPhi U' < 1 := ((mem_omega1_iff _ _ _ _).mp hU'1).2.1.2
      rw [curvV_sedimentation_eq hJ'.ne', curvK_firstOrderStep]
      have hsq : (1 - curvPhi U') ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · have hJ' : 0 < curvJ U' := curvJ_pos_of_mem_omega1 hε hU'1
      have h1φ' : 0 < 1 - curvPhi U' := sub_pos.mpr ((mem_omega1_iff _ _ _ _).mp hU'1).2.1.2
      rw [curvV_sedimentation_eq hJ'.ne', curvK_firstOrderStep]
      calc curvK U * (1 - curvPhi U') ^ 2 ≤ vMax
          ↔ (1 - curvPhi U') ^ 2 ≤ vMax / curvK U := (le_div_iff₀' hkpos).symm
        _ ↔ 1 - curvPhi U' ≤ Real.sqrt (vMax / curvK U) :=
            (Real.le_sqrt h1φ'.le (div_pos hvMax_pos hkpos).le).symm
        _ ↔ phiCheckSed vMax (curvK U) ≤ curvPhi U' := by
            rw [phiCheckSed_def]; constructor <;> intro h <;> linarith
    · have hJ' : 0 < curvJ U' := curvJ_pos_of_mem_omega1 hε hU'1
      have h1φ' : 0 < 1 - curvPhi U' := sub_pos.mpr ((mem_omega1_iff _ _ _ _).mp hU'1).2.1.2
      rw [curvV_sedimentation_eq hJ'.ne', curvK_firstOrderStep]
      calc vMin ≤ curvK U * (1 - curvPhi U') ^ 2
          ↔ vMin / curvK U ≤ (1 - curvPhi U') ^ 2 := (div_le_iff₀' hkpos).symm
        _ ↔ Real.sqrt (vMin / curvK U) ≤ 1 - curvPhi U' := by
            rw [Real.sqrt_le_iff]; exact ⟨fun h ↦ ⟨h1φ'.le, h⟩, fun h ↦ h.2⟩
        _ ↔ curvPhi U' ≤ phiHatSed vMin (curvK U) := by
            rw [phiHatSed_def]; constructor <;> intro h <;> linarith

/-- Bound preservation of `Ω` for the sedimentation model under
`0 < dτ < min Δτ* Δτ**`. -/
theorem firstOrderStep_sedimentation_mem_omega {ε kMin kMax vMin vMax dξ dτ : ℝ}
    (hε : 0 ≤ ε) (hvMin : 0 ≤ vMin) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega sedimentationLaw ε kMin kMax vMin vMax)
    {vCurr vNext : ℝ} (hvCurr : vCurr = curvV sedimentationLaw U)
    (hdt : (dτ : WithTop ℝ) <
      min (deltaTauStar dξ ε U vCurr vNext)
        (deltaTauDoubleStarSed dξ U vMax vMin vCurr vNext)) :
    firstOrderStep dτ dξ U vCurr vNext ∈ omega sedimentationLaw ε kMin kMax vMin vMax := by
  rw [lt_min_iff] at hdt
  exact (firstOrderStep_sedimentation_mem_omega_iff hε hvMin hdξ hdτ hU hvCurr).mpr
    ⟨hdt.1, hdt.2.le⟩

/-! ### 5. ARZ Model with `γ = 0` -/

/-- Lower density threshold `\check{\phi}` for the ARZ model with `γ = 0`. -/
def phiCheckARZZero (vRef k vMax : ℝ) : ℝ := Real.exp ((k - vMax) / vRef)

/-- Definitional expansion of `phiCheckARZZero`. -/
theorem phiCheckARZZero_def (vRef k vMax : ℝ) :
    phiCheckARZZero vRef k vMax = Real.exp ((k - vMax) / vRef) := by rfl

/-- Evaluation of `phiCheckARZZero`. -/
@[simp, grind =] lemma phiCheckARZZero_apply (vRef k vMax : ℝ) :
    phiCheckARZZero vRef k vMax = Real.exp ((k - vMax) / vRef) := by rfl

/-- Upper density threshold `\hat{\phi}` for the ARZ model with `γ = 0`. -/
def phiHatARZZero (vRef k vMin : ℝ) : ℝ := Real.exp ((k - vMin) / vRef)

/-- Definitional expansion of `phiHatARZZero`. -/
theorem phiHatARZZero_def (vRef k vMin : ℝ) :
    phiHatARZZero vRef k vMin = Real.exp ((k - vMin) / vRef) := by rfl

/-- Evaluation of `phiHatARZZero`. -/
@[simp, grind =] lemma phiHatARZZero_apply (vRef k vMin : ℝ) :
    phiHatARZZero vRef k vMin = Real.exp ((k - vMin) / vRef) := by rfl

/-- Velocity time-step bound `Δτ**` for the ARZ model with `γ = 0`. -/
def deltaTauDoubleStarARZZero (vRef dξ : ℝ) (U : ℝ × ℝ × ℝ)
    (vMax vMin vCurr vNext : ℝ) : WithTop ℝ :=
  if vCurr < vNext then
    ↑(dξ * curvJ U * (curvPhi U - phiCheckARZZero vRef (curvK U) vMax) /
      (phiCheckARZZero vRef (curvK U) vMax * (vNext - vCurr)))
  else if vNext < vCurr then
    ↑(dξ * curvJ U * (phiHatARZZero vRef (curvK U) vMin - curvPhi U) /
      (phiHatARZZero vRef (curvK U) vMin * (vCurr - vNext)))
  else ⊤

/-- Definitional expansion of `deltaTauDoubleStarARZZero`. -/
theorem deltaTauDoubleStarARZZero_def (vRef dξ : ℝ) (U : ℝ × ℝ × ℝ)
    (vMax vMin vCurr vNext : ℝ) :
    deltaTauDoubleStarARZZero vRef dξ U vMax vMin vCurr vNext =
      if vCurr < vNext then
        ↑(dξ * curvJ U * (curvPhi U - phiCheckARZZero vRef (curvK U) vMax) /
          (phiCheckARZZero vRef (curvK U) vMax * (vNext - vCurr)))
      else if vNext < vCurr then
        ↑(dξ * curvJ U * (phiHatARZZero vRef (curvK U) vMin - curvPhi U) /
          (phiHatARZZero vRef (curvK U) vMin * (vCurr - vNext)))
      else ⊤ := by rfl

/-- Evaluation of `deltaTauDoubleStarARZZero`. -/
@[simp, grind =] lemma deltaTauDoubleStarARZZero_apply (vRef dξ : ℝ) (U : ℝ × ℝ × ℝ)
    (vMax vMin vCurr vNext : ℝ) :
    deltaTauDoubleStarARZZero vRef dξ U vMax vMin vCurr vNext =
      if vCurr < vNext then
        ↑(dξ * curvJ U * (curvPhi U - phiCheckARZZero vRef (curvK U) vMax) /
          (phiCheckARZZero vRef (curvK U) vMax * (vNext - vCurr)))
      else if vNext < vCurr then
        ↑(dξ * curvJ U * (phiHatARZZero vRef (curvK U) vMin - curvPhi U) /
          (phiHatARZZero vRef (curvK U) vMin * (vCurr - vNext)))
      else ⊤ := by rfl

private lemma curvV_arzZero_eq {vRef : ℝ} (hvRef : 0 < vRef)
    {U : ℝ × ℝ × ℝ} (hJ : curvJ U ≠ 0) :
    curvV (arzZeroLaw vRef hvRef) U = curvK U - vRef * Real.log (curvPhi U) := by
  rw [curvV_def, arzZeroLaw_vFn, curvY_div_curvPhi hJ]

/-- Sharp necessary and sufficient CFL condition for preserving `Ω` in the ARZ model (`γ = 0`). -/
theorem firstOrderStep_arzZero_mem_omega_iff {vRef ε kMin kMax vMin vMax dξ dτ : ℝ}
    (hvRef : 0 < vRef) (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega (arzZeroLaw vRef hvRef) ε kMin kMax vMin vMax)
    {vCurr vNext : ℝ} (hvCurr : vCurr = curvV (arzZeroLaw vRef hvRef) U) :
    firstOrderStep dτ dξ U vCurr vNext ∈
        omega (arzZeroLaw vRef hvRef) ε kMin kMax vMin vMax ↔
      (dτ : WithTop ℝ) < deltaTauStar dξ ε U vCurr vNext ∧
        (dτ : WithTop ℝ) ≤ deltaTauDoubleStarARZZero vRef dξ U vMax vMin vCurr vNext := by
  set M := arzZeroLaw vRef hvRef
  set U' := firstOrderStep dτ dξ U vCurr vNext
  have hU1 : U ∈ omega1 ε kMin kMax := omega_subset_omega1 M ε kMin kMax vMin vMax hU
  have hJ : 0 < curvJ U := curvJ_pos_of_mem_omega1 hε hU1
  have hφ0 : 0 < curvPhi U := ((mem_omega1_iff _ _ _ _).mp hU1).2.1.1
  rw [mem_omega_iff] at hU
  have hvBnd : vCurr ∈ Icc vMin vMax := hvCurr ▸ hU.2.2.2
  have hvEq : vCurr = curvK U - vRef * Real.log (curvPhi U) := by
    rw [hvCurr, curvV_arzZero_eq hvRef hJ.ne']
  have hlog : Real.log (curvPhi U) = (curvK U - vCurr) / vRef := by
    rw [hvEq]; field_simp [hvRef.ne']; ring
  have hphi_exp : curvPhi U = Real.exp ((curvK U - vCurr) / vRef) := by
    rw [← hlog, Real.exp_log hφ0]
  have hCheck_pos : 0 < phiCheckARZZero vRef (curvK U) vMax := by
    rw [phiCheckARZZero_def]; exact Real.exp_pos _
  have hHat_pos : 0 < phiHatARZZero vRef (curvK U) vMin := by
    rw [phiHatARZZero_def]; exact Real.exp_pos _
  have hCheck_le_phi : phiCheckARZZero vRef (curvK U) vMax ≤ curvPhi U := by
    rw [phiCheckARZZero_def, hphi_exp, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hvBnd.2 _) hvRef.le
  have hphi_le_Hat : curvPhi U ≤ phiHatARZZero vRef (curvK U) vMin := by
    rw [phiHatARZZero_def, hphi_exp, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hvBnd.1 _) hvRef.le
  rw [deltaTauDoubleStarARZZero_def]
  have hres := firstOrderStep_mem_omega_iff_of_phiBounds (M := M) (P := True) hε hdξ hdτ hU1
    (fun _ ↦ hCheck_pos) (fun _ ↦ hCheck_le_phi) hHat_pos hphi_le_Hat
    (fun h ↦ absurd trivial h)
    (fun _ hU'1 ↦ by
      have hJ' : 0 < curvJ U' := curvJ_pos_of_mem_omega1 hε hU'1
      have hφ'0 : 0 < curvPhi U' := ((mem_omega1_iff _ _ _ _).mp hU'1).2.1.1
      rw [curvV_arzZero_eq hvRef hJ'.ne', curvK_firstOrderStep]
      calc curvK U - vRef * Real.log (curvPhi U') ≤ vMax
          ↔ (curvK U - vMax) / vRef ≤ Real.log (curvPhi U') := by
            rw [div_le_iff₀' hvRef]; constructor <;> intro h <;> linarith
        _ ↔ phiCheckARZZero vRef (curvK U) vMax ≤ curvPhi U' := by
            rw [phiCheckARZZero_def, Real.le_log_iff_exp_le hφ'0])
    (fun hU'1 ↦ by
      have hJ' : 0 < curvJ U' := curvJ_pos_of_mem_omega1 hε hU'1
      have hφ'0 : 0 < curvPhi U' := ((mem_omega1_iff _ _ _ _).mp hU'1).2.1.1
      rw [curvV_arzZero_eq hvRef hJ'.ne', curvK_firstOrderStep]
      calc vMin ≤ curvK U - vRef * Real.log (curvPhi U')
          ↔ Real.log (curvPhi U') ≤ (curvK U - vMin) / vRef := by
            rw [le_div_iff₀' hvRef]; constructor <;> intro h <;> linarith
        _ ↔ curvPhi U' ≤ phiHatARZZero vRef (curvK U) vMin := by
            rw [phiHatARZZero_def, Real.log_le_iff_le_exp hφ'0])
  simpa only [and_true] using hres

/-- Bound preservation of `Ω` for the ARZ model (`γ = 0`) under
`0 < dτ < min Δτ* Δτ**`. -/
theorem firstOrderStep_arzZero_mem_omega {vRef ε kMin kMax vMin vMax dξ dτ : ℝ}
    (hvRef : 0 < vRef) (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    {U : ℝ × ℝ × ℝ} (hU : U ∈ omega (arzZeroLaw vRef hvRef) ε kMin kMax vMin vMax)
    {vCurr vNext : ℝ} (hvCurr : vCurr = curvV (arzZeroLaw vRef hvRef) U)
    (hdt : (dτ : WithTop ℝ) <
      min (deltaTauStar dξ ε U vCurr vNext)
        (deltaTauDoubleStarARZZero vRef dξ U vMax vMin vCurr vNext)) :
    firstOrderStep dτ dξ U vCurr vNext ∈
      omega (arzZeroLaw vRef hvRef) ε kMin kMax vMin vMax := by
  rw [lt_min_iff] at hdt
  exact (firstOrderStep_arzZero_mem_omega_iff hvRef hε hdξ hdτ hU hvCurr).mpr
    ⟨hdt.1, hdt.2.le⟩

end Papers.arxiv_2510_04123
