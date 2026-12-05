module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro R. Urzúa, "Construction of the
   Jaynes-Cummings interaction over the finite two-dimensional oscillator", arXiv:2509.07215
   (v1), https://arxiv.org/abs/2509.07215. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import PaperLib.Analysis.SymmetricFock.SecondQuantization
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Semigroups.Group.Stone.Basic

/-!
# Continuous 2D Bosonic Jaynes–Cummings Model and Beam-Splitter Frame

Formalizes the continuous 2D bosonic JCM Hamiltonian and beam-splitter frame from Sections 3–4
(`main.tex:151-163, 286-305`) of `arXiv:2509.07215v1` under standard Lean axioms.

## Main declarations

- Canonical modes, projections, and CCRs: `TwoModeField`, `Continuous2JCMSpace`, `modeX`, `modeY`,
  `projX`, `projY`, `beamSplitterSwap`, `ccr_modeX_self`, `ccr_modeY_self`,
  `annihilOp_modeX_createOp_modeY`, `dGammaBounded_rankOne_eq_createOp_annihilOp`.
- Continuous JCM & beam-splitter Hamiltonians: `continuous2JCBeamSplitterHam`,
  `continuous2JCHam`, `continuous2JCBeamSplitterHam_isFormalAdjoint`,
  `continuous2JCHam_isFormalAdjoint`.
- Second-quantized beam-splitter unitary and Bogoliubov relations: `rot2D`, `beamSplitterUnitary`,
  `beamSplitterUnitary_eq_pvmUnitaryGroup`, `I_smul_dGamma_pauliYMat_eq`,
  `beamSplitterUnitary_symm_annihilOp_modeX`, `beamSplitterUnitary_symm_annihilOp_modeY`.
- Transformed JCM and mode elimination: `beamSplitterJCMEquiv`,
  `beamSplitterJCMEquiv_symm_continuous2JCHam`, `exists_beamSplitterAngle_elim_y`,
  `continuous2JCHam_elim_y_of_angle`, `exists_beamSplitterAngle_continuous2JCHam_elim_y`,
  `continuous2JCHam_symmetric_resonance`.

## Source correspondence

- `main.tex:151-163`: `continuous2JCHam`, `continuous2JCHam_isFormalAdjoint`.
- `main.tex:286-299` (Eqs. 31–32): `beamSplitterUnitary_eq_pvmUnitaryGroup`,
  `I_smul_dGamma_pauliYMat_eq`, `beamSplitterUnitary_symm_annihilOp_modeX`,
  `beamSplitterUnitary_symm_annihilOp_modeY`, `beamSplitterJCMEquiv_symm_continuous2JCHam`.
- `main.tex:300-305` (Eq. 33): `exists_beamSplitterAngle_continuous2JCHam_elim_y`,
  `continuous2JCHam_symmetric_resonance`.

## Formalization Notes

- `main.tex:289-290` (Eq. 31): flips $\sin\theta$ signs in $\hat{R}(\theta)^\dagger \hat{A}_k
  \hat{R}(\theta)$ (`beamSplitterUnitary_annihilOp_modeX_literal_ne`,
  `beamSplitterUnitary_annihilOp_modeY_literal_ne`).
- `main.tex:296-297` (Eq. 32): drops $(\omega_x - \omega_y)$, drops $y$ subscript on $\hat{A}_y$,
  and writes $g_y \cos\theta + g_x \sin\theta$ (`continuous2JCHam_rotated_missing_freq_diff_ne`,
  `continuous2JCHam_rotated_plus_sign_ne`).
- `main.tex:304` (Eq. 33): drops $x$ subscript on $\hat{A}_x$ and states wrong $\bar{g}$
  (`beamSplitterCoeff_elim_y_literal_ne`).
-/

public section
namespace Papers.arxiv_2509_07215
open Complex Filter QuantumInformation SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

/-! ### 1. Canonical Two-Mode Bosonic Space, Modes, Projections, and CCR -/
private abbrev E2 := EuclideanSpace ℂ (Fin 2)
private noncomputable abbrev NSqrtD (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] := (numberOpSqrt (H := H)).domain
/-- Two-mode bosonic symmetric Fock space $\mathcal{F}_s(\mathbb{C}^2)$. -/
abbrev TwoModeField : Type := SymFock (EuclideanSpace ℂ (Fin 2))
/-- Composite atom–field Hilbert space (`fst` = $\ket{e}$, `snd` = $\ket{g}$). -/
abbrev Continuous2JCMSpace : Type := WithLp 2 (TwoModeField × TwoModeField)
/-- First orthogonal spatial/polarization mode vector $e_0$ in $\mathbb{C}^2$. -/
noncomputable def modeX : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
/-- Second orthogonal spatial/polarization mode vector $e_1$ in $\mathbb{C}^2$. -/
noncomputable def modeY : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
lemma modeX_def : modeX = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by rfl
lemma modeY_def : modeY = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by rfl
@[simp, grind =] lemma modeX_apply (i : Fin 2) : modeX.ofLp i = if i = 0 then 1 else 0 := by
  simp [modeX_def]
@[simp, grind =] lemma modeY_apply (i : Fin 2) : modeY.ofLp i = if i = 1 then 1 else 0 := by
  simp [modeY_def]
lemma inner_modeX_left (v : EuclideanSpace ℂ (Fin 2)) : ⟪modeX, v⟫_ℂ = v.ofLp 0 := by
  rw [modeX_def, EuclideanSpace.inner_single_left]; simp
lemma inner_modeY_left (v : EuclideanSpace ℂ (Fin 2)) : ⟪modeY, v⟫_ℂ = v.ofLp 1 := by
  rw [modeY_def, EuclideanSpace.inner_single_left]; simp
lemma inner_modeX_self : ⟪modeX, modeX⟫_ℂ = 1 := by rw [inner_modeX_left]; simp
lemma inner_modeY_self : ⟪modeY, modeY⟫_ℂ = 1 := by rw [inner_modeY_left]; simp
@[simp] lemma inner_modeX_modeY : ⟪modeX, modeY⟫_ℂ = 0 := by rw [inner_modeX_left]; simp
@[simp] lemma inner_modeY_modeX : ⟪modeY, modeX⟫_ℂ = 0 := by rw [inner_modeY_left]; simp
@[simp] lemma norm_modeX : ‖modeX‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp)
@[simp] lemma norm_modeY : ‖modeY‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp)
/-- Orthogonal rank-one projection onto `modeX`. -/
noncomputable def projX : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (innerSL ℂ modeX).smulRight modeX
/-- Orthogonal rank-one projection onto `modeY`. -/
noncomputable def projY : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (innerSL ℂ modeY).smulRight modeY
/-- Mode-exchange operator `|e_0⟩⟨e_1| + |e_1⟩⟨e_0|` on $\mathbb{C}^2$. -/
noncomputable def beamSplitterSwap : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (innerSL ℂ modeY).smulRight modeX + (innerSL ℂ modeX).smulRight modeY
lemma projX_def : projX = (innerSL ℂ modeX).smulRight modeX := by rfl
lemma projY_def : projY = (innerSL ℂ modeY).smulRight modeY := by rfl
lemma beamSplitterSwap_def : beamSplitterSwap =
    (innerSL ℂ modeY).smulRight modeX + (innerSL ℂ modeX).smulRight modeY := by rfl
@[simp, grind =] lemma projX_apply (v : EuclideanSpace ℂ (Fin 2)) :
    projX v = ⟪modeX, v⟫_ℂ • modeX := by rfl
@[simp, grind =] lemma projY_apply (v : EuclideanSpace ℂ (Fin 2)) :
    projY v = ⟪modeY, v⟫_ℂ • modeY := by rfl
@[simp, grind =] lemma beamSplitterSwap_apply (v : EuclideanSpace ℂ (Fin 2)) :
    beamSplitterSwap v = ⟪modeY, v⟫_ℂ • modeX + ⟪modeX, v⟫_ℂ • modeY := by rfl
/-- Resolution of the identity `projX + projY = 1`. -/
theorem projX_add_projY : projX + projY = 1 := by
  ext v i; fin_cases i <;> simp [inner_modeX_left, inner_modeY_left]
private lemma rankOneSelf_nonneg (u : E2) : 0 ≤ (innerSL ℂ u).smulRight u :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨fun _ _ ↦ by
    simp [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm], fun _ ↦ by
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left,
      ← normSq_eq_conj_mul_self, ofReal_re]; exact normSq_nonneg _⟩
/-- The rank-one projection `projX` is positive semidefinite. -/
theorem projX_nonneg : 0 ≤ projX := rankOneSelf_nonneg modeX
/-- The rank-one projection `projY` is positive semidefinite. -/
theorem projY_nonneg : 0 ≤ projY := rankOneSelf_nonneg modeY
/-- The rank-one projection `projX` is bounded above by the identity. -/
theorem projX_le_one : projX ≤ 1 := sub_nonneg.mp <|
  (sub_eq_of_eq_add ((add_comm projY projX).trans projX_add_projY).symm) ▸ projY_nonneg
/-- The rank-one projection `projY` is bounded above by the identity. -/
theorem projY_le_one : projY ≤ 1 :=
  sub_nonneg.mp <| (sub_eq_of_eq_add projX_add_projY.symm) ▸ projX_nonneg
/-- The mode-exchange operator `beamSplitterSwap` is self-adjoint. -/
theorem isSelfAdjoint_beamSplitterSwap : IsSelfAdjoint beamSplitterSwap := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; ext u : 1
  refine ext_inner_right ℂ fun v ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [beamSplitterSwap_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_conj_symm]; ring
/-- Bosonic annihilation operator $\hat{A}_x$ for spatial mode $x$. -/
noncomputable abbrev bosonXAnnihil : TwoModeField →ₗ.[ℂ] TwoModeField := annihilOp modeX
/-- Bosonic creation operator $\hat{A}_x^\dagger$ for spatial mode $x$. -/
noncomputable abbrev bosonXCreate : TwoModeField →ₗ.[ℂ] TwoModeField := createOp modeX
/-- Bosonic annihilation operator $\hat{A}_y$ for spatial mode $y$. -/
noncomputable abbrev bosonYAnnihil : TwoModeField →ₗ.[ℂ] TwoModeField := annihilOp modeY
/-- Bosonic creation operator $\hat{A}_y^\dagger$ for spatial mode $y$. -/
noncomputable abbrev bosonYCreate : TwoModeField →ₗ.[ℂ] TwoModeField := createOp modeY
/-- Mode-$x$ bosonic number operator $\hat{A}_x^\dagger \hat{A}_x$. -/
noncomputable abbrev bosonXNumber : TwoModeField →ₗ.[ℂ] TwoModeField := dGammaBounded projX
/-- Mode-$y$ bosonic number operator $\hat{A}_y^\dagger \hat{A}_y$. -/
noncomputable abbrev bosonYNumber : TwoModeField →ₗ.[ℂ] TwoModeField := dGammaBounded projY
section BosonicCCRAndNumber
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private lemma annihilOp_add_vec (f₁ f₂ : H) (Ψ : NSqrtD H) : annihilOp (f₁ + f₂) Ψ =
    annihilOp f₁ Ψ + annihilOp f₂ Ψ := lp.ext (funext fun n ↦ by simp [annihilSector_add_vec])
private lemma annihilOp_smul_vec (c : ℂ) (f : H) (Ψ : NSqrtD H) : annihilOp (c • f) Ψ =
    starRingEnd ℂ c • annihilOp f Ψ := lp.ext (funext fun n ↦ by simp [annihilSector_smul_vec])
private lemma createOp_add_vec (f₁ f₂ : H) (Ψ : NSqrtD H) : createOp (f₁ + f₂) Ψ = createOp f₁ Ψ
    + createOp f₂ Ψ := lp.ext (funext fun n ↦ by cases n <;> simp [createSector_add_vec])
private lemma createOp_smul_vec (c : ℂ) (f : H) (Ψ : NSqrtD H) : createOp (c • f) Ψ =
    c • createOp f Ψ := lp.ext (funext fun n ↦ by cases n <;> simp [createSector_smul_vec])
/-- Bosonic CCR $[\hat{A}_x, \hat{A}_x^\dagger]\Psi = \Psi$ on `numberOp.domain`. -/
theorem ccr_modeX_self {Ψ : TwoModeField} (hΨ : Ψ ∈ numberOp.domain) : annihilOp modeX
    ⟨createOp modeX ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩, createOp_mem_numberOpSqrt_domain
    modeX hΨ⟩ - createOp modeX ⟨annihilOp modeX ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
    annihilOp_mem_numberOpSqrt_domain modeX hΨ⟩ = Ψ := by
  simpa [inner_modeX_self] using annihilOp_createOp_sub_createOp_annihilOp modeX modeX hΨ
/-- Bosonic CCR $[\hat{A}_y, \hat{A}_y^\dagger]\Psi = \Psi$ on `numberOp.domain`. -/
theorem ccr_modeY_self {Ψ : TwoModeField} (hΨ : Ψ ∈ numberOp.domain) : annihilOp modeY
    ⟨createOp modeY ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩, createOp_mem_numberOpSqrt_domain
    modeY hΨ⟩ - createOp modeY ⟨annihilOp modeY ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
    annihilOp_mem_numberOpSqrt_domain modeY hΨ⟩ = Ψ := by
  simpa [inner_modeY_self] using annihilOp_createOp_sub_createOp_annihilOp modeY modeY hΨ
/-- Orthogonality CCR: $\hat{A}_x$ commutes with $\hat{A}_y^\dagger$ on `numberOp.domain`. -/
theorem annihilOp_modeX_createOp_modeY {Ψ : TwoModeField} (hΨ : Ψ ∈ numberOp.domain) :
    annihilOp modeX ⟨createOp modeY ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
    createOp_mem_numberOpSqrt_domain modeY hΨ⟩ = createOp modeY ⟨annihilOp modeX ⟨Ψ,
    numberOp_domain_le_numberOpSqrt_domain hΨ⟩, annihilOp_mem_numberOpSqrt_domain modeX hΨ⟩ :=
  sub_eq_zero.mp <| by
    simpa [inner_modeX_modeY] using annihilOp_createOp_sub_createOp_annihilOp modeX modeY hΨ
/-- Mode-$x$ and mode-$y$ annihilation operators commute on `numberOp.domain`. -/
theorem annihilOp_modeX_comm_modeY {Ψ : TwoModeField} (hΨ : Ψ ∈ numberOp.domain) :
    annihilOp modeX ⟨annihilOp modeY ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      annihilOp_mem_numberOpSqrt_domain modeY hΨ⟩ = annihilOp modeY ⟨annihilOp modeX
    ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩, annihilOp_mem_numberOpSqrt_domain modeX hΨ⟩ :=
  annihilOp_comm_on_numberOp_domain modeX modeY hΨ
/-- Mode-$x$ and mode-$y$ creation operators commute on `numberOp.domain`. -/
theorem createOp_modeX_comm_modeY {Ψ : TwoModeField} (hΨ : Ψ ∈ numberOp.domain) :
    createOp modeX ⟨createOp modeY ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      createOp_mem_numberOpSqrt_domain modeY hΨ⟩ = createOp modeY ⟨createOp modeX
    ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩, createOp_mem_numberOpSqrt_domain modeX hΨ⟩ :=
  createOp_comm_on_numberOp_domain modeX modeY hΨ
private lemma dGammaSector_symPow_eq_createSector (m : ℕ) (T : H →L[ℂ] H) (f : H) :
    dGammaSector (m + 1) T (symPow (m + 1) f) = ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) •
      createSector m (T f) (symPow m f) := by
  rw [dGammaSector_symPow, createSector_symPow, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', Complex.ofReal_one, one_smul]
private lemma dGammaBounded_add (B₁ B₂ : H →L[ℂ] H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) : dGammaBounded (B₁ + B₂)
    ⟨Ψ, numberOp_domain_le_dGammaBounded_domain _ hΨ⟩ = dGammaBounded B₁
    ⟨Ψ, numberOp_domain_le_dGammaBounded_domain _ hΨ⟩ + dGammaBounded B₂
    ⟨Ψ, numberOp_domain_le_dGammaBounded_domain _ hΨ⟩ := lp.ext <| funext fun n ↦ by
  simp only [lp.coeFn_add, Pi.add_apply, dGammaBounded_apply, dGammaSector_add, add_apply]
private lemma dGammaBounded_smul (c : ℂ) (B : H →L[ℂ] H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) : dGammaBounded (c • B)
    ⟨Ψ, numberOp_domain_le_dGammaBounded_domain _ hΨ⟩ = c • dGammaBounded B
    ⟨Ψ, numberOp_domain_le_dGammaBounded_domain _ hΨ⟩ := lp.ext <| funext fun n ↦ by
  rw [lp.coeFn_smul, Pi.smul_apply, dGammaBounded_apply, dGammaBounded_apply,
    show dGammaSector n (c • B) = c • dGammaSector n B from ext_symSector_clm fun f ↦ by
      cases n with | zero => simp | succ m => rw [dGammaSector_symPow_eq_createSector, smul_apply,
        createSector_smul_vec, smul_apply, smul_apply, dGammaSector_symPow_eq_createSector,
        smul_comm], smul_apply]
/-- On `numberOp.domain`, second quantization of `|u⟩⟨v|` equals `createOp u ∘ annihilOp v`. -/
theorem dGammaBounded_rankOne_eq_createOp_annihilOp (u v : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) : dGammaBounded ((innerSL ℂ v).smulRight u)
    ⟨Ψ, numberOp_domain_le_dGammaBounded_domain _ hΨ⟩ = createOp u ⟨annihilOp v
    ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩, annihilOp_mem_numberOpSqrt_domain v hΨ⟩ :=
  lp.ext <| funext fun n ↦ match n with
  | 0 => by rw [dGammaBounded_apply, dGammaSector_zero, zero_apply]; rfl
  | m + 1 => DFunLike.congr_fun (ext_symSector_clm fun g ↦ by
      rw [dGammaSector_symPow_eq_createSector, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, createSector_smul_vec, ContinuousLinearMap.comp_apply,
        annihilSector_symPow, map_smul, smul_apply, smul_smul] :
      dGammaSector (m + 1) ((innerSL ℂ v).smulRight u) = createSector m u ∘L annihilSector m v) _
/-- Number operator $\mathrm{d}\Gamma(P_x) = \hat{A}_x^\dagger \hat{A}_x$ on `numberOp.domain`. -/
theorem dGammaBounded_projX_eq_createOp_annihilOp {Ψ : TwoModeField} (hΨ : Ψ ∈ numberOp.domain) :
    dGammaBounded projX ⟨Ψ, numberOp_domain_le_dGammaBounded_domain projX hΨ⟩ = createOp modeX
      ⟨annihilOp modeX ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain modeX hΨ⟩ :=
  dGammaBounded_rankOne_eq_createOp_annihilOp modeX modeX hΨ
/-- Number operator $\mathrm{d}\Gamma(P_y) = \hat{A}_y^\dagger \hat{A}_y$ on `numberOp.domain`. -/
theorem dGammaBounded_projY_eq_createOp_annihilOp {Ψ : TwoModeField} (hΨ : Ψ ∈ numberOp.domain) :
    dGammaBounded projY ⟨Ψ, numberOp_domain_le_dGammaBounded_domain projY hΨ⟩ = createOp modeY
      ⟨annihilOp modeY ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain modeY hΨ⟩ :=
  dGammaBounded_rankOne_eq_createOp_annihilOp modeY modeY hΨ
/-- Beam-splitter coupling identity
$\mathrm{d}\Gamma(S) = \hat{A}_x^\dagger\hat{A}_y + \hat{A}_x\hat{A}_y^\dagger$. -/
theorem dGammaBounded_beamSplitterSwap_eq {Ψ : TwoModeField} (hΨ : Ψ ∈ numberOp.domain) :
    dGammaBounded beamSplitterSwap ⟨Ψ, numberOp_domain_le_dGammaBounded_domain _ hΨ⟩ =
    createOp modeX ⟨annihilOp modeY ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
    annihilOp_mem_numberOpSqrt_domain modeY hΨ⟩ + annihilOp modeX ⟨createOp modeY ⟨Ψ,
    numberOp_domain_le_numberOpSqrt_domain hΨ⟩, createOp_mem_numberOpSqrt_domain modeY hΨ⟩ := by
  rw [beamSplitterSwap_def, dGammaBounded_add _ _ hΨ, dGammaBounded_rankOne_eq_createOp_annihilOp
    modeX modeY hΨ, dGammaBounded_rankOne_eq_createOp_annihilOp modeY modeX hΨ,
    annihilOp_modeX_createOp_modeY hΨ]
private lemma dGammaBounded_expVec_priv (B : H →L[ℂ] H) (g : H) : dGammaBounded B ⟨expVec g,
      numberOp_domain_le_dGammaBounded_domain B (expVec_mem_numberOp_domain g)⟩ =
      createOp (B g) ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ :=
  lp.ext <| funext fun n ↦ match n with
  | 0 => by rw [dGammaBounded_apply, dGammaSector_zero, zero_apply]; rfl
  | m + 1 => by
    have h1 := dGammaBounded_apply B ⟨expVec g,
      numberOp_domain_le_dGammaBounded_domain B (expVec_mem_numberOp_domain g)⟩ (m + 1)
    have h2 := createOp_apply_succ (B g) ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ m
    refine h1.trans (Eq.trans ?_ h2.symm)
    change dGammaSector (m + 1) B (expVec g (m + 1)) = createSector m (B g) (expVec g m)
    rw [expVec_def, expVec_def, map_smul, map_smul, dGammaSector_symPow_eq_createSector,
      smul_smul, ← Complex.ofReal_mul]
    congr 2; rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), mul_inv,
      Nat.cast_add, Nat.cast_one, mul_right_comm,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
private lemma inner_expVec_dGammaBounded_expVec_priv (B : H →L[ℂ] H) (u v : H) :
    ⟪expVec u, dGammaBounded B ⟨expVec v,
      numberOp_domain_le_dGammaBounded_domain B (expVec_mem_numberOp_domain v)⟩⟫_ℂ =
      ⟪u, B v⟫_ℂ * Complex.exp ⟪u, v⟫_ℂ := by
  rw [dGammaBounded_expVec_priv,
    ← annihilOp_isFormalAdjoint_createOp (B v) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩
      ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
    annihilOp_expVec, inner_smul_left, inner_conj_symm, inner_expVec]
/-- Action of the $x$-mode number operator on an exponential coherent vector. -/
theorem dGammaBounded_projX_expVec (g : EuclideanSpace ℂ (Fin 2)) : dGammaBounded projX
    ⟨expVec g, numberOp_domain_le_dGammaBounded_domain projX (expVec_mem_numberOp_domain g)⟩ =
    ⟪modeX, g⟫_ℂ • createOp modeX ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ :=
  (dGammaBounded_expVec_priv projX g).trans (createOp_smul_vec ⟪modeX, g⟫_ℂ modeX ⟨expVec g, _⟩)
/-- Quadratic-form relation $\langle\Phi, \hat{n}_x \Psi\rangle =
\langle\hat{A}_x \Phi, \hat{A}_x \Psi\rangle$. -/
theorem inner_dGammaBounded_projX_eq_inner_annihilOp
    (Φ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 2))).domain)
    {Ψ : TwoModeField} (hΨ : Ψ ∈ numberOp.domain) : ⟪(Φ : TwoModeField), dGammaBounded projX
    ⟨Ψ, numberOp_domain_le_dGammaBounded_domain projX hΨ⟩⟫_ℂ = ⟪annihilOp modeX Φ,
    annihilOp modeX ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩⟫_ℂ :=
  (congrArg (⟪(Φ : TwoModeField), ·⟫_ℂ) (dGammaBounded_projX_eq_createOp_annihilOp hΨ)).trans
    (inner_annihilOp_eq_inner_createOp modeX Φ _).symm
private lemma re_inner_dGammaBounded_rankOne_self (v : E2) {Ψ : TwoModeField}
    (hΨ : Ψ ∈ numberOp.domain) : (⟪Ψ, dGammaBounded ((innerSL ℂ v).smulRight v)
      ⟨Ψ, numberOp_domain_le_dGammaBounded_domain _ hΨ⟩⟫_ℂ).re = ‖annihilOp v
      ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩‖ ^ 2 :=
  (congrArg Complex.re <| (congrArg (⟪Ψ, ·⟫_ℂ) (dGammaBounded_rankOne_eq_createOp_annihilOp v v
    hΨ)).trans (inner_annihilOp_eq_inner_createOp v ⟨Ψ, _⟩ _).symm).trans
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
/-- Expectation identity $\mathrm{Re}\,\langle\Psi, \hat{n}_x\Psi\rangle = \|\hat{A}_x\Psi\|^2$. -/
theorem re_inner_dGammaBounded_projX_eq_norm_sq_annihil {Ψ : TwoModeField} (hΨ : Ψ ∈
    numberOp.domain) : (⟪Ψ, dGammaBounded projX ⟨Ψ, numberOp_domain_le_dGammaBounded_domain projX
    hΨ⟩⟫_ℂ).re = ‖annihilOp modeX ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩‖ ^ 2 :=
  re_inner_dGammaBounded_rankOne_self modeX hΨ
/-- Expectation identity $\mathrm{Re}\,\langle\Psi, \hat{n}_y\Psi\rangle = \|\hat{A}_y\Psi\|^2$. -/
theorem re_inner_dGammaBounded_projY_eq_norm_sq_annihil {Ψ : TwoModeField} (hΨ : Ψ ∈
    numberOp.domain) : (⟪Ψ, dGammaBounded projY ⟨Ψ, numberOp_domain_le_dGammaBounded_domain projY
    hΨ⟩⟫_ℂ).re = ‖annihilOp modeY ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩‖ ^ 2 :=
  re_inner_dGammaBounded_rankOne_self modeY hΨ
/-- Total bosonic number decomposes as $\hat{n}_x + \hat{n}_y = \hat{N}$. -/
theorem dGammaBounded_projX_add_projY_eq_numberOp {Ψ : TwoModeField} (hΨ : Ψ ∈ numberOp.domain) :
    dGammaBounded projX ⟨Ψ, numberOp_domain_le_dGammaBounded_domain projX hΨ⟩ + dGammaBounded projY
    ⟨Ψ, numberOp_domain_le_dGammaBounded_domain projY hΨ⟩ = numberOp ⟨Ψ, hΨ⟩ :=
  (dGammaBounded_add projX projY hΨ).symm.trans <| lp.ext (funext fun n ↦ by
    rw [dGammaBounded_apply, projX_add_projY, ContinuousLinearMap.one_def, dGammaSector_id,
      smul_apply, ContinuousLinearMap.id_apply, numberOp_apply])
end BosonicCCRAndNumber

/-! ### 2. Continuous 2D JCM Hamiltonian and Symmetry -/
/-- Construct an element of `Continuous2JCMSpace` from excited and ground field components. -/
noncomputable def jcmVec (Ψe Ψg : TwoModeField) : Continuous2JCMSpace := WithLp.toLp 2 (Ψe, Ψg)
lemma jcmVec_def (Ψe Ψg : TwoModeField) : jcmVec Ψe Ψg = WithLp.toLp 2 (Ψe, Ψg) := by rfl
@[simp, grind =] lemma jcmVec_fst (Ψe Ψg : TwoModeField) :
    WithLp.fst (jcmVec Ψe Ψg) = Ψe := by rfl
@[simp, grind =] lemma jcmVec_snd (Ψe Ψg : TwoModeField) :
    WithLp.snd (jcmVec Ψe Ψg) = Ψg := by rfl
/-- Natural domain `numberOp.domain × numberOp.domain` inside `Continuous2JCMSpace`. -/
noncomputable def jcmDomain : Submodule ℂ Continuous2JCMSpace where
  carrier := {Ψ | WithLp.fst Ψ ∈ numberOp.domain ∧ WithLp.snd Ψ ∈ numberOp.domain}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' hΨ hΦ := ⟨Submodule.add_mem _ hΨ.1 hΦ.1, Submodule.add_mem _ hΨ.2 hΦ.2⟩
  smul_mem' c {_} hΨ := ⟨Submodule.smul_mem _ c hΨ.1, Submodule.smul_mem _ c hΨ.2⟩
lemma jcmDomain_def : (jcmDomain : Set Continuous2JCMSpace) =
    {Ψ | WithLp.fst Ψ ∈ numberOp.domain ∧ WithLp.snd Ψ ∈ numberOp.domain} := by rfl
@[simp, grind =] lemma mem_jcmDomain_iff (Ψ : Continuous2JCMSpace) :
    Ψ ∈ jcmDomain ↔ WithLp.fst Ψ ∈ numberOp.domain ∧ WithLp.snd Ψ ∈ numberOp.domain := Iff.rfl
private noncomputable def domLM {T : TwoModeField →ₗ.[ℂ] TwoModeField}
    (h : (numberOp (H := E2)).domain ≤ T.domain) : (numberOp (H := E2)).domain →ₗ[ℂ]
    TwoModeField := ⟨⟨fun x ↦ T ⟨x.1, h x.2⟩, fun x y ↦ T.map_add ⟨x.1, h x.2⟩ ⟨y.1, h y.2⟩⟩,
  fun c x ↦ T.map_smul c ⟨x.1, h x.2⟩⟩
/-- Two-mode JCM Hamiltonian with beam-splitter coupling $g_{\mathrm{BS}}$. -/
noncomputable def continuous2JCBeamSplitterHam (ωx ωy gBS Ωa gx gy : ℝ) :
    Continuous2JCMSpace →ₗ.[ℂ] Continuous2JCMSpace :=
  let pF : jcmDomain →ₗ[ℂ] (numberOp (H := E2)).domain :=
    ⟨⟨fun Ψ ↦ ⟨WithLp.fst Ψ.1, Ψ.2.1⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let pS : jcmDomain →ₗ[ℂ] (numberOp (H := E2)).domain :=
    ⟨⟨fun Ψ ↦ ⟨WithLp.snd Ψ.1, Ψ.2.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let d := (ωx : ℂ) • domLM (numberOp_domain_le_dGammaBounded_domain projX) + (ωy : ℂ) • domLM
    (numberOp_domain_le_dGammaBounded_domain projY) + (gBS : ℂ) • domLM
    (numberOp_domain_le_dGammaBounded_domain beamSplitterSwap)
  let ha v := numberOp_domain_le_numberOpSqrt_domain.trans (annihilOp_domain v).ge
  let hc v := numberOp_domain_le_numberOpSqrt_domain.trans (createOp_domain v).ge
  ⟨jcmDomain, (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.prod
    ((d + ((Ωa / 2 : ℝ) : ℂ) • (numberOp (H := E2)).domain.subtype).comp pF +
      ((gx : ℂ) • domLM (ha modeX)).comp pS + ((gy : ℂ) • domLM (ha modeY)).comp pS)
    ((d - ((Ωa / 2 : ℝ) : ℂ) • (numberOp (H := E2)).domain.subtype).comp pS +
      ((gx : ℂ) • domLM (hc modeX)).comp pF + ((gy : ℂ) • domLM (hc modeY)).comp pF))⟩
lemma continuous2JCBeamSplitterHam_domain (ωx ωy gBS Ωa gx gy : ℝ) :
    (continuous2JCBeamSplitterHam ωx ωy gBS Ωa gx gy).domain = jcmDomain := by rfl
lemma mem_continuous2JCBeamSplitterHam_domain {ωx ωy gBS Ωa gx gy : ℝ}
    {Ψ : Continuous2JCMSpace} (hΨ : Ψ ∈ jcmDomain) :
    Ψ ∈ (continuous2JCBeamSplitterHam ωx ωy gBS Ωa gx gy).domain := hΨ
lemma bsDom_fst_mem {ωx ωy gBS Ωa gx gy : ℝ} {Ψ : Continuous2JCMSpace}
    (hΨ : Ψ ∈ (continuous2JCBeamSplitterHam ωx ωy gBS Ωa gx gy).domain) :
    WithLp.fst Ψ ∈ numberOp.domain := ((mem_jcmDomain_iff Ψ).mp hΨ).1
lemma bsDom_snd_mem {ωx ωy gBS Ωa gx gy : ℝ} {Ψ : Continuous2JCMSpace}
    (hΨ : Ψ ∈ (continuous2JCBeamSplitterHam ωx ωy gBS Ωa gx gy).domain) :
    WithLp.snd Ψ ∈ numberOp.domain := ((mem_jcmDomain_iff Ψ).mp hΨ).2
@[simp, grind =] lemma continuous2JCBeamSplitterHam_apply_fst (ωx ωy gBS Ωa gx gy : ℝ)
    (Ψ : (continuous2JCBeamSplitterHam ωx ωy gBS Ωa gx gy).domain) : WithLp.fst
    (continuous2JCBeamSplitterHam ωx ωy gBS Ωa gx gy Ψ) = (ωx : ℂ) • dGammaBounded projX
    ⟨WithLp.fst Ψ.1, numberOp_domain_le_dGammaBounded_domain projX (bsDom_fst_mem Ψ.2)⟩ +
    (ωy : ℂ) • dGammaBounded projY ⟨WithLp.fst Ψ.1, numberOp_domain_le_dGammaBounded_domain projY
    (bsDom_fst_mem Ψ.2)⟩ + (gBS : ℂ) • dGammaBounded beamSplitterSwap ⟨WithLp.fst Ψ.1,
    numberOp_domain_le_dGammaBounded_domain _ (bsDom_fst_mem Ψ.2)⟩ + ((Ωa / 2 : ℝ) : ℂ) •
    WithLp.fst Ψ.1 + (gx : ℂ) • annihilOp modeX ⟨WithLp.snd Ψ.1,
    numberOp_domain_le_numberOpSqrt_domain (bsDom_snd_mem Ψ.2)⟩ + (gy : ℂ) • annihilOp modeY
    ⟨WithLp.snd Ψ.1, numberOp_domain_le_numberOpSqrt_domain (bsDom_snd_mem Ψ.2)⟩ := by rfl
@[simp, grind =] lemma continuous2JCBeamSplitterHam_apply_snd (ωx ωy gBS Ωa gx gy : ℝ)
    (Ψ : (continuous2JCBeamSplitterHam ωx ωy gBS Ωa gx gy).domain) : WithLp.snd
    (continuous2JCBeamSplitterHam ωx ωy gBS Ωa gx gy Ψ) = (ωx : ℂ) • dGammaBounded projX
    ⟨WithLp.snd Ψ.1, numberOp_domain_le_dGammaBounded_domain projX (bsDom_snd_mem Ψ.2)⟩ +
    (ωy : ℂ) • dGammaBounded projY ⟨WithLp.snd Ψ.1, numberOp_domain_le_dGammaBounded_domain projY
    (bsDom_snd_mem Ψ.2)⟩ + (gBS : ℂ) • dGammaBounded beamSplitterSwap ⟨WithLp.snd Ψ.1,
    numberOp_domain_le_dGammaBounded_domain _ (bsDom_snd_mem Ψ.2)⟩ - ((Ωa / 2 : ℝ) : ℂ) •
    WithLp.snd Ψ.1 + (gx : ℂ) • createOp modeX ⟨WithLp.fst Ψ.1,
    numberOp_domain_le_numberOpSqrt_domain (bsDom_fst_mem Ψ.2)⟩ + (gy : ℂ) • createOp modeY
    ⟨WithLp.fst Ψ.1, numberOp_domain_le_numberOpSqrt_domain (bsDom_fst_mem Ψ.2)⟩ := by rfl
/-- Continuous two-mode bosonic JCM Hamiltonian $\hat{H}_{\texttt{2JC}}$ (`main.tex:159-163`). -/
noncomputable abbrev continuous2JCHam (ωx ωy Ωa gx gy : ℝ) :
    Continuous2JCMSpace →ₗ.[ℂ] Continuous2JCMSpace :=
  continuous2JCBeamSplitterHam ωx ωy 0 Ωa gx gy
private lemma dGammaBounded_symmetric {B : E2 →L[ℂ] E2} (hB : IsSelfAdjoint B)
    {Φ Ψ : TwoModeField} (hΦ : Φ ∈ numberOp.domain) (hΨ : Ψ ∈ numberOp.domain) : ⟪dGammaBounded
    B ⟨Φ, numberOp_domain_le_dGammaBounded_domain B hΦ⟩, Ψ⟫_ℂ = ⟪Φ, dGammaBounded B ⟨Ψ,
    numberOp_domain_le_dGammaBounded_domain B hΨ⟩⟫_ℂ := by
  simp_rw [lp.inner_eq_tsum]; exact tsum_congr fun n ↦ by
    rw [dGammaBounded_apply, dGammaBounded_apply, ← ContinuousLinearMap.adjoint_inner_right,
      dGammaSector_adjoint, ← ContinuousLinearMap.star_eq_adjoint, hB.star_eq]
/-- Formal self-adjointness of `continuous2JCBeamSplitterHam` and `continuous2JCHam`. -/
theorem continuous2JCBeamSplitterHam_isFormalAdjoint (ωx ωy gBS Ωa gx gy : ℝ) :
    (continuous2JCBeamSplitterHam ωx ωy gBS Ωa gx gy).IsFormalAdjoint
      (continuous2JCBeamSplitterHam ωx ωy gBS Ωa gx gy) := fun Φ Ψ ↦ by
  have hs1 {B : E2 →L[ℂ] E2} (hB : IsSelfAdjoint B) :=
    dGammaBounded_symmetric hB (bsDom_fst_mem Φ.2) (bsDom_fst_mem Ψ.2)
  have hs2 {B : E2 →L[ℂ] E2} (hB : IsSelfAdjoint B) :=
    dGammaBounded_symmetric hB (bsDom_snd_mem Φ.2) (bsDom_snd_mem Ψ.2)
  have ha (v : E2) := annihilOp_isFormalAdjoint_createOp v ⟨WithLp.snd Φ.1,
    numberOp_domain_le_numberOpSqrt_domain (bsDom_snd_mem Φ.2)⟩ ⟨WithLp.fst Ψ.1,
    numberOp_domain_le_numberOpSqrt_domain (bsDom_fst_mem Ψ.2)⟩
  have hc (v : E2) := createOp_isFormalAdjoint_annihilOp v ⟨WithLp.fst Φ.1,
    numberOp_domain_le_numberOpSqrt_domain (bsDom_fst_mem Φ.2)⟩ ⟨WithLp.snd Ψ.1,
    numberOp_domain_le_numberOpSqrt_domain (bsDom_snd_mem Ψ.2)⟩
  have hpx := (ContinuousLinearMap.nonneg_iff_isPositive.mp projX_nonneg).isSelfAdjoint
  have hpy := (ContinuousLinearMap.nonneg_iff_isPositive.mp projY_nonneg).isSelfAdjoint
  have hbs := isSelfAdjoint_beamSplitterSwap
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    continuous2JCBeamSplitterHam_apply_fst, continuous2JCBeamSplitterHam_apply_snd,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, conj_ofReal, ha, hc, hs1 hpx, hs1 hpy, hs1 hbs, hs2 hbs, hs2 hpx, hs2 hpy]
  ring
/-- Formal self-adjointness of `continuous2JCHam`. -/
theorem continuous2JCHam_isFormalAdjoint (ωx ωy Ωa gx gy : ℝ) :
    (continuous2JCHam ωx ωy Ωa gx gy).IsFormalAdjoint (continuous2JCHam ωx ωy Ωa gx gy) :=
  continuous2JCBeamSplitterHam_isFormalAdjoint ωx ωy 0 Ωa gx gy

/-! ### 3. Two-Mode Beam-Splitter Unitary, PVM Generator, and Bogoliubov Transformations -/
private noncomputable def rot2DFun (θ : ℝ) (v : E2) : E2 := WithLp.toLp 2 fun i : Fin 2 ↦
  if i = 0 then (Real.cos θ : ℂ) * v.ofLp 0 + (Real.sin θ : ℂ) * v.ofLp 1
  else -(Real.sin θ : ℂ) * v.ofLp 0 + (Real.cos θ : ℂ) * v.ofLp 1
private lemma rot2DFun_comp (θ : ℝ) (v : E2) : rot2DFun (-θ) (rot2DFun θ v) = v := by
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := mod_cast Real.cos_sq_add_sin_sq θ
  refine WithLp.ofLp_injective 2 <| funext <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
  · simp only [rot2DFun, WithLp.ofLp_toLp, ↓reduceIte, one_ne_zero, Real.cos_neg, Real.sin_neg,
      ofReal_neg]; first | linear_combination v.ofLp 0 * h | linear_combination v.ofLp 1 * h
/-- Unitary two-mode spatial rotation $e^{\mathrm{i}\theta\sigma_y}$ on $\mathbb{C}^2$. -/
noncomputable def rot2D (θ : ℝ) : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun := rot2DFun θ; invFun := rot2DFun (-θ); left_inv := rot2DFun_comp θ
  right_inv v := by simpa only [neg_neg] using rot2DFun_comp (-θ) v
  map_add' _ _ := WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> simp [rot2DFun] <;> ring
  map_smul' _ _ := WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> simp [rot2DFun] <;> ring
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := mod_cast Real.cos_sq_add_sin_sq θ
    change ‖rot2DFun θ v‖ ^ 2 = ‖v‖ ^ 2
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rot2DFun, ↓reduceIte, one_ne_zero,
      Complex.sq_norm, Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_inj, Complex.ofReal_add,
      map_add, map_mul, map_neg, Complex.conj_ofReal]
    linear_combination (starRingEnd ℂ (v.ofLp 0) * v.ofLp 0 +
      starRingEnd ℂ (v.ofLp 1) * v.ofLp 1) * h
lemma rot2D_def (θ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) : rot2D θ v = WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then (Real.cos θ : ℂ) * v.ofLp 0 + (Real.sin θ : ℂ) * v.ofLp 1
    else -(Real.sin θ : ℂ) * v.ofLp 0 + (Real.cos θ : ℂ) * v.ofLp 1 := by rfl
@[simp, grind =] lemma rot2D_apply (θ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (rot2D θ v).ofLp i = if i = 0 then (Real.cos θ : ℂ) * v.ofLp 0 + (Real.sin θ : ℂ) * v.ofLp 1
      else -(Real.sin θ : ℂ) * v.ofLp 0 + (Real.cos θ : ℂ) * v.ofLp 1 := by rfl
@[simp, grind =] lemma rot2D_symm (θ : ℝ) : (rot2D θ).symm = rot2D (-θ) := by ext; rfl
lemma rot2D_modeX (θ : ℝ) : rot2D θ modeX = (Real.cos θ : ℂ) • modeX - (Real.sin θ : ℂ) • modeY :=
  WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i <;> simp [sub_eq_add_neg])
lemma rot2D_modeY (θ : ℝ) : rot2D θ modeY = (Real.sin θ : ℂ) • modeX + (Real.cos θ : ℂ) • modeY :=
  WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i <;> simp)
lemma rot2D_symm_modeX (θ : ℝ) : (rot2D θ).symm modeX = (Real.cos θ : ℂ) • modeX +
    (Real.sin θ : ℂ) • modeY := by simp [rot2D_modeX, sub_neg_eq_add]
lemma rot2D_symm_modeY (θ : ℝ) : (rot2D θ).symm modeY = (-(Real.sin θ : ℂ)) • modeX +
    (Real.cos θ : ℂ) • modeY := by simp [rot2D_modeY]
private noncomputable def pauliYOp2D : E2 →L[ℂ] E2 := pauliYMat.toEuclideanLin.toContinuousLinearMap
private lemma pauliYOp2D_toLinearMap : (pauliYOp2D : E2 →ₗ[ℂ] E2) = pauliYMat.toEuclideanLin :=
  LinearMap.ext fun _ ↦ rfl
private lemma pauliYOp2D_apply (v : E2) (i : Fin 2) : (pauliYOp2D v).ofLp i =
    if i = 0 then -I * v.ofLp 1 else I * v.ofLp 0 := by
  change (pauliYMat.toEuclideanLin v).ofLp i = _
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
private lemma isSelfAdjoint_pauliYOp2D : IsSelfAdjoint pauliYOp2D := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; ext u : 1
  refine ext_inner_right ℂ fun v ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [pauliYOp2D_apply]; ring
/-- The Pauli-$Y$ operator on $\mathbb{C}^2$ lifted to a `LinearPMap` on `⊤` is self-adjoint. -/
theorem isSelfAdjoint_pauliYMat_toPMap : IsSelfAdjoint (pauliYMat.toEuclideanLin.toPMap ⊤) :=
  pauliYOp2D_toLinearMap ▸ LinearPMap.isSelfAdjoint_toPMap_top isSelfAdjoint_pauliYOp2D
/-- Second-quantized beam-splitter unitary $\hat{R}(\theta) = \Gamma(\mathrm{rot2D}\,\theta)$. -/
noncomputable def beamSplitterUnitary (θ : ℝ) : TwoModeField ≃ₗᵢ[ℂ] TwoModeField :=
  secondQuantUnitary (rot2D θ)
lemma beamSplitterUnitary_def (θ : ℝ) :
    beamSplitterUnitary θ = secondQuantUnitary (rot2D θ) := by rfl
@[simp, grind =] lemma beamSplitterUnitary_apply (θ : ℝ) (Ψ : TwoModeField) (n : ℕ) :
    beamSplitterUnitary θ Ψ n = symEquiv n (rot2D θ) (Ψ n) := by rfl
@[simp, grind =] lemma beamSplitterUnitary_symm (θ : ℝ) : (beamSplitterUnitary θ).symm =
    beamSplitterUnitary (-θ) := by ext; simp [beamSplitterUnitary_def]
/-- Action of `beamSplitterUnitary θ` on an exponential coherent vector. -/
theorem beamSplitterUnitary_expVec (θ : ℝ) (f : EuclideanSpace ℂ (Fin 2)) :
    beamSplitterUnitary θ (expVec f) = expVec (rot2D θ f) := secondQuantUnitary_expVec (rot2D θ) f
private lemma normSpace_exp_I_pauliYOp2D_eq_rot2D (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • (I • pauliYOp2D)) =
      (rot2D θ).toContinuousLinearEquiv.toContinuousLinearMap := by
  let _i : Module ℚ E2 := Module.compHom _ (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ (E2 →L[ℂ] E2) := .restrictScalars ℚ ℂ _
  let J : E2 →L[ℂ] E2 := I • pauliYOp2D
  have hJ (v : E2) (i : Fin 2) : (J v).ofLp i = if i = 0 then v.ofLp 1 else -v.ofLp 0 := by
    fin_cases i <;> simp [J, pauliYOp2D_apply, smul_apply, ← mul_assoc]
  let R : ℝ → E2 →L[ℂ] E2 := fun t ↦ (Real.cos t : ℂ) • 1 + (Real.sin t : ℂ) • J
  have hF (t : ℝ) : HasDerivAt (fun t ↦ NormedSpace.exp (t • (-J)) * R t) 0 t := by
    convert (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-J) t).mul (((Real.hasDerivAt_cos t
      ).ofReal_comp.smul_const 1).add ((Real.hasDerivAt_sin t).ofReal_comp.smul_const J)) using 1
    have hJR : J * R t = ((-Real.sin t : ℝ) : ℂ) • 1 + (Real.cos t : ℂ) • J := by
      ext v i; fin_cases i <;> simp [R, hJ] <;> ring
    symm; change NormedSpace.exp (t • (-J)) * (-J) * R t + NormedSpace.exp (t • (-J)) *
      (((-Real.sin t : ℝ) : ℂ) • 1 + (Real.cos t : ℂ) • J) = 0
    rw [← hJR, mul_assoc, ← mul_add, ← add_mul, neg_add_cancel, zero_mul, mul_zero]
  have hFθ : NormedSpace.exp (θ • (-J)) * R θ = 1 :=
    (is_const_of_deriv_eq_zero (fun t ↦ (hF t).differentiableAt) (fun t ↦ (hF t).deriv)
      θ 0).trans (by ext v i; fin_cases i <;> simp [R])
  have hinv : NormedSpace.exp (θ • J) * NormedSpace.exp (θ • (-J)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (by
      rw [smul_neg]; exact (Commute.refl (θ • J)).neg_right), smul_neg, add_neg_cancel,
      NormedSpace.exp_zero]
  have hR : R θ = (rot2D θ).toContinuousLinearEquiv.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v ↦ WithLp.ofLp_injective 2 <| funext <|
      Fin.forall_fin_two.mpr ⟨by simp [R, hJ], by simp [R, hJ]; ring⟩
  rw [← hR, show (θ : ℂ) • (I • pauliYOp2D) = θ • J from by ext v i; fin_cases i <;> simp [J],
    ← mul_one (NormedSpace.exp (θ • J)), ← hFθ, ← mul_assoc, hinv, one_mul]
open TauCeti.Semigroups.StronglyContinuousGroup in
/-- The unitary group generated by `pauliYMat` on $\mathbb{C}^2$ equals `rot2D`. -/
theorem pvmUnitaryEquiv_pauliYMat_eq_rot2D (θ : ℝ) : pvmUnitaryEquiv
    (pauliYMat.toEuclideanLin.toPMap ⊤) isSelfAdjoint_pauliYMat_toPMap θ = rot2D θ := by
  let A := pauliYMat.toEuclideanLin.toPMap ⊤; let U2 := ofBoundedExp pauliYOp2D
  have hU2 := isUnitary_ofBoundedExp _ isSelfAdjoint_pauliYOp2D
  have hgen : U2.generator = (I • A).restrictScalars ℝ := by
    rw [ofBoundedExp_generator]; refine LinearPMap.ext (by simp [A,
      LinearPMap.restrictScalars_domain]) fun x _ _ ↦ by
      rw [LinearPMap.restrictScalars_apply, LinearPMap.smul_apply]
      dsimp only [A]; rw [← pauliYOp2D_toLinearMap]; simp [LinearMap.toPMap_apply]
  have hgrp := eq_of_complexGenerator_eq
    (isUnitary_pvmUnitaryGroup (A.spectralPVM isSelfAdjoint_pauliYMat_toPMap)) hU2 (by
      rw [complexGenerator_pvmUnitaryGroup_spectralPVM,
        U2.complexGenerator_eq_of_generator_eq_restrictScalars hU2 hgen])
  ext v : 1; exact (congrArg (· θ v) hgrp).trans (by
    rw [ofBoundedExp_apply, ContinuousLinearMap.coe_restrictScalars',
      normSpace_exp_I_pauliYOp2D_eq_rot2D])
/-- Identify `beamSplitterUnitary θ` with $\exp(\mathrm{i}\theta\,\mathrm{d}\Gamma(\sigma_y))$. -/
theorem beamSplitterUnitary_eq_pvmUnitaryGroup (θ : ℝ) (Ψ : TwoModeField) :
    beamSplitterUnitary θ Ψ = pvmUnitaryGroup ((dGamma (pauliYMat.toEuclideanLin.toPMap ⊤)
      isSelfAdjoint_pauliYMat_toPMap).spectralPVM (isSelfAdjoint_dGamma _
        isSelfAdjoint_pauliYMat_toPMap)) θ Ψ := by
  rw [pvmUnitaryGroup_dGamma_eq_secondQuantUnitary, pvmUnitaryEquiv_pauliYMat_eq_rot2D,
    beamSplitterUnitary_def]
/-- Generator identity $\mathrm{i}\,\mathrm{d}\Gamma(\sigma_y) = \hat{A}_x^\dagger\hat{A}_y -
\hat{A}_x\hat{A}_y^\dagger$ on `numberOp.domain`. -/
theorem I_smul_dGamma_pauliYMat_eq {Ψ : TwoModeField} (hΨ : Ψ ∈ numberOp.domain) :
    ∃ hdom : Ψ ∈ (dGamma (pauliYMat.toEuclideanLin.toPMap ⊤)
        isSelfAdjoint_pauliYMat_toPMap).domain, I • dGamma (pauliYMat.toEuclideanLin.toPMap ⊤)
        isSelfAdjoint_pauliYMat_toPMap ⟨Ψ, hdom⟩ = createOp modeX ⟨annihilOp modeY
        ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain modeY hΨ⟩ - annihilOp modeX ⟨createOp modeY
        ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        createOp_mem_numberOpSqrt_domain modeY hΨ⟩ := by
  let A := pauliYMat.toEuclideanLin.toPMap ⊤
  have hc {T₁ T₂ : E2 →ₗ.[ℂ] E2} (h : T₁ = T₂) (h1 : IsSelfAdjoint T₁) (h2 : IsSelfAdjoint T₂) :
      dGammaSectorOp T₁ h1 = dGammaSectorOp T₂ h2 := by subst h; rfl
  have hpy n : dGammaSectorOp A isSelfAdjoint_pauliYMat_toPMap n =
      (dGammaSector n pauliYOp2D : _ →ₗ[ℂ] _).toPMap ⊤ :=
    (congrFun (hc (show A = (pauliYOp2D : E2 →ₗ[ℂ] E2).toPMap ⊤ by
      simp [A, pauliYOp2D_toLinearMap]) _ _) n).trans
      (dGammaSectorOp_toPMap_top isSelfAdjoint_pauliYOp2D n)
  have hdom (Φ : TwoModeField) n : Φ n ∈ (dGammaSectorOp A
      isSelfAdjoint_pauliYMat_toPMap n).domain := by rw [hpy n, LinearMap.toPMap_domain]; trivial
  have hval (Φ : TwoModeField) n : dGammaSectorOp A isSelfAdjoint_pauliYMat_toPMap n ⟨Φ n, hdom Φ
      n⟩ = dGammaSector n pauliYOp2D (Φ n) :=
    (linearPMap_congr_apply (hpy n) _ (by trivial : Φ n ∈ _)).trans (LinearMap.toPMap_apply _ _ _)
  have hdG : dGamma A isSelfAdjoint_pauliYMat_toPMap = dGammaBounded pauliYOp2D := LinearPMap.ext
    (by ext Φ; rw [dGamma_def, lpDirectSum_domain, mem_lpDirectSumDomain_iff, dGammaBounded_domain]
        change _ ↔ Memℓp (fun n : ℕ ↦ dGammaSector n pauliYOp2D (Φ n)) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        exact ⟨fun ⟨_, s⟩ ↦ by simpa only [hval] using s,
          fun s ↦ ⟨hdom Φ, by simpa only [hval] using s⟩⟩)
    fun Φ h1 _ ↦ lp.ext <| funext fun n ↦ by
      rw [dGammaBounded_apply]; exact (lpDirectSum_apply _ ⟨Φ, h1⟩ n (hdom Φ n)).trans (hval Φ n)
  refine ⟨hdG ▸ numberOp_domain_le_dGammaBounded_domain pauliYOp2D hΨ, ?_⟩
  rw [linearPMap_congr_apply hdG _ (numberOp_domain_le_dGammaBounded_domain pauliYOp2D hΨ),
    ← dGammaBounded_smul I pauliYOp2D hΨ, show I • pauliYOp2D = (innerSL ℂ modeY).smulRight modeX
      - (innerSL ℂ modeX).smulRight modeY from by ext v i; fin_cases i <;> simp [pauliYOp2D_apply,
        inner_modeX_left, inner_modeY_left, smul_apply, ← mul_assoc],
    sub_eq_add_neg, dGammaBounded_add _ _ hΨ, ← neg_one_smul ℂ, dGammaBounded_smul (-1) _ hΨ,
    neg_one_smul, ← sub_eq_add_neg, dGammaBounded_rankOne_eq_createOp_annihilOp modeX modeY hΨ,
    dGammaBounded_rankOne_eq_createOp_annihilOp modeY modeX hΨ, annihilOp_modeX_createOp_modeY hΨ]

section SecondQuantConj
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Second-quantized unitaries preserve every Fock weight domain. -/
theorem secondQuantUnitary_mem_fockWeightDomain_iff (U : H ≃ₗᵢ[ℂ] H) (w : ℕ → ℂ)
    (Ψ : SymFock H) : secondQuantUnitary U Ψ ∈ fockWeightDomain w ↔ Ψ ∈ fockWeightDomain w := by
  simp only [mem_fockWeightDomain_iff_summable, secondQuantUnitary_apply,
    LinearIsometryEquiv.norm_map]
/-- `beamSplitterUnitary θ` preserves `numberOpSqrt.domain`. -/
theorem beamSplitterUnitary_mem_numberOpSqrt_domain_iff (θ : ℝ) (Ψ : TwoModeField) :
    beamSplitterUnitary θ Ψ ∈ numberOpSqrt.domain ↔ Ψ ∈ numberOpSqrt.domain :=
  secondQuantUnitary_mem_fockWeightDomain_iff (rot2D θ) _ Ψ
/-- `beamSplitterUnitary θ` preserves `numberOp.domain`. -/
theorem beamSplitterUnitary_mem_numberOp_domain_iff (θ : ℝ) (Ψ : TwoModeField) :
    beamSplitterUnitary θ Ψ ∈ numberOp.domain ↔ Ψ ∈ numberOp.domain :=
  secondQuantUnitary_mem_fockWeightDomain_iff (rot2D θ) _ Ψ
/-- Bogoliubov conjugation of `annihilOp f` by `secondQuantUnitary U`. -/
theorem secondQuantUnitary_symm_annihilOp_secondQuantUnitary (U : H ≃ₗᵢ[ℂ] H) (f : H)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    (secondQuantUnitary U).symm (annihilOp f ⟨secondQuantUnitary U (Ψ : SymFock H),
        (secondQuantUnitary_mem_fockWeightDomain_iff U _ (Ψ : SymFock H)).mpr Ψ.2⟩) =
      annihilOp (U.symm f) Ψ := lp.ext <| funext fun n ↦ DFunLike.congr_fun
  (ext_symSector_clm fun g ↦ by
    change symEquiv n U.symm (annihilSector n f (symEquiv (n + 1) U (symPow (n + 1) g))) = _
    rw [symEquiv_symPow, annihilSector_symPow, map_smul, symEquiv_symPow, annihilSector_symPow,
      U.symm_apply_apply, ← U.inner_map_map (U.symm f) g, U.apply_symm_apply] :
    (symEquiv n U.symm).toContinuousLinearEquiv.toContinuousLinearMap ∘L annihilSector n f ∘L
      (symEquiv (n + 1) U).toContinuousLinearEquiv.toContinuousLinearMap =
      annihilSector n (U.symm f)) ((Ψ : SymFock H) (n + 1))
/-- Bogoliubov conjugation of `createOp f` by `secondQuantUnitary U`. -/
theorem secondQuantUnitary_symm_createOp_secondQuantUnitary [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H)
    (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    (secondQuantUnitary U).symm (createOp f ⟨secondQuantUnitary U (Ψ : SymFock H),
        (secondQuantUnitary_mem_fockWeightDomain_iff U _ (Ψ : SymFock H)).mpr Ψ.2⟩) =
      createOp (U.symm f) Ψ := lp.ext <| funext fun n ↦ match n with
  | 0 => map_zero (symEquiv 0 U.symm)
  | m + 1 => (symMap_createSector m U.symm.toContinuousLinearEquiv.toContinuousLinearMap f
      _).trans (by congr 1; exact (symEquiv m U).symm_apply_apply _)
/-- Conjugation of `dGammaBounded B` by `secondQuantUnitary U`. -/
theorem secondQuantUnitary_symm_dGammaBounded_secondQuantUnitary [CompleteSpace H]
    (U : H ≃ₗᵢ[ℂ] H) (B : H →L[ℂ] H) {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    (secondQuantUnitary U).symm (dGammaBounded B ⟨secondQuantUnitary U Ψ,
      numberOp_domain_le_dGammaBounded_domain B
        ((secondQuantUnitary_mem_fockWeightDomain_iff U _ Ψ).mpr hΨ)⟩) = dGammaBounded
      (U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L B ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap)
      ⟨Ψ, numberOp_domain_le_dGammaBounded_domain _ hΨ⟩ := lp.ext <| funext fun n ↦ match n with
  | 0 => by rw [secondQuantUnitary_symm, secondQuantUnitary_apply, dGammaBounded_apply,
      dGammaSector_zero, zero_apply, map_zero, dGammaBounded_apply, dGammaSector_zero, zero_apply]
  | m + 1 => by
    let Us := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
    rw [secondQuantUnitary_symm, secondQuantUnitary_apply, dGammaBounded_apply,
      secondQuantUnitary_apply, dGammaBounded_apply]
    exact DFunLike.congr_fun (ext_symSector_clm fun g ↦ by
      change symMap (m + 1) Us (dGammaSector (m + 1) B (symEquiv (m + 1) U
        (symPow (m + 1) g))) = _
      rw [symEquiv_symPow, dGammaSector_symPow_eq_createSector, map_smul, symMap_createSector,
        show symMap m Us (symPow m (U g)) = symPow m g by rw [symMap_symPow]; simp [Us],
        dGammaSector_symPow_eq_createSector]; rfl :
      (symEquiv (m + 1) U.symm).toContinuousLinearEquiv.toContinuousLinearMap ∘L dGammaSector
        (m + 1) B ∘L (symEquiv (m + 1) U).toContinuousLinearEquiv.toContinuousLinearMap =
        dGammaSector (m + 1) (Us ∘L B ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)) _
end SecondQuantConj
/-- Bogoliubov rotation $\hat{R}(\theta)^\dagger \hat{A}_x \hat{R}(\theta) =
\cos\theta\,\hat{A}_x + \sin\theta\,\hat{A}_y$. -/
theorem beamSplitterUnitary_symm_annihilOp_modeX (θ : ℝ)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 2))).domain) :
    (beamSplitterUnitary θ).symm (annihilOp modeX ⟨beamSplitterUnitary θ (Ψ : TwoModeField),
      (beamSplitterUnitary_mem_numberOpSqrt_domain_iff _ _).mpr Ψ.2⟩) = (Real.cos θ : ℂ) •
      annihilOp modeX Ψ + (Real.sin θ : ℂ) • annihilOp modeY Ψ :=
  (secondQuantUnitary_symm_annihilOp_secondQuantUnitary (rot2D θ) modeX Ψ).trans <| by
    rw [rot2D_symm_modeX, annihilOp_add_vec, annihilOp_smul_vec, annihilOp_smul_vec, conj_ofReal,
      conj_ofReal]
/-- Bogoliubov rotation $\hat{R}(\theta)^\dagger \hat{A}_y \hat{R}(\theta) =
-\sin\theta\,\hat{A}_x + \cos\theta\,\hat{A}_y$. -/
theorem beamSplitterUnitary_symm_annihilOp_modeY (θ : ℝ)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 2))).domain) :
    (beamSplitterUnitary θ).symm (annihilOp modeY ⟨beamSplitterUnitary θ (Ψ : TwoModeField),
      (beamSplitterUnitary_mem_numberOpSqrt_domain_iff _ _).mpr Ψ.2⟩) = (-(Real.sin θ : ℂ)) •
      annihilOp modeX Ψ + (Real.cos θ : ℂ) • annihilOp modeY Ψ :=
  (secondQuantUnitary_symm_annihilOp_secondQuantUnitary (rot2D θ) modeY Ψ).trans <| by
    rw [rot2D_symm_modeY, annihilOp_add_vec, annihilOp_smul_vec, annihilOp_smul_vec, map_neg,
      conj_ofReal, conj_ofReal]
/-- Bogoliubov rotation $\hat{R}(\theta)^\dagger \hat{A}_x^\dagger \hat{R}(\theta) =
\cos\theta\,\hat{A}_x^\dagger + \sin\theta\,\hat{A}_y^\dagger$. -/
theorem beamSplitterUnitary_symm_createOp_modeX (θ : ℝ)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 2))).domain) :
    (beamSplitterUnitary θ).symm (createOp modeX ⟨beamSplitterUnitary θ (Ψ : TwoModeField),
      (beamSplitterUnitary_mem_numberOpSqrt_domain_iff _ _).mpr Ψ.2⟩) = (Real.cos θ : ℂ) •
      createOp modeX Ψ + (Real.sin θ : ℂ) • createOp modeY Ψ :=
  (secondQuantUnitary_symm_createOp_secondQuantUnitary (rot2D θ) modeX Ψ).trans <| by
    rw [rot2D_symm_modeX, createOp_add_vec, createOp_smul_vec, createOp_smul_vec]
/-- Bogoliubov rotation $\hat{R}(\theta)^\dagger \hat{A}_y^\dagger \hat{R}(\theta) =
-\sin\theta\,\hat{A}_x^\dagger + \cos\theta\,\hat{A}_y^\dagger$. -/
theorem beamSplitterUnitary_symm_createOp_modeY (θ : ℝ)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 2))).domain) :
    (beamSplitterUnitary θ).symm (createOp modeY ⟨beamSplitterUnitary θ (Ψ : TwoModeField),
      (beamSplitterUnitary_mem_numberOpSqrt_domain_iff _ _).mpr Ψ.2⟩) = (-(Real.sin θ : ℂ)) •
      createOp modeX Ψ + (Real.cos θ : ℂ) • createOp modeY Ψ :=
  (secondQuantUnitary_symm_createOp_secondQuantUnitary (rot2D θ) modeY Ψ).trans <| by
    rw [rot2D_symm_modeY, createOp_add_vec, createOp_smul_vec, createOp_smul_vec]
/-- Negated-angle Bogoliubov rotation $\hat{R}(-\theta)^\dagger \hat{A}_x \hat{R}(-\theta) =
\cos\theta\,\hat{A}_x - \sin\theta\,\hat{A}_y$. -/
theorem beamSplitterUnitary_neg_symm_annihilOp_modeX (θ : ℝ)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 2))).domain) :
    (beamSplitterUnitary (-θ)).symm (annihilOp modeX ⟨beamSplitterUnitary (-θ) (Ψ : TwoModeField),
      (beamSplitterUnitary_mem_numberOpSqrt_domain_iff _ _).mpr Ψ.2⟩) = (Real.cos θ : ℂ) •
      annihilOp modeX Ψ - (Real.sin θ : ℂ) • annihilOp modeY Ψ := by
  rw [beamSplitterUnitary_symm_annihilOp_modeX (-θ), Real.cos_neg, Real.sin_neg, ofReal_neg,
    neg_smul, sub_eq_add_neg]
/-- Negated-angle Bogoliubov rotation $\hat{R}(-\theta)^\dagger \hat{A}_y \hat{R}(-\theta) =
\cos\theta\,\hat{A}_y + \sin\theta\,\hat{A}_x$. -/
theorem beamSplitterUnitary_neg_symm_annihilOp_modeY (θ : ℝ)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 2))).domain) :
    (beamSplitterUnitary (-θ)).symm (annihilOp modeY ⟨beamSplitterUnitary (-θ) (Ψ : TwoModeField),
      (beamSplitterUnitary_mem_numberOpSqrt_domain_iff _ _).mpr Ψ.2⟩) = (Real.cos θ : ℂ) •
      annihilOp modeY Ψ + (Real.sin θ : ℂ) • annihilOp modeX Ψ := by
  rw [beamSplitterUnitary_symm_annihilOp_modeY (-θ), Real.cos_neg, Real.sin_neg, ofReal_neg,
    neg_neg, add_comm]
private lemma ne_neg_smul_expVec {c : ℂ} (hc : c ≠ 0) (v : E2) (h : c • expVec v = -(c • expVec v))
    : False := (smul_eq_zero.mp <| by
  rw [two_mul, add_smul]; exact (congrArg (· + c • expVec v) h).trans (neg_add_cancel _)).elim
  (fun h2 ↦ hc ((mul_eq_zero.mp h2).resolve_left two_ne_zero)) (expVec_ne_zero v)
/-- Case 1 counterexample refuting the literal $\sin\theta$ sign in `main.tex:289`. -/
theorem beamSplitterUnitary_annihilOp_modeX_literal_ne {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    (beamSplitterUnitary θ).symm (annihilOp modeX ⟨beamSplitterUnitary θ (expVec modeY),
      (beamSplitterUnitary_mem_numberOpSqrt_domain_iff θ _).mpr
        (expVec_mem_numberOpSqrt_domain modeY)⟩) ≠ (Real.cos θ : ℂ) • annihilOp modeX ⟨expVec modeY,
      expVec_mem_numberOpSqrt_domain modeY⟩ - (Real.sin θ : ℂ) • annihilOp modeY ⟨expVec modeY,
      expVec_mem_numberOpSqrt_domain modeY⟩ := fun heq ↦ by
  have ha (u v : E2) : annihilOp u (⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩ : NSqrtD E2) =
      ⟪u, v⟫_ℂ • expVec v := annihilOp_expVec u v
  rw [beamSplitterUnitary_symm_annihilOp_modeX θ ⟨expVec modeY,
    expVec_mem_numberOpSqrt_domain modeY⟩, ha, ha, annihilOp_expVec, annihilOp_expVec] at heq
  simp only [inner_modeX_modeY, inner_modeY_self, zero_smul, one_smul, smul_zero, zero_add,
    zero_sub] at heq
  exact ne_neg_smul_expVec (ofReal_ne_zero.mpr hsin) modeY heq
/-- Case 1 counterexample refuting the literal $\sin\theta$ sign in `main.tex:290`. -/
theorem beamSplitterUnitary_annihilOp_modeY_literal_ne :
    (beamSplitterUnitary (Real.pi / 2)).symm (annihilOp modeY ⟨beamSplitterUnitary (Real.pi / 2)
      (expVec modeX), (beamSplitterUnitary_mem_numberOpSqrt_domain_iff _ _).mpr
        (expVec_mem_numberOpSqrt_domain modeX)⟩) ≠ (Real.cos (Real.pi / 2) : ℂ) • annihilOp modeY
      ⟨expVec modeX, expVec_mem_numberOpSqrt_domain modeX⟩ + (Real.sin (Real.pi / 2) : ℂ) •
      annihilOp modeX ⟨expVec modeX, expVec_mem_numberOpSqrt_domain modeX⟩ := fun heq ↦ by
  have ha (u v : E2) : annihilOp u (⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩ : NSqrtD E2) =
      ⟪u, v⟫_ℂ • expVec v := annihilOp_expVec u v
  rw [beamSplitterUnitary_symm_annihilOp_modeY (Real.pi / 2) ⟨expVec modeX,
    expVec_mem_numberOpSqrt_domain modeX⟩, ha, ha, annihilOp_expVec, annihilOp_expVec] at heq
  simp only [inner_modeX_self, inner_modeY_modeX, Real.sin_pi_div_two, Real.cos_pi_div_two,
    ofReal_one, ofReal_zero, zero_smul, one_smul, add_zero, zero_add, neg_smul] at heq
  exact ne_neg_smul_expVec one_ne_zero modeX (by rw [one_smul]; exact heq.symm)

/-! ### 4. Transformed JCM Hamiltonian, $y$-JCM Elimination, and Symmetric Resonance -/
/-- Lifted beam-splitter unitary $\hat{R}(\theta) \otimes \mathbb{I}_{\mathrm{atom}}$. -/
noncomputable def beamSplitterJCMEquiv (θ : ℝ) : Continuous2JCMSpace ≃ₗᵢ[ℂ] Continuous2JCMSpace
    where
  toFun Ψ := jcmVec (beamSplitterUnitary θ (WithLp.fst Ψ))
    (beamSplitterUnitary θ (WithLp.snd Ψ))
  invFun Ψ := jcmVec ((beamSplitterUnitary θ).symm (WithLp.fst Ψ))
    ((beamSplitterUnitary θ).symm (WithLp.snd Ψ))
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' c _ := WithLp.ofLp_injective 2 <| Prod.ext (map_smul _ c _) (map_smul _ c _)
  left_inv _ := WithLp.ofLp_injective 2 <| Prod.ext
    ((beamSplitterUnitary θ).symm_apply_apply _) ((beamSplitterUnitary θ).symm_apply_apply _)
  right_inv _ := WithLp.ofLp_injective 2 <| Prod.ext
    ((beamSplitterUnitary θ).apply_symm_apply _) ((beamSplitterUnitary θ).apply_symm_apply _)
  norm_map' Ψ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖jcmVec (beamSplitterUnitary θ (WithLp.fst Ψ)) _‖ ^ 2 = ‖Ψ‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, jcmVec_fst, jcmVec_snd, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, ← WithLp.prod_norm_sq_eq_of_L2]
lemma beamSplitterJCMEquiv_def (θ : ℝ) (Ψ : Continuous2JCMSpace) : beamSplitterJCMEquiv θ Ψ =
    jcmVec (beamSplitterUnitary θ (WithLp.fst Ψ)) (beamSplitterUnitary θ (WithLp.snd Ψ)) := by rfl
@[simp, grind =] lemma beamSplitterJCMEquiv_apply_fst (θ : ℝ) (Ψ : Continuous2JCMSpace) :
    WithLp.fst (beamSplitterJCMEquiv θ Ψ) = beamSplitterUnitary θ (WithLp.fst Ψ) := by rfl
@[simp, grind =] lemma beamSplitterJCMEquiv_apply_snd (θ : ℝ) (Ψ : Continuous2JCMSpace) :
    WithLp.snd (beamSplitterJCMEquiv θ Ψ) = beamSplitterUnitary θ (WithLp.snd Ψ) := by rfl
@[simp, grind =] lemma beamSplitterJCMEquiv_symm (θ : ℝ) : (beamSplitterJCMEquiv θ).symm =
    beamSplitterJCMEquiv (-θ) := LinearIsometryEquiv.ext fun _ ↦ WithLp.ofLp_injective 2 <|
  Prod.ext (DFunLike.congr_fun (beamSplitterUnitary_symm θ) _)
    (DFunLike.congr_fun (beamSplitterUnitary_symm θ) _)
/-- `beamSplitterJCMEquiv θ` preserves `jcmDomain`. -/
theorem beamSplitterJCMEquiv_mem_jcmDomain_iff (θ : ℝ) (Ψ : Continuous2JCMSpace) :
    beamSplitterJCMEquiv θ Ψ ∈ jcmDomain ↔ Ψ ∈ jcmDomain := by
  simp only [mem_jcmDomain_iff, beamSplitterJCMEquiv_apply_fst, beamSplitterJCMEquiv_apply_snd,
    beamSplitterUnitary_mem_numberOp_domain_iff]
private lemma dGamma_rot2D_proj {θ a b c : ℝ} (B : E2 →L[ℂ] E2) {Φ : TwoModeField}
    (hΦ : Φ ∈ numberOp.domain) (Φ' : (dGammaBounded B).domain) (hΦ' : (Φ' : TwoModeField) =
    beamSplitterUnitary θ Φ) (hconj : (rot2D θ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    ∘L B ∘L (rot2D θ).toContinuousLinearEquiv.toContinuousLinearMap = (a : ℂ) • projX + (b : ℂ) •
    projY + (c : ℂ) • beamSplitterSwap) : (beamSplitterUnitary θ).symm (dGammaBounded B Φ') =
    (a : ℂ) • dGammaBounded projX ⟨Φ, numberOp_domain_le_dGammaBounded_domain projX hΦ⟩ +
    (b : ℂ) • dGammaBounded projY ⟨Φ, numberOp_domain_le_dGammaBounded_domain projY hΦ⟩ +
    (c : ℂ) • dGammaBounded beamSplitterSwap
      ⟨Φ, numberOp_domain_le_dGammaBounded_domain beamSplitterSwap hΦ⟩ := by
  have h0 := secondQuantUnitary_symm_dGammaBounded_secondQuantUnitary (rot2D θ) B hΦ
  rw [hconj, dGammaBounded_add _ _ hΦ, dGammaBounded_add _ _ hΦ, dGammaBounded_smul _ _ hΦ,
    dGammaBounded_smul _ _ hΦ, dGammaBounded_smul _ _ hΦ] at h0
  exact (congrArg (fun x ↦ (beamSplitterUnitary θ).symm (dGammaBounded B x))
    (Subtype.ext hΦ' : Φ' = ⟨secondQuantUnitary (rot2D θ) Φ, _⟩)).trans h0
private lemma annihil_bs_sub {θ : ℝ} (c₁ c₂ : ℝ) (v : E2) (hv : (rot2D θ).symm v =
    (c₁ : ℂ) • modeX + (c₂ : ℂ) • modeY) {Φ : TwoModeField} (hΦ : Φ ∈ numberOp.domain)
    (Φ' : (annihilOp v).domain) (hΦ' : (Φ' : TwoModeField) = beamSplitterUnitary θ Φ) :
    (beamSplitterUnitary θ).symm (annihilOp v Φ') = (c₁ : ℂ) • annihilOp modeX ⟨Φ,
    numberOp_domain_le_numberOpSqrt_domain hΦ⟩ + (c₂ : ℂ) • annihilOp modeY ⟨Φ,
    numberOp_domain_le_numberOpSqrt_domain hΦ⟩ := by
  have h0 := secondQuantUnitary_symm_annihilOp_secondQuantUnitary (rot2D θ) v
    ⟨Φ, numberOp_domain_le_numberOpSqrt_domain hΦ⟩
  dsimp only at h0; rw [hv, annihilOp_add_vec, annihilOp_smul_vec, annihilOp_smul_vec,
    conj_ofReal, conj_ofReal] at h0
  exact (congrArg (fun x ↦ (beamSplitterUnitary θ).symm (annihilOp v x)) (Subtype.ext hΦ' : Φ' =
    ⟨beamSplitterUnitary θ Φ, (annihilOp_domain _).ge
      ((beamSplitterUnitary_mem_numberOpSqrt_domain_iff θ Φ).mpr
        (numberOp_domain_le_numberOpSqrt_domain hΦ))⟩)).trans h0
private lemma create_bs_sub {θ : ℝ} (c₁ c₂ : ℝ) (v : E2) (hv : (rot2D θ).symm v =
    (c₁ : ℂ) • modeX + (c₂ : ℂ) • modeY) {Φ : TwoModeField} (hΦ : Φ ∈ numberOp.domain)
    (Φ' : (createOp v).domain) (hΦ' : (Φ' : TwoModeField) = beamSplitterUnitary θ Φ) :
    (beamSplitterUnitary θ).symm (createOp v Φ') = (c₁ : ℂ) • createOp modeX ⟨Φ,
    numberOp_domain_le_numberOpSqrt_domain hΦ⟩ + (c₂ : ℂ) • createOp modeY ⟨Φ,
    numberOp_domain_le_numberOpSqrt_domain hΦ⟩ := by
  have h0 := secondQuantUnitary_symm_createOp_secondQuantUnitary (rot2D θ) v
    ⟨Φ, numberOp_domain_le_numberOpSqrt_domain hΦ⟩
  dsimp only at h0; rw [hv, createOp_add_vec, createOp_smul_vec, createOp_smul_vec] at h0
  exact (congrArg (fun x ↦ (beamSplitterUnitary θ).symm (createOp v x)) (Subtype.ext hΦ' : Φ' =
    ⟨beamSplitterUnitary θ Φ, (createOp_domain _).ge
      ((beamSplitterUnitary_mem_numberOpSqrt_domain_iff θ Φ).mpr
        (numberOp_domain_le_numberOpSqrt_domain hΦ))⟩)).trans h0
private lemma rot2D_conj_projX (θ : ℝ) :
    (rot2D θ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L projX ∘L
      (rot2D θ).toContinuousLinearEquiv.toContinuousLinearMap =
    ((Real.cos θ ^ 2 : ℝ) : ℂ) • projX + ((Real.sin θ ^ 2 : ℝ) : ℂ) • projY +
      ((Real.cos θ * Real.sin θ : ℝ) : ℂ) • beamSplitterSwap := by
  ext v i; fin_cases i <;> simp [inner_modeX_left, inner_modeY_left] <;> ring
private lemma rot2D_conj_projY (θ : ℝ) :
    (rot2D θ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L projY ∘L
      (rot2D θ).toContinuousLinearEquiv.toContinuousLinearMap =
    ((Real.sin θ ^ 2 : ℝ) : ℂ) • projX + ((Real.cos θ ^ 2 : ℝ) : ℂ) • projY +
      ((-(Real.cos θ * Real.sin θ) : ℝ) : ℂ) • beamSplitterSwap := by
  ext v i; fin_cases i <;> simp [inner_modeX_left, inner_modeY_left] <;> ring
private noncomputable abbrev rotHam (θ ωx ωy Ωa gx gy : ℝ) := continuous2JCBeamSplitterHam
  (ωx * Real.cos θ ^ 2 + ωy * Real.sin θ ^ 2) (ωy * Real.cos θ ^ 2 + ωx * Real.sin θ ^ 2)
  ((ωx - ωy) * Real.cos θ * Real.sin θ) Ωa (gx * Real.cos θ - gy * Real.sin θ)
  (gy * Real.cos θ + gx * Real.sin θ)
private lemma bs_jcm_core (θ ωx ωy gx gy : ℝ) (c : ℂ) {Φ Φ' : TwoModeField}
    (hΦ : Φ ∈ numberOp.domain) (hΦ' : Φ' = beamSplitterUnitary θ Φ) (hΦd : Φ' ∈ numberOp.domain)
    {opX' opY' opX opY : TwoModeField}
    (hx : (beamSplitterUnitary θ).symm opX' = (Real.cos θ : ℂ) • opX + (Real.sin θ : ℂ) • opY)
    (hy : (beamSplitterUnitary θ).symm opY' = ((-Real.sin θ : ℝ) : ℂ) • opX + (Real.cos θ : ℂ) •
    opY) : (beamSplitterUnitary θ).symm ((ωx : ℂ) • dGammaBounded projX
      ⟨Φ', numberOp_domain_le_dGammaBounded_domain projX hΦd⟩ + (ωy : ℂ) • dGammaBounded projY
      ⟨Φ', numberOp_domain_le_dGammaBounded_domain projY hΦd⟩ + c • Φ' + (gx : ℂ) • opX' +
      (gy : ℂ) • opY') =
    ((ωx * Real.cos θ ^ 2 + ωy * Real.sin θ ^ 2 : ℝ) : ℂ) • dGammaBounded projX
      ⟨Φ, numberOp_domain_le_dGammaBounded_domain projX hΦ⟩ +
    ((ωy * Real.cos θ ^ 2 + ωx * Real.sin θ ^ 2 : ℝ) : ℂ) • dGammaBounded projY
      ⟨Φ, numberOp_domain_le_dGammaBounded_domain projY hΦ⟩ +
    (((ωx - ωy) * Real.cos θ * Real.sin θ : ℝ) : ℂ) • dGammaBounded beamSplitterSwap
      ⟨Φ, numberOp_domain_le_dGammaBounded_domain beamSplitterSwap hΦ⟩ +
    c • Φ + ((gx * Real.cos θ - gy * Real.sin θ : ℝ) : ℂ) • opX +
    ((gy * Real.cos θ + gx * Real.sin θ : ℝ) : ℂ) • opY := by
  have hdx := dGamma_rot2D_proj projX hΦ
    ⟨Φ', numberOp_domain_le_dGammaBounded_domain projX hΦd⟩ hΦ' (rot2D_conj_projX θ)
  have hdy := dGamma_rot2D_proj projY hΦ
    ⟨Φ', numberOp_domain_le_dGammaBounded_domain projY hΦd⟩ hΦ' (rot2D_conj_projY θ)
  have h4 : (beamSplitterUnitary θ).symm Φ' = Φ :=
    hΦ' ▸ (beamSplitterUnitary θ).symm_apply_apply Φ
  rw [map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul, hdx,
    hdy, h4, hx, hy]
  simp only [ofReal_add, ofReal_sub, ofReal_mul, ofReal_pow, ofReal_neg]; module
private lemma bs_jcm_fst (θ ωx ωy Ωa gx gy : ℝ) {Ψ : Continuous2JCMSpace} (hΨ : Ψ ∈ jcmDomain) :
    (beamSplitterUnitary θ).symm (WithLp.fst (continuous2JCHam ωx ωy Ωa gx gy
      ⟨beamSplitterJCMEquiv θ Ψ, (beamSplitterJCMEquiv_mem_jcmDomain_iff θ Ψ).mpr hΨ⟩)) =
      WithLp.fst (rotHam θ ωx ωy Ωa gx gy ⟨Ψ, hΨ⟩) := by
  have hBS := (beamSplitterJCMEquiv_mem_jcmDomain_iff θ Ψ).mpr hΨ
  let h1 := ((mem_jcmDomain_iff Ψ).mp hΨ).1; let h2 := ((mem_jcmDomain_iff Ψ).mp hΨ).2
  let hb1 := ((mem_jcmDomain_iff _).mp hBS).1; let hb2 := ((mem_jcmDomain_iff _).mp hBS).2
  have hL := congrArg (beamSplitterUnitary θ).symm (continuous2JCBeamSplitterHam_apply_fst
    ωx ωy 0 Ωa gx gy ⟨beamSplitterJCMEquiv θ Ψ, hBS⟩)
  simp only [ofReal_zero, zero_smul, add_zero] at hL
  have hax := annihil_bs_sub (Real.cos θ) (Real.sin θ) modeX (rot2D_symm_modeX θ) h2
    ⟨WithLp.snd (beamSplitterJCMEquiv θ Ψ), numberOp_domain_le_numberOpSqrt_domain hb2⟩
    (beamSplitterJCMEquiv_apply_snd θ Ψ)
  have hay := annihil_bs_sub (-Real.sin θ) (Real.cos θ) modeY ((rot2D_symm_modeY θ).trans
    (by rw [ofReal_neg])) h2 ⟨WithLp.snd (beamSplitterJCMEquiv θ Ψ),
    numberOp_domain_le_numberOpSqrt_domain hb2⟩ (beamSplitterJCMEquiv_apply_snd θ Ψ)
  have hC := bs_jcm_core θ ωx ωy gx gy ((Ωa / 2 : ℝ) : ℂ) h1
    (beamSplitterJCMEquiv_apply_fst θ Ψ) hb1 hax hay
  exact (hL.trans hC).trans (continuous2JCBeamSplitterHam_apply_fst _ _ _ _ _ _ ⟨Ψ, hΨ⟩).symm
private lemma bsHam_apply_snd (ωx ωy gBS Ωa gx gy : ℝ) {Ψ : Continuous2JCMSpace}
    (hΨ : Ψ ∈ jcmDomain) : WithLp.snd (continuous2JCBeamSplitterHam ωx ωy gBS Ωa gx gy
      ⟨Ψ, mem_continuous2JCBeamSplitterHam_domain hΨ⟩) = (ωx : ℂ) • dGammaBounded projX
      ⟨WithLp.snd Ψ, numberOp_domain_le_dGammaBounded_domain projX
        ((mem_jcmDomain_iff Ψ).mp hΨ).2⟩ +
      (ωy : ℂ) • dGammaBounded projY ⟨WithLp.snd Ψ, numberOp_domain_le_dGammaBounded_domain projY
        ((mem_jcmDomain_iff Ψ).mp hΨ).2⟩ +
      (gBS : ℂ) • dGammaBounded beamSplitterSwap ⟨WithLp.snd Ψ,
        numberOp_domain_le_dGammaBounded_domain beamSplitterSwap
          ((mem_jcmDomain_iff Ψ).mp hΨ).2⟩ +
      ((-(Ωa / 2) : ℝ) : ℂ) • WithLp.snd Ψ +
      (gx : ℂ) • createOp modeX ⟨WithLp.fst Ψ,
        numberOp_domain_le_numberOpSqrt_domain ((mem_jcmDomain_iff Ψ).mp hΨ).1⟩ +
      (gy : ℂ) • createOp modeY ⟨WithLp.fst Ψ,
        numberOp_domain_le_numberOpSqrt_domain ((mem_jcmDomain_iff Ψ).mp hΨ).1⟩ := by
  have h := continuous2JCBeamSplitterHam_apply_snd ωx ωy gBS Ωa gx gy
    ⟨Ψ, mem_continuous2JCBeamSplitterHam_domain hΨ⟩
  rw [sub_eq_add_neg _ (((Ωa / 2 : ℝ) : ℂ) • _), ← neg_smul, ← ofReal_neg] at h; exact h
private lemma bs_jcm_snd (θ ωx ωy Ωa gx gy : ℝ) {Ψ : Continuous2JCMSpace} (hΨ : Ψ ∈ jcmDomain) :
    (beamSplitterUnitary θ).symm (WithLp.snd (continuous2JCHam ωx ωy Ωa gx gy
      ⟨beamSplitterJCMEquiv θ Ψ, (beamSplitterJCMEquiv_mem_jcmDomain_iff θ Ψ).mpr hΨ⟩)) =
      WithLp.snd (rotHam θ ωx ωy Ωa gx gy ⟨Ψ, hΨ⟩) := by
  have hBS := (beamSplitterJCMEquiv_mem_jcmDomain_iff θ Ψ).mpr hΨ
  let h1 := ((mem_jcmDomain_iff Ψ).mp hΨ).1; let h2 := ((mem_jcmDomain_iff Ψ).mp hΨ).2
  let hb1 := ((mem_jcmDomain_iff _).mp hBS).1; let hb2 := ((mem_jcmDomain_iff _).mp hBS).2
  have hL := congrArg (beamSplitterUnitary θ).symm (bsHam_apply_snd ωx ωy 0 Ωa gx gy hBS)
  simp only [ofReal_zero, zero_smul, add_zero] at hL
  have hcx := create_bs_sub (Real.cos θ) (Real.sin θ) modeX (rot2D_symm_modeX θ) h1
    ⟨WithLp.fst (beamSplitterJCMEquiv θ Ψ), numberOp_domain_le_numberOpSqrt_domain hb1⟩
    (beamSplitterJCMEquiv_apply_fst θ Ψ)
  have hcy := create_bs_sub (-Real.sin θ) (Real.cos θ) modeY ((rot2D_symm_modeY θ).trans
    (by rw [ofReal_neg])) h1 ⟨WithLp.fst (beamSplitterJCMEquiv θ Ψ),
    numberOp_domain_le_numberOpSqrt_domain hb1⟩ (beamSplitterJCMEquiv_apply_fst θ Ψ)
  have hC := bs_jcm_core θ ωx ωy gx gy ((-(Ωa / 2) : ℝ) : ℂ) h2
    (beamSplitterJCMEquiv_apply_snd θ Ψ) hb2 hcx hcy
  exact (hL.trans hC).trans (bsHam_apply_snd _ _ _ _ _ _ hΨ).symm
/-- **Repaired rotated Hamiltonian conjugation (`main.tex:296-297`)**: exact transformed JCM
plus beam-splitter term $(\omega_x - \omega_y)\cos\theta\sin\theta$. -/
theorem beamSplitterJCMEquiv_symm_continuous2JCHam (θ ωx ωy Ωa gx gy : ℝ)
    {Ψ : Continuous2JCMSpace} (hΨ : Ψ ∈ jcmDomain) :
    (beamSplitterJCMEquiv θ).symm (continuous2JCHam ωx ωy Ωa gx gy ⟨beamSplitterJCMEquiv θ Ψ,
        mem_continuous2JCBeamSplitterHam_domain
          ((beamSplitterJCMEquiv_mem_jcmDomain_iff θ Ψ).mpr hΨ)⟩) =
      continuous2JCBeamSplitterHam (ωx * Real.cos θ ^ 2 + ωy * Real.sin θ ^ 2)
        (ωy * Real.cos θ ^ 2 + ωx * Real.sin θ ^ 2) ((ωx - ωy) * Real.cos θ * Real.sin θ)
        Ωa (gx * Real.cos θ - gy * Real.sin θ) (gy * Real.cos θ + gx * Real.sin θ)
        ⟨Ψ, mem_continuous2JCBeamSplitterHam_domain hΨ⟩ :=
  WithLp.ofLp_injective 2 <| Prod.ext (bs_jcm_fst θ ωx ωy Ωa gx gy hΨ)
    (bs_jcm_snd θ ωx ωy Ωa gx gy hΨ)
private lemma jcmBS_modeX_inner_modeY (wx wy gBS gx gy : ℝ)
    (h : jcmVec (expVec modeX) 0 ∈ (continuous2JCBeamSplitterHam wx wy gBS 0 gx gy).domain) :
    ⟪jcmVec (expVec modeY) 0, continuous2JCBeamSplitterHam wx wy gBS 0 gx gy
      ⟨jcmVec (expVec modeX) 0, h⟩⟫_ℂ = gBS := by
  have h0 (v : E2) (p : (0 : TwoModeField) ∈ (annihilOp v).domain) :
      (annihilOp v) ⟨0, p⟩ = 0 := (annihilOp v).map_zero
  rw [WithLp.prod_inner_apply]; simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, jcmVec_fst,
    jcmVec_snd, continuous2JCBeamSplitterHam_apply_fst, inner_zero_left, add_zero, inner_add_right,
    inner_smul_right, inner_expVec_dGammaBounded_expVec_priv, projX_apply, projY_apply,
    beamSplitterSwap_apply, inner_modeX_self, inner_modeY_modeX, inner_modeY_self, zero_smul,
    one_smul, zero_add, exp_zero, mul_one, mul_zero, h0, zero_div, ofReal_zero, smul_zero,
    inner_zero_right]
/-- Case 1 counterexample refuting the missing $(\omega_x - \omega_y)$ factor (`main.tex:296`). -/
theorem continuous2JCHam_rotated_missing_freq_diff_ne :
    let Ψ := jcmVec (expVec modeX) 0
    let hΨ : Ψ ∈ jcmDomain := (mem_jcmDomain_iff Ψ).mpr (by simp [Ψ, expVec_mem_numberOp_domain])
    (beamSplitterJCMEquiv (Real.pi / 4)).symm (continuous2JCHam 1 1 0 0 0
        ⟨beamSplitterJCMEquiv (Real.pi / 4) Ψ, mem_continuous2JCBeamSplitterHam_domain
          ((beamSplitterJCMEquiv_mem_jcmDomain_iff _ _).mpr hΨ)⟩) ≠
      continuous2JCBeamSplitterHam
        (1 * Real.cos (Real.pi / 4) ^ 2 + 1 * Real.sin (Real.pi / 4) ^ 2)
        (1 * Real.cos (Real.pi / 4) ^ 2 + 1 * Real.sin (Real.pi / 4) ^ 2)
        (Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4)) 0 0 0
        ⟨Ψ, mem_continuous2JCBeamSplitterHam_domain hΨ⟩ := fun heq ↦ by
  rw [beamSplitterJCMEquiv_symm_continuous2JCHam (Real.pi / 4) 1 1 0 0 0
    ((mem_jcmDomain_iff _).mpr (by simp [expVec_mem_numberOp_domain]))] at heq
  have hi := congrArg (⟪jcmVec (expVec modeY) 0, ·⟫_ℂ) heq
  rw [jcmBS_modeX_inner_modeY, jcmBS_modeX_inner_modeY, Real.cos_pi_div_four,
    Real.sin_pi_div_four] at hi; norm_num at hi
private lemma jcmBS_vac_inner (u : E2) (wx wy gBS a b : ℝ)
    (h : jcmVec vacuum 0 ∈ (continuous2JCBeamSplitterHam wx wy gBS 0 a b).domain) :
    ⟪jcmVec 0 (expVec u), continuous2JCBeamSplitterHam wx wy gBS 0 a b ⟨jcmVec vacuum 0, h⟩⟫_ℂ =
      (a : ℂ) * ⟪u, modeX⟫_ℂ + (b : ℂ) * ⟪u, modeY⟫_ℂ := by
  have hd0 (B : E2 →L[ℂ] E2) (p : (0 : TwoModeField) ∈ (dGammaBounded B).domain) :
      (dGammaBounded B) ⟨0, p⟩ = 0 := (dGammaBounded B).map_zero
  have hcr (v : E2) :
      ⟪expVec u, createOp v ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩⟫_ℂ = ⟪u, v⟫_ℂ := by
    have h1 : ⟪expVec u, createOp v ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩⟫_ℂ =
        ⟪annihilOp v ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩, vacuum⟫_ℂ :=
      (annihilOp_isFormalAdjoint_createOp v ⟨_, _⟩ ⟨_, _⟩).symm
    rw [h1, annihilOp_expVec, inner_smul_left, ← expVec_zero_vec, inner_expVec, inner_zero_right,
      exp_zero, mul_one, inner_conj_symm]
  rw [WithLp.prod_inner_apply]; simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, jcmVec_fst,
    jcmVec_snd, continuous2JCBeamSplitterHam_apply_snd, hd0, inner_zero_left, zero_add, zero_div,
    ofReal_zero, smul_zero, zero_sub, add_zero, inner_add_right, inner_smul_right, neg_zero,
    hcr modeX, hcr modeY]
/-- Case 1 counterexample refuting the literal both-`+` JCM coupling signs in `main.tex:297`. -/
theorem continuous2JCHam_rotated_plus_sign_ne :
    let Ψ := jcmVec vacuum 0
    let hΨ : Ψ ∈ jcmDomain := (mem_jcmDomain_iff Ψ).mpr (by simp [Ψ, vacuum_mem_numberOp_domain])
    ((beamSplitterJCMEquiv (Real.pi / 2)).symm (continuous2JCHam 0 0 0 1 1
        ⟨beamSplitterJCMEquiv (Real.pi / 2) Ψ, mem_continuous2JCBeamSplitterHam_domain
          ((beamSplitterJCMEquiv_mem_jcmDomain_iff _ _).mpr hΨ)⟩) ≠ continuous2JCBeamSplitterHam
        0 0 0 0 (1 * Real.cos (Real.pi / 2) + 1 * Real.sin (Real.pi / 2))
        (1 * Real.cos (Real.pi / 2) + 1 * Real.sin (Real.pi / 2))
        ⟨Ψ, mem_continuous2JCBeamSplitterHam_domain hΨ⟩) ∧
    ((beamSplitterJCMEquiv (-(Real.pi / 2))).symm (continuous2JCHam 0 0 0 1 1
        ⟨beamSplitterJCMEquiv (-(Real.pi / 2)) Ψ, mem_continuous2JCBeamSplitterHam_domain
          ((beamSplitterJCMEquiv_mem_jcmDomain_iff _ _).mpr hΨ)⟩) ≠ continuous2JCBeamSplitterHam
        0 0 0 0 (1 * Real.cos (Real.pi / 2) + 1 * Real.sin (Real.pi / 2))
        (1 * Real.cos (Real.pi / 2) + 1 * Real.sin (Real.pi / 2))
        ⟨Ψ, mem_continuous2JCBeamSplitterHam_domain hΨ⟩) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [beamSplitterJCMEquiv_symm_continuous2JCHam (Real.pi / 2) 0 0 0 1 1
      ((mem_jcmDomain_iff _).mpr (by simp [vacuum_mem_numberOp_domain]))] at h1
    have hi := congrArg (⟪jcmVec 0 (expVec modeX), ·⟫_ℂ) h1
    rw [jcmBS_vac_inner, jcmBS_vac_inner, inner_modeX_self, inner_modeX_modeY,
      Real.cos_pi_div_two, Real.sin_pi_div_two] at hi; norm_num at hi
  · rw [beamSplitterJCMEquiv_symm_continuous2JCHam (-(Real.pi / 2)) 0 0 0 1 1
      ((mem_jcmDomain_iff _).mpr (by simp [vacuum_mem_numberOp_domain]))] at h2
    have hi := congrArg (⟪jcmVec 0 (expVec modeY), ·⟫_ℂ) h2
    rw [jcmBS_vac_inner, jcmBS_vac_inner, inner_modeY_modeX, inner_modeY_self, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] at hi; norm_num at hi
private lemma sum_sq_pos {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < a ^ 2 + b ^ 2 :=
  h.elim (fun _ ↦ by positivity) (fun _ ↦ by positivity)
/-- Existence of a real mixing angle $\theta$ eliminating the $y$-mode JCM coupling when
$(g_x, g_y) \ne (0, 0)$. -/
theorem exists_beamSplitterAngle_elim_y (gx gy : ℝ) (h : gx ≠ 0 ∨ gy ≠ 0) :
    ∃ θ : ℝ, Real.cos θ = gx / Real.sqrt (gx ^ 2 + gy ^ 2) ∧
      Real.sin θ = -gy / Real.sqrt (gx ^ 2 + gy ^ 2) := by
  have hsq := sum_sq_pos h; let r := Real.sqrt (gx ^ 2 + gy ^ 2); let z : ℂ := ⟨gx / r, -gy / r⟩
  have hn : ‖z‖ = 1 := by
    rw [norm_def, normSq_apply, show (gx / r) * (gx / r) + (-gy / r) * (-gy / r) =
      (gx ^ 2 + gy ^ 2) / r ^ 2 by ring, Real.sq_sqrt hsq.le, div_self hsq.ne', Real.sqrt_one]
  have hexp : exp ((z.arg : ℂ) * I) = z := by simpa [hn] using norm_mul_exp_arg_mul_I z
  exact ⟨z.arg, by rw [← exp_ofReal_mul_I_re, hexp], by rw [← exp_ofReal_mul_I_im, hexp]⟩
/-- **$y$-JCM elimination theorem (`main.tex:300-304`)** at any matching angle $\theta$. -/
theorem continuous2JCHam_elim_y_of_angle {ωx ωy Ωa gx gy θ : ℝ} (h : gx ≠ 0 ∨ gy ≠ 0)
    (hcos : Real.cos θ = gx / Real.sqrt (gx ^ 2 + gy ^ 2))
    (hsin : Real.sin θ = -gy / Real.sqrt (gx ^ 2 + gy ^ 2)) {Ψ : Continuous2JCMSpace}
    (hΨ : Ψ ∈ jcmDomain) : (beamSplitterJCMEquiv θ).symm (continuous2JCHam ωx ωy Ωa gx gy
      ⟨beamSplitterJCMEquiv θ Ψ, mem_continuous2JCBeamSplitterHam_domain
        ((beamSplitterJCMEquiv_mem_jcmDomain_iff θ Ψ).mpr hΨ)⟩) =
      continuous2JCBeamSplitterHam ((ωx * gx ^ 2 + ωy * gy ^ 2) / (gx ^ 2 + gy ^ 2))
        ((ωy * gx ^ 2 + ωx * gy ^ 2) / (gx ^ 2 + gy ^ 2)) (gx * gy * (ωy - ωx) /
        (gx ^ 2 + gy ^ 2)) Ωa (Real.sqrt (gx ^ 2 + gy ^ 2)) 0
        ⟨Ψ, mem_continuous2JCBeamSplitterHam_domain hΨ⟩ := by
  have hsq := sum_sq_pos h; have hr_sq := Real.sq_sqrt hsq.le
  have hr_ne : Real.sqrt (gx ^ 2 + gy ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
  have hsc (a b : ℝ) : a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 = (a * gx ^ 2 + b * gy ^ 2) /
      (gx ^ 2 + gy ^ 2) := by rw [hcos, hsin]; field_simp [hr_ne]; rw [hr_sq]
  rw [beamSplitterJCMEquiv_symm_continuous2JCHam θ ωx ωy Ωa gx gy hΨ, hsc ωx ωy, hsc ωy ωx,
    show (ωx - ωy) * Real.cos θ * Real.sin θ = gx * gy * (ωy - ωx) / (gx ^ 2 + gy ^ 2) by
      rw [hcos, hsin]; field_simp [hr_ne]; rw [hr_sq]; ring, show gx * Real.cos θ - gy * Real.sin θ
      = Real.sqrt (gx ^ 2 + gy ^ 2) by rw [hcos, hsin]; field_simp [hr_ne]; rw [hr_sq]; ring,
    show gy * Real.cos θ + gx * Real.sin θ = 0 by rw [hcos, hsin]; ring]
/-- Existential **$y$-JCM elimination theorem** (`main.tex:300-304`). -/
theorem exists_beamSplitterAngle_continuous2JCHam_elim_y (ωx ωy Ωa gx gy : ℝ)
    (h : gx ≠ 0 ∨ gy ≠ 0) : ∃ θ : ℝ, ∀ {Ψ : Continuous2JCMSpace} (hΨ : Ψ ∈ jcmDomain),
      (beamSplitterJCMEquiv θ).symm (continuous2JCHam ωx ωy Ωa gx gy ⟨beamSplitterJCMEquiv θ Ψ,
        mem_continuous2JCBeamSplitterHam_domain
          ((beamSplitterJCMEquiv_mem_jcmDomain_iff θ Ψ).mpr hΨ)⟩) =
        continuous2JCBeamSplitterHam ((ωx * gx ^ 2 + ωy * gy ^ 2) / (gx ^ 2 + gy ^ 2))
          ((ωy * gx ^ 2 + ωx * gy ^ 2) / (gx ^ 2 + gy ^ 2)) (gx * gy * (ωy - ωx) /
          (gx ^ 2 + gy ^ 2)) Ωa (Real.sqrt (gx ^ 2 + gy ^ 2)) 0
          ⟨Ψ, mem_continuous2JCBeamSplitterHam_domain hΨ⟩ :=
  let ⟨_, hc, hs⟩ := exists_beamSplitterAngle_elim_y gx gy h
  ⟨_, fun hΨ ↦ continuous2JCHam_elim_y_of_angle h hc hs hΨ⟩
/-- Case 1 counterexample refuting the literal $\bar{g}$ formula in `main.tex:304`. -/
theorem beamSplitterCoeff_elim_y_literal_ne :
    (1 * 1 * (0 - 1 : ℝ) / (1 ^ 2 + 1 ^ 2 : ℝ) ≠ -2 * 1 * 1 * (1 - 0 : ℝ) / (1 ^ 2 : ℝ)) ∧
    (let Ψ := jcmVec (expVec modeX) 0
     let hΨ : Ψ ∈ jcmDomain := (mem_jcmDomain_iff Ψ).mpr (by simp [Ψ, expVec_mem_numberOp_domain])
     (beamSplitterJCMEquiv (-Real.pi / 4)).symm (continuous2JCHam 1 0 0 1 1
        ⟨beamSplitterJCMEquiv (-Real.pi / 4) Ψ, mem_continuous2JCBeamSplitterHam_domain
          ((beamSplitterJCMEquiv_mem_jcmDomain_iff _ _).mpr hΨ)⟩) ≠ continuous2JCBeamSplitterHam
        ((1 * 1 ^ 2 + 0 * 1 ^ 2) / (1 ^ 2 + 1 ^ 2)) ((0 * 1 ^ 2 + 1 * 1 ^ 2) / (1 ^ 2 + 1 ^ 2))
        (-2 * 1 * 1 * (1 - 0) / 1 ^ 2) 0 (Real.sqrt (1 ^ 2 + 1 ^ 2)) 0
        ⟨Ψ, mem_continuous2JCBeamSplitterHam_domain hΨ⟩) := by
  refine ⟨by norm_num, fun heq ↦ ?_⟩
  rw [beamSplitterJCMEquiv_symm_continuous2JCHam (-Real.pi / 4) 1 0 0 1 1
    ((mem_jcmDomain_iff _).mpr (by simp [expVec_mem_numberOp_domain]))] at heq
  have hi := congrArg (fun v ↦ (⟪jcmVec (expVec modeY) 0, v⟫_ℂ).re) heq
  rw [jcmBS_modeX_inner_modeY, jcmBS_modeX_inner_modeY] at hi
  simp only [ofReal_re, neg_div, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four] at hi; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
/-- **Symmetric resonance corollary (`main.tex:139, 300-304`)**: at $\omega_x = \omega_y,
$g_x = g_y$, $\theta = -\pi/4$ gives a 1-mode $x$-JCM with coupling $\sqrt{2}\,g$. -/
theorem continuous2JCHam_symmetric_resonance (ω Ωa g : ℝ) {Ψ : Continuous2JCMSpace}
    (hΨ : Ψ ∈ jcmDomain) : (beamSplitterJCMEquiv (-Real.pi / 4)).symm (continuous2JCHam ω ω Ωa g g
      ⟨beamSplitterJCMEquiv (-Real.pi / 4) Ψ, mem_continuous2JCBeamSplitterHam_domain
        ((beamSplitterJCMEquiv_mem_jcmDomain_iff _ _).mpr hΨ)⟩) =
      continuous2JCHam ω ω Ωa (Real.sqrt 2 * g) 0
        ⟨Ψ, mem_continuous2JCBeamSplitterHam_domain hΨ⟩ := by
  have hcs : Real.cos (-Real.pi / 4) = Real.sqrt 2 / 2 ∧
      Real.sin (-Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [neg_div, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; simp
  refine (beamSplitterJCMEquiv_symm_continuous2JCHam (-Real.pi / 4) ω ω Ωa g g hΨ).trans ?_
  rw [show ω * Real.cos (-Real.pi / 4) ^ 2 + ω * Real.sin (-Real.pi / 4) ^ 2 = ω by
      rw [hcs.1, hcs.2]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring, show (ω - ω) * Real.cos
      (-Real.pi / 4) * Real.sin (-Real.pi / 4) = 0 by ring, show g * Real.cos (-Real.pi / 4) -
      g * Real.sin (-Real.pi / 4) = Real.sqrt 2 * g by rw [hcs.1, hcs.2]; ring,
    show g * Real.cos (-Real.pi / 4) + g * Real.sin (-Real.pi / 4) = 0 by rw [hcs.1, hcs.2]; ring]

end Papers.arxiv_2509_07215
