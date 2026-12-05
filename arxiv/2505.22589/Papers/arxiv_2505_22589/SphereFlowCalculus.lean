module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22589.SphereDeformation

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Coordinate-Chart Calculus for Warped-Sphere Generalized Ricci Flow

This module formalizes the abstract sphere coordinate-chart framework and first-order
tensor/flux calculus used in Section 2.3 and Section 3.3 of Bychkov and Litvinov, *On dual
regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models* (`arXiv:2505.22589v2`), proved under
standard Lean axioms:

1. **Sphere coordinate charts**: `SphereCoord` (`theta`, `phi`, `chi`), `SphereChart`, its regular
   open chart `SphereChart.regSet`, coordinate sum decomposition `SphereChart.sum_sphereCoord`, and
   partial derivative projection `SphereChart.coordDeriv_angles`.
2. **Chart-level geometric coefficients**: `dKind`, `SphereChart.realD`, `SphereChart.realB`,
   `vTheta`, `SphereChart.realV`, `wPhi`, `SphereChart.realW`, `uThetaKind`, `uKind`, `hThetaPair`,
   `hKind`, and `hSqKind`.
3. **First-order and contraction identities**: `SphereChart.diagLogHalf_eq_uKind`,
   `SphereChart.trace_sub_two_v`, `SphereChart.hForm_eq_hKind`, and
   `SphereChart.quarter_hSquared_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

/-! ### 1. Sphere Coordinate Charts and Angle Projections -/

/-- Coordinate-chart labeling of sphere angles `(θ, φ, χ)` with `N` polar-azimuthal levels. -/
inductive SphereCoord (N : ℕ) where
  | theta (k : Fin N)
  | phi (k : Fin N)
  | chi
  deriving DecidableEq

/-- Coordinate-chart partition of `Fin n` into polar angles `θ_k`, optional azimuthal angles
`φ_k`, and an optional fiber angle `χ` for generalized Ricci flow on warped spheres. -/
structure SphereChart where
  /-- Number of polar-azimuthal levels `N ≥ 1`. -/
  N : ℕ
  /-- Positivity bound `1 ≤ N`. -/
  hN : 1 ≤ N
  /-- Total coordinate dimension `n`. -/
  n : ℕ
  /-- Coordinate label assigned to each chart index `Fin n`. -/
  kind : Fin n → SphereCoord N
  /-- Chart index of the `k`-th polar angle `θ_k`. -/
  thetaIdx : Fin N → Fin n
  /-- Optional chart index of the `k`-th azimuthal angle `φ_k`. -/
  phiOpt : Fin N → Option (Fin n)
  /-- Optional chart index of the odd-sphere fiber coordinate `χ`. -/
  chiOpt : Option (Fin n)
  /-- Characterization of polar coordinate indices. -/
  kind_iff_theta : ∀ i k, kind i = .theta k ↔ i = thetaIdx k
  /-- Characterization of azimuthal coordinate indices. -/
  kind_iff_phi : ∀ i k, kind i = .phi k ↔ phiOpt k = some i
  /-- Characterization of the fiber coordinate index. -/
  kind_iff_chi : ∀ i, kind i = .chi ↔ chiOpt = some i
  /-- Every azimuthal coordinate `φ_k` with `0 < k` is present in the chart. -/
  phiOpt_pos : ∀ k : Fin N, 0 < k.1 → (phiOpt k).isSome

/-- Indicator weight `1` if the lowest azimuthal coordinate `φ_0` is present, else `0`. -/
def SphereChart.m0 (cfg : SphereChart) : ℝ :=
  if (cfg.phiOpt ⟨0, cfg.hN⟩).isSome then 1 else 0

theorem SphereChart.m0_def (cfg : SphereChart) :
    cfg.m0 = if (cfg.phiOpt ⟨0, cfg.hN⟩).isSome then 1 else 0 := by rfl

@[simp] theorem SphereChart.m0_apply (cfg : SphereChart) :
    cfg.m0 = if (cfg.phiOpt ⟨0, cfg.hN⟩).isSome then 1 else 0 := by rfl

/-- Indicator weight `1` if the fiber coordinate `χ` is present, else `0`. -/
def SphereChart.mChi (cfg : SphereChart) : ℝ := if cfg.chiOpt.isSome then 1 else 0

theorem SphereChart.mChi_def (cfg : SphereChart) :
    cfg.mChi = if cfg.chiOpt.isSome then 1 else 0 := by rfl

@[simp] theorem SphereChart.mChi_apply (cfg : SphereChart) :
    cfg.mChi = if cfg.chiOpt.isSome then 1 else 0 := by rfl

/-- Polar angle vector `θ : Fin cfg.N → ℝ` extracted from chart coordinates `y : Fin cfg.n → ℝ`. -/
def SphereChart.angles (cfg : SphereChart) (y : Fin cfg.n → ℝ) : Fin cfg.N → ℝ :=
  fun k ↦ y (cfg.thetaIdx k)

theorem SphereChart.angles_def (cfg : SphereChart) (y : Fin cfg.n → ℝ) :
    cfg.angles y = fun k ↦ y (cfg.thetaIdx k) := by rfl

@[simp] theorem SphereChart.angles_apply (cfg : SphereChart) (y : Fin cfg.n → ℝ) (k : Fin cfg.N) :
    cfg.angles y k = y (cfg.thetaIdx k) := by rfl

/-- Regular open chart locus where `sin(θ_k) ≠ 0` and `cos(θ_k) ≠ 0` for all `k`. -/
def SphereChart.regSet (cfg : SphereChart) : Set (Fin cfg.n → ℝ) :=
  {y | ∀ k : Fin cfg.N, Real.sin (cfg.angles y k) ≠ 0 ∧ Real.cos (cfg.angles y k) ≠ 0}

theorem SphereChart.regSet_def (cfg : SphereChart) :
    cfg.regSet = {y | ∀ k : Fin cfg.N,
      Real.sin (cfg.angles y k) ≠ 0 ∧ Real.cos (cfg.angles y k) ≠ 0} := by rfl

@[simp] theorem SphereChart.mem_regSet_iff (cfg : SphereChart) (y : Fin cfg.n → ℝ) :
    y ∈ cfg.regSet ↔
      ∀ k : Fin cfg.N, Real.sin (cfg.angles y k) ≠ 0 ∧ Real.cos (cfg.angles y k) ≠ 0 := Iff.rfl

/-- Openness of the regular chart locus `cfg.regSet`. -/
theorem SphereChart.isOpen_regSet (cfg : SphereChart) : IsOpen cfg.regSet := by
  rw [show cfg.regSet = ⋂ k : Fin cfg.N,
      ((fun y : Fin cfg.n → ℝ ↦ Real.sin (y (cfg.thetaIdx k))) ⁻¹' {0}ᶜ ∩
        (fun y : Fin cfg.n → ℝ ↦ Real.cos (y (cfg.thetaIdx k))) ⁻¹' {0}ᶜ) by
    ext y; simp [SphereChart.mem_regSet_iff, SphereChart.angles_apply]]
  exact isOpen_iInter_of_finite fun k ↦
    (isOpen_compl_singleton.preimage (Real.continuous_sin.comp (continuous_apply _))).inter
      (isOpen_compl_singleton.preimage (Real.continuous_cos.comp (continuous_apply _)))

/-- The index `cfg.thetaIdx k` has coordinate label `.theta k`. -/
theorem SphereChart.kind_thetaIdx (cfg : SphereChart) (k : Fin cfg.N) :
    cfg.kind (cfg.thetaIdx k) = .theta k := (cfg.kind_iff_theta _ _).mpr rfl

/-- Injectivity of `cfg.thetaIdx`. -/
theorem SphereChart.thetaIdx_injective (cfg : SphereChart) :
    Function.Injective cfg.thetaIdx := fun a b hab ↦ by
  have h := cfg.kind_thetaIdx a; rw [hab, cfg.kind_thetaIdx] at h
  exact SphereCoord.theta.inj h.symm

/-- Updating coordinate `cfg.thetaIdx a` updates `cfg.angles y` at `a`. -/
theorem SphereChart.angles_update_theta (cfg : SphereChart)
    (y : Fin cfg.n → ℝ) (a : Fin cfg.N) (s : ℝ) :
    cfg.angles (Function.update y (cfg.thetaIdx a) s) = Function.update (cfg.angles y) a s := by
  ext k; by_cases hka : k = a
  · subst hka; simp [SphereChart.angles_apply]
  · simp [SphereChart.angles_apply, Function.update_of_ne hka,
      Function.update_of_ne (cfg.thetaIdx_injective.ne hka)]

/-- Updating a non-polar coordinate leaves `cfg.angles y` invariant. -/
theorem SphereChart.angles_update_nonTheta (cfg : SphereChart)
    {y : Fin cfg.n → ℝ} {i : Fin cfg.n} (hi : ∀ a, cfg.kind i ≠ .theta a) (s : ℝ) :
    cfg.angles (Function.update y i s) = cfg.angles y := by
  ext k; simp [SphereChart.angles_apply,
    Function.update_of_ne (fun h ↦ hi k (h ▸ cfg.kind_thetaIdx k) : cfg.thetaIdx k ≠ i)]

/-- Whenever `cfg.kind i = .phi k`, the effective multiplicity `mNat cfg.m0 k.1` is `1`. -/
theorem SphereChart.mNat_eq_one_of_kind_phi (cfg : SphereChart)
    {i : Fin cfg.n} {k : Fin cfg.N} (hi : cfg.kind i = .phi k) : mNat cfg.m0 k.1 = 1 := by
  by_cases hk0 : k.1 = 0
  · have hk : k = ⟨0, cfg.hN⟩ := Fin.ext hk0; subst hk
    simp [mNat_apply, SphereChart.m0_apply, (cfg.kind_iff_phi i ⟨0, cfg.hN⟩).mp hi]
  · simp [mNat_apply, hk0]

/-- Whenever `cfg.kind i = .chi`, the fiber multiplicity `cfg.mChi` is `1`. -/
theorem SphereChart.mChi_eq_one_of_kind_chi (cfg : SphereChart)
    {i : Fin cfg.n} (hi : cfg.kind i = .chi) : cfg.mChi = 1 := by
  simp [SphereChart.mChi_apply, (cfg.kind_iff_chi i).mp hi]

/-- Sum decomposition over `Fin cfg.n` grouped by `SphereCoord` labels. -/
theorem SphereChart.sum_sphereCoord (cfg : SphereChart)
    (g : SphereCoord cfg.N → ℝ) : (∑ i : Fin cfg.n, g (cfg.kind i)) =
      (∑ k : Fin cfg.N, g (.theta k)) +
        (∑ k : Fin cfg.N, mNat cfg.m0 k.1 * g (.phi k)) + cfg.mChi * g .chi := by
  have hpart : ∀ i : Fin cfg.n, g (cfg.kind i) =
      (∑ k : Fin cfg.N, if cfg.kind i = .theta k then g (.theta k) else 0) +
        (∑ k : Fin cfg.N, if cfg.kind i = .phi k then g (.phi k) else 0) +
        (if cfg.kind i = .chi then g .chi else 0) := fun i ↦ by cases h : cfg.kind i <;> simp
  rw [Finset.sum_congr rfl fun i _ ↦ hpart i, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin cfg.n, ∑ k : Fin cfg.N,
      if cfg.kind i = .theta k then g (.theta k) else 0) = ∑ k : Fin cfg.N, g (.theta k) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp [cfg.kind_iff_theta]
  have h2 : (∑ i : Fin cfg.n, ∑ k : Fin cfg.N,
      if cfg.kind i = .phi k then g (.phi k) else 0) =
      ∑ k : Fin cfg.N, mNat cfg.m0 k.1 * g (.phi k) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [cfg.kind_iff_phi]; by_cases hk0 : k.1 = 0
    · have hk : k = ⟨0, cfg.hN⟩ := Fin.ext hk0; subst hk
      simp only [mNat_apply, ↓reduceIte, SphereChart.m0_apply]
      cases cfg.phiOpt ⟨0, cfg.hN⟩ <;> simp
    · obtain ⟨idx, hp⟩ := Option.isSome_iff_exists.mp (cfg.phiOpt_pos k (Nat.pos_of_ne_zero hk0))
      simp [mNat_apply, hk0, hp]
  have h3 : (∑ x : Fin cfg.n, if cfg.kind x = .chi then g .chi else 0) = cfg.mChi * g .chi := by
    simp only [cfg.kind_iff_chi, SphereChart.mChi_apply]; cases cfg.chiOpt <;> simp
  rw [h1, h2, h3]

/-- Partial derivative with respect to the `a`-th polar angle `θ_a`. -/
def angleDeriv {N : ℕ} (a : Fin N) (F : (Fin N → ℝ) → ℝ) (θ : Fin N → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ F (Function.update θ a s)) (θ a)

theorem angleDeriv_def {N : ℕ} (a : Fin N) (F : (Fin N → ℝ) → ℝ) (θ : Fin N → ℝ) :
    angleDeriv a F θ = deriv (fun s : ℝ ↦ F (Function.update θ a s)) (θ a) := by rfl

@[simp] theorem angleDeriv_apply {N : ℕ} (a : Fin N) (F : (Fin N → ℝ) → ℝ) (θ : Fin N → ℝ) :
    angleDeriv a F θ = deriv (fun s : ℝ ↦ F (Function.update θ a s)) (θ a) := by rfl

/-- Chart coordinate partial derivative of a function depending only on polar angles. -/
theorem SphereChart.coordDeriv_angles (cfg : SphereChart) (i : Fin cfg.n)
    (F : (Fin cfg.N → ℝ) → ℝ) (y : Fin cfg.n → ℝ) :
    coordDeriv i (fun z ↦ F (cfg.angles z)) y =
      match cfg.kind i with | .theta a => angleDeriv a F (cfg.angles y) | _ => 0 := by
  cases hk : cfg.kind i with
  | theta a =>
    have hi := (cfg.kind_iff_theta i a).mp hk; subst hi
    simp only [coordDeriv_apply, cfg.angles_update_theta, angleDeriv_apply,
      SphereChart.angles_apply]
  | phi _ =>
    exact coordDeriv_of_indep i _ y fun s ↦ by
      rw [cfg.angles_update_nonTheta (fun a h ↦ by rw [hk] at h; nomatch h)]
  | chi =>
    exact coordDeriv_of_indep i _ y fun s ↦ by
      rw [cfg.angles_update_nonTheta (fun a h ↦ by rw [hk] at h; nomatch h)]

/-! ### 2. Chart Geometric Profiles and Logarithmic-Derivative Tensors -/

/-- Diagonal metric entry indexed by `SphereCoord N` with overall `scale` factor. -/
def dKind (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) : SphereCoord N → ℝ
  | .theta k => scale * sphereS N κ θ k
  | .phi k => scale * (sphereS N κ θ k * Real.cos (θ k) ^ 2)
  | .chi => scale * sphereS0 N κ θ

theorem dKind_def (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) :
    dKind N scale κ θ = fun
      | .theta k => scale * sphereS N κ θ k
      | .phi k => scale * (sphereS N κ θ k * Real.cos (θ k) ^ 2)
      | .chi => scale * sphereS0 N κ θ := by rfl

theorem dKind_apply (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (ck : SphereCoord N) :
    dKind N scale κ θ ck = match ck with
      | .theta k => scale * sphereS N κ θ k
      | .phi k => scale * (sphereS N κ θ k * Real.cos (θ k) ^ 2)
      | .chi => scale * sphereS0 N κ θ := by rfl

/-- Real diagonal metric profile on `cfg` parameterized by `scale` and running coupling `κ`. -/
def SphereChart.realD (cfg : SphereChart) (scale : ℝ) (κ : ℝ → ℝ)
    (s : ℝ) (y : Fin cfg.n → ℝ) (i : Fin cfg.n) : ℝ :=
  dKind cfg.N scale (κ s) (cfg.angles y) (cfg.kind i)

theorem SphereChart.realD_def (cfg : SphereChart) (scale : ℝ) (κ : ℝ → ℝ) :
    cfg.realD scale κ = fun s y i ↦ dKind cfg.N scale (κ s) (cfg.angles y) (cfg.kind i) := by rfl

@[simp] theorem SphereChart.realD_apply (cfg : SphereChart) (scale : ℝ) (κ : ℝ → ℝ)
    (s : ℝ) (y : Fin cfg.n → ℝ) (i : Fin cfg.n) :
    cfg.realD scale κ s y i = dKind cfg.N scale (κ s) (cfg.angles y) (cfg.kind i) := by rfl

/-- Real imaginary-part Kalb-Ramond 2-form matrix on `cfg`. -/
def SphereChart.realB (cfg : SphereChart) (scale : ℝ) (κ : ℝ → ℝ)
    (s : ℝ) (y : Fin cfg.n → ℝ) : Matrix (Fin cfg.n) (Fin cfg.n) ℝ :=
  Matrix.of fun i j ↦ match cfg.kind i, cfg.kind j with
    | .theta k₁, .phi k₂ => if k₁ = k₂ then scale * sphereBIm cfg.N (κ s) (cfg.angles y) k₁ else 0
    | .phi k₁, .theta k₂ =>
        if k₁ = k₂ then -(scale * sphereBIm cfg.N (κ s) (cfg.angles y) k₁) else 0
    | _, _ => 0

theorem SphereChart.realB_def (cfg : SphereChart) (scale : ℝ) (κ : ℝ → ℝ)
    (s : ℝ) (y : Fin cfg.n → ℝ) :
    cfg.realB scale κ s y = Matrix.of fun i j ↦ match cfg.kind i, cfg.kind j with
      | .theta k₁, .phi k₂ =>
          if k₁ = k₂ then scale * sphereBIm cfg.N (κ s) (cfg.angles y) k₁ else 0
      | .phi k₁, .theta k₂ =>
          if k₁ = k₂ then -(scale * sphereBIm cfg.N (κ s) (cfg.angles y) k₁) else 0
      | _, _ => 0 := by rfl

@[simp] theorem SphereChart.realB_apply (cfg : SphereChart) (scale : ℝ) (κ : ℝ → ℝ)
    (s : ℝ) (y : Fin cfg.n → ℝ) (i j : Fin cfg.n) :
    cfg.realB scale κ s y i j = match cfg.kind i, cfg.kind j with
      | .theta k₁, .phi k₂ =>
          if k₁ = k₂ then scale * sphereBIm cfg.N (κ s) (cfg.angles y) k₁ else 0
      | .phi k₁, .theta k₂ =>
          if k₁ = k₂ then -(scale * sphereBIm cfg.N (κ s) (cfg.angles y) k₁) else 0
      | _, _ => 0 := by rfl

/-- Polar component `V_{θ_a}` of the dilaton 1-form `V` on warped spheres. -/
def vTheta (N : ℕ) (mChi κ : ℝ) (θ : Fin N → ℝ) (a : Fin N) : ℝ :=
  Real.cot (θ a) * (mChi * (1 - sphereF N κ θ a) +
    2 * ∑ j ∈ Finset.univ.filter (a < ·), (sphereF N κ θ j - sphereF N κ θ a))

theorem vTheta_def (N : ℕ) (mChi κ : ℝ) (θ : Fin N → ℝ) (a : Fin N) :
    vTheta N mChi κ θ a = Real.cot (θ a) * (mChi * (1 - sphereF N κ θ a) +
      2 * ∑ j ∈ Finset.univ.filter (a < ·), (sphereF N κ θ j - sphereF N κ θ a)) := by rfl

theorem vTheta_apply (N : ℕ) (mChi κ : ℝ) (θ : Fin N → ℝ) (a : Fin N) :
    vTheta N mChi κ θ a = Real.cot (θ a) * (mChi * (1 - sphereF N κ θ a) +
      2 * ∑ j ∈ Finset.univ.filter (a < ·), (sphereF N κ θ j - sphereF N κ θ a)) := by rfl

/-- Chart dilaton 1-form `V` supported on polar coordinates. -/
def SphereChart.realV (cfg : SphereChart) (κ : ℝ → ℝ)
    (s : ℝ) (y : Fin cfg.n → ℝ) (i : Fin cfg.n) : ℝ :=
  match cfg.kind i with | .theta a => vTheta cfg.N cfg.mChi (κ s) (cfg.angles y) a | _ => 0

theorem SphereChart.realV_def (cfg : SphereChart) (κ : ℝ → ℝ) (s : ℝ) (y : Fin cfg.n → ℝ) :
    cfg.realV κ s y = fun i ↦ match cfg.kind i with
      | .theta a => vTheta cfg.N cfg.mChi (κ s) (cfg.angles y) a | _ => 0 := by rfl

@[simp] theorem SphereChart.realV_apply (cfg : SphereChart) (κ : ℝ → ℝ)
    (s : ℝ) (y : Fin cfg.n → ℝ) (i : Fin cfg.n) :
    cfg.realV κ s y i = match cfg.kind i with
      | .theta a => vTheta cfg.N cfg.mChi (κ s) (cfg.angles y) a | _ => 0 := by rfl

/-- Azimuthal component `ω_{φ_k}` of the gauge 1-form `ω` (divided by `i`). -/
def wPhi (N : ℕ) (mChi κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) : ℝ :=
  (dNat N mChi k.1 + 1) * sphereS N κ θ k * Real.cos (θ k) ^ 2

theorem wPhi_def (N : ℕ) (mChi κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    wPhi N mChi κ θ k = (dNat N mChi k.1 + 1) * sphereS N κ θ k * Real.cos (θ k) ^ 2 := by rfl

theorem wPhi_apply (N : ℕ) (mChi κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    wPhi N mChi κ θ k = (dNat N mChi k.1 + 1) * sphereS N κ θ k * Real.cos (θ k) ^ 2 := by rfl

/-- Chart gauge 1-form `ω` (divided by `i`) supported on azimuthal coordinates. -/
def SphereChart.realW (cfg : SphereChart) (κ : ℝ → ℝ)
    (s : ℝ) (y : Fin cfg.n → ℝ) (i : Fin cfg.n) : ℝ :=
  match cfg.kind i with | .phi k => wPhi cfg.N cfg.mChi (κ s) (cfg.angles y) k | _ => 0

theorem SphereChart.realW_def (cfg : SphereChart) (κ : ℝ → ℝ) (s : ℝ) (y : Fin cfg.n → ℝ) :
    cfg.realW κ s y = fun i ↦ match cfg.kind i with
      | .phi k => wPhi cfg.N cfg.mChi (κ s) (cfg.angles y) k | _ => 0 := by rfl

@[simp] theorem SphereChart.realW_apply (cfg : SphereChart) (κ : ℝ → ℝ)
    (s : ℝ) (y : Fin cfg.n → ℝ) (i : Fin cfg.n) :
    cfg.realW κ s y i = match cfg.kind i with
      | .phi k => wPhi cfg.N cfg.mChi (κ s) (cfg.angles y) k | _ => 0 := by rfl

/-- Logarithmic derivative `(1/2) ∂_{θ_a} log dKind` evaluated at coordinate kind `ck`. -/
def uThetaKind (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (a : Fin N) : SphereCoord N → ℝ
  | .theta k => if k < a then 0 else if k = a then Real.cot (θ a) * (sphereF N κ θ a - 1)
      else Real.cot (θ a) * (2 * sphereF N κ θ k - 1)
  | .phi k => if k < a then 0
      else if k = a then Real.cot (θ a) * (sphereF N κ θ a - 1) - (Real.cot (θ a))⁻¹
      else Real.cot (θ a) * (2 * sphereF N κ θ k - 1)
  | .chi => Real.cot (θ a)

theorem uThetaKind_def (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (a : Fin N) :
    uThetaKind N κ θ a = fun
      | .theta k => if k < a then 0 else if k = a then Real.cot (θ a) * (sphereF N κ θ a - 1)
          else Real.cot (θ a) * (2 * sphereF N κ θ k - 1)
      | .phi k => if k < a then 0
          else if k = a then Real.cot (θ a) * (sphereF N κ θ a - 1) - (Real.cot (θ a))⁻¹
          else Real.cot (θ a) * (2 * sphereF N κ θ k - 1)
      | .chi => Real.cot (θ a) := by rfl

theorem uThetaKind_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (a : Fin N) (ck : SphereCoord N) :
    uThetaKind N κ θ a ck = match ck with
      | .theta k => if k < a then 0 else if k = a then Real.cot (θ a) * (sphereF N κ θ a - 1)
          else Real.cot (θ a) * (2 * sphereF N κ θ k - 1)
      | .phi k => if k < a then 0
          else if k = a then Real.cot (θ a) * (sphereF N κ θ a - 1) - (Real.cot (θ a))⁻¹
          else Real.cot (θ a) * (2 * sphereF N κ θ k - 1)
      | .chi => Real.cot (θ a) := by rfl

/-- Symbolic `diagLogHalf` table indexed by pairs of `SphereCoord N`. -/
def uKind (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) : SphereCoord N → SphereCoord N → ℝ
  | .theta a, kindMu => uThetaKind N κ θ a kindMu
  | _, _ => 0

theorem uKind_def (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) :
    uKind N κ θ = fun
      | .theta a, kindMu => uThetaKind N κ θ a kindMu
      | _, _ => 0 := by rfl

theorem uKind_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (c₁ c₂ : SphereCoord N) :
    uKind N κ θ c₁ c₂ = match c₁, c₂ with
      | .theta a, kindMu => uThetaKind N κ θ a kindMu
      | _, _ => 0 := by rfl

/-- Nonzero `(θ_a, θ_b, φ_k)` component of the Kalb-Ramond flux 3-form `hForm`. -/
def hThetaPair (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (a b k : Fin N) : ℝ :=
  if a < b ∧ b = k then
    -4 * scale * Real.cot (θ a) * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1)
  else if b < a ∧ a = k then
    4 * scale * Real.cot (θ b) * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1)
  else 0

theorem hThetaPair_def (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (a b k : Fin N) :
    hThetaPair N scale κ θ a b k =
      if a < b ∧ b = k then
        -4 * scale * Real.cot (θ a) * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1)
      else if b < a ∧ a = k then
        4 * scale * Real.cot (θ b) * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1)
      else 0 := by rfl

theorem hThetaPair_apply (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (a b k : Fin N) :
    hThetaPair N scale κ θ a b k =
      if a < b ∧ b = k then
        -4 * scale * Real.cot (θ a) * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1)
      else if b < a ∧ a = k then
        4 * scale * Real.cot (θ b) * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1)
      else 0 := by rfl

/-- Symbolic Kalb-Ramond flux 3-form `hForm` indexed by triples of `SphereCoord N`. -/
def hKind (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) :
    SphereCoord N → SphereCoord N → SphereCoord N → ℝ
  | .theta a, .theta b, .phi k => hThetaPair N scale κ θ a b k
  | .theta b, .phi k, .theta a => hThetaPair N scale κ θ a b k
  | .phi k, .theta a, .theta b => hThetaPair N scale κ θ a b k
  | _, _, _ => 0

theorem hKind_def (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) :
    hKind N scale κ θ = fun
      | .theta a, .theta b, .phi k => hThetaPair N scale κ θ a b k
      | .theta b, .phi k, .theta a => hThetaPair N scale κ θ a b k
      | .phi k, .theta a, .theta b => hThetaPair N scale κ θ a b k
      | _, _, _ => 0 := by rfl

theorem hKind_apply (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (c₁ c₂ c₃ : SphereCoord N) :
    hKind N scale κ θ c₁ c₂ c₃ = match c₁, c₂, c₃ with
      | .theta a, .theta b, .phi k => hThetaPair N scale κ θ a b k
      | .theta b, .phi k, .theta a => hThetaPair N scale κ θ a b k
      | .phi k, .theta a, .theta b => hThetaPair N scale κ θ a b k
      | _, _, _ => 0 := by rfl

/-- Non-vanishing of `dKind N scale κ θ ck` on regular polar angles. -/
theorem dKind_ne_zero {N : ℕ} {scale : ℝ} (hscale : scale ≠ 0) {κ : ℝ} (hκ0 : κ ≠ 0)
    (hκ1 : |κ| < 1) {θ : Fin N → ℝ} (hθ : ∀ k, Real.sin (θ k) ≠ 0 ∧ Real.cos (θ k) ≠ 0)
    (ck : SphereCoord N) : dKind N scale κ θ ck ≠ 0 := by
  cases ck with
  | theta k =>
    simp only [dKind, sphereS_apply]
    exact mul_ne_zero hscale (mul_ne_zero (mul_ne_zero hκ0 (sinProdSq_pos k fun j _ ↦ (hθ j).1).ne')
      (sphereF_pos hκ1 θ k).ne')
  | phi k =>
    simp only [dKind, sphereS_apply]
    exact mul_ne_zero hscale (mul_ne_zero (mul_ne_zero (mul_ne_zero hκ0
      (sinProdSq_pos k fun j _ ↦ (hθ j).1).ne') (sphereF_pos hκ1 θ k).ne')
      (pow_ne_zero 2 (hθ k).2))
  | chi =>
    simp only [dKind, sphereS0_apply]
    exact mul_ne_zero hscale
      (mul_ne_zero hκ0 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 (hθ j).1))

/-- Non-vanishing of `cfg.realD scale κ t y i` on `cfg.regSet`. -/
theorem SphereChart.realD_ne_zero (cfg : SphereChart) {scale : ℝ}
    (hscale : scale ≠ 0) {κ : ℝ → ℝ} {t : ℝ} (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    {y : Fin cfg.n → ℝ} (hy : y ∈ cfg.regSet) (i : Fin cfg.n) :
    cfg.realD scale κ t y i ≠ 0 :=
  dKind_ne_zero hscale hκ0 hκ1 hy (cfg.kind i)

/-- Partial derivative `HasDerivAt` of `dKind` with respect to polar angle `θ_a`. -/
theorem hasDerivAt_dKind {N : ℕ} (scale : ℝ) {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : |κ| < 1)
    {θ : Fin N → ℝ} (hθ : ∀ j, Real.sin (θ j) ≠ 0 ∧ Real.cos (θ j) ≠ 0)
    (a : Fin N) (ck : SphereCoord N) :
    HasDerivAt (fun s : ℝ ↦ dKind N scale κ (Function.update θ a s) ck)
      (2 * dKind N scale κ θ ck * uThetaKind N κ θ a ck) (θ a) := by
  have hsa := (hθ a).1; have hca := (hθ a).2
  cases ck with
  | theta k =>
    simp only [dKind, uThetaKind]
    by_cases hka : k < a
    · convert (hasDerivAt_sphereS_of_gt κ θ hka).const_mul scale using 1; simp [hka]
    · by_cases hkeq : k = a
      · subst hkeq; convert (hasDerivAt_sphereS_self hκ1 k hsa).const_mul scale using 1
        simp only [lt_irrefl, ↓reduceIte]; ring
      · have hak : a < k := lt_of_le_of_ne (not_lt.mp hka) (Ne.symm hkeq)
        convert (hasDerivAt_sphereS_of_lt hκ1 hak hsa).const_mul scale using 1
        simp only [hka, hkeq, ↓reduceIte]; ring
  | phi k =>
    simp only [dKind, uThetaKind]
    by_cases hka : k < a
    · have hd0 : HasDerivAt (fun s ↦ sphereS N κ (Function.update θ a s) k *
          Real.cos (Function.update θ a s k) ^ 2) 0 (θ a) := by
        convert (hasDerivAt_sphereS_of_gt κ θ hka).mul_const (Real.cos (θ k) ^ 2) using 1
        · ext s; simp [Function.update_of_ne hka.ne]
        · ring
      convert hd0.const_mul scale using 1; simp [hka]
    · by_cases hkeq : k = a
      · subst hkeq
        have hd_prod : HasDerivAt (fun s ↦ sphereS N κ (Function.update θ k s) k *
              Real.cos (Function.update θ k s k) ^ 2)
            (2 * Real.cot (θ k) * sphereS N κ θ k * (sphereF N κ θ k - 1) * Real.cos (θ k) ^ 2 +
              sphereS N κ θ k * (-2 * Real.sin (θ k) * Real.cos (θ k))) (θ k) := by
          convert (hasDerivAt_sphereS_self hκ1 k hsa).mul (hasDerivAt_cos_sq (θ k)) using 1
          · ext s; simp
          · simp [Function.update_eq_self]
        convert hd_prod.const_mul scale using 1
        simp only [lt_irrefl, ↓reduceIte, Real.cot_inv_eq_tan, Real.tan_eq_sin_div_cos]
        field_simp [hca]; ring
      · have hak : a < k := lt_of_le_of_ne (not_lt.mp hka) (Ne.symm hkeq)
        have hd_prod : HasDerivAt (fun s ↦ sphereS N κ (Function.update θ a s) k *
              Real.cos (Function.update θ a s k) ^ 2)
            (2 * Real.cot (θ a) * sphereS N κ θ k * (2 * sphereF N κ θ k - 1) *
              Real.cos (θ k) ^ 2) (θ a) := by
          convert (hasDerivAt_sphereS_of_lt hκ1 hak hsa).mul_const (Real.cos (θ k) ^ 2) using 1
          ext s; simp [Function.update_of_ne hak.ne']
        convert hd_prod.const_mul scale using 1; simp only [hka, hkeq, ↓reduceIte]; ring
  | chi =>
    simp only [dKind, uThetaKind]
    set Q := ∏ j ∈ Finset.univ.erase a, Real.sin (θ j) ^ 2
    have hfun : (fun s ↦ sphereS0 N κ (Function.update θ a s)) =
        fun s ↦ (κ * Q) * Real.sin s ^ 2 := by
      ext s; rw [sphereS0_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        Function.update_self, Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]]; ring
    have hS0_eq : sphereS0 N κ θ = κ * Q * Real.sin (θ a) ^ 2 := by
      simpa [Function.update_eq_self] using congr_fun hfun (θ a)
    rw [show (fun s ↦ scale * sphereS0 N κ (Function.update θ a s)) =
        fun s ↦ scale * ((κ * Q) * Real.sin s ^ 2) by ext s; rw [congr_fun hfun s]]
    convert ((hasDerivAt_sin_sq (θ a)).const_mul (κ * Q)).const_mul scale using 1
    rw [hS0_eq, cot_eq_cos_div_sin]; field_simp [hsa]

/-- Identification of `diagLogHalf (cfg.realD scale κ t)` with `uKind` on `cfg.regSet`. -/
theorem SphereChart.diagLogHalf_eq_uKind (cfg : SphereChart) {scale : ℝ}
    (hscale : scale ≠ 0) {κ : ℝ → ℝ} {t : ℝ} (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    {y : Fin cfg.n → ℝ} (hy : y ∈ cfg.regSet) (alpha mu : Fin cfg.n) :
    diagLogHalf (cfg.realD scale κ t) alpha mu y =
      uKind cfg.N (κ t) (cfg.angles y) (cfg.kind alpha) (cfg.kind mu) := by
  have hdm0 := cfg.realD_ne_zero hscale hκ0 hκ1 hy mu
  rw [diagLogHalf_apply, show (fun z ↦ cfg.realD scale κ t z mu) =
      fun z ↦ dKind cfg.N scale (κ t) (cfg.angles z) (cfg.kind mu) from rfl,
    cfg.coordDeriv_angles alpha (fun θ' ↦ dKind cfg.N scale (κ t) θ' (cfg.kind mu))]
  cases ha : cfg.kind alpha with
  | phi _ => simp [uKind]
  | chi => simp [uKind]
  | theta a =>
    simp only [uKind, angleDeriv_apply, SphereChart.realD_apply] at hdm0 ⊢
    rw [(hasDerivAt_dKind scale hκ0 hκ1 hy a (cfg.kind mu)).deriv]
    field_simp [hdm0]

/-- Splitting a finite sum over `Fin N` around index `a` into `< a`, `a`, and `a <`. -/
theorem sum_fin_split {N : ℕ} (a : Fin N) (g : Fin N → ℝ) :
    (∑ k : Fin N, g k) = (∑ k ∈ Finset.univ.filter (· < a), g k) + g a +
      (∑ k ∈ Finset.univ.filter (a < ·), g k) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase a) (a < ·)]
  have h1 : (Finset.univ.erase a).filter (a < ·) = Finset.univ.filter (a < ·) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
  have h2 : (Finset.univ.erase a).filter (fun j ↦ ¬a < j) = Finset.univ.filter (· < a) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun ⟨hne, hnlt⟩ ↦ lt_of_le_of_ne (not_lt.mp hnlt) hne, fun h ↦ ⟨h.ne, asymm h⟩⟩
  rw [h1, h2]; ring

/-- Cardinality of `{j : Fin N | a < j}` as a real number `N - 1 - a.1`. -/
theorem card_filter_gt {N : ℕ} (a : Fin N) :
    ((Finset.univ.filter (a < ·) : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 - a.1 := by
  rw [show (Finset.univ.filter (a < ·) : Finset (Fin N)) = Finset.Ioi a by ext j; simp,
    Fin.card_Ioi]
  linarith [(by exact_mod_cast (show N - 1 - a.1 + (a.1 + 1) = N by omega) :
    ((N - 1 - a.1 : ℕ) : ℝ) + ((a.1 : ℝ) + 1) = (N : ℝ))]

/-- Trace identity relating the sum of logarithmic derivatives to `vTheta` and `dNat`. -/
theorem SphereChart.trace_sub_two_v (cfg : SphereChart) (κ : ℝ)
    (θ : Fin cfg.N → ℝ) (a : Fin cfg.N) :
    (∑ lam : Fin cfg.n, uKind cfg.N κ θ (.theta a) (cfg.kind lam)) -
        2 * vTheta cfg.N cfg.mChi κ θ a - 2 * uKind cfg.N κ θ (.theta a) (.theta a) =
      Real.cot (θ a) * ((2 * dNat cfg.N cfg.mChi a.1 + mNat cfg.m0 a.1 - 1) * sphereF cfg.N κ θ a -
        (dNat cfg.N cfg.mChi a.1 + mNat cfg.m0 a.1 - 1)) -
        mNat cfg.m0 a.1 * (Real.cot (θ a))⁻¹ := by
  rw [cfg.sum_sphereCoord (uKind cfg.N κ θ (.theta a)),
    sum_fin_split a (fun k ↦ uKind cfg.N κ θ (.theta a) (.theta k)),
    sum_fin_split a (fun k ↦ mNat cfg.m0 k.1 * uKind cfg.N κ θ (.theta a) (.phi k))]
  have ht_lt : ∑ k ∈ Finset.univ.filter (· < a), uKind cfg.N κ θ (.theta a) (.theta k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [uKind, uThetaKind, (Finset.mem_filter.mp hk).2]
  have hp_lt : ∑ k ∈ Finset.univ.filter (· < a),
      mNat cfg.m0 k.1 * uKind cfg.N κ θ (.theta a) (.phi k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [uKind, uThetaKind, (Finset.mem_filter.mp hk).2]
  have ht_gt : (∑ j ∈ Finset.univ.filter (a < ·), uKind cfg.N κ θ (.theta a) (.theta j)) =
      ∑ j ∈ Finset.univ.filter (a < ·), Real.cot (θ a) * (2 * sphereF cfg.N κ θ j - 1) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have haj := (Finset.mem_filter.mp hj).2; simp [uKind, uThetaKind, asymm haj, haj.ne']
  have hp_gt : (∑ j ∈ Finset.univ.filter (a < ·),
        mNat cfg.m0 j.1 * uKind cfg.N κ θ (.theta a) (.phi j)) =
      ∑ j ∈ Finset.univ.filter (a < ·), Real.cot (θ a) * (2 * sphereF cfg.N κ θ j - 1) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have haj := (Finset.mem_filter.mp hj).2
      simp [uKind, uThetaKind, asymm haj, haj.ne', mNat_apply,
        Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le a.1) haj)]
  have hsum_F : (∑ j ∈ Finset.univ.filter (a < ·),
        Real.cot (θ a) * (2 * sphereF cfg.N κ θ j - 1)) =
      2 * Real.cot (θ a) * (∑ j ∈ Finset.univ.filter (a < ·), sphereF cfg.N κ θ j) -
        ((cfg.N : ℝ) - 1 - a.1) * Real.cot (θ a) := by
    simp_rw [show ∀ j, Real.cot (θ a) * (2 * sphereF cfg.N κ θ j - 1) =
        2 * Real.cot (θ a) * sphereF cfg.N κ θ j - Real.cot (θ a) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, card_filter_gt]
  have hsum_V : (∑ j ∈ Finset.univ.filter (a < ·), (sphereF cfg.N κ θ j - sphereF cfg.N κ θ a)) =
      (∑ j ∈ Finset.univ.filter (a < ·), sphereF cfg.N κ θ j) -
        ((cfg.N : ℝ) - 1 - a.1) * sphereF cfg.N κ θ a := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_gt]
  rw [ht_lt, hp_lt, ht_gt, hp_gt, hsum_F]
  simp only [vTheta, hsum_V, uKind, uThetaKind, lt_irrefl, ↓reduceIte, dNat_apply]; ring

/-! ### 3. Kalb-Ramond Flux and Quadratic Contraction Identities -/

/-- Skew-symmetry of `cfg.realB scale κ s y`. -/
theorem SphereChart.realB_skew (cfg : SphereChart) (scale : ℝ) (κ : ℝ → ℝ)
    (s : ℝ) (y : Fin cfg.n → ℝ) (i j : Fin cfg.n) :
    cfg.realB scale κ s y i j = -cfg.realB scale κ s y j i := by
  simp only [SphereChart.realB_apply]
  cases cfg.kind i <;> cases cfg.kind j <;> simp only [neg_zero]
  · rename_i k₁ k₂; by_cases h : k₁ = k₂ <;> [ (subst h; simp); simp [h, Ne.symm h] ]
  · rename_i k₁ k₂; by_cases h : k₁ = k₂ <;> [ (subst h; simp); simp [h, Ne.symm h] ]

/-- Antisymmetry of `hThetaPair` in its first two polar indices. -/
theorem hThetaPair_swap (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (a b k : Fin N) :
    hThetaPair N scale κ θ b a k = -hThetaPair N scale κ θ a b k := by
  simp only [hThetaPair]
  by_cases h1 : a < b ∧ b = k
  · obtain ⟨hab, rfl⟩ := h1; simp only [hab, asymm hab, and_self, false_and, ↓reduceIte]; ring
  · simp only [h1, ↓reduceIte]
    by_cases h2 : b < a ∧ a = k
    · obtain ⟨hba, rfl⟩ := h2; simp only [hba, and_self, ↓reduceIte]; ring
    · simp only [h2, ↓reduceIte]; ring

/-- Cyclic symmetry of `hKind`. -/
theorem hKind_cyclic (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ)
    (c₁ c₂ c₃ : SphereCoord N) : hKind N scale κ θ c₁ c₂ c₃ = hKind N scale κ θ c₂ c₃ c₁ := by
  cases c₁ <;> cases c₂ <;> cases c₃ <;> rfl

/-- Skew-symmetry of `hKind` in its first two arguments. -/
theorem hKind_skew_12 (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ)
    (c₁ c₂ c₃ : SphereCoord N) : hKind N scale κ θ c₁ c₂ c₃ = -hKind N scale κ θ c₂ c₁ c₃ := by
  cases c₁ <;> cases c₂ <;> cases c₃ <;> simp only [hKind, neg_zero] <;>
    exact hThetaPair_swap _ _ _ _ _ _ _

/-- Partial derivative of `cfg.realB` along a polar coordinate `θ_c` for `(θ_e, φ_k)`. -/
theorem SphereChart.coordDeriv_realB_theta_phi (cfg : SphereChart)
    (scale : ℝ) {κ : ℝ → ℝ} {t : ℝ} (hκ1 : |κ t| < 1) {y : Fin cfg.n → ℝ} (hy : y ∈ cfg.regSet)
    {d i j : Fin cfg.n} {c e k : Fin cfg.N} (hd : cfg.kind d = .theta c)
    (hi : cfg.kind i = .theta e) (hj : cfg.kind j = .phi k) (hce : c ≠ e) :
    coordDeriv d (fun z ↦ cfg.realB scale κ t z i j) y =
      if c < e ∧ e = k then -4 * scale * Real.cot (cfg.angles y c) * Real.cot (cfg.angles y k) *
        sphereF cfg.N (κ t) (cfg.angles y) k * (sphereF cfg.N (κ t) (cfg.angles y) k - 1)
      else 0 := by
  by_cases hek : e = k
  · subst hek
    rw [show (fun z ↦ cfg.realB scale κ t z i j) =
        fun z ↦ scale * sphereBIm cfg.N (κ t) (cfg.angles z) e by
      ext z; simp [SphereChart.realB_apply, hi, hj], coordDeriv_const_mul,
      cfg.coordDeriv_angles d (fun θ' ↦ sphereBIm cfg.N (κ t) θ' e)]
    simp only [hd, angleDeriv_apply, and_true]
    rw [show (fun s ↦ sphereBIm cfg.N (κ t) (Function.update (cfg.angles y) c s) e) =
        fun s ↦ -Real.cot (cfg.angles y e) *
          (sphereF cfg.N (κ t) (Function.update (cfg.angles y) c s) e - 1) by
      ext s; rw [sphereBIm_eq_neg_cot_mul_sub_one (κ t) hκ1
        (by simpa [Function.update_of_ne (Ne.symm hce)] using (hy e).1),
        Function.update_of_ne (Ne.symm hce)]]
    by_cases hce_lt : c < e
    · rw [(((hasDerivAt_sphereF_of_lt hκ1 hce_lt (hy c).1).sub_const 1).const_mul
        (-Real.cot (cfg.angles y e))).deriv]; simp only [hce_lt, ↓reduceIte]; ring
    · have hec : e < c := lt_of_le_of_ne (not_lt.mp hce_lt) (Ne.symm hce)
      rw [(((hasDerivAt_sphereF_of_gt (κ t) (cfg.angles y) hec).sub_const 1).const_mul
        (-Real.cot (cfg.angles y e))).deriv]; simp only [hce_lt, ↓reduceIte]; ring
  · rw [show (fun z ↦ cfg.realB scale κ t z i j) = fun _ ↦ (0 : ℝ) by
      ext z; simp [SphereChart.realB_apply, hi, hj, hek], coordDeriv_const]; simp [hek]

/-- Flux component `hForm` on a `(θ_a, θ_b, φ_k)` coordinate triple. -/
theorem SphereChart.hForm_theta_theta_phi (cfg : SphereChart)
    (scale : ℝ) {κ : ℝ → ℝ} {t : ℝ} (hκ1 : |κ t| < 1) {y : Fin cfg.n → ℝ} (hy : y ∈ cfg.regSet)
    {lam mu nu : Fin cfg.n} {a b k : Fin cfg.N} (hl : cfg.kind lam = .theta a)
    (hm : cfg.kind mu = .theta b) (hn : cfg.kind nu = .phi k) :
    hForm (cfg.realB scale κ) t y lam mu nu =
      hThetaPair cfg.N scale (κ t) (cfg.angles y) a b k := by
  by_cases hab : a = b
  · subst hab
    have hlm : lam = mu := ((cfg.kind_iff_theta lam a).mp hl).trans
      ((cfg.kind_iff_theta mu a).mp hm).symm
    subst hlm
    rw [hForm_apply, show (fun z ↦ cfg.realB scale κ t z nu lam) =
        fun z ↦ (-1 : ℝ) * cfg.realB scale κ t z lam nu by
          ext z; rw [cfg.realB_skew scale κ t z nu lam]; ring, coordDeriv_const_mul,
      show (fun z ↦ cfg.realB scale κ t z lam lam) = fun _ ↦ (0 : ℝ) by
        ext z; simp [SphereChart.realB_apply, hl], coordDeriv_const]
    simp [hThetaPair]
  · rw [hForm_apply, cfg.coordDeriv_realB_theta_phi scale hκ1 hy hl hm hn hab,
      show (fun z ↦ cfg.realB scale κ t z nu lam) =
          fun z ↦ (-1 : ℝ) * cfg.realB scale κ t z lam nu by
        ext z; rw [cfg.realB_skew scale κ t z nu lam]; ring,
      coordDeriv_const_mul, cfg.coordDeriv_realB_theta_phi scale hκ1 hy hm hl hn (Ne.symm hab),
      show (fun z ↦ cfg.realB scale κ t z lam mu) = fun _ ↦ (0 : ℝ) by
        ext z; simp [SphereChart.realB_apply, hl, hm], coordDeriv_const, hThetaPair]
    by_cases h1 : a < b ∧ b = k
    · obtain ⟨hab', rfl⟩ := h1
      simp only [hab', asymm hab', and_self, false_and, ↓reduceIte]; ring
    · simp only [h1, ↓reduceIte]
      by_cases h2 : b < a ∧ a = k
      · obtain ⟨hba, rfl⟩ := h2; simp only [hba, and_self, ↓reduceIte]; ring
      · simp only [h2, ↓reduceIte]; ring

/-- Full identification `hForm (cfg.realB scale κ) t y lam mu nu = hKind ...` on `cfg.regSet`. -/
theorem SphereChart.hForm_eq_hKind (cfg : SphereChart)
    (scale : ℝ) {κ : ℝ → ℝ} {t : ℝ} (hκ1 : |κ t| < 1) {y : Fin cfg.n → ℝ} (hy : y ∈ cfg.regSet)
    (lam mu nu : Fin cfg.n) :
    hForm (cfg.realB scale κ) t y lam mu nu =
      hKind cfg.N scale (κ t) (cfg.angles y) (cfg.kind lam) (cfg.kind mu) (cfg.kind nu) := by
  have hchi : ∀ p q r : Fin cfg.n, cfg.kind p = .chi → hForm (cfg.realB scale κ) t y p q r = 0 :=
    fun p q r hp ↦ by
      have hnon : ∀ a, cfg.kind p ≠ .theta a := fun a h ↦ by rw [hp] at h; nomatch h
      rw [hForm_apply, coordDeriv_of_indep p _ y (fun s ↦ by
          simp only [SphereChart.realB_apply, cfg.angles_update_nonTheta hnon]),
        show (fun z ↦ cfg.realB scale κ t z r p) = fun _ ↦ (0 : ℝ) by
          ext z; simp only [SphereChart.realB_apply, hp]
          cases cfg.kind r <;> rfl, coordDeriv_const,
        show (fun z ↦ cfg.realB scale κ t z p q) = fun _ ↦ (0 : ℝ) by
          ext z; simp only [SphereChart.realB_apply, hp], coordDeriv_const]; ring
  have hpp : ∀ p q r : Fin cfg.n, ∀ k₁ k₂, cfg.kind p = .phi k₁ → cfg.kind q = .phi k₂ →
      hForm (cfg.realB scale κ) t y p q r = 0 := fun p q r k₁ k₂ hp hq ↦ by
    have hnp : ∀ a, cfg.kind p ≠ .theta a := fun a h ↦ by rw [hp] at h; nomatch h
    have hnq : ∀ a, cfg.kind q ≠ .theta a := fun a h ↦ by rw [hq] at h; nomatch h
    rw [hForm_apply, coordDeriv_of_indep p _ y (fun s ↦ by
        simp only [SphereChart.realB_apply, cfg.angles_update_nonTheta hnp]),
      coordDeriv_of_indep q _ y (fun s ↦ by
        simp only [SphereChart.realB_apply, cfg.angles_update_nonTheta hnq]),
      show (fun z ↦ cfg.realB scale κ t z p q) = fun _ ↦ (0 : ℝ) by
        ext z; simp [SphereChart.realB_apply, hp, hq], coordDeriv_const]; ring
  cases hl : cfg.kind lam <;> cases hm : cfg.kind mu <;> cases hn : cfg.kind nu
  · rw [hForm_apply, show (fun z ↦ cfg.realB scale κ t z mu nu) = fun _ ↦ 0 by
        ext z; simp [SphereChart.realB_apply, hm, hn],
      show (fun z ↦ cfg.realB scale κ t z nu lam) = fun _ ↦ 0 by
        ext z; simp [SphereChart.realB_apply, hn, hl],
      show (fun z ↦ cfg.realB scale κ t z lam mu) = fun _ ↦ 0 by
        ext z; simp [SphereChart.realB_apply, hl, hm],
      coordDeriv_const, coordDeriv_const, coordDeriv_const]; simp [hKind]
  · exact cfg.hForm_theta_theta_phi scale hκ1 hy hl hm hn
  · rw [hForm_cyclic, hForm_cyclic, hchi nu lam mu hn]; simp [hKind]
  · rw [hForm_cyclic, hForm_cyclic, cfg.hForm_theta_theta_phi scale hκ1 hy hn hl hm]; rfl
  · rw [hForm_cyclic, hpp mu nu lam _ _ hm hn]; simp [hKind]
  · rw [hForm_cyclic, hForm_cyclic, hchi nu lam mu hn]; simp [hKind]
  · rw [hForm_cyclic, hchi mu nu lam hm]; simp [hKind]
  · rw [hForm_cyclic, hchi mu nu lam hm]; simp [hKind]
  · rw [hForm_cyclic, hchi mu nu lam hm]; simp [hKind]
  · rw [hForm_cyclic, cfg.hForm_theta_theta_phi scale hκ1 hy hm hn hl]; rfl
  · rw [hForm_cyclic, hForm_cyclic, hpp nu lam mu _ _ hn hl]; simp [hKind]
  · rw [hForm_cyclic, hForm_cyclic, hchi nu lam mu hn]; simp [hKind]
  · rw [hpp lam mu nu _ _ hl hm]; simp [hKind]
  · rw [hpp lam mu nu _ _ hl hm]; simp [hKind]
  · rw [hpp lam mu nu _ _ hl hm]; simp [hKind]
  · rw [hForm_cyclic, hchi mu nu lam hm]; simp [hKind]
  · rw [hForm_cyclic, hchi mu nu lam hm]; simp [hKind]
  · rw [hForm_cyclic, hchi mu nu lam hm]; simp [hKind]
  all_goals (rw [hchi lam mu nu hl]; simp [hKind])

/-- Symbolic contraction `(1/4) H_μ^{κλ} H_{νκλ}` indexed by pairs of `SphereCoord N`. -/
def hSqKind (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) : SphereCoord N → SphereCoord N → ℝ
  | .phi k₁, .phi k₂ =>
      if k₁ = k₂ then 8 * sphereS N κ θ k₁ * Real.cos (θ k₁) ^ 2 * sphereF N κ θ k₁ *
        (sphereF N κ θ k₁ - 1) * ∑ a ∈ Finset.univ.filter (· < k₁),
          (sphereS N κ θ a)⁻¹ * Real.cot (θ a) ^ 2
      else 0
  | .theta a, .theta b =>
      if a < b then 8 * Real.cot (θ a) * Real.cot (θ b) *
        ∑ c ∈ Finset.univ.filter (b < ·), sphereF N κ θ c * (sphereF N κ θ c - 1)
      else if b < a then 8 * Real.cot (θ a) * Real.cot (θ b) *
        ∑ c ∈ Finset.univ.filter (a < ·), sphereF N κ θ c * (sphereF N κ θ c - 1)
      else 8 * sphereS N κ θ a * sphereF N κ θ a * (sphereF N κ θ a - 1) *
          (∑ c ∈ Finset.univ.filter (· < a), (sphereS N κ θ c)⁻¹ * Real.cot (θ c) ^ 2) +
        8 * Real.cot (θ a) ^ 2 *
          (∑ c ∈ Finset.univ.filter (a < ·), sphereF N κ θ c * (sphereF N κ θ c - 1))
  | _, _ => 0

theorem hSqKind_def (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) :
    hSqKind N κ θ = fun
      | .phi k₁, .phi k₂ =>
          if k₁ = k₂ then 8 * sphereS N κ θ k₁ * Real.cos (θ k₁) ^ 2 * sphereF N κ θ k₁ *
            (sphereF N κ θ k₁ - 1) * ∑ a ∈ Finset.univ.filter (· < k₁),
              (sphereS N κ θ a)⁻¹ * Real.cot (θ a) ^ 2
          else 0
      | .theta a, .theta b =>
          if a < b then 8 * Real.cot (θ a) * Real.cot (θ b) *
            ∑ c ∈ Finset.univ.filter (b < ·), sphereF N κ θ c * (sphereF N κ θ c - 1)
          else if b < a then 8 * Real.cot (θ a) * Real.cot (θ b) *
            ∑ c ∈ Finset.univ.filter (a < ·), sphereF N κ θ c * (sphereF N κ θ c - 1)
          else 8 * sphereS N κ θ a * sphereF N κ θ a * (sphereF N κ θ a - 1) *
              (∑ c ∈ Finset.univ.filter (· < a), (sphereS N κ θ c)⁻¹ * Real.cot (θ c) ^ 2) +
            8 * Real.cot (θ a) ^ 2 *
              (∑ c ∈ Finset.univ.filter (a < ·), sphereF N κ θ c * (sphereF N κ θ c - 1))
      | _, _ => 0 := by rfl

theorem hSqKind_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (c₁ c₂ : SphereCoord N) :
    hSqKind N κ θ c₁ c₂ = match c₁, c₂ with
      | .phi k₁, .phi k₂ =>
          if k₁ = k₂ then 8 * sphereS N κ θ k₁ * Real.cos (θ k₁) ^ 2 * sphereF N κ θ k₁ *
            (sphereF N κ θ k₁ - 1) * ∑ a ∈ Finset.univ.filter (· < k₁),
              (sphereS N κ θ a)⁻¹ * Real.cot (θ a) ^ 2
          else 0
      | .theta a, .theta b =>
          if a < b then 8 * Real.cot (θ a) * Real.cot (θ b) *
            ∑ c ∈ Finset.univ.filter (b < ·), sphereF N κ θ c * (sphereF N κ θ c - 1)
          else if b < a then 8 * Real.cot (θ a) * Real.cot (θ b) *
            ∑ c ∈ Finset.univ.filter (a < ·), sphereF N κ θ c * (sphereF N κ θ c - 1)
          else 8 * sphereS N κ θ a * sphereF N κ θ a * (sphereF N κ θ a - 1) *
              (∑ c ∈ Finset.univ.filter (· < a), (sphereS N κ θ c)⁻¹ * Real.cot (θ c) ^ 2) +
            8 * Real.cot (θ a) ^ 2 *
              (∑ c ∈ Finset.univ.filter (a < ·), sphereF N κ θ c * (sphereF N κ θ c - 1))
      | _, _ => 0 := by rfl

/-- Closed-form quadratic flux contraction `(1/4) hSquared = hSqKind` on `cfg.regSet`. -/
theorem SphereChart.quarter_hSquared_eq (cfg : SphereChart) {scale : ℝ}
    (hscale : scale ≠ 0) {κ : ℝ → ℝ} {t : ℝ} (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    {x : Fin cfg.n → ℝ} (hx : x ∈ cfg.regSet) (mu nu : Fin cfg.n) :
    (1 / 4 : ℝ) * hSquared (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
        (cfg.realB scale κ) t x mu nu =
      hSqKind cfg.N (κ t) (cfg.angles x) (cfg.kind mu) (cfg.kind nu) := by
  let θ := cfg.angles x
  have hdx := cfg.realD_ne_zero hscale hκ0 hκ1 hx
  have hS_ne : ∀ c : Fin cfg.N, sphereS cfg.N (κ t) θ c ≠ 0 := fun c ↦
    right_ne_zero_of_mul (by simpa [dKind, θ] using dKind_ne_zero hscale hκ0 hκ1 hx (.theta c))
  have hdiag : hSquared (fun s y ↦ Matrix.diagonal (cfg.realD scale κ s y))
        (cfg.realB scale κ) t x mu nu =
      ∑ i : Fin cfg.n, ∑ j : Fin cfg.n,
        (dKind cfg.N scale (κ t) θ (cfg.kind i))⁻¹ * (dKind cfg.N scale (κ t) θ (cfg.kind j))⁻¹ *
          hKind cfg.N scale (κ t) θ (cfg.kind mu) (cfg.kind i) (cfg.kind j) *
          hKind cfg.N scale (κ t) θ (cfg.kind nu) (cfg.kind i) (cfg.kind j) := by
    rw [hSquared_apply, inv_diagonal_of_ne_zero hdx]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp [SphereChart.realD_apply, cfg.hForm_eq_hKind scale hκ1 hx, θ]
    · intro b _ hbj; simp [Matrix.diagonal_apply_ne _ hbj.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ j))
    · intro a _ hai
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.diagonal_apply_ne _ hai.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ i))
  rw [hdiag]
  set term : SphereCoord cfg.N → SphereCoord cfg.N → ℝ := fun c₁ c₂ ↦
    (dKind cfg.N scale (κ t) θ c₁)⁻¹ * (dKind cfg.N scale (κ t) θ c₂)⁻¹ *
      hKind cfg.N scale (κ t) θ (cfg.kind mu) c₁ c₂ * hKind cfg.N scale (κ t) θ (cfg.kind nu) c₁ c₂
  have ht0 : ∀ c₁, term c₁ .chi = 0 := fun c₁ ↦ by
    simp only [term]; cases cfg.kind mu <;> cases c₁ <;> simp [hKind]
  have ht1 : ∀ c₂, term .chi c₂ = 0 := fun c₂ ↦ by
    simp only [term]; cases cfg.kind mu <;> cases c₂ <;> simp [hKind]
  have htpp : ∀ a b, term (.phi a) (.phi b) = 0 := fun a b ↦ by
    simp only [term]; cases cfg.kind mu <;> simp [hKind]
  have htsymm : ∀ a b, term (.phi b) (.theta a) = term (.theta a) (.phi b) := fun a b ↦ by
    have hflip : ∀ m : SphereCoord cfg.N, hKind cfg.N scale (κ t) θ m (.phi b) (.theta a) =
        -hKind cfg.N scale (κ t) θ m (.theta a) (.phi b) := fun m ↦ by
      rw [hKind_cyclic, hKind_cyclic, hKind_skew_12]
    simp only [term, hflip]; ring
  have hexp : (∑ i : Fin cfg.n, ∑ j : Fin cfg.n, term (cfg.kind i) (cfg.kind j)) =
      (∑ a, ∑ b, term (.theta a) (.theta b)) +
        2 * ∑ a, ∑ b, mNat cfg.m0 b.1 * term (.theta a) (.phi b) := by
    have hinner : ∀ c₁, (∑ j : Fin cfg.n, term c₁ (cfg.kind j)) =
        (∑ b, term c₁ (.theta b)) + ∑ b, mNat cfg.m0 b.1 * term c₁ (.phi b) := fun c₁ ↦ by
      rw [cfg.sum_sphereCoord (term c₁), ht0 c₁, mul_zero, add_zero]
    simp_rw [hinner]
    rw [cfg.sum_sphereCoord (fun c₁ ↦ (∑ b, term c₁ (.theta b)) +
      ∑ b, mNat cfg.m0 b.1 * term c₁ (.phi b))]
    simp only [ht1, htpp, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
    have hpswap : (∑ a, mNat cfg.m0 a.1 * ∑ b, term (.phi a) (.theta b)) =
        ∑ a, ∑ b, mNat cfg.m0 b.1 * term (.theta a) (.phi b) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [htsymm a b]
    rw [hpswap]; ring
  rw [hexp]
  cases hm : cfg.kind mu <;> cases hn : cfg.kind nu
  · rename_i a b
    have htt0 : (∑ c, ∑ d, term (.theta c) (.theta d)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by simp [term, hm, hn, hKind]
    have hcell : ∀ c d : Fin cfg.N, mNat cfg.m0 d.1 * term (.theta c) (.phi d) =
        (if d = c then if b < c ∧ a < c then
          16 * Real.cot (θ a) * Real.cot (θ b) * sphereF cfg.N (κ t) θ c *
            (sphereF cfg.N (κ t) θ c - 1) else 0 else 0) +
        (if d = a then if c < a ∧ b = a then
          16 * sphereS cfg.N (κ t) θ a * sphereF cfg.N (κ t) θ a * (sphereF cfg.N (κ t) θ a - 1) *
            ((sphereS cfg.N (κ t) θ c)⁻¹ * Real.cot (θ c) ^ 2) else 0 else 0) := fun c d ↦ by
      simp only [term, hm, hn, hKind, hThetaPair, dKind]
      by_cases ha1 : a < c ∧ c = d
      · obtain ⟨hac, rfl⟩ := ha1
        simp only [hac, asymm hac, and_self, and_true, false_and, ↓reduceIte, ite_self, add_zero]
        by_cases hb1 : b < c
        · simp only [hb1, ↓reduceIte]
          have hm1 : mNat cfg.m0 c.1 = 1 := by
            simp [mNat_apply, Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le a.1) hac)]
          have hSc := hS_ne c; have hcc : Real.cos (θ c) ≠ 0 := (hx c).2
          have hcot := cot_sq_mul_sphereF_sub_one hκ1 (k := c) (hx c).1
          rw [hm1]; dsimp only [θ] at hSc hcc hcot ⊢; field_simp [hscale, hSc, hcc]
          linear_combination 16 * Real.cot (θ a) * Real.cot (θ b) * sphereF cfg.N (κ t) θ c *
            (sphereF cfg.N (κ t) θ c - 1) * hcot
        · have hn_cb : ¬(c < b ∧ b = c) := fun h ↦ lt_irrefl c (h.2 ▸ h.1)
          simp only [hb1, hn_cb, ↓reduceIte]; ring
      · simp only [ha1, ↓reduceIte]
        by_cases hdc : d = c
        · subst hdc; simp only [↓reduceIte]
          have hna : ¬a < d := fun h ↦ ha1 ⟨h, rfl⟩
          simp only [hna, and_false, ↓reduceIte, zero_add]
          by_cases hda : d = a
          · subst hda; simp only [lt_irrefl, false_and, ↓reduceIte]; ring
          · simp only [hda, Ne.symm hda, and_false, ↓reduceIte]; ring
        · simp only [hdc, ↓reduceIte, zero_add]
          by_cases ha2 : c < a ∧ a = d
          · obtain ⟨hca, rfl⟩ := ha2
            have hn_bc : ¬(b < c ∧ c = a) := fun h ↦ hca.ne h.2
            simp only [hca, true_and, and_self, hn_bc, ↓reduceIte]
            by_cases hba : b = a
            · subst hba; simp only [hca, and_self, ↓reduceIte]
              have hm1 : mNat cfg.m0 b.1 = 1 := by
                simp [mNat_apply, Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le c.1) hca)]
              have hSb := hS_ne b; have hSc := hS_ne c; have hcb : Real.cos (θ b) ≠ 0 := (hx b).2
              have hcot := cot_sq_mul_sphereF_sub_one hκ1 (k := b) (hx b).1
              rw [hm1]; dsimp only [θ] at hSb hSc hcb hcot ⊢; field_simp [hscale, hSb, hSc, hcb]
              linear_combination 16 * sphereF cfg.N (κ t) θ b * (sphereF cfg.N (κ t) θ b - 1) *
                Real.cot (θ c) ^ 2 * hcot
            · simp only [hba, and_false, ↓reduceIte]; ring
          · simp only [ha2, ↓reduceIte]
            by_cases hda : d = a
            · subst hda; have hnca : ¬c < d := fun h ↦ ha2 ⟨h, rfl⟩
              simp only [hnca, false_and, ↓reduceIte]; ring
            · simp only [hda, ↓reduceIte]; ring
    rw [htt0, zero_add]
    simp_rw [hcell, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, hSqKind]
    by_cases hab_lt : a < b
    · simp only [hab_lt, hab_lt.ne', and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
      rw [show (∑ c : Fin cfg.N, if b < c ∧ a < c then 16 * Real.cot (θ a) * Real.cot (θ b) *
            sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1) else 0) =
          16 * Real.cot (θ a) * Real.cot (θ b) * ∑ c ∈ Finset.univ.filter (b < ·),
            sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1) by
          rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hbc : b < c <;> [ (simp [hbc, lt_trans hab_lt hbc]; ring); simp [hbc] ]]; ring
    · simp only [hab_lt, ↓reduceIte]
      by_cases hba_lt : b < a
      · simp only [hba_lt, hba_lt.ne, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
        rw [show (∑ c : Fin cfg.N, if b < c ∧ a < c then 16 * Real.cot (θ a) *
              Real.cot (θ b) * sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1) else 0) =
            16 * Real.cot (θ a) * Real.cot (θ b) * ∑ c ∈ Finset.univ.filter (a < ·),
              sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1) by
            rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases hac : a < c <;> [ (simp [hac, lt_trans hba_lt hac]; ring); simp [hac] ]]; ring
      · have hab : a = b := le_antisymm (not_lt.mp hba_lt) (not_lt.mp hab_lt); subst hab
        simp only [hba_lt, and_true, and_self, ↓reduceIte, ← Finset.sum_filter]
        simp_rw [show ∀ c : Fin cfg.N, 16 * Real.cot (θ a) * Real.cot (θ a) *
            sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1) =
            (16 * Real.cot (θ a) ^ 2) * (sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1))
            from fun _ ↦ by ring, ← Finset.mul_sum]; ring
  · simp [term, hm, hn, hKind, hSqKind]
  · simp [term, hm, hn, hKind, hSqKind]
  · simp [term, hm, hn, hKind, hSqKind]
  · rename_i k₁ k₂
    have htp0 : (∑ c, ∑ d, mNat cfg.m0 d.1 * term (.theta c) (.phi d)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by simp [term, hm, hn, hKind]
    rw [htp0, mul_zero, add_zero]; simp only [hSqKind]
    by_cases hk : k₁ = k₂
    · subst hk; simp only [↓reduceIte]
      have hpair : ∀ c d : Fin cfg.N, term (.theta c) (.theta d) =
          (if c < d ∧ d = k₁ then 16 * sphereS cfg.N (κ t) θ k₁ * Real.cos (θ k₁) ^ 2 *
            sphereF cfg.N (κ t) θ k₁ * (sphereF cfg.N (κ t) θ k₁ - 1) *
            ((sphereS cfg.N (κ t) θ c)⁻¹ * Real.cot (θ c) ^ 2) else 0) +
          (if d < c ∧ c = k₁ then 16 * sphereS cfg.N (κ t) θ k₁ * Real.cos (θ k₁) ^ 2 *
            sphereF cfg.N (κ t) θ k₁ * (sphereF cfg.N (κ t) θ k₁ - 1) *
            ((sphereS cfg.N (κ t) θ d)⁻¹ * Real.cot (θ d) ^ 2) else 0) := fun c d ↦ by
        simp only [term, hm, hn, hKind, hThetaPair, dKind]
        by_cases h1 : c < d ∧ d = k₁
        · obtain ⟨hcd, rfl⟩ := h1
          simp only [hcd, asymm hcd, and_self, false_and, ↓reduceIte, add_zero]
          have hSk := hS_ne d; have hSc := hS_ne c
          have hcot := cot_sq_mul_sphereF_sub_one hκ1 (k := d) (hx d).1
          dsimp only [θ] at hSk hSc hcot ⊢; field_simp [hscale, hSk, hSc]
          linear_combination 16 * sphereF cfg.N (κ t) θ d * (sphereF cfg.N (κ t) θ d - 1) *
            Real.cot (θ c) ^ 2 * hcot
        · simp only [h1, ↓reduceIte, zero_add]
          by_cases h2 : d < c ∧ c = k₁
          · obtain ⟨hdc, rfl⟩ := h2
            simp only [hdc, and_self, ↓reduceIte]
            have hSk := hS_ne c; have hSd := hS_ne d
            have hcot := cot_sq_mul_sphereF_sub_one hκ1 (k := c) (hx c).1
            dsimp only [θ] at hSk hSd hcot ⊢; field_simp [hscale, hSk, hSd]
            linear_combination 16 * sphereF cfg.N (κ t) θ c * (sphereF cfg.N (κ t) θ c - 1) *
              Real.cot (θ d) ^ 2 * hcot
          · simp only [h2, ↓reduceIte]; ring
      simp_rw [hpair, Finset.sum_add_distrib]
      have hs1 : (∑ c : Fin cfg.N, ∑ d : Fin cfg.N, if c < d ∧ d = k₁ then
            16 * sphereS cfg.N (κ t) θ k₁ * Real.cos (θ k₁) ^ 2 * sphereF cfg.N (κ t) θ k₁ *
              (sphereF cfg.N (κ t) θ k₁ - 1) * ((sphereS cfg.N (κ t) θ c)⁻¹ * Real.cot (θ c) ^ 2)
            else 0) =
          16 * sphereS cfg.N (κ t) θ k₁ * Real.cos (θ k₁) ^ 2 * sphereF cfg.N (κ t) θ k₁ *
            (sphereF cfg.N (κ t) θ k₁ - 1) * ∑ c ∈ Finset.univ.filter (· < k₁),
              (sphereS cfg.N (κ t) θ c)⁻¹ * Real.cot (θ c) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single k₁]
        · by_cases hck : c < k₁ <;> simp [hck]
        · intro d _ hdk; simp [hdk]
        · intro hm'; exact False.elim (hm' (Finset.mem_univ k₁))
      have hs2 : (∑ c : Fin cfg.N, ∑ d : Fin cfg.N, if d < c ∧ c = k₁ then
            16 * sphereS cfg.N (κ t) θ k₁ * Real.cos (θ k₁) ^ 2 * sphereF cfg.N (κ t) θ k₁ *
              (sphereF cfg.N (κ t) θ k₁ - 1) * ((sphereS cfg.N (κ t) θ d)⁻¹ * Real.cot (θ d) ^ 2)
            else 0) =
          16 * sphereS cfg.N (κ t) θ k₁ * Real.cos (θ k₁) ^ 2 * sphereF cfg.N (κ t) θ k₁ *
            (sphereF cfg.N (κ t) θ k₁ - 1) * ∑ c ∈ Finset.univ.filter (· < k₁),
              (sphereS cfg.N (κ t) θ c)⁻¹ * Real.cot (θ c) ^ 2 := by
        rw [Finset.sum_comm, hs1]
      rw [hs1, hs2]; ring
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_]; · ring
      simp only [term, hm, hn, hKind, hThetaPair]
      by_cases h1 : c < d ∧ d = k₁
      · obtain ⟨hcd, rfl⟩ := h1
        simp only [hcd, hk, asymm hcd, and_self, and_false, false_and, ↓reduceIte]; ring
      · simp only [h1, ↓reduceIte]
        by_cases h2 : d < c ∧ c = k₁
        · obtain ⟨hdc, rfl⟩ := h2
          simp only [hdc, hk, asymm hdc, and_self, and_false, false_and, ↓reduceIte]; ring
        · simp only [h2, ↓reduceIte]; ring
  all_goals simp [term, hm, hn, hKind, hSqKind]

end Papers.arxiv_2505_22589
