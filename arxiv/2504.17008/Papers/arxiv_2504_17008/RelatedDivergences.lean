module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, "Relationship between
   Hölder Divergence and Functional Density Power Divergence: Intersection and Generalization",
   arXiv:2504.17008 (v1), https://arxiv.org/abs/2504.17008. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17008.Defs

import Mathlib.Analysis.Convex.Deriv

/-!
# Section 3: Related Divergences (Hölder Divergence and Functional Density Power Divergence)

This module formalizes Section 3 (`\label{sec:related_divergences}`) of Masahiro Kobayashi,
*Relationship between Hölder Divergence and Functional Density Power Divergence: Intersection and
Generalization* (`arXiv:2504.17008v1`).

## Main definitions and results

- **Section 3.1 (Hölder divergence)**:
  - `realSign`: the real sign function $\mathrm{sign}(z) = z / |z|$ with $\mathrm{sign}(0) = 0$.
  - **Definition 4**: `IsHolderGenerator`, `holderScore` (eq. (1)), `holderDivergence`,
    representation as a composite scoring rule `holderScore_eq_compositeScore`, affine invariance
    `holderDivergence_affineTransform`, and special cases `dpdHolderEta` (DPD), `psHolderEta`
    (pseudo-spherical $\gamma$-divergence), and `bhdHolderEta` (Bregman–Hölder divergence).
- **Section 3.2 (Functional density power divergence)**:
  - **Definition 5 (`\label{def:FDPD}`) & Remark 1 (`\label{remark:FDP_score}`)**:
    `IsFDPDGenerator`, `fdpDivergence` (eqs. (3a)–(3b)), `fdpScore` (eqs. (4a)–(4b)),
    **Remark 1** (`fdpScore_eq_compositeScore_of_pos` and
    `fdpScore_zero_isComposite_iff_deriv_const`), generator affine scaling
    `fdpDivergence_affine_generator`, $\gamma \to 0^+$ limit `tendsto_fdpDivergence_scalar_limit`,
    and admissibility of the DPD, $\gamma$-divergence, JHHB, and BDPD generators.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_17008

/-! ### Section 3.1: Definition 4 (Hölder score and divergence) -/

section HolderDivergence

variable {X : Type*} [MeasurableSpace X]

/-- The real sign function $\mathrm{sign}(z) = z / |z|$ with $\mathrm{sign}(0) = 0$
(Section 3.1, line 199). -/
noncomputable def realSign (z : ℝ) : ℝ :=
  z / |z|

theorem realSign_def (z : ℝ) : realSign z = z / |z| := rfl

@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign]

theorem realSign_of_pos {z : ℝ} (hz : 0 < z) : realSign z = 1 := by
  rw [realSign, abs_of_pos hz, div_self hz.ne']

theorem realSign_of_neg {z : ℝ} (hz : z < 0) : realSign z = -1 := by
  rw [realSign, abs_of_neg hz, div_neg, div_self hz.ne]

/-- Admissibility conditions on the generating function $\eta : \mathbb{R} \to \mathbb{R}$ of a
Hölder score of order $\gamma > 0$ (Definition 4):
$\eta(1) = -1$ and $\eta(z) \ge -z^{1+\gamma}$ for all $z \ge 0$. -/
def IsHolderGenerator (γ : ℝ) (η : ℝ → ℝ) : Prop :=
  η 1 = -1 ∧ ∀ z : ℝ, 0 ≤ z → -z ^ (1 + γ) ≤ η z

theorem isHolderGenerator_def (γ : ℝ) (η : ℝ → ℝ) :
    IsHolderGenerator γ η ↔ η 1 = -1 ∧ ∀ z : ℝ, 0 ≤ z → -z ^ (1 + γ) ≤ η z :=
  Iff.rfl

/-- **Definition 4 (Hölder score, eqs. (1)–(2))**:
$S_{\eta, \gamma}(g, f) =
\eta(\langle g f^\gamma \rangle / \langle f^{1+\gamma} \rangle) \langle f^{1+\gamma} \rangle$
for $\gamma > 0$, and $-\langle g \log f \rangle + \langle f \rangle$ for $\gamma = 0$. -/
noncomputable def holderScore (ν : Measure X) (η : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) : ℝ :=
  if 0 < γ then
    η (crossPowerIntegral ν γ g f / powerIntegral ν γ f) * powerIntegral ν γ f
  else
    -logCrossIntegral ν g f + expectIntegral ν f

theorem holderScore_of_pos (ν : Measure X) (η : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ) (g f : X → ℝ) :
    holderScore ν η γ g f =
      η (crossPowerIntegral ν γ g f / powerIntegral ν γ f) * powerIntegral ν γ f := by
  simp [holderScore, hγ]

@[simp]
theorem holderScore_zero (ν : Measure X) (η : ℝ → ℝ) (g f : X → ℝ) :
    holderScore ν η 0 g f = -logCrossIntegral ν g f + expectIntegral ν f := by
  simp [holderScore]

/-- For $\gamma > 0$, the Hölder score is a composite scoring rule (Definition 1) with
$U(z) = z^\gamma$, $V(z) = z^{1+\gamma}$, and $T(x, y) = \eta(x / y) y$. -/
theorem holderScore_eq_compositeScore (ν : Measure X) (η : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (g f : X → ℝ) :
    holderScore ν η γ g f =
      compositeScore ν (fun z ↦ z ^ γ) (fun z ↦ z ^ (1 + γ)) (fun x y ↦ η (x / y) * y) g f := by
  rw [holderScore_of_pos ν η hγ, compositeScore_def, crossPowerIntegral_def, powerIntegral_def]

/-- Self-evaluation of the Hölder score for $\gamma > 0$: when $\eta(1) = -1$ and
$g \in \mathcal{F}_\gamma(\nu)$, $S_{\eta, \gamma}(g, g) = -\langle g^{1+\gamma} \rangle$. -/
theorem holderScore_self_of_pos {ν : Measure X} {η : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hη1 : η 1 = -1) {g : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) :
    holderScore ν η γ g g = -powerIntegral ν γ g := by
  have hpos : 0 < powerIntegral ν γ g := powerIntegral_pos hg
  rw [holderScore_of_pos ν η hγ, crossPowerIntegral_self ν hγ.le hg.1.2.1,
    div_self hpos.ne', hη1, neg_one_mul]

/-- **Definition 4 (Hölder divergence)**:
$D_{\eta, \gamma}(g, f) =
\eta(\langle g f^\gamma \rangle / \langle f^{1+\gamma} \rangle)\langle f^{1+\gamma} \rangle +
\langle g^{1+\gamma} \rangle$ for $\gamma > 0$, and
$\langle g \log(g/f) \rangle - \langle g \rangle + \langle f \rangle$ for $\gamma = 0$. -/
noncomputable def holderDivergence (ν : Measure X) (η : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) : ℝ :=
  if 0 < γ then
    η (crossPowerIntegral ν γ g f / powerIntegral ν γ f) * powerIntegral ν γ f +
      powerIntegral ν γ g
  else
    relEntropyIntegral ν g f - expectIntegral ν g + expectIntegral ν f

theorem holderDivergence_of_pos (ν : Measure X) (η : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (g f : X → ℝ) :
    holderDivergence ν η γ g f =
      η (crossPowerIntegral ν γ g f / powerIntegral ν γ f) * powerIntegral ν γ f +
        powerIntegral ν γ g := by
  simp [holderDivergence, hγ]

@[simp]
theorem holderDivergence_zero (ν : Measure X) (η : ℝ → ℝ) (g f : X → ℝ) :
    holderDivergence ν η 0 g f =
      relEntropyIntegral ν g f - expectIntegral ν g + expectIntegral ν f := by
  simp [holderDivergence]

/-- For $\gamma > 0$, $\eta(1) = -1$, and $g \in \mathcal{F}_\gamma(\nu)$, the Hölder divergence
equals the score difference $S_{\eta, \gamma}(g, f) - S_{\eta, \gamma}(g, g)$. -/
theorem holderDivergence_eq_scoreDivergence_of_pos {ν : Measure X} {η : ℝ → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hη1 : η 1 = -1) {g : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (f : X → ℝ) :
    holderDivergence ν η γ g f = scoreDivergence (holderScore ν η γ) g f := by
  rw [scoreDivergence_def, holderScore_self_of_pos hγ hη1 hg, sub_neg_eq_add,
    holderDivergence_of_pos ν η hγ, holderScore_of_pos ν η hγ]

/-- Every Hölder divergence ($\gamma > 0$) on $\mathbb{R}^d$ is affine invariant with scale factor
$h(\bm{\Sigma}, \bm{\mu}) = |\det \bm{\Sigma}|^{-\gamma}$. -/
theorem holderDivergence_affineTransform {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (μ : Fin d → ℝ) (η : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    {g f : (Fin d → ℝ) → ℝ} (hg : ∀ᵐ x ∂volume, 0 ≤ g x) (hf : ∀ᵐ x ∂volume, 0 ≤ f x) :
    |M.det| ^ (-γ) *
        holderDivergence volume η γ (affineTransform M μ g) (affineTransform M μ f) =
      holderDivergence volume η γ g f := by
  have habs_pos : 0 < |M.det| := abs_pos.2 hM
  have hrpow_ne : |M.det| ^ γ ≠ 0 := (Real.rpow_pos_of_pos habs_pos γ).ne'
  have hcancel : |M.det| ^ (-γ) * |M.det| ^ γ = 1 := by
    rw [← Real.rpow_add habs_pos (-γ) γ, neg_add_cancel, Real.rpow_zero]
  rw [holderDivergence_of_pos _ _ hγ, holderDivergence_of_pos _ _ hγ,
    crossPowerIntegral_affineTransform hM μ γ g hf,
    powerIntegral_affineTransform hM μ γ hf,
    powerIntegral_affineTransform hM μ γ hg,
    mul_div_mul_left _ _ hrpow_ne]
  calc
    |M.det| ^ (-γ) *
        (η (crossPowerIntegral volume γ g f / powerIntegral volume γ f) *
            (|M.det| ^ γ * powerIntegral volume γ f) +
          |M.det| ^ γ * powerIntegral volume γ g)
      = (|M.det| ^ (-γ) * |M.det| ^ γ) *
          (η (crossPowerIntegral volume γ g f / powerIntegral volume γ f) *
            powerIntegral volume γ f + powerIntegral volume γ g) := by ring
    _ = η (crossPowerIntegral volume γ g f / powerIntegral volume γ f) *
          powerIntegral volume γ f + powerIntegral volume γ g := by
        rw [hcancel, one_mul]

/-- The density power divergence (DPD) Hölder generator $\eta(z) = \gamma - (1+\gamma)z$
(Section 3.1, line 197). -/
def dpdHolderEta (γ z : ℝ) : ℝ :=
  γ - (1 + γ) * z

@[simp]
theorem dpdHolderEta_def (γ z : ℝ) : dpdHolderEta γ z = γ - (1 + γ) * z := rfl

/-- The pseudo-spherical (PS) type $\gamma$-divergence Hölder generator $\eta(z) = -z^{1+\gamma}$
(Section 3.1, line 198). -/
noncomputable def psHolderEta (γ z : ℝ) : ℝ :=
  -z ^ (1 + γ)

@[simp]
theorem psHolderEta_def (γ z : ℝ) : psHolderEta γ z = -z ^ (1 + γ) := rfl

/-- The Bregman–Hölder divergence (BHD) generator
$\eta(z) = -|\kappa z - \kappa + 1|^{(1+\gamma)/\kappa} \mathrm{sign}(\kappa z - \kappa + 1)$
(Section 3.1, line 199). -/
noncomputable def bhdHolderEta (κ γ z : ℝ) : ℝ :=
  -|κ * z - κ + 1| ^ ((1 + γ) / κ) * realSign (κ * z - κ + 1)

@[simp]
theorem bhdHolderEta_def (κ γ z : ℝ) :
    bhdHolderEta κ γ z = -|κ * z - κ + 1| ^ ((1 + γ) / κ) * realSign (κ * z - κ + 1) := rfl

/-- Bernoulli/tangent-line inequality $(1+\gamma)z - \gamma \le z^{1+\gamma}$ for $\gamma \ge 0$
and $z \ge 0$, used throughout Sections 3–5 and Appendices C, D, F. -/
theorem one_add_mul_sub_le_rpow {γ z : ℝ} (hγ : 0 ≤ γ) (hz : 0 ≤ z) :
    (1 + γ) * z - γ ≤ z ^ (1 + γ) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [mul_zero, zero_sub, Real.zero_rpow (by linarith)]
    linarith
  · have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (1 + γ)) :=
      convexOn_rpow (by linarith)
    have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ (1 + γ)) (1 + γ) 1 := by
      simpa [add_sub_cancel_left] using
        Real.hasDerivAt_rpow_const (p := 1 + γ) (x := 1) (Or.inl one_ne_zero)
    rcases lt_trichotomy z 1 with hlt | rfl | hgt
    · have hslope := hconv.slope_le_deriv (mem_Ici.2 hz) (mem_Ici.2 zero_le_one) hlt
        hderiv.differentiableAt
      rw [hderiv.deriv, slope_def_field, Real.one_rpow, div_le_iff₀ (sub_pos.2 hlt)] at hslope
      linarith
    · rw [Real.one_rpow]
      linarith
    · have hslope := hconv.deriv_le_slope (mem_Ici.2 zero_le_one) (mem_Ici.2 hz) hgt
        hderiv.differentiableAt
      rw [hderiv.deriv, slope_def_field, Real.one_rpow, le_div_iff₀ (sub_pos.2 hgt)] at hslope
      linarith

/-- `dpdHolderEta γ` satisfies `IsHolderGenerator γ` for all $\gamma > 0$. -/
theorem isHolderGenerator_dpdHolderEta {γ : ℝ} (hγ : 0 < γ) :
    IsHolderGenerator γ (dpdHolderEta γ) := by
  refine ⟨by simp [dpdHolderEta], fun z hz ↦ ?_⟩
  simp only [dpdHolderEta]
  linarith [one_add_mul_sub_le_rpow hγ.le hz]

/-- `psHolderEta γ` satisfies `IsHolderGenerator γ` for all $\gamma > 0$. -/
theorem isHolderGenerator_psHolderEta (γ : ℝ) :
    IsHolderGenerator γ (psHolderEta γ) :=
  ⟨by simp [psHolderEta], fun _ _ ↦ le_rfl⟩

/-- `bhdHolderEta κ γ` satisfies `IsHolderGenerator γ` for all $\kappa \ge 1$ and $\gamma > 0$
(Section 3.1, line 199). -/
theorem isHolderGenerator_bhdHolderEta {κ γ : ℝ} (hκ : 1 ≤ κ) (hγ : 0 < γ) :
    IsHolderGenerator γ (bhdHolderEta κ γ) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le one_pos hκ
  have hexp_pos : 0 < (1 + γ) / κ := div_pos (by linarith) hκ_pos
  refine ⟨?_, fun z hz ↦ ?_⟩
  · simp [bhdHolderEta, realSign_of_pos one_pos]
  · simp only [bhdHolderEta]
    set u := κ * z - κ + 1
    rcases lt_trichotomy u 0 with hu_neg | hu0 | hu_pos
    · rw [realSign_of_neg hu_neg, mul_neg_one, neg_neg]
      exact le_trans (neg_nonpos.2 (Real.rpow_nonneg hz _))
        (Real.rpow_nonneg (abs_nonneg u) _)
    · rw [hu0, realSign_zero, mul_zero]
      exact neg_nonpos.2 (Real.rpow_nonneg hz _)
    · rw [realSign_of_pos hu_pos, mul_one, abs_of_pos hu_pos, neg_le_neg_iff]
      have hu_le : u ≤ z ^ κ := by
        have h := one_add_mul_sub_le_rpow (γ := κ - 1) (sub_nonneg.2 hκ) hz
        have h1 : 1 + (κ - 1) = κ := by ring
        rw [h1] at h
        dsimp [u]
        linarith
      have hpow := Real.rpow_le_rpow hu_pos.le hu_le hexp_pos.le
      have hrhs : (z ^ κ) ^ ((1 + γ) / κ) = z ^ (1 + γ) := by
        rw [← Real.rpow_mul hz, mul_div_cancel₀ _ hκ_pos.ne']
      rwa [hrhs] at hpow

/-- As stated in Section 3.1 (line 200), `bhdHolderEta` reduces to `psHolderEta` when $\kappa = 1$
for all $z \ge 0$. -/
theorem bhdHolderEta_one {γ : ℝ} (hγ : 0 < γ) {z : ℝ} (hz : 0 ≤ z) :
    bhdHolderEta 1 γ z = psHolderEta γ z := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  simp only [bhdHolderEta, psHolderEta, one_mul, sub_add_cancel, div_one]
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [abs_zero, Real.zero_rpow h1γ, realSign_zero, mul_zero, neg_zero]
  · rw [abs_of_pos hz_pos, realSign_of_pos hz_pos, mul_one]

/-- As stated in Section 3.1 (line 200), `bhdHolderEta` reduces to `dpdHolderEta` when
$\kappa = 1 + \gamma$ for all $z \in \mathbb{R}$. -/
theorem bhdHolderEta_one_add_gamma {γ : ℝ} (hγ : 0 < γ) (z : ℝ) :
    bhdHolderEta (1 + γ) γ z = dpdHolderEta γ z := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  simp only [bhdHolderEta, dpdHolderEta,
    show (1 + γ) * z - (1 + γ) + 1 = (1 + γ) * z - γ by ring,
    div_self h1γ, Real.rpow_one]
  set u := (1 + γ) * z - γ
  rcases lt_trichotomy u 0 with hu_neg | hu0 | hu_pos
  · rw [abs_of_neg hu_neg, realSign_of_neg hu_neg]; dsimp [u]; ring
  · rw [hu0, abs_zero, realSign_zero, mul_zero]; linarith
  · rw [abs_of_pos hu_pos, realSign_of_pos hu_pos, mul_one]; dsimp [u]; ring

/-- Section 3.1 (line 197): with $\eta(z) = \gamma - (1+\gamma)z$ (`dpdHolderEta γ`), the Hölder
divergence equals $\langle g^{1+\gamma} \rangle - (1+\gamma)\langle g f^\gamma \rangle +
\gamma \langle f^{1+\gamma} \rangle$ (the scaled DPD). -/
theorem holderDivergence_dpdHolderEta_eq (ν : Measure X) {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hF : powerIntegral ν γ f ≠ 0) :
    holderDivergence ν (dpdHolderEta γ) γ g f =
      powerIntegral ν γ g - (1 + γ) * crossPowerIntegral ν γ g f +
        γ * powerIntegral ν γ f := by
  rw [holderDivergence_of_pos ν _ hγ, dpdHolderEta_def, sub_mul, mul_assoc,
    div_mul_cancel₀ _ hF]
  ring

/-- Section 3.1 (line 198): with $\eta(z) = -z^{1+\gamma}$ (`psHolderEta γ`), the Hölder
divergence equals $\langle g^{1+\gamma} \rangle - \langle g f^\gamma \rangle^{1+\gamma} /
\langle f^{1+\gamma} \rangle^\gamma$ (the pseudo-spherical $\gamma$-divergence). -/
theorem holderDivergence_psHolderEta_eq (ν : Measure X) {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hC : 0 ≤ crossPowerIntegral ν γ g f) (hF : 0 < powerIntegral ν γ f) :
    holderDivergence ν (psHolderEta γ) γ g f =
      powerIntegral ν γ g -
        crossPowerIntegral ν γ g f ^ (1 + γ) / powerIntegral ν γ f ^ γ := by
  rw [holderDivergence_of_pos ν _ hγ, psHolderEta_def, Real.div_rpow hC hF.le]
  have hY : powerIntegral ν γ f ^ (1 + γ) = powerIntegral ν γ f ^ γ * powerIntegral ν γ f := by
    rw [add_comm 1 γ, Real.rpow_add hF γ 1, Real.rpow_one]
  rw [hY, neg_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hF.ne']
  ring

end HolderDivergence

/-! ### Section 3.2: Definition 5 (Functional density power score and divergence) & Remark 1 -/

section FunctionalDensityPowerDivergence

variable {X : Type*} [MeasurableSpace X]

/-- **Definition 5 (`\label{def:FDPD}`, Admissible FDPD generator)**:
$\varphi : \mathbb{R} \to \mathbb{R}$ is an admissible FDPD generator if
$\psi(z) = \varphi(e^z)$ is continuous, strictly increasing, and convex on $\mathbb{R}$. -/
def IsFDPDGenerator (φ : ℝ → ℝ) : Prop :=
  Continuous (fun z : ℝ ↦ φ (Real.exp z)) ∧
    StrictMono (fun z : ℝ ↦ φ (Real.exp z)) ∧
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ φ (Real.exp z))

theorem isFDPDGenerator_def (φ : ℝ → ℝ) :
    IsFDPDGenerator φ ↔
      Continuous (fun z : ℝ ↦ φ (Real.exp z)) ∧
        StrictMono (fun z : ℝ ↦ φ (Real.exp z)) ∧
        ConvexOn ℝ Set.univ (fun z : ℝ ↦ φ (Real.exp z)) :=
  Iff.rfl

/-- If `IsFDPDGenerator φ` holds, then $\varphi$ is continuous on $(0, \infty)$. -/
theorem IsFDPDGenerator.continuousOn_Ioi {φ : ℝ → ℝ} (hφ : IsFDPDGenerator φ) :
    ContinuousOn φ (Ioi 0) := by
  have hlog : ContinuousOn Real.log (Ioi 0) :=
    continuousOn_log.mono fun x hx ↦ (mem_Ioi.1 hx).ne'
  have hcomp : ContinuousOn (fun x : ℝ ↦ φ (Real.exp (Real.log x))) (Ioi 0) :=
    hφ.1.comp_continuousOn hlog
  refine hcomp.congr fun x hx ↦ ?_
  dsimp only
  rw [Real.exp_log hx]

/-- If `IsFDPDGenerator φ` holds, then $\varphi$ is strictly increasing on $(0, \infty)$. -/
theorem IsFDPDGenerator.strictMonoOn_Ioi {φ : ℝ → ℝ} (hφ : IsFDPDGenerator φ) :
    StrictMonoOn φ (Ioi 0) := by
  intro x hx y hy hxy
  rw [← Real.exp_log hx, ← Real.exp_log hy]
  exact hφ.2.1 (Real.log_lt_log hx hxy)

/-- **Definition 5 (`\label{def:FDPD}`, Functional density power divergence, eqs. (3a)–(3b))**:
$D_{\varphi, \gamma}(g, f) =
\frac{1}{\gamma}\varphi(\langle g^{1+\gamma} \rangle) -
\frac{1+\gamma}{\gamma}\varphi(\langle g f^\gamma \rangle) +
\varphi(\langle f^{1+\gamma} \rangle)$ for $\gamma > 0$, and
$\varphi'(\langle g \rangle)\langle g \log(g/f) \rangle - \varphi(\langle g \rangle) +
\varphi(\langle f \rangle)$ for $\gamma = 0$. -/
noncomputable def fdpDivergence (ν : Measure X) (φ : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) : ℝ :=
  if 0 < γ then
    (1 / γ) * φ (powerIntegral ν γ g) -
      ((1 + γ) / γ) * φ (crossPowerIntegral ν γ g f) +
      φ (powerIntegral ν γ f)
  else
    deriv φ (expectIntegral ν g) * relEntropyIntegral ν g f -
      φ (expectIntegral ν g) + φ (expectIntegral ν f)

theorem fdpDivergence_of_pos (ν : Measure X) (φ : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (g f : X → ℝ) :
    fdpDivergence ν φ γ g f =
      (1 / γ) * φ (powerIntegral ν γ g) -
        ((1 + γ) / γ) * φ (crossPowerIntegral ν γ g f) +
        φ (powerIntegral ν γ f) := by
  simp [fdpDivergence, hγ]

@[simp]
theorem fdpDivergence_zero (ν : Measure X) (φ : ℝ → ℝ) (g f : X → ℝ) :
    fdpDivergence ν φ 0 g f =
      deriv φ (expectIntegral ν g) * relEntropyIntegral ν g f -
        φ (expectIntegral ν g) + φ (expectIntegral ν f) := by
  simp [fdpDivergence]

/-- **Definition 5 (`\label{def:FDPD}`, Functional density power score, eqs. (4a)–(4b))**:
$S_{\varphi, \gamma}(g, f) =
\gamma \varphi(\langle f^{1+\gamma} \rangle) - (1+\gamma)\varphi(\langle g f^\gamma \rangle)$
for $\gamma > 0$, and
$-\varphi'(\langle g \rangle)\langle g \log f \rangle + \varphi(\langle f \rangle)$ for
$\gamma = 0$. -/
noncomputable def fdpScore (ν : Measure X) (φ : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) : ℝ :=
  if 0 < γ then
    γ * φ (powerIntegral ν γ f) - (1 + γ) * φ (crossPowerIntegral ν γ g f)
  else
    -deriv φ (expectIntegral ν g) * logCrossIntegral ν g f + φ (expectIntegral ν f)

theorem fdpScore_of_pos (ν : Measure X) (φ : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ) (g f : X → ℝ) :
    fdpScore ν φ γ g f =
      γ * φ (powerIntegral ν γ f) - (1 + γ) * φ (crossPowerIntegral ν γ g f) := by
  simp [fdpScore, hγ]

@[simp]
theorem fdpScore_zero (ν : Measure X) (φ : ℝ → ℝ) (g f : X → ℝ) :
    fdpScore ν φ 0 g f =
      -deriv φ (expectIntegral ν g) * logCrossIntegral ν g f + φ (expectIntegral ν f) := by
  simp [fdpScore]

/-- For $\gamma > 0$ and $\nu$-a.e. nonnegative $g$, $D_{\varphi, \gamma}(g, f) =
\frac{1}{\gamma} (S_{\varphi, \gamma}(g, f) - S_{\varphi, \gamma}(g, g))$. -/
theorem fdpDivergence_eq_inv_gamma_mul_scoreDivergence {ν : Measure X} (φ : ℝ → ℝ) {γ : ℝ}
    (hγ : 0 < γ) {g : X → ℝ} (hg : ∀ᵐ x ∂ν, 0 ≤ g x) (f : X → ℝ) :
    fdpDivergence ν φ γ g f = (1 / γ) * scoreDivergence (fdpScore ν φ γ) g f := by
  rw [fdpDivergence_of_pos ν φ hγ, scoreDivergence_def, fdpScore_of_pos ν φ hγ,
    fdpScore_of_pos ν φ hγ, crossPowerIntegral_self ν hγ.le hg]
  field_simp [hγ.ne']
  ring

/-- **Remark 1 (`\label{remark:FDP_score}`, part 1)**:
When $\gamma > 0$, eq. (4a) defines a composite scoring rule (Definition 1) for any function
$\varphi$ with $U(z) = z^\gamma$, $V(z) = z^{1+\gamma}$, and
$T(x, y) = -(1+\gamma)\varphi(x) + \gamma\varphi(y)$. -/
theorem fdpScore_eq_compositeScore_of_pos (ν : Measure X) (φ : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (g f : X → ℝ) :
    fdpScore ν φ γ g f =
      compositeScore ν (fun z ↦ z ^ γ) (fun z ↦ z ^ (1 + γ))
        (fun x y ↦ -(1 + γ) * φ x + γ * φ y) g f := by
  rw [fdpScore_of_pos ν φ hγ, compositeScore_def, crossPowerIntegral_def, powerIntegral_def]
  ring

/-- **Remark 1 (`\label{remark:FDP_score}`, part 2)**:
When $\gamma = 0$, the expression $-\varphi'(X) L + \varphi(Y)$ (where $X = \langle g \rangle$,
$L = \langle g \log f \rangle$, $Y = \langle f \rangle$) factors through a composite scoring rule
$T(L, Y)$ independent of $X = \langle g \rangle > 0$ if and only if $\varphi'$ is constant on
$(0, \infty)$. -/
theorem fdpScore_zero_isComposite_iff_deriv_const (φ : ℝ → ℝ) :
    (∃ T : ℝ → ℝ → ℝ, ∀ X > 0, ∀ L Y : ℝ, -deriv φ X * L + φ Y = T L Y) ↔
      ∃ c : ℝ, ∀ X > 0, deriv φ X = c := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨deriv φ 1, fun X hX ↦ ?_⟩
    have h1 := hT X hX 1 0
    have h2 := hT 1 zero_lt_one 1 0
    linarith
  · rintro ⟨c, hc⟩
    refine ⟨fun L Y ↦ -c * L + φ Y, fun X hX L Y ↦ ?_⟩
    rw [hc X hX]

/-- Invariance of the FDPD under affine transformations of the generator $\varphi$
(Section 3.2, line 226): $D_{a\varphi + b, \gamma}(g, f) = a D_{\varphi, \gamma}(g, f)$. -/
theorem fdpDivergence_affine_generator (ν : Measure X) (φ : ℝ → ℝ) (a b : ℝ) {γ : ℝ}
    (g f : X → ℝ) (hdiff : γ ≤ 0 → DifferentiableAt ℝ φ (expectIntegral ν g)) :
    fdpDivergence ν (fun z ↦ a * φ z + b) γ g f = a * fdpDivergence ν φ γ g f := by
  by_cases hγ : 0 < γ
  · rw [fdpDivergence_of_pos _ _ hγ, fdpDivergence_of_pos _ _ hγ]
    field_simp [hγ.ne']
    ring
  · have hγ_le : γ ≤ 0 := not_lt.1 hγ
    simp only [fdpDivergence, hγ, ↓reduceIte]
    have hderiv : deriv (fun z ↦ a * φ z + b) (expectIntegral ν g) =
        a * deriv φ (expectIntegral ν g) := by
      have hd := ((hdiff hγ_le).hasDerivAt.const_mul a).add_const b
      exact hd.deriv
    rw [hderiv]
    ring

/-- **Scalar limit of the FDPD as $\gamma \to 0^+$ (Section 3.2, line 225)**:
for any $G, F > 0$, $R \in \mathbb{R}$, and $\varphi$ differentiable at $G$,
$\frac{1}{\gamma}\varphi(G) - \frac{1+\gamma}{\gamma}\varphi(G - \gamma R) + \varphi(F) \to
\varphi'(G) R - \varphi(G) + \varphi(F)$ as $\gamma \to 0^+$. -/
theorem tendsto_fdpDivergence_scalar_limit {φ : ℝ → ℝ} {G F R : ℝ}
    (hφ : DifferentiableAt ℝ φ G) :
    Tendsto (fun γ : ℝ ↦ (1 / γ) * φ G - ((1 + γ) / γ) * φ (G - γ * R) + φ F)
      (𝓝[>] 0) (𝓝 (deriv φ G * R - φ G + φ F)) := by
  have h1 : HasDerivAt (fun γ : ℝ ↦ G - γ * R) (-R) 0 := by
    have hmul : HasDerivAt (fun γ : ℝ ↦ γ * R) (1 * R) 0 := (hasDerivAt_id (0 : ℝ)).mul_const R
    have hsub : HasDerivAt (fun γ : ℝ ↦ G - γ * R) (0 - 1 * R) 0 :=
      HasDerivAt.sub (hasDerivAt_const (0 : ℝ) G) hmul
    simpa using hsub
  have h2 : HasDerivAt (fun γ : ℝ ↦ φ (G - γ * R)) (deriv φ G * (-R)) 0 := by
    have hφ0 : HasDerivAt φ (deriv φ G) (G - 0 * R) := by
      simpa using hφ.hasDerivAt
    exact hφ0.comp 0 h1
  have h3 : HasDerivAt (fun γ : ℝ ↦ φ G - φ (G - γ * R)) (deriv φ G * R) 0 := by
    have hsub : HasDerivAt (fun γ : ℝ ↦ φ G - φ (G - γ * R))
        (0 - deriv φ G * (-R)) 0 :=
      HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (φ G)) h2
    simpa using hsub
  have hslope : Tendsto (fun γ : ℝ ↦ (φ G - φ (G - γ * R)) / γ)
      (𝓝[>] 0) (𝓝 (deriv φ G * R)) := by
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono 0 fun x hx ↦ (mem_Ioi.1 hx).ne'
    have ht' := (hasDerivAt_iff_tendsto_slope_zero.1 h3).mono_left hsub
    simpa [smul_eq_mul, div_eq_inv_mul] using ht'
  have hφG : Tendsto (fun γ : ℝ ↦ φ (G - γ * R)) (𝓝[>] 0) (𝓝 (φ G)) := by
    have hcont : ContinuousAt (fun γ : ℝ ↦ φ (G - γ * R)) 0 := h2.continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hfull := (hslope.sub hφG).add (tendsto_const_nhds (x := φ F))
  refine hfull.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hne : γ ≠ 0 := (mem_Ioi.1 hγ).ne'
  field_simp [hne]
  ring

/-- **General $\gamma \to 0^+$ limit of the FDPD expression (Section 3.2, line 225)**:
if $G(\gamma) = \langle g^{1+\gamma} \rangle$, $C(\gamma) = \langle g f^\gamma \rangle$, and
$F(\gamma) = \langle f^{1+\gamma} \rangle$ satisfy $G(0) = C(0) = G_0$, $G'(0) = L_g$,
$C'(0) = L_f$, and $F(\gamma) \to F_0$ as $\gamma \to 0^+$, then
$\frac{1}{\gamma}\varphi(G(\gamma)) - \frac{1+\gamma}{\gamma}\varphi(C(\gamma)) + \varphi(F(\gamma))
\to \varphi'(G_0)(L_g - L_f) - \varphi(G_0) + \varphi(F_0)$. -/
theorem tendsto_fdpDivergence_limit {φ G C F : ℝ → ℝ} {G₀ F₀ L_g L_f : ℝ}
    (hφ : DifferentiableAt ℝ φ G₀) (hG0 : G 0 = G₀) (hC0 : C 0 = G₀)
    (hGd : HasDerivAt G L_g 0) (hCd : HasDerivAt C L_f 0)
    (hF : Tendsto F (𝓝[>] 0) (𝓝 F₀)) (hφF : ContinuousAt φ F₀) :
    Tendsto (fun γ : ℝ ↦ (1 / γ) * φ (G γ) - ((1 + γ) / γ) * φ (C γ) + φ (F γ))
      (𝓝[>] 0) (𝓝 (deriv φ G₀ * (L_g - L_f) - φ G₀ + φ F₀)) := by
  have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono 0 fun x hx ↦ (mem_Ioi.1 hx).ne'
  have hφG : HasDerivAt (fun γ ↦ φ (G γ)) (deriv φ G₀ * L_g) 0 := by
    have h1 : HasDerivAt φ (deriv φ G₀) (G 0) := by rw [hG0]; exact hφ.hasDerivAt
    exact h1.comp 0 hGd
  have hφC : HasDerivAt (fun γ ↦ φ (C γ)) (deriv φ G₀ * L_f) 0 := by
    have h1 : HasDerivAt φ (deriv φ G₀) (C 0) := by rw [hC0]; exact hφ.hasDerivAt
    exact h1.comp 0 hCd
  have hdiff : HasDerivAt (fun γ ↦ φ (G γ) - φ (C γ)) (deriv φ G₀ * (L_g - L_f)) 0 := by
    have h := hφG.sub hφC
    have heq : deriv φ G₀ * L_g - deriv φ G₀ * L_f = deriv φ G₀ * (L_g - L_f) := by ring
    rwa [heq] at h
  have hslope : Tendsto (fun γ : ℝ ↦ (φ (G γ) - φ (C γ)) / γ)
      (𝓝[>] 0) (𝓝 (deriv φ G₀ * (L_g - L_f))) := by
    have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hdiff).mono_left hsub_nhds
    have hzero : φ (G 0) - φ (C 0) = 0 := by rw [hG0, hC0, sub_self]
    simpa [hzero, smul_eq_mul, div_eq_inv_mul] using ht
  have hC_lim : Tendsto (fun γ : ℝ ↦ φ (C γ)) (𝓝[>] 0) (𝓝 (φ G₀)) := by
    simpa [hC0] using hφC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF_lim : Tendsto (fun γ : ℝ ↦ φ (F γ)) (𝓝[>] 0) (𝓝 (φ F₀)) :=
    hφF.tendsto.comp hF
  refine ((hslope.sub hC_lim).add hF_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hne : γ ≠ 0 := (mem_Ioi.1 hγ).ne'
  field_simp [hne]
  ring

/-- The DPD generator $\varphi(z) = z$ satisfies `IsFDPDGenerator` (Section 3.2, line 227). -/
theorem isFDPDGenerator_id : IsFDPDGenerator id :=
  ⟨continuous_exp, fun _ _ h ↦ Real.exp_lt_exp.2 h, convexOn_exp⟩

/-- The $\gamma$-divergence generator $\varphi(z) = \log z$ satisfies `IsFDPDGenerator`
(Section 3.2, line 227). -/
theorem isFDPDGenerator_log : IsFDPDGenerator Real.log := by
  have hfun : (fun z : ℝ ↦ Real.log (Real.exp z)) = id := by
    ext z; exact Real.log_exp z
  rw [IsFDPDGenerator, hfun]
  exact ⟨continuous_id, strictMono_id, convexOn_id convex_univ⟩

/-- For $\zeta > 0$, the JHHB generator $\varphi(z) = (z^\zeta - 1) / \zeta$ satisfies
`IsFDPDGenerator` (Section 3.2, line 228). -/
theorem isFDPDGenerator_jhhb {ζ : ℝ} (hζ : 0 < ζ) :
    IsFDPDGenerator (fun z : ℝ ↦ (z ^ ζ - 1) / ζ) := by
  have hfun : (fun z : ℝ ↦ ((Real.exp z) ^ ζ - 1) / ζ) =
      fun z : ℝ ↦ (1 / ζ) * Real.exp (ζ * z) - 1 / ζ := by
    ext z
    rw [← Real.exp_mul, mul_comm z ζ]
    ring
  rw [IsFDPDGenerator, hfun]
  refine ⟨?_, ?_, ?_⟩
  · exact ((continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id))).sub
      continuous_const)
  · intro x y hxy
    have hexp : Real.exp (ζ * x) < Real.exp (ζ * y) :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hxy hζ)
    have hmul : (1 / ζ) * Real.exp (ζ * x) < (1 / ζ) * Real.exp (ζ * y) :=
      mul_lt_mul_of_pos_left hexp (one_div_pos.2 hζ)
    linarith
  · have hlin : ConvexOn ℝ Set.univ (fun z : ℝ ↦ Real.exp (ζ * z)) :=
      convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ ζ)
    exact (hlin.smul (one_div_nonneg.2 hζ.le)).sub (concaveOn_const (1 / ζ) convex_univ)

/-- For $\lambda_1 \ge 0$ and $\lambda_2 > 0$, the bridge density power divergence (BDPD) generator
$\varphi(z) = \log(\lambda_1 + \lambda_2 z) / \lambda_2$ satisfies `IsFDPDGenerator`
(Section 3.2, line 228). -/
theorem isFDPDGenerator_bdpd {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 < lam₂) :
    IsFDPDGenerator (fun z : ℝ ↦ Real.log (lam₁ + lam₂ * z) / lam₂) := by
  have hpos : ∀ z : ℝ, 0 < lam₁ + lam₂ * Real.exp z :=
    fun z ↦ add_pos_of_nonneg_of_pos hlam₁ (mul_pos hlam₂ (Real.exp_pos z))
  have hderiv : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ Real.log (lam₁ + lam₂ * Real.exp w) / lam₂)
      ((lam₂ * Real.exp z / (lam₁ + lam₂ * Real.exp z)) / lam₂) z := by
    intro z
    have hd1 : HasDerivAt (fun w : ℝ ↦ lam₁ + lam₂ * Real.exp w) (0 + lam₂ * Real.exp z) z :=
      (hasDerivAt_const z lam₁).add ((Real.hasDerivAt_exp z).const_mul lam₂)
    rw [zero_add] at hd1
    exact (hd1.log (hpos z).ne').div_const lam₂
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_iff_continuousAt.2 fun z ↦ (hderiv z).continuousAt
  · intro x y hxy
    have hinner : lam₁ + lam₂ * Real.exp x < lam₁ + lam₂ * Real.exp y := by
      linarith [mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 hxy) hlam₂]
    exact div_lt_div_of_pos_right (Real.log_lt_log (hpos x) hinner) hlam₂
  · refine Monotone.convexOn_univ_of_deriv (fun z ↦ (hderiv z).differentiableAt) (fun x y hxy ↦ ?_)
    rw [(hderiv x).deriv, (hderiv y).deriv]
    refine div_le_div_of_nonneg_right ?_ hlam₂.le
    have h1 : lam₂ * Real.exp x / (lam₁ + lam₂ * Real.exp x) =
        1 - lam₁ / (lam₁ + lam₂ * Real.exp x) := by
      have hne := (hpos x).ne'
      field_simp [hne]
      ring
    have h2 : lam₂ * Real.exp y / (lam₁ + lam₂ * Real.exp y) =
        1 - lam₁ / (lam₁ + lam₂ * Real.exp y) := by
      have hne := (hpos y).ne'
      field_simp [hne]
      ring
    rw [h1, h2]
    have hle_exp : lam₁ + lam₂ * Real.exp x ≤ lam₁ + lam₂ * Real.exp y := by
      linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hxy) hlam₂.le]
    have hdiv_le : lam₁ / (lam₁ + lam₂ * Real.exp y) ≤ lam₁ / (lam₁ + lam₂ * Real.exp x) :=
      div_le_div_of_nonneg_left hlam₁ (hpos x) hle_exp
    linarith

end FunctionalDensityPowerDivergence

end Papers.arxiv_2504_17008
