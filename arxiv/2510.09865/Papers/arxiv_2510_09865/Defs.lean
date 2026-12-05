module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero, and
Santos Richard Wieller Sanguino Bejarano, "Analyticity for Double Wall Carbon Nanotubes Modeled as
Timoshenko Beams with Kelvin-Voigt and Intermediate Damping", arXiv:2510.09865 (v1),
https://arxiv.org/abs/2510.09865v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PDE.IntervalLaplacian.Basic
public import PaperLib.Analysis.PDE.IntervalLaplacian.Spectrum
public import PaperLib.Analysis.PDE.IntervalLaplacian.Derivatives
public import PaperLib.Analysis.PDE.IntervalLaplacian.Sobolev
public import PaperLib.Analysis.SectorialCalculus.ImaginaryResolvent
public import PaperLib.Analysis.UnboundedOperator.SpectralInterpolation

import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Coefficients, 1D Operators, Auxiliary Facts, and Phase-Space Carrier for DWCNTs

Formalizes Section 2 ("Notations and Auxiliary Facts") and the underlying vector-space carrier of
the coupled Double-Wall Carbon Nanotube (DWCNT) Timoshenko beam system on $(0, l)$ under standard
Lean axioms:

1. **Physical coefficients (`NanotubeCoefficients`)**: positive beam lengths, Van der Waals
   coupling, bending and shear stiffnesses, mass/rotational inertias, and Kelvin–Voigt/fractional
   damping coefficients, instantiated on `NanotubeCoefficients.unit` and asymmetric
   `NanotubeCoefficients.physical` on $(0, \pi)$.
2. **One-dimensional Dirichlet and zero-mean Neumann Laplacians on $(0, l)$**: self-adjoint
   operators $A = -\partial_{xx}$ (`dirichletOp`) on $L^2(0, l; \mathbb{C})$ and
   $A_* = -\partial_{xx}$ (`neumannOp`) on $L^2_*(0, l; \mathbb{C})$, fractional powers $A^\sigma$
   and $A_*^\sigma$, spatial derivatives $\partial_x$, eigenbases $\{e_n\}$ and $\{e_n^*\}$, and
   the fractional Parseval and integration-by-parts identities.
3. **Auxiliary semigroup and interpolation theorems**: complex Hille–Yosida characterization,
   Lions' fractional-power interpolation inequality on $D(A^\gamma)$ and $D(A_*^\gamma)$, and the
   Liu–Zheng Hilbert-space dissipative generation theorem.
4. **Phase-space vector carrier (`EnergyPhaseSpace`)**: the eight-component complex vector space
   $[D(A^{1/2}) \times L^2(0, l) \times D(A_*^{1/2}) \times L^2_*(0, l)]^2$ together with the
   shear-strain maps $u_x - v$, $y_x - z$ and interlayer displacement $y - u$.

## Main declarations

* `Papers.arxiv_2510_09865.NanotubeCoefficients`,
  `Papers.arxiv_2510_09865.NanotubeCoefficients.unit`,
  `Papers.arxiv_2510_09865.NanotubeCoefficients.physical`.
* `Papers.arxiv_2510_09865.dirichletOp`, `Papers.arxiv_2510_09865.neumannOp`,
  `Papers.arxiv_2510_09865.dirichletRpow`, `Papers.arxiv_2510_09865.neumannRpow`,
  `Papers.arxiv_2510_09865.dirichletDeriv`, `Papers.arxiv_2510_09865.neumannDeriv`.
* `Papers.arxiv_2510_09865.norm_dirichletRpow_add_half_eq`,
  `Papers.arxiv_2510_09865.norm_neumannRpow_add_half_eq`,
  `Papers.arxiv_2510_09865.inner_neumannRpow_dirichletDeriv_eq_neg`.
* `Papers.arxiv_2510_09865.hille_yosida_contraction_iff`,
  `Papers.arxiv_2510_09865.lions_interpolation_dirichlet`,
  `Papers.arxiv_2510_09865.lions_interpolation_neumann`,
  `Papers.arxiv_2510_09865.liu_zheng_contraction_generation`.
* `Papers.arxiv_2510_09865.EnergyPhaseSpace`,
  `Papers.arxiv_2510_09865.uxMinusV`, `Papers.arxiv_2510_09865.yxMinusZ`,
  `Papers.arxiv_2510_09865.yMinusU`.

## Source correspondence

* `NanoarXiv10102025.tex` (`arXiv:2510.09865v1`), Section 2 and
  Section 3: `\label{OAAaste}`, `\label{EspacoFase}`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_09865

open IntervalLaplacian TauCeti.Semigroups
open scoped InnerProductSpace LinearPMap Real

/-- Positive physical coefficients for the coupled Double-Wall Carbon Nanotube (DWCNT) Timoshenko
beam system on $(0, l)$. -/
@[ext]
structure NanotubeCoefficients where
  /-- Length $l > 0$ of the spatial interval $(0, l)$. -/
  l : ℝ
  /-- Van der Waals interlayer coupling coefficient $m > 0$. -/
  m : ℝ
  /-- Bending stiffness $b_1 > 0$ of the first tube. -/
  b₁ : ℝ
  /-- Bending stiffness $b_2 > 0$ of the second tube. -/
  b₂ : ℝ
  /-- Shear stiffness $\kappa_1 > 0$ of the first tube. -/
  κ₁ : ℝ
  /-- Shear stiffness $\kappa_2 > 0$ of the second tube. -/
  κ₂ : ℝ
  /-- Transverse mass density $\rho_1 > 0$ of the first tube. -/
  ρ₁ : ℝ
  /-- Rotational mass moment of inertia $\rho_2 > 0$ of the first tube. -/
  ρ₂ : ℝ
  /-- Transverse mass density $\rho_3 > 0$ of the second tube. -/
  ρ₃ : ℝ
  /-- Rotational mass moment of inertia $\rho_4 > 0$ of the second tube. -/
  ρ₄ : ℝ
  /-- Kelvin–Voigt shear damping coefficient $\gamma_1 > 0$ of the first tube. -/
  γ₁ : ℝ
  /-- Fractional rotational damping coefficient $\gamma_2 > 0$ of the first tube. -/
  γ₂ : ℝ
  /-- Kelvin–Voigt shear damping coefficient $\gamma_3 > 0$ of the second tube. -/
  γ₃ : ℝ
  /-- Fractional rotational damping coefficient $\gamma_4 > 0$ of the second tube. -/
  γ₄ : ℝ
  /-- Positivity of the beam length $l$. -/
  hl : 0 < l
  /-- Positivity of the Van der Waals coupling $m$. -/
  hm : 0 < m
  /-- Positivity of the bending stiffness $b_1$. -/
  hb₁ : 0 < b₁
  /-- Positivity of the bending stiffness $b_2$. -/
  hb₂ : 0 < b₂
  /-- Positivity of the shear stiffness $\kappa_1$. -/
  hκ₁ : 0 < κ₁
  /-- Positivity of the shear stiffness $\kappa_2$. -/
  hκ₂ : 0 < κ₂
  /-- Positivity of the mass density $\rho_1$. -/
  hρ₁ : 0 < ρ₁
  /-- Positivity of the rotational inertia $\rho_2$. -/
  hρ₂ : 0 < ρ₂
  /-- Positivity of the mass density $\rho_3$. -/
  hρ₃ : 0 < ρ₃
  /-- Positivity of the rotational inertia $\rho_4$. -/
  hρ₄ : 0 < ρ₄
  /-- Positivity of the shear damping coefficient $\gamma_1$. -/
  hγ₁ : 0 < γ₁
  /-- Positivity of the rotational damping coefficient $\gamma_2$. -/
  hγ₂ : 0 < γ₂
  /-- Positivity of the shear damping coefficient $\gamma_3$. -/
  hγ₃ : 0 < γ₃
  /-- Positivity of the rotational damping coefficient $\gamma_4$. -/
  hγ₄ : 0 < γ₄

namespace NanotubeCoefficients

/-- Unit-coefficient DWCNT physical parameter tuple on $(0, 1)$. -/
def unit : NanotubeCoefficients where
  l := 1
  m := 1
  b₁ := 1
  b₂ := 1
  κ₁ := 1
  κ₂ := 1
  ρ₁ := 1
  ρ₂ := 1
  ρ₃ := 1
  ρ₄ := 1
  γ₁ := 1
  γ₂ := 1
  γ₃ := 1
  γ₄ := 1
  hl := by norm_num
  hm := by norm_num
  hb₁ := by norm_num
  hb₂ := by norm_num
  hκ₁ := by norm_num
  hκ₂ := by norm_num
  hρ₁ := by norm_num
  hρ₂ := by norm_num
  hρ₃ := by norm_num
  hρ₄ := by norm_num
  hγ₁ := by norm_num
  hγ₂ := by norm_num
  hγ₃ := by norm_num
  hγ₄ := by norm_num

/-- Non-degenerate asymmetric DWCNT physical parameter tuple with pairwise distinct coefficients on
$(0, \pi)$. -/
def physical : NanotubeCoefficients where
  l := Real.pi
  m := 2
  b₁ := 3
  b₂ := 5
  κ₁ := 7
  κ₂ := 11
  ρ₁ := 13
  ρ₂ := 17
  ρ₃ := 19
  ρ₄ := 23
  γ₁ := 29
  γ₂ := 31
  γ₃ := 37
  γ₄ := 41
  hl := Real.pi_pos
  hm := by norm_num
  hb₁ := by norm_num
  hb₂ := by norm_num
  hκ₁ := by norm_num
  hκ₂ := by norm_num
  hρ₁ := by norm_num
  hρ₂ := by norm_num
  hρ₃ := by norm_num
  hρ₄ := by norm_num
  hγ₁ := by norm_num
  hγ₂ := by norm_num
  hγ₃ := by norm_num
  hγ₄ := by norm_num

end NanotubeCoefficients

/-! ### 1D Dirichlet and Zero-Mean Neumann Operators on `(0, p.l)` -/

/-- The self-adjoint Dirichlet Laplacian $A = -\partial_{xx}$ on $L^2(0, l; \mathbb{C})$ with
domain $H^2(0, l) \cap H_0^1(0, l)$. -/
abbrev dirichletOp (p : NanotubeCoefficients) : intervalL2 0 p.l →ₗ.[ℂ] intervalL2 0 p.l :=
  dirichletLaplacian1D 0 p.l p.hl

/-- The self-adjoint zero-mean Neumann Laplacian $A_* = -\partial_{xx}$ on
$L^2_*(0, l; \mathbb{C})$ with domain $\{v \in H^2(0, l) \cap L^2_*(0, l) : v'(0) = v'(l) = 0\}$. -/
abbrev neumannOp (p : NanotubeCoefficients) :
    intervalZeroMeanL2 0 p.l p.hl →ₗ.[ℂ] intervalZeroMeanL2 0 p.l p.hl :=
  neumannZeroMeanLaplacian1D 0 p.l p.hl

/-- Real fractional power $A^\sigma$ ($\sigma \in \mathbb{R}$) of the Dirichlet Laplacian on
$(0, l)$. -/
abbrev dirichletRpow (p : NanotubeCoefficients) (σ : ℝ) :
    intervalL2 0 p.l →ₗ.[ℂ] intervalL2 0 p.l :=
  (dirichletOp p).rpow (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
    (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) σ

/-- Real fractional power $A_*^\sigma$ ($\sigma \in \mathbb{R}$) of the zero-mean Neumann
Laplacian on $(0, l)$. -/
abbrev neumannRpow (p : NanotubeCoefficients) (σ : ℝ) :
    intervalZeroMeanL2 0 p.l p.hl →ₗ.[ℂ] intervalZeroMeanL2 0 p.l p.hl :=
  (neumannOp p).rpow (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) σ

/-- First-order spatial derivative $\partial_x : \mathrm{dom}(A^{1/2}) \to L^2_*(0, l; \mathbb{C})$
on the Dirichlet half-power domain. -/
abbrev dirichletDeriv (p : NanotubeCoefficients) :
    (dirichletRpow p (1 / 2)).domain →ₗ[ℂ] intervalZeroMeanL2 0 p.l p.hl :=
  dirichletDeriv1D 0 p.l p.hl

/-- First-order spatial derivative $\partial_x : \mathrm{dom}(A_*^{1/2}) \to L^2(0, l; \mathbb{C})$
on the zero-mean Neumann half-power domain. -/
abbrev neumannDeriv (p : NanotubeCoefficients) :
    (neumannRpow p (1 / 2)).domain →ₗ[ℂ] intervalL2 0 p.l :=
  neumannZeroMeanDeriv1D 0 p.l p.hl

/-- Orthonormal sine eigenbasis $\{e_n\}_{n \in \mathbb{N}}$ of $L^2(0, l; \mathbb{C})$ associated
with $A$. -/
abbrev dirichletEigenbasis (p : NanotubeCoefficients) : HilbertBasis ℕ ℂ (intervalL2 0 p.l) :=
  intervalSineBasis 0 p.l p.hl

/-- Orthonormal cosine eigenbasis $\{e_n^*\}_{n \in \mathbb{N}}$ of $L^2_*(0, l; \mathbb{C})$
associated with $A_*$. -/
abbrev neumannEigenbasis (p : NanotubeCoefficients) :
    HilbertBasis ℕ ℂ (intervalZeroMeanL2 0 p.l p.hl) :=
  intervalCosineZeroMeanBasis 0 p.l p.hl

/-- Positivity of the fundamental Poincaré spectral gap $(\pi / l)^2 > 0$ on $(0, l)$. -/
lemma spectralGap_pos (p : NanotubeCoefficients) : 0 < (Real.pi / (p.l - 0)) ^ 2 := by
  have h : 0 < p.l - 0 := sub_pos.mpr p.hl
  positivity

/-- Fractional Parseval norm identity $\|A^{\sigma + 1/2} u\| = \|A_*^\sigma \partial_x u\|$ for
$u \in \mathrm{dom}(A^{1/2}) \cap \mathrm{dom}(A^{\sigma + 1/2})$ on $(0, l)$. -/
theorem norm_dirichletRpow_add_half_eq (p : NanotubeCoefficients) (σ : ℝ)
    (u : (dirichletRpow p (1 / 2)).domain)
    (hu : (u : intervalL2 0 p.l) ∈ (dirichletRpow p (σ + 1 / 2)).domain) :
    ‖dirichletRpow p (σ + 1 / 2) ⟨(u : intervalL2 0 p.l), hu⟩‖ =
      ‖neumannRpow p σ
        ⟨dirichletDeriv p u, (dirichletDeriv1D_mem_rpow_domain_iff 0 p.l p.hl σ u).mpr hu⟩‖ :=
  (norm_rpow_dirichletDeriv1D 0 p.l p.hl σ u hu).symm

/-- Fractional Parseval norm identity $\|A_*^{\sigma + 1/2} v\| = \|A^\sigma \partial_x v\|$ for
$v \in \mathrm{dom}(A_*^{1/2}) \cap \mathrm{dom}(A_*^{\sigma + 1/2})$ on $(0, l)$. -/
theorem norm_neumannRpow_add_half_eq (p : NanotubeCoefficients) (σ : ℝ)
    (v : (neumannRpow p (1 / 2)).domain)
    (hv : (v : intervalZeroMeanL2 0 p.l p.hl) ∈ (neumannRpow p (σ + 1 / 2)).domain) :
    ‖neumannRpow p (σ + 1 / 2) ⟨(v : intervalZeroMeanL2 0 p.l p.hl), hv⟩‖ =
      ‖dirichletRpow p σ ⟨neumannDeriv p v,
        (neumannZeroMeanDeriv1D_mem_rpow_domain_iff 0 p.l p.hl σ v).mpr hv⟩‖ :=
  (norm_rpow_neumannZeroMeanDeriv1D 0 p.l p.hl σ v hv).symm

/-- Fractional spatial integration-by-parts identity
$\langle A_*^\sigma v, \partial_x u \rangle = -\langle \partial_x v, A^\sigma u \rangle$ for
$u \in \mathrm{dom}(A^{\max(\sigma, 1/2)})$ and $v \in \mathrm{dom}(A_*^{\max(\sigma, 1/2)})$. -/
theorem inner_neumannRpow_dirichletDeriv_eq_neg (p : NanotubeCoefficients) (σ : ℝ)
    (u : (dirichletRpow p (max σ (1 / 2))).domain)
    (v : (neumannRpow p (max σ (1 / 2))).domain) :
    ⟪neumannRpow p σ
        ⟨(v : intervalZeroMeanL2 0 p.l p.hl),
          LinearPMap.rpow_domain_le_of_le_of_spectralGap
            (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
            (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
            (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) (le_max_left σ (1 / 2)) v.2⟩,
      dirichletDeriv p
        ⟨(u : intervalL2 0 p.l),
          LinearPMap.rpow_domain_le_of_le_of_spectralGap
            (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
            (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
            (spectralGap_dirichletLaplacian1D 0 p.l p.hl) (le_max_right σ (1 / 2)) u.2⟩⟫_ℂ =
      -⟪neumannDeriv p
          ⟨(v : intervalZeroMeanL2 0 p.l p.hl),
            LinearPMap.rpow_domain_le_of_le_of_spectralGap
              (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
              (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
              (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) (le_max_right σ (1 / 2)) v.2⟩,
        dirichletRpow p σ
          ⟨(u : intervalL2 0 p.l),
            LinearPMap.rpow_domain_le_of_le_of_spectralGap
              (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
              (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
              (spectralGap_dirichletLaplacian1D 0 p.l p.hl) (le_max_left σ (1 / 2)) u.2⟩⟫_ℂ := by
  exact inner_rpow_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D 0 p.l p.hl σ
    ⟨(u : intervalL2 0 p.l),
      LinearPMap.rpow_domain_le_of_le_of_spectralGap
        (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
        (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
        (spectralGap_dirichletLaplacian1D 0 p.l p.hl) (le_max_right σ (1 / 2)) u.2⟩
    (LinearPMap.rpow_domain_le_of_le_of_spectralGap
      (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
      (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
      (spectralGap_dirichletLaplacian1D 0 p.l p.hl) (le_max_left σ (1 / 2)) u.2)
    ⟨(v : intervalZeroMeanL2 0 p.l p.hl),
      LinearPMap.rpow_domain_le_of_le_of_spectralGap
        (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
        (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
        (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) (le_max_right σ (1 / 2)) v.2⟩
    (LinearPMap.rpow_domain_le_of_le_of_spectralGap
      (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
      (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
      (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) (le_max_left σ (1 / 2)) v.2)

/-! ### Auxiliary Semigroup and Fractional Interpolation Facts -/

/-- **Hille–Yosida theorem for complex contraction semigroups**: an unbounded $\mathbb{C}$-linear
operator $B$ on a complex Banach space $X$ generates a complex-linear $C_0$-semigroup of
contractions if and only if $B$ is closed with dense domain, $(0, \infty) \subseteq \rho(B)$, and
$\|(\lambda I - B)^{-1}\| \le \lambda^{-1}$ for every $\lambda > 0$. -/
theorem hille_yosida_contraction_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (B : X →ₗ.[ℂ] X) :
    (∃ (S : ContractionSemigroup X) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
        S.toStronglyContinuousSemigroup.complexGenerator hS = B) ↔
      (B.IsClosed ∧ Dense (B.domain : Set X)) ∧
        (∀ lam : ℝ, 0 < lam → (lam : ℂ) ∈ B.resolventSet) ∧
        ∀ lam : ℝ, 0 < lam → ‖B.resolvent (lam : ℂ)‖ ≤ lam⁻¹ := by
  rw [LinearPMap.exists_contractionSemigroup_complex_hilleYosida_iff]
  refine ⟨fun ⟨hd, hr, hn⟩ ↦ ⟨⟨?_, hd⟩, hr, hn⟩, fun ⟨⟨_, hd⟩, hr, hn⟩ ↦ ⟨hd, hr, hn⟩⟩
  exact LinearPMap.isClosed_of_mem_resolventSet (hr 1 one_pos)

/-- **Lions' fractional-power interpolation inequality** for the 1D Dirichlet Laplacian $A$ on
$(0, l)$ across arbitrary real exponents $\alpha < \beta < \gamma$ (with sharp constant $L = 1$). -/
theorem lions_interpolation_dirichlet (p : NanotubeCoefficients) {α β γ : ℝ}
    (hαβ : α < β) (hβγ : β < γ) (u : (dirichletRpow p γ).domain) :
    ‖dirichletRpow p β
        ⟨(u : intervalL2 0 p.l),
          LinearPMap.rpow_domain_le_of_le_of_spectralGap
            (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
            (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
            (spectralGap_dirichletLaplacian1D 0 p.l p.hl) hβγ.le u.2⟩‖ ≤
      ‖dirichletRpow p α
          ⟨(u : intervalL2 0 p.l),
            LinearPMap.rpow_domain_le_of_le_of_spectralGap
              (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
              (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
              (spectralGap_dirichletLaplacian1D 0 p.l p.hl) (hαβ.le.trans hβγ.le) u.2⟩‖ ^
          ((γ - β) / (γ - α)) *
        ‖dirichletRpow p γ u‖ ^ ((β - α) / (γ - α)) :=
  LinearPMap.norm_rpow_interp_le_of_spectralGap
    (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
    (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
    (spectralGap_dirichletLaplacian1D 0 p.l p.hl) hαβ hβγ u

/-- **Lions' fractional-power interpolation inequality** for the 1D zero-mean Neumann Laplacian
$A_*$ on $(0, l)$ across arbitrary real exponents $\alpha < \beta < \gamma$ (with sharp constant
$L = 1$). -/
theorem lions_interpolation_neumann (p : NanotubeCoefficients) {α β γ : ℝ}
    (hαβ : α < β) (hβγ : β < γ) (v : (neumannRpow p γ).domain) :
    ‖neumannRpow p β
        ⟨(v : intervalZeroMeanL2 0 p.l p.hl),
          LinearPMap.rpow_domain_le_of_le_of_spectralGap
            (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
            (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
            (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) hβγ.le v.2⟩‖ ≤
      ‖neumannRpow p α
          ⟨(v : intervalZeroMeanL2 0 p.l p.hl),
            LinearPMap.rpow_domain_le_of_le_of_spectralGap
              (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
              (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
              (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) (hαβ.le.trans hβγ.le) v.2⟩‖ ^
          ((γ - β) / (γ - α)) *
        ‖neumannRpow p γ v‖ ^ ((β - α) / (γ - α)) :=
  LinearPMap.norm_rpow_interp_le_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
    (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) hαβ hβγ v

/-- **Liu–Zheng dissipative generation theorem**: a densely defined $\mathbb{C}$-linear operator
$B$ on a complex Hilbert space $H$ satisfying $\mathrm{Re}\,\langle B x, x \rangle \le 0$ on its
domain and $0 \in \rho(B)$ generates a complex-linear $C_0$-semigroup of contractions on $H$. -/
theorem liu_zheng_contraction_generation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →ₗ.[ℂ] H} (hdense : Dense (B.domain : Set H))
    (hdiss : ∀ x : B.domain, (⟪B x, (x : H)⟫_ℂ).re ≤ 0) (h0 : (0 : ℂ) ∈ B.resolventSet) :
    ∃ (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
      S.toStronglyContinuousSemigroup.complexGenerator hS = B :=
  LinearPMap.exists_contractionSemigroup_of_re_inner_nonpos_zero_mem_resolventSet hdense hdiss h0

/-! ### Phase-Space Vector Carrier `[D(A^{1/2}) × L²(0, l) × D(A_*^{1/2}) × L²_*(0, l)]²` -/

/-- Phase-space vector $U = (u, \tilde{u}, v, \tilde{v}, y, \tilde{y}, z, \tilde{z}) \in
[\mathrm{dom}(A^{1/2}) \times L^2(0, l) \times \mathrm{dom}(A_*^{1/2}) \times L^2_*(0, l)]^2$ for
the coupled DWCNT Timoshenko beam system. -/
@[ext]
structure EnergyPhaseSpace (p : NanotubeCoefficients) where
  /-- Transverse displacement $u \in \mathrm{dom}(A^{1/2})$ of the first tube. -/
  u : (dirichletRpow p (1 / 2)).domain
  /-- Transverse velocity $\tilde{u} \in L^2(0, l)$ of the first tube. -/
  uDot : intervalL2 0 p.l
  /-- Cross-sectional rotation $v \in \mathrm{dom}(A_*^{1/2})$ of the first tube. -/
  v : (neumannRpow p (1 / 2)).domain
  /-- Angular velocity $\tilde{v} \in L^2_*(0, l)$ of the first tube. -/
  vDot : intervalZeroMeanL2 0 p.l p.hl
  /-- Transverse displacement $y \in \mathrm{dom}(A^{1/2})$ of the second tube. -/
  y : (dirichletRpow p (1 / 2)).domain
  /-- Transverse velocity $\tilde{y} \in L^2(0, l)$ of the second tube. -/
  yDot : intervalL2 0 p.l
  /-- Cross-sectional rotation $z \in \mathrm{dom}(A_*^{1/2})$ of the second tube. -/
  z : (neumannRpow p (1 / 2)).domain
  /-- Angular velocity $\tilde{z} \in L^2_*(0, l)$ of the second tube. -/
  zDot : intervalZeroMeanL2 0 p.l p.hl

section VectorSpaceInstances

variable {p : NanotubeCoefficients}

/-- Zero state vector in `EnergyPhaseSpace p`. -/
instance instZeroEnergyPhaseSpace : Zero (EnergyPhaseSpace p) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Pointwise addition on `EnergyPhaseSpace p`. -/
instance instAddEnergyPhaseSpace : Add (EnergyPhaseSpace p) :=
  ⟨fun U V ↦ ⟨U.u + V.u, U.uDot + V.uDot, U.v + V.v, U.vDot + V.vDot,
    U.y + V.y, U.yDot + V.yDot, U.z + V.z, U.zDot + V.zDot⟩⟩

/-- Pointwise negation on `EnergyPhaseSpace p`. -/
instance instNegEnergyPhaseSpace : Neg (EnergyPhaseSpace p) :=
  ⟨fun U ↦ ⟨-U.u, -U.uDot, -U.v, -U.vDot, -U.y, -U.yDot, -U.z, -U.zDot⟩⟩

/-- Pointwise subtraction on `EnergyPhaseSpace p`. -/
instance instSubEnergyPhaseSpace : Sub (EnergyPhaseSpace p) :=
  ⟨fun U V ↦ ⟨U.u - V.u, U.uDot - V.uDot, U.v - V.v, U.vDot - V.vDot,
    U.y - V.y, U.yDot - V.yDot, U.z - V.z, U.zDot - V.zDot⟩⟩

/-- Complex scalar multiplication on `EnergyPhaseSpace p`. -/
instance instSMulComplexEnergyPhaseSpace : SMul ℂ (EnergyPhaseSpace p) :=
  ⟨fun c U ↦ ⟨c • U.u, c • U.uDot, c • U.v, c • U.vDot,
    c • U.y, c • U.yDot, c • U.z, c • U.zDot⟩⟩

@[simp, grind =] lemma zero_u : (0 : EnergyPhaseSpace p).u = 0 := by rfl
@[simp, grind =] lemma zero_uDot : (0 : EnergyPhaseSpace p).uDot = 0 := by rfl
@[simp, grind =] lemma zero_v : (0 : EnergyPhaseSpace p).v = 0 := by rfl
@[simp, grind =] lemma zero_vDot : (0 : EnergyPhaseSpace p).vDot = 0 := by rfl
@[simp, grind =] lemma zero_y : (0 : EnergyPhaseSpace p).y = 0 := by rfl
@[simp, grind =] lemma zero_yDot : (0 : EnergyPhaseSpace p).yDot = 0 := by rfl
@[simp, grind =] lemma zero_z : (0 : EnergyPhaseSpace p).z = 0 := by rfl
@[simp, grind =] lemma zero_zDot : (0 : EnergyPhaseSpace p).zDot = 0 := by rfl

@[simp, grind =] lemma add_u (U V : EnergyPhaseSpace p) : (U + V).u = U.u + V.u := by rfl
@[simp, grind =] lemma add_uDot (U V : EnergyPhaseSpace p) :
    (U + V).uDot = U.uDot + V.uDot := by rfl
@[simp, grind =] lemma add_v (U V : EnergyPhaseSpace p) : (U + V).v = U.v + V.v := by rfl
@[simp, grind =] lemma add_vDot (U V : EnergyPhaseSpace p) :
    (U + V).vDot = U.vDot + V.vDot := by rfl
@[simp, grind =] lemma add_y (U V : EnergyPhaseSpace p) : (U + V).y = U.y + V.y := by rfl
@[simp, grind =] lemma add_yDot (U V : EnergyPhaseSpace p) :
    (U + V).yDot = U.yDot + V.yDot := by rfl
@[simp, grind =] lemma add_z (U V : EnergyPhaseSpace p) : (U + V).z = U.z + V.z := by rfl
@[simp, grind =] lemma add_zDot (U V : EnergyPhaseSpace p) :
    (U + V).zDot = U.zDot + V.zDot := by rfl

@[simp, grind =] lemma neg_u (U : EnergyPhaseSpace p) : (-U).u = -U.u := by rfl
@[simp, grind =] lemma neg_uDot (U : EnergyPhaseSpace p) : (-U).uDot = -U.uDot := by rfl
@[simp, grind =] lemma neg_v (U : EnergyPhaseSpace p) : (-U).v = -U.v := by rfl
@[simp, grind =] lemma neg_vDot (U : EnergyPhaseSpace p) : (-U).vDot = -U.vDot := by rfl
@[simp, grind =] lemma neg_y (U : EnergyPhaseSpace p) : (-U).y = -U.y := by rfl
@[simp, grind =] lemma neg_yDot (U : EnergyPhaseSpace p) : (-U).yDot = -U.yDot := by rfl
@[simp, grind =] lemma neg_z (U : EnergyPhaseSpace p) : (-U).z = -U.z := by rfl
@[simp, grind =] lemma neg_zDot (U : EnergyPhaseSpace p) : (-U).zDot = -U.zDot := by rfl

@[simp, grind =] lemma sub_u (U V : EnergyPhaseSpace p) : (U - V).u = U.u - V.u := by rfl
@[simp, grind =] lemma sub_uDot (U V : EnergyPhaseSpace p) :
    (U - V).uDot = U.uDot - V.uDot := by rfl
@[simp, grind =] lemma sub_v (U V : EnergyPhaseSpace p) : (U - V).v = U.v - V.v := by rfl
@[simp, grind =] lemma sub_vDot (U V : EnergyPhaseSpace p) :
    (U - V).vDot = U.vDot - V.vDot := by rfl
@[simp, grind =] lemma sub_y (U V : EnergyPhaseSpace p) : (U - V).y = U.y - V.y := by rfl
@[simp, grind =] lemma sub_yDot (U V : EnergyPhaseSpace p) :
    (U - V).yDot = U.yDot - V.yDot := by rfl
@[simp, grind =] lemma sub_z (U V : EnergyPhaseSpace p) : (U - V).z = U.z - V.z := by rfl
@[simp, grind =] lemma sub_zDot (U V : EnergyPhaseSpace p) :
    (U - V).zDot = U.zDot - V.zDot := by rfl

@[simp, grind =] lemma smul_u (c : ℂ) (U : EnergyPhaseSpace p) : (c • U).u = c • U.u := by rfl
@[simp, grind =] lemma smul_uDot (c : ℂ) (U : EnergyPhaseSpace p) :
    (c • U).uDot = c • U.uDot := by rfl
@[simp, grind =] lemma smul_v (c : ℂ) (U : EnergyPhaseSpace p) : (c • U).v = c • U.v := by rfl
@[simp, grind =] lemma smul_vDot (c : ℂ) (U : EnergyPhaseSpace p) :
    (c • U).vDot = c • U.vDot := by rfl
@[simp, grind =] lemma smul_y (c : ℂ) (U : EnergyPhaseSpace p) : (c • U).y = c • U.y := by rfl
@[simp, grind =] lemma smul_yDot (c : ℂ) (U : EnergyPhaseSpace p) :
    (c • U).yDot = c • U.yDot := by rfl
@[simp, grind =] lemma smul_z (c : ℂ) (U : EnergyPhaseSpace p) : (c • U).z = c • U.z := by rfl
@[simp, grind =] lemma smul_zDot (c : ℂ) (U : EnergyPhaseSpace p) :
    (c • U).zDot = c • U.zDot := by rfl

/-- Additive commutative group structure on `EnergyPhaseSpace p`. -/
instance instAddCommGroupEnergyPhaseSpace : AddCommGroup (EnergyPhaseSpace p) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Complex vector-space module structure on `EnergyPhaseSpace p`. -/
instance instModuleComplexEnergyPhaseSpace : Module ℂ (EnergyPhaseSpace p) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

end VectorSpaceInstances

/-- Shear strain $u_x - v \in L^2_*(0, l; \mathbb{C})$ of the first Timoshenko beam. -/
def uxMinusV (p : NanotubeCoefficients) :
    EnergyPhaseSpace p →ₗ[ℂ] intervalZeroMeanL2 0 p.l p.hl where
  toFun U := dirichletDeriv p U.u - (U.v : intervalZeroMeanL2 0 p.l p.hl)
  map_add' U V := by simp [map_add]; abel
  map_smul' c U := by simp [map_smul, smul_sub]

/-- Shear strain $y_x - z \in L^2_*(0, l; \mathbb{C})$ of the second Timoshenko beam. -/
def yxMinusZ (p : NanotubeCoefficients) :
    EnergyPhaseSpace p →ₗ[ℂ] intervalZeroMeanL2 0 p.l p.hl where
  toFun U := dirichletDeriv p U.y - (U.z : intervalZeroMeanL2 0 p.l p.hl)
  map_add' U V := by simp [map_add]; abel
  map_smul' c U := by simp [map_smul, smul_sub]

/-- Interlayer relative displacement $y - u \in L^2(0, l; \mathbb{C})$. -/
def yMinusU (p : NanotubeCoefficients) : EnergyPhaseSpace p →ₗ[ℂ] intervalL2 0 p.l where
  toFun U := (U.y : intervalL2 0 p.l) - (U.u : intervalL2 0 p.l)
  map_add' U V := by simp; abel
  map_smul' c U := by simp [smul_sub]

@[simp, grind =]
theorem uxMinusV_apply (p : NanotubeCoefficients) (U : EnergyPhaseSpace p) :
    uxMinusV p U = dirichletDeriv p U.u - (U.v : intervalZeroMeanL2 0 p.l p.hl) := by rfl

theorem uxMinusV_def (p : NanotubeCoefficients) :
    (uxMinusV p : EnergyPhaseSpace p → intervalZeroMeanL2 0 p.l p.hl) =
      fun U ↦ dirichletDeriv p U.u - (U.v : intervalZeroMeanL2 0 p.l p.hl) := by rfl

@[simp, grind =]
theorem yxMinusZ_apply (p : NanotubeCoefficients) (U : EnergyPhaseSpace p) :
    yxMinusZ p U = dirichletDeriv p U.y - (U.z : intervalZeroMeanL2 0 p.l p.hl) := by rfl

theorem yxMinusZ_def (p : NanotubeCoefficients) :
    (yxMinusZ p : EnergyPhaseSpace p → intervalZeroMeanL2 0 p.l p.hl) =
      fun U ↦ dirichletDeriv p U.y - (U.z : intervalZeroMeanL2 0 p.l p.hl) := by rfl

@[simp, grind =]
theorem yMinusU_apply (p : NanotubeCoefficients) (U : EnergyPhaseSpace p) :
    yMinusU p U = (U.y : intervalL2 0 p.l) - (U.u : intervalL2 0 p.l) := by rfl

theorem yMinusU_def (p : NanotubeCoefficients) :
    (yMinusU p : EnergyPhaseSpace p → intervalL2 0 p.l) =
      fun U ↦ (U.y : intervalL2 0 p.l) - (U.u : intervalL2 0 p.l) := by rfl

end Papers.arxiv_2510_09865
