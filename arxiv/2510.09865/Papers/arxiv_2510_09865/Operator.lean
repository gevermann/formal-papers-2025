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

public import Papers.arxiv_2510_09865.PhaseSpace

/-!
# The DWCNT Evolution Operator, Domain API, Density, and Dissipativity

Constructs the unbounded complex-linear evolution operator $\mathbb{B}$ of the coupled
Double-Wall Carbon Nanotube (DWCNT) Timoshenko system on `EnergyPhaseSpace p` under standard Lean
axioms, proves its domain characterization, smooth-state inclusion, variational inner-product
identities, density of $\mathrm{dom}(\mathbb{B})$ in $\mathcal{H}$, and exact dissipativity
for $\alpha, \beta \in [0, 1]$.

## Main declarations

* Fractional domain monotonicity: `dirichletRpow_domain_le`, `neumannRpow_domain_le`,
  `norm_dirichletRpow_le_of_le`, `norm_neumannRpow_le_of_le`, `mem_dirichletOp_iff_rpow_one`,
  `mem_neumannOp_iff_rpow_one`.
* Domain and operator: `IsInDwcntDomain`, `isInDwcntDomain_iff`, `dwcntOperatorDomain`,
  `dwcntOperator`, `mem_dwcntOperator_domain_iff`, `mem_dwcntOperator_domain_iff_of_mem_Icc`,
  `mem_dwcntOperator_domain_of_smooth`, `dwcntOperator_apply_{u,uDot,v,vDot,y,yDot,z,zDot}`.
* Variational pairings, density, and dissipativity: `inner_neumannDeriv_right`,
  `inner_dirichletOp_right`, `inner_neumannOp_right`, `inner_neumannHalf_rpow_sub_one`,
  `inner_dwcntOperator_{uDot,vDot,yDot,zDot}_right`, `dense_dwcntOperator_domain`,
  `re_inner_dwcntOperator`, `re_inner_dwcntOperator_nonpos`, `isDissipative_dwcntOperator`.

## Source correspondence

* `NanoarXiv10102025.tex` (`arXiv:2510.09865v1`), Section 3:
  `\label{Eq1.1}`–`\label{Eq1.9}`, `\label{Eq1.13}`–`\label{Eq1.16}`, `\label{disi}`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_09865

open Filter IntervalLaplacian Set TauCeti.Semigroups Topology
open scoped BigOperators InnerProductSpace LinearPMap Real

/-! ### 1. Fractional Domain Monotonicity and Operator Domain Equivalents -/

private lemma dom_add_eq {E : Type*} [AddCommGroup E] [Module ℂ E] {S : Submodule ℂ E}
    {z x y : E} (hz : z ∈ S) (hx : x ∈ S) (hy : y ∈ S) (h : z = x + y) :
    (⟨z, hz⟩ : S) = ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext h
private lemma dom_smul_eq {E : Type*} [AddCommGroup E] [Module ℂ E] {S : Submodule ℂ E}
    (c : ℂ) {z x : E} (hz : z ∈ S) (hx : x ∈ S) (h : z = c • x) :
    (⟨z, hz⟩ : S) = c • ⟨x, hx⟩ := Subtype.ext h

/-- Domain monotonicity $\mathrm{dom}(A^r) \le \mathrm{dom}(A^q)$ ($q \le r$) for $A$. -/
theorem dirichletRpow_domain_le (p : NanotubeCoefficients) {q r : ℝ} (hqr : q ≤ r) :
    (dirichletRpow p r).domain ≤ (dirichletRpow p q).domain :=
  LinearPMap.rpow_domain_le_of_le_of_spectralGap (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
    (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
    (spectralGap_dirichletLaplacian1D 0 p.l p.hl) hqr

/-- Domain monotonicity $\mathrm{dom}(A_*^r) \le \mathrm{dom}(A_*^q)$ ($q \le r$) for $A_*$. -/
theorem neumannRpow_domain_le (p : NanotubeCoefficients) {q r : ℝ} (hqr : q ≤ r) :
    (neumannRpow p r).domain ≤ (neumannRpow p q).domain :=
  LinearPMap.rpow_domain_le_of_le_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
    (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) hqr

/-- Spectral Poincaré inequality $\|A^q u\| \le (\pi / l)^{2(q - r)} \|A^r u\|$ ($q \le r$). -/
theorem norm_dirichletRpow_le_of_le (p : NanotubeCoefficients) {q r : ℝ} (hqr : q ≤ r)
    (u : (dirichletRpow p r).domain) :
    ‖dirichletRpow p q ⟨(u : intervalL2 0 p.l), dirichletRpow_domain_le p hqr u.2⟩‖ ≤
      ((Real.pi / (p.l - 0)) ^ 2) ^ (q - r) * ‖dirichletRpow p r u‖ :=
  LinearPMap.norm_rpow_le_mul_norm_rpow_of_spectralGap
    (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
    (isNonnegative_dirichletLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
    (spectralGap_dirichletLaplacian1D 0 p.l p.hl) hqr u

/-- Spectral Poincaré inequality $\|A_*^q v\| \le (\pi / l)^{2(q - r)} \|A_*^r v\|$
($q \le r$). -/
theorem norm_neumannRpow_le_of_le (p : NanotubeCoefficients) {q r : ℝ} (hqr : q ≤ r)
    (v : (neumannRpow p r).domain) :
    ‖neumannRpow p q ⟨(v : intervalZeroMeanL2 0 p.l p.hl), neumannRpow_domain_le p hqr v.2⟩‖ ≤
      ((Real.pi / (p.l - 0)) ^ 2) ^ (q - r) * ‖neumannRpow p r v‖ :=
  LinearPMap.norm_rpow_le_mul_norm_rpow_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
    (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) hqr v

/-- Equivalence between membership in $\mathrm{dom}(A)$ and $\mathrm{dom}(A^1)$. -/
theorem mem_dirichletOp_iff_rpow_one (p : NanotubeCoefficients) (u : intervalL2 0 p.l) :
    u ∈ (dirichletOp p).domain ↔ u ∈ (dirichletRpow p 1).domain :=
  Iff.symm ((LinearPMap.ext_iff.mp (LinearPMap.rpow_one
    (isSelfAdjoint_dirichletLaplacian1D 0 p.l p.hl)
    (isNonnegative_dirichletLaplacian1D 0 p.l p.hl))).1 ▸ Iff.rfl)

/-- Equivalence between membership in $\mathrm{dom}(A_*)$ and $\mathrm{dom}(A_*^1)$. -/
theorem mem_neumannOp_iff_rpow_one (p : NanotubeCoefficients)
    (v : intervalZeroMeanL2 0 p.l p.hl) :
    v ∈ (neumannOp p).domain ↔ v ∈ (neumannRpow p 1).domain :=
  Iff.symm ((LinearPMap.ext_iff.mp (LinearPMap.rpow_one
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl))).1 ▸ Iff.rfl)

private lemma neumannRpow_one_eq (p : NanotubeCoefficients) (v : (neumannOp p).domain) :
    neumannRpow p 1 ⟨(v : _), (mem_neumannOp_iff_rpow_one p _).mp v.2⟩ = neumannOp p v :=
  (LinearPMap.ext_iff.mp (LinearPMap.rpow_one
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl))).2
    (hf := (mem_neumannOp_iff_rpow_one p _).mp v.2) (hg := v.2)
private lemma neumannRpow_congr_exp {p : NanotubeCoefficients} {s t : ℝ} (hst : s = t)
    (v : (neumannRpow p s).domain) :
    neumannRpow p t ⟨v.1, hst ▸ v.2⟩ = neumannRpow p s v := by subst hst; rfl

/-! ### 2. Domain Predicate, Submodule, and DWCNT Evolution Operator -/

/-- Domain membership predicate for the DWCNT evolution operator $\mathbb{B}$ on
`EnergyPhaseSpace p` for arbitrary real damping exponents $\alpha, \beta \in \mathbb{R}$. -/
def IsInDwcntDomain (p : NanotubeCoefficients) (α β : ℝ) (U : EnergyPhaseSpace p) : Prop :=
  U.uDot ∈ (dirichletRpow p (1 / 2)).domain ∧ U.vDot ∈ (neumannRpow p (1 / 2)).domain ∧
  ∃ hvα : U.vDot ∈ (neumannRpow p (α - 1)).domain,
    U.yDot ∈ (dirichletRpow p (1 / 2)).domain ∧ U.zDot ∈ (neumannRpow p (1 / 2)).domain ∧
    ∃ hzβ : U.zDot ∈ (neumannRpow p (β - 1)).domain,
      (p.κ₁ : ℂ) • (U.u : intervalL2 0 p.l) + (p.γ₁ : ℂ) • U.uDot ∈ (dirichletOp p).domain ∧
      (p.κ₂ : ℂ) • (U.y : intervalL2 0 p.l) + (p.γ₃ : ℂ) • U.yDot ∈ (dirichletOp p).domain ∧
      (p.b₁ : ℂ) • (U.v : intervalZeroMeanL2 0 p.l p.hl) +
        (p.γ₂ : ℂ) • neumannRpow p (α - 1) ⟨U.vDot, hvα⟩ ∈ (neumannOp p).domain ∧
      (p.b₂ : ℂ) • (U.z : intervalZeroMeanL2 0 p.l p.hl) +
        (p.γ₄ : ℂ) • neumannRpow p (β - 1) ⟨U.zDot, hzβ⟩ ∈ (neumannOp p).domain

@[simp, grind =]
theorem isInDwcntDomain_iff (p : NanotubeCoefficients) (α β : ℝ) (U : EnergyPhaseSpace p) :
    IsInDwcntDomain p α β U ↔
      U.uDot ∈ (dirichletRpow p (1 / 2)).domain ∧ U.vDot ∈ (neumannRpow p (1 / 2)).domain ∧
      ∃ hvα : U.vDot ∈ (neumannRpow p (α - 1)).domain,
        U.yDot ∈ (dirichletRpow p (1 / 2)).domain ∧ U.zDot ∈ (neumannRpow p (1 / 2)).domain ∧
        ∃ hzβ : U.zDot ∈ (neumannRpow p (β - 1)).domain,
          (p.κ₁ : ℂ) • (U.u : intervalL2 0 p.l) + (p.γ₁ : ℂ) • U.uDot ∈ (dirichletOp p).domain ∧
          (p.κ₂ : ℂ) • (U.y : intervalL2 0 p.l) + (p.γ₃ : ℂ) • U.yDot ∈ (dirichletOp p).domain ∧
          (p.b₁ : ℂ) • (U.v : intervalZeroMeanL2 0 p.l p.hl) +
            (p.γ₂ : ℂ) • neumannRpow p (α - 1) ⟨U.vDot, hvα⟩ ∈ (neumannOp p).domain ∧
          (p.b₂ : ℂ) • (U.z : intervalZeroMeanL2 0 p.l p.hl) +
            (p.γ₄ : ℂ) • neumannRpow p (β - 1) ⟨U.zDot, hzβ⟩ ∈ (neumannOp p).domain := by rfl

private lemma dirichletComb_zero {p : NanotubeCoefficients} (κ γ : ℂ)
    {u d : intervalL2 0 p.l} (hu : u = 0) (hd : d = 0) :
    κ • u + γ • d ∈ (dirichletOp p).domain := by
  subst hu hd; simp only [smul_zero, add_zero]; exact Submodule.zero_mem _
private lemma dirichletComb_add {p : NanotubeCoefficients} (κ γ : ℂ)
    {u u₁ u₂ d d₁ d₂ : intervalL2 0 p.l} (hu : u = u₁ + u₂) (hd : d = d₁ + d₂)
    (h₁ : κ • u₁ + γ • d₁ ∈ (dirichletOp p).domain)
    (h₂ : κ • u₂ + γ • d₂ ∈ (dirichletOp p).domain) :
    κ • u + γ • d ∈ (dirichletOp p).domain := by
  subst hu hd; convert Submodule.add_mem _ h₁ h₂ using 1; module
private lemma dirichletComb_smul {p : NanotubeCoefficients} (κ γ c : ℂ)
    {u u₁ d d₁ : intervalL2 0 p.l} (hu : u = c • u₁) (hd : d = c • d₁)
    (h : κ • u₁ + γ • d₁ ∈ (dirichletOp p).domain) :
    κ • u + γ • d ∈ (dirichletOp p).domain := by
  subst hu hd; convert Submodule.smul_mem _ c h using 1; module
private lemma neumannComb_zero {p : NanotubeCoefficients} (σ : ℝ) (b γ : ℂ)
    {v d : intervalZeroMeanL2 0 p.l p.hl} (hv : v = 0) (hd : d = 0)
    (h0 : d ∈ (neumannRpow p (σ - 1)).domain) :
    b • v + γ • neumannRpow p (σ - 1) ⟨d, h0⟩ ∈ (neumannOp p).domain := by
  subst hv hd
  rw [show (⟨0, h0⟩ : (neumannRpow p (σ - 1)).domain) = 0 from Subtype.ext rfl,
    LinearPMap.map_zero, smul_zero, smul_zero, add_zero]; exact Submodule.zero_mem _
private lemma neumannComb_add {p : NanotubeCoefficients} (σ : ℝ) (b γ : ℂ)
    {v v₁ v₂ d d₁ d₂ : intervalZeroMeanL2 0 p.l p.hl} (hv : v = v₁ + v₂) (hd : d = d₁ + d₂)
    (hd₁ : d₁ ∈ (neumannRpow p (σ - 1)).domain) (hd₂ : d₂ ∈ (neumannRpow p (σ - 1)).domain)
    (h₁ : b • v₁ + γ • neumannRpow p (σ - 1) ⟨d₁, hd₁⟩ ∈ (neumannOp p).domain)
    (h₂ : b • v₂ + γ • neumannRpow p (σ - 1) ⟨d₂, hd₂⟩ ∈ (neumannOp p).domain)
    (hd0 : d ∈ (neumannRpow p (σ - 1)).domain) :
    b • v + γ • neumannRpow p (σ - 1) ⟨d, hd0⟩ ∈ (neumannOp p).domain := by
  rw [hv, dom_add_eq hd0 hd₁ hd₂ hd, (neumannRpow p (σ - 1)).map_add]
  convert Submodule.add_mem _ h₁ h₂ using 1; module
private lemma neumannComb_smul {p : NanotubeCoefficients} (σ : ℝ) (b γ c : ℂ)
    {v v₁ d d₁ : intervalZeroMeanL2 0 p.l p.hl} (hv : v = c • v₁) (hd : d = c • d₁)
    (hd₁ : d₁ ∈ (neumannRpow p (σ - 1)).domain)
    (h : b • v₁ + γ • neumannRpow p (σ - 1) ⟨d₁, hd₁⟩ ∈ (neumannOp p).domain)
    (hd0 : d ∈ (neumannRpow p (σ - 1)).domain) :
    b • v + γ • neumannRpow p (σ - 1) ⟨d, hd0⟩ ∈ (neumannOp p).domain := by
  rw [hv, dom_smul_eq c hd0 hd₁ hd, (neumannRpow p (σ - 1)).map_smul]
  convert Submodule.smul_mem _ c h using 1; module

/-- Domain submodule $\mathrm{dom}(\mathbb{B}) \le \mathcal{H}$ of the DWCNT evolution operator
for arbitrary real damping exponents $\alpha, \beta \in \mathbb{R}$. -/
def dwcntOperatorDomain (p : NanotubeCoefficients) (α β : ℝ) :
    Submodule ℂ (EnergyPhaseSpace p) where
  carrier := {U | IsInDwcntDomain p α β U}
  zero_mem' :=
    ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _,
      Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _,
      dirichletComb_zero _ _ (by simp [zero_u]) zero_uDot,
      dirichletComb_zero _ _ (by simp [zero_y]) zero_yDot,
      neumannComb_zero α _ _ (by simp [zero_v]) zero_vDot _,
      neumannComb_zero β _ _ (by simp [zero_z]) zero_zDot _⟩
  add_mem' {U V} hU hV := by
    rcases hU with ⟨hu₁, hv₁, hvα₁, hy₁, hz₁, hzβ₁, hcu₁, hcy₁, hcv₁, hcz₁⟩
    rcases hV with ⟨hu₂, hv₂, hvα₂, hy₂, hz₂, hzβ₂, hcu₂, hcy₂, hcv₂, hcz₂⟩
    exact ⟨Submodule.add_mem _ hu₁ hu₂, Submodule.add_mem _ hv₁ hv₂,
      Submodule.add_mem _ hvα₁ hvα₂, Submodule.add_mem _ hy₁ hy₂, Submodule.add_mem _ hz₁ hz₂,
      Submodule.add_mem _ hzβ₁ hzβ₂,
      dirichletComb_add _ _ (by simp [add_u]) (add_uDot U V) hcu₁ hcu₂,
      dirichletComb_add _ _ (by simp [add_y]) (add_yDot U V) hcy₁ hcy₂,
      neumannComb_add α _ _ (by simp [add_v]) (add_vDot U V) hvα₁ hvα₂ hcv₁ hcv₂ _,
      neumannComb_add β _ _ (by simp [add_z]) (add_zDot U V) hzβ₁ hzβ₂ hcz₁ hcz₂ _⟩
  smul_mem' c {U} hU := by
    rcases hU with ⟨hu, hv, hvα0, hy, hz, hzβ0, hcu, hcy, hcv, hcz⟩
    exact ⟨Submodule.smul_mem _ c hu, Submodule.smul_mem _ c hv,
      Submodule.smul_mem _ c hvα0, Submodule.smul_mem _ c hy, Submodule.smul_mem _ c hz,
      Submodule.smul_mem _ c hzβ0,
      dirichletComb_smul _ _ c (by simp [smul_u]) (smul_uDot c U) hcu,
      dirichletComb_smul _ _ c (by simp [smul_y]) (smul_yDot c U) hcy,
      neumannComb_smul α _ _ c (by simp [smul_v]) (smul_vDot c U) hvα0 hcv _,
      neumannComb_smul β _ _ c (by simp [smul_z]) (smul_zDot c U) hzβ0 hcz _⟩

section DomainAccessors
variable {p : NanotubeCoefficients} {α β : ℝ} {U : EnergyPhaseSpace p}
  (hU : U ∈ dwcntOperatorDomain p α β)
include hU
private theorem dom_uDot_mem : U.uDot ∈ (dirichletRpow p (1 / 2)).domain := hU.1
private theorem dom_vDot_mem : U.vDot ∈ (neumannRpow p (1 / 2)).domain := hU.2.1
private theorem dom_vDot_mem_sub_one : U.vDot ∈ (neumannRpow p (α - 1)).domain := hU.2.2.choose
private theorem dom_yDot_mem : U.yDot ∈ (dirichletRpow p (1 / 2)).domain := hU.2.2.choose_spec.1
private theorem dom_zDot_mem : U.zDot ∈ (neumannRpow p (1 / 2)).domain := hU.2.2.choose_spec.2.1
private theorem dom_zDot_mem_sub_one : U.zDot ∈ (neumannRpow p (β - 1)).domain :=
  hU.2.2.choose_spec.2.2.choose
private theorem dom_u_comb_mem :
    (p.κ₁ : ℂ) • (U.u : intervalL2 0 p.l) + (p.γ₁ : ℂ) • U.uDot ∈ (dirichletOp p).domain :=
  hU.2.2.choose_spec.2.2.choose_spec.1
private theorem dom_y_comb_mem :
    (p.κ₂ : ℂ) • (U.y : intervalL2 0 p.l) + (p.γ₃ : ℂ) • U.yDot ∈ (dirichletOp p).domain :=
  hU.2.2.choose_spec.2.2.choose_spec.2.1
private theorem dom_v_comb_mem :
    (p.b₁ : ℂ) • (U.v : intervalZeroMeanL2 0 p.l p.hl) +
      (p.γ₂ : ℂ) • neumannRpow p (α - 1) ⟨U.vDot, dom_vDot_mem_sub_one hU⟩ ∈
        (neumannOp p).domain := hU.2.2.choose_spec.2.2.choose_spec.2.2.1
private theorem dom_z_comb_mem :
    (p.b₂ : ℂ) • (U.z : intervalZeroMeanL2 0 p.l p.hl) +
      (p.γ₄ : ℂ) • neumannRpow p (β - 1) ⟨U.zDot, dom_zDot_mem_sub_one hU⟩ ∈
        (neumannOp p).domain := hU.2.2.choose_spec.2.2.choose_spec.2.2.2
end DomainAccessors

private def shearAccel (p : NanotubeCoefficients) (ρ_inv κ γ cm : ℂ)
    {w : intervalL2 0 p.l} (hw : w ∈ (dirichletOp p).domain)
    (rot rotDot : (neumannRpow p (1 / 2)).domain) (ymu : intervalL2 0 p.l) :
    intervalL2 0 p.l :=
  ρ_inv • (-dirichletOp p ⟨w, hw⟩ - κ • neumannDeriv p rot -
    γ • neumannDeriv p rotDot + cm • ymu)

private lemma shearAccel_add {p : NanotubeCoefficients} (ρ_inv κ γ cm : ℂ)
    {w w₁ w₂ : intervalL2 0 p.l} (hw : w ∈ (dirichletOp p).domain)
    (hw₁ : w₁ ∈ (dirichletOp p).domain) (hw₂ : w₂ ∈ (dirichletOp p).domain)
    (hw_eq : w = w₁ + w₂) {rot rot₁ rot₂ d d₁ d₂ : (neumannRpow p (1 / 2)).domain}
    (hrot : rot = rot₁ + rot₂) (hd : d = d₁ + d₂) {ymu ymu₁ ymu₂ : intervalL2 0 p.l}
    (hymu : ymu = ymu₁ + ymu₂) :
    shearAccel p ρ_inv κ γ cm hw rot d ymu =
      shearAccel p ρ_inv κ γ cm hw₁ rot₁ d₁ ymu₁ +
        shearAccel p ρ_inv κ γ cm hw₂ rot₂ d₂ ymu₂ := by
  rw [shearAccel, shearAccel, shearAccel, dom_add_eq hw hw₁ hw₂ hw_eq, (dirichletOp p).map_add,
    hrot, (neumannDeriv p).map_add, hd, (neumannDeriv p).map_add, hymu]; module

private lemma shearAccel_smul {p : NanotubeCoefficients} (ρ_inv κ γ cm c : ℂ)
    {w w₁ : intervalL2 0 p.l} (hw : w ∈ (dirichletOp p).domain)
    (hw₁ : w₁ ∈ (dirichletOp p).domain) (hw_eq : w = c • w₁)
    {rot rot₁ d d₁ : (neumannRpow p (1 / 2)).domain} (hrot : rot = c • rot₁)
    (hd : d = c • d₁) {ymu ymu₁ : intervalL2 0 p.l} (hymu : ymu = c • ymu₁) :
    shearAccel p ρ_inv κ γ cm hw rot d ymu =
      c • shearAccel p ρ_inv κ γ cm hw₁ rot₁ d₁ ymu₁ := by
  rw [shearAccel, shearAccel, dom_smul_eq c hw hw₁ hw_eq, (dirichletOp p).map_smul,
    hrot, (neumannDeriv p).map_smul, hd, (neumannDeriv p).map_smul, hymu]; module

private def rotAccel (p : NanotubeCoefficients) (σ : ℝ) (ρ_inv b γr κ γs : ℂ)
    {v vDot : intervalZeroMeanL2 0 p.l p.hl}
    (hvσ : vDot ∈ (neumannRpow p (σ - 1)).domain)
    (hw : b • v + γr • neumannRpow p (σ - 1) ⟨vDot, hvσ⟩ ∈ (neumannOp p).domain)
    (strain : intervalZeroMeanL2 0 p.l p.hl) (uDot : (dirichletRpow p (1 / 2)).domain) :
    intervalZeroMeanL2 0 p.l p.hl :=
  ρ_inv • (-neumannOp p ⟨b • v + γr • neumannRpow p (σ - 1) ⟨vDot, hvσ⟩, hw⟩ +
    κ • strain + γs • (dirichletDeriv p uDot - vDot))

private lemma rotAccel_add {p : NanotubeCoefficients} (σ : ℝ) (ρ_inv b γr κ γs : ℂ)
    {v v₁ v₂ d d₁ d₂ : intervalZeroMeanL2 0 p.l p.hl}
    (hd : d ∈ (neumannRpow p (σ - 1)).domain) (hd₁ : d₁ ∈ (neumannRpow p (σ - 1)).domain)
    (hd₂ : d₂ ∈ (neumannRpow p (σ - 1)).domain)
    (hw : b • v + γr • neumannRpow p (σ - 1) ⟨d, hd⟩ ∈ (neumannOp p).domain)
    (hw₁ : b • v₁ + γr • neumannRpow p (σ - 1) ⟨d₁, hd₁⟩ ∈ (neumannOp p).domain)
    (hw₂ : b • v₂ + γr • neumannRpow p (σ - 1) ⟨d₂, hd₂⟩ ∈ (neumannOp p).domain)
    (hv_eq : v = v₁ + v₂) (hd_eq : d = d₁ + d₂)
    {s s₁ s₂ : intervalZeroMeanL2 0 p.l p.hl} (hs : s = s₁ + s₂)
    {u u₁ u₂ : (dirichletRpow p (1 / 2)).domain} (hu : u = u₁ + u₂) :
    rotAccel p σ ρ_inv b γr κ γs hd hw s u =
      rotAccel p σ ρ_inv b γr κ γs hd₁ hw₁ s₁ u₁ +
        rotAccel p σ ρ_inv b γr κ γs hd₂ hw₂ s₂ u₂ := by
  have hd_sub := dom_add_eq hd hd₁ hd₂ hd_eq
  rw [rotAccel, rotAccel, rotAccel, dom_add_eq hw hw₁ hw₂
    (by rw [hv_eq, hd_sub, (neumannRpow p (σ - 1)).map_add]; module),
    (neumannOp p).map_add, hs, hu, (dirichletDeriv p).map_add, hd_eq]; module

private lemma rotAccel_smul {p : NanotubeCoefficients} (σ : ℝ) (ρ_inv b γr κ γs c : ℂ)
    {v v₁ d d₁ : intervalZeroMeanL2 0 p.l p.hl}
    (hd : d ∈ (neumannRpow p (σ - 1)).domain) (hd₁ : d₁ ∈ (neumannRpow p (σ - 1)).domain)
    (hw : b • v + γr • neumannRpow p (σ - 1) ⟨d, hd⟩ ∈ (neumannOp p).domain)
    (hw₁ : b • v₁ + γr • neumannRpow p (σ - 1) ⟨d₁, hd₁⟩ ∈ (neumannOp p).domain)
    (hv_eq : v = c • v₁) (hd_eq : d = c • d₁)
    {s s₁ : intervalZeroMeanL2 0 p.l p.hl} (hs : s = c • s₁)
    {u u₁ : (dirichletRpow p (1 / 2)).domain} (hu : u = c • u₁) :
    rotAccel p σ ρ_inv b γr κ γs hd hw s u =
      c • rotAccel p σ ρ_inv b γr κ γs hd₁ hw₁ s₁ u₁ := by
  have hd_sub := dom_smul_eq c hd hd₁ hd_eq
  rw [rotAccel, rotAccel, dom_smul_eq c hw hw₁
    (by rw [hv_eq, hd_sub, (neumannRpow p (σ - 1)).map_smul]; module),
    (neumannOp p).map_smul, hs, hu, (dirichletDeriv p).map_smul, hd_eq]; module

private def dwcntOpApply (p : NanotubeCoefficients) (α β : ℝ)
    (U : dwcntOperatorDomain p α β) : EnergyPhaseSpace p where
  u := ⟨U.1.uDot, dom_uDot_mem U.2⟩
  uDot := shearAccel p (p.ρ₁ : ℂ)⁻¹ p.κ₁ p.γ₁ p.m (dom_u_comb_mem U.2)
    U.1.v ⟨U.1.vDot, dom_vDot_mem U.2⟩ (yMinusU p U.1)
  v := ⟨U.1.vDot, dom_vDot_mem U.2⟩
  vDot := rotAccel p α (p.ρ₂ : ℂ)⁻¹ p.b₁ p.γ₂ p.κ₁ p.γ₁ (dom_vDot_mem_sub_one U.2)
    (dom_v_comb_mem U.2) (uxMinusV p U.1) ⟨U.1.uDot, dom_uDot_mem U.2⟩
  y := ⟨U.1.yDot, dom_yDot_mem U.2⟩
  yDot := shearAccel p (p.ρ₃ : ℂ)⁻¹ p.κ₂ p.γ₃ (-(p.m : ℂ)) (dom_y_comb_mem U.2)
    U.1.z ⟨U.1.zDot, dom_zDot_mem U.2⟩ (yMinusU p U.1)
  z := ⟨U.1.zDot, dom_zDot_mem U.2⟩
  zDot := rotAccel p β (p.ρ₄ : ℂ)⁻¹ p.b₂ p.γ₄ p.κ₂ p.γ₃ (dom_zDot_mem_sub_one U.2)
    (dom_z_comb_mem U.2) (yxMinusZ p U.1) ⟨U.1.yDot, dom_yDot_mem U.2⟩

private lemma dwcntOpApply_add (p : NanotubeCoefficients) (α β : ℝ)
    (U V : dwcntOperatorDomain p α β) :
    dwcntOpApply p α β (U + V) = dwcntOpApply p α β U + dwcntOpApply p α β V := by
  refine EnergyPhaseSpace.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [add_u]; exact Subtype.ext (by simp only [dwcntOpApply, Submodule.coe_add, add_uDot])
  · rw [add_uDot]; exact shearAccel_add _ _ _ _ _ _ _
      (by simp only [Submodule.coe_add, add_u, add_uDot]; module)
      (by simp only [Submodule.coe_add, add_v])
      (Subtype.ext (by simp only [Submodule.coe_add, add_vDot]))
      (by rw [Submodule.coe_add, (yMinusU p).map_add])
  · rw [add_v]; exact Subtype.ext (by simp only [dwcntOpApply, Submodule.coe_add, add_vDot])
  · rw [add_vDot]; exact rotAccel_add α _ _ _ _ _ _ _ _ _ _ _
      (by simp only [Submodule.coe_add, add_v]) (by simp only [Submodule.coe_add, add_vDot])
      (by rw [Submodule.coe_add, (uxMinusV p).map_add])
      (Subtype.ext (by simp only [Submodule.coe_add, add_uDot]))
  · rw [add_y]; exact Subtype.ext (by simp only [dwcntOpApply, Submodule.coe_add, add_yDot])
  · rw [add_yDot]; exact shearAccel_add _ _ _ _ _ _ _
      (by simp only [Submodule.coe_add, add_y, add_yDot]; module)
      (by simp only [Submodule.coe_add, add_z])
      (Subtype.ext (by simp only [Submodule.coe_add, add_zDot]))
      (by rw [Submodule.coe_add, (yMinusU p).map_add])
  · rw [add_z]; exact Subtype.ext (by simp only [dwcntOpApply, Submodule.coe_add, add_zDot])
  · rw [add_zDot]; exact rotAccel_add β _ _ _ _ _ _ _ _ _ _ _
      (by simp only [Submodule.coe_add, add_z]) (by simp only [Submodule.coe_add, add_zDot])
      (by rw [Submodule.coe_add, (yxMinusZ p).map_add])
      (Subtype.ext (by simp only [Submodule.coe_add, add_yDot]))

private lemma dwcntOpApply_smul (p : NanotubeCoefficients) (α β : ℝ) (c : ℂ)
    (U : dwcntOperatorDomain p α β) :
    dwcntOpApply p α β (c • U) = c • dwcntOpApply p α β U := by
  refine EnergyPhaseSpace.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [smul_u]; exact Subtype.ext (by simp only [dwcntOpApply, Submodule.coe_smul_of_tower,
      smul_uDot])
  · rw [smul_uDot]; exact shearAccel_smul _ _ _ _ c _ _
      (by simp only [Submodule.coe_smul_of_tower, smul_u, smul_uDot]; module)
      (by simp only [Submodule.coe_smul_of_tower, smul_v])
      (Subtype.ext (by simp only [Submodule.coe_smul_of_tower, smul_vDot]))
      (by rw [Submodule.coe_smul_of_tower, (yMinusU p).map_smul])
  · rw [smul_v]; exact Subtype.ext (by simp only [dwcntOpApply, Submodule.coe_smul_of_tower,
      smul_vDot])
  · rw [smul_vDot]; exact rotAccel_smul α _ _ _ _ _ c _ _ _ _
      (by simp only [Submodule.coe_smul_of_tower, smul_v])
      (by simp only [Submodule.coe_smul_of_tower, smul_vDot])
      (by rw [Submodule.coe_smul_of_tower, (uxMinusV p).map_smul])
      (Subtype.ext (by simp only [Submodule.coe_smul_of_tower, smul_uDot]))
  · rw [smul_y]; exact Subtype.ext (by simp only [dwcntOpApply, Submodule.coe_smul_of_tower,
      smul_yDot])
  · rw [smul_yDot]; exact shearAccel_smul _ _ _ _ c _ _
      (by simp only [Submodule.coe_smul_of_tower, smul_y, smul_yDot]; module)
      (by simp only [Submodule.coe_smul_of_tower, smul_z])
      (Subtype.ext (by simp only [Submodule.coe_smul_of_tower, smul_zDot]))
      (by rw [Submodule.coe_smul_of_tower, (yMinusU p).map_smul])
  · rw [smul_z]; exact Subtype.ext (by simp only [dwcntOpApply, Submodule.coe_smul_of_tower,
      smul_zDot])
  · rw [smul_zDot]; exact rotAccel_smul β _ _ _ _ _ c _ _ _ _
      (by simp only [Submodule.coe_smul_of_tower, smul_z])
      (by simp only [Submodule.coe_smul_of_tower, smul_zDot])
      (by rw [Submodule.coe_smul_of_tower, (yxMinusZ p).map_smul])
      (Subtype.ext (by simp only [Submodule.coe_smul_of_tower, smul_yDot]))

/-- Unbounded $\mathbb{C}$-linear evolution operator $\mathbb{B}$ of the coupled DWCNT Timoshenko
system with Kelvin–Voigt shear damping and fractional rotational damping of orders
$\alpha, \beta \in \mathbb{R}$. -/
def dwcntOperator (p : NanotubeCoefficients) (α β : ℝ) :
    EnergyPhaseSpace p →ₗ.[ℂ] EnergyPhaseSpace p where
  domain := dwcntOperatorDomain p α β
  toFun :=
    { toFun := dwcntOpApply p α β
      map_add' := dwcntOpApply_add p α β
      map_smul' := fun c U ↦ by rw [RingHom.id_apply]; exact dwcntOpApply_smul p α β c U }

section OperatorAPI

variable {p : NanotubeCoefficients} {α β : ℝ}

/-- Full domain characterization of `dwcntOperator p α β` for $\alpha, \beta \in \mathbb{R}$. -/
theorem mem_dwcntOperator_domain_iff (U : EnergyPhaseSpace p) :
    U ∈ (dwcntOperator p α β).domain ↔
      U.uDot ∈ (dirichletRpow p (1 / 2)).domain ∧ U.vDot ∈ (neumannRpow p (1 / 2)).domain ∧
      ∃ hvα : U.vDot ∈ (neumannRpow p (α - 1)).domain,
        U.yDot ∈ (dirichletRpow p (1 / 2)).domain ∧ U.zDot ∈ (neumannRpow p (1 / 2)).domain ∧
        ∃ hzβ : U.zDot ∈ (neumannRpow p (β - 1)).domain,
          (p.κ₁ : ℂ) • (U.u : intervalL2 0 p.l) + (p.γ₁ : ℂ) • U.uDot ∈ (dirichletOp p).domain ∧
          (p.κ₂ : ℂ) • (U.y : intervalL2 0 p.l) + (p.γ₃ : ℂ) • U.yDot ∈ (dirichletOp p).domain ∧
          (p.b₁ : ℂ) • (U.v : intervalZeroMeanL2 0 p.l p.hl) +
            (p.γ₂ : ℂ) • neumannRpow p (α - 1) ⟨U.vDot, hvα⟩ ∈ (neumannOp p).domain ∧
          (p.b₂ : ℂ) • (U.z : intervalZeroMeanL2 0 p.l p.hl) +
            (p.γ₄ : ℂ) • neumannRpow p (β - 1) ⟨U.zDot, hzβ⟩ ∈ (neumannOp p).domain := by rfl

/-- Regularity $\tilde{u} \in \mathrm{dom}(A^{1/2})$ for $U \in \mathrm{dom}(\mathbb{B})$. -/
theorem dwcntOperator_uDot_mem (U : (dwcntOperator p α β).domain) :
    U.1.uDot ∈ (dirichletRpow p (1 / 2)).domain := dom_uDot_mem U.2
/-- Regularity $\tilde{v} \in \mathrm{dom}(A_*^{1/2})$ for $U \in \mathrm{dom}(\mathbb{B})$. -/
theorem dwcntOperator_vDot_mem (U : (dwcntOperator p α β).domain) :
    U.1.vDot ∈ (neumannRpow p (1 / 2)).domain := dom_vDot_mem U.2
/-- Regularity $\tilde{v} \in \mathrm{dom}(A_*^{\alpha - 1})$ for $U \in \mathrm{dom}(\mathbb{B})$.
-/
theorem dwcntOperator_vDot_mem_sub_one (U : (dwcntOperator p α β).domain) :
    U.1.vDot ∈ (neumannRpow p (α - 1)).domain := dom_vDot_mem_sub_one U.2
/-- Regularity $\tilde{y} \in \mathrm{dom}(A^{1/2})$ for $U \in \mathrm{dom}(\mathbb{B})$. -/
theorem dwcntOperator_yDot_mem (U : (dwcntOperator p α β).domain) :
    U.1.yDot ∈ (dirichletRpow p (1 / 2)).domain := dom_yDot_mem U.2
/-- Regularity $\tilde{z} \in \mathrm{dom}(A_*^{1/2})$ for $U \in \mathrm{dom}(\mathbb{B})$. -/
theorem dwcntOperator_zDot_mem (U : (dwcntOperator p α β).domain) :
    U.1.zDot ∈ (neumannRpow p (1 / 2)).domain := dom_zDot_mem U.2
/-- Regularity $\tilde{z} \in \mathrm{dom}(A_*^{\beta - 1})$ for $U \in \mathrm{dom}(\mathbb{B})$.
-/
theorem dwcntOperator_zDot_mem_sub_one (U : (dwcntOperator p α β).domain) :
    U.1.zDot ∈ (neumannRpow p (β - 1)).domain := dom_zDot_mem_sub_one U.2
/-- Combined regularity $\kappa_1 u + \gamma_1 \tilde{u} \in \mathrm{dom}(A)$. -/
theorem dwcntOperator_u_comb_mem (U : (dwcntOperator p α β).domain) :
    (p.κ₁ : ℂ) • (U.1.u : intervalL2 0 p.l) + (p.γ₁ : ℂ) • U.1.uDot ∈ (dirichletOp p).domain :=
  dom_u_comb_mem U.2
/-- Combined regularity $\kappa_2 y + \gamma_3 \tilde{y} \in \mathrm{dom}(A)$. -/
theorem dwcntOperator_y_comb_mem (U : (dwcntOperator p α β).domain) :
    (p.κ₂ : ℂ) • (U.1.y : intervalL2 0 p.l) + (p.γ₃ : ℂ) • U.1.yDot ∈ (dirichletOp p).domain :=
  dom_y_comb_mem U.2
/-- Combined regularity $b_1 v + \gamma_2 A_*^{\alpha - 1} \tilde{v} \in \mathrm{dom}(A_*)$. -/
theorem dwcntOperator_v_comb_mem (U : (dwcntOperator p α β).domain) :
    (p.b₁ : ℂ) • (U.1.v : intervalZeroMeanL2 0 p.l p.hl) +
      (p.γ₂ : ℂ) • neumannRpow p (α - 1) ⟨U.1.vDot, dwcntOperator_vDot_mem_sub_one U⟩ ∈
        (neumannOp p).domain := dom_v_comb_mem U.2
/-- Combined regularity $b_2 z + \gamma_4 A_*^{\beta - 1} \tilde{z} \in \mathrm{dom}(A_*)$. -/
theorem dwcntOperator_z_comb_mem (U : (dwcntOperator p α β).domain) :
    (p.b₂ : ℂ) • (U.1.z : intervalZeroMeanL2 0 p.l p.hl) +
      (p.γ₄ : ℂ) • neumannRpow p (β - 1) ⟨U.1.zDot, dwcntOperator_zDot_mem_sub_one U⟩ ∈
        (neumannOp p).domain := dom_z_comb_mem U.2

/-- Simplified domain characterization of `dwcntOperator p α β` when $\alpha, \beta \in [0, 1]$. -/
theorem mem_dwcntOperator_domain_iff_of_mem_Icc (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (U : EnergyPhaseSpace p) :
    U ∈ (dwcntOperator p α β).domain ↔
      ∃ (_ : U.uDot ∈ (dirichletRpow p (1 / 2)).domain)
        (hvDot : U.vDot ∈ (neumannRpow p (1 / 2)).domain)
        (_ : U.yDot ∈ (dirichletRpow p (1 / 2)).domain)
        (hzDot : U.zDot ∈ (neumannRpow p (1 / 2)).domain),
        (p.κ₁ : ℂ) • (U.u : intervalL2 0 p.l) + (p.γ₁ : ℂ) • U.uDot ∈ (dirichletOp p).domain ∧
        (p.κ₂ : ℂ) • (U.y : intervalL2 0 p.l) + (p.γ₃ : ℂ) • U.yDot ∈ (dirichletOp p).domain ∧
        (p.b₁ : ℂ) • (U.v : intervalZeroMeanL2 0 p.l p.hl) +
          (p.γ₂ : ℂ) • neumannRpow p (α - 1)
            ⟨U.vDot, neumannRpow_domain_le p (by linarith [hα.2]) hvDot⟩ ∈ (neumannOp p).domain ∧
        (p.b₂ : ℂ) • (U.z : intervalZeroMeanL2 0 p.l p.hl) +
          (p.γ₄ : ℂ) • neumannRpow p (β - 1)
            ⟨U.zDot, neumannRpow_domain_le p (by linarith [hβ.2]) hzDot⟩ ∈
              (neumannOp p).domain := by
  rw [mem_dwcntOperator_domain_iff]
  exact ⟨fun ⟨hu, hv, _, hy, hz, _, h1, h2, h3, h4⟩ ↦ ⟨hu, hv, hy, hz, h1, h2, h3, h4⟩,
    fun ⟨hu, hv, hy, hz, h1, h2, h3, h4⟩ ↦
      ⟨hu, hv, neumannRpow_domain_le p (by linarith [hα.2]) hv,
        hy, hz, neumannRpow_domain_le p (by linarith [hβ.2]) hz, h1, h2, h3, h4⟩⟩

@[simp, grind =] theorem dwcntOperator_apply_u (U : (dwcntOperator p α β).domain) :
    (dwcntOperator p α β U).u = ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ := by rfl
@[simp, grind =] theorem dwcntOperator_apply_uDot (U : (dwcntOperator p α β).domain) :
    (dwcntOperator p α β U).uDot = ((p.ρ₁ : ℂ)⁻¹) • (
      -dirichletOp p ⟨(p.κ₁ : ℂ) • (U.1.u : intervalL2 0 p.l) + (p.γ₁ : ℂ) • U.1.uDot,
        dwcntOperator_u_comb_mem U⟩ -
      (p.κ₁ : ℂ) • neumannDeriv p U.1.v -
      (p.γ₁ : ℂ) • neumannDeriv p ⟨U.1.vDot, dwcntOperator_vDot_mem U⟩ +
      (p.m : ℂ) • yMinusU p U.1) := by rfl
@[simp, grind =] theorem dwcntOperator_apply_v (U : (dwcntOperator p α β).domain) :
    (dwcntOperator p α β U).v = ⟨U.1.vDot, dwcntOperator_vDot_mem U⟩ := by rfl
@[simp, grind =] theorem dwcntOperator_apply_vDot (U : (dwcntOperator p α β).domain) :
    (dwcntOperator p α β U).vDot = ((p.ρ₂ : ℂ)⁻¹) • (
      -neumannOp p ⟨(p.b₁ : ℂ) • (U.1.v : intervalZeroMeanL2 0 p.l p.hl) +
        (p.γ₂ : ℂ) • neumannRpow p (α - 1) ⟨U.1.vDot, dwcntOperator_vDot_mem_sub_one U⟩,
        dwcntOperator_v_comb_mem U⟩ +
      (p.κ₁ : ℂ) • uxMinusV p U.1 +
      (p.γ₁ : ℂ) • (dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ - U.1.vDot)) := by rfl
@[simp, grind =] theorem dwcntOperator_apply_y (U : (dwcntOperator p α β).domain) :
    (dwcntOperator p α β U).y = ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ := by rfl
@[simp, grind =] theorem dwcntOperator_apply_yDot (U : (dwcntOperator p α β).domain) :
    (dwcntOperator p α β U).yDot = ((p.ρ₃ : ℂ)⁻¹) • (
      -dirichletOp p ⟨(p.κ₂ : ℂ) • (U.1.y : intervalL2 0 p.l) + (p.γ₃ : ℂ) • U.1.yDot,
        dwcntOperator_y_comb_mem U⟩ -
      (p.κ₂ : ℂ) • neumannDeriv p U.1.z -
      (p.γ₃ : ℂ) • neumannDeriv p ⟨U.1.zDot, dwcntOperator_zDot_mem U⟩ -
      (p.m : ℂ) • yMinusU p U.1) := by
  change shearAccel p _ _ _ _ _ _ _ _ = _; unfold shearAccel; rw [neg_smul, ← sub_eq_add_neg]
@[simp, grind =] theorem dwcntOperator_apply_z (U : (dwcntOperator p α β).domain) :
    (dwcntOperator p α β U).z = ⟨U.1.zDot, dwcntOperator_zDot_mem U⟩ := by rfl
@[simp, grind =] theorem dwcntOperator_apply_zDot (U : (dwcntOperator p α β).domain) :
    (dwcntOperator p α β U).zDot = ((p.ρ₄ : ℂ)⁻¹) • (
      -neumannOp p ⟨(p.b₂ : ℂ) • (U.1.z : intervalZeroMeanL2 0 p.l p.hl) +
        (p.γ₄ : ℂ) • neumannRpow p (β - 1) ⟨U.1.zDot, dwcntOperator_zDot_mem_sub_one U⟩,
        dwcntOperator_z_comb_mem U⟩ +
      (p.κ₂ : ℂ) • yxMinusZ p U.1 +
      (p.γ₃ : ℂ) • (dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ - U.1.zDot)) := by rfl

private lemma neumannOp_rpow_sub_one {σ : ℝ} {v : intervalZeroMeanL2 0 p.l p.hl}
    (hv1 : v ∈ (neumannRpow p (σ - 1)).domain) (hv : v ∈ (neumannRpow p σ).domain) :
    ∃ hm : neumannRpow p (σ - 1) ⟨v, hv1⟩ ∈ (neumannOp p).domain,
      neumannOp p ⟨neumannRpow p (σ - 1) ⟨v, hv1⟩, hm⟩ = neumannRpow p σ ⟨v, hv⟩ := by
  have hadd : v ∈ (neumannRpow p (1 + (σ - 1))).domain := by
    simpa only [add_sub_cancel] using hv
  have hm : neumannRpow p (σ - 1) ⟨v, hv1⟩ ∈ (neumannOp p).domain :=
    (mem_neumannOp_iff_rpow_one p _).mpr <| LinearPMap.rpow_rpow_mem_domain_of_spectralGap
      (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
      (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
      (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) 1 (σ - 1) ⟨v, hv1⟩ hadd
  refine ⟨hm, ?_⟩
  rw [← neumannRpow_one_eq p ⟨_, hm⟩, LinearPMap.rpow_rpow_apply_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
    (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) 1 (σ - 1) ⟨v, hv1⟩ hadd]
  exact neumannRpow_congr_exp (add_sub_cancel 1 σ).symm ⟨v, hv⟩

/-- Smooth-state domain membership criterion when each component individually lies in
$\mathrm{dom}(A)$ or $\mathrm{dom}(A_*) \cap \mathrm{dom}(A_*^\alpha)$. -/
theorem mem_dwcntOperator_domain_of_smooth {U : EnergyPhaseSpace p}
    (hu : (U.u : intervalL2 0 p.l) ∈ (dirichletOp p).domain)
    (huDot : U.uDot ∈ (dirichletOp p).domain)
    (hv : (U.v : intervalZeroMeanL2 0 p.l p.hl) ∈ (neumannOp p).domain)
    (hvDot_half : U.vDot ∈ (neumannRpow p (1 / 2)).domain)
    (hvDot_α : U.vDot ∈ (neumannRpow p α).domain)
    (hy : (U.y : intervalL2 0 p.l) ∈ (dirichletOp p).domain)
    (hyDot : U.yDot ∈ (dirichletOp p).domain)
    (hz : (U.z : intervalZeroMeanL2 0 p.l p.hl) ∈ (neumannOp p).domain)
    (hzDot_half : U.zDot ∈ (neumannRpow p (1 / 2)).domain)
    (hzDot_β : U.zDot ∈ (neumannRpow p β).domain) :
    U ∈ (dwcntOperator p α β).domain := by
  have hvα1 := neumannRpow_domain_le p (sub_le_self α zero_le_one) hvDot_α
  have hzβ1 := neumannRpow_domain_le p (sub_le_self β zero_le_one) hzDot_β
  obtain ⟨hvm, _⟩ := neumannOp_rpow_sub_one hvα1 hvDot_α
  obtain ⟨hzm, _⟩ := neumannOp_rpow_sub_one hzβ1 hzDot_β
  rw [mem_dwcntOperator_domain_iff]
  exact ⟨dirichletRpow_domain_le p (by norm_num) ((mem_dirichletOp_iff_rpow_one p _).mp huDot),
    hvDot_half, hvα1,
    dirichletRpow_domain_le p (by norm_num) ((mem_dirichletOp_iff_rpow_one p _).mp hyDot),
    hzDot_half, hzβ1,
    Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ huDot),
    Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hyDot),
    Submodule.add_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hvm),
    Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hzm)⟩

/-- Expanded component formula for $(\mathbb{B} U)_{\tilde{u}}$ when $u, \tilde{u} \in
\mathrm{dom}(A)$ individually. -/
theorem dwcntOperator_apply_uDot_of_mem_domain (U : (dwcntOperator p α β).domain)
    (hu : (U.1.u : intervalL2 0 p.l) ∈ (dirichletOp p).domain)
    (huDot : U.1.uDot ∈ (dirichletOp p).domain) :
    (dwcntOperator p α β U).uDot = ((p.ρ₁ : ℂ)⁻¹) • (
      -(p.κ₁ : ℂ) • dirichletOp p ⟨(U.1.u : intervalL2 0 p.l), hu⟩ -
      (p.κ₁ : ℂ) • neumannDeriv p U.1.v + (p.m : ℂ) • (U.1.y : intervalL2 0 p.l) -
      (p.m : ℂ) • (U.1.u : intervalL2 0 p.l) - (p.γ₁ : ℂ) • dirichletOp p ⟨U.1.uDot, huDot⟩ -
      (p.γ₁ : ℂ) • neumannDeriv p ⟨U.1.vDot, dwcntOperator_vDot_mem U⟩) := by
  rw [dwcntOperator_apply_uDot]; congr 1
  rw [yMinusU_apply, dom_add_eq (dwcntOperator_u_comb_mem U) (Submodule.smul_mem _ _ hu)
      (Submodule.smul_mem _ _ huDot) rfl, (dirichletOp p).map_add,
    dom_smul_eq (p.κ₁ : ℂ) _ hu rfl, dom_smul_eq (p.γ₁ : ℂ) _ huDot rfl,
    (dirichletOp p).map_smul, (dirichletOp p).map_smul]; module

/-- Expanded component formula for $(\mathbb{B} U)_{\tilde{v}}$ when $v \in \mathrm{dom}(A_*)$ and
$\tilde{v} \in \mathrm{dom}(A_*^\alpha)$ individually. -/
theorem dwcntOperator_apply_vDot_of_mem_domain (U : (dwcntOperator p α β).domain)
    (hv : (U.1.v : intervalZeroMeanL2 0 p.l p.hl) ∈ (neumannOp p).domain)
    (hvDot_α : U.1.vDot ∈ (neumannRpow p α).domain) :
    (dwcntOperator p α β U).vDot = ((p.ρ₂ : ℂ)⁻¹) • (
      -(p.b₁ : ℂ) • neumannOp p ⟨(U.1.v : intervalZeroMeanL2 0 p.l p.hl), hv⟩ +
      (p.κ₁ : ℂ) • dirichletDeriv p U.1.u -
      (p.κ₁ : ℂ) • (U.1.v : intervalZeroMeanL2 0 p.l p.hl) +
      (p.γ₁ : ℂ) • dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ -
      (p.γ₁ : ℂ) • U.1.vDot - (p.γ₂ : ℂ) • neumannRpow p α ⟨U.1.vDot, hvDot_α⟩) := by
  obtain ⟨hm, hcomp⟩ := neumannOp_rpow_sub_one (dwcntOperator_vDot_mem_sub_one U) hvDot_α
  rw [dwcntOperator_apply_vDot]; congr 1
  rw [uxMinusV_apply, dom_add_eq (dwcntOperator_v_comb_mem U) (Submodule.smul_mem _ _ hv)
      (Submodule.smul_mem _ _ hm) rfl, (neumannOp p).map_add,
    dom_smul_eq (p.b₁ : ℂ) _ hv rfl, dom_smul_eq (p.γ₂ : ℂ) _ hm rfl,
    (neumannOp p).map_smul, (neumannOp p).map_smul, hcomp]; module

/-- Expanded component formula for $(\mathbb{B} U)_{\tilde{y}}$ when $y, \tilde{y} \in
\mathrm{dom}(A)$ individually. -/
theorem dwcntOperator_apply_yDot_of_mem_domain (U : (dwcntOperator p α β).domain)
    (hy : (U.1.y : intervalL2 0 p.l) ∈ (dirichletOp p).domain)
    (hyDot : U.1.yDot ∈ (dirichletOp p).domain) :
    (dwcntOperator p α β U).yDot = ((p.ρ₃ : ℂ)⁻¹) • (
      -(p.κ₂ : ℂ) • dirichletOp p ⟨(U.1.y : intervalL2 0 p.l), hy⟩ -
      (p.κ₂ : ℂ) • neumannDeriv p U.1.z - (p.m : ℂ) • (U.1.y : intervalL2 0 p.l) +
      (p.m : ℂ) • (U.1.u : intervalL2 0 p.l) - (p.γ₃ : ℂ) • dirichletOp p ⟨U.1.yDot, hyDot⟩ -
      (p.γ₃ : ℂ) • neumannDeriv p ⟨U.1.zDot, dwcntOperator_zDot_mem U⟩) := by
  rw [dwcntOperator_apply_yDot]; congr 1
  rw [yMinusU_apply, dom_add_eq (dwcntOperator_y_comb_mem U) (Submodule.smul_mem _ _ hy)
      (Submodule.smul_mem _ _ hyDot) rfl, (dirichletOp p).map_add,
    dom_smul_eq (p.κ₂ : ℂ) _ hy rfl, dom_smul_eq (p.γ₃ : ℂ) _ hyDot rfl,
    (dirichletOp p).map_smul, (dirichletOp p).map_smul]; module

/-- Expanded component formula for $(\mathbb{B} U)_{\tilde{z}}$ when $z \in \mathrm{dom}(A_*)$ and
$\tilde{z} \in \mathrm{dom}(A_*^\beta)$ individually. -/
theorem dwcntOperator_apply_zDot_of_mem_domain (U : (dwcntOperator p α β).domain)
    (hz : (U.1.z : intervalZeroMeanL2 0 p.l p.hl) ∈ (neumannOp p).domain)
    (hzDot_β : U.1.zDot ∈ (neumannRpow p β).domain) :
    (dwcntOperator p α β U).zDot = ((p.ρ₄ : ℂ)⁻¹) • (
      -(p.b₂ : ℂ) • neumannOp p ⟨(U.1.z : intervalZeroMeanL2 0 p.l p.hl), hz⟩ +
      (p.κ₂ : ℂ) • dirichletDeriv p U.1.y -
      (p.κ₂ : ℂ) • (U.1.z : intervalZeroMeanL2 0 p.l p.hl) +
      (p.γ₃ : ℂ) • dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ -
      (p.γ₃ : ℂ) • U.1.zDot - (p.γ₄ : ℂ) • neumannRpow p β ⟨U.1.zDot, hzDot_β⟩) := by
  obtain ⟨hm, hcomp⟩ := neumannOp_rpow_sub_one (dwcntOperator_zDot_mem_sub_one U) hzDot_β
  rw [dwcntOperator_apply_zDot]; congr 1
  rw [yxMinusZ_apply, dom_add_eq (dwcntOperator_z_comb_mem U) (Submodule.smul_mem _ _ hz)
      (Submodule.smul_mem _ _ hm) rfl, (neumannOp p).map_add,
    dom_smul_eq (p.b₂ : ℂ) _ hz rfl, dom_smul_eq (p.γ₄ : ℂ) _ hm rfl,
    (neumannOp p).map_smul, (neumannOp p).map_smul, hcomp]; module

/-- Integration by parts $\langle \varphi, \partial_x \psi \rangle = -\langle \partial_x \varphi,
\psi \rangle$ for $\varphi \in \mathrm{dom}(A^{1/2})$ and $\psi \in \mathrm{dom}(A_*^{1/2})$. -/
theorem inner_neumannDeriv_right (φ : (dirichletRpow p (1 / 2)).domain)
    (ψ : (neumannRpow p (1 / 2)).domain) :
    ⟪(φ : intervalL2 0 p.l), neumannDeriv p ψ⟫_ℂ =
      -⟪dirichletDeriv p φ, (ψ : intervalZeroMeanL2 0 p.l p.hl)⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ)
    (inner_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D 0 p.l p.hl φ ψ)
  rw [inner_conj_symm, map_neg, inner_conj_symm] at h; exact neg_eq_iff_eq_neg.mp h.symm

/-- Variational pairing $\langle \varphi, A w \rangle = \langle \partial_x \varphi,
\partial_x w \rangle$ for $\varphi \in \mathrm{dom}(A^{1/2})$ and $w \in \mathrm{dom}(A)$. -/
theorem inner_dirichletOp_right (φ : (dirichletRpow p (1 / 2)).domain)
    (w : (dirichletOp p).domain) :
    ⟪(φ : intervalL2 0 p.l), dirichletOp p w⟫_ℂ =
      ⟪dirichletDeriv p φ, dirichletDeriv p ⟨(w : intervalL2 0 p.l),
        dirichletRpow_domain_le p (by norm_num)
          ((mem_dirichletOp_iff_rpow_one p _).mp w.2)⟩⟫_ℂ := by
  obtain ⟨_, hdw, hfac⟩ := dirichletLaplacian1D_eq_neg_neumannZeroMeanDeriv1D 0 p.l p.hl w
  rw [show dirichletOp p w = dirichletLaplacian1D 0 p.l p.hl w from rfl, hfac, inner_neg_right,
    inner_neumannDeriv_right φ ⟨_, hdw⟩, neg_neg]

/-- Variational pairing $\langle \psi, A_* w \rangle = \langle A_*^{1/2} \psi, A_*^{1/2} w \rangle$
for $\psi \in \mathrm{dom}(A_*^{1/2})$ and $w \in \mathrm{dom}(A_*)$. -/
theorem inner_neumannOp_right (ψ : (neumannRpow p (1 / 2)).domain)
    (w : (neumannOp p).domain) :
    ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl), neumannOp p w⟫_ℂ =
      ⟪neumannRpow p (1 / 2) ψ, neumannRpow p (1 / 2) ⟨(w : intervalZeroMeanL2 0 p.l p.hl),
        neumannRpow_domain_le p (by norm_num) ((mem_neumannOp_iff_rpow_one p _).mp w.2)⟩⟫_ℂ := by
  obtain ⟨_, hdw, hfac⟩ := neumannZeroMeanLaplacian1D_eq_neg_dirichletDeriv1D 0 p.l p.hl w
  rw [show neumannOp p w = neumannZeroMeanLaplacian1D 0 p.l p.hl w from rfl, hfac, inner_neg_right,
    inner_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D 0 p.l p.hl ⟨_, hdw⟩ ψ, neg_neg,
    ← inner_neumannZeroMeanDeriv1D 0 p.l p.hl]

/-- Spectral splitting $\langle A_*^{1/2} \psi, A_*^{1/2} A_*^{\sigma - 1} v \rangle =
\langle A_*^{\sigma/2} \psi, A_*^{\sigma/2} v \rangle$ for $\sigma \le 1$. -/
theorem inner_neumannHalf_rpow_sub_one {σ : ℝ} (hσ : σ ≤ 1)
    (ψ v : (neumannRpow p (1 / 2)).domain) :
    ∃ hmem : neumannRpow p (σ - 1)
        ⟨(v : intervalZeroMeanL2 0 p.l p.hl), neumannRpow_domain_le p (by linarith) v.2⟩ ∈
          (neumannRpow p (1 / 2)).domain,
      ⟪neumannRpow p (1 / 2) ψ, neumannRpow p (1 / 2) ⟨_, hmem⟩⟫_ℂ =
        ⟪neumannRpow p (σ / 2) ⟨(ψ : _), neumannRpow_domain_le p (by linarith) ψ.2⟩,
          neumannRpow p (σ / 2) ⟨(v : _), neumannRpow_domain_le p (by linarith) v.2⟩⟫_ℂ := by
  have hv_add : (v : intervalZeroMeanL2 0 p.l p.hl) ∈
      (neumannRpow p (1 / 2 + (σ - 1))).domain := neumannRpow_domain_le p (by linarith) v.2
  have hmem := LinearPMap.rpow_rpow_mem_domain_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
    (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) (1 / 2) (σ - 1)
    ⟨(v : _), neumannRpow_domain_le p (by linarith) v.2⟩ hv_add
  refine ⟨hmem, ?_⟩
  rw [LinearPMap.rpow_rpow_apply_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
    (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) (1 / 2) (σ - 1)
    ⟨(v : _), neumannRpow_domain_le p (by linarith) v.2⟩ hv_add]
  exact LinearPMap.inner_rpow_rpow_eq_of_add_eq_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 p.l p.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 p.l p.hl) (spectralGap_pos p)
    (spectralGap_neumannZeroMeanLaplacian1D 0 p.l p.hl) (by ring) ψ
    (neumannRpow_domain_le p (by linarith) ψ.2) ⟨(v : _), hv_add⟩
    (neumannRpow_domain_le p (by linarith) v.2)

private lemma inner_shear_right {ρ : ℝ} (hρ : ρ ≠ 0) (κ γ cm : ℂ)
    (u uDot : (dirichletRpow p (1 / 2)).domain) (v vDot : (neumannRpow p (1 / 2)).domain)
    (ymu : intervalL2 0 p.l)
    (hcomb : κ • (u : intervalL2 0 p.l) + γ • (uDot : intervalL2 0 p.l) ∈ (dirichletOp p).domain)
    (φ : (dirichletRpow p (1 / 2)).domain) :
    (ρ : ℂ) * ⟪(φ : intervalL2 0 p.l), shearAccel p (ρ : ℂ)⁻¹ κ γ cm hcomb v vDot ymu⟫_ℂ =
      -κ * ⟪dirichletDeriv p φ, dirichletDeriv p u - v⟫_ℂ -
      γ * ⟪dirichletDeriv p φ, dirichletDeriv p uDot - vDot⟫_ℂ +
      cm * ⟪(φ : intervalL2 0 p.l), ymu⟫_ℂ := by
  rw [shearAccel, inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ), one_mul]
  simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right]
  rw [inner_dirichletOp_right, inner_neumannDeriv_right, inner_neumannDeriv_right,
    dom_add_eq _ (Submodule.smul_mem _ κ u.2) (Submodule.smul_mem _ γ uDot.2) rfl,
    (dirichletDeriv p).map_add, dom_smul_eq κ _ u.2 rfl, dom_smul_eq γ _ uDot.2 rfl,
    (dirichletDeriv p).map_smul, (dirichletDeriv p).map_smul]
  simp only [inner_add_right, inner_smul_right]; ring

private lemma inner_rot_right {σ : ℝ} (hσ : σ ≤ 1) {ρ : ℝ} (hρ : ρ ≠ 0) (b γr κ γs : ℂ)
    (v vDot : (neumannRpow p (1 / 2)).domain)
    (hvσ : (vDot : intervalZeroMeanL2 0 p.l p.hl) ∈ (neumannRpow p (σ - 1)).domain)
    (hcomb : b • (v : intervalZeroMeanL2 0 p.l p.hl) +
      γr • neumannRpow p (σ - 1) ⟨vDot, hvσ⟩ ∈ (neumannOp p).domain)
    (strain : intervalZeroMeanL2 0 p.l p.hl) (uDot : (dirichletRpow p (1 / 2)).domain)
    (ψ : (neumannRpow p (1 / 2)).domain) :
    (ρ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl),
        rotAccel p σ (ρ : ℂ)⁻¹ b γr κ γs hvσ hcomb strain uDot⟫_ℂ =
      -b * ⟪neumannRpow p (1 / 2) ψ, neumannRpow p (1 / 2) v⟫_ℂ -
      γr * ⟪neumannRpow p (σ / 2) ⟨(ψ : _), neumannRpow_domain_le p (by linarith) ψ.2⟩,
        neumannRpow p (σ / 2) ⟨(vDot : _), neumannRpow_domain_le p (by linarith) vDot.2⟩⟫_ℂ +
      κ * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl), strain⟫_ℂ +
      γs * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl), dirichletDeriv p uDot - vDot⟫_ℂ := by
  rw [rotAccel, inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ), one_mul]
  simp only [inner_add_right, inner_neg_right, inner_smul_right]; rw [inner_neumannOp_right]
  obtain ⟨hmem, hsplit⟩ := inner_neumannHalf_rpow_sub_one hσ ψ vDot
  rw [dom_add_eq _ (Submodule.smul_mem _ b v.2) (Submodule.smul_mem _ γr hmem) rfl,
    (neumannRpow p (1 / 2)).map_add, dom_smul_eq b _ v.2 rfl, dom_smul_eq γr _ hmem rfl,
    (neumannRpow p (1 / 2)).map_smul, (neumannRpow p (1 / 2)).map_smul,
    inner_add_right, inner_smul_right, inner_smul_right, hsplit]; ring

/-- Variational pairing of $(\mathbb{B} U)_{\tilde{u}}$ against
$\varphi \in \mathrm{dom}(A^{1/2})$. -/
theorem inner_dwcntOperator_uDot_right (U : (dwcntOperator p α β).domain)
    (φ : (dirichletRpow p (1 / 2)).domain) :
    (p.ρ₁ : ℂ) * ⟪(φ : intervalL2 0 p.l), (dwcntOperator p α β U).uDot⟫_ℂ =
      -(p.κ₁ : ℂ) * ⟪dirichletDeriv p φ, uxMinusV p U.1⟫_ℂ -
      (p.γ₁ : ℂ) * ⟪dirichletDeriv p φ,
        dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ - U.1.vDot⟫_ℂ +
      (p.m : ℂ) * ⟪(φ : intervalL2 0 p.l), yMinusU p U.1⟫_ℂ := by
  rw [uxMinusV_apply]
  exact inner_shear_right p.hρ₁.ne' (p.κ₁ : ℂ) (p.γ₁ : ℂ) (p.m : ℂ) U.1.u
    ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ U.1.v ⟨U.1.vDot, dwcntOperator_vDot_mem U⟩
    (yMinusU p U.1) (dwcntOperator_u_comb_mem U) φ

/-- Variational pairing of $(\mathbb{B} U)_{\tilde{v}}$ against
$\psi \in \mathrm{dom}(A_*^{1/2})$ when $\alpha \le 1$. -/
theorem inner_dwcntOperator_vDot_right (hα : α ≤ 1) (U : (dwcntOperator p α β).domain)
    (ψ : (neumannRpow p (1 / 2)).domain) :
    (p.ρ₂ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl), (dwcntOperator p α β U).vDot⟫_ℂ =
      -(p.b₁ : ℂ) * ⟪neumannRpow p (1 / 2) ψ, neumannRpow p (1 / 2) U.1.v⟫_ℂ -
      (p.γ₂ : ℂ) * ⟪neumannRpow p (α / 2)
          ⟨(ψ : _), neumannRpow_domain_le p (by linarith) ψ.2⟩,
        neumannRpow p (α / 2)
          ⟨U.1.vDot, neumannRpow_domain_le p (by linarith) (dwcntOperator_vDot_mem U)⟩⟫_ℂ +
      (p.κ₁ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl), uxMinusV p U.1⟫_ℂ +
      (p.γ₁ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl),
        dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ - U.1.vDot⟫_ℂ :=
  inner_rot_right hα p.hρ₂.ne' (p.b₁ : ℂ) (p.γ₂ : ℂ) (p.κ₁ : ℂ) (p.γ₁ : ℂ) U.1.v
    ⟨U.1.vDot, dwcntOperator_vDot_mem U⟩ (dwcntOperator_vDot_mem_sub_one U)
    (dwcntOperator_v_comb_mem U) (uxMinusV p U.1) ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ ψ

/-- Variational pairing of $(\mathbb{B} U)_{\tilde{y}}$ against
$\varphi \in \mathrm{dom}(A^{1/2})$. -/
theorem inner_dwcntOperator_yDot_right (U : (dwcntOperator p α β).domain)
    (φ : (dirichletRpow p (1 / 2)).domain) :
    (p.ρ₃ : ℂ) * ⟪(φ : intervalL2 0 p.l), (dwcntOperator p α β U).yDot⟫_ℂ =
      -(p.κ₂ : ℂ) * ⟪dirichletDeriv p φ, yxMinusZ p U.1⟫_ℂ -
      (p.γ₃ : ℂ) * ⟪dirichletDeriv p φ,
        dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ - U.1.zDot⟫_ℂ -
      (p.m : ℂ) * ⟪(φ : intervalL2 0 p.l), yMinusU p U.1⟫_ℂ := by
  rw [yxMinusZ_apply, sub_eq_add_neg, ← neg_mul]
  exact inner_shear_right p.hρ₃.ne' (p.κ₂ : ℂ) (p.γ₃ : ℂ) (-(p.m : ℂ)) U.1.y
    ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ U.1.z ⟨U.1.zDot, dwcntOperator_zDot_mem U⟩
    (yMinusU p U.1) (dwcntOperator_y_comb_mem U) φ

/-- Variational pairing of $(\mathbb{B} U)_{\tilde{z}}$ against
$\psi \in \mathrm{dom}(A_*^{1/2})$ when $\beta \le 1$. -/
theorem inner_dwcntOperator_zDot_right (hβ : β ≤ 1) (U : (dwcntOperator p α β).domain)
    (ψ : (neumannRpow p (1 / 2)).domain) :
    (p.ρ₄ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl), (dwcntOperator p α β U).zDot⟫_ℂ =
      -(p.b₂ : ℂ) * ⟪neumannRpow p (1 / 2) ψ, neumannRpow p (1 / 2) U.1.z⟫_ℂ -
      (p.γ₄ : ℂ) * ⟪neumannRpow p (β / 2)
          ⟨(ψ : _), neumannRpow_domain_le p (by linarith) ψ.2⟩,
        neumannRpow p (β / 2)
          ⟨U.1.zDot, neumannRpow_domain_le p (by linarith) (dwcntOperator_zDot_mem U)⟩⟫_ℂ +
      (p.κ₂ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl), yxMinusZ p U.1⟫_ℂ +
      (p.γ₃ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 p.l p.hl),
        dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ - U.1.zDot⟫_ℂ :=
  inner_rot_right hβ p.hρ₄.ne' (p.b₂ : ℂ) (p.γ₄ : ℂ) (p.κ₂ : ℂ) (p.γ₃ : ℂ) U.1.z
    ⟨U.1.zDot, dwcntOperator_zDot_mem U⟩ (dwcntOperator_zDot_mem_sub_one U)
    (dwcntOperator_z_comb_mem U) (yxMinusZ p U.1) ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ ψ

end OperatorAPI

/-! ### 3. Density of `dom(dwcntOperator)` in `EnergyPhaseSpace` -/

private def fourierApprox (p : NanotubeCoefficients) (U : EnergyPhaseSpace p) (N : ℕ) :
    EnergyPhaseSpace p where
  u := ⟨fourierTrunc (dirichletEigenbasis p) U.u.1 N,
    sineFourierTrunc_mem_rpow_domain 0 p.l p.hl (1 / 2) _ N⟩
  uDot := fourierTrunc (dirichletEigenbasis p) U.uDot N
  v := ⟨fourierTrunc (neumannEigenbasis p) U.v.1 N,
    cosineFourierTrunc_mem_rpow_domain 0 p.l p.hl (1 / 2) _ N⟩
  vDot := fourierTrunc (neumannEigenbasis p) U.vDot N
  y := ⟨fourierTrunc (dirichletEigenbasis p) U.y.1 N,
    sineFourierTrunc_mem_rpow_domain 0 p.l p.hl (1 / 2) _ N⟩
  yDot := fourierTrunc (dirichletEigenbasis p) U.yDot N
  z := ⟨fourierTrunc (neumannEigenbasis p) U.z.1 N,
    cosineFourierTrunc_mem_rpow_domain 0 p.l p.hl (1 / 2) _ N⟩
  zDot := fourierTrunc (neumannEigenbasis p) U.zDot N

/-- The domain of `dwcntOperator p α β` is dense in `EnergyPhaseSpace p` for all
$\alpha, \beta \in \mathbb{R}$. -/
theorem dense_dwcntOperator_domain (p : NanotubeCoefficients) (α β : ℝ) :
    Dense ((dwcntOperator p α β).domain : Set (EnergyPhaseSpace p)) := by
  intro U
  have hmem (N : ℕ) : fourierApprox p U N ∈ (dwcntOperator p α β).domain :=
    mem_dwcntOperator_domain_of_smooth
      ((mem_dirichletOp_iff_rpow_one p _).mpr (sineFourierTrunc_mem_rpow_domain 0 p.l p.hl 1 _ N))
      ((mem_dirichletOp_iff_rpow_one p _).mpr (sineFourierTrunc_mem_rpow_domain 0 p.l p.hl 1 _ N))
      ((mem_neumannOp_iff_rpow_one p _).mpr (cosineFourierTrunc_mem_rpow_domain 0 p.l p.hl 1 _ N))
      (cosineFourierTrunc_mem_rpow_domain 0 p.l p.hl (1 / 2) _ N)
      (cosineFourierTrunc_mem_rpow_domain 0 p.l p.hl α _ N)
      ((mem_dirichletOp_iff_rpow_one p _).mpr (sineFourierTrunc_mem_rpow_domain 0 p.l p.hl 1 _ N))
      ((mem_dirichletOp_iff_rpow_one p _).mpr (sineFourierTrunc_mem_rpow_domain 0 p.l p.hl 1 _ N))
      ((mem_neumannOp_iff_rpow_one p _).mpr (cosineFourierTrunc_mem_rpow_domain 0 p.l p.hl 1 _ N))
      (cosineFourierTrunc_mem_rpow_domain 0 p.l p.hl (1 / 2) _ N)
      (cosineFourierTrunc_mem_rpow_domain 0 p.l p.hl β _ N)
  have ht_l2 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (e : HilbertBasis ℕ ℂ H) (x : H) :
      Tendsto (fun N ↦ ‖fourierTrunc e x N - x‖ ^ 2) atTop (𝓝 0) := by
    have ht : Tendsto (fun N ↦ fourierTrunc e x N) atTop (𝓝 x) := by
      simp only [fourierTrunc_def]; exact (e.hasSum_repr x).tendsto_sum_nat
    simpa only [zero_pow two_ne_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp ht).pow 2
  have ht_sin (w : (dirichletRpow p (1 / 2)).domain) : Tendsto (fun N ↦ ‖dirichletDeriv p
      (⟨fourierTrunc (dirichletEigenbasis p) w.1 N,
        sineFourierTrunc_mem_rpow_domain 0 p.l p.hl (1 / 2) _ N⟩ - w)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using ((tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_sineFourierTrunc_rpow_half 0 p.l p.hl w).2).pow 2).congr fun N ↦ by
      rw [norm_dirichletDeriv1D 0 p.l p.hl, (dirichletRpow p (1 / 2)).map_sub]
  have ht_cos (w : (neumannRpow p (1 / 2)).domain) : Tendsto (fun N ↦ ‖neumannDeriv p
      (⟨fourierTrunc (neumannEigenbasis p) w.1 N,
        cosineFourierTrunc_mem_rpow_domain 0 p.l p.hl (1 / 2) _ N⟩ - w)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using ((tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_cosineFourierTrunc_rpow_half 0 p.l p.hl w).2).pow 2).congr fun N ↦ by
      rw [norm_neumannZeroMeanDeriv1D 0 p.l p.hl, (neumannRpow p (1 / 2)).map_sub]
  refine mem_closure_of_tendsto (b := atTop) ?_ (Filter.Eventually.of_forall hmem)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (ht_l2 (dirichletEigenbasis p) U.uDot).const_mul p.ρ₁
  have h2 := (ht_l2 (neumannEigenbasis p) U.vDot).const_mul p.ρ₂
  have h3 := (ht_l2 (dirichletEigenbasis p) U.yDot).const_mul p.ρ₃
  have h4 := (ht_l2 (neumannEigenbasis p) U.zDot).const_mul p.ρ₄
  have h5 := (ht_sin U.u).const_mul (2 * p.κ₁ + 4 * p.m * (p.l / Real.pi) ^ 2)
  have h6 := (ht_sin U.y).const_mul (2 * p.κ₂ + 4 * p.m * (p.l / Real.pi) ^ 2)
  have h7 := (ht_cos U.v).const_mul (p.b₁ + 2 * p.κ₁ * (p.l / Real.pi) ^ 2)
  have h8 := (ht_cos U.z).const_mul (p.b₂ + 2 * p.κ₂ * (p.l / Real.pi) ^ 2)
  have hbound := ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8
  simp only [mul_zero, add_zero] at hbound
  have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ sq_nonneg _) (fun N ↦ by
      have hle := norm_sq_le_components (fourierApprox p U N - U)
      simp only [sub_u, sub_v, sub_y, sub_z, sub_uDot, sub_vDot, sub_yDot, sub_zDot] at hle
      exact hle)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-! ### 4. Exact Dissipativity Identity -/

private lemma re_ofReal_mul_sub_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℝ) (x y : E) : ((c : ℂ) * (⟪x, y⟫_ℂ - ⟪y, x⟫_ℂ)).re = 0 := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, ← inner_conj_symm x y, Complex.conj_re, sub_self, mul_zero]
private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

/-- Exact energy dissipation identity for `dwcntOperator p α β` when $\alpha, \beta \in [0, 1]$. -/
theorem re_inner_dwcntOperator (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (U : (dwcntOperator p α β).domain) :
    (⟪dwcntOperator p α β U, (U : EnergyPhaseSpace p)⟫_ℂ).re =
      -p.γ₁ * ‖dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ - U.1.vDot‖ ^ 2 -
      p.γ₂ * ‖neumannRpow p (α / 2)
        ⟨U.1.vDot, neumannRpow_domain_le p (by linarith [hα.2])
          (dwcntOperator_vDot_mem U)⟩‖ ^ 2 -
      p.γ₃ * ‖dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ - U.1.zDot‖ ^ 2 -
      p.γ₄ * ‖neumannRpow p (β / 2)
        ⟨U.1.zDot, neumannRpow_domain_le p (by linarith [hβ.2])
          (dwcntOperator_zDot_mem U)⟩‖ ^ 2 := by
  rw [← inner_conj_symm (dwcntOperator p α β U) (U : EnergyPhaseSpace p), Complex.conj_re]
  let duv := dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ - U.1.vDot
  let dyz := dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ - U.1.zDot
  let vα := neumannRpow p (α / 2)
    ⟨U.1.vDot, neumannRpow_domain_le p (by linarith [hα.2]) (dwcntOperator_vDot_mem U)⟩
  let zβ := neumannRpow p (β / 2)
    ⟨U.1.zDot, neumannRpow_domain_le p (by linarith [hβ.2]) (dwcntOperator_zDot_mem U)⟩
  have hUB : ⟪U.1, dwcntOperator p α β U⟫_ℂ =
      -((p.γ₁ : ℂ) * ⟪duv, duv⟫_ℂ) - (p.γ₂ : ℂ) * ⟪vα, vα⟫_ℂ -
      (p.γ₃ : ℂ) * ⟪dyz, dyz⟫_ℂ - (p.γ₄ : ℂ) * ⟪zβ, zβ⟫_ℂ +
      (p.κ₁ : ℂ) * (⟪uxMinusV p U.1, duv⟫_ℂ - ⟪duv, uxMinusV p U.1⟫_ℂ) +
      (p.κ₂ : ℂ) * (⟪yxMinusZ p U.1, dyz⟫_ℂ - ⟪dyz, yxMinusZ p U.1⟫_ℂ) +
      (p.m : ℂ) * (⟪yMinusU p U.1, U.1.yDot - U.1.uDot⟫_ℂ -
        ⟪U.1.yDot - U.1.uDot, yMinusU p U.1⟫_ℂ) +
      (p.b₁ : ℂ) * (⟪neumannRpow p (1 / 2) U.1.v,
          neumannRpow p (1 / 2) ⟨U.1.vDot, dwcntOperator_vDot_mem U⟩⟫_ℂ -
        ⟪neumannRpow p (1 / 2) ⟨U.1.vDot, dwcntOperator_vDot_mem U⟩,
          neumannRpow p (1 / 2) U.1.v⟫_ℂ) +
      (p.b₂ : ℂ) * (⟪neumannRpow p (1 / 2) U.1.z,
          neumannRpow p (1 / 2) ⟨U.1.zDot, dwcntOperator_zDot_mem U⟩⟫_ℂ -
        ⟪neumannRpow p (1 / 2) ⟨U.1.zDot, dwcntOperator_zDot_mem U⟩,
          neumannRpow p (1 / 2) U.1.z⟫_ℂ) := by
    rw [inner_eq]
    have h1 := inner_dwcntOperator_uDot_right U ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩
    have h2 := inner_dwcntOperator_vDot_right hα.2 U ⟨U.1.vDot, dwcntOperator_vDot_mem U⟩
    have h3 := inner_dwcntOperator_yDot_right U ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩
    have h4 := inner_dwcntOperator_zDot_right hβ.2 U ⟨U.1.zDot, dwcntOperator_zDot_mem U⟩
    dsimp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]
    simp only [uxMinusV_apply, yxMinusZ_apply, yMinusU_apply, dwcntOperator_apply_u,
      dwcntOperator_apply_v, dwcntOperator_apply_y, dwcntOperator_apply_z, duv, dyz, vα, zβ,
      inner_sub_left, inner_sub_right]; ring
  rw [hUB]
  simp only [Complex.add_re, re_ofReal_mul_sub_swap, add_zero]
  simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, re_inner_self_eq_norm_sq]; ring

/-- Nonpositivity of $\mathrm{Re}\,\langle \mathbb{B} U, U \rangle_{\mathcal{H}} \le 0$ for
$\alpha, \beta \in [0, 1]$. -/
theorem re_inner_dwcntOperator_nonpos (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (U : (dwcntOperator p α β).domain) :
    (⟪dwcntOperator p α β U, (U : EnergyPhaseSpace p)⟫_ℂ).re ≤ 0 := by
  rw [re_inner_dwcntOperator p hα hβ U]
  linarith [mul_nonneg p.hγ₁.le
      (sq_nonneg ‖dirichletDeriv p ⟨U.1.uDot, dwcntOperator_uDot_mem U⟩ - U.1.vDot‖),
    mul_nonneg p.hγ₂.le (sq_nonneg ‖neumannRpow p (α / 2)
      ⟨U.1.vDot, neumannRpow_domain_le p (by linarith [hα.2]) (dwcntOperator_vDot_mem U)⟩‖),
    mul_nonneg p.hγ₃.le
      (sq_nonneg ‖dirichletDeriv p ⟨U.1.yDot, dwcntOperator_yDot_mem U⟩ - U.1.zDot‖),
    mul_nonneg p.hγ₄.le (sq_nonneg ‖neumannRpow p (β / 2)
      ⟨U.1.zDot, neumannRpow_domain_le p (by linarith [hβ.2]) (dwcntOperator_zDot_mem U)⟩‖)]

/-- Real-restricted dissipativity of `dwcntOperator p α β` when $\alpha, \beta \in [0, 1]$. -/
theorem isDissipative_dwcntOperator (p : NanotubeCoefficients) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    IsDissipative ((dwcntOperator p α β).restrictScalars ℝ) :=
  (LinearPMap.isDissipative_restrictScalars_iff_re_inner_nonpos _).mpr
    (re_inner_dwcntOperator_nonpos p hα hβ)

end Papers.arxiv_2510_09865
