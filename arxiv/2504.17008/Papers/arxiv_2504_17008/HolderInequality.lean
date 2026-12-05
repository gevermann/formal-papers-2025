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

public import Papers.arxiv_2504_17008.RelatedDivergences

import Mathlib.Analysis.MeanInequalities

/-!
# Measure-Theoretic Hölder Inequality, Two-Set Step Functions, and Hölder Divergence Nonnegativity

This module provides the measure-theoretic Hölder inequality and a.e.-proportionality equality
characterization on $\mathcal{F}_\gamma(\nu)$, nonnegativity and strict properness of the Hölder
divergence (Definition 4), two-set step-function constructions used in Appendix A and Sections 4–5,
and disjoint equal-measure set witnesses on Euclidean spaces $\mathbb{R}$ and $\mathbb{R}^d$.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_17008

/-! ### Measure-theoretic Hölder inequality and equality characterization -/

section HolderInequality

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Pointwise identity
$(a^{1+\gamma})^{\frac{1}{1+\gamma}} (b^{1+\gamma})^{\frac{\gamma}{1+\gamma}} = a b^\gamma$ for
$a, b \ge 0$ and $\gamma > 0$. -/
theorem rpow_one_add_rpow_inv_mul {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ (1 + γ)) ^ (1 / (1 + γ)) * (b ^ (1 + γ)) ^ (γ / (1 + γ)) = a * b ^ γ := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  rw [← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_one_div_cancel h1γ,
    mul_div_cancel₀ γ h1γ, Real.rpow_one]

/-- Pointwise weighted AM–GM bound for normalized $(1+\gamma)$-powers. -/
theorem div_rpow_mul_rpow_le_weighted_sum {γ G F a b : ℝ} (hγ : 0 < γ) (hG : 0 < G) (hF : 0 < F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * b ^ γ) / (G ^ (1 / (1 + γ)) * F ^ (γ / (1 + γ))) ≤
      (1 / (1 + γ)) * (a ^ (1 + γ) / G) + (γ / (1 + γ)) * (b ^ (1 + γ) / F) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hw : 1 / (1 + γ) + γ / (1 + γ) = 1 := by rw [← add_div, div_self h1γ.ne']
  have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one h1γ.le)
    (div_nonneg hγ.le h1γ.le) (div_nonneg (Real.rpow_nonneg ha (1 + γ)) hG.le)
    (div_nonneg (Real.rpow_nonneg hb (1 + γ)) hF.le) hw
  have hlhs : (a ^ (1 + γ) / G) ^ (1 / (1 + γ)) * (b ^ (1 + γ) / F) ^ (γ / (1 + γ)) =
      (a * b ^ γ) / (G ^ (1 / (1 + γ)) * F ^ (γ / (1 + γ))) := by
    rw [Real.div_rpow (Real.rpow_nonneg ha _) hG.le,
      Real.div_rpow (Real.rpow_nonneg hb _) hF.le,
      div_mul_div_comm, rpow_one_add_rpow_inv_mul hγ ha hb]
  rwa [hlhs] at hgm

/-- Pointwise weighted AM–GM equality criterion for normalized $(1+\gamma)$-powers. -/
theorem div_rpow_mul_rpow_eq_weighted_sum_iff {γ G F a b : ℝ} (hγ : 0 < γ)
    (hG : 0 < G) (hF : 0 < F) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * b ^ γ) / (G ^ (1 / (1 + γ)) * F ^ (γ / (1 + γ))) =
      (1 / (1 + γ)) * (a ^ (1 + γ) / G) + (γ / (1 + γ)) * (b ^ (1 + γ) / F) ↔
      a ^ (1 + γ) / G = b ^ (1 + γ) / F := by
  have h1γ : 0 < 1 + γ := by linarith
  have hw : 1 / (1 + γ) + γ / (1 + γ) = 1 := by rw [← add_div, div_self h1γ.ne']
  have hlhs : (a ^ (1 + γ) / G) ^ (1 / (1 + γ)) * (b ^ (1 + γ) / F) ^ (γ / (1 + γ)) =
      (a * b ^ γ) / (G ^ (1 / (1 + γ)) * F ^ (γ / (1 + γ))) := by
    rw [Real.div_rpow (Real.rpow_nonneg ha _) hG.le,
      Real.div_rpow (Real.rpow_nonneg hb _) hF.le,
      div_mul_div_comm, rpow_one_add_rpow_inv_mul hγ ha hb]
  rw [← hlhs]
  exact Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos (div_pos one_pos h1γ) (div_pos hγ h1γ)
    (div_nonneg (Real.rpow_nonneg ha (1 + γ)) hG.le)
    (div_nonneg (Real.rpow_nonneg hb (1 + γ)) hF.le) hw

/-- For $\gamma > 0$ and $g, f \in \mathcal{F}_\gamma(\nu)$, $x \mapsto g(x) f(x)^\gamma$ is
$\nu$-integrable. -/
theorem integrable_mul_rpow_of_powerIntegrableClass {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ) :
    Integrable (fun x ↦ g x * f x ^ γ) ν := by
  have hG : 0 < powerIntegral ν γ g := powerIntegral_pos hg
  have hF : 0 < powerIntegral ν γ f := powerIntegral_pos hf
  set C : ℝ := (powerIntegral ν γ g) ^ (1 / (1 + γ)) * (powerIntegral ν γ f) ^ (γ / (1 + γ))
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hG _) (Real.rpow_pos_of_pos hF _)
  have hdom : Integrable (fun x ↦ C * ((1 / (1 + γ)) * (g x ^ (1 + γ) / powerIntegral ν γ g) +
      (γ / (1 + γ)) * (f x ^ (1 + γ) / powerIntegral ν γ f))) ν :=
    (((hg.2.div_const _).const_mul _).add ((hf.2.div_const _).const_mul _)).const_mul C
  refine hdom.mono' (hg.1.1.mul (hf.1.1.pow_const γ)).aestronglyMeasurable ?_
  filter_upwards [hg.1.2.1, hf.1.2.1] with x hxg hxf
  rw [Real.norm_of_nonneg (mul_nonneg hxg (Real.rpow_nonneg hxf γ))]
  have hle := div_rpow_mul_rpow_le_weighted_sum hγ hG hF hxg hxf
  rw [div_le_iff₀ hC] at hle; linarith

/-- For $\gamma \ge 0$ and $\nu$-a.e. nonnegative $g, f$, $\langle g f^\gamma \rangle \ge 0$. -/
theorem crossPowerIntegral_nonneg {γ : ℝ} {g f : X → ℝ}
    (hg : ∀ᵐ x ∂ν, 0 ≤ g x) (hf : ∀ᵐ x ∂ν, 0 ≤ f x) :
    0 ≤ crossPowerIntegral ν γ g f := by
  rw [crossPowerIntegral_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hg, hf] with x hxg hxf
  exact mul_nonneg hxg (Real.rpow_nonneg hxf γ)

private lemma integral_weighted_powerIntegral_eq_one {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ) :
    (∫ x, ((1 / (1 + γ)) * (g x ^ (1 + γ) / powerIntegral ν γ g) +
      (γ / (1 + γ)) * (f x ^ (1 + γ) / powerIntegral ν γ f)) ∂ν) = 1 := by
  have hG : 0 < powerIntegral ν γ g := powerIntegral_pos hg
  have hF : 0 < powerIntegral ν γ f := powerIntegral_pos hf
  have h1γ : 1 + γ ≠ 0 := by linarith
  rw [integral_add ((hg.2.div_const _).const_mul _) ((hf.2.div_const _).const_mul _),
    integral_const_mul, integral_const_mul, integral_div, integral_div,
    ← powerIntegral_def ν γ g, ← powerIntegral_def ν γ f,
    div_self hG.ne', div_self hF.ne', mul_one, mul_one, ← add_div, div_self h1γ]

/-- **Hölder's inequality for $\mathcal{F}_\gamma(\nu)$**:
for $\gamma > 0$ and $g, f \in \mathcal{F}_\gamma(\nu)$,
$\langle g f^\gamma \rangle \le \langle g^{1+\gamma} \rangle^{\frac{1}{1+\gamma}}
\langle f^{1+\gamma} \rangle^{\frac{\gamma}{1+\gamma}}$. -/
theorem crossPowerIntegral_le_rpow_mul_rpow {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ) :
    crossPowerIntegral ν γ g f ≤
      (powerIntegral ν γ g) ^ (1 / (1 + γ)) * (powerIntegral ν γ f) ^ (γ / (1 + γ)) := by
  have hG : 0 < powerIntegral ν γ g := powerIntegral_pos hg
  have hF : 0 < powerIntegral ν γ f := powerIntegral_pos hf
  set G := powerIntegral ν γ g; set F := powerIntegral ν γ f
  set C := G ^ (1 / (1 + γ)) * F ^ (γ / (1 + γ))
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hG _) (Real.rpow_pos_of_pos hF _)
  have hint_lhs : Integrable (fun x ↦ (g x * f x ^ γ) / C) ν :=
    (integrable_mul_rpow_of_powerIntegrableClass hγ hg hf).div_const C
  have hint_rhs : Integrable (fun x ↦ (1 / (1 + γ)) * (g x ^ (1 + γ) / G) +
      (γ / (1 + γ)) * (f x ^ (1 + γ) / F)) ν :=
    ((hg.2.div_const G).const_mul (1 / (1 + γ))).add
      ((hf.2.div_const F).const_mul (γ / (1 + γ)))
  have hle : (∫ x, (g x * f x ^ γ) / C ∂ν) ≤
      ∫ x, ((1 / (1 + γ)) * (g x ^ (1 + γ) / G) + (γ / (1 + γ)) * (f x ^ (1 + γ) / F)) ∂ν := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hg.1.2.1, hf.1.2.1] with x hxg hxf
    exact div_rpow_mul_rpow_le_weighted_sum hγ hG hF hxg hxf
  rw [integral_div, ← crossPowerIntegral_def, integral_weighted_powerIntegral_eq_one hγ hg hf,
    div_le_iff₀ hC, one_mul] at hle
  exact hle

private lemma eq_rpow_mul_of_rpow_eq {γ c a b : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : a ^ (1 + γ) = c * b ^ (1 + γ)) : a = c ^ (1 / (1 + γ)) * b := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  have h1 : (a ^ (1 + γ)) ^ (1 / (1 + γ)) = a := by
    rw [← Real.rpow_mul ha, mul_one_div_cancel h1γ, Real.rpow_one]
  rw [← h1, h, Real.mul_rpow hc (Real.rpow_nonneg hb _), ← Real.rpow_mul hb,
    mul_one_div_cancel h1γ, Real.rpow_one]

/-- **Equality condition in Hölder's inequality for $\mathcal{F}_\gamma(\nu)$**:
for $\gamma > 0$ and $g, f \in \mathcal{F}_\gamma(\nu)$,
$\langle g f^\gamma \rangle = \langle g^{1+\gamma} \rangle^{\frac{1}{1+\gamma}}
\langle f^{1+\gamma} \rangle^{\frac{\gamma}{1+\gamma}}$ if and only if there exists $c > 0$ such
that $g(x)^{1+\gamma} = c f(x)^{1+\gamma}$ for $\nu$-a.e. $x$. -/
theorem crossPowerIntegral_eq_rpow_mul_rpow_iff {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ) :
    crossPowerIntegral ν γ g f =
        (powerIntegral ν γ g) ^ (1 / (1 + γ)) * (powerIntegral ν γ f) ^ (γ / (1 + γ)) ↔
      ∃ c : ℝ, 0 < c ∧ (fun x ↦ g x ^ (1 + γ)) =ᵐ[ν] fun x ↦ c * f x ^ (1 + γ) := by
  have hG : 0 < powerIntegral ν γ g := powerIntegral_pos hg
  have hF : 0 < powerIntegral ν γ f := powerIntegral_pos hf
  have h1γ : 0 < 1 + γ := by linarith
  set G := powerIntegral ν γ g; set F := powerIntegral ν γ f
  set C := G ^ (1 / (1 + γ)) * F ^ (γ / (1 + γ))
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hG _) (Real.rpow_pos_of_pos hF _)
  constructor
  · intro hEq
    refine ⟨G / F, div_pos hG hF, ?_⟩
    have hint_lhs : Integrable (fun x ↦ (g x * f x ^ γ) / C) ν :=
      (integrable_mul_rpow_of_powerIntegrableClass hγ hg hf).div_const C
    have hint_rhs : Integrable (fun x ↦ (1 / (1 + γ)) * (g x ^ (1 + γ) / G) +
        (γ / (1 + γ)) * (f x ^ (1 + γ) / F)) ν :=
      ((hg.2.div_const G).const_mul (1 / (1 + γ))).add
        ((hf.2.div_const F).const_mul (γ / (1 + γ)))
    have hdiff_nn : ∀ᵐ x ∂ν, 0 ≤ ((1 / (1 + γ)) * (g x ^ (1 + γ) / G) +
        (γ / (1 + γ)) * (f x ^ (1 + γ) / F)) - (g x * f x ^ γ) / C := by
      filter_upwards [hg.1.2.1, hf.1.2.1] with x hxg hxf
      exact sub_nonneg.2 (div_rpow_mul_rpow_le_weighted_sum hγ hG hF hxg hxf)
    have hint0 : (∫ x, (((1 / (1 + γ)) * (g x ^ (1 + γ) / G) +
        (γ / (1 + γ)) * (f x ^ (1 + γ) / F)) - (g x * f x ^ γ) / C) ∂ν) = 0 := by
      rw [integral_sub hint_rhs hint_lhs, integral_weighted_powerIntegral_eq_one hγ hg hf,
        integral_div, ← crossPowerIntegral_def, hEq, div_self hC.ne', sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hint_rhs.sub hint_lhs)).1 hint0
    filter_upwards [hae, hg.1.2.1, hf.1.2.1] with x hx hxg hxf
    have hpt := (div_rpow_mul_rpow_eq_weighted_sum_iff hγ hG hF hxg hxf).1 (sub_eq_zero.1 hx).symm
    rw [div_eq_iff hG.ne'] at hpt
    change g x ^ (1 + γ) = G / F * f x ^ (1 + γ)
    rw [hpt]; ring
  · rintro ⟨c, hc, hae⟩
    have hGF : G = c * F := by
      change (∫ x, g x ^ (1 + γ) ∂ν) = c * ∫ x, f x ^ (1 + γ) ∂ν
      rw [integral_congr_ae hae, integral_const_mul]
    have hgae : g =ᵐ[ν] fun x ↦ c ^ (1 / (1 + γ)) * f x := by
      filter_upwards [hae, hg.1.2.1, hf.1.2.1] with x hx hxg hxf
      exact eq_rpow_mul_of_rpow_eq hγ hc.le hxg hxf hx
    have hcross : crossPowerIntegral ν γ g f = c ^ (1 / (1 + γ)) * F := by
      rw [crossPowerIntegral_def]
      have hmul : (fun x ↦ g x * f x ^ γ) =ᵐ[ν] fun x ↦ c ^ (1 / (1 + γ)) * f x ^ (1 + γ) := by
        filter_upwards [hgae, hf.1.2.1] with x hx hxf
        change g x = c ^ (1 / (1 + γ)) * f x at hx
        rw [hx, mul_assoc]; congr 1
        have h1 : f x * f x ^ γ = f x ^ (1 : ℝ) * f x ^ γ := by rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add_of_nonneg hxf zero_le_one hγ.le]
      rw [integral_congr_ae hmul, integral_const_mul, ← powerIntegral_def]
    rw [hcross]; dsimp only [C]
    rw [hGF, Real.mul_rpow hc.le hF.le, mul_assoc,
      ← Real.rpow_add hF (1 / (1 + γ)) (γ / (1 + γ)),
      ← add_div, div_self h1γ.ne', Real.rpow_one]

/-- If $g(x)^{1+\gamma} = c f(x)^{1+\gamma}$ for $\nu$-a.e. $x$ with $\gamma > 0$ and
$\langle g^{1+\gamma} \rangle = \langle f^{1+\gamma} \rangle$, then $g =ᵐ[ν] f$. -/
theorem ae_eq_of_rpow_ae_eq_const_mul_of_powerIntegral_eq {γ c : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ)
    (hae : (fun x ↦ g x ^ (1 + γ)) =ᵐ[ν] fun x ↦ c * f x ^ (1 + γ))
    (hEq : powerIntegral ν γ g = powerIntegral ν γ f) :
    g =ᵐ[ν] f := by
  have hF : 0 < powerIntegral ν γ f := powerIntegral_pos hf
  have hGF : powerIntegral ν γ g = c * powerIntegral ν γ f := by
    rw [powerIntegral_def, integral_congr_ae hae, integral_const_mul, ← powerIntegral_def]
  have hc1 : c = 1 := by nlinarith
  filter_upwards [hae, hg.1.2.1, hf.1.2.1] with x hx hxg hxf
  have h := eq_rpow_mul_of_rpow_eq hγ zero_le_one hxg hxf (by simpa [hc1] using hx)
  simpa using h

/-- If $g(x)^{1+\gamma} = c f(x)^{1+\gamma}$ for $\nu$-a.e. $x$ with $c > 0$ and $\gamma > 0$,
and $q, p \in \mathcal{P}_\gamma(\nu)$ are probability densities, then $q =ᵐ[ν] p$. -/
theorem ae_eq_of_rpow_ae_eq_const_mul_of_powerProbDistClass {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    {q p : X → ℝ} (hq : q ∈ PowerProbDistClass ν γ) (hp : p ∈ PowerProbDistClass ν γ)
    (hae : (fun x ↦ q x ^ (1 + γ)) =ᵐ[ν] fun x ↦ c * p x ^ (1 + γ)) :
    q =ᵐ[ν] p := by
  have hq_ae : q =ᵐ[ν] fun x ↦ c ^ (1 / (1 + γ)) * p x := by
    filter_upwards [hae, hq.1.1.2.1, hp.1.1.2.1] with x hx hxq hxp
    exact eq_rpow_mul_of_rpow_eq hγ hc.le hxq hxp hx
  have hint : expectIntegral ν q = c ^ (1 / (1 + γ)) * expectIntegral ν p := by
    rw [expectIntegral_def, integral_congr_ae hq_ae, integral_const_mul, ← expectIntegral_def]
  rw [hq.2, hp.2, mul_one] at hint
  filter_upwards [hq_ae] with x hx
  change q x = c ^ (1 / (1 + γ)) * p x at hx
  rw [hx, ← hint, one_mul]

/-- **Nonnegativity of the Hölder divergence (Definition 4)**:
for $\gamma > 0$, `IsHolderGenerator γ η`, and all $g, f \in \mathcal{F}_\gamma(\nu)$ (including
when $\langle g f^\gamma \rangle = 0$), $D_{\eta, \gamma}(g, f) \ge 0$. -/
theorem holderDivergence_nonneg {η : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hη : IsHolderGenerator γ η)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ) :
    0 ≤ holderDivergence ν η γ g f := by
  have hG : 0 < powerIntegral ν γ g := powerIntegral_pos hg
  have hF : 0 < powerIntegral ν γ f := powerIntegral_pos hf
  have hC_nn : 0 ≤ crossPowerIntegral ν γ g f := crossPowerIntegral_nonneg hg.1.2.1 hf.1.2.1
  have h1γ : 0 < 1 + γ := by linarith
  rw [holderDivergence_of_pos ν η hγ]
  have hstep1 : - (crossPowerIntegral ν γ g f / powerIntegral ν γ f) ^ (1 + γ) *
      powerIntegral ν γ f ≤
      η (crossPowerIntegral ν γ g f / powerIntegral ν γ f) * powerIntegral ν γ f :=
    mul_le_mul_of_nonneg_right (hη.2 _ (div_nonneg hC_nn hF.le)) hF.le
  have hstep2 : (crossPowerIntegral ν γ g f / powerIntegral ν γ f) ^ (1 + γ) *
      powerIntegral ν γ f ≤ powerIntegral ν γ g := by
    have hholder := crossPowerIntegral_le_rpow_mul_rpow hγ hg hf
    have hpow := Real.rpow_le_rpow hC_nn hholder h1γ.le
    rw [Real.mul_rpow (Real.rpow_nonneg hG.le _) (Real.rpow_nonneg hF.le _),
      ← Real.rpow_mul hG.le, ← Real.rpow_mul hF.le,
      one_div_mul_cancel h1γ.ne', div_mul_cancel₀ γ h1γ.ne', Real.rpow_one] at hpow
    have hF1 : powerIntegral ν γ f ^ (1 + γ) = powerIntegral ν γ f ^ γ * powerIntegral ν γ f := by
      rw [add_comm 1 γ, Real.rpow_add hF γ 1, Real.rpow_one]
    rw [Real.div_rpow hC_nn hF.le, hF1, div_mul_eq_mul_div, mul_div_mul_right _ _ hF.ne',
      div_le_iff₀ (Real.rpow_pos_of_pos hF γ)]
    exact hpow
  linarith

/-- **Strict properness of the Hölder score on $(\mathcal{F}_\gamma, \mathcal{P}_\gamma)$**:
for $\gamma > 0$ and `IsHolderGenerator γ η`, `holderScore ν η γ` is strictly proper on
$(\mathcal{F}_\gamma(\nu), \mathcal{P}_\gamma(\nu))$ in the sense of Definition 1. -/
theorem isStrictlyProperScore_holderScore {η : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hη : IsHolderGenerator γ η) :
    IsStrictlyProperScore ν (PowerIntegrableClass ν γ) (PowerProbDistClass ν γ)
      (holderScore ν η γ) := by
  refine ⟨fun g hg f hf ↦ ?_, fun q hq p hp ↦ ?_⟩
  · have hnn := holderDivergence_nonneg hγ hη hg hf
    rw [holderDivergence_eq_scoreDivergence_of_pos hγ hη.1 hg f, scoreDivergence_def] at hnn
    linarith
  · constructor
    · intro hEq
      have hG : 0 < powerIntegral ν γ q := powerIntegral_pos hq.1
      have hF : 0 < powerIntegral ν γ p := powerIntegral_pos hp.1
      have hC_nn : 0 ≤ crossPowerIntegral ν γ q p :=
        crossPowerIntegral_nonneg hq.1.1.2.1 hp.1.1.2.1
      have h1γ : 0 < 1 + γ := by linarith
      have hdiv0 : holderDivergence ν η γ q p = 0 := by
        rw [holderDivergence_eq_scoreDivergence_of_pos hγ hη.1 hq.1 p, scoreDivergence_def,
          sub_eq_zero]
        exact hEq
      rw [holderDivergence_of_pos ν η hγ] at hdiv0
      have hstep1 : - (crossPowerIntegral ν γ q p / powerIntegral ν γ p) ^ (1 + γ) *
          powerIntegral ν γ p ≤
          η (crossPowerIntegral ν γ q p / powerIntegral ν γ p) * powerIntegral ν γ p :=
        mul_le_mul_of_nonneg_right (hη.2 _ (div_nonneg hC_nn hF.le)) hF.le
      have hholder := crossPowerIntegral_le_rpow_mul_rpow hγ hq.1 hp.1
      have hpow_le : crossPowerIntegral ν γ q p ^ (1 + γ) ≤
          powerIntegral ν γ q * powerIntegral ν γ p ^ γ := by
        have hpow := Real.rpow_le_rpow hC_nn hholder h1γ.le
        rwa [Real.mul_rpow (Real.rpow_nonneg hG.le _) (Real.rpow_nonneg hF.le _),
          ← Real.rpow_mul hG.le, ← Real.rpow_mul hF.le,
          one_div_mul_cancel h1γ.ne', div_mul_cancel₀ γ h1γ.ne', Real.rpow_one] at hpow
      have hF1 : powerIntegral ν γ p ^ (1 + γ) = powerIntegral ν γ p ^ γ * powerIntegral ν γ p := by
        rw [add_comm 1 γ, Real.rpow_add hF γ 1, Real.rpow_one]
      have hge : powerIntegral ν γ q * powerIntegral ν γ p ^ γ ≤
          crossPowerIntegral ν γ q p ^ (1 + γ) := by
        have h1 : powerIntegral ν γ q ≤
            (crossPowerIntegral ν γ q p / powerIntegral ν γ p) ^ (1 + γ) *
              powerIntegral ν γ p := by linarith
        rw [Real.div_rpow hC_nn hF.le, hF1, div_mul_eq_mul_div, mul_div_mul_right _ _ hF.ne',
          le_div_iff₀ (Real.rpow_pos_of_pos hF γ)] at h1
        exact h1
      have hpow_eq : crossPowerIntegral ν γ q p ^ (1 + γ) =
          powerIntegral ν γ q * powerIntegral ν γ p ^ γ := le_antisymm hpow_le hge
      have hholder_eq : crossPowerIntegral ν γ q p =
          (powerIntegral ν γ q) ^ (1 / (1 + γ)) * (powerIntegral ν γ p) ^ (γ / (1 + γ)) := by
        have h := congrArg (fun u : ℝ ↦ u ^ (1 / (1 + γ))) hpow_eq
        rw [← Real.rpow_mul hC_nn, mul_one_div_cancel h1γ.ne', Real.rpow_one,
          Real.mul_rpow hG.le (Real.rpow_nonneg hF.le γ), ← Real.rpow_mul hF.le,
          mul_one_div] at h
        exact h
      obtain ⟨c, hc, hae⟩ := (crossPowerIntegral_eq_rpow_mul_rpow_iff hγ hq.1 hp.1).1 hholder_eq
      exact ae_eq_of_rpow_ae_eq_const_mul_of_powerProbDistClass hγ hc hq hp hae
    · intro hae
      rw [holderScore_of_pos ν η hγ, holderScore_of_pos ν η hγ]
      have hC_eq : crossPowerIntegral ν γ q p = crossPowerIntegral ν γ q q := by
        rw [crossPowerIntegral_def, crossPowerIntegral_def]
        exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
      have hF_eq : powerIntegral ν γ p = powerIntegral ν γ q := by
        rw [powerIntegral_def, powerIntegral_def]
        exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hC_eq, hF_eq]

end HolderInequality

/-! ### Two-set step functions and disjoint finite-measure set witnesses -/

section TwoSetStepFunctions

variable {X : Type*}

/-- Step function $c_1 \mathbf{1}_{A_1} + c_2 \mathbf{1}_{A_2}$ on two disjoint measurable sets
$A_1, A_2$ of positive finite measure. -/
noncomputable def twoSetStep (A₁ A₂ : Set X) (c₁ c₂ : ℝ) : X → ℝ :=
  A₁.indicator (fun _ ↦ c₁) + A₂.indicator (fun _ ↦ c₂)

theorem twoSetStep_apply_of_mem_left {A₁ A₂ : Set X} (hdisj : Disjoint A₁ A₂)
    (c₁ c₂ : ℝ) {x : X} (hx : x ∈ A₁) : twoSetStep A₁ A₂ c₁ c₂ x = c₁ := by
  have hx₂ : x ∉ A₂ := Disjoint.notMem_of_mem_left hdisj hx; simp [twoSetStep, hx, hx₂]

theorem twoSetStep_apply_of_mem_right {A₁ A₂ : Set X} (hdisj : Disjoint A₁ A₂)
    (c₁ c₂ : ℝ) {x : X} (hx : x ∈ A₂) : twoSetStep A₁ A₂ c₁ c₂ x = c₂ := by
  have hx₁ : x ∉ A₁ := Disjoint.notMem_of_mem_right hdisj hx; simp [twoSetStep, hx₁, hx]

theorem twoSetStep_apply_of_notMem {A₁ A₂ : Set X} (c₁ c₂ : ℝ) {x : X}
    (hx₁ : x ∉ A₁) (hx₂ : x ∉ A₂) : twoSetStep A₁ A₂ c₁ c₂ x = 0 := by simp [twoSetStep, hx₁, hx₂]

theorem twoSetStep_rpow_eq {A₁ A₂ : Set X} (hdisj : Disjoint A₁ A₂)
    {c₁ c₂ p : ℝ} (hp : 0 < p) :
    (fun x ↦ (twoSetStep A₁ A₂ c₁ c₂ x) ^ p) = twoSetStep A₁ A₂ (c₁ ^ p) (c₂ ^ p) := by
  ext x; by_cases hx₁ : x ∈ A₁
  · rw [twoSetStep_apply_of_mem_left hdisj c₁ c₂ hx₁,
      twoSetStep_apply_of_mem_left hdisj (c₁ ^ p) (c₂ ^ p) hx₁]
  · by_cases hx₂ : x ∈ A₂
    · rw [twoSetStep_apply_of_mem_right hdisj c₁ c₂ hx₂,
        twoSetStep_apply_of_mem_right hdisj (c₁ ^ p) (c₂ ^ p) hx₂]
    · rw [twoSetStep_apply_of_notMem c₁ c₂ hx₁ hx₂,
        twoSetStep_apply_of_notMem (c₁ ^ p) (c₂ ^ p) hx₁ hx₂, Real.zero_rpow hp.ne']

theorem twoSetStep_mul_rpow_eq {A₁ A₂ : Set X} (hdisj : Disjoint A₁ A₂)
    (c₁ c₂ d₁ d₂ γ : ℝ) :
    (fun x ↦ twoSetStep A₁ A₂ c₁ c₂ x * (twoSetStep A₁ A₂ d₁ d₂ x) ^ γ) =
      twoSetStep A₁ A₂ (c₁ * d₁ ^ γ) (c₂ * d₂ ^ γ) := by
  ext x; by_cases hx₁ : x ∈ A₁
  · rw [twoSetStep_apply_of_mem_left hdisj c₁ c₂ hx₁,
      twoSetStep_apply_of_mem_left hdisj d₁ d₂ hx₁,
      twoSetStep_apply_of_mem_left hdisj (c₁ * d₁ ^ γ) (c₂ * d₂ ^ γ) hx₁]
  · by_cases hx₂ : x ∈ A₂
    · rw [twoSetStep_apply_of_mem_right hdisj c₁ c₂ hx₂,
        twoSetStep_apply_of_mem_right hdisj d₁ d₂ hx₂,
        twoSetStep_apply_of_mem_right hdisj (c₁ * d₁ ^ γ) (c₂ * d₂ ^ γ) hx₂]
    · rw [twoSetStep_apply_of_notMem c₁ c₂ hx₁ hx₂,
        twoSetStep_apply_of_notMem (c₁ * d₁ ^ γ) (c₂ * d₂ ^ γ) hx₁ hx₂, zero_mul]

variable [MeasurableSpace X] {ν : Measure X}

theorem integrable_twoSetStep {A₁ A₂ : Set X}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hν₁ : ν A₁ ≠ ∞) (hν₂ : ν A₂ ≠ ∞) (c₁ c₂ : ℝ) :
    Integrable (twoSetStep A₁ A₂ c₁ c₂) ν :=
  ((integrableOn_const hν₁).integrable_indicator hA₁).add
    ((integrableOn_const hν₂).integrable_indicator hA₂)

theorem integral_twoSetStep {A₁ A₂ : Set X}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hν₁ : ν A₁ ≠ ∞) (hν₂ : ν A₂ ≠ ∞) (c₁ c₂ : ℝ) :
    (∫ x, twoSetStep A₁ A₂ c₁ c₂ x ∂ν) = c₁ * ν.real A₁ + c₂ * ν.real A₂ := by
  have hi₁ : Integrable (A₁.indicator fun _ : X ↦ c₁) ν :=
    (integrableOn_const hν₁).integrable_indicator hA₁
  have hi₂ : Integrable (A₂.indicator fun _ : X ↦ c₂) ν :=
    (integrableOn_const hν₂).integrable_indicator hA₂
  change (∫ x, (A₁.indicator (fun _ ↦ c₁) x + A₂.indicator (fun _ ↦ c₂) x) ∂ν) = _
  rw [integral_add hi₁ hi₂, integral_indicator_const _ hA₁, integral_indicator_const _ hA₂,
    smul_eq_mul, smul_eq_mul, mul_comm (ν.real A₁), mul_comm (ν.real A₂)]

theorem powerIntegral_twoSetStep_zero {A₁ A₂ : Set X}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂)
    (hν₁_pos : 0 < ν A₁) (hν₁_fin : ν A₁ ≠ ∞) (hν₂_fin : ν A₂ ≠ ∞)
    {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    powerIntegral ν γ (twoSetStep A₁ A₂ ((a / ν.real A₁) ^ (1 / (1 + γ))) 0) = a := by
  have h1γ : 0 < 1 + γ := by linarith
  have hreal₁ : 0 < ν.real A₁ := ENNReal.toReal_pos hν₁_pos.ne' hν₁_fin
  rw [powerIntegral_def, twoSetStep_rpow_eq hdisj h1γ,
    integral_twoSetStep hA₁ hA₂ hν₁_fin hν₂_fin,
    ← Real.rpow_mul (div_pos ha hreal₁).le, one_div_mul_cancel h1γ.ne', Real.rpow_one,
    Real.zero_rpow h1γ.ne', zero_mul, add_zero, div_mul_cancel₀ _ hreal₁.ne']

theorem crossPowerIntegral_twoSetStep_right_zero {A₁ A₂ : Set X}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂)
    (hν₁_pos : 0 < ν A₁) (hν₁_fin : ν A₁ ≠ ∞) (hν₂_fin : ν A₂ ≠ ∞)
    {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b) (c₂ : ℝ) :
    crossPowerIntegral ν γ
      (twoSetStep A₁ A₂ ((a / ν.real A₁) ^ (1 / (1 + γ))) c₂)
      (twoSetStep A₁ A₂ ((b / ν.real A₁) ^ (1 / (1 + γ))) 0) =
      a ^ (1 / (1 + γ)) * b ^ (γ / (1 + γ)) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hreal₁ : 0 < ν.real A₁ := ENNReal.toReal_pos hν₁_pos.ne' hν₁_fin
  rw [crossPowerIntegral_def, twoSetStep_mul_rpow_eq hdisj,
    integral_twoSetStep hA₁ hA₂ hν₁_fin hν₂_fin,
    Real.zero_rpow hγ.ne', mul_zero, zero_mul, add_zero,
    ← Real.rpow_mul (div_pos hb hreal₁).le, one_div_mul_eq_div,
    Real.div_rpow ha.le hreal₁.le, Real.div_rpow hb.le hreal₁.le,
    div_mul_div_comm, ← Real.rpow_add hreal₁ (1 / (1 + γ)) (γ / (1 + γ)),
    ← add_div, div_self h1γ.ne', Real.rpow_one, div_mul_cancel₀ _ hreal₁.ne']

theorem twoSetStep_mem_powerIntegrableClass {A₁ A₂ : Set X}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂)
    (hν₁_pos : 0 < ν A₁) (hν₁_fin : ν A₁ ≠ ∞) (hν₂_fin : ν A₂ ≠ ∞)
    {γ c₁ c₂ : ℝ} (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) :
    twoSetStep A₁ A₂ c₁ c₂ ∈ PowerIntegrableClass ν γ := by
  have h1γ : 0 < 1 + γ := by linarith
  refine ⟨⟨((measurable_const.indicator hA₁).add (measurable_const.indicator hA₂)).aemeasurable,
    Filter.Eventually.of_forall fun x ↦ add_nonneg (indicator_nonneg (fun _ _ ↦ hc₁.le) x)
      (indicator_nonneg (fun _ _ ↦ hc₂) x), ?_⟩, ?_⟩
  · intro hae0
    have hint := integral_twoSetStep hA₁ hA₂ hν₁_fin hν₂_fin c₁ c₂
    rw [integral_congr_ae hae0, integral_zero] at hint
    have hreal₁ : 0 < ν.real A₁ := ENNReal.toReal_pos hν₁_pos.ne' hν₁_fin
    have hreal₂ : 0 ≤ ν.real A₂ := ENNReal.toReal_nonneg
    nlinarith
  · rw [twoSetStep_rpow_eq hdisj h1γ]
    exact integrable_twoSetStep hA₁ hA₂ hν₁_fin hν₂_fin _ _

/-- Given two disjoint measurable sets $A_1, A_2$ of positive finite measure, for any $0 < u < y$
and $\gamma > 0$, there exist $g, f \in \mathcal{F}_\gamma(\nu)$ with
$\langle g^{1+\gamma} \rangle = \langle f^{1+\gamma} \rangle = y$ and
$\langle g f^\gamma \rangle = u$. -/
theorem exists_equal_norm_pair_with_cross {A₁ A₂ : Set X}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂)
    (hν₁_pos : 0 < ν A₁) (hν₁_fin : ν A₁ ≠ ∞) (hν₂_pos : 0 < ν A₂) (hν₂_fin : ν A₂ ≠ ∞)
    {γ u y : ℝ} (hγ : 0 < γ) (hu : 0 < u) (huy : u < y) :
    ∃ g ∈ PowerIntegrableClass ν γ, ∃ f ∈ PowerIntegrableClass ν γ,
      powerIntegral ν γ g = y ∧ powerIntegral ν γ f = y ∧ crossPowerIntegral ν γ g f = u := by
  have h1γ : 0 < 1 + γ := by linarith
  have hy_pos : 0 < y := lt_trans hu huy
  have hreal₁ : 0 < ν.real A₁ := ENNReal.toReal_pos hν₁_pos.ne' hν₁_fin
  have hreal₂ : 0 < ν.real A₂ := ENNReal.toReal_pos hν₂_pos.ne' hν₂_fin
  set x := u ^ (1 + γ) / y ^ γ
  have hx_pos : 0 < x := div_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hy_pos _)
  have hx_lt_y : x < y := by
    dsimp [x]; rw [div_lt_iff₀ (Real.rpow_pos_of_pos hy_pos γ)]
    have hy1 : y * y ^ γ = y ^ (1 + γ) := by
      have h1 : y * y ^ γ = y ^ (1 : ℝ) * y ^ γ := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hy_pos 1 γ]
    rw [hy1]; exact Real.rpow_lt_rpow hu.le huy h1γ
  set c₁ := (x / ν.real A₁) ^ (1 / (1 + γ))
  set c₂ := ((y - x) / ν.real A₂) ^ (1 / (1 + γ))
  set d₁ := (y / ν.real A₁) ^ (1 / (1 + γ))
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (div_pos hx_pos hreal₁) _
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (div_pos (sub_pos.2 hx_lt_y) hreal₂) _
  have hd₁_pos : 0 < d₁ := Real.rpow_pos_of_pos (div_pos hy_pos hreal₁) _
  refine ⟨twoSetStep A₁ A₂ c₁ c₂,
    twoSetStep_mem_powerIntegrableClass hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ hc₁_pos hc₂_pos.le,
    twoSetStep A₁ A₂ d₁ 0,
    twoSetStep_mem_powerIntegrableClass hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ hd₁_pos le_rfl,
    ?_, powerIntegral_twoSetStep_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ hy_pos, ?_⟩
  · rw [powerIntegral_def]; dsimp [c₁, c₂]
    rw [twoSetStep_rpow_eq hdisj h1γ, integral_twoSetStep hA₁ hA₂ hν₁_fin hν₂_fin,
      ← Real.rpow_mul (div_pos hx_pos hreal₁).le,
      ← Real.rpow_mul (div_pos (sub_pos.2 hx_lt_y) hreal₂).le,
      one_div_mul_cancel h1γ.ne', Real.rpow_one, Real.rpow_one,
      div_mul_cancel₀ _ hreal₁.ne', div_mul_cancel₀ _ hreal₂.ne']; ring
  · rw [crossPowerIntegral_twoSetStep_right_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ
      hx_pos hy_pos c₂]; dsimp [x]
    rw [Real.div_rpow (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hy_pos.le _),
      ← Real.rpow_mul hu.le, mul_one_div_cancel h1γ.ne', Real.rpow_one,
      ← Real.rpow_mul hy_pos.le, mul_one_div,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy_pos _).ne']

/-- On Lebesgue measure `volume : Measure ℝ`, for every $M \in \mathbb{R}$ there exist two disjoint
measurable sets of exact measure $\mathrm{ofReal}(M)$. -/
theorem volume_real_exists_disjoint_sets (M : ℝ) :
    ∃ A₁ A₂ : Set ℝ, MeasurableSet A₁ ∧ MeasurableSet A₂ ∧ Disjoint A₁ A₂ ∧
      (volume : Measure ℝ) A₁ = ENNReal.ofReal M ∧
      (volume : Measure ℝ) A₂ = ENNReal.ofReal M := by
  refine ⟨Icc 0 M, Ioc M (2 * M), measurableSet_Icc, measurableSet_Ioc,
    Set.disjoint_left.2 (fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1), ?_, ?_⟩
  · rw [Real.volume_Icc, sub_zero]
  · rw [Real.volume_Ioc, show 2 * M - M = M by ring]

/-- On Lebesgue measure `volume : Measure (Fin d → ℝ)` with $d \ge 1$, for every
$M \in \mathbb{R}$ there exist two disjoint measurable sets of exact measure
$\mathrm{ofReal}(M)$. -/
theorem volume_pi_exists_disjoint_sets {d : ℕ} (hd : 0 < d) (M : ℝ) :
    ∃ A₁ A₂ : Set (Fin d → ℝ), MeasurableSet A₁ ∧ MeasurableSet A₂ ∧ Disjoint A₁ A₂ ∧
      (volume : Measure (Fin d → ℝ)) A₁ = ENNReal.ofReal M ∧
      (volume : Measure (Fin d → ℝ)) A₂ = ENNReal.ofReal M := by
  let i₀ : Fin d := ⟨0, hd⟩
  let s₁ : Fin d → Set ℝ := fun i ↦ if i = i₀ then Icc 0 M else Icc 0 1
  let s₂ : Fin d → Set ℝ := fun i ↦ if i = i₀ then Ioc M (2 * M) else Icc 0 1
  refine ⟨Set.univ.pi s₁, Set.univ.pi s₂,
    MeasurableSet.univ_pi (fun i ↦ by dsimp [s₁]; split_ifs <;> exact measurableSet_Icc),
    MeasurableSet.univ_pi (fun i ↦ by
      dsimp [s₂]; split_ifs
      · exact measurableSet_Ioc
      · exact measurableSet_Icc),
    Set.disjoint_left.2 (fun x hx1 hx2 ↦ ?_), ?_, ?_⟩
  · have h1 := hx1 i₀ (mem_univ i₀); have h2 := hx2 i₀ (mem_univ i₀)
    simp only [s₁, s₂, ↓reduceIte] at h1 h2
    exact not_lt_of_ge h1.2 h2.1
  · rw [volume_pi_pi]
    have hprod : ∏ i : Fin d, volume (s₁ i) = volume (s₁ i₀) := by
      refine Finset.prod_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      simp [s₁, hi, Real.volume_Icc]
    rw [hprod]; simp [s₁, Real.volume_Icc]
  · rw [volume_pi_pi]
    have hprod : ∏ i : Fin d, volume (s₂ i) = volume (s₂ i₀) := by
      refine Finset.prod_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      simp [s₂, hi, Real.volume_Icc]
    rw [hprod]; simp [s₂, Real.volume_Ioc, show 2 * M - M = M by ring]

end TwoSetStepFunctions

end Papers.arxiv_2504_17008
