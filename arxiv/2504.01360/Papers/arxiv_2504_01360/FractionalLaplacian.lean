module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Haiyang Liu, Xiaofei Guan,
   Zhiyuan Wang, Xiaomei Yang, "A persistent-homology-based Bayesian prior for potential
   coefficient reconstruction in an elliptic PDE", arXiv:2504.01360,
   https://arxiv.org/abs/2504.01360, DOI: https://doi.org/10.1007/s11222-026-10890-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Papers.arxiv_2504_01360.SqExpGaussian
public import TauCeti.Analysis.PDE.Spectrum.Interval

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.PDE.Spectrum.Sequence

/-!
# Fractional Inverse Laplacian Prior and Spectral Erratum (`arXiv:2504.01360`)

Formalization of the Dirichlet Laplacian eigenbasis/eigenvalue decomposition, exact 1D interval
spectrum $\kappa_k = ((k + 1)\pi / (b - a))^2$, fractional inverse Laplacian covariance
$C_0^{-\Delta} = (-\Delta)^{-s}$ (`\label{prior3}`), trace-class full-support Gaussian measure
`invNegLaplacianGaussian` for $s > 1 / 2$, positive unit-interval prior witnesses, and
refutation for $0 \le s \le 1 / 2$ in Section 3 (`\label{sec:bayesian}`, `sn-article.tex`
lines 1095–1120) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.01360».dirichletLaplacianBasis`,
  `Papers.«arxiv-2504.01360».dirichletLaplacianEigenvalues`,
  `Papers.«arxiv-2504.01360».dirichletLaplacianEigenfunctions`,
  `Papers.«arxiv-2504.01360».monotone_dirichletLaplacianEigenvalues`,
  `Papers.«arxiv-2504.01360».dirichletLaplacianEigenvalues_pos`,
  `Papers.«arxiv-2504.01360».dirichletLaplacianEigenvalues_intervalDomain_eq`.
* `Papers.«arxiv-2504.01360».invNegLaplacianOp`,
  `Papers.«arxiv-2504.01360».invNegLaplacianGaussian`,
  `Papers.«arxiv-2504.01360».summable_invNegLaplacianEigenvalues_intervalDomain_iff`,
  `Papers.«arxiv-2504.01360».invNegLaplacianOp_intervalDomain_mem_traceClass`,
  `Papers.«arxiv-2504.01360».centeredCovarianceOperator_invNegLaplacianGaussian_intervalDomain`,
  `Papers.«arxiv-2504.01360».support_invNegLaplacianGaussian_intervalDomain`,
  `Papers.«arxiv-2504.01360».unitInterval_gaussian_priors_examples`.
* `Papers.«arxiv-2504.01360».not_mem_traceClass_invNegLaplacianOp_of_le_half` and
`Papers.«arxiv-2504.01360».not_exists_isGaussian_centeredCovarianceOperator_eq_invNegLaplacianOp`
  (with witness
  `Papers.«arxiv-2504.01360».not_exists_isGaussian_cov_invNegLaplacianOp_unitInterval`).

## Source correspondence

* `sn-article.tex` (`\label{sec:bayesian}`, ll. 1095–1120):
  `\label{prior3}` -> `invNegLaplacianOp`, `invNegLaplacianGaussian`; Examples 1 and 2 on $(0, 1)$
  -> `unitInterval_gaussian_priors_examples`.

## Source notes

* Erratum 1 (`sn-article.tex` line 1101, `\label{prior3}`): $C_0^{-\Delta} = (-\Delta)^{-s}$ for
  all $s > 0$ omits $s > d / 2$. On $(0, 1)$ ($d = 1$), eigenvalues are $(k + 1)^2\pi^2$, so
  $(-\Delta)^{-s}$ is trace-class iff $s > 1 / 2$; for $0 \le s \le 1 / 2$,
  `invNegLaplacianOp` has `nuclearENorm = ⊤` and admits no Gaussian measure on $L^2(0, 1)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01360

open Bornology Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

section DirichletLaplacianSpectrum
open TauCeti TauCeti.PDE
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

private theorem dirichletLaplacianSpec (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (SetLike.coe Ω))))
      (kappa : ℕ → ℝ) (u : ℕ → W1p0 volume Ω 2),
      0 < kappa 0 ∧ Monotone kappa ∧ Tendsto kappa atTop atTop ∧
      IsGreatest {C : ℝ | ∀ v : W1p0 volume Ω 2, C * ‖W1p.value (v : W1p volume Ω 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume Ω 2) (v : W1p volume Ω 2)} (kappa 0) ∧
      (∀ k, W1p.value (u k : W1p volume Ω 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Ω 2), energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2)
        (v : W1p volume Ω 2) = kappa k * ⟪W1p.value (u k : W1p volume Ω 2),
          W1p.value (v : W1p volume Ω 2)⟫_ℝ) ∧
      ∀ kappa' : ℝ,
        IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 0 kappa' ↔ ∃ k, kappa k = kappa' :=
  exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone hΩ_bdd hΩ_ne

/-- Chosen orthonormal eigenbasis of `L²(Ω)` for the Dirichlet Laplacian `-Δ`. -/
def dirichletLaplacianBasis (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) :=
  (dirichletLaplacianSpec hΩ_bdd hΩ_ne).choose

/-- Nondecreasing sequence of Dirichlet eigenvalues `0 < κ 0 ≤ κ 1 ≤ ⋯ → ∞` of `-Δ` on `Ω`. -/
def dirichletLaplacianEigenvalues (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) : ℕ → ℝ :=
  (dirichletLaplacianSpec hΩ_bdd hΩ_ne).choose_spec.choose

/-- Weak Dirichlet eigenfunctions in `H¹₀(Ω)` corresponding to `dirichletLaplacianBasis`. -/
def dirichletLaplacianEigenfunctions (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) : ℕ → W1p0 volume Ω 2 :=
  (dirichletLaplacianSpec hΩ_bdd hΩ_ne).choose_spec.choose_spec.choose

/-- Monotonicity of `Papers.«arxiv-2504.01360».dirichletLaplacianEigenvalues`. -/
theorem monotone_dirichletLaplacianEigenvalues (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) : Monotone (dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne) :=
  (dirichletLaplacianSpec hΩ_bdd hΩ_ne).choose_spec.choose_spec.choose_spec.2.1

/-- Strict positivity of every eigenvalue `dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne k`. -/
theorem dirichletLaplacianEigenvalues_pos (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) (k : ℕ) :
    0 < dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne k :=
  lt_of_lt_of_le (dirichletLaplacianSpec hΩ_bdd hΩ_ne).choose_spec.choose_spec.choose_spec.1
    (monotone_dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne (Nat.zero_le k))

private lemma value_dirichletLaplacianEigenfunctions (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) (k : ℕ) : W1p.value
    (dirichletLaplacianEigenfunctions hΩ_bdd hΩ_ne k : W1p volume Ω 2) =
    dirichletLaplacianBasis hΩ_bdd hΩ_ne k :=
  (dirichletLaplacianSpec hΩ_bdd hΩ_ne).choose_spec.choose_spec.choose_spec.2.2.2.2.1 k

private lemma energyFormH1_dirichletLaplacianEigenfunctions (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) (k : ℕ) (v : W1p0 volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 0 (dirichletLaplacianEigenfunctions hΩ_bdd hΩ_ne k :
      W1p volume Ω 2) (v : W1p volume Ω 2) = dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne k *
        ⟪W1p.value (dirichletLaplacianEigenfunctions hΩ_bdd hΩ_ne k : W1p volume Ω 2),
          W1p.value (v : W1p volume Ω 2)⟫_ℝ :=
  (dirichletLaplacianSpec hΩ_bdd hΩ_ne).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1 k v

private lemma isDirichletEigenvalue_laplacian_iff_exists_eq
    (hΩ_bdd : IsBounded (SetLike.coe Ω)) (hΩ_ne : (SetLike.coe Ω).Nonempty) (κ' : ℝ) :
    IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 0 κ' ↔
      ∃ k, dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne k = κ' :=
  (dirichletLaplacianSpec hΩ_bdd hΩ_ne).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2 κ'

private abbrev lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private lemma lineEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : lineEquiv.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]; ext i; fin_cases i
  exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm

private lemma lineEquiv_apply_zero (t : ℝ) : lineEquiv t 0 = t := by
  rw [← lineEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]

private lemma eq_zero_of_forall_setIntegral_mul_sin_eq_zero {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (SetLike.coe (intervalDomain a b))))
    (h : ∀ k : ℕ, 0 < k → ∫ x in SetLike.coe (intervalDomain a b),
      f x * Real.sin (k * Real.pi * (x 0 - a) / (b - a)) = 0) : f = 0 := by
  have hmp : MeasurePreserving lineEquiv volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  have hmp' : MeasurePreserving lineEquiv.symm volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm
  have hpre : lineEquiv ⁻¹' SetLike.coe (intervalDomain a b) = Ioo a b := by
    ext t; simp [lineEquiv_apply_zero]
  have hcoe : SetLike.coe (intervalDomain a b) = lineEquiv.symm ⁻¹' Ioo a b := by
    ext x; simp [lineEquiv_symm_apply]
  have hmpΩ : MeasurePreserving lineEquiv (volume.restrict (Ioo a b))
      (volume.restrict (SetLike.coe (intervalDomain a b))) := by
    have := hmp.restrict_preimage (intervalDomain a b).isOpen.measurableSet; rwa [hpre] at this
  have hmpΩ' :
      MeasurePreserving lineEquiv.symm (volume.restrict (SetLike.coe (intervalDomain a b)))
        (volume.restrict (Ioo a b)) := by
    have := hmp'.restrict_preimage (measurableSet_Ioo (a := a) (b := b)); rwa [← hcoe] at this
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hg_mem : MemLp (fun t ↦ f (lineEquiv t)) 2 (volume.restrict (Ioc a b)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (Lp.memLp f).comp_measurePreserving hmpΩ
  have hg : IntegrableOn (fun t ↦ f (lineEquiv t)) (Ioc a b) volume :=
    hg_mem.integrable one_le_two
  have hg0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hg fun k hk ↦ by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, ← h k hk, ← hpre,
      ← hmp.setIntegral_preimage_emb lineEquiv.toHomeomorph.measurableEmbedding]
    simp only [lineEquiv_apply_zero]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hg0; refine Lp.ext ?_
  filter_upwards [hmpΩ'.quasiMeasurePreserving.ae_eq_comp hg0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (SetLike.coe (intervalDomain a b)))] with x h1 h2
  rw [h2]; simpa using h1

private lemma inner_sineMode_eq_zero_of_ne {a b : ℝ} (hab : a < b)
    {w : W1p0 volume (intervalDomain a b) 2} {m : ℕ} (hm : 0 < m)
    (hw : ∀ v : W1p0 volume (intervalDomain a b) 2, energyFormH1 (fun _ ↦ 1) 0 0
      (w : W1p volume (intervalDomain a b) 2) (v : W1p volume (intervalDomain a b) 2) =
      (m * Real.pi / (b - a)) ^ 2 * ⟪W1p.value (w : W1p volume (intervalDomain a b) 2),
        W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ) {k : ℕ} (hk : 0 < k) (hkm : k ≠ m) :
    ∫ x in SetLike.coe (intervalDomain a b),
      W1p.value (w : W1p volume (intervalDomain a b) 2) x *
        Real.sin (k * Real.pi * (x 0 - a) / (b - a)) = 0 := by
  obtain ⟨s, hs, hseq⟩ := exists_value_ae_eq_sin_and_energyFormH1_eq hab k
  have hsymm := energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := intervalDomain a b)
    (c := 0) (ae_of_all _ fun _ ↦ Matrix.isSymm_one)
    (w : W1p volume (intervalDomain a b) 2) (s : W1p volume (intervalDomain a b) 2)
  have key := (hw s).symm.trans (hsymm.trans (hseq w))
  rw [real_inner_comm, W1p.inner_value_eq_setIntegral] at key
  have hba : 0 < b - a := sub_pos.2 hab
  have hne_eig : (m * Real.pi / (b - a)) ^ 2 - (k * Real.pi / (b - a)) ^ 2 ≠ 0 := by
    have hne : (m : ℝ) * Real.pi / (b - a) ≠ (k : ℝ) * Real.pi / (b - a) := fun heq ↦
      (Nat.cast_injective.ne hkm.symm) <| by
        have hmul := congrArg (· * (b - a) / Real.pi) heq
        field_simp [hba.ne', Real.pi_ne_zero] at hmul; exact hmul
    exact sub_ne_zero.2 fun hsq ↦ hne ((sq_eq_sq₀ (by positivity) (by positivity)).1 hsq)
  have hint : ∫ x in SetLike.coe (intervalDomain a b),
      W1p.value (s : W1p volume (intervalDomain a b) 2) x *
        W1p.value (w : W1p volume (intervalDomain a b) 2) x = 0 := by
    have h0 := sub_eq_zero.2 key; rw [← sub_mul, mul_eq_zero] at h0; exact h0.resolve_left hne_eig
  exact (integral_congr_ae (hs.mono fun x hx ↦ by rw [mul_comm, hx])).trans hint

private lemma value_eq_smul_of_eigen {a b : ℝ} (hab : a < b)
    {w₁ w₂ : W1p0 volume (intervalDomain a b) 2} {m : ℕ} (hm : 0 < m)
    (hw₁ : ∀ v : W1p0 volume (intervalDomain a b) 2, energyFormH1 (fun _ ↦ 1) 0 0
      (w₁ : W1p volume (intervalDomain a b) 2) (v : W1p volume (intervalDomain a b) 2) =
      (m * Real.pi / (b - a)) ^ 2 * ⟪W1p.value (w₁ : W1p volume (intervalDomain a b) 2),
        W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ)
    (hw₂ : ∀ v : W1p0 volume (intervalDomain a b) 2, energyFormH1 (fun _ ↦ 1) 0 0
      (w₂ : W1p volume (intervalDomain a b) 2) (v : W1p volume (intervalDomain a b) 2) =
      (m * Real.pi / (b - a)) ^ 2 * ⟪W1p.value (w₂ : W1p volume (intervalDomain a b) 2),
        W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ) :
    ∃ (sm : Lp ℝ 2 (volume.restrict (SetLike.coe (intervalDomain a b)))) (c₁ c₂ : ℝ),
      sm ≠ 0 ∧ W1p.value (w₁ : W1p volume (intervalDomain a b) 2) = c₁ • sm ∧
        W1p.value (w₂ : W1p volume (intervalDomain a b) 2) = c₂ • sm := by
  obtain ⟨s_m, hs_m, hs_meq⟩ := exists_value_ae_eq_sin_and_energyFormH1_eq hab m
  let sm := W1p.value (s_m : W1p volume (intervalDomain a b) 2)
  have hsm_ne : sm ≠ 0 := fun h0 ↦ by
    have hzero : Set.EqOn (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Real.sin (m * Real.pi * (x 0 - a) / (b - a))) 0 (intervalDomain a b) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (intervalDomain a b).isOpen
        (Continuous.continuousOn (by fun_prop)) continuousOn_const
      filter_upwards [hs_m,
        Lp.coeFn_zero ℝ 2 (volume.restrict (SetLike.coe (intervalDomain a b)))] with x h1 h2
      rw [← h1, show W1p.value (s_m : W1p volume (intervalDomain a b) 2) = 0 from h0, h2]
    have hba : 0 < b - a := sub_pos.2 hab; have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    have h1 := @hzero (lineEquiv (a + (b - a) / (2 * m))) (by
      rw [SetLike.mem_coe, mem_intervalDomain, lineEquiv_apply_zero]
      exact ⟨by linarith [show 0 < (b - a) / (2 * m) by positivity],
        by linarith [div_le_div_of_nonneg_left hba.le two_pos (by linarith : (2 : ℝ) ≤ 2 * m)]⟩)
    simp only [Pi.zero_apply] at h1; rw [lineEquiv_apply_zero, show m * Real.pi *
      (a + (b - a) / (2 * m) - a) / (b - a) = Real.pi / 2 by field_simp [hba.ne']; ring,
      Real.sin_pi_div_two] at h1; exact one_ne_zero h1
  have hproj (w : W1p0 volume (intervalDomain a b) 2)
      (hw : ∀ v : W1p0 volume (intervalDomain a b) 2, energyFormH1 (fun _ ↦ 1) 0 0
        (w : W1p volume (intervalDomain a b) 2) (v : W1p volume (intervalDomain a b) 2) =
        (m * Real.pi / (b - a)) ^ 2 * ⟪W1p.value (w : W1p volume (intervalDomain a b) 2),
          W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ) :
      W1p.value (w : W1p volume (intervalDomain a b) 2) =
        (⟪sm, W1p.value (w : W1p volume (intervalDomain a b) 2)⟫_ℝ / ‖sm‖ ^ 2) • sm := by
    let c := ⟪sm, W1p.value (w : W1p volume (intervalDomain a b) 2)⟫_ℝ / ‖sm‖ ^ 2
    let f := W1p.value (w : W1p volume (intervalDomain a b) 2) - c • sm
    suffices hf0 : f = 0 from sub_eq_zero.1 hf0
    refine eq_zero_of_forall_setIntegral_mul_sin_eq_zero hab f fun k hk ↦ ?_
    obtain ⟨s_k, hs_k, _⟩ := exists_value_ae_eq_sin_and_energyFormH1_eq hab k
    let sk := W1p.value (s_k : W1p volume (intervalDomain a b) 2)
    have hinner_eq (g : Lp ℝ 2 (volume.restrict (SetLike.coe (intervalDomain a b)))) :
        ⟪g, sk⟫_ℝ = ∫ x in SetLike.coe (intervalDomain a b),
          g x * Real.sin (k * Real.pi * (x 0 - a) / (b - a)) := by
      rw [L2.inner_def]; refine integral_congr_ae (hs_k.mono fun x hx ↦ ?_)
      dsimp only [sk]; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← hinner_eq f]; dsimp only [f]; rw [inner_sub_left, inner_smul_left, conj_trivial]
    by_cases hkm : k = m
    · subst hkm; rw [show sk = sm from Lp.ext (hs_k.trans hs_m.symm), real_inner_self_eq_norm_sq,
        real_inner_comm (W1p.value _), div_mul_cancel₀ _ (pow_ne_zero 2
          (norm_ne_zero_iff.2 hsm_ne)), sub_self]
    · rw [hinner_eq (W1p.value _), inner_sineMode_eq_zero_of_ne hab hm hw hk hkm,
        hinner_eq sm, inner_sineMode_eq_zero_of_ne hab hm hs_meq hk hkm, mul_zero, sub_zero]
  exact ⟨sm, _, _, hsm_ne, hproj w₁ hw₁, hproj w₂ hw₂⟩

private lemma eq_of_strictMono_range_eq {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) (k : ℕ) : f k = g k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine le_antisymm ?_ ?_
    · obtain ⟨m, hm⟩ := hrange.symm ▸ Set.mem_range_self k; rcases lt_or_ge m k with hlt | hge
      · exact absurd (hg.injective (hm.symm.trans (ih m hlt))).symm (Nat.ne_of_lt hlt)
      · exact (hf.monotone hge).trans_eq hm
    · obtain ⟨m, hm⟩ := hrange ▸ Set.mem_range_self k; rcases lt_or_ge m k with hlt | hge
      · exact absurd (hf.injective (hm.symm.trans (ih m hlt).symm)).symm (Nat.ne_of_lt hlt)
      · exact (hg.monotone hge).trans_eq hm

private lemma dirichletLaplacianEigenvalues_intervalDomain_inj {a b : ℝ} (hab : a < b)
    (hbdd : IsBounded (SetLike.coe (intervalDomain a b)))
    (hne : (SetLike.coe (intervalDomain a b)).Nonempty) :
    Function.Injective (dirichletLaplacianEigenvalues hbdd hne) := by
  intro j₁ j₂ hjeq; by_contra hne_j
  obtain ⟨m, hm, hm_eq⟩ := (isDirichletEigenvalue_laplacian_intervalDomain_iff hab).1
    ((isDirichletEigenvalue_laplacian_iff_exists_eq hbdd hne _).2 ⟨j₁, rfl⟩)
  have hw (j : ℕ)
      (hje : dirichletLaplacianEigenvalues hbdd hne j = (m * Real.pi / (b - a)) ^ 2) :
      ∀ v : W1p0 volume (intervalDomain a b) 2, energyFormH1 (fun _ ↦ 1) 0 0
        (dirichletLaplacianEigenfunctions hbdd hne j : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2) = (m * Real.pi / (b - a)) ^ 2 * ⟪W1p.value
          (dirichletLaplacianEigenfunctions hbdd hne j : W1p volume (intervalDomain a b) 2),
          W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ := fun v ↦ by
    rw [← hje]; exact energyFormH1_dirichletLaplacianEigenfunctions hbdd hne j v
  obtain ⟨sm, c₁, c₂, hsm_ne, hval₁, hval₂⟩ :=
    value_eq_smul_of_eigen hab hm (hw j₁ hm_eq) (hw j₂ (hjeq.symm.trans hm_eq))
  have hb₁ := (value_dirichletLaplacianEigenfunctions hbdd hne j₁).symm.trans hval₁
  have hb₂ := (value_dirichletLaplacianEigenfunctions hbdd hne j₂).symm.trans hval₂
  have hc_ne (j : ℕ) (c : ℝ) (hb : dirichletLaplacianBasis hbdd hne j = c • sm) : c ≠ 0 := by
    intro hc0; have hn := (dirichletLaplacianBasis hbdd hne).orthonormal.1 j
    rw [hb, hc0, zero_smul, norm_zero] at hn; exact zero_ne_one hn
  have horth := (dirichletLaplacianBasis hbdd hne).orthonormal.2 hne_j; dsimp only at horth
  rw [hb₁, hb₂, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq] at horth
  exact (mul_ne_zero (mul_ne_zero (hc_ne j₁ c₁ hb₁) (hc_ne j₂ c₂ hb₂))
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hsm_ne))) (by linarith)

/-- **Exact Dirichlet eigenvalue sequence on a bounded interval**: for `a < b`, the `k`-th
Dirichlet eigenvalue of `-Δ` on `(a, b)` equals `((k + 1) * π / (b - a)) ^ 2`. -/
theorem dirichletLaplacianEigenvalues_intervalDomain_eq {a b : ℝ} (hab : a < b) (k : ℕ) :
    dirichletLaplacianEigenvalues
      isBounded_intervalDomain (nonempty_intervalDomain_iff.2 hab) k =
      (((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2 := by
  have hκ_inj := dirichletLaplacianEigenvalues_intervalDomain_inj hab isBounded_intervalDomain
    (nonempty_intervalDomain_iff.2 hab)
  have hκ_strict : StrictMono (dirichletLaplacianEigenvalues isBounded_intervalDomain
      (nonempty_intervalDomain_iff.2 hab)) := fun i j hij ↦
    lt_of_le_of_ne (monotone_dirichletLaplacianEigenvalues isBounded_intervalDomain
      (nonempty_intervalDomain_iff.2 hab) hij.le) (fun h ↦ hij.ne (hκ_inj h))
  let g : ℕ → ℝ := fun j ↦ (((j + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2
  have hba : 0 < b - a := sub_pos.2 hab
  have hg_strict : StrictMono g := fun i j hij ↦
    pow_lt_pow_left₀ (by gcongr) (by positivity) two_ne_zero
  have hrange : Set.range (dirichletLaplacianEigenvalues isBounded_intervalDomain
      (nonempty_intervalDomain_iff.2 hab)) = Set.range g := by
    ext y; simp only [Set.mem_range]
    rw [← isDirichletEigenvalue_laplacian_iff_exists_eq isBounded_intervalDomain
        (nonempty_intervalDomain_iff.2 hab) y,
      isDirichletEigenvalue_laplacian_intervalDomain_iff hab]
    exact ⟨fun ⟨m, hm, hm_eq⟩ ↦
        ⟨m - 1, by dsimp [g]; rw [Nat.sub_add_cancel hm]; exact hm_eq.symm⟩,
      fun ⟨j, hj⟩ ↦ ⟨j + 1, Nat.succ_pos j, hj.symm⟩⟩
  exact eq_of_strictMono_range_eq hκ_strict hg_strict hrange k
end DirichletLaplacianSpectrum

section FractionalInverseLaplacian
local instance instFactTwoNeTopLap : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
section GeneralDomain
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Fractional inverse Laplacian covariance operator $C_0^{-\Delta} = (-\Delta)^{-s}$
(`\label{prior3}`) on $L^2(\Omega)$. -/
def invNegLaplacianOp (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) (s : ℝ) :
    Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) →L[ℝ] Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) :=
  hilbertBasisDiagCLM (dirichletLaplacianBasis hΩ_bdd hΩ_ne)
    (fun k ↦ (dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne k) ^ (-s))

/-- Unfolding identity for `Papers.«arxiv-2504.01360».invNegLaplacianOp`. -/
theorem invNegLaplacianOp_def (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) (s : ℝ) :
    invNegLaplacianOp hΩ_bdd hΩ_ne s = hilbertBasisDiagCLM
      (dirichletLaplacianBasis hΩ_bdd hΩ_ne)
      (fun k ↦ (dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne k) ^ (-s)) := by rfl

private lemma memℓp_infty_invNegLaplacianEigenvalues (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) {s : ℝ} (hs : 0 ≤ s) :
    Memℓp (fun k ↦ (dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne k) ^ (-s)) ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨(dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne 0) ^ (-s), ?_⟩
  rintro _ ⟨k, rfl⟩; dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg
    (dirichletLaplacianEigenvalues_pos hΩ_bdd hΩ_ne k).le _)]
  exact Real.rpow_le_rpow_of_nonpos (dirichletLaplacianEigenvalues_pos hΩ_bdd hΩ_ne 0)
    (monotone_dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne (Nat.zero_le k))
    (neg_nonpos.mpr hs)

/-- Eigenbasis action `invNegLaplacianOp hΩ_bdd hΩ_ne s (e k) = κ_k ^ (-s) • e k`. -/
@[simp, grind =] theorem invNegLaplacianOp_apply_basis (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    invNegLaplacianOp hΩ_bdd hΩ_ne s (dirichletLaplacianBasis hΩ_bdd hΩ_ne k) =
      ((dirichletLaplacianEigenvalues hΩ_bdd hΩ_ne k) ^ (-s)) •
        dirichletLaplacianBasis hΩ_bdd hΩ_ne k :=
  hilbertBasisDiagCLM_apply_basis (dirichletLaplacianBasis hΩ_bdd hΩ_ne)
    (memℓp_infty_invNegLaplacianEigenvalues hΩ_bdd hΩ_ne hs) k

/-- `Papers.«arxiv-2504.01360».invNegLaplacianOp` is self-adjoint unconditionally. -/
theorem isSelfAdjoint_invNegLaplacianOp (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) (s : ℝ) :
    IsSelfAdjoint (invNegLaplacianOp hΩ_bdd hΩ_ne s) :=
  isSelfAdjoint_hilbertBasisDiagCLM _ _

/-- `Papers.«arxiv-2504.01360».invNegLaplacianOp` is positive on $L^2(\Omega)$ for all
$s \in \mathbb{R}$. -/
theorem isPositive_invNegLaplacianOp (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) (s : ℝ) : (invNegLaplacianOp hΩ_bdd hΩ_ne s).IsPositive :=
  isPositive_hilbertBasisDiagCLM _ fun k ↦
    Real.rpow_nonneg (dirichletLaplacianEigenvalues_pos hΩ_bdd hΩ_ne k).le _

/-- **Injectivity of $(-\Delta)^{-s}$ for all $s \ge 0$ (hence all $s > 0$) in any dimension**. -/
theorem ker_invNegLaplacianOp_eq_bot (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) {s : ℝ} (hs : 0 ≤ s) :
    LinearMap.ker
      (invNegLaplacianOp hΩ_bdd hΩ_ne s : Lp ℝ 2 (volume.restrict (SetLike.coe Ω)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) = ⊥ :=
  (ker_hilbertBasisDiagCLM_eq_bot_iff _
    (memℓp_infty_invNegLaplacianEigenvalues hΩ_bdd hΩ_ne hs)).2 fun k ↦
      (Real.rpow_pos_of_pos (dirichletLaplacianEigenvalues_pos hΩ_bdd hΩ_ne k) _).ne'
variable {instM : MeasurableSpace (Lp ℝ 2 (volume.restrict (SetLike.coe Ω)))}
  {hB : BorelSpace (Lp ℝ 2 (volume.restrict (SetLike.coe Ω)))}

/-- Centered Gaussian measure for $(-\Delta)^{-s}$ on $L^2(\Omega)$. -/
def invNegLaplacianGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) (s : ℝ) :
    Measure (Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) :=
  let _ := instM; have := hB
  hilbertGaussian 0 (invNegLaplacianOp hΩ_bdd hΩ_ne s)

/-- Unfolding identity for `Papers.«arxiv-2504.01360».invNegLaplacianGaussian`. -/
theorem invNegLaplacianGaussian_def (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) (s : ℝ) :
    invNegLaplacianGaussian (instM := instM) (hB := hB) hΩ_bdd hΩ_ne s =
      let _ := instM; have := hB; hilbertGaussian 0 (invNegLaplacianOp hΩ_bdd hΩ_ne s) := by rfl

instance instIsGaussianInvNegLaplacianGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) (s : ℝ) :
    IsGaussian (invNegLaplacianGaussian (instM := instM) (hB := hB) hΩ_bdd hΩ_ne s) := by
  let _ := instM; have := hB; rw [invNegLaplacianGaussian_def]; infer_instance

/-- The Bochner mean of `Papers.«arxiv-2504.01360».invNegLaplacianGaussian` is `0`. -/
@[simp] theorem integral_invNegLaplacianGaussian (hΩ_bdd : IsBounded (SetLike.coe Ω))
    (hΩ_ne : (SetLike.coe Ω).Nonempty) (s : ℝ) :
    ∫ q, q ∂(invNegLaplacianGaussian (instM := instM) (hB := hB) hΩ_bdd hΩ_ne s) = 0 := by
  let _ := instM; have := hB; exact integral_hilbertGaussian 0 (invNegLaplacianOp hΩ_bdd hΩ_ne s)
end GeneralDomain

private lemma intervalDomain_eigenvalue_rpow_eq {a b : ℝ} (hab : a < b) (s : ℝ) (k : ℕ) :
    (dirichletLaplacianEigenvalues TauCeti.PDE.isBounded_intervalDomain
        (TauCeti.PDE.nonempty_intervalDomain_iff.2 hab) k) ^ (-s) =
      (Real.pi / (b - a)) ^ (-2 * s) * (((k + 1 : ℕ) : ℝ) ^ (-2 * s)) := by
  rw [dirichletLaplacianEigenvalues_intervalDomain_eq hab k]
  have hpi : 0 < Real.pi / (b - a) := div_pos Real.pi_pos (sub_pos.2 hab)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
  rw [show (((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2 =
      (((k + 1 : ℕ) : ℝ) * (Real.pi / (b - a))) ^ (2 : ℝ) by rw [Real.rpow_two, mul_div_assoc],
    ← Real.rpow_mul (mul_pos hk_pos hpi).le, Real.mul_rpow hk_pos.le hpi.le]; ring_nf

/-- On `(a, b)`, the singular values of `invNegLaplacianOp` are summable iff `1 / 2 < s`. -/
theorem summable_invNegLaplacianEigenvalues_intervalDomain_iff {a b : ℝ} (hab : a < b) (s : ℝ) :
    Summable (fun k ↦
      |(dirichletLaplacianEigenvalues TauCeti.PDE.isBounded_intervalDomain
        (TauCeti.PDE.nonempty_intervalDomain_iff.2 hab) k) ^ (-s)|) ↔ 1 / 2 < s := by
  have hc_pos : 0 < (Real.pi / (b - a)) ^ (-2 * s) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos (sub_pos.2 hab)) _
  have heq : (fun k : ℕ ↦ |(dirichletLaplacianEigenvalues
        TauCeti.PDE.isBounded_intervalDomain (TauCeti.PDE.nonempty_intervalDomain_iff.2 hab) k) ^
        (-s)|) = fun k : ℕ ↦ (Real.pi / (b - a)) ^ (-2 * s) * (((k + 1 : ℕ) : ℝ) ^ (-2 * s)) :=
    funext fun k ↦ by
      rw [intervalDomain_eigenvalue_rpow_eq hab s k,
        abs_of_pos (mul_pos hc_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.succ_pos k)) _))]
  rw [heq, summable_mul_left_iff hc_pos.ne']
  have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-2 * s)) ↔
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 * s)) := by
    simpa [Nat.cast_add, Nat.cast_one, add_comm] using
      (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-2 * s)) 1)
  rw [hshift, Real.summable_nat_rpow]; constructor <;> intro h <;> linarith

/-- Trace-class membership of `invNegLaplacianOp` on $L^2(a, b)$ whenever `1 / 2 < s`. -/
theorem invNegLaplacianOp_intervalDomain_mem_traceClass {a b : ℝ} (hab : a < b) {s : ℝ}
    (hs : 1 / 2 < s) :
    invNegLaplacianOp TauCeti.PDE.isBounded_intervalDomain
      (TauCeti.PDE.nonempty_intervalDomain_iff.2 hab) s ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b))))
        (Lp ℝ 2 (volume.restrict
          (SetLike.coe (TauCeti.PDE.intervalDomain a b))))).finiteSubmodule :=
  hilbertBasisDiagCLM_mem_traceClass _
    ((summable_invNegLaplacianEigenvalues_intervalDomain_iff hab s).2 hs)

section IntervalGaussian
variable {a b : ℝ} (hab : a < b)
  [instM : MeasurableSpace
    (Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b))))]
  [hB : BorelSpace (Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b))))]

/-- On `(a, b)` for `1 / 2 < s`, centered covariance of `invNegLaplacianGaussian`. -/
theorem centeredCovarianceOperator_invNegLaplacianGaussian_intervalDomain {s : ℝ}
    (hs : 1 / 2 < s) :
    centeredCovarianceOperator (invNegLaplacianGaussian (instM := instM) (hB := hB)
      TauCeti.PDE.isBounded_intervalDomain (TauCeti.PDE.nonempty_intervalDomain_iff.2 hab) s) =
      invNegLaplacianOp TauCeti.PDE.isBounded_intervalDomain
        (TauCeti.PDE.nonempty_intervalDomain_iff.2 hab) s :=
  centeredCovarianceOperator_hilbertGaussian 0 (isPositive_invNegLaplacianOp _ _ s)
    (invNegLaplacianOp_intervalDomain_mem_traceClass hab hs)

/-- On `(a, b)` for `1 / 2 < s`, `invNegLaplacianGaussian` is open-positive on $L^2(a, b)$. -/
theorem isOpenPosMeasure_invNegLaplacianGaussian_intervalDomain {s : ℝ} (hs : 1 / 2 < s) :
    (invNegLaplacianGaussian (instM := instM) (hB := hB) TauCeti.PDE.isBounded_intervalDomain
      (TauCeti.PDE.nonempty_intervalDomain_iff.2 hab) s).IsOpenPosMeasure := by
  refine IsGaussian.isOpenPosMeasure_of_ker_centeredCovarianceOperator_eq_bot ?_
  rw [centeredCovarianceOperator_invNegLaplacianGaussian_intervalDomain hab hs]
  exact ker_invNegLaplacianOp_eq_bot _ _ (by linarith)

/-- Full support of `invNegLaplacianGaussian` on $L^2(a, b)$ when `1 / 2 < s`. -/
theorem support_invNegLaplacianGaussian_intervalDomain {s : ℝ} (hs : 1 / 2 < s) :
    (invNegLaplacianGaussian (instM := instM) (hB := hB) TauCeti.PDE.isBounded_intervalDomain
      (TauCeti.PDE.nonempty_intervalDomain_iff.2 hab) s).support = Set.univ := by
  have := isOpenPosMeasure_invNegLaplacianGaussian_intervalDomain hab hs
  exact Measure.support_eq_univ
end IntervalGaussian

/-- **Positive witnesses on $(0, 1)$ for Examples 1 and 2** ($s = 3/2, 8/5$, `sqExp`,
`perSqExp`). -/
theorem unitInterval_gaussian_priors_examples :
    let instM : MeasurableSpace (Lp ℝ 2 (volume.restrict
      (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))) := borel _
    have hB : BorelSpace (Lp ℝ 2 (volume.restrict
      (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))) := ⟨rfl⟩
    let hbdd := TauCeti.PDE.isBounded_intervalDomain (a := (0 : ℝ)) (b := 1)
    let hne := TauCeti.PDE.nonempty_intervalDomain_iff.2 zero_lt_one
    (centeredCovarianceOperator (invNegLaplacianGaussian (instM := instM) (hB := hB)
      hbdd hne (3 / 2)) = invNegLaplacianOp hbdd hne (3 / 2) ∧
      (invNegLaplacianGaussian (instM := instM) (hB := hB)
        hbdd hne (3 / 2)).support = Set.univ) ∧
    (centeredCovarianceOperator (invNegLaplacianGaussian (instM := instM) (hB := hB)
      hbdd hne (8 / 5)) = invNegLaplacianOp hbdd hne (8 / 5) ∧
      (invNegLaplacianGaussian (instM := instM) (hB := hB)
        hbdd hne (8 / 5)).support = Set.univ) ∧
    (centeredCovarianceOperator (sqExpGaussian (instM := instM) (hB := hB) hbdd 0.05) =
      sqExpCovOp hbdd 0.05 ∧
      (sqExpGaussian (instM := instM) (hB := hB) hbdd 0.05).support = Set.univ) ∧
    (centeredCovarianceOperator (perSqExpGaussian (instM := instM) (hB := hB) hbdd 1 1) =
      perSqExpCovOp hbdd 1 1) :=
  let instM : MeasurableSpace (Lp ℝ 2 (volume.restrict
    (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))) := borel _
  have hB : BorelSpace (Lp ℝ 2 (volume.restrict
    (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))) := ⟨rfl⟩
  ⟨⟨centeredCovarianceOperator_invNegLaplacianGaussian_intervalDomain zero_lt_one (by norm_num),
      support_invNegLaplacianGaussian_intervalDomain zero_lt_one (by norm_num)⟩,
    ⟨centeredCovarianceOperator_invNegLaplacianGaussian_intervalDomain zero_lt_one (by norm_num),
      support_invNegLaplacianGaussian_intervalDomain zero_lt_one (by norm_num)⟩,
    ⟨centeredCovarianceOperator_sqExpGaussian _ (by norm_num),
      support_sqExpGaussian _ (by norm_num)⟩, centeredCovarianceOperator_perSqExpGaussian _ 1 1⟩

/-- **Source Erratum (`\label{prior3}`, line 1101)**: on `(a, b)` for `0 ≤ s ≤ 1 / 2`,
`invNegLaplacianOp` is **not** trace-class and has `nuclearENorm = ⊤`. -/
theorem not_mem_traceClass_invNegLaplacianOp_of_le_half {a b : ℝ} (hab : a < b) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) : (invNegLaplacianOp TauCeti.PDE.isBounded_intervalDomain
      (TauCeti.PDE.nonempty_intervalDomain_iff.2 hab) s).nuclearENorm = ⊤ ∧
      invNegLaplacianOp TauCeti.PDE.isBounded_intervalDomain
        (TauCeti.PDE.nonempty_intervalDomain_iff.2 hab) s ∉
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
          (Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b))))
          (Lp ℝ 2 (volume.restrict
            (SetLike.coe (TauCeti.PDE.intervalDomain a b))))).finiteSubmodule := by
  let hbdd := TauCeti.PDE.isBounded_intervalDomain (a := a) (b := b)
  let hne := TauCeti.PDE.nonempty_intervalDomain_iff.2 hab
  let T := invNegLaplacianOp hbdd hne s; let basis := dirichletLaplacianBasis hbdd hne
  have hnot_mem : T ∉ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b))))
      (Lp ℝ 2 (volume.restrict
        (SetLike.coe (TauCeti.PDE.intervalDomain a b))))).finiteSubmodule := by
    intro hmem; have hdiag := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass
      hmem basis
    have heq : (fun k : ℕ ↦ ‖⟪basis k, T (basis k)⟫_ℝ‖) =
        fun k : ℕ ↦ |(dirichletLaplacianEigenvalues hbdd hne k) ^ (-s)| := by
      ext k; rw [show T = invNegLaplacianOp hbdd hne s from rfl,
        invNegLaplacianOp_apply_basis hbdd hne hs0 k, inner_smul_right,
        real_inner_self_eq_norm_sq, basis.orthonormal.1 k, one_pow, mul_one, Real.norm_eq_abs]
    rw [heq, summable_invNegLaplacianEigenvalues_intervalDomain_iff hab s] at hdiag; linarith
  have htop : T.nuclearENorm = ⊤ := by
    by_contra hlt; apply hnot_mem
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact lt_top_iff_ne_top.2 hlt
  exact ⟨htop, hnot_mem⟩

/-- **Refutation of `\label{prior3}` without `s > d / 2`**: on `(a, b)` for `0 ≤ s ≤ 1 / 2`,
no Gaussian Borel probability measure on $L^2(a, b)$ has centered covariance $(-\Delta)^{-s}$. -/
theorem not_exists_isGaussian_centeredCovarianceOperator_eq_invNegLaplacianOp {a b : ℝ}
    (hab : a < b)
    [MeasurableSpace (Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b))))]
    [BorelSpace (Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b))))]
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    ¬ ∃ μ : Measure (Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b)))),
      IsGaussian μ ∧ centeredCovarianceOperator μ = invNegLaplacianOp
        TauCeti.PDE.isBounded_intervalDomain
        (TauCeti.PDE.nonempty_intervalDomain_iff.2 hab) s := by
  rintro ⟨μ, hμ_gauss, hcov⟩
  have htc := centeredCovarianceOperator_mem_traceClass (IsGaussian.memLp_two_id (μ := μ))
  rw [hcov] at htc; exact (not_mem_traceClass_invNegLaplacianOp_of_le_half hab hs0 hs).2 htc

/-- Explicit counterexample at `s = 1 / 2` on `(0, 1)`. -/
theorem not_exists_isGaussian_cov_invNegLaplacianOp_unitInterval :
    let _ : MeasurableSpace (Lp ℝ 2 (volume.restrict
      (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))) := borel _
    have : BorelSpace (Lp ℝ 2 (volume.restrict
      (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))) := ⟨rfl⟩
    let hbdd := TauCeti.PDE.isBounded_intervalDomain (a := (0 : ℝ)) (b := 1)
    let hne := TauCeti.PDE.nonempty_intervalDomain_iff.2 zero_lt_one
    (invNegLaplacianOp hbdd hne (1 / 2)).nuclearENorm = ⊤ ∧ ¬ ∃ μ : Measure (Lp ℝ 2
      (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))), IsGaussian μ ∧
        centeredCovarianceOperator μ = invNegLaplacianOp hbdd hne (1 / 2) :=
  let _ : MeasurableSpace (Lp ℝ 2 (volume.restrict
    (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))) := borel _
  have : BorelSpace (Lp ℝ 2 (volume.restrict
    (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))) := ⟨rfl⟩
  ⟨(not_mem_traceClass_invNegLaplacianOp_of_le_half zero_lt_one (by norm_num) (le_refl _)).1,
    not_exists_isGaussian_centeredCovarianceOperator_eq_invNegLaplacianOp
      zero_lt_one (by norm_num) (le_refl _)⟩
end FractionalInverseLaplacian
end Papers.arxiv_2504_01360
