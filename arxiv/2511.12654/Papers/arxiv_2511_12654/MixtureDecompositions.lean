module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.GinibreCorrelations
public import Papers.arxiv_2511_12654.DeterminantalBounds

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Determinantal Mixture Decompositions Inside and Outside the Disk

This module formalizes the determinantal mixture decompositions of the complex Ginibre ensemble
$\mathcal{G}_N$ restricted to $\{|z| > R\}$ and $\{|z| < R\}$, both unconditioned and
conditioned on the overcrowding event $\#\{\lambda : |\lambda| > R\} = m$, corresponding to
Propositions 2.1, 2.2, and 2.3 (Equations (2.3)–(2.7)) of Offer Kopelevitch, *The Ginibre Ensemble
Conditioned on an Overcrowding Event* (`arXiv:2511.12654`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Real Topology

namespace Papers.arxiv_2511_12654

public section

/-! ### 1. Unconditioned and Conditioned Ginibre `k`-Tuple Expectations -/

/-- Unconditioned `k`-tuple outer expectation of $\mathcal{G}_N$ restricted to $\{|z| > R\}$. -/
noncomputable def ginibreOuterSumExp (N k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) : ℂ :=
  ∫ lam : Fin N → ℂ,
    (∑ ι : Fin k ↪ Fin N,
      (∏ a : Fin k, if R < ‖lam (ι a)‖ then (1 : ℂ) else 0) * f (lam ∘ ι))
    ∂(ginibreMeasure N)

/-- Unfolding lemma for `ginibreOuterSumExp`. -/
theorem ginibreOuterSumExp_def (N k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) :
    ginibreOuterSumExp N k R f =
      ∫ lam : Fin N → ℂ,
        (∑ ι : Fin k ↪ Fin N,
          (∏ a : Fin k, if R < ‖lam (ι a)‖ then (1 : ℂ) else 0) * f (lam ∘ ι))
        ∂(ginibreMeasure N) := by
  dsimp only [ginibreOuterSumExp]

/-- Unconditioned `k`-tuple inner expectation of $\mathcal{G}_N$ restricted to $\{|z| < R\}$. -/
noncomputable def ginibreInnerSumExp (N k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) : ℂ :=
  ∫ lam : Fin N → ℂ,
    (∑ ι : Fin k ↪ Fin N,
      (∏ a : Fin k, if ‖lam (ι a)‖ < R then (1 : ℂ) else 0) * f (lam ∘ ι))
    ∂(ginibreMeasure N)

/-- Unfolding lemma for `ginibreInnerSumExp`. -/
theorem ginibreInnerSumExp_def (N k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) :
    ginibreInnerSumExp N k R f =
      ∫ lam : Fin N → ℂ,
        (∑ ι : Fin k ↪ Fin N,
          (∏ a : Fin k, if ‖lam (ι a)‖ < R then (1 : ℂ) else 0) * f (lam ∘ ι))
        ∂(ginibreMeasure N) := by
  dsimp only [ginibreInnerSumExp]

/-- Probability $\mathbb{P}_{\mathcal{G}_N}(\#\{\lambda : |\lambda| > R\} = m)$ under the
size-`N` complex Ginibre ensemble. -/
noncomputable def ginibreProbOuterCount (N : ℕ) (R : ℝ) (m : ℕ) : ℝ :=
  (ginibreMeasure N).real (outerCountEvent N R m)

/-- Unfolding lemma for `ginibreProbOuterCount`. -/
theorem ginibreProbOuterCount_def (N : ℕ) (R : ℝ) (m : ℕ) :
    ginibreProbOuterCount N R m = (ginibreMeasure N).real (outerCountEvent N R m) := by
  dsimp only [ginibreProbOuterCount]

/-- Conditioned `k`-tuple outer sum expectation given $\#\{\lambda : |\lambda| > R\} = m$. -/
noncomputable def condGinibreOuterSumExp (N m k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) : ℂ :=
  Complex.ofReal (ginibreProbOuterCount N R m)⁻¹ *
    ∫ lam in outerCountEvent N R m,
      (∑ ι : Fin k ↪ Fin N,
        (∏ a : Fin k, if R < ‖lam (ι a)‖ then (1 : ℂ) else 0) * f (lam ∘ ι))
      ∂(ginibreMeasure N)

/-- Unfolding lemma for `condGinibreOuterSumExp`. -/
theorem condGinibreOuterSumExp_def (N m k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) :
    condGinibreOuterSumExp N m k R f =
      Complex.ofReal (ginibreProbOuterCount N R m)⁻¹ *
        ∫ lam in outerCountEvent N R m,
          (∑ ι : Fin k ↪ Fin N,
            (∏ a : Fin k, if R < ‖lam (ι a)‖ then (1 : ℂ) else 0) * f (lam ∘ ι))
          ∂(ginibreMeasure N) := by
  dsimp only [condGinibreOuterSumExp]

/-- Conditioned `k`-tuple inner sum expectation given $\#\{\lambda : |\lambda| > R\} = m$. -/
noncomputable def condGinibreInnerSumExp (N m k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) : ℂ :=
  Complex.ofReal (ginibreProbOuterCount N R m)⁻¹ *
    ∫ lam in outerCountEvent N R m,
      (∑ ι : Fin k ↪ Fin N,
        (∏ a : Fin k, if ‖lam (ι a)‖ < R then (1 : ℂ) else 0) * f (lam ∘ ι))
      ∂(ginibreMeasure N)

/-- Unfolding lemma for `condGinibreInnerSumExp`. -/
theorem condGinibreInnerSumExp_def (N m k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) :
    condGinibreInnerSumExp N m k R f =
      Complex.ofReal (ginibreProbOuterCount N R m)⁻¹ *
        ∫ lam in outerCountEvent N R m,
          (∑ ι : Fin k ↪ Fin N,
            (∏ a : Fin k, if ‖lam (ι a)‖ < R then (1 : ℂ) else 0) * f (lam ∘ ι))
          ∂(ginibreMeasure N) := by
  dsimp only [condGinibreInnerSumExp]

/-- Normalized `k`-tuple conditioned outer expectation
$\mathbb{E}_{(\lambda_1,\dots,\lambda_k) \sim (\mathcal{G}_{N,c,R}|_{|z| > R})^{\wedge k}}[f]$,
normalized by `(m.descFactorial k)⁻¹ = (k! * Nat.choose m k)⁻¹` over ordered distinct `k`-tuples
(`GinibreOvercrowdingRMTA2.tex` §1 Notations L172 and Lemma 4.1 L575 repair). -/
noncomputable def condGinibreOuterSubsetExp (N m k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) : ℂ :=
  Complex.ofReal (Nat.descFactorial m k : ℝ)⁻¹ * condGinibreOuterSumExp N m k R f

/-- Unfolding lemma for `condGinibreOuterSubsetExp` (normalization by
`(m.descFactorial k)⁻¹ = (k! * Nat.choose m k)⁻¹` over ordered distinct `k`-tuples). -/
theorem condGinibreOuterSubsetExp_def (N m k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) :
    condGinibreOuterSubsetExp N m k R f =
      Complex.ofReal (Nat.descFactorial m k : ℝ)⁻¹ * condGinibreOuterSumExp N m k R f := by
  dsimp only [condGinibreOuterSubsetExp]

/-- Normalized `k`-tuple conditioned inner expectation
$\mathbb{E}_{(\lambda_1,\dots,\lambda_k) \sim (\mathcal{G}_{N,c,R}|_{|z| < R})^{\wedge k}}[f]$,
normalized by `((N - m).descFactorial k)⁻¹ = (k! * Nat.choose (N - m) k)⁻¹` over ordered distinct
`k`-tuples (`GinibreOvercrowdingRMTA2.tex` §1 Notations L172 and Lemma 4.1 L575 repair). -/
noncomputable def condGinibreInnerSubsetExp (N m k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) : ℂ :=
  Complex.ofReal (Nat.descFactorial (N - m) k : ℝ)⁻¹ * condGinibreInnerSumExp N m k R f

/-- Unfolding lemma for `condGinibreInnerSubsetExp` (normalization by
`((N - m).descFactorial k)⁻¹ = (k! * Nat.choose (N - m) k)⁻¹` over ordered distinct
`k`-tuples). -/
theorem condGinibreInnerSubsetExp_def (N m k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) :
    condGinibreInnerSubsetExp N m k R f =
      Complex.ofReal (Nat.descFactorial (N - m) k : ℝ)⁻¹ *
        condGinibreInnerSumExp N m k R f := by
  dsimp only [condGinibreInnerSubsetExp]

/-- Unconditioned `k`-tuple expectation
$\mathbb{E}_{(\lambda_1,\dots,\lambda_k) \sim \mathcal{G}_N^{\wedge k}}[f]$ of the size-`N`
complex Ginibre ensemble, normalized by `(N.descFactorial k)⁻¹ = (k! * Nat.choose N k)⁻¹` over
ordered distinct `k`-tuples (`GinibreOvercrowdingRMTA2.tex` §1 Notations L172 and Lemma 4.1 L575
repair). -/
noncomputable def ginibreSubsetExp (N k : ℕ) (f : (Fin k → ℂ) → ℂ) : ℂ :=
  Complex.ofReal (Nat.descFactorial N k : ℝ)⁻¹ *
    ∫ lam : Fin N → ℂ, (∑ ι : Fin k ↪ Fin N, f (lam ∘ ι)) ∂(ginibreMeasure N)

/-- Unfolding lemma for `ginibreSubsetExp` (normalization by
`(N.descFactorial k)⁻¹ = (k! * Nat.choose N k)⁻¹` over ordered distinct `k`-tuples). -/
theorem ginibreSubsetExp_def (N k : ℕ) (f : (Fin k → ℂ) → ℂ) :
    ginibreSubsetExp N k f =
      Complex.ofReal (Nat.descFactorial N k : ℝ)⁻¹ *
        ∫ lam : Fin N → ℂ, (∑ ι : Fin k ↪ Fin N, f (lam ∘ ι)) ∂(ginibreMeasure N) := by
  dsimp only [ginibreSubsetExp]

/-- Normalized `k`-subset expectation of the scaled Ginibre ensemble $\alpha \cdot \mathcal{G}_N$.
-/
noncomputable def scaledGinibreSubsetExp (N k : ℕ) (α : ℝ) (f : (Fin k → ℂ) → ℂ) : ℂ :=
  ginibreSubsetExp N k (fun x ↦ f (fun a ↦ Complex.ofReal α * x a))

/-- Unfolding lemma for `scaledGinibreSubsetExp`. -/
theorem scaledGinibreSubsetExp_def (N k : ℕ) (α : ℝ) (f : (Fin k → ℂ) → ℂ) :
    scaledGinibreSubsetExp N k α f =
      ginibreSubsetExp N k (fun x ↦ f (fun a ↦ Complex.ofReal α * x a)) := by
  dsimp only [scaledGinibreSubsetExp]

/-! ### 2. Determinantal Correlation Representations for Unconditioned Ensembles -/

/-- For $0 < N$, $k \le N$, and bounded measurable $f$, `ginibreSubsetExp N k f` equals the
determinantal `k`-subset expectation with kernel `ginibreKernel N`. -/
theorem ginibreSubsetExp_eq_detSubsetExpectation {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    ginibreSubsetExp N k f =
      detSubsetExpectation MeasureTheory.volume (ginibreKernel N) N f := by
  rw [ginibreSubsetExp_def, detSubsetExpectation_def, detSumExpectation_def,
    ginibre_correlation_eq_det hN hk hf_meas hf_bound]
  simp_rw [detCorrelation_def, detKernelMatrix_def]
  congr 2

/-- Rescaled Ginibre correlation kernel $\alpha^{-2} K_N(\alpha^{-1} z, \alpha^{-1} w)$. -/
noncomputable def scaledGinibreKernel (N : ℕ) (α : ℝ) (z w : ℂ) : ℂ :=
  Complex.ofReal (α ^ 2)⁻¹ * ginibreKernel N (Complex.ofReal α⁻¹ * z) (Complex.ofReal α⁻¹ * w)

/-- Unfolding lemma for `scaledGinibreKernel`. -/
theorem scaledGinibreKernel_def (N : ℕ) (α : ℝ) (z w : ℂ) :
    scaledGinibreKernel N α z w =
      Complex.ofReal (α ^ 2)⁻¹ *
        ginibreKernel N (Complex.ofReal α⁻¹ * z) (Complex.ofReal α⁻¹ * w) := by
  dsimp only [scaledGinibreKernel]

/-- For $0 < N$, $k \le N$, $\alpha > 0$, and bounded measurable $f$, `scaledGinibreSubsetExp`
equals the determinantal `k`-subset expectation with kernel `scaledGinibreKernel N α`. -/
theorem scaledGinibreSubsetExp_eq_detSubsetExpectation {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    {α : ℝ} (hα : 0 < α) {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    scaledGinibreSubsetExp N k α f =
      detSubsetExpectation MeasureTheory.volume (scaledGinibreKernel N α) N f := by
  have hscale_meas : Measurable (fun x : Fin k → ℂ ↦ f (fun a ↦ Complex.ofReal α * x a)) :=
    hf_meas.comp (measurable_pi_iff.mpr fun a ↦
      measurable_const.mul (measurable_pi_apply a))
  obtain ⟨C, hC⟩ := hf_bound
  rw [scaledGinibreSubsetExp_def,
    ginibreSubsetExp_eq_detSubsetExpectation hN hk hscale_meas ⟨C, fun x ↦ hC _⟩,
    detSubsetExpectation_def, detSubsetExpectation_def, detSumExpectation_def,
    detSumExpectation_def]
  congr 1
  rw [← MeasureTheory.volume_pi]
  let φ : (Fin k → ℂ) ≃ᵐ (Fin k → ℂ) := (Homeomorph.smulOfNeZero α hα.ne').toMeasurableEquiv
  have hfinrank : Module.finrank ℝ (Fin k → ℂ) = 2 * k := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Complex.finrank_real_complex, smul_eq_mul, mul_comm]
  have hmp : MeasurePreserving φ volume ((ENNReal.ofReal ((α ^ 2)⁻¹ ^ k)) • volume) := by
    refine ⟨φ.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply φ.measurable hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hpre : φ ⁻¹' s = α⁻¹ • s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hα.ne'),
        inv_inv, φ, Homeomorph.toMeasurableEquiv_coe, Homeomorph.smulOfNeZero_apply]
    rw [hpre, MeasureTheory.Measure.addHaar_smul volume α⁻¹ s, hfinrank,
      abs_of_pos (pow_pos (inv_pos.mpr hα) _), inv_pow, pow_mul, inv_pow]
  have hdet_scale : ∀ x : Fin k → ℂ,
      detCorrelation (scaledGinibreKernel N α) x =
        Complex.ofReal ((α ^ 2)⁻¹ ^ k) *
          detCorrelation (ginibreKernel N) (fun a ↦ Complex.ofReal α⁻¹ * x a) := by
    intro x
    rw [detCorrelation_def, detCorrelation_def, detKernelMatrix_def, detKernelMatrix_def]
    have hmat : (Matrix.of fun a b : Fin k ↦ scaledGinibreKernel N α (x a) (x b)) =
        Complex.ofReal (α ^ 2)⁻¹ •
          Matrix.of fun a b : Fin k ↦
            ginibreKernel N (Complex.ofReal α⁻¹ * x a) (Complex.ofReal α⁻¹ * x b) := by
      ext a b
      simp [scaledGinibreKernel_def]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    congr 1
    exact (Complex.ofReal_pow _ _).symm
  have hcongr :
      (fun x : Fin k → ℂ ↦ f (φ x) * detCorrelation (scaledGinibreKernel N α) (φ x)) =
      fun x : Fin k → ℂ ↦ ((α ^ 2)⁻¹ ^ k : ℝ) •
        (f (fun a ↦ Complex.ofReal α * x a) *
          detCorrelation (ginibreKernel N) x) := by
    ext x
    have hφx : φ x = fun a ↦ Complex.ofReal α * x a := by
      ext a
      change α • x a = Complex.ofReal α * x a
      rw [Complex.real_smul]
    have hinv : (fun a : Fin k ↦ Complex.ofReal α⁻¹ * (φ x a)) = x := by
      ext a
      rw [hφx, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hα.ne', Complex.ofReal_one,
        one_mul]
    rw [hdet_scale (φ x), hinv, hφx, Complex.real_smul, Complex.ofReal_pow]
    ring
  have hsm :
      ((α ^ 2)⁻¹ ^ k : ℝ) •
        (∫ x : Fin k → ℂ, f x * detCorrelation (scaledGinibreKernel N α) x) =
      ((α ^ 2)⁻¹ ^ k : ℝ) •
        ∫ x : Fin k → ℂ, (f fun a ↦ Complex.ofReal α * x a) *
          detCorrelation (ginibreKernel N) x := by
    have h1 :
        ((α ^ 2)⁻¹ ^ k : ℝ) •
          (∫ x : Fin k → ℂ, f x * detCorrelation (scaledGinibreKernel N α) x) =
        ∫ x : Fin k → ℂ, f x * detCorrelation (scaledGinibreKernel N α) x ∂
          ((ENNReal.ofReal ((α ^ 2)⁻¹ ^ k)) • volume) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    have hmp_int := hmp.integral_comp'
      (fun x : Fin k → ℂ ↦ f x * detCorrelation (scaledGinibreKernel N α) x)
    rw [h1, ← hmp_int, hcongr, integral_smul]
  exact (smul_right_injective ℂ (by positivity : ((α ^ 2)⁻¹ ^ k : ℝ) ≠ 0) hsm).symm

/-! ### 3. Unconditioned and Conditioned Subset Mixture Decompositions -/

private lemma det_weighted_rankOne_eq_sum_subset {k N : ℕ} (hk : k ≤ N) (w : Fin N → ℂ)
    (A B : Fin k → Fin N → ℂ) :
    (Matrix.of fun a b : Fin k ↦ ∑ j : Fin N, w j * A a j * B b j).det =
      ∑ S : SubsetOfCard N k, (∏ j ∈ S.1, w j) *
        (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S.1, A a j * B b j).det := by
  classical
  have h1 := sum_det_subset_eq_det hk (fun a j ↦ w j * A a j) B Finset.univ
  have huniv : ∀ S : SubsetOfCard N k, S.1 ⊆ Finset.univ := fun _ _ _ ↦ Finset.mem_univ _
  simp_rw [huniv, ite_true] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hL : (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S.1, w j * A a j * B b j).det =
      ∑ u : Fin k → S.1,
        (Matrix.of fun a b : Fin k ↦ w (u b).1 * A a (u b).1 * B b (u b).1).det := by
    rw [Matrix.det_apply]
    have hcoe : ∀ σ : Equiv.Perm (Fin k),
        (∏ i : Fin k, (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S.1, w j * A a j * B b j) (σ i) i) =
        ∑ u : Fin k → S.1, ∏ i : Fin k, w (u i).1 * A (σ i) (u i).1 * B i (u i).1 := by
      intro σ
      simp only [Matrix.of_apply]
      have hcs : (∏ i : Fin k, ∑ j ∈ S.1, w j * A (σ i) j * B i j) =
          ∏ i : Fin k, ∑ j : S.1, w j.1 * A (σ i) j.1 * B i j.1 :=
        Finset.prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort S.1 _).symm
      rw [hcs, Fintype.prod_sum]
    have hmul_s :
        (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
          ∏ i : Fin k, (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S.1, w j * A a j * B b j) (σ i) i) =
        ∑ σ : Equiv.Perm (Fin k), ∑ u : Fin k → S.1,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin k, w (u i).1 * A (σ i) (u i).1 * B i (u i).1 := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      rw [hcoe σ, Finset.mul_sum]
    rw [hmul_s, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  have hR : (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S.1, A a j * B b j).det =
      ∑ u : Fin k → S.1,
        (Matrix.of fun a b : Fin k ↦ A a (u b).1 * B b (u b).1).det := by
    rw [Matrix.det_apply]
    have hcoe : ∀ σ : Equiv.Perm (Fin k),
        (∏ i : Fin k, (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S.1, A a j * B b j) (σ i) i) =
        ∑ u : Fin k → S.1, ∏ i : Fin k, A (σ i) (u i).1 * B i (u i).1 := by
      intro σ
      simp only [Matrix.of_apply]
      have hcs : (∏ i : Fin k, ∑ j ∈ S.1, A (σ i) j * B i j) =
          ∏ i : Fin k, ∑ j : S.1, A (σ i) j.1 * B i j.1 :=
        Finset.prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort S.1 _).symm
      rw [hcs, Fintype.prod_sum]
    have hmul_s :
        (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
          ∏ i : Fin k, (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S.1, A a j * B b j) (σ i) i) =
        ∑ σ : Equiv.Perm (Fin k), ∑ u : Fin k → S.1,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin k, A (σ i) (u i).1 * B i (u i).1 := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      rw [hcoe σ, Finset.mul_sum]
    rw [hmul_s, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hinj : Function.Injective u
  · have him : Finset.univ.image u = S.1.attach := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, Finset.card_attach, S.2]
    have hw_eq : (∏ b : Fin k, w (u b).1) = ∏ j ∈ S.1, w j := by
      calc (∏ b : Fin k, w (u b).1) = ∏ x ∈ Finset.univ.image u, w x.1 :=
            (Finset.prod_image (f := fun x : S.1 ↦ w x.1) (g := u) (s := Finset.univ)
              (fun _ _ _ _ h ↦ hinj h)).symm
        _ = ∏ x ∈ S.1.attach, w x.1 := by rw [him]
        _ = ∏ j ∈ S.1, w j := Finset.prod_attach S.1 w
    have hcol : (Matrix.of fun a b : Fin k ↦ w (u b).1 * A a (u b).1 * B b (u b).1).det =
        (∏ b : Fin k, w (u b).1) *
          (Matrix.of fun a b : Fin k ↦ A a (u b).1 * B b (u b).1).det := by
      rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
      have hprod_w : (∏ i : Fin k, w (u i).1 * A (σ i) (u i).1 * B i (u i).1) =
          (∏ i : Fin k, w (u i).1) * ∏ i : Fin k, A (σ i) (u i).1 * B i (u i).1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ by ring
      rw [hprod_w]; ring
    rw [hcol, hw_eq]
  · rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨b₁, b₂, hval, hne⟩ := hinj
    have hdetA : (Matrix.of fun a b : Fin k ↦ A a (u b).1).det = 0 :=
      Matrix.det_zero_of_column_eq (i := b₁) (j := b₂) hne fun a ↦ by dsimp; rw [hval]
    have hz1 : (Matrix.of fun a b : Fin k ↦ w (u b).1 * A a (u b).1 * B b (u b).1).det = 0 := by
      rw [Matrix.det_apply]
      have hfac :
          (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
            ∏ i : Fin k, (Matrix.of fun a b : Fin k ↦ w (u b).1 * A a (u b).1 * B b (u b).1)
              (σ i) i) =
          (∏ i : Fin k, w (u i).1 * B i (u i).1) *
            (Matrix.of fun a b : Fin k ↦ A a (u b).1).det := by
        rw [Matrix.det_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
        have hp : (∏ i : Fin k, w (u i).1 * A (σ i) (u i).1 * B i (u i).1) =
            (∏ i : Fin k, w (u i).1 * B i (u i).1) * ∏ i : Fin k, A (σ i) (u i).1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ by ring
        rw [hp]; ring
      rw [hfac, hdetA, mul_zero]
    have hz2 : (Matrix.of fun a b : Fin k ↦ A a (u b).1 * B b (u b).1).det = 0 := by
      rw [Matrix.det_apply]
      have hfac :
          (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
            ∏ i : Fin k, (Matrix.of fun a b : Fin k ↦ A a (u b).1 * B b (u b).1) (σ i) i) =
          (∏ i : Fin k, B i (u i).1) *
            (Matrix.of fun a b : Fin k ↦ A a (u b).1).det := by
        rw [Matrix.det_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
        have hp : (∏ i : Fin k, A (σ i) (u i).1 * B i (u i).1) =
            (∏ i : Fin k, B i (u i).1) * ∏ i : Fin k, A (σ i) (u i).1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ by ring
        rw [hp]; ring
      rw [hfac, hdetA, mul_zero]
    rw [hz1, hz2, mul_zero]

private lemma prod_eq_sum_superset_weight {N : ℕ} (a : Fin N → ℝ) (S : Finset (Fin N)) :
    (∏ j ∈ S, a j) =
      ∑ J : Finset (Fin N),
        if S ⊆ J then (∏ j ∈ J, a j) * (∏ j ∈ Finset.univ \ J, (1 - a j)) else 0 := by
  classical
  have h_expand : (∏ j ∈ S, a j) =
      ∑ T ∈ (Finset.univ \ S).powerset,
        (∏ j ∈ S, a j) * ((∏ j ∈ T, a j) * (∏ j ∈ (Finset.univ \ S) \ T, (1 - a j))) := by
    calc (∏ j ∈ S, a j) = (∏ j ∈ S, a j) * 1 := (mul_one _).symm
      _ = (∏ j ∈ S, a j) * ∏ j ∈ Finset.univ \ S, (a j + (1 - a j)) := by simp
      _ = (∏ j ∈ S, a j) * ∑ T ∈ (Finset.univ \ S).powerset,
            (∏ j ∈ T, a j) * (∏ j ∈ (Finset.univ \ S) \ T, (1 - a j)) := by
          rw [Finset.prod_add]
      _ = ∑ T ∈ (Finset.univ \ S).powerset,
            (∏ j ∈ S, a j) * ((∏ j ∈ T, a j) * (∏ j ∈ (Finset.univ \ S) \ T, (1 - a j))) :=
          Finset.mul_sum _ _ _
  rw [h_expand, ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun T : Finset (Fin N) ↦ S ∪ T)
    (fun J : Finset (Fin N) ↦ J \ S)
    (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
    (fun J _ ↦ Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)))
    (fun T hT ↦ by
      rw [Finset.mem_powerset, Finset.subset_sdiff] at hT
      exact Finset.union_sdiff_cancel_left hT.2.symm)
    (fun J hJ ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp hJ).2)
    (fun T hT ↦ ?_)
  rw [Finset.mem_powerset, Finset.subset_sdiff] at hT
  have hdisj : Disjoint S T := hT.2.symm
  have hset_eq : (Finset.univ \ S) \ T = Finset.univ \ (S ∪ T) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  rw [← mul_assoc, ← Finset.prod_union (s₁ := S) (s₂ := T) hdisj, hset_eq]

/-- Proposition 2.1 (`unconditioned set probability`, Equations 2.3–2.4 of `arXiv:2511.12654`):
for $0 < N$, $k \le N$, $R > 0$, and any bounded measurable
$f : (\mathrm{Fin}\,k \to \mathbb{C}) \to \mathbb{C}$,
the unconditioned `k`-tuple expectation of $\mathcal{G}_N$ restricted to $\{|z| > R\}$ is the
mixture over all $J \subseteq \{0,\dots,N-1\}$ of determinantal point processes with kernel
`ginibreOuterSubsetKernel N R J` and weight $\tilde{P}_J = \mathrm{subsetWeight}\,N\,R\,J$. -/
theorem ginibre_outer_unconditioned_mixture {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    {R : ℝ} (hR : 0 < R) {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    ginibreOuterSumExp N k R f =
      ∑ J : Finset (Fin N),
        Complex.ofReal (subsetWeight N R J) *
          detSumExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R J) f := by
  classical
  obtain ⟨Cf, hCf⟩ := hf_bound
  let indOut : (Fin k → ℂ) → ℂ := fun x ↦ ∏ a : Fin k, if R < ‖x a‖ then (1 : ℂ) else 0
  have hind_meas : Measurable indOut := by
    refine Finset.measurable_prod _ fun a _ ↦ ?_
    exact Measurable.ite (measurableSet_lt measurable_const
      (continuous_norm.measurable.comp (measurable_pi_apply a)))
      measurable_const measurable_const
  have hind_bound : ∀ x : Fin k → ℂ, ‖indOut x‖ ≤ 1 := by
    intro x
    dsimp [indOut]
    rw [norm_prod]
    have hprod_le : ∀ s : Finset (Fin k),
        (∏ a ∈ s, ‖if R < ‖x a‖ then (1 : ℂ) else 0‖) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : ‖if R < ‖x a‖ then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
        calc ‖if R < ‖x a‖ then (1 : ℂ) else 0‖ * ∏ b ∈ s, ‖if R < ‖x b‖ then (1 : ℂ) else 0‖
            ≤ 1 * 1 := mul_le_mul ha1 ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1
    exact hprod_le Finset.univ
  have hf'_meas : Measurable (fun x ↦ indOut x * f x) := hind_meas.mul hf_meas
  have hf'_bound : ∃ C : ℝ, ∀ x, ‖indOut x * f x‖ ≤ C :=
    ⟨max 0 Cf, fun x ↦ by
      rw [norm_mul]
      calc ‖indOut x‖ * ‖f x‖ ≤ 1 * max 0 Cf :=
            mul_le_mul (hind_bound x) ((hCf x).trans (le_max_right 0 Cf))
              (norm_nonneg _) zero_le_one
        _ = max 0 Cf := one_mul _⟩
  rw [ginibreOuterSumExp_def]
  have hcorr := ginibre_correlation_eq_det hN hk hf'_meas hf'_bound
  dsimp [indOut] at hcorr
  rw [hcorr]
  let a : Fin N → ℝ := fun j ↦ Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)
  have hpoint : ∀ x : Fin k → ℂ,
      (∏ b : Fin k, if R < ‖x b‖ then (1 : ℂ) else 0) * f x *
        (Matrix.of fun r c : Fin k ↦ ginibreKernel N (x r) (x c)).det =
      ∑ J : Finset (Fin N),
        Complex.ofReal (subsetWeight N R J) *
          (f x * detCorrelation (ginibreOuterSubsetKernel N R J) x) := by
    intro x
    by_cases hx : ∀ b : Fin k, R < ‖x b‖
    · have hind1 : (∏ b : Fin k, if R < ‖x b‖ then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun b _ ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (hx b) hc
      rw [hind1, one_mul]
      have hkern : ∀ r c : Fin k,
          ginibreKernel N (x r) (x c) =
            ∑ j : Fin N, Complex.ofReal (a j) *
              ginibreOuterMode N j.1 R (x r) * starRingEnd ℂ (ginibreOuterMode N j.1 R (x c)) := by
        intro r c
        rw [ginibreKernel_def, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ginibreOuterMode_eq_smul_ginibreBasis hN j.1 hR,
          ginibreOuterMode_eq_smul_ginibreBasis hN j.1 hR, map_mul, Complex.conj_ofReal]
        have hQ_pos : 0 < a j := Real.regularizedUpperGamma_pos (by positivity) _
        have hsq : Complex.ofReal (a j) *
            (Complex.ofReal (Real.sqrt (a j))⁻¹ * ginibreBasis N j.1 (x r)) *
            (Complex.ofReal (Real.sqrt (a j))⁻¹ * starRingEnd ℂ (ginibreBasis N j.1 (x c))) =
            (Complex.ofReal (a j) *
              (Complex.ofReal (Real.sqrt (a j))⁻¹ * Complex.ofReal (Real.sqrt (a j))⁻¹)) *
              (ginibreBasis N j.1 (x r) * starRingEnd ℂ (ginibreBasis N j.1 (x c))) := by ring
        rw [hsq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hQ_pos.le,
          ← Complex.ofReal_mul, mul_inv_cancel₀ hQ_pos.ne', Complex.ofReal_one, one_mul]
      have hdet_eq : (Matrix.of fun r c : Fin k ↦ ginibreKernel N (x r) (x c)).det =
          ∑ S : SubsetOfCard N k, (∏ j ∈ S.1, Complex.ofReal (a j)) *
            (Matrix.of fun r c : Fin k ↦ ∑ j ∈ S.1,
              ginibreOuterMode N j.1 R (x r) *
                starRingEnd ℂ (ginibreOuterMode N j.1 R (x c))).det := by
        have hm : (Matrix.of fun r c : Fin k ↦ ginibreKernel N (x r) (x c)) =
            Matrix.of fun r c : Fin k ↦ ∑ j : Fin N, Complex.ofReal (a j) *
              ginibreOuterMode N j.1 R (x r) * starRingEnd ℂ (ginibreOuterMode N j.1 R (x c)) := by
          ext r c; exact hkern r c
        rw [hm]
        exact det_weighted_rankOne_eq_sum_subset hk (fun j ↦ Complex.ofReal (a j))
          (fun r j ↦ ginibreOuterMode N j.1 R (x r))
          (fun c j ↦ starRingEnd ℂ (ginibreOuterMode N j.1 R (x c)))
      rw [hdet_eq, Finset.mul_sum]
      have hsub_exp : ∀ S : SubsetOfCard N k,
          (∏ j ∈ S.1, Complex.ofReal (a j)) =
            ∑ J : Finset (Fin N), if S.1 ⊆ J then Complex.ofReal (subsetWeight N R J) else 0 := by
        intro S
        rw [← Complex.ofReal_prod, prod_eq_sum_superset_weight a S.1, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        split_ifs with hSJ
        · rw [subsetWeight_def]
        · simp
      have hswap :
          (∑ S : SubsetOfCard N k,
            f x * ((∏ j ∈ S.1, Complex.ofReal (a j)) *
              (Matrix.of fun r c : Fin k ↦ ∑ j ∈ S.1,
                ginibreOuterMode N j.1 R (x r) *
                  starRingEnd ℂ (ginibreOuterMode N j.1 R (x c))).det)) =
          ∑ J : Finset (Fin N), ∑ S : SubsetOfCard N k,
            f x * ((if S.1 ⊆ J then Complex.ofReal (subsetWeight N R J) else 0) *
              (Matrix.of fun r c : Fin k ↦ ∑ j ∈ S.1,
                ginibreOuterMode N j.1 R (x r) *
                  starRingEnd ℂ (ginibreOuterMode N j.1 R (x c))).det) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [hsub_exp S, Finset.sum_mul, Finset.mul_sum]
      rw [hswap]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hcb := sum_det_subset_eq_det hk
        (fun r (j : Fin N) ↦ ginibreOuterMode N j.1 R (x r))
        (fun c (j : Fin N) ↦ starRingEnd ℂ (ginibreOuterMode N j.1 R (x c))) J
      have hdetJ : detCorrelation (ginibreOuterSubsetKernel N R J) x =
          (Matrix.of fun r c : Fin k ↦ ∑ j ∈ J,
            ginibreOuterMode N j.1 R (x r) *
              starRingEnd ℂ (ginibreOuterMode N j.1 R (x c))).det := by
        rw [detCorrelation_def, detKernelMatrix_def]
        congr 1; ext r c
        simp [ginibreOuterSubsetKernel_def, hx r, hx c]
      rw [hdetJ, ← hcb, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hSJ : S.1 ⊆ J
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hSJ hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd hSJ hc]
        ring
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hSJ,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hSJ]
        simp
    · push Not at hx
      obtain ⟨b₀, hb₀⟩ := hx
      have hind0 : (∏ b : Fin k, if R < ‖x b‖ then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b₀)
          (ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt.mpr hb₀))
      rw [hind0, zero_mul, zero_mul]
      symm
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      have hdet0 : detCorrelation (ginibreOuterSubsetKernel N R J) x = 0 := by
        rw [detCorrelation_def, detKernelMatrix_def]
        exact Matrix.det_eq_zero_of_row_eq_zero b₀ fun c ↦ by
          simp [ginibreOuterSubsetKernel_def, not_lt.mpr hb₀]
      rw [hdet0, mul_zero, mul_zero]
  simp_rw [hpoint]
  have hint_J : ∀ J : Finset (Fin N),
      Integrable (fun x : Fin k → ℂ ↦
        Complex.ofReal (subsetWeight N R J) *
          (f x * detCorrelation (ginibreOuterSubsetKernel N R J) x)) := by
    intro J
    refine Integrable.const_mul ?_ _
    let H_J : (Fin k → ℂ) → ℂ := fun x ↦
      ∑ ρ : Equiv.Perm (Fin k), ∑ u : Fin k → J,
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
          (∏ a : Fin k,
            Complex.ofReal (Real.sqrt
              (Real.regularizedUpperGamma ((u a).1.1 + 1) (N * R ^ 2)))⁻¹) ^ 2 *
          (f x * ∏ a : Fin k, ginibreBasis N (u (ρ⁻¹ a)).1.1 (x a) *
            starRingEnd ℂ (ginibreBasis N (u a).1.1 (x a)))
    let S_out : Set (Fin k → ℂ) := {x : Fin k → ℂ | ∀ b : Fin k, R < ‖x b‖}
    have hset : MeasurableSet S_out := by
      have heq_pi : S_out = Set.pi Set.univ fun _ : Fin k ↦ {z : ℂ | R < ‖z‖} := by
        ext x; simp [S_out]
      rw [heq_pi]
      exact MeasurableSet.pi Set.countable_univ fun _ _ ↦
        measurableSet_lt measurable_const continuous_norm.measurable
    have hdet_exp : (fun x : Fin k → ℂ ↦ f x * detCorrelation (ginibreOuterSubsetKernel N R J) x) =
        S_out.indicator H_J := by
      ext x
      by_cases hx : ∀ b : Fin k, R < ‖x b‖
      · have hxS : x ∈ S_out := hx
        rw [indicator_of_mem hxS, detCorrelation_def, detKernelMatrix_def, Matrix.det_apply,
          Finset.mul_sum]
        dsimp [H_J]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        simp only [Units.smul_def, zsmul_eq_mul, ginibreOuterSubsetKernel_def,
          hx _, and_self, ↓reduceIte]
        have hcoe : (∏ i : Fin k, ∑ j ∈ J,
            ginibreOuterMode N j.1 R (x (ρ i)) * starRingEnd ℂ (ginibreOuterMode N j.1 R (x i))) =
            ∏ i : Fin k, ∑ j : J,
              ginibreOuterMode N j.1.1 R (x (ρ i)) *
                starRingEnd ℂ (ginibreOuterMode N j.1.1 R (x i)) :=
          Finset.prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort J _).symm
        rw [hcoe, Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hmode : ∀ i : Fin k,
            ginibreOuterMode N (u i).1.1 R (x (ρ i)) *
              starRingEnd ℂ (ginibreOuterMode N (u i).1.1 R (x i)) =
            (Complex.ofReal (Real.sqrt
              (Real.regularizedUpperGamma ((u i).1.1 + 1) (N * R ^ 2)))⁻¹) ^ 2 *
              (ginibreBasis N (u i).1.1 (x (ρ i)) *
                starRingEnd ℂ (ginibreBasis N (u i).1.1 (x i))) := by
          intro i
          rw [ginibreOuterMode_eq_smul_ginibreBasis hN (u i).1.1 hR,
            ginibreOuterMode_eq_smul_ginibreBasis hN (u i).1.1 hR, map_mul, Complex.conj_ofReal]
          ring
        simp_rw [hmode, Finset.prod_mul_distrib]
        have hperm_u :
            (∏ i : Fin k, ginibreBasis N (u i).1.1 (x (ρ i))) =
              ∏ i : Fin k, ginibreBasis N (u (ρ⁻¹ i)).1.1 (x i) := by
          have h0 := (Equiv.prod_comp ρ
            (fun i : Fin k ↦ ginibreBasis N (u (ρ⁻¹ i)).1.1 (x i))).symm
          rw [h0]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [Equiv.Perm.inv_def]
        rw [hperm_u, ← Finset.prod_pow]
        simp only [Equiv.Perm.inv_def]
        ring
      · have hxS : x ∉ S_out := hx
        rw [indicator_of_notMem hxS]
        push Not at hx
        obtain ⟨b₀, hb₀⟩ := hx
        have hdet0 : detCorrelation (ginibreOuterSubsetKernel N R J) x = 0 := by
          rw [detCorrelation_def, detKernelMatrix_def]
          exact Matrix.det_eq_zero_of_row_eq_zero b₀ fun c ↦ by
            simp [ginibreOuterSubsetKernel_def, not_lt.mpr hb₀]
        rw [hdet0, mul_zero]
    rw [hdet_exp]
    refine Integrable.indicator ?_ hset
    dsimp [H_J]
    refine integrable_finsetSum _ fun ρ _ ↦ integrable_finsetSum _ fun u _ ↦ ?_
    refine Integrable.const_mul ?_ _
    have hprod : Integrable (fun x : Fin k → ℂ ↦
        ∏ a : Fin k, ginibreBasis N (u (ρ⁻¹ a)).1.1 (x a) *
          starRingEnd ℂ (ginibreBasis N (u a).1.1 (x a))) := by
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.Integrable.fintype_prod (𝕜 := ℂ)
        (μ := fun _ : Fin k ↦ (volume : Measure ℂ))
        (f := fun (a : Fin k) (z : ℂ) ↦
          ginibreBasis N (u (ρ⁻¹ a)).1.1 z * starRingEnd ℂ (ginibreBasis N (u a).1.1 z))
        fun a ↦ integrable_ginibreBasis_mul_conj hN (u (ρ⁻¹ a)).1.1 (u a).1.1
    exact hprod.bdd_mul hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall hCf)
  rw [integral_finsetSum _ fun J _ ↦ hint_J J]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [integral_const_mul, detSumExpectation_def]
  rfl

/-! ### 4. Normalization Verification and Counterexample for Choose Normalization -/

/-- For $0 < N$ and $k \le N$, the `(N.descFactorial k)⁻¹`-normalized `k`-tuple expectation of the
constant function `1` under the size-`N` complex Ginibre ensemble equals `1`. -/
theorem ginibreSubsetExp_const_one {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    ginibreSubsetExp N k (fun _ ↦ 1) = 1 := by
  rw [ginibreSubsetExp_def]
  have hsum : (∑ _ : Fin k ↪ Fin N, (1 : ℂ)) = (Nat.descFactorial N k : ℂ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp_rw [hsum]
  rw [MeasureTheory.integral_const, MeasureTheory.Measure.real_def,
    (isProbabilityMeasure_ginibreMeasure hN).measure_univ, ENNReal.toReal_one, one_smul]
  have hdesc_ne : (Nat.descFactorial N k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hdesc_ne]

/-- For $0 < N$ and $k \le N$, the `(N.descFactorial k)⁻¹`-normalized `k`-tuple expectation of the
constant function `1` under the determinantal process with kernel `ginibreKernel N` equals `1`. -/
theorem detSubsetExpectation_ginibreKernel_const_one {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    detSubsetExpectation MeasureTheory.volume (ginibreKernel N) N
      (fun _ : Fin k → ℂ ↦ 1) = 1 := by
  rw [← ginibreSubsetExp_eq_detSubsetExpectation hN hk measurable_const
      ⟨1, fun _ ↦ by norm_num⟩,
    ginibreSubsetExp_const_one hN hk]

private noncomputable def bump1D (z : ℂ) : ℝ :=
  max 0 (1 - ‖z‖)

private noncomputable def bump2D (x : Fin 2 → ℂ) : ℝ :=
  bump1D (x 0) * bump1D (x 1)

private noncomputable def bump2DC (x : Fin 2 → ℂ) : ℂ :=
  Complex.ofReal (bump2D x)

private lemma bump1D_nonneg (z : ℂ) : 0 ≤ bump1D z :=
  le_max_left _ _

private lemma bump1D_le_one (z : ℂ) : bump1D z ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (norm_nonneg z))

private lemma bump1D_lipschitz (z w : ℂ) : |bump1D z - bump1D w| ≤ dist z w := by
  have h : |max 0 (1 - ‖z‖) - max 0 (1 - ‖w‖)| ≤ |(1 - ‖z‖) - (1 - ‖w‖)| := by
    rw [max_comm 0 (1 - ‖z‖), max_comm 0 (1 - ‖w‖)]
    exact abs_max_sub_max_le_abs _ _ 0
  calc |bump1D z - bump1D w| ≤ |(1 - ‖z‖) - (1 - ‖w‖)| := h
    _ = |‖z‖ - ‖w‖| := by rw [sub_sub_sub_cancel_left, abs_sub_comm]
    _ ≤ ‖z - w‖ := abs_norm_sub_norm_le z w
    _ = dist z w := (dist_eq_norm z w).symm

private lemma bump2D_nonneg (x : Fin 2 → ℂ) : 0 ≤ bump2D x :=
  mul_nonneg (bump1D_nonneg _) (bump1D_nonneg _)

private lemma bump2D_le_one (x : Fin 2 → ℂ) : bump2D x ≤ 1 := by
  unfold bump2D
  nlinarith [bump1D_nonneg (x 0), bump1D_le_one (x 0), bump1D_nonneg (x 1), bump1D_le_one (x 1)]

private lemma bump2D_continuous : Continuous bump2D := by
  unfold bump2D bump1D
  fun_prop

private lemma bump2DC_bound (x : Fin 2 → ℂ) : ‖bump2DC x‖ ≤ 1 := by
  rw [bump2DC, Complex.norm_real, Real.norm_of_nonneg (bump2D_nonneg x)]
  exact bump2D_le_one x

private lemma bump2DC_lipschitz : LipschitzWith 2 bump2DC := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [bump2DC, bump2DC, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, bump2D, bump2D]
  have hdecomp : bump1D (x 0) * bump1D (x 1) - bump1D (y 0) * bump1D (y 1) =
      (bump1D (x 0) - bump1D (y 0)) * bump1D (x 1) +
        bump1D (y 0) * (bump1D (x 1) - bump1D (y 1)) := by ring
  rw [hdecomp]
  calc |(bump1D (x 0) - bump1D (y 0)) * bump1D (x 1) +
        bump1D (y 0) * (bump1D (x 1) - bump1D (y 1))|
      ≤ |(bump1D (x 0) - bump1D (y 0)) * bump1D (x 1)| +
          |bump1D (y 0) * (bump1D (x 1) - bump1D (y 1))| := abs_add_le _ _
    _ = |bump1D (x 0) - bump1D (y 0)| * |bump1D (x 1)| +
          |bump1D (y 0)| * |bump1D (x 1) - bump1D (y 1)| := by rw [abs_mul, abs_mul]
    _ ≤ dist (x 0) (y 0) * 1 + 1 * dist (x 1) (y 1) := by
          gcongr
          · exact bump1D_lipschitz (x 0) (y 0)
          · rw [abs_of_nonneg (bump1D_nonneg _)]; exact bump1D_le_one _
          · rw [abs_of_nonneg (bump1D_nonneg _)]; exact bump1D_le_one _
          · exact bump1D_lipschitz (x 1) (y 1)
    _ ≤ dist x y * 1 + 1 * dist x y := by
          gcongr
          · exact dist_le_pi_dist x y 0
          · exact dist_le_pi_dist x y 1
    _ = ((2 : NNReal) : ℝ) * dist x y := by norm_num; ring

private lemma bump2DC_hasCompactSupport : HasCompactSupport bump2DC := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin 2 → ℂ) 1) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  by_contra hlt
  push Not at hlt
  apply hx
  rw [bump2DC, bump2D]
  fin_cases i <;> dsimp at hlt
  · have hi0 : bump1D (x 0) = 0 := by rw [bump1D, max_eq_left (by linarith)]
    simp [hi0]
  · have hi1 : bump1D (x 1) = 0 := by rw [bump1D, max_eq_left (by linarith)]
    simp [hi1]

private lemma continuous_ginibreDensity (N : ℕ) : Continuous (ginibreDensity N) := by
  have heq : ginibreDensity N = fun lam ↦
      ((∏ j : Fin N, ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ j < k),
        Complex.normSq (lam k - lam j)) *
        (∏ j : Fin N, Real.exp (-(N : ℝ) * Complex.normSq (lam j)))) /
        ginibreNormConst N := by
    ext lam
    rw [ginibreDensity_def, ginibreUnnormDensity_def]
  rw [heq]
  fun_prop

private lemma ginibreSubsetExp_bump2DC_ne_zero : ginibreSubsetExp 2 2 bump2DC ≠ 0 := by
  let H : (Fin 2 → ℂ) → ℝ := fun lam ↦ ∑ ι : Fin 2 ↪ Fin 2, bump2D (lam ∘ ι)
  have hH_cont : Continuous H := by
    dsimp [H]
    unfold bump2D bump1D
    fun_prop
  have hH_nonneg : ∀ lam : Fin 2 → ℂ, 0 ≤ H lam :=
    fun lam ↦ Finset.sum_nonneg fun _ _ ↦ bump2D_nonneg _
  have hH_le : ∀ lam : Fin 2 → ℂ, ‖H lam‖ ≤ 2 := fun lam ↦ by
    rw [Real.norm_of_nonneg (hH_nonneg lam)]
    calc ∑ ι : Fin 2 ↪ Fin 2, bump2D (lam ∘ ι)
        ≤ ∑ _ : Fin 2 ↪ Fin 2, (1 : ℝ) :=
          Finset.sum_le_sum fun ι _ ↦ bump2D_le_one _
      _ = 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
          norm_num [Nat.descFactorial]
  let F : (Fin 2 → ℂ) → ℝ := fun lam ↦ ginibreDensity 2 lam * H lam
  have hF_cont : Continuous F := (continuous_ginibreDensity 2).mul hH_cont
  have hF_nonneg : 0 ≤ F := fun lam ↦ mul_nonneg (ginibreDensity_nonneg 2 lam) (hH_nonneg lam)
  have hF_int : Integrable F := by
    have h1 := (integrable_ginibreDensity (by decide : 0 < 2)).bdd_mul
      hH_cont.aestronglyMeasurable (Filter.Eventually.of_forall hH_le)
    exact h1.congr (Filter.Eventually.of_forall fun lam ↦ mul_comm _ _)
  let lam₀ : Fin 2 → ℂ := ![0, (1 / 2 : ℂ)]
  have hlam₀_dens : 0 < ginibreDensity 2 lam₀ := by
    rw [ginibreDensity_def, ginibreUnnormDensity_def]
    refine div_pos (mul_pos ?_ ?_) (ginibreNormConst_pos 2)
    · refine Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      rw [Complex.normSq_pos]
      fin_cases j <;> fin_cases k
      · exact absurd hk.2 (lt_irrefl _)
      · simp [lam₀]
      · exact absurd hk.2 (by decide)
      · exact absurd hk.2 (lt_irrefl _)
    · exact Finset.prod_pos fun j _ ↦ Real.exp_pos _
  have hlam₀_H : 0 < H lam₀ := by
    have hsingle : bump2D (lam₀ ∘ Function.Embedding.refl (Fin 2)) ≤ H lam₀ :=
      Finset.single_le_sum (f := fun ι : Fin 2 ↪ Fin 2 ↦ bump2D (lam₀ ∘ ι))
        (fun ι _ ↦ bump2D_nonneg (lam₀ ∘ ι))
        (Finset.mem_univ (Function.Embedding.refl (Fin 2)))
    have hval : bump2D (lam₀ ∘ Function.Embedding.refl (Fin 2)) = 1 / 2 := by
      have h0 : bump1D (lam₀ 0) = 1 := by simp [bump1D, lam₀]
      have h1 : bump1D (lam₀ 1) = 1 / 2 := by
        simp only [lam₀, Matrix.cons_val_one, Matrix.cons_val_fin_one, bump1D]
        norm_num
      change bump1D (lam₀ 0) * bump1D (lam₀ 1) = 1 / 2
      rw [h0, h1, one_mul]
    linarith
  have hlam₀_F : 0 < F lam₀ := mul_pos hlam₀_dens hlam₀_H
  have hsupp_pos : 0 < volume (Function.support F) :=
    hF_cont.isOpen_support.measure_pos volume ⟨lam₀, hlam₀_F.ne'⟩
  have hint_pos : 0 < ∫ lam : Fin 2 → ℂ, F lam :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hF_nonneg hF_int).mpr hsupp_pos
  have hint_eq : ∫ lam : Fin 2 → ℂ, H lam ∂(ginibreMeasure 2) = ∫ lam : Fin 2 → ℂ, F lam := by
    rw [integral_ginibreMeasure_eq]
    rfl
  have hgin_pos : 0 < ∫ lam : Fin 2 → ℂ, H lam ∂(ginibreMeasure 2) := hint_eq ▸ hint_pos
  rw [ginibreSubsetExp_def]
  have hsum_c : (fun lam : Fin 2 → ℂ ↦ ∑ ι : Fin 2 ↪ Fin 2, bump2DC (lam ∘ ι)) =
      fun lam ↦ Complex.ofReal (H lam) := by
    ext lam
    simp [bump2DC, H, Complex.ofReal_sum]
  have h_ofReal : (∫ lam : Fin 2 → ℂ, Complex.ofReal (H lam) ∂(ginibreMeasure 2)) =
      Complex.ofReal (∫ lam : Fin 2 → ℂ, H lam ∂(ginibreMeasure 2)) := by
    have h0 := integral_ofReal (𝕜 := ℂ) (μ := ginibreMeasure 2) (f := H)
    simpa only [Complex.coe_algebraMap] using h0
  rw [hsum_c, h_ofReal, ← Complex.ofReal_mul]
  have hprod_pos : 0 < (Nat.descFactorial 2 2 : ℝ)⁻¹ *
      ∫ lam : Fin 2 → ℂ, H lam ∂(ginibreMeasure 2) := by
    have hdesc : (Nat.descFactorial 2 2 : ℝ) = 2 := by norm_num [Nat.descFactorial]
    rw [hdesc]
    positivity
  exact Complex.ofReal_ne_zero.mpr hprod_pos.ne'

/-- Explicit counterexample at $N = 2, k = 2$ witnessing the missing $1 / k!$ factor in the
$\binom{N}{k}^{-1}$ normalization of `GinibreOvercrowdingRMTA2.tex` Lemma 4.1 (L575): the
$\binom{2}{2}^{-1}$-normalized `2`-point expectation of `1` equals `2` instead of `1`, and on a
bounded Lipschitz compactly supported product bump `f` the two normalizations disagree. -/
theorem ginibre_choose_normalization_counterexample :
    (Complex.ofReal (Nat.choose 2 2 : ℝ)⁻¹ *
        detSumExpectation MeasureTheory.volume (ginibreKernel 2)
          (fun _ : Fin 2 → ℂ ↦ 1) = 2 ∧
      detSubsetExpectation MeasureTheory.volume (ginibreKernel 2) 2
        (fun _ : Fin 2 → ℂ ↦ 1) = 1) ∧
    ∃ f : (Fin 2 → ℂ) → ℂ,
      (∃ M, ∀ x, ‖f x‖ ≤ M) ∧
      (∃ L : NNReal, LipschitzWith L f) ∧
      HasCompactSupport f ∧
      Complex.ofReal (Nat.choose 2 2 : ℝ)⁻¹ *
        detSumExpectation MeasureTheory.volume (ginibreKernel 2) f ≠
        detSubsetExpectation MeasureTheory.volume (ginibreKernel 2) 2 f := by
  have h1 : detSubsetExpectation MeasureTheory.volume (ginibreKernel 2) 2
      (fun _ : Fin 2 → ℂ ↦ 1) = 1 :=
    detSubsetExpectation_ginibreKernel_const_one (by decide : 0 < 2) le_rfl
  have hsum_one :
      Complex.ofReal (Nat.choose 2 2 : ℝ)⁻¹ *
        detSumExpectation MeasureTheory.volume (ginibreKernel 2) (fun _ : Fin 2 → ℂ ↦ 1) = 2 := by
    have hdet1 := h1
    rw [detSubsetExpectation_def] at hdet1
    have hchoose : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
    have hdesc : (Nat.descFactorial 2 2 : ℝ) = 2 := by norm_num [Nat.descFactorial]
    rw [hdesc, Complex.ofReal_inv, Complex.ofReal_ofNat] at hdet1
    have hsum2 : detSumExpectation MeasureTheory.volume (ginibreKernel 2)
        (fun _ : Fin 2 → ℂ ↦ 1) = 2 := by
      calc detSumExpectation MeasureTheory.volume (ginibreKernel 2) (fun _ : Fin 2 → ℂ ↦ 1)
          = 2 * ((2 : ℂ)⁻¹ *
              detSumExpectation MeasureTheory.volume (ginibreKernel 2)
                (fun _ : Fin 2 → ℂ ↦ 1)) := by ring
        _ = 2 * 1 := by rw [hdet1]
        _ = 2 := mul_one 2
    rw [hchoose, inv_one, Complex.ofReal_one, one_mul, hsum2]
  refine ⟨⟨hsum_one, h1⟩, bump2DC, ⟨1, bump2DC_bound⟩, ⟨2, bump2DC_lipschitz⟩,
    bump2DC_hasCompactSupport, ?_⟩
  have hmeas : Measurable bump2DC := (Complex.continuous_ofReal.comp bump2D_continuous).measurable
  have h_eq : detSubsetExpectation MeasureTheory.volume (ginibreKernel 2) 2 bump2DC =
      ginibreSubsetExp 2 2 bump2DC :=
    (ginibreSubsetExp_eq_detSubsetExpectation (by decide : 0 < 2) le_rfl hmeas
      ⟨1, bump2DC_bound⟩).symm
  have hne : detSubsetExpectation MeasureTheory.volume (ginibreKernel 2) 2 bump2DC ≠ 0 := by
    rw [h_eq]
    exact ginibreSubsetExp_bump2DC_ne_zero
  have hchoose : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
  have hdesc : (Nat.descFactorial 2 2 : ℝ) = 2 := by norm_num [Nat.descFactorial]
  have hratio :
      Complex.ofReal (Nat.choose 2 2 : ℝ)⁻¹ *
        detSumExpectation MeasureTheory.volume (ginibreKernel 2) bump2DC =
      2 * detSubsetExpectation MeasureTheory.volume (ginibreKernel 2) 2 bump2DC := by
    rw [detSubsetExpectation_def, hchoose, hdesc, inv_one, Complex.ofReal_one, one_mul,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring
  rw [hratio]
  intro heq
  apply hne
  linear_combination heq

end

end Papers.arxiv_2511_12654
