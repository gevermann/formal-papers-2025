module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Ghobber-Jaming
   Uncertainty Principle", arXiv:2506.18913, https://arxiv.org/abs/2506.18913. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.NazarovJaming
public import PaperLib.Analysis.InnerProductSpace.BasisCoherence
public import PaperLib.Analysis.Normed.PFrame.FiniteOrthonormal
public import PaperLib.InformationTheory.Entropy.EntropicUncertainty
public import Mathlib.Basic.Real.ConjExponents

import PaperLib.Analysis.InnerProductSpace.NumericalRange
import Mathlib.Analysis.MeanInequalities

/-!
# Classical Real, Complex, and Banach-Space Uncertainty Principles

This module formalizes the classical Archimedean uncertainty principles recalled in the
introduction and concluding open-problem discussion of K. Mahesh Krishna, *p-adic Ghobber-Jaming
Uncertainty Principle* (`arXiv:2506.18913`):

* **Nazarov-Jaming Uncertainty Principle** (`nazarovJaming_uncertainty` and
  `nazarovJaming_support_uniqueness`): specialized to `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`)
  from `MeasureTheory.nazarov_jaming_uncertainty` and
  `MeasureTheory.nazarov_jaming_support_uniqueness`.
* **Functional Ghobber-Jaming Uncertainty Principle** (`functionalGhobberJaming_uncertainty` and
  `functionalGhobberJaming_support_uniqueness`): proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) for finite `p`-orthonormal bases on Banach spaces using
  Hölder's inequality and coordinate projections.
* **Ghobber-Jaming Uncertainty Principle** (`ghobberJaming_uncertainty`,
  `ghobberJaming_support_uniqueness`, and their `EuclideanSpace ℂ (Fin n)` specializations):
  proved under standard Lean axioms by specializing the `p = q = 2` functional bound to
  orthonormal bases, together with a non-vacuity witness via `OrthonormalBasis.hadamardBasisTwo`.
* **Deutsch Entropic Uncertainty Principle and Buzano Inequality** (`deutsch_uncertainty` and
  `buzano_inequality`): proved under standard Lean axioms using Buzano's inequality
  `InnerProductSpace.norm_inner_mul_inner_le` and
  `InnerProductSpace.frameShannonEntropy_le_log_card`.

Only `nazarovJaming_uncertainty`, `nazarovJaming_support_uniqueness`, and their `nazarovJaming_*`
corollaries depend on the published external theorem `MeasureTheory.nazarov_jaming_uncertainty`;
all other results in this module depend solely on standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2506_18913

/-! ## Nazarov-Jaming Uncertainty Principle -/

section NazarovJaming

open MeasureTheory

/-- **Nazarov-Jaming Uncertainty Principle** on `EuclideanSpace ℝ (Fin d)` for `d ≥ 1`:
there exists a universal constant `C ≥ 1` (depending only on `d`) such that for all measurable
subsets `E, F ⊆ ℝ^d` of finite Lebesgue measure and every `f ∈ L²(ℝ^d; ℂ)`,
`∫ ‖f‖^2 ≤ C * exp (C * min (m(E) m(F), m(E)^(1/d) w(F), m(F)^(1/d) w(E))) *`
`(∫_{Eᶜ} ‖f‖^2 + ∫_{Fᶜ} ‖𝓕 f‖^2)`. -/
theorem nazarovJaming_uncertainty (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {E F : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet E → MeasurableSet F → volume E ≠ ⊤ → volume F ≠ ⊤ →
        ∀ f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume,
          ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 ≤
            C * Real.exp (C *
              (min (volume E * volume F)
                (min (volume E ^ (1 / (d : ℝ)) * MeasureTheory.setMeanWidth F)
                  (volume F ^ (1 / (d : ℝ)) * MeasureTheory.setMeanWidth E))).toReal) *
              ((∫ x in Eᶜ, ‖f x‖ ^ 2) +
                ∫ ξ in Fᶜ, ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) ξ‖ ^ 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  simpa only [finrank_euclideanSpace_fin] using
    MeasureTheory.nazarov_jaming_uncertainty (E := EuclideanSpace ℝ (Fin d))

/-- **Nazarov-Jaming Support-Uniqueness Corollary**: if `E, F ⊆ ℝ^d` (`d ≥ 1`) are measurable sets
of finite Lebesgue measure and `f ∈ L²(ℝ^d; ℂ)` vanishes a.e. outside `E` while its Fourier
transform vanishes a.e. outside `F`, then `f = 0`. -/
theorem nazarovJaming_support_uniqueness {d : ℕ} [NeZero d]
    {E F : Set (EuclideanSpace ℝ (Fin d))}
    (hE_meas : MeasurableSet E) (hF_meas : MeasurableSet F)
    (hE_fin : volume E ≠ ⊤) (hF_fin : volume F ≠ ⊤)
    {f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume}
    (hE : ∀ᵐ x ∂volume, x ∉ E → f x = 0)
    (hF : ∀ᵐ ξ ∂volume, ξ ∉ F →
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) ξ = 0) :
    f = 0 :=
  MeasureTheory.nazarov_jaming_support_uniqueness hE_meas hF_meas hE_fin hF_fin hE hF

/-- Non-vacuity witness for `nazarovJaming_uncertainty` in dimension `1` using the unit ball. -/
theorem nazarovJaming_unitBall_witness :
    ∃ C : ℝ, 1 ≤ C ∧
      let E : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
      MeasurableSet E ∧ volume E ≠ ⊤ ∧
        ∀ f : Lp (α := EuclideanSpace ℝ (Fin 1)) ℂ 2 volume,
          ∫ x : EuclideanSpace ℝ (Fin 1), ‖f x‖ ^ 2 ≤
            C * Real.exp (C *
              (min (volume E * volume E)
                (min (volume E ^ (1 / (1 : ℝ)) * MeasureTheory.setMeanWidth E)
                  (volume E ^ (1 / (1 : ℝ)) * MeasureTheory.setMeanWidth E))).toReal) *
              ((∫ x in Eᶜ, ‖f x‖ ^ 2) +
                ∫ ξ in Eᶜ, ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 1)) ℂ f) ξ‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := nazarovJaming_uncertainty 1
  refine ⟨C, hC, measurableSet_ball, measure_ball_lt_top.ne, fun f ↦ ?_⟩
  simpa only [Nat.cast_one] using
    hbound (E := Metric.ball 0 1) (F := Metric.ball 0 1)
      measurableSet_ball measurableSet_ball measure_ball_lt_top.ne measure_ball_lt_top.ne f

end NazarovJaming

/-! ## Functional Ghobber-Jaming Uncertainty Principle -/

section FunctionalGhobberJaming

section Helpers

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private def projSub (f : ι → StrongDual 𝕜 X) (τ : ι → X) (S : Finset ι) (x : X) : X :=
  ∑ j ∈ S, f j x • τ j

private lemma projSub_sub (f : ι → StrongDual 𝕜 X) (τ : ι → X) (S : Finset ι) (x y : X) :
    projSub f τ S (x - y) = projSub f τ S x - projSub f τ S y := by
  simp only [projSub, map_sub, sub_smul, Finset.sum_sub_distrib]

variable [Fintype ι] [DecidableEq ι]

private lemma projSub_add_projSub_compl {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hfτ : PaperLib.NormedSpace.IsFinitePOrthonormalBasis p f τ) (S : Finset ι) (x : X) :
    projSub f τ S x + projSub f τ Sᶜ x = x := by
  rw [projSub, projSub, Finset.sum_add_sum_compl]
  exact hfτ.sum_repr x

private lemma projSub_eq_sub_compl {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hfτ : PaperLib.NormedSpace.IsFinitePOrthonormalBasis p f τ) (S : Finset ι) (x : X) :
    projSub f τ S x = x - projSub f τ Sᶜ x :=
  eq_sub_of_add_eq (projSub_add_projSub_compl hfτ S x)

private lemma norm_projSub {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hfτ : PaperLib.NormedSpace.IsFinitePOrthonormalBasis p f τ) (S : Finset ι) (x : X) :
    ‖projSub f τ S x‖ = (∑ j ∈ S, ‖f j x‖ ^ p) ^ (1 / p) := by
  let a : ι → 𝕜 := fun j ↦ if j ∈ S then f j x else 0
  have hsum : projSub f τ S x = ∑ j : ι, a j • τ j := by
    have hite : (fun j : ι ↦ a j • τ j) =
        fun j : ι ↦ if j ∈ S then f j x • τ j else 0 := by
      ext j; dsimp [a]; split_ifs <;> simp
    rw [hite, Finset.sum_ite_mem, Finset.univ_inter, projSub]
  have hrhs : ∑ j : ι, ‖a j‖ ^ p = ∑ j ∈ S, ‖f j x‖ ^ p := by
    have hterm : (fun j : ι ↦ ‖a j‖ ^ p) = fun j : ι ↦ if j ∈ S then ‖f j x‖ ^ p else 0 := by
      ext j; dsimp [a]; split_ifs <;> simp [Real.zero_rpow hfτ.pos.ne']
    rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, hfτ.norm_sum_smul a, hrhs]

private lemma norm_projSub_le {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hfτ : PaperLib.NormedSpace.IsFinitePOrthonormalBasis p f τ) (S : Finset ι) (x : X) :
    ‖projSub f τ S x‖ ≤ ‖x‖ := by
  rw [norm_projSub hfτ S x, hfτ.norm_eq_sum_rpow x]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
    (one_div_nonneg.mpr hfτ.pos.le)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ by positivity

end Helpers

/-- Positivity of the cross-basis coherence `max_{j,k} ‖g_k(τ_j)‖` for two finite
`p`-orthonormal bases on a nonempty finite index set. -/
theorem functionalGhobberJaming_coherence_pos
    {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hfτ : PaperLib.NormedSpace.IsFinitePOrthonormalBasis p f τ)
    {g : ι → StrongDual 𝕜 X} {ω : ι → X}
    (hgω : PaperLib.NormedSpace.IsFinitePOrthonormalBasis p g ω) :
    0 < Finset.univ.sup' Finset.univ_nonempty (fun pair : ι × ι ↦ ‖g pair.2 (τ pair.1)‖) := by
  let μ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun pair : ι × ι ↦ ‖g pair.2 (τ pair.1)‖)
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hnorm_sum : ∑ k : ι, ‖g k (τ j₀)‖ ^ p = 1 := by
    simpa only [hfτ.norm_vec j₀, Real.one_rpow] using (hgω.norm_rpow_eq_sum (τ j₀)).symm
  have hle_mu : ∀ k : ι, ‖g k (τ j₀)‖ ≤ μ := fun k ↦
    Finset.le_sup' (fun pair : ι × ι ↦ ‖g pair.2 (τ pair.1)‖) (Finset.mem_univ (j₀, k))
  refine lt_of_le_of_ne ((norm_nonneg (g j₀ (τ j₀))).trans (hle_mu j₀)) fun hmu0 ↦ ?_
  have hsum0 : ∑ k : ι, ‖g k (τ j₀)‖ ^ p = 0 := Finset.sum_eq_zero fun k _ ↦ by
    have hk0 : ‖g k (τ j₀)‖ = 0 := le_antisymm ((hle_mu k).trans hmu0.symm.le) (norm_nonneg _)
    rw [hk0, Real.zero_rpow hgω.pos.ne']
  linarith

/-- **Functional Ghobber-Jaming Uncertainty Principle** for two finite `p`-orthonormal bases
`(f, τ)` and `(g, ω)` on a normed space `X` (`1 < p < ∞`, `1/p + 1/q = 1`): if `M, N ⊆ ι` satisfy
`(|M|^(1/q) * |N|^(1/p)) < 1 / max_{j,k} ‖g_k(τ_j)‖`, then for every `x : X`,
`‖x‖ ≤ (1 + 1 / (1 - |M|^(1/q) |N|^(1/p) μ)) * ((∑_{j ∈ Mᶜ} ‖f_j(x)‖^p)^(1/p) +`
`(∑_{k ∈ Nᶜ} ‖g_k(x)‖^p)^(1/p))`. -/
theorem functionalGhobberJaming_uncertainty
    {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (f : ι → StrongDual 𝕜 X) (τ : ι → X)
    (hfτ : PaperLib.NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (g : ι → StrongDual 𝕜 X) (ω : ι → X)
    (hgω : PaperLib.NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (M N : Finset ι) :
    let μ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun pair : ι × ι ↦ ‖g pair.2 (τ pair.1)‖)
    (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) < 1 / μ →
      ∀ x : X,
        ‖x‖ ≤ (1 + 1 / (1 - (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * μ)) *
          ((∑ j ∈ Mᶜ, ‖f j x‖ ^ p) ^ (1 / p) + (∑ k ∈ Nᶜ, ‖g k x‖ ^ p) ^ (1 / p)) := by
  intro μ hMN x
  have hμ_pos : 0 < μ := functionalGhobberJaming_coherence_pos hfτ hgω
  have hC_lt : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * μ < 1 :=
    (lt_div_iff₀ hμ_pos).mp hMN
  set C : ℝ := (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * μ
  have h1C_pos : 0 < 1 - C := sub_pos.mpr hC_lt
  have hPM_norm : ‖projSub f τ M x‖ = (∑ j ∈ M, ‖f j x‖ ^ p) ^ (1 / p) := norm_projSub hfτ M x
  have hcoord : ∀ k : ι, ‖g k (projSub f τ M x)‖ ≤
      μ * (M.card : ℝ) ^ (1 / q) * ‖projSub f τ M x‖ := fun k ↦ by
    have htri : ‖g k (projSub f τ M x)‖ ≤ ∑ j ∈ M, ‖f j x‖ * ‖g k (τ j)‖ := by
      simp only [projSub, map_sum, map_smul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_smul _ _).le)
    have hμ_bound : ∑ j ∈ M, ‖f j x‖ * ‖g k (τ j)‖ ≤ μ * ∑ j ∈ M, ‖f j x‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_comm μ]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun pair : ι × ι ↦ ‖g pair.2 (τ pair.1)‖) (Finset.mem_univ (j, k)))
        (norm_nonneg _)
    have hholder : ∑ j ∈ M, ‖f j x‖ ≤
        (∑ j ∈ M, ‖f j x‖ ^ p) ^ (1 / p) * (M.card : ℝ) ^ (1 / q) := by
      have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := M) (f := fun j ↦ ‖f j x‖)
        (g := fun _ ↦ (1 : ℝ)) hpq (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ zero_le_one)
      simpa only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] using h1
    calc
      ‖g k (projSub f τ M x)‖ ≤ μ * ∑ j ∈ M, ‖f j x‖ := htri.trans hμ_bound
      _ ≤ μ * (‖projSub f τ M x‖ * (M.card : ℝ) ^ (1 / q)) := by
        rw [hPM_norm]
        exact mul_le_mul_of_nonneg_left hholder hμ_pos.le
      _ = μ * (M.card : ℝ) ^ (1 / q) * ‖projSub f τ M x‖ := by ring
  have hQN_bound : ‖projSub g ω N (projSub f τ M x)‖ ≤ C * ‖projSub f τ M x‖ := by
    rw [norm_projSub hgω N (projSub f τ M x)]
    have hp_pos : 0 < p := hpq.pos
    have hconst_nn : 0 ≤ μ * (M.card : ℝ) ^ (1 / q) * ‖projSub f τ M x‖ := by positivity
    have hsum_le : ∑ k ∈ N, ‖g k (projSub f τ M x)‖ ^ p ≤
        (N.card : ℝ) * (μ * (M.card : ℝ) ^ (1 / q) * ‖projSub f τ M x‖) ^ p :=
      (Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hcoord k) hp_pos.le).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hrpow_le := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le
      (one_div_nonneg.mpr hp_pos.le)
    refine hrpow_le.trans_eq ?_
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hconst_nn p),
      ← Real.rpow_mul hconst_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    simp only [C]; ring
  have hQNc_lower : (1 - C) * ‖projSub f τ M x‖ ≤ ‖projSub g ω Nᶜ (projSub f τ M x)‖ := by
    have htri : ‖projSub f τ M x‖ ≤
        ‖projSub g ω N (projSub f τ M x)‖ + ‖projSub g ω Nᶜ (projSub f τ M x)‖ := by
      conv_lhs => rw [← projSub_add_projSub_compl hgω N (projSub f τ M x)]
      exact norm_add_le _ _
    linarith
  have hQNc_upper : ‖projSub g ω Nᶜ (projSub f τ M x)‖ ≤
      ‖projSub g ω Nᶜ x‖ + ‖projSub f τ Mᶜ x‖ := by
    rw [projSub_eq_sub_compl hfτ M x, projSub_sub]
    have h1 := norm_sub_le (projSub g ω Nᶜ x) (projSub g ω Nᶜ (projSub f τ Mᶜ x))
    have h2 := norm_projSub_le hgω Nᶜ (projSub f τ Mᶜ x)
    linarith
  have hPM_le : ‖projSub f τ M x‖ ≤
      (1 / (1 - C)) * (‖projSub f τ Mᶜ x‖ + ‖projSub g ω Nᶜ x‖) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h1C_pos]
    linarith
  have hx_tri : ‖x‖ ≤ ‖projSub f τ Mᶜ x‖ + ‖projSub f τ M x‖ := by
    conv_lhs => rw [← projSub_add_projSub_compl hfτ M x]
    exact (norm_add_le _ _).trans_eq (add_comm _ _)
  have hPMc_le_sum : ‖projSub f τ Mᶜ x‖ ≤ ‖projSub f τ Mᶜ x‖ + ‖projSub g ω Nᶜ x‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  calc
    ‖x‖ ≤ (1 + 1 / (1 - C)) * (‖projSub f τ Mᶜ x‖ + ‖projSub g ω Nᶜ x‖) := by linarith
    _ = (1 + 1 / (1 - C)) *
        ((∑ j ∈ Mᶜ, ‖f j x‖ ^ p) ^ (1 / p) + (∑ k ∈ Nᶜ, ‖g k x‖ ^ p) ^ (1 / p)) := by
      rw [norm_projSub hfτ Mᶜ x, norm_projSub hgω Nᶜ x]

/-- **Functional Ghobber-Jaming Support-Uniqueness Corollary**: under the coherence hypothesis
`|M|^(1/q) * |N|^(1/p) < 1 / max_{j,k} ‖g_k(τ_j)‖`, if `x` is supported on `M` in the basis
`{τ_j}` (`∀ j ∉ M, f j x = 0`) and supported on `N` in `{ω_k}` (`∀ k ∉ N, g k x = 0`), then
`x = 0`. -/
theorem functionalGhobberJaming_support_uniqueness
    {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p q : ℝ} (hpq : Real.HolderConjugate p q)
    {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hfτ : PaperLib.NormedSpace.IsFinitePOrthonormalBasis p f τ)
    {g : ι → StrongDual 𝕜 X} {ω : ι → X}
    (hgω : PaperLib.NormedSpace.IsFinitePOrthonormalBasis p g ω)
    {M N : Finset ι}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) <
      1 / Finset.univ.sup' Finset.univ_nonempty (fun pair : ι × ι ↦ ‖g pair.2 (τ pair.1)‖))
    {x : X} (hxM : ∀ j ∉ M, f j x = 0) (hxN : ∀ k ∉ N, g k x = 0) :
    x = 0 := by
  have hineq := functionalGhobberJaming_uncertainty hpq f τ hfτ g ω hgω M N hMN x
  have hsumM : ∑ j ∈ Mᶜ, ‖f j x‖ ^ p = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hxM j (Finset.mem_compl.mp hj), norm_zero, Real.zero_rpow hfτ.pos.ne']
  have hsumN : ∑ k ∈ Nᶜ, ‖g k x‖ ^ p = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hxN k (Finset.mem_compl.mp hk), norm_zero, Real.zero_rpow hgω.pos.ne']
  rw [hsumM, hsumN, Real.zero_rpow (one_div_ne_zero hfτ.pos.ne'), add_zero, mul_zero] at hineq
  exact norm_le_zero_iff.mp hineq

/-- Non-vacuity witness for `functionalGhobberJaming_uncertainty` on `EuclideanSpace ℂ (Fin 2)` at
`p = q = 2` using the standard basis and `OrthonormalBasis.hadamardBasisTwo`, with
`M = {0}`, `N = {0}`. -/
theorem functionalGhobberJaming_hadamard_witness :
    let τ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℂ
    let ω : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
      OrthonormalBasis.hadamardBasisTwo
    let f := PaperLib.NormedSpace.orthonormalBasisDual τ
    let g := PaperLib.NormedSpace.orthonormalBasisDual ω
    let M : Finset (Fin 2) := {0}
    let N : Finset (Fin 2) := {0}
    let μ : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty (fun pair : Fin 2 × Fin 2 ↦ ‖g pair.2 (τ pair.1)‖)
    (M.card : ℝ) ^ (1 / (2 : ℝ)) * (N.card : ℝ) ^ (1 / (2 : ℝ)) < 1 / μ ∧
      ∀ x : EuclideanSpace ℂ (Fin 2),
        ‖x‖ ≤ (1 + 1 / (1 - (M.card : ℝ) ^ (1 / (2 : ℝ)) * (N.card : ℝ) ^ (1 / (2 : ℝ)) * μ)) *
          ((∑ j ∈ Mᶜ, ‖f j x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) +
            (∑ k ∈ Nᶜ, ‖g k x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by
  intro τ ω f g M N μ
  have hμ_eq : μ = τ.mutualCoherence ω := by
    rw [OrthonormalBasis.mutualCoherence_def]
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
    ext ⟨j, k⟩
    rw [PaperLib.NormedSpace.norm_orthonormalBasisDual_apply, norm_inner_symm]
  have hMN : (M.card : ℝ) ^ (1 / (2 : ℝ)) * (N.card : ℝ) ^ (1 / (2 : ℝ)) < 1 / μ := by
    rw [hμ_eq, OrthonormalBasis.mutualCoherence_basisFun_hadamardBasisTwo, one_div_one_div]
    simp only [M, N, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one]
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hMN, fun x ↦ ?_⟩
  exact functionalGhobberJaming_uncertainty Real.HolderConjugate.two_two
    f τ (PaperLib.InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis τ)
    g ω (PaperLib.InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis ω) M N hMN x

end FunctionalGhobberJaming

/-! ## Ghobber-Jaming Uncertainty Principle -/

section GhobberJaming

private lemma mutualCoherence_eq_sup'_dual
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [Fintype ι] [Nonempty ι] (τ ω : OrthonormalBasis ι 𝕜 H) :
    τ.mutualCoherence ω =
      Finset.univ.sup' Finset.univ_nonempty
        (fun pair : ι × ι ↦
          ‖PaperLib.NormedSpace.orthonormalBasisDual ω pair.2 (τ pair.1)‖) := by
  rw [OrthonormalBasis.mutualCoherence_def]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
  ext ⟨j, k⟩
  rw [PaperLib.NormedSpace.norm_orthonormalBasisDual_apply, norm_inner_symm]

/-- **Ghobber-Jaming Uncertainty Principle** for two finite orthonormal bases `τ` and `ω` of an
inner product space `H` over `𝕜`: if `|M| * |N| < 1 / μ(τ, ω)^2`, then for all `h : H`,
`‖h‖ ≤ (1 + 1 / (1 - √(|M| * |N|) * μ(τ, ω))) * ((∑_{j ∈ Mᶜ} ‖⟪h, τ j⟫_𝕜‖^2)^(1/2) +`
`(∑_{k ∈ Nᶜ} ‖⟪h, ω k⟫_𝕜‖^2)^(1/2))`. -/
theorem ghobberJaming_uncertainty
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (τ ω : OrthonormalBasis ι 𝕜 H) (M N : Finset ι)
    (hMN : (M.card : ℝ) * (N.card : ℝ) < 1 / (τ.mutualCoherence ω) ^ 2) (h : H) :
    ‖h‖ ≤ (1 + 1 / (1 - Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) * τ.mutualCoherence ω)) *
      ((∑ j ∈ Mᶜ, ‖⟪h, τ j⟫_𝕜‖ ^ 2) ^ ((1 : ℝ) / 2) +
        (∑ k ∈ Nᶜ, ‖⟪h, ω k⟫_𝕜‖ ^ 2) ^ ((1 : ℝ) / 2)) := by
  have hμ_pos : 0 < τ.mutualCoherence ω := τ.mutualCoherence_pos ω
  have hsqrt_lt : Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) < 1 / τ.mutualCoherence ω := by
    rw [Real.sqrt_lt' (one_div_pos.mpr hμ_pos), div_pow, one_pow]
    exact hMN
  have hcard_rpow :
      (M.card : ℝ) ^ (1 / (2 : ℝ)) * (N.card : ℝ) ^ (1 / (2 : ℝ)) =
        Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  have hMN' :
      (M.card : ℝ) ^ (1 / (2 : ℝ)) * (N.card : ℝ) ^ (1 / (2 : ℝ)) <
        1 / Finset.univ.sup' Finset.univ_nonempty
          (fun pair : ι × ι ↦
            ‖PaperLib.NormedSpace.orthonormalBasisDual ω pair.2 (τ pair.1)‖) := by
    rw [← mutualCoherence_eq_sup'_dual τ ω, hcard_rpow]
    exact hsqrt_lt
  have hfg := functionalGhobberJaming_uncertainty Real.HolderConjugate.two_two
    (PaperLib.NormedSpace.orthonormalBasisDual τ) τ
    (PaperLib.InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis τ)
    (PaperLib.NormedSpace.orthonormalBasisDual ω) ω
    (PaperLib.InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis ω) M N hMN' h
  rw [← mutualCoherence_eq_sup'_dual τ ω, hcard_rpow] at hfg
  simp_rw [PaperLib.NormedSpace.norm_orthonormalBasisDual_apply, Real.rpow_two] at hfg
  exact hfg

/-- **Ghobber-Jaming Support-Uniqueness Corollary**: if `|M| * |N| < 1 / μ(τ, ω)^2` and `h : H`
satisfies `⟪h, τ j⟫_𝕜 = 0` for all `j ∉ M` and `⟪h, ω k⟫_𝕜 = 0` for all `k ∉ N`, then `h = 0`. -/
theorem ghobberJaming_support_uniqueness
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [Fintype ι] [Nonempty ι]
    {τ ω : OrthonormalBasis ι 𝕜 H} {M N : Finset ι}
    (hMN : (M.card : ℝ) * (N.card : ℝ) < 1 / (τ.mutualCoherence ω) ^ 2) {h : H}
    (hhM : ∀ j ∉ M, ⟪h, τ j⟫_𝕜 = 0) (hhN : ∀ k ∉ N, ⟪h, ω k⟫_𝕜 = 0) :
    h = 0 := by
  classical
  have hineq := ghobberJaming_uncertainty τ ω M N hMN h
  have hsumM : ∑ j ∈ Mᶜ, ‖⟪h, τ j⟫_𝕜‖ ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [hhM j (Finset.mem_compl.mp hj), norm_zero, sq, mul_zero]
  have hsumN : ∑ k ∈ Nᶜ, ‖⟪h, ω k⟫_𝕜‖ ^ 2 = 0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [hhN k (Finset.mem_compl.mp hk), norm_zero, sq, mul_zero]
  rw [hsumM, hsumN, Real.zero_rpow (by norm_num), add_zero, mul_zero] at hineq
  exact norm_le_zero_iff.mp hineq

/-- Concrete `ℂ^n` (`EuclideanSpace ℂ (Fin n)`) specialization of the Ghobber-Jaming uncertainty
principle matching the paper's finite-dimensional Hilbert space statement. -/
theorem ghobberJaming_uncertainty_euclidean (n : ℕ) [NeZero n]
    (τ ω : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (M N : Finset (Fin n))
    (hMN : (M.card : ℝ) * (N.card : ℝ) < 1 / (τ.mutualCoherence ω) ^ 2)
    (h : EuclideanSpace ℂ (Fin n)) :
    ‖h‖ ≤ (1 + 1 / (1 - Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) * τ.mutualCoherence ω)) *
      ((∑ j ∈ Mᶜ, ‖⟪h, τ j⟫_ℂ‖ ^ 2) ^ ((1 : ℝ) / 2) +
        (∑ k ∈ Nᶜ, ‖⟪h, ω k⟫_ℂ‖ ^ 2) ^ ((1 : ℝ) / 2)) :=
  ghobberJaming_uncertainty τ ω M N hMN h

/-- Concrete `ℂ^n` specialization of the Ghobber-Jaming support-uniqueness corollary. -/
theorem ghobberJaming_support_uniqueness_euclidean {n : ℕ} [NeZero n]
    {τ ω : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) * (N.card : ℝ) < 1 / (τ.mutualCoherence ω) ^ 2)
    {h : EuclideanSpace ℂ (Fin n)}
    (hhM : ∀ j ∉ M, ⟪h, τ j⟫_ℂ = 0) (hhN : ∀ k ∉ N, ⟪h, ω k⟫_ℂ = 0) :
    h = 0 :=
  ghobberJaming_support_uniqueness hMN hhM hhN

/-- Non-vacuity witness for `ghobberJaming_uncertainty` on `EuclideanSpace ℂ (Fin 2)` using the
standard basis and `OrthonormalBasis.hadamardBasisTwo`, with `M = {0}`, `N = {0}`. -/
theorem ghobberJaming_hadamard_witness :
    let τ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℂ
    let ω : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
      OrthonormalBasis.hadamardBasisTwo
    let M : Finset (Fin 2) := {0}
    let N : Finset (Fin 2) := {0}
    (M.card : ℝ) * (N.card : ℝ) < 1 / (τ.mutualCoherence ω) ^ 2 ∧
      ∀ h : EuclideanSpace ℂ (Fin 2),
        ‖h‖ ≤ (1 + 1 / (1 - Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) * τ.mutualCoherence ω)) *
          ((∑ j ∈ Mᶜ, ‖⟪h, τ j⟫_ℂ‖ ^ 2) ^ ((1 : ℝ) / 2) +
            (∑ k ∈ Nᶜ, ‖⟪h, ω k⟫_ℂ‖ ^ 2) ^ ((1 : ℝ) / 2)) := by
  intro τ ω M N
  have hMN : (M.card : ℝ) * (N.card : ℝ) < 1 / (τ.mutualCoherence ω) ^ 2 := by
    rw [OrthonormalBasis.mutualCoherence_basisFun_hadamardBasisTwo]
    simp only [M, N, Finset.card_singleton, Nat.cast_one, one_mul, one_div, inv_pow, inv_inv,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact ⟨hMN, fun h ↦ ghobberJaming_uncertainty_euclidean 2 τ ω M N hMN h⟩

end GhobberJaming

/-! ## Deutsch Entropic Uncertainty Principle and Buzano Inequality -/

section DeutschAndBuzano

/-- Equivalence between `InnerProductSpace.frameShannonEntropy` and the negated logarithmic sum
`- ∑ j, ‖⟪h, τ j⟫_𝕜‖^2 * log ‖⟪h, τ j⟫_𝕜‖^2`. -/
theorem frameShannonEntropy_eq_neg_sum_mul_log
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι]
    (τ : ι → H) (h : H) :
    PaperLib.InformationTheory.frameShannonEntropy 𝕜 τ h =
      -∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log (‖⟪h, τ j⟫_𝕜‖ ^ 2) := by
  rw [PaperLib.InformationTheory.frameShannonEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_div, Real.log_inv]
  ring

/-- **Deutsch Entropic Uncertainty Principle** for two finite orthonormal bases `τ` and `ω`:
for every unit vector `h` (`‖h‖ = 1`),
`0 ≤ -2 * log ((1 + μ(τ, ω)) / 2) ≤ S_τ(h) + S_ω(h) ≤ 2 * log |ι|`,
generalizing the paper's domain `H_τ` via Lean's `0 * log (1 / 0) = 0` convention. -/
theorem deutsch_uncertainty
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [Fintype ι] [Nonempty ι]
    (τ ω : OrthonormalBasis ι 𝕜 H) {h : H} (hh : ‖h‖ = 1) :
    0 ≤ -2 * Real.log ((1 + τ.mutualCoherence ω) / 2) ∧
      -2 * Real.log ((1 + τ.mutualCoherence ω) / 2) ≤
        PaperLib.InformationTheory.frameShannonEntropy 𝕜 τ h +
          PaperLib.InformationTheory.frameShannonEntropy 𝕜 ω h ∧
      PaperLib.InformationTheory.frameShannonEntropy 𝕜 τ h +
        PaperLib.InformationTheory.frameShannonEntropy 𝕜 ω h ≤
        2 * Real.log (Fintype.card ι) := by
  have hτ : FiniteFrame.IsParseval 𝕜 (τ : ι → H) := FiniteFrame.isParseval_orthonormalBasis τ
  have hω : FiniteFrame.IsParseval 𝕜 (ω : ι → H) := FiniteFrame.isParseval_orthonormalBasis ω
  set c : ℝ := PaperLib.InformationTheory.frameMutualCoherence 𝕜 τ ω
  have hc_eq : c = τ.mutualCoherence ω :=
    PaperLib.InformationTheory.frameMutualCoherence_eq_orthonormalBasis_mutualCoherence τ ω
  have hc_nonneg : 0 ≤ c := PaperLib.InformationTheory.frameMutualCoherence_nonneg (τ : ι → H) ω
  have hc_le_one : c ≤ 1 := PaperLib.InformationTheory.frameMutualCoherence_le_one
    (PaperLib.InformationTheory.norm_le_one_of_isParseval hτ)
    (PaperLib.InformationTheory.norm_le_one_of_isParseval hω)
  have hhalf_pos : 0 < (1 + c) / 2 := by linarith
  have hhalf_le : (1 + c) / 2 ≤ 1 := by linarith
  have hlower_nonneg : 0 ≤ -2 * Real.log ((1 + c) / 2) := by
    have hlog_nonpos : Real.log ((1 + c) / 2) ≤ 0 := Real.log_nonpos hhalf_pos.le hhalf_le
    nlinarith
  have hbuzano : ∀ j k, ‖⟪τ j, h⟫_𝕜‖ * ‖⟪h, ω k⟫_𝕜‖ ≤ (1 + c) / 2 := fun j k ↦ by
    have hb := InnerProductSpace.norm_inner_mul_inner_le (𝕜 := 𝕜) (τ j) (ω k) h
    have htau_norm : ‖τ j‖ ≤ 1 := PaperLib.InformationTheory.norm_le_one_of_isParseval hτ j
    have homega_norm : ‖ω k‖ ≤ 1 := PaperLib.InformationTheory.norm_le_one_of_isParseval hω k
    have hinner_le : ‖⟪τ j, ω k⟫_𝕜‖ ≤ c :=
      PaperLib.InformationTheory.norm_inner_le_frameMutualCoherence (τ : ι → H) ω j k
    have hprod_norm : ‖τ j‖ * ‖ω k‖ ≤ 1 := by
      simpa only [mul_one] using mul_le_mul htau_norm homega_norm (norm_nonneg _) zero_le_one
    rw [norm_mul, hh, one_pow, mul_one] at hb
    exact hb.trans (by linarith)
  have hsum_tau : ∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 = 1 := by
    have hp := (FiniteFrame.isParseval_iff.mp hτ) h
    simp_rw [← norm_inner_symm h (τ _)] at hp
    simpa [hh] using hp
  have hsum_omega : ∑ k : ι, ‖⟪h, ω k⟫_𝕜‖ ^ 2 = 1 := by
    have hp := (FiniteFrame.isParseval_iff.mp hω) h
    simp_rw [← norm_inner_symm h (ω _)] at hp
    simpa [hh] using hp
  have hweighted : ∀ j k : ι,
      ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 * (-2 * Real.log ((1 + c) / 2)) ≤
        ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 *
          (Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) + Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2)) := by
    intro j k
    by_cases hj : ⟪h, τ j⟫_𝕜 = 0
    · simp [hj]
    by_cases hk : ⟪h, ω k⟫_𝕜 = 0
    · simp [hk]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hj_pos : 0 < ‖⟪h, τ j⟫_𝕜‖ := norm_pos_iff.mpr hj
    have hk_pos : 0 < ‖⟪h, ω k⟫_𝕜‖ := norm_pos_iff.mpr hk
    have hb := hbuzano j k
    rw [norm_inner_symm (τ j) h] at hb
    have hlog_le := Real.log_le_log (mul_pos hj_pos hk_pos) hb
    have hlog_eq :
        -2 * Real.log (‖⟪h, τ j⟫_𝕜‖ * ‖⟪h, ω k⟫_𝕜‖) =
          Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) + Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2) := by
      rw [Real.log_mul hj_pos.ne' hk_pos.ne', one_div, Real.log_inv, one_div, Real.log_inv,
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    linarith
  have hdouble :
      -2 * Real.log ((1 + c) / 2) ≤
        PaperLib.InformationTheory.frameShannonEntropy 𝕜 τ h +
          PaperLib.InformationTheory.frameShannonEntropy 𝕜 ω h := by
    have hsum_weighted :
        ∑ j : ι, ∑ k : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 *
          (-2 * Real.log ((1 + c) / 2)) ≤
          ∑ j : ι, ∑ k : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 *
            (Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) + Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2)) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hweighted j k
    have hlhs :
        ∑ j : ι, ∑ k : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 *
          (-2 * Real.log ((1 + c) / 2)) = -2 * Real.log ((1 + c) / 2) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_omega, mul_one, hsum_tau, one_mul]
    have hrhs :
        ∑ j : ι, ∑ k : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 *
          (Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) + Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2)) =
          PaperLib.InformationTheory.frameShannonEntropy 𝕜 τ h +
            PaperLib.InformationTheory.frameShannonEntropy 𝕜 ω h := by
      have hterm_eq : ∀ j k : ι,
          ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 *
            (Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) + Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2)) =
            (‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2)) * ‖⟪h, ω k⟫_𝕜‖ ^ 2 +
            ‖⟪h, τ j⟫_𝕜‖ ^ 2 * (‖⟪h, ω k⟫_𝕜‖ ^ 2 * Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2)) := by
        intro j k; ring
      simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hsum_tau, hsum_omega, mul_one, one_mul,
        PaperLib.InformationTheory.frameShannonEntropy_def]
    linarith
  have hupper :
      PaperLib.InformationTheory.frameShannonEntropy 𝕜 τ h +
        PaperLib.InformationTheory.frameShannonEntropy 𝕜 ω h ≤ 2 * Real.log (Fintype.card ι) := by
    have h1 := PaperLib.InformationTheory.frameShannonEntropy_le_log_card hτ hh
    have h2 := PaperLib.InformationTheory.frameShannonEntropy_le_log_card hω hh
    linarith
  rw [← hc_eq]
  exact ⟨hlower_nonneg, hdouble, hupper⟩

/-- Non-vacuity witness for `deutsch_uncertainty` on `EuclideanSpace ℂ (Fin 2)` using
`EuclideanSpace.basisFun (Fin 2) ℂ`, `OrthonormalBasis.hadamardBasisTwo`, and the unit vector
`h = (1/√5, 2/√5)`. -/
theorem deutsch_uncertainty_hadamard_witness :
    let τ := EuclideanSpace.basisFun (Fin 2) ℂ
    let ω := OrthonormalBasis.hadamardBasisTwo
    let h : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt 5)⁻¹ : ℂ), (2 * (Real.sqrt 5)⁻¹ : ℂ)]
    0 ≤ -2 * Real.log ((1 + τ.mutualCoherence ω) / 2) ∧
      -2 * Real.log ((1 + τ.mutualCoherence ω) / 2) ≤
        PaperLib.InformationTheory.frameShannonEntropy ℂ τ h +
          PaperLib.InformationTheory.frameShannonEntropy ℂ ω h ∧
      PaperLib.InformationTheory.frameShannonEntropy ℂ τ h +
        PaperLib.InformationTheory.frameShannonEntropy ℂ ω h ≤
        2 * Real.log (Fintype.card (Fin 2)) := by
  intro τ ω h
  have hsqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hh : ‖h‖ = 1 := by
    have hsq : ‖h‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hsqrt5_pos.le]
      field_simp [hsqrt5_pos.ne']
      norm_num
    nlinarith [norm_nonneg h]
  exact deutsch_uncertainty τ ω hh

/-- Witness on `EuclideanSpace ℂ (Fin 2)` with `h = hadamardBasisTwo 0` showing that a vector in
the paper's domain `H_τ` (`‖h‖ = 1` and `∀ j, ⟪h, τ j⟫_ℂ ≠ 0`) may still satisfy
`⟪h, ω 1⟫_ℂ = 0`, and nevertheless satisfies `deutsch_uncertainty`. -/
theorem deutsch_uncertainty_orth_witness :
    let τ := EuclideanSpace.basisFun (Fin 2) ℂ
    let ω := OrthonormalBasis.hadamardBasisTwo
    let h : EuclideanSpace ℂ (Fin 2) := ω 0
    ‖h‖ = 1 ∧ (∀ j, ⟪h, τ j⟫_ℂ ≠ 0) ∧ ⟪h, ω 1⟫_ℂ = 0 ∧
      0 ≤ -2 * Real.log ((1 + τ.mutualCoherence ω) / 2) ∧
      -2 * Real.log ((1 + τ.mutualCoherence ω) / 2) ≤
        PaperLib.InformationTheory.frameShannonEntropy ℂ τ h +
          PaperLib.InformationTheory.frameShannonEntropy ℂ ω h ∧
      PaperLib.InformationTheory.frameShannonEntropy ℂ τ h +
        PaperLib.InformationTheory.frameShannonEntropy ℂ ω h ≤
        2 * Real.log (Fintype.card (Fin 2)) := by
  intro τ ω h
  have hh : ‖h‖ = 1 := ω.orthonormal.1 0
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hhτ : ∀ j, ⟪h, τ j⟫_ℂ ≠ 0 := fun j ↦ by
    rw [ne_eq, inner_eq_zero_symm, ← τ.repr_apply_apply]
    fin_cases j <;>
      simp [τ, h, ω, OrthonormalBasis.hadamardBasisTwo_apply_zero, hsqrt2_ne]
  have hhω1 : ⟪h, ω 1⟫_ℂ = 0 := ω.orthonormal.2 (by decide)
  exact ⟨hh, hhτ, hhω1, deutsch_uncertainty τ ω hh⟩

/-- **Buzano Inequality**: in any inner product space `H` over `𝕜`,
`‖⟪τ, h⟫_𝕜 * ⟪h, ω⟫_𝕜‖ ≤ ‖h‖^2 * (‖⟪τ, ω⟫_𝕜‖ + ‖τ‖ * ‖ω‖) / 2` for all `h, τ, ω : H`. -/
theorem buzano_inequality
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (τ ω h : H) :
    ‖⟪τ, h⟫_𝕜 * ⟪h, ω⟫_𝕜‖ ≤ ‖h‖ ^ 2 * (‖⟪τ, ω⟫_𝕜‖ + ‖τ‖ * ‖ω‖) / 2 := by
  have hb := InnerProductSpace.norm_inner_mul_inner_le (𝕜 := 𝕜) τ ω h
  linarith

end DeutschAndBuzano

end Papers.arxiv_2506_18913
