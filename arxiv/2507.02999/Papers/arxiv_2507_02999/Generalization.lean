module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krisanu Sarkar, "Learning Beyond Euclid:
   Curvature-Adaptive Generalization for Neural Networks on Manifolds", arXiv:2507.02999 (v1),
   https://arxiv.org/abs/2507.02999. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02999.RademacherDimTwo

import PaperLib.Probability.EmpiricalProcess.Symmetrization

/-!
# Generalization Error Bounds (`arXiv:2507.02999v1`, Corollary 1)

Formalizes Corollary 1 (`\label{sec:appendix-proofs}`, `main.tex:137–146, 570–634`) from
Krisanu Sarkar, *Learning Beyond Euclid: Curvature-Adaptive Generalization for Neural Networks on
Manifolds* (`arXiv:2507.02999v1`):

1. **Sample-dependent Ledoux–Talagrand contraction & finite-sample PAC bound**: for any compact
   metric space `M`, probability measure `μ`, $L \in \mathbb{R}$, $B \ge 0$,
   `ℱ ⊆ Metric.lipschitzBoundedBySet M L B`, and $L_\ell$-Lipschitz loss `ℓ : M → ℝ → ℝ`
   uniformly bounded by `|ℓ x (f x)| ≤ M_loss` on `ℱ` (or unary $L_\ell$-Lipschitz loss
   `ℓ : ℝ → ℝ` with centered range bound `M_loss = L_ℓ * B`), with probability at least `1 - δ`
   over i.i.d. samples $S \sim \mu^{\otimes n}$ ($n \ge 1$, $\delta \in (0, 1]$), simultaneously
   for all $f \in \mathcal{F}$:
   $|R(f) - \hat{R}_n(S, f)| \le 2 L_\ell \mathrm{Rad}_n(\mathcal{F}) +
   3 M_{\mathrm{loss}} \sqrt{\log(2/\delta) / (2n)}$.
2. **Curvature-adaptive rate (Corollary 1 explicit form, $d \ge 2$)**: plugging in Theorem 3
   (`populationRademacherComplexity_isBigO_rademacherRateTerm` and
   `populationRademacherComplexity_isBigO_negCurvaturePenalty`) and bounding
   $3 \sqrt{\log(2/\delta) / (2n)} \le 3 \sqrt{\log(1/\delta) / n}$ on $\delta \in (0, 1/2]$ yields
   high-probability bounds of order
   $L_\ell \, n^{-1/d}\sqrt{d \log(L \sqrt{n}) + \psi(\kappa_{\max}, L)} +
   M_{\mathrm{loss}}\sqrt{\log(1/\delta) / n}$ (both for `curvaturePenalty` and
   `negCurvaturePenalty`, as well as Euclidean recovery at $\kappa_{\max} = 0$).
3. **Asymptotic dominance (`main.tex:613–621`)**: for fixed $\delta \in (0, 1)$, $L_\ell > 0$,
   and $d \ge 2$, the confidence term $M_{\mathrm{loss}}\sqrt{\log(1/\delta)/n}$ is dominated by
   the leading-order intrinsic rate $L_\ell \, n^{-1/d}\sqrt{d\log(L\sqrt{n}) + \psi}$.

## Main declarations (in `Papers.«arxiv-2507.02999»`)

- `generalization_error_bound_of_bounded_loss`
- `generalization_error_bound_of_unary_lipschitz`
- `generalization_error_rate_of_dim_ge_two`
- `generalization_error_rate_negCurvaturePenalty`
- `generalization_error_rate_of_unary_lipschitz`
- `generalization_error_leading_order`
- `generalization_error_rate_euclidean_recovery`

## Source correspondence & errata

- `main.tex` (`arXiv:2507.02999v1`): lines 137–146 (Corollary 1)
  and lines 570–634 (Appendix Proof of Corollary 1).
- Errata: `generalization_error_bound_of_unary_lipschitz` scales the confidence bound with
  `L_ℓ * B` rather than `B` (`Erratum 4`), and the Appendix Step 3 confidence inequality uses
  constant `3` on `δ ∈ (0, 1 / 2]` rather than `2.12` (`Erratum 5`); see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_02999

open Asymptotics Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module
  ProbabilityTheory Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace
  TauCeti Topology

/-! ### 1. Sample-Dependent Contraction and Finite-Sample Generalization Bounds -/

section FiniteSamplePAC

private lemma nonempty_of_isProb {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] : Nonempty M := by
  by_contra hne
  have h0 : μ (univ : Set M) = 0 := by
    rw [univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne), measure_empty]
  exact zero_ne_one (h0.symm.trans measure_univ)

private lemma populationRademacherComplexity_nonneg_of_subset
    {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
    (μ : Measure M) (n : ℕ) {L B : ℝ}
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    0 ≤ populationRademacherComplexity (Fin n) μ ℱ := by
  rcases eq_empty_or_nonempty ℱ with rfl | _
  · rw [populationRademacherComplexity_empty]
  · obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ :=
      hasCountablePointwiseDense_of_subset_lipschitzSet (hℱ.trans fun _ hf ↦ hf.2)
    have hbdd : ∀ f ∈ ℱ, ∀ z : M, |f z| ≤ B := fun f hf z ↦ (hℱ hf).1 z
    rw [populationRademacherComplexity_eq_of_pointwiseDense μ (Fin n) hsub hbdd hlim,
      populationRademacherComplexity_def]
    exact integral_nonneg fun x ↦ by
      rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
      exact empiricalRademacherComplexity_nonneg ⟨B, fun f hf i ↦ hbdd f hf (x i)⟩

private lemma inv_mul_expect_sup'_rademacher_lipschitz_le
    {n : ℕ} {T : Finset (Fin n → ℝ)} (hT : T.Nonempty)
    {L_φ : ℝ} (hL_φ : 0 ≤ L_φ) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i a b, |φ i a - φ i b| ≤ L_φ * |a - b|) :
    let _ := Classical.decEq (Fin n)
    (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ,
        T.sup' hT fun t ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ i (t i)) ≤
      L_φ * ((n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ,
        T.sup' hT fun t ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * t i)) := by
  intro _
  have hcon := expect_sup'_sum_rademacher_lipschitz_le hT hL_φ φ hφ
  exact (mul_le_mul_of_nonneg_left hcon (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by ring)

private lemma empiricalRademacherComplexity_comp_sampleLipschitz_le
    {M : Type*} {n : ℕ} (hn : 0 < n) {ℱ : Set (M → ℝ)} (x : Fin n → M)
    {B L_φ : ℝ} (hL_φ : 0 ≤ L_φ) (hbdd : ∀ f ∈ ℱ, ∀ z : M, |f z| ≤ B)
    (φ : M → ℝ → ℝ) (hφ : ∀ z a b, |φ z a - φ z b| ≤ L_φ * |a - b|) :
    empiricalRademacherComplexity ((fun f z ↦ φ z (f z)) '' ℱ) x ≤
      L_φ * empiricalRademacherComplexity ℱ x := by
  rcases eq_empty_or_nonempty ℱ with rfl | hne
  · simp [empiricalRademacherComplexity_empty]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hex : ∀ ε : Fin n → ℤˣ, ∃ f ∈ ℱ,
        sSup ((fun h : M → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * h (x i)) ''
            ((fun f z ↦ φ z (f z)) '' ℱ)) - η <
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ (x i) (f (x i)) := fun ε ↦ by
      obtain ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup ((hne.image _).image _) (sub_lt_self _ hη)
      exact ⟨f, hf, by simpa only [Fintype.card_fin] using hlt⟩
    choose f hf_mem hf_lt using hex
    let _ := Classical.decEq (Fin n)
    let _ : DecidableEq (Fin n → ℝ) := Classical.decEq (Fin n → ℝ)
    let eval_f : (Fin n → ℤˣ) → Fin n → ℝ := fun δ i ↦ f δ (x i)
    let T₀ : Finset (Fin n → ℝ) := Finset.univ.image eval_f
    have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image _
    have hpt_sup : ∀ ε : Fin n → ℤˣ,
        sSup ((fun h : M → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * h (x i)) ''
            ((fun f z ↦ φ z (f z)) '' ℱ)) ≤
          η + (n : ℝ)⁻¹ * T₀.sup' hT₀ fun t ↦
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ (x i) (t i) := fun ε ↦ by
      have h1 : sSup ((fun h : M → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * h (x i)) ''
            ((fun f z ↦ φ z (f z)) '' ℱ)) ≤
          η + (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ (x i) (f ε (x i)) :=
        sub_le_iff_le_add'.mp (hf_lt ε).le
      refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hnn))
      exact Finset.le_sup' (fun t : Fin n → ℝ ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ (x i) (t i))
        (Finset.mem_image_of_mem eval_f (Finset.mem_univ ε))
    have hlhs : empiricalRademacherComplexity ((fun f z ↦ φ z (f z)) '' ℱ) x ≤
        η + (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ, T₀.sup' hT₀ fun t ↦
          ∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ (x i) (t i) := by
      rw [empiricalRademacherComplexity_def]
      refine (Finset.expect_le_expect fun ε _ ↦ hpt_sup ε).trans_eq ?_
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
    have hmid := inv_mul_expect_sup'_rademacher_lipschitz_le hT₀ hL_φ
      (fun i t ↦ φ (x i) t) (fun i a b ↦ hφ (x i) a b)
    have hrhs : (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ, T₀.sup' hT₀ (fun t ↦
          ∑ i : Fin n, ((ε i : ℤ) : ℝ) * t i) ≤
        empiricalRademacherComplexity ℱ x := by
      rw [empiricalRademacherComplexity_def, Finset.mul_expect]
      refine Finset.expect_le_expect fun ε _ ↦ ?_
      rw [inv_mul_le_iff₀ hn_pos]
      refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
      obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
      have hbdd_ε : BddAbove ((fun u : M → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
          ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u (x i)) '' ℱ) := by
        refine ⟨B, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        rw [Fintype.card_fin]
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u (x i)
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * u (x i)| := by
              gcongr; exact le_abs_self _
          _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, B := by
              gcongr with i
              rw [abs_mul]
              have hε : |((ε i : ℤ) : ℝ)| = 1 := by
                rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
              rw [hε, one_mul]
              exact hbdd u hu (x i)
          _ = B := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn_pos.ne']
      have hmem := le_csSup hbdd_ε ⟨f δ, hf_mem δ, rfl⟩
      have heq_n : ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f δ (x i) =
          (n : ℝ) * ((Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f δ (x i)) := by
        rw [Fintype.card_fin, mul_inv_cancel_left₀ hn_pos.ne']
      rw [heq_n]
      exact mul_le_mul_of_nonneg_left hmem hn_pos.le
    exact (hlhs.trans (add_le_add le_rfl
      (hmid.trans (mul_le_mul_of_nonneg_left hrhs hL_φ)))).trans_eq (add_comm _ _)

private lemma populationRademacherComplexity_comp_sampleLipschitz_le
    {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {ℱ ℱ₀ : Set (M → ℝ)} (hsub : ℱ₀ ⊆ ℱ) (hcnt : ℱ₀.Countable)
    (hlim : ∀ f ∈ ℱ, ∃ u : ℕ → M → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z)))
    {L_φ B M_loss : ℝ} (hL_φ : 0 ≤ L_φ) (hB : 0 ≤ B) (hM_loss : 0 ≤ M_loss)
    (hmeas_ℱ : ∀ f ∈ ℱ, Measurable f) (hbdd_ℱ : ∀ f ∈ ℱ, ∀ z : M, |f z| ≤ B)
    (φ : M → ℝ → ℝ) (hφ : ∀ z a b, |φ z a - φ z b| ≤ L_φ * |a - b|)
    (hmeas_φ : ∀ f ∈ ℱ, Measurable (fun z ↦ φ z (f z)))
    (hbdd_φ : ∀ f ∈ ℱ, ∀ z : M, |φ z (f z)| ≤ M_loss) :
    let 𝒢₀ : Set (M → ℝ) := (fun f z ↦ φ z (f z)) '' ℱ₀
    populationRademacherComplexity (Fin n) μ 𝒢₀ ≤
      L_φ * populationRademacherComplexity (Fin n) μ ℱ := by
  intro 𝒢₀
  have h𝒢₀_cnt : 𝒢₀.Countable := hcnt.image _
  have h𝒢₀_meas : ∀ g ∈ 𝒢₀, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact hmeas_φ f (hsub hf)
  have h𝒢₀_bdd : ∀ g ∈ 𝒢₀, ∀ z : M, |g z| ≤ M_loss := by
    rintro _ ⟨f, hf, rfl⟩ z; exact hbdd_φ f (hsub hf) z
  rw [populationRademacherComplexity_eq_of_pointwiseDense μ (Fin n) hsub hbdd_ℱ hlim,
    populationRademacherComplexity_def, populationRademacherComplexity_def, ← integral_const_mul]
  refine integral_mono
    (integrable_empiricalRademacherComplexity_of_bdd μ h𝒢₀_cnt h𝒢₀_meas hM_loss h𝒢₀_bdd)
    ((integrable_empiricalRademacherComplexity_of_bdd μ hcnt
      (fun f hf ↦ hmeas_ℱ f (hsub hf)) hB (fun f hf ↦ hbdd_ℱ f (hsub hf))).const_mul L_φ)
    fun S ↦ ?_
  dsimp only
  rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd_ℱ hlim S]
  refine (empiricalRademacherComplexity_mono (image_mono hsub)
    ⟨M_loss, by rintro _ ⟨f, hf, rfl⟩ i; exact hbdd_φ f hf (S i)⟩).trans ?_
  exact empiricalRademacherComplexity_comp_sampleLipschitz_le hn S hL_φ hbdd_ℱ φ hφ

/-- **Corollary 1, Step 1 (Bounded-Loss Finite-Sample Generalization Bound, `main.tex:140, 590`)**:
for any compact metric space `M`, probability measure `μ`, $n \ge 1$, $L \in \mathbb{R}$, $B \ge 0$,
`ℱ ⊆ Metric.lipschitzBoundedBySet M L B`, and $L_\ell$-Lipschitz loss `ℓ : M → ℝ → ℝ` with
measurable sections and uniform bound `|ℓ x (f x)| ≤ M_loss` on `ℱ`, with probability at least
`1 - δ` over $S \sim \mu^{\otimes n}$ (`0 < δ ≤ 1`), simultaneously for all `f ∈ ℱ`:
$|R(f) - \hat{R}_n(S, f)| \le 2 L_\ell \mathrm{Rad}_n(\mathcal{F}) +
3 M_{\mathrm{loss}} \sqrt{\log(2/\delta) / (2n)}$. -/
theorem generalization_error_bound_of_bounded_loss
    {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L B : ℝ} (hB : 0 ≤ B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B)
    {ℓ : M → ℝ → ℝ} {L_ℓ M_loss : ℝ} (hL_ℓ : 0 ≤ L_ℓ) (hM_loss : 0 ≤ M_loss)
    (hℓ_meas : ∀ f ∈ ℱ, Measurable (fun x ↦ ℓ x (f x)))
    (hℓ_lip : ∀ x : M, ∀ a b : ℝ, |ℓ x a - ℓ x b| ≤ L_ℓ * |a - b|)
    (hℓ_bdd : ∀ f ∈ ℱ, ∀ x : M, |ℓ x (f x)| ≤ M_loss)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
      {S : Fin n → M | ∀ f ∈ ℱ,
        |populationRisk μ ℓ f - empiricalRisk S ℓ f| ≤
          2 * L_ℓ * populationRademacherComplexity (Fin n) μ ℱ +
            3 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ)))} := by
  have _ : Nonempty M := nonempty_of_isProb μ
  let Pn : Measure (Fin n → M) := Measure.pi fun _ : Fin n ↦ μ
  have _ : IsProbabilityMeasure Pn := inferInstance
  rcases eq_empty_or_nonempty ℱ with rfl | hne
  · have huniv :
        {S : Fin n → M | ∀ f ∈ (∅ : Set (M → ℝ)),
          |populationRisk μ ℓ f - empiricalRisk S ℓ f| ≤
            2 * L_ℓ * populationRademacherComplexity (Fin n) μ ∅ +
              3 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ)))} = univ := by
      ext S; simp
    rw [huniv, probReal_univ]; linarith
  · have hrad_nn : 0 ≤ populationRademacherComplexity (Fin n) μ ℱ :=
      populationRademacherComplexity_nonneg_of_subset μ n hℱ
    rcases eq_or_lt_of_le hM_loss with rfl | hM_pos
    · have h0_fun : ∀ f ∈ ℱ, ∀ x : M, ℓ x (f x) = 0 := fun f hf x ↦
        abs_nonpos_iff.mp (hℓ_bdd f hf x)
      have huniv :
          {S : Fin n → M | ∀ f ∈ ℱ,
            |populationRisk μ ℓ f - empiricalRisk S ℓ f| ≤
              2 * L_ℓ * populationRademacherComplexity (Fin n) μ ℱ +
                3 * 0 * √(Real.log (2 / δ) / (2 * (n : ℝ)))} = univ := by
        ext S
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro f hf
        have hpop : populationRisk μ ℓ f = 0 := by
          rw [populationRisk_def]
          simp [h0_fun f hf]
        have hemp : empiricalRisk S ℓ f = 0 := by
          rw [empiricalRisk_eq_sum]
          simp [h0_fun f hf]
        rw [hpop, hemp, sub_zero, abs_zero, mul_zero, zero_mul, add_zero]
        exact mul_nonneg (mul_nonneg zero_le_two hL_ℓ) hrad_nn
      rw [huniv, probReal_univ]; linarith
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ :=
        hasCountablePointwiseDense_of_subset_lipschitzSet (hℱ.trans fun _ hf ↦ hf.2)
      have hmeas_ℱ : ∀ f ∈ ℱ, Measurable f := fun f hf ↦
        (Metric.continuous_of_mem_lipschitzSet (hℱ hf).2).measurable
      have hbdd_ℱ : ∀ f ∈ ℱ, ∀ z : M, |f z| ≤ B := fun f hf z ↦ (hℱ hf).1 z
      let Φ : (M → ℝ) → (M → ℝ) := fun f x ↦ ℓ x (f x)
      let 𝒢 : Set (M → ℝ) := Φ '' ℱ
      let 𝒢₀ : Set (M → ℝ) := Φ '' ℱ₀
      have h𝒢_sub : 𝒢₀ ⊆ 𝒢 := image_mono hsub
      have h𝒢₀_cnt : 𝒢₀.Countable := hcnt.image Φ
      have h𝒢_meas : ∀ g ∈ 𝒢, Measurable g := by
        rintro _ ⟨f, hf, rfl⟩; exact hℓ_meas f hf
      have h𝒢₀_meas : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ h𝒢_meas g (h𝒢_sub hg)
      have h𝒢_bdd : ∀ g ∈ 𝒢, ∀ x : M, |g x| ≤ M_loss := by
        rintro _ ⟨f, hf, rfl⟩ x; exact hℓ_bdd f hf x
      have h𝒢₀_bdd : ∀ g ∈ 𝒢₀, ∀ x : M, |g x| ≤ M_loss := fun g hg x ↦ h𝒢_bdd g (h𝒢_sub hg) x
      have h𝒢_lim : ∀ g ∈ 𝒢, ∃ v : ℕ → M → ℝ, (∀ k, v k ∈ 𝒢₀) ∧
          ∀ x : M, Tendsto (fun k ↦ v k x) atTop (𝓝 (g x)) := by
        rintro _ ⟨f, hf, rfl⟩
        obtain ⟨u, hu, huf⟩ := hlim f hf
        refine ⟨fun k x ↦ ℓ x (u k x), fun k ↦ mem_image_of_mem Φ (hu k), fun x ↦ ?_⟩
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        rcases eq_or_lt_of_le hL_ℓ with rfl | hL_pos
        · refine Eventually.of_forall fun k ↦ ?_
          rw [Real.dist_eq]
          have h0 := hℓ_lip x (u k x) (f x)
          rw [zero_mul] at h0
          linarith [abs_nonneg (ℓ x (u k x) - ℓ x (f x))]
        · obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (huf x) (ε / L_ℓ)
            (div_pos hε hL_pos))
          refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
          rw [Real.dist_eq]
          calc |ℓ x (u k x) - ℓ x (f x)| ≤ L_ℓ * |u k x - f x| := hℓ_lip x (u k x) (f x)
            _ < L_ℓ * (ε / L_ℓ) := mul_lt_mul_of_pos_left (by simpa [Real.dist_eq] using hN k hk)
                hL_pos
            _ = ε := mul_div_cancel₀ ε hL_pos.ne'
      let 𝒢_neg : Set (M → ℝ) := (fun f x ↦ -ℓ x (f x)) '' ℱ
      let 𝒢_neg₀ : Set (M → ℝ) := (fun f x ↦ -ℓ x (f x)) '' ℱ₀
      have h𝒢neg_eq : 𝒢_neg = (-·) '' 𝒢 := by
        ext g; constructor
        · rintro ⟨f, hf, rfl⟩; exact ⟨Φ f, mem_image_of_mem Φ hf, rfl⟩
        · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
      have h𝒢neg0_eq : 𝒢_neg₀ = (-·) '' 𝒢₀ := by
        ext g; constructor
        · rintro ⟨f, hf, rfl⟩; exact ⟨Φ f, mem_image_of_mem Φ hf, rfl⟩
        · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
      have h𝒢neg0_cnt : 𝒢_neg₀.Countable := hcnt.image _
      have h𝒢neg0_meas : ∀ g ∈ 𝒢_neg₀, Measurable g := by
        rintro _ ⟨f, hf, rfl⟩; exact (hℓ_meas f (hsub hf)).neg
      have h𝒢neg0_bdd : ∀ g ∈ 𝒢_neg₀, ∀ x : M, |g x| ≤ M_loss := by
        rintro _ ⟨f, hf, rfl⟩ x; rw [abs_neg]; exact hℓ_bdd f (hsub hf) x
      have hrad_pos_le : populationRademacherComplexity (Fin n) μ 𝒢₀ ≤
          L_ℓ * populationRademacherComplexity (Fin n) μ ℱ :=
        populationRademacherComplexity_comp_sampleLipschitz_le μ hn hsub hcnt hlim hL_ℓ hB
          hM_loss hmeas_ℱ hbdd_ℱ ℓ hℓ_lip hℓ_meas hℓ_bdd
      have hrad_neg_le : populationRademacherComplexity (Fin n) μ 𝒢_neg₀ ≤
          L_ℓ * populationRademacherComplexity (Fin n) μ ℱ :=
        populationRademacherComplexity_comp_sampleLipschitz_le μ hn hsub hcnt hlim hL_ℓ hB
          hM_loss hmeas_ℱ hbdd_ℱ (fun z t ↦ -ℓ z t)
          (fun z a b ↦ by
            rw [show -ℓ z a - -ℓ z b = -(ℓ z a - ℓ z b) by ring, abs_neg]
            exact hℓ_lip z a b)
          (fun f hf ↦ (hℓ_meas f hf).neg)
          (fun f hf z ↦ by rw [abs_neg]; exact hℓ_bdd f hf z)
      have hsym_pos : ∫ S : Fin n → M, empiricalSupExcess μ 𝒢₀ S ∂Pn ≤
          2 * L_ℓ * populationRademacherComplexity (Fin n) μ ℱ := by
        have h := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) μ h𝒢₀_cnt h𝒢₀_meas
          hM_loss h𝒢₀_bdd
        linarith
      have hsym_neg : ∫ S : Fin n → M, empiricalSupExcess μ 𝒢_neg₀ S ∂Pn ≤
          2 * L_ℓ * populationRademacherComplexity (Fin n) μ ℱ := by
        have h := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) μ h𝒢neg0_cnt
          h𝒢neg0_meas hM_loss h𝒢neg0_bdd
        linarith
      have h2δ_ge2 : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
      have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith)
      let t : ℝ := M_loss * √(2 * Real.log (2 / δ) / (n : ℝ))
      have ht_nn : 0 ≤ t := mul_nonneg hM_pos.le (Real.sqrt_nonneg _)
      have ht_eq : t = 2 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ))) := by
        dsimp only [t]
        have hsq : 2 * √(Real.log (2 / δ) / (2 * (n : ℝ))) =
            √(2 * Real.log (2 / δ) / (n : ℝ)) := by
          refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          ring
        rw [← hsq]
        ring
      have ht_le_3 : t ≤ 3 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ))) := by
        rw [ht_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hM_pos.le)
          (Real.sqrt_nonneg _)
      let A : ℝ := 2 * L_ℓ * populationRademacherComplexity (Fin n) μ ℱ + t
      let A3 : ℝ := 2 * L_ℓ * populationRademacherComplexity (Fin n) μ ℱ +
        3 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ)))
      have hA_nn : 0 ≤ A := add_nonneg (mul_nonneg (mul_nonneg zero_le_two hL_ℓ) hrad_nn) ht_nn
      have hA_le_A3 : A ≤ A3 := add_le_add le_rfl ht_le_3
      have hexp_eq : Real.exp (-2 * (Fintype.card (Fin n) : ℝ) * t ^ 2 / (2 * M_loss) ^ 2) =
          δ / 2 := by
        have hcard : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
        have harg : -2 * (Fintype.card (Fin n) : ℝ) * t ^ 2 / (2 * M_loss) ^ 2 =
            -Real.log (2 / δ) := by
          rw [hcard]
          dsimp only [t]
          rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog_nn) hn_pos.le)]
          field_simp [hM_pos.ne', hn_pos.ne']
        rw [harg, Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]
      have hhint_pos : ∀ g ∈ 𝒢₀, Integrable g μ := fun g hg ↦
        Integrable.of_bound (h𝒢₀_meas g hg).aestronglyMeasurable M_loss
          (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (h𝒢₀_bdd g hg z))
      have hhint_neg : ∀ g ∈ 𝒢_neg₀, Integrable g μ := fun g hg ↦
        Integrable.of_bound (h𝒢neg0_meas g hg).aestronglyMeasurable M_loss
          (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (h𝒢neg0_bdd g hg z))
      have hmc_pos := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin n) μ
        h𝒢₀_cnt h𝒢₀_meas hhint_pos (mul_pos two_pos hM_pos)
        (fun g hg a b ↦ by linarith [abs_sub (g a) (g b), h𝒢₀_bdd g hg a, h𝒢₀_bdd g hg b]) ht_nn
      have hmc_neg := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin n) μ
        h𝒢neg0_cnt h𝒢neg0_meas hhint_neg (mul_pos two_pos hM_pos)
        (fun g hg a b ↦ by linarith [abs_sub (g a) (g b), h𝒢neg0_bdd g hg a, h𝒢neg0_bdd g hg b])
        ht_nn
      let Bad_pos : Set (Fin n → M) := {S : Fin n → M | A < empiricalSupExcess μ 𝒢₀ S}
      let Bad_neg : Set (Fin n → M) := {S : Fin n → M | A < empiricalSupExcess μ 𝒢_neg₀ S}
      have hBad_pos_le : Pn.real Bad_pos ≤ δ / 2 := by
        have hsub_mc : Bad_pos ⊆ {S : Fin n → M |
            t ≤ empiricalSupExcess μ 𝒢₀ S - ∫ y, empiricalSupExcess μ 𝒢₀ y ∂Pn} := fun S hS ↦ by
          dsimp only [Bad_pos, A, mem_ofPred_eq] at hS ⊢
          linarith [hsym_pos]
        exact ((measureReal_mono hsub_mc).trans hmc_pos).trans_eq hexp_eq
      have hBad_neg_le : Pn.real Bad_neg ≤ δ / 2 := by
        have hsub_mc : Bad_neg ⊆ {S : Fin n → M |
            t ≤ empiricalSupExcess μ 𝒢_neg₀ S -
              ∫ y, empiricalSupExcess μ 𝒢_neg₀ y ∂Pn} := fun S hS ↦ by
          dsimp only [Bad_neg, A, mem_ofPred_eq] at hS ⊢
          linarith [hsym_neg]
        exact ((measureReal_mono hsub_mc).trans hmc_neg).trans_eq hexp_eq
      let Good₀ : Set (Fin n → M) := {S : Fin n → M | empiricalSupDiscrepancy μ 𝒢₀ S ≤ A}
      have hGood₀_meas : MeasurableSet Good₀ :=
        measurableSet_le (measurable_empiricalSupDiscrepancy μ h𝒢₀_cnt h𝒢₀_meas) measurable_const
      have hGood₀_sub : Good₀ ⊆ {S : Fin n → M | ∀ f ∈ ℱ,
          |populationRisk μ ℓ f - empiricalRisk S ℓ f| ≤ A3} := fun S hS f hf ↦ by
        have heq_disc := empiricalSupDiscrepancy_eq_of_pointwiseDense (κ := Fin n) μ h𝒢_sub
          h𝒢_meas h𝒢_bdd h𝒢_lim S
        have hdisc_le : empiricalSupDiscrepancy μ 𝒢 S ≤ A := heq_disc ▸ hS
        have hbdd_abs :
            BddAbove ((fun g : M → ℝ ↦ |empiricalExpectation S g - ∫ x, g x ∂μ|) '' 𝒢) :=
          ⟨2 * M_loss, by
            rintro _ ⟨g, hg, rfl⟩
            exact abs_empiricalExpectation_sub_integral_le_of_osc μ
              (Integrable.of_bound (h𝒢_meas g hg).aestronglyMeasurable M_loss
                (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (h𝒢_bdd g hg z)))
              (fun a b ↦ by linarith [abs_sub (g a) (g b), h𝒢_bdd g hg a, h𝒢_bdd g hg b]) S⟩
        have hle := abs_sub_le_empiricalSupDiscrepancy hbdd_abs (mem_image_of_mem Φ hf)
        rw [abs_sub_comm] at hle
        rw [populationRisk_def, empiricalRisk_def]
        exact hle.trans (hdisc_le.trans hA_le_A3)
      have hGood_compl_sub : Good₀ᶜ ⊆ Bad_pos ∪ Bad_neg := fun S hS ↦ by
        have hlt : A < empiricalSupDiscrepancy μ 𝒢₀ S := not_le.mp hS
        have hne_𝒢₀ : 𝒢₀.Nonempty := by
          obtain ⟨f₀, hf₀⟩ := hne
          obtain ⟨u, hu, _⟩ := hlim f₀ hf₀
          exact ⟨Φ (u 0), mem_image_of_mem Φ (hu 0)⟩
        rw [empiricalSupDiscrepancy_def] at hlt
        obtain ⟨_, ⟨g, hg, rfl⟩, hg_lt⟩ := exists_lt_of_lt_csSup (hne_𝒢₀.image _) hlt
        have hbdd_pos : BddAbove ((fun h : M → ℝ ↦ empiricalExpectation S h - ∫ x, h x ∂μ) '' 𝒢₀) :=
          bddAbove_empiricalSupExcess_of_osc μ hhint_pos (B := 2 * M_loss)
            (fun h hh a b ↦ by linarith [abs_sub (h a) (h b), h𝒢₀_bdd h hh a, h𝒢₀_bdd h hh b]) S
        have hbdd_neg : BddAbove
            ((fun h : M → ℝ ↦ empiricalExpectation S h - ∫ x, h x ∂μ) '' 𝒢_neg₀) :=
          bddAbove_empiricalSupExcess_of_osc μ hhint_neg (B := 2 * M_loss)
            (fun h hh a b ↦ by linarith [abs_sub (h a) (h b), h𝒢neg0_bdd h hh a, h𝒢neg0_bdd h hh b])
            S
        rcases lt_abs.mp hg_lt with hpos | hneg
        · refine Or.inl (hpos.trans_le ?_)
          rw [empiricalSupExcess_def]
          exact le_csSup hbdd_pos ⟨g, hg, rfl⟩
        · refine Or.inr (hneg.trans_le ?_)
          rw [empiricalSupExcess_def]
          have hg_neg : -g ∈ 𝒢_neg₀ := h𝒢neg0_eq ▸ mem_image_of_mem _ hg
          have hdev : -(empiricalExpectation S g - ∫ x, g x ∂μ) =
              empiricalExpectation S (-g) - ∫ x, (-g) x ∂μ := by
            rw [Pi.neg_def, empiricalExpectation_neg, integral_neg]; ring
          rw [hdev]
          exact le_csSup hbdd_neg ⟨-g, hg_neg, rfl⟩
      have hbad_le : Pn.real Good₀ᶜ ≤ δ :=
        ((measureReal_mono hGood_compl_sub).trans (measureReal_union_le _ _)).trans
          ((add_le_add hBad_pos_le hBad_neg_le).trans_eq (add_halves δ))
      have hgood_ge : 1 - δ ≤ Pn.real Good₀ := by
        rw [measureReal_compl hGood₀_meas, probReal_univ] at hbad_le
        linarith
      exact hgood_ge.trans (measureReal_mono hGood₀_sub)

/-- **Corollary 1, Step 1 (Unary $L_\ell$-Lipschitz Loss Specialization, `main.tex:140` + Erratum 4
repair)**: for any unary $L_\ell$-Lipschitz loss `ℓ : ℝ → ℝ` (with no bound assumed on `|ℓ(0)|`),
centering invariance gives the sharp confidence coefficient `3 * (L_ℓ * B)` with probability at
least `1 - δ` over $S \sim \mu^{\otimes n}$. When $|\ell(f(x))| \le B$,
`generalization_error_bound_of_bounded_loss` recovers `3 * B` directly. -/
theorem generalization_error_bound_of_unary_lipschitz
    {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L B : ℝ} (hB : 0 ≤ B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B)
    {ℓ : ℝ → ℝ} {L_ℓ : ℝ} (hL_ℓ : 0 ≤ L_ℓ) (hℓ_lip : ℓ ∈ Metric.lipschitzSet ℝ L_ℓ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
      {S : Fin n → M | ∀ f ∈ ℱ,
        |unaryPopulationRisk μ ℓ f - unaryEmpiricalRisk S ℓ f| ≤
          2 * L_ℓ * populationRademacherComplexity (Fin n) μ ℱ +
            3 * (L_ℓ * B) * √(Real.log (2 / δ) / (2 * (n : ℝ)))} := by
  let ℓ₀ : ℝ → ℝ := fun t ↦ ℓ t - ℓ 0
  have hℓ_cont : Continuous ℓ := Metric.continuous_of_mem_lipschitzSet hℓ_lip
  have hℓ₀_cont : Continuous ℓ₀ := hℓ_cont.sub continuous_const
  have hℓ_lip' : ∀ x : M, ∀ a b : ℝ, |ℓ₀ a - ℓ₀ b| ≤ L_ℓ * |a - b| := fun _ a b ↦ by
    dsimp only [ℓ₀]
    rw [show (ℓ a - ℓ 0) - (ℓ b - ℓ 0) = ℓ a - ℓ b by ring, ← Real.dist_eq]
    exact hℓ_lip a b
  have hℓ₀_meas : ∀ f ∈ ℱ, Measurable (fun x : M ↦ ℓ₀ (f x)) := fun f hf ↦
    (hℓ₀_cont.comp (Metric.continuous_of_mem_lipschitzSet (hℱ hf).2)).measurable
  have hℓ₀_bdd : ∀ f ∈ ℱ, ∀ x : M, |ℓ₀ (f x)| ≤ L_ℓ * B := fun f hf x ↦ by
    dsimp only [ℓ₀]
    calc |ℓ (f x) - ℓ 0| ≤ L_ℓ * dist (f x) 0 := hℓ_lip (f x) 0
      _ = L_ℓ * |f x| := by rw [Real.dist_eq, sub_zero]
      _ ≤ L_ℓ * B := mul_le_mul_of_nonneg_left ((hℱ hf).1 x) hL_ℓ
  have hpac := generalization_error_bound_of_bounded_loss μ hn hB hℱ (ℓ := fun _ t ↦ ℓ₀ t)
    hL_ℓ (mul_nonneg hL_ℓ hB) hℓ₀_meas hℓ_lip' hℓ₀_bdd hδ0 hδ1
  refine hpac.trans (measureReal_mono fun S hS f hf ↦ ?_)
  have hint : Integrable (fun x ↦ ℓ (f x)) μ :=
    Integrable.of_bound
      (hℓ_cont.comp (Metric.continuous_of_mem_lipschitzSet (hℱ hf).2)).aestronglyMeasurable
      (L_ℓ * B + |ℓ 0|) (ae_of_all μ fun x ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |ℓ (f x) - ℓ 0| ≤ L_ℓ * B := hℓ₀_bdd f hf x
        linarith [abs_sub_abs_le_abs_sub (ℓ (f x)) (ℓ 0)])
  have hcenter := unaryPopulationRisk_sub_unaryEmpiricalRisk_sub_const μ hn S hint (ℓ 0)
  have hS_f := hS f hf
  simp only [populationRisk_const_left, empiricalRisk_const_left] at hS_f
  rw [← hcenter]
  exact hS_f

end FiniteSamplePAC

/-! ### 2. Curvature-Adaptive Generalization Rates (Corollary 1, `main.tex:144, 579–633`) -/

section CurvatureAdaptiveGeneralization

private lemma confidence_sqrt_le_of_le_half {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    √(Real.log (2 / δ) / (2 * (n : ℝ))) ≤ √(Real.log (1 / δ) / (n : ℝ)) := by
  have hlog2 : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hδ0).mpr (by linarith))
  have hlog_le : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    rw [show (2 / δ : ℝ) = 2 * (1 / δ) by ring, Real.log_mul two_ne_zero (one_div_pos.mpr hδ0).ne']
    linarith
  exact Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right hlog_le (by positivity)).trans_eq (by ring))

/-- **Corollary 1 (Curvature-Adaptive Generalization Error Bound, `main.tex:137–146, 593–612`)**:
on any compact smooth boundaryless Riemannian manifold `(M, g)` of intrinsic dimension `d ≥ 2`,
sectional curvature bounds `κ_min ≤ sec ≤ κ_max`, probability measure `μ`, $L > 0$, $B > 0$, and
`ℱ ⊆ Metric.lipschitzBoundedBySet M L B`, there exist constants `C₁ ≥ 0` and `N₀ : ℕ` (depending
only on `M, κ_max, μ, L, B, ℱ`) such that for all sample sizes `n ≥ N₀`, all confidence levels
`δ ∈ (0, 1/2]`, and every $L_\ell$-Lipschitz loss `ℓ : M → ℝ → ℝ` uniformly bounded by
`|ℓ x (f x)| ≤ M_loss` on `ℱ` (`L_ℓ, M_loss ≥ 0`), with probability at least `1 - δ` over
$S \sim \mu^{\otimes n}$, for all `f ∈ ℱ`:
$|R(f) - \hat{R}_n(S, f)| \le C_1 L_\ell \,\mathrm{rademacherRateTerm}\, d\, \kappa_{\max}\, L\, n +
3 M_{\mathrm{loss}} \sqrt{\log(1/\delta) / n}$. -/
theorem generalization_error_rate_of_dim_ge_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    (μ : Measure M) [IsProbabilityMeasure μ]
    {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    ∃ (C₁ : ℝ) (N₀ : ℕ), 0 ≤ C₁ ∧ 0 < N₀ ∧
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ {ℓ : M → ℝ → ℝ} {L_ℓ M_loss : ℝ}, 0 ≤ L_ℓ → 0 ≤ M_loss →
      (∀ f ∈ ℱ, Measurable (fun x ↦ ℓ x (f x))) →
      (∀ x : M, ∀ a b : ℝ, |ℓ x a - ℓ x b| ≤ L_ℓ * |a - b|) →
      (∀ f ∈ ℱ, ∀ x : M, |ℓ x (f x)| ≤ M_loss) →
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
          {S : Fin n → M | ∀ f ∈ ℱ,
            |populationRisk μ ℓ f - empiricalRisk S ℓ f| ≤
              C₁ * L_ℓ * rademacherRateTerm (Module.finrank ℝ E) κ_max L n +
                3 * M_loss * √(Real.log (1 / δ) / (n : ℝ))} := by
  obtain ⟨c, hc⟩ :=
    (populationRademacherComplexity_isBigO_rademacherRateTerm hdim hcurv μ hL hB hℱ).bound
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hc
  let C_rad : ℝ := max c 0
  let N₀ : ℕ := max N₁ 1
  refine ⟨2 * C_rad, N₀, by positivity, by omega, fun {n} hn {δ} hδ0 hδ2 {ℓ L_ℓ M_loss}
      hL_ℓ hM_loss hℓ_meas hℓ_lip hℓ_bdd ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hδ1 : δ ≤ 1 := hδ2.trans (by norm_num)
  have hpac := generalization_error_bound_of_bounded_loss μ hn_pos hB.le hℱ hL_ℓ hM_loss
    hℓ_meas hℓ_lip hℓ_bdd hδ0 hδ1
  have hrad_bd := hN₁ n ((le_max_left N₁ 1).trans hn)
  have hrad_le : populationRademacherComplexity (Fin n) μ ℱ ≤
      C_rad * rademacherRateTerm (Module.finrank ℝ E) κ_max L n := by
    have hrad_nn := populationRademacherComplexity_nonneg_of_subset μ n hℱ
    have hrate_nn := rademacherRateTerm_nonneg (Module.finrank ℝ E) κ_max L n
    rw [Real.norm_of_nonneg hrad_nn, Real.norm_of_nonneg hrate_nn] at hrad_bd
    exact hrad_bd.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) hrate_nn)
  have hconf_le : 3 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ))) ≤
      3 * M_loss * √(Real.log (1 / δ) / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (confidence_sqrt_le_of_le_half hδ0 hδ2) (by positivity)
  refine hpac.trans (measureReal_mono fun S hS f hf ↦ ?_)
  calc |populationRisk μ ℓ f - empiricalRisk S ℓ f|
      ≤ 2 * L_ℓ * populationRademacherComplexity (Fin n) μ ℱ +
          3 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ))) := hS f hf
    _ ≤ 2 * L_ℓ * (C_rad * rademacherRateTerm (Module.finrank ℝ E) κ_max L n) +
          3 * M_loss * √(Real.log (1 / δ) / (n : ℝ)) := by gcongr
    _ = (2 * C_rad) * L_ℓ * rademacherRateTerm (Module.finrank ℝ E) κ_max L n +
          3 * M_loss * √(Real.log (1 / δ) / (n : ℝ)) := by ring

/-- **Corollary 1** variant with the one-sided negative-curvature penalty
`negCurvaturePenalty κ_max L = √(max 0 (-κ_max)) / L` (`main.tex:579, 581, 632`). -/
theorem generalization_error_rate_negCurvaturePenalty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    (μ : Measure M) [IsProbabilityMeasure μ]
    {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    ∃ (C₁ : ℝ) (N₀ : ℕ), 0 ≤ C₁ ∧ 0 < N₀ ∧
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ {ℓ : M → ℝ → ℝ} {L_ℓ M_loss : ℝ}, 0 ≤ L_ℓ → 0 ≤ M_loss →
      (∀ f ∈ ℱ, Measurable (fun x ↦ ℓ x (f x))) →
      (∀ x : M, ∀ a b : ℝ, |ℓ x a - ℓ x b| ≤ L_ℓ * |a - b|) →
      (∀ f ∈ ℱ, ∀ x : M, |ℓ x (f x)| ≤ M_loss) →
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
          {S : Fin n → M | ∀ f ∈ ℱ,
            |populationRisk μ ℓ f - empiricalRisk S ℓ f| ≤
              C₁ * L_ℓ *
                (√((Module.finrank ℝ E : ℝ) * Real.log (L * √(n : ℝ)) +
                    negCurvaturePenalty κ_max L) /
                  (n : ℝ) ^ (1 / (Module.finrank ℝ E : ℝ))) +
                3 * M_loss * √(Real.log (1 / δ) / (n : ℝ))} := by
  obtain ⟨c, hc⟩ :=
    (populationRademacherComplexity_isBigO_negCurvaturePenalty hdim hcurv μ hL hB hℱ).bound
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hc
  let C_rad : ℝ := max c 0
  let N₀ : ℕ := max N₁ 1
  refine ⟨2 * C_rad, N₀, by positivity, by omega, fun {n} hn {δ} hδ0 hδ2 {ℓ L_ℓ M_loss}
      hL_ℓ hM_loss hℓ_meas hℓ_lip hℓ_bdd ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hδ1 : δ ≤ 1 := hδ2.trans (by norm_num)
  have hpac := generalization_error_bound_of_bounded_loss μ hn_pos hB.le hℱ hL_ℓ hM_loss
    hℓ_meas hℓ_lip hℓ_bdd hδ0 hδ1
  have hrad_bd := hN₁ n ((le_max_left N₁ 1).trans hn)
  have hrad_le : populationRademacherComplexity (Fin n) μ ℱ ≤
      C_rad * (√((Module.finrank ℝ E : ℝ) * Real.log (L * √(n : ℝ)) +
          negCurvaturePenalty κ_max L) /
        (n : ℝ) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
    have hrad_nn := populationRademacherComplexity_nonneg_of_subset μ n hℱ
    have hterm_nn : 0 ≤ √((Module.finrank ℝ E : ℝ) * Real.log (L * √(n : ℝ)) +
        negCurvaturePenalty κ_max L) / (n : ℝ) ^ (1 / (Module.finrank ℝ E : ℝ)) :=
      div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Real.norm_of_nonneg hrad_nn, Real.norm_of_nonneg hterm_nn] at hrad_bd
    exact hrad_bd.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) hterm_nn)
  have hconf_le : 3 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ))) ≤
      3 * M_loss * √(Real.log (1 / δ) / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (confidence_sqrt_le_of_le_half hδ0 hδ2) (by positivity)
  refine hpac.trans (measureReal_mono fun S hS f hf ↦ ?_)
  calc |populationRisk μ ℓ f - empiricalRisk S ℓ f|
      ≤ 2 * L_ℓ * populationRademacherComplexity (Fin n) μ ℱ +
          3 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ))) := hS f hf
    _ ≤ 2 * L_ℓ * (C_rad * (√((Module.finrank ℝ E : ℝ) * Real.log (L * √(n : ℝ)) +
            negCurvaturePenalty κ_max L) /
          (n : ℝ) ^ (1 / (Module.finrank ℝ E : ℝ)))) +
          3 * M_loss * √(Real.log (1 / δ) / (n : ℝ)) := by gcongr
    _ = (2 * C_rad) * L_ℓ *
          (√((Module.finrank ℝ E : ℝ) * Real.log (L * √(n : ℝ)) +
              negCurvaturePenalty κ_max L) /
            (n : ℝ) ^ (1 / (Module.finrank ℝ E : ℝ))) +
          3 * M_loss * √(Real.log (1 / δ) / (n : ℝ)) := by ring

/-- **Corollary 1** curvature-adaptive rate for any unary $L_\ell$-Lipschitz loss `ℓ : ℝ → ℝ`
(`main.tex:144` with `Erratum 4` loss-range factor `L_ℓ * B` and `Erratum 5` confidence bound). -/
theorem generalization_error_rate_of_unary_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    (μ : Measure M) [IsProbabilityMeasure μ]
    {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    ∃ (C₁ : ℝ) (N₀ : ℕ), 0 ≤ C₁ ∧ 0 < N₀ ∧
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ {ℓ : ℝ → ℝ} {L_ℓ : ℝ}, 0 ≤ L_ℓ → ℓ ∈ Metric.lipschitzSet ℝ L_ℓ →
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
          {S : Fin n → M | ∀ f ∈ ℱ,
            |unaryPopulationRisk μ ℓ f - unaryEmpiricalRisk S ℓ f| ≤
              C₁ * L_ℓ * rademacherRateTerm (Module.finrank ℝ E) κ_max L n +
                3 * (L_ℓ * B) * √(Real.log (1 / δ) / (n : ℝ))} := by
  obtain ⟨C₁, N₀, hC₁, hN₀, hmain⟩ :=
    generalization_error_rate_of_dim_ge_two hdim hcurv μ hL hB hℱ
  refine ⟨C₁, N₀, hC₁, hN₀, fun {n} hn {δ} hδ0 hδ2 {ℓ L_ℓ} hL_ℓ hℓ_lip ↦ ?_⟩
  let ℓ₀ : ℝ → ℝ := fun t ↦ ℓ t - ℓ 0
  have hℓ_cont : Continuous ℓ := Metric.continuous_of_mem_lipschitzSet hℓ_lip
  have hℓ₀_cont : Continuous ℓ₀ := hℓ_cont.sub continuous_const
  have hℓ₀_bdd : ∀ f ∈ ℱ, ∀ x : M, |ℓ₀ (f x)| ≤ L_ℓ * B := fun f hf x ↦ by
    dsimp only [ℓ₀]
    calc |ℓ (f x) - ℓ 0| ≤ L_ℓ * dist (f x) 0 := hℓ_lip (f x) 0
      _ = L_ℓ * |f x| := by rw [Real.dist_eq, sub_zero]
      _ ≤ L_ℓ * B := mul_le_mul_of_nonneg_left ((hℱ hf).1 x) hL_ℓ
  have hbound := hmain hn hδ0 hδ2 (ℓ := fun _ t ↦ ℓ₀ t) hL_ℓ (mul_nonneg hL_ℓ hB.le)
    (fun f hf ↦ (hℓ₀_cont.comp (Metric.continuous_of_mem_lipschitzSet (hℱ hf).2)).measurable)
    (fun _ a b ↦ by
      dsimp only [ℓ₀]
      rw [show (ℓ a - ℓ 0) - (ℓ b - ℓ 0) = ℓ a - ℓ b by ring, ← Real.dist_eq]
      exact hℓ_lip a b)
    hℓ₀_bdd
  have hn_pos : 0 < n := by omega
  refine hbound.trans (measureReal_mono fun S hS f hf ↦ ?_)
  have hint : Integrable (fun x ↦ ℓ (f x)) μ :=
    Integrable.of_bound
      (hℓ_cont.comp (Metric.continuous_of_mem_lipschitzSet (hℱ hf).2)).aestronglyMeasurable
      (L_ℓ * B + |ℓ 0|) (ae_of_all μ fun x ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |ℓ (f x) - ℓ 0| ≤ L_ℓ * B := hℓ₀_bdd f hf x
        linarith [abs_sub_abs_le_abs_sub (ℓ (f x)) (ℓ 0)])
  have hcenter := unaryPopulationRisk_sub_unaryEmpiricalRisk_sub_const μ hn_pos S hint (ℓ 0)
  have hS_f := hS f hf
  simp only [populationRisk_const_left, empiricalRisk_const_left] at hS_f
  rw [← hcenter]
  exact hS_f

/-- **Corollary 1, Step 4 (Leading-Order Asymptotic Dominance, `main.tex:613–621`)**: because
$d \ge 2$ implies $n^{-1/2} \le n^{-1/d}$ and $1 \le d \log(L \sqrt{n}) + \psi(\kappa_{\max}, L)$
for large $n$, for fixed $\delta \in (0, 1)$, $L_\ell > 0$, and $M_{\mathrm{loss}} \ge 0$, the
confidence term is absorbed into the leading-order rate
$C_{\mathrm{lead}} L_\ell \,\mathrm{rademacherRateTerm}\, d\, \kappa_{\max}\, L\, n$. -/
theorem generalization_error_leading_order
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    (μ : Measure M) [IsProbabilityMeasure μ]
    {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B)
    {ℓ : M → ℝ → ℝ} {L_ℓ M_loss : ℝ} (hL_ℓ : 0 < L_ℓ) (hM_loss : 0 ≤ M_loss)
    (hℓ_meas : ∀ f ∈ ℱ, Measurable (fun x ↦ ℓ x (f x)))
    (hℓ_lip : ∀ x : M, ∀ a b : ℝ, |ℓ x a - ℓ x b| ≤ L_ℓ * |a - b|)
    (hℓ_bdd : ∀ f ∈ ℱ, ∀ x : M, |ℓ x (f x)| ≤ M_loss)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (C_lead : ℝ) (N₀ : ℕ), 0 ≤ C_lead ∧ 0 < N₀ ∧
      ∀ {n : ℕ}, N₀ ≤ n →
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
          {S : Fin n → M | ∀ f ∈ ℱ,
            |populationRisk μ ℓ f - empiricalRisk S ℓ f| ≤
              C_lead * L_ℓ * rademacherRateTerm (Module.finrank ℝ E) κ_max L n} := by
  obtain ⟨c, hc⟩ :=
    (populationRademacherComplexity_isBigO_rademacherRateTerm hdim hcurv μ hL hB hℱ).bound
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hc
  let d := Module.finrank ℝ E
  let C_rad : ℝ := max c 0
  let C_conf : ℝ := 3 * M_loss * √(Real.log (2 / δ) / 2) / L_ℓ
  let C_lead : ℝ := 2 * C_rad + C_conf
  let N₀ : ℕ := max 1 (max N₁ (Nat.ceil ((Real.exp 1 / L) ^ 2) + 1))
  have hlog2_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hC_rad : 0 ≤ C_rad := le_max_right c 0
  have hC_conf : 0 ≤ C_conf := by dsimp only [C_conf]; positivity
  refine ⟨C_lead, N₀, add_nonneg (mul_nonneg zero_le_two hC_rad) hC_conf, by omega,
    fun {n} hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpac := generalization_error_bound_of_bounded_loss μ hn_pos hB.le hℱ hL_ℓ.le hM_loss
    hℓ_meas hℓ_lip hℓ_bdd hδ0 hδ1
  have hrad_bd := hN₁ n ((le_max_left N₁ _).trans ((le_max_right 1 _).trans hn))
  have hrad_nn := populationRademacherComplexity_nonneg_of_subset μ n hℱ
  have hrate_nn := rademacherRateTerm_nonneg d κ_max L n
  rw [Real.norm_of_nonneg hrad_nn, Real.norm_of_nonneg hrate_nn] at hrad_bd
  have hrad_le : populationRademacherComplexity (Fin n) μ ℱ ≤
      C_rad * rademacherRateTerm d κ_max L n :=
    hrad_bd.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) hrate_nn)
  have hLsn : Real.exp 1 ≤ L * √(n : ℝ) := by
    have h1 : (Nat.ceil ((Real.exp 1 / L) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_right N₁ _).trans (le_max_right 1 _)).trans hn
    have hceil : (Real.exp 1 / L) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by linarith)
    have h2 : Real.exp 1 / L ≤ √(n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp 1 / L)]
      exact Real.sqrt_le_sqrt hceil
    exact ((div_le_iff₀ hL).mp h2).trans_eq (mul_comm _ _)
  have hlog1 : 1 ≤ Real.log (L * √(n : ℝ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hLsn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hsqrt_arg : 1 ≤ (d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L := by
    have h1 : 1 ≤ (d : ℝ) * Real.log (L * √(n : ℝ)) := one_le_mul_of_one_le_of_one_le hd1 hlog1
    linarith [curvaturePenalty_nonneg (κ := κ_max) hL.le]
  have hsqrt_ge1 : 1 ≤ √((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hsqrt_arg
  have hpow_le : (n : ℝ) ^ (1 / (d : ℝ)) ≤ √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hdim))
  have hinv_le : 1 / √(n : ℝ) ≤ rademacherRateTerm d κ_max L n := by
    rw [rademacherRateTerm_def]
    calc 1 / √(n : ℝ)
        ≤ 1 / (n : ℝ) ^ (1 / (d : ℝ)) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_real_pos _) hpow_le
      _ ≤ √((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) /
            (n : ℝ) ^ (1 / (d : ℝ)) := by gcongr
  have hconf_le : 3 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ))) ≤
      C_conf * L_ℓ * rademacherRateTerm d κ_max L n := by
    have hsplit : √(Real.log (2 / δ) / (2 * (n : ℝ))) =
        √(Real.log (2 / δ) / 2) * (1 / √(n : ℝ)) := by
      rw [show Real.log (2 / δ) / (2 * (n : ℝ)) = (Real.log (2 / δ) / 2) * (1 / (n : ℝ)) by ring,
        Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv]
      ring
    calc 3 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ)))
        = (3 * M_loss * √(Real.log (2 / δ) / 2)) * (1 / √(n : ℝ)) := by rw [hsplit]; ring
      _ ≤ (3 * M_loss * √(Real.log (2 / δ) / 2)) * rademacherRateTerm d κ_max L n :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = C_conf * L_ℓ * rademacherRateTerm d κ_max L n := by
          dsimp only [C_conf]; field_simp [hL_ℓ.ne']
  refine hpac.trans (measureReal_mono fun S hS f hf ↦ ?_)
  calc |populationRisk μ ℓ f - empiricalRisk S ℓ f|
      ≤ 2 * L_ℓ * populationRademacherComplexity (Fin n) μ ℱ +
          3 * M_loss * √(Real.log (2 / δ) / (2 * (n : ℝ))) := hS f hf
    _ ≤ 2 * L_ℓ * (C_rad * rademacherRateTerm d κ_max L n) +
          C_conf * L_ℓ * rademacherRateTerm d κ_max L n := by gcongr
    _ = C_lead * L_ℓ * rademacherRateTerm d κ_max L n := by dsimp only [C_lead]; ring

/-- **Corollary 1 Euclidean Recovery (`main.tex:150, 633`)**: when $\kappa_{\max} = 0$, the
curvature penalty vanishes (`negCurvaturePenalty 0 L = 0`, `curvaturePenalty 0 L = 0`), recovering
the Euclidean rate $L_\ell \sqrt{d \log(L \sqrt{n})} / n^{1/d} + M_{\mathrm{loss}}
\sqrt{\log(1/\delta) / n}$. -/
theorem generalization_error_rate_euclidean_recovery
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {κ_min : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min 0)
    (μ : Measure M) [IsProbabilityMeasure μ]
    {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    ∃ (C₁ : ℝ) (N₀ : ℕ), 0 ≤ C₁ ∧ 0 < N₀ ∧
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ {ℓ : M → ℝ → ℝ} {L_ℓ M_loss : ℝ}, 0 ≤ L_ℓ → 0 ≤ M_loss →
      (∀ f ∈ ℱ, Measurable (fun x ↦ ℓ x (f x))) →
      (∀ x : M, ∀ a b : ℝ, |ℓ x a - ℓ x b| ≤ L_ℓ * |a - b|) →
      (∀ f ∈ ℱ, ∀ x : M, |ℓ x (f x)| ≤ M_loss) →
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
          {S : Fin n → M | ∀ f ∈ ℱ,
            |populationRisk μ ℓ f - empiricalRisk S ℓ f| ≤
              C₁ * L_ℓ *
                (√((Module.finrank ℝ E : ℝ) * Real.log (L * √(n : ℝ))) /
                  (n : ℝ) ^ (1 / (Module.finrank ℝ E : ℝ))) +
                3 * M_loss * √(Real.log (1 / δ) / (n : ℝ))} := by
  simpa only [rademacherRateTerm_zero_curvature] using
    generalization_error_rate_of_dim_ge_two hdim hcurv μ hL hB hℱ

end CurvatureAdaptiveGeneralization

end Papers.arxiv_2507_02999

end
