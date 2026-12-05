module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts,
   "Nonequispaced fast Fourier transforms for bandlimited functions", arXiv:2502.07155,
   https://arxiv.org/abs/2502.07155. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07155.BandlimitedSampling

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Sample Decay, Sample Fourier Series, Aliasing, and Fubini–Tonelli Factorization

This module formalizes the sample-domain and spectral-domain properties of the regularized Shannon
sampling procedure from Section 4 of Kircheis and Potts (`arXiv:2502.07155`):

* the Plancherel–Pólya / Schmeisser–Sickel $\ell_1(\mathbb{Z}^d)$ sample-decay property for
  integrable bandlimited functions $f \in \mathcal{B}_{M/2}(\mathbb{R}^d) \cap L_1(\mathbb{R}^d)$,
* the $L$-periodic sample Fourier series $\hat{\nu}(\boldsymbol{v}) =
  \sum_{\boldsymbol{\ell} \in \mathbb{Z}^d} f(\boldsymbol{\ell}/L)\,
  e^{-2\pi i \langle \boldsymbol{\ell}, \boldsymbol{v}\rangle / L}$, its uniform convergence,
  continuity, $L\mathbb{Z}^d$-periodicity, and aliasing coset decomposition,
* the exact spectral identity $\hat{f}(\boldsymbol{v}) = L^{-d} \hat{\nu}(\boldsymbol{v})$ on
  $[-L/2, L/2]^d$, and
* the Fubini–Tonelli Fourier factorization $\widehat{R_{\varphi,m} f}(\boldsymbol{v}) =
  \hat{\nu}(\boldsymbol{v}) \cdot \hat{\psi}(\boldsymbol{v})$.

## Main declarations

* `Papers.arxiv_2502_07155.summable_norm_samples_of_integrable`: $\ell_1(\mathbb{Z}^d)$
  summability of equispaced samples $(f(\boldsymbol{\ell}/L))_{\boldsymbol{\ell} \in \mathbb{Z}^d}$
  for $f \in \mathcal{B}_{M/2}(\mathbb{R}^d) \cap L_1(\mathbb{R}^d)$ and $0 < L$.
* `Papers.arxiv_2502_07155.sampleSeries`,
  `Papers.arxiv_2502_07155.tendstoUniformly_sampleSeries`,
  `Papers.arxiv_2502_07155.continuous_sampleSeries`,
  `Papers.arxiv_2502_07155.sampleSeries_periodic`,
  `Papers.arxiv_2502_07155.sampleSeries_aliasing_decomp`: the $L$-periodic sample Fourier series
  $\hat{\nu}$, its uniform convergence on $\mathbb{R}^d$, continuity, $L\mathbb{Z}^d$-periodicity,
  and aliasing decomposition over cosets of $\mathcal{I}_{\boldsymbol{\Theta}}$.
* `Papers.arxiv_2502_07155.fourier_toLp_ae_eq_sampleSeries`,
  `Papers.arxiv_2502_07155.fourier_eq_inv_pow_mul_sampleSeries`: almost-everywhere and pointwise
  spectral identities $\hat{f}(\boldsymbol{v}) = L^{-d} \hat{\nu}(\boldsymbol{v})$ on
  $[-L/2, L/2]^d$.
* `Papers.arxiv_2502_07155.integrable_regShannonApprox`,
  `Papers.arxiv_2502_07155.fourier_regShannonApprox_eq`: integrability of $R_{\varphi,m} f$ and
  Fubini–Tonelli factorization $\widehat{R_{\varphi,m} f}(\boldsymbol{v}) =
  \hat{\nu}(\boldsymbol{v}) \cdot \hat{\psi}(\boldsymbol{v})$.

## Source correspondence

* Section 4 (`\label{sec:fast_algorithm_FT}`, `doc.tex` lines 578--678):
  - Equation `(4.1)` (`\eqref{eq:sampledecay}`, line 582) and line 593 (`\cite[Lemma~2]{ScSi00}`):
    `summable_norm_samples_of_integrable`.
  - Lines 587--592: `sampleSeries`, `tendstoUniformly_sampleSeries`,
    `fourier_toLp_ae_eq_sampleSeries`, `fourier_eq_inv_pow_mul_sampleSeries`.
  - Equations `(4.3)`--`(4.4)` (`\eqref{eq:approx_fourier_trafo}`, `\eqref{eq:def_nuhat}`,
    lines 613--662): `integrable_regShannonApprox`, `fourier_regShannonApprox_eq`,
    `continuous_sampleSeries`, `sampleSeries_periodic`.
  - Lines 670--678: `sampleSeries_aliasing_decomp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace RealInnerProductSpace
  SchwartzMap Topology

namespace Papers.arxiv_2502_07155

private lemma sum_one_div_one_add_sq_tail_le {L : ℕ} (hL : 0 < L) (s : Finset ℤ) (y : ℝ)
    (f : ℤ → ℕ) (hinj : Set.InjOn f s)
    (hbound : ∀ k ∈ s, 0 < (f k : ℝ) ∧ (f k : ℝ) / (L : ℝ) ≤ |(k : ℝ) / (L : ℝ) - y|) :
    ∑ k ∈ s, 1 / (1 + ((k : ℝ) / (L : ℝ) - y) ^ 2) ≤
      (L : ℝ) ^ 2 * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr one_lt_two
  calc ∑ k ∈ s, 1 / (1 + ((k : ℝ) / (L : ℝ) - y) ^ 2)
      ≤ ∑ k ∈ s, (L : ℝ) ^ 2 * (((f k : ℝ) ^ 2)⁻¹) := Finset.sum_le_sum fun k hk ↦ by
        obtain ⟨hfn_pos, hky⟩ := hbound k hk
        have hsq : ((f k : ℝ) / (L : ℝ)) ^ 2 ≤ ((k : ℝ) / (L : ℝ) - y) ^ 2 := by
          rw [← sq_abs ((k : ℝ) / (L : ℝ) - y)]
          exact pow_le_pow_left₀ (div_nonneg hfn_pos.le hLpos.le) hky 2
        have hpos_sq : 0 < ((f k : ℝ) / (L : ℝ)) ^ 2 := sq_pos_of_pos (div_pos hfn_pos hLpos)
        calc 1 / (1 + ((k : ℝ) / (L : ℝ) - y) ^ 2) ≤ 1 / ((k : ℝ) / (L : ℝ) - y) ^ 2 :=
              one_div_le_one_div_of_le (hpos_sq.trans_le hsq) (by linarith)
          _ ≤ 1 / ((f k : ℝ) / (L : ℝ)) ^ 2 := one_div_le_one_div_of_le hpos_sq hsq
          _ = (L : ℝ) ^ 2 * ((f k : ℝ) ^ 2)⁻¹ := by rw [div_pow, one_div_div, div_eq_mul_inv]
    _ = (L : ℝ) ^ 2 * ∑ n ∈ s.image f, ((n : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ (L : ℝ) ^ 2 * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (hp.sum_le_tsum (s.image f) fun _ _ ↦ by positivity) (sq_nonneg _)

private lemma summable_one_div_one_add_sq_grid (L : ℕ) (hL : 0 < L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : ℝ) (s : Finset ℤ),
      ∑ k ∈ s, 1 / (1 + ((k : ℝ) / (L : ℝ) - y) ^ 2) ≤ B := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set S : ℝ := ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨((2 * L + 1 : ℕ) : ℝ) + 2 * (L : ℝ) ^ 2 * S, by positivity, fun y s ↦ ?_⟩
  classical
  let k₀ : ℤ := ⌊(L : ℝ) * y⌋
  let mid : Finset ℤ := Finset.Icc (k₀ - (L : ℤ)) (k₀ + (L : ℤ))
  rw [← Finset.sum_inter_add_sum_sdiff s mid]
  have hmid_le : ∑ k ∈ s ∩ mid, 1 / (1 + ((k : ℝ) / (L : ℝ) - y) ^ 2) ≤ ((2 * L + 1 : ℕ) : ℝ) :=
    (Finset.sum_le_sum fun k _ ↦ div_le_one_of_le₀
      (by linarith [sq_nonneg ((k : ℝ) / (L : ℝ) - y)]) (by positivity)).trans <| by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans_eq (by
        have hcard : mid.card = 2 * L + 1 := by simp only [mid, Int.card_Icc]; omega
        exact_mod_cast hcard)
  let posSet := (s \ mid).filter fun k ↦ k₀ + (L : ℤ) < k
  let negSet := (s \ mid).filter fun k ↦ k < k₀ - (L : ℤ)
  have hsplit : s \ mid = posSet ∪ negSet := by
    ext k; simp only [posSet, negSet, mid, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_Icc]
    by_cases hk : k ∈ s
    · simp only [hk, true_and]; omega
    · simp [hk]
  have hdisj : Disjoint posSet negSet := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [posSet, negSet, Finset.mem_filter] at h1 h2; omega
  have hpos_bound := sum_one_div_one_add_sq_tail_le hL posSet y (fun k ↦ (k - (k₀ + 1)).toNat)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [posSet, Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂; dsimp only at heq; omega)
    (fun k hk ↦ by
      simp only [posSet, Finset.mem_filter] at hk
      refine ⟨by exact_mod_cast (by omega : 1 ≤ (k - (k₀ + 1)).toNat), ?_⟩
      have hcast : (((k - (k₀ + 1)).toNat : ℕ) : ℝ) = (k : ℝ) - ((k₀ : ℝ) + 1) := by
        have h := congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg (by omega : 0 ≤ k - (k₀ + 1)))
        push_cast at h; linarith
      have hfl : y < ((k₀ : ℝ) + 1) / (L : ℝ) := by
        rw [lt_div_iff₀ hLpos]; linarith [Int.lt_floor_add_one ((L : ℝ) * y)]
      exact (by rw [hcast, sub_div]; linarith :
        (((k - (k₀ + 1)).toNat : ℕ) : ℝ) / (L : ℝ) ≤ (k : ℝ) / (L : ℝ) - y).trans (le_abs_self _))
  have hneg_bound := sum_one_div_one_add_sq_tail_le hL negSet y (fun k ↦ (k₀ - k).toNat)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [negSet, Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂; dsimp only at heq; omega)
    (fun k hk ↦ by
      simp only [negSet, Finset.mem_filter] at hk
      refine ⟨by exact_mod_cast (by omega : 1 ≤ (k₀ - k).toNat), ?_⟩
      have hcast : (((k₀ - k).toNat : ℕ) : ℝ) = (k₀ : ℝ) - (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k₀ - k)
      have hfl : (k₀ : ℝ) / (L : ℝ) ≤ y := (div_le_iff₀ hLpos).mpr
        (by linarith [Int.floor_le ((L : ℝ) * y)])
      exact (by rw [hcast, sub_div]; linarith :
        (((k₀ - k).toNat : ℕ) : ℝ) / (L : ℝ) ≤ y - (k : ℝ) / (L : ℝ)).trans
          ((abs_sub_comm ((k : ℝ) / (L : ℝ)) y).symm ▸ le_abs_self (y - (k : ℝ) / (L : ℝ))))
  rw [hsplit, Finset.sum_union hdisj]; linarith

/-- **Plancherel–Pólya / Schmeisser–Sickel integrable sample-decay theorem**: for $f \in
\mathcal{B}_{M/2}(\mathbb{R}^d) \cap L_1(\mathbb{R}^d)$ and $L > 0$, $(f(\boldsymbol{\ell}/L))$
is $\ell_1(\mathbb{Z}^d)$-summable. -/
theorem summable_norm_samples_of_integrable {d M L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hf₁ : Integrable f volume) (hL : 0 < L) :
    Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖) := by
  obtain ⟨η₁, _, hη₁_one, _, _⟩ := MeasureTheory.exists_schwartz_fourier_one_on_compact
    (K := Set.Icc (-(M : ℝ) / 2) ((M : ℝ) / 2)) (U := Set.univ)
    isCompact_Icc isOpen_univ (subset_univ _)
  let C₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 η₁ + SchwartzMap.seminorm ℝ 2 0 η₁
  have hC₀_nonneg : 0 ≤ C₀ := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hη₁_decay : ∀ t : ℝ, ‖η₁ t‖ ≤ C₀ * (1 / (1 + t ^ 2)) := fun t ↦ by
    have h0 := SchwartzMap.norm_le_seminorm ℝ η₁ t
    have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ η₁ 2 t
    rw [Real.norm_eq_abs, sq_abs] at h2
    rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]; linarith
  have hη₁_le : ∀ t : ℝ, ‖η₁ t‖ ≤ C₀ := fun t ↦ (hη₁_decay t).trans
    (mul_le_of_le_one_right hC₀_nonneg
      (div_le_one_of_le₀ (by linarith [sq_nonneg t]) (by positivity)))
  obtain ⟨B₁, _, hB₁⟩ := summable_one_div_one_add_sq_grid L hL
  let η : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ ∏ i : Fin d, η₁ (z i)
  have hη_cont : Continuous η := by dsimp [η]; fun_prop
  have hη_le : ∀ z : EuclideanSpace ℝ (Fin d), ‖η z‖ ≤ C₀ ^ d := fun z ↦ by
    dsimp [η]; rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hη₁_le (z i)).trans_eq (by simp)
  have hFη₁_int : Integrable (𝓕 (η₁ : ℝ → ℂ)) volume := (𝓕 η₁).integrable (μ := volume)
  have hη₁_inv : ∀ t : ℝ, η₁ t = ∫ u : ℝ, 𝓕 (η₁ : ℝ → ℂ) u *
      Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ)) := fun t ↦ by
    rw [← congr_fun (η₁.continuous.fourierInv_fourier_eq (η₁.integrable (μ := volume)) hFη₁_int) t,
      Real.fourierInv_eq]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]
    congr 2; simp [RCLike.inner_apply]; ring
  let H : EuclideanSpace ℝ (Fin d) → ℂ := fun v ↦ ∏ i : Fin d, 𝓕 (η₁ : ℝ → ℂ) (v i)
  have hH_int : Integrable H volume :=
    ((PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
      (MeasureTheory.Integrable.fintype_prod fun _ ↦ hFη₁_int)
  have hη_inv : ∀ z : EuclideanSpace ℝ (Fin d),
      η z = ∫ v : EuclideanSpace ℝ (Fin d),
        H v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, z⟫_ℝ : ℂ)) := fun z ↦ by
    let g : (Fin d → ℝ) → ℂ := fun u ↦ ∏ i : Fin d, (𝓕 (η₁ : ℝ → ℂ) (u i) *
      Complex.exp (2 * Real.pi * Complex.I * (u i : ℂ) * (z i : ℂ)))
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
        H v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, z⟫_ℝ : ℂ))) =
        fun v ↦ g ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm v) := by
      ext v; simp only [H, g, Finset.prod_mul_distrib, ← Complex.exp_sum]; congr 2
      rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring_nf; rfl
    rw [heq, (PiLp.volume_preserving_ofLp (Fin d)).integral_comp' g]
    dsimp only [g]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun (i : Fin d) (t : ℝ) ↦ 𝓕 (η₁ : ℝ → ℂ) t *
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (z i : ℂ)))]
    exact Finset.prod_congr rfl fun i _ ↦ hη₁_inv (z i)
  have hrepr : ∀ x : EuclideanSpace ℝ (Fin d),
      f x = ∫ y : EuclideanSpace ℝ (Fin d), f y * η (x - y) := fun x ↦ by
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f p.1 * (H p.2 * Complex.exp (2 * Real.pi * Complex.I * (⟪p.2, x - p.1⟫_ℝ : ℂ))))
        (volume.prod volume) :=
      (hf₁.norm.mul_prod hH_int.norm).mono'
        ((hf₁.aestronglyMeasurable.comp_fst).mul ((hH_int.aestronglyMeasurable.comp_snd).mul
          (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪p.2, x - p.1⟫_ℝ : ℂ))).aestronglyMeasurable))
        (.of_forall fun p ↦ by
          rw [norm_mul, norm_mul, show 2 * Real.pi * Complex.I * (⟪p.2, x - p.1⟫_ℝ : ℂ) =
            ((2 * Real.pi * ⟪p.2, x - p.1⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [show (∫ y, f y * η (x - y)) =
        ∫ v, (∫ y, f y * (H v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, x - y⟫_ℝ : ℂ)))) from by
      rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ f y * η (x - y)) = fun y ↦
        ∫ v, f y * (H v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, x - y⟫_ℝ : ℂ))) from
        funext fun y ↦ by rw [hη_inv (x - y), ← integral_const_mul]]
      exact integral_integral_swap hprod_int]
    have hinner_eq : ∀ v : EuclideanSpace ℝ (Fin d),
        (∫ y, f y * (H v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, x - y⟫_ℝ : ℂ)))) =
          𝓕 f v * H v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) := fun v ↦ by
      have hpull : (fun y : EuclideanSpace ℝ (Fin d) ↦
          f y * (H v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, x - y⟫_ℝ : ℂ)))) =
          fun y ↦ (𝐞 (-⟪y, v⟫_ℝ) • f y) *
            (H v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ))) := by
        ext y; simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
        have hexp : Complex.exp (2 * Real.pi * Complex.I * (⟪v, x - y⟫_ℝ : ℂ)) =
            Complex.exp (↑(2 * Real.pi * -⟪y, v⟫_ℝ) * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; rw [inner_sub_right, real_inner_comm v y]
          push_cast; ring
        rw [hexp]; ring
      rw [hpull, integral_mul_const, ← Real.fourier_eq, ← mul_assoc]
    simp_rw [hinner_eq]
    rw [hf.eq_integral_fourier_closedCube hf₁ x,
      ← integral_indicator (measurableSet_closedCube d ((M : ℝ) / 2))]
    refine integral_congr_ae (.of_forall fun v ↦ ?_); dsimp only
    by_cases hv : v ∈ closedCube d ((M : ℝ) / 2)
    · rw [Set.indicator_of_mem hv]; dsimp only [H]
      rw [Finset.prod_eq_one fun i _ ↦
        hη₁_one (v i) (by rw [neg_div]; exact mem_closedCube_iff.mp hv i), mul_one]
    · rw [Set.indicator_of_notMem hv, hf.fourier_eq_zero_of_notMem_closedCube hf₁ hv,
        zero_mul, zero_mul]
  have hsum_η_le : ∀ (s : Finset (Fin d → ℤ)) (y : EuclideanSpace ℝ (Fin d)),
      ∑ ℓ ∈ s, ‖η (gridPoint L ℓ - y)‖ ≤ (C₀ * B₁) ^ d := fun s y ↦ by
    classical
    let t : Finset ℤ := Finset.biUnion s fun ℓ ↦ Finset.univ.image ℓ
    calc ∑ ℓ ∈ s, ‖η (gridPoint L ℓ - y)‖
        ≤ ∑ ℓ ∈ Fintype.piFinset (fun _ : Fin d ↦ t), ‖η (gridPoint L ℓ - y)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦ Fintype.mem_piFinset.mpr fun i ↦
            Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_image_of_mem ℓ (Finset.mem_univ i)⟩)
            fun _ _ _ ↦ norm_nonneg _
      _ = ∏ i : Fin d, ∑ k ∈ t, ‖η₁ ((k : ℝ) / (L : ℝ) - y i)‖ := by
          simp only [η, norm_prod, PiLp.sub_apply, gridPoint_apply]
          exact (Finset.prod_univ_sum (fun _ : Fin d ↦ t)
            fun i k ↦ ‖η₁ ((k : ℝ) / (L : ℝ) - y i)‖).symm
      _ ≤ ∏ _ : Fin d, (C₀ * B₁) := Finset.prod_le_prod₀
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun i _ ↦
          (Finset.sum_le_sum fun k _ ↦ hη₁_decay _).trans
            ((Finset.mul_sum t (fun k ↦ 1 / (1 + ((k : ℝ) / (L : ℝ) - y i) ^ 2)) C₀).symm.le.trans
              (mul_le_mul_of_nonneg_left (hB₁ (y i) t) hC₀_nonneg))
      _ = (C₀ * B₁) ^ d := by simp
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := (C₀ * B₁) ^ d * ∫ y : EuclideanSpace ℝ (Fin d), ‖f y‖) fun s ↦ ?_
  have hterm_int : ∀ ℓ : Fin d → ℤ,
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖f y‖ * ‖η (gridPoint L ℓ - y)‖) volume :=
    fun ℓ ↦ (hf₁.norm.const_mul (C₀ ^ d)).mono'
      (hf₁.norm.aestronglyMeasurable.mul
        ((hη_cont.comp (continuous_const.sub continuous_id)).norm.aestronglyMeasurable))
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm (C₀ ^ d)]
        exact mul_le_mul_of_nonneg_left (hη_le _) (norm_nonneg _))
  calc ∑ ℓ ∈ s, ‖f (gridPoint L ℓ)‖
      = ∑ ℓ ∈ s, ‖∫ y : EuclideanSpace ℝ (Fin d), f y * η (gridPoint L ℓ - y)‖ :=
        Finset.sum_congr rfl fun ℓ _ ↦ by rw [hrepr (gridPoint L ℓ)]
    _ ≤ ∑ ℓ ∈ s, ∫ y : EuclideanSpace ℝ (Fin d), ‖f y * η (gridPoint L ℓ - y)‖ :=
        Finset.sum_le_sum fun ℓ _ ↦ norm_integral_le_integral_norm _
    _ = ∫ y : EuclideanSpace ℝ (Fin d), ∑ ℓ ∈ s, ‖f y‖ * ‖η (gridPoint L ℓ - y)‖ := by
        simp_rw [norm_mul]; exact (integral_finsetSum s fun ℓ _ ↦ hterm_int ℓ).symm
    _ = ∫ y : EuclideanSpace ℝ (Fin d), ‖f y‖ * ∑ ℓ ∈ s, ‖η (gridPoint L ℓ - y)‖ := by
        congr 1 with y; exact (Finset.mul_sum ..).symm
    _ ≤ ∫ y : EuclideanSpace ℝ (Fin d), ‖f y‖ * (C₀ * B₁) ^ d :=
        integral_mono_of_nonneg (.of_forall fun _ ↦
          mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          (hf₁.norm.mul_const _) (.of_forall fun y ↦
            mul_le_mul_of_nonneg_left (hsum_η_le s y) (norm_nonneg _))
    _ = (C₀ * B₁) ^ d * ∫ y : EuclideanSpace ℝ (Fin d), ‖f y‖ := by
        rw [integral_mul_const, mul_comm]

/-- $L$-periodic sample Fourier series $\hat{\nu}(\boldsymbol{v})$. -/
def sampleSeries {d : ℕ} (L : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' ℓ : Fin d → ℤ, f (gridPoint L ℓ) *
    Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ))

theorem sampleSeries_def {d : ℕ} (L : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    sampleSeries L f v = ∑' ℓ : Fin d → ℤ, f (gridPoint L ℓ) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ)) := by rfl

private lemma norm_exp_sampleSeries_term {d L : ℕ} (ℓ : Fin d → ℤ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ))‖ = 1 := by
  rw [show -2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ) =
    ((-2 * Real.pi * ⟪intVec ℓ, v⟫_ℝ / (L : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem summable_norm_sampleSeries_term {d L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsum : Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖)) (v : EuclideanSpace ℝ (Fin d)) :
    Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ))‖) :=
  hsum.congr fun ℓ ↦ by rw [norm_mul, norm_exp_sampleSeries_term, mul_one]

theorem summable_sampleSeries_term {d L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsum : Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖)) (v : EuclideanSpace ℝ (Fin d)) :
    Summable (fun ℓ : Fin d → ℤ ↦ f (gridPoint L ℓ) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ))) :=
  (summable_norm_sampleSeries_term hsum v).of_norm

theorem tendstoUniformly_sampleSeries {d L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsum : Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖)) :
    TendstoUniformly (fun (s : Finset (Fin d → ℤ)) (v : EuclideanSpace ℝ (Fin d)) ↦
      ∑ ℓ ∈ s, f (gridPoint L ℓ) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ)))
      (sampleSeries L f) atTop :=
  tendstoUniformly_tsum hsum fun ℓ v ↦ by rw [norm_mul, norm_exp_sampleSeries_term, mul_one]

theorem continuous_sampleSeries {d L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsum : Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖)) : Continuous (sampleSeries L f) :=
  continuous_tsum (fun ℓ ↦ by fun_prop) hsum fun ℓ v ↦ by
    rw [norm_mul, norm_exp_sampleSeries_term, mul_one]

theorem sampleSeries_periodic {d L : ℕ} (hL : 0 < L) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ) :
    sampleSeries L f (v + (L : ℝ) • intVec z) = sampleSeries L f v := by
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [sampleSeries_def, sampleSeries_def]; congr 1 with ℓ; congr 1
  have hiz : ⟪intVec ℓ, intVec z⟫_ℝ = ((∑ i : Fin d, ℓ i * z i : ℤ) : ℝ) := by
    rw [inner_intVec_apply]; simp
  rw [inner_add_right, real_inner_smul_right, hiz,
    show -2 * Real.pi * Complex.I *
      (((⟪intVec ℓ, v⟫_ℝ + (L : ℝ) * ((∑ i : Fin d, ℓ i * z i : ℤ) : ℝ)) : ℝ) : ℂ) / (L : ℝ) =
      -2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ) +
        ((-(∑ i : Fin d, ℓ i * z i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [hLne]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem sampleSeries_aliasing_decomp {d L Θ : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsum : Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖)) (hΘ : 0 < Θ)
    (v : EuclideanSpace ℝ (Fin d)) :
    sampleSeries L f v =
      (∑ ℓ ∈ freqIndexSet d Θ, f (gridPoint L ℓ) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ))) +
      ∑' r : {r : Fin d → ℤ // r ≠ 0}, ∑ ℓ ∈ freqIndexSet d Θ,
        f (gridPoint L (fun i ↦ ℓ i + (Θ : ℤ) * r.1 i)) * Complex.exp (-2 * Real.pi * Complex.I *
          (⟪intVec (fun i ↦ ℓ i + (Θ : ℤ) * r.1 i), v⟫_ℝ : ℂ) / (L : ℝ)) :=
  tsum_eq_sum_freqIndexSet_add_tsum_ne_zero hΘ (summable_sampleSeries_term hsum v)

/-- Almost-everywhere spectral identity on $[-L/2, L/2]^d$: $(\mathcal{F} f)(\boldsymbol{v}) =
L^{-d} \hat{\nu}(\boldsymbol{v})$ for almost every $\boldsymbol{v} \in [-L/2, L/2]^d$. -/
theorem fourier_toLp_ae_eq_sampleSeries {d M L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hsum : Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖))
    (hL : 0 < L) (hML : M ≤ L) :
    ∀ᵐ v ∂volume, v ∈ closedCube d ((L : ℝ) / 2) →
      (𝓕 (hf.memLp.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) v =
        (((L : ℝ) ^ d : ℂ))⁻¹ * sampleSeries L f v := by
  have hfL : IsBandlimited d L f := hf.mono hML
  rw [show hf.memLp.toLp f = hfL.memLp.toLp f from
    Lp.ext (hf.memLp.coeFn_toLp.trans hfL.memLp.coeFn_toLp.symm)]
  let Ff : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 (hfL.memLp.toLp f)
  let hT_mem := memLp_torus_comp_torusScaleMap hL (Lp.stronglyMeasurable Ff)
    ((Lp.memLp Ff).restrict _)
  let G_lp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hT_mem.toLp _
  let S_per : (Fin d → ℝ) → ℂ :=
    fun u ↦ (((L : ℝ) ^ d : ℂ))⁻¹ * sampleSeries L f ((L : ℝ) • WithLp.toLp 2 u)
  have hS_cont : Continuous S_per := continuous_const.mul ((continuous_sampleSeries hsum).comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).const_smul (L : ℝ)))
  have hS_per : ∀ m : Fin d → ℤ, Function.Periodic S_per fun i ↦ (m i : ℝ) := fun m u ↦ by
    dsimp only [S_per]
    rw [show (L : ℝ) • WithLp.toLp 2 (u + fun i ↦ (m i : ℝ)) =
      (L : ℝ) • WithLp.toLp 2 u + (L : ℝ) • intVec m by ext i; simp, sampleSeries_periodic hL]
  obtain ⟨ν_fun, hν_cont, hν_eq⟩ :=
    TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hS_cont hS_per
  let ν : C(UnitAddTorus (Fin d), ℂ) := ⟨ν_fun, hν_cont⟩
  let c : (Fin d → ℤ) → ℂ := fun n ↦ (((L : ℝ) ^ d : ℂ))⁻¹ * f (gridPoint L (-n))
  have hc_sum : Summable (fun n ↦ ‖c n‖) :=
    (((Equiv.neg (Fin d → ℤ)).summable_iff.mpr hsum).mul_left ‖(((L : ℝ) ^ d : ℂ))⁻¹‖).congr
      fun n ↦ by dsimp only [c, Function.comp_apply]; rw [Equiv.neg_apply, norm_mul]
  have hν_hasSum : HasSum (fun n ↦ c n • UnitAddTorus.mFourier n) ν := by
    have hc_mF : Summable (fun n : Fin d → ℤ ↦ c n • UnitAddTorus.mFourier n) :=
      Summable.of_norm_bounded hc_sum fun n ↦ by rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]
    obtain ⟨g₀, hg₀⟩ := hc_mF
    convert hg₀; ext t; obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe t
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hterm : HasSum (fun ℓ : Fin d → ℤ ↦ (((L : ℝ) ^ d : ℂ))⁻¹ * (f (gridPoint L ℓ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (⟪intVec ℓ, (L : ℝ) • WithLp.toLp 2 u⟫_ℝ : ℂ) / (L : ℝ))))
        ((((L : ℝ) ^ d : ℂ))⁻¹ * sampleSeries L f ((L : ℝ) • WithLp.toLp 2 u)) :=
      (summable_sampleSeries_term hsum _).hasSum.mul_left _
    have h2 : HasSum (fun n ↦ c n • UnitAddTorus.mFourier n (fun i ↦ (u i : UnitAddCircle)))
        (ν (fun i ↦ (u i : UnitAddCircle))) := by
      change HasSum _ (ν_fun (fun i ↦ (u i : UnitAddCircle))); rw [hν_eq u]
      refine ((Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr hterm).congr_fun fun n ↦ ?_
      dsimp only [c, S_per, Function.comp_apply]; rw [Equiv.neg_apply]
      rw [← toTorus_def (WithLp.toLp 2 u), mFourier_toTorus, smul_eq_mul, mul_assoc]
      congr 2; rw [real_inner_smul_right, intVec_neg, inner_neg_left]; push_cast; field_simp [hLne]
    exact h2.unique ((ContinuousMap.evalCLM ℂ (fun i ↦ (u i : UnitAddCircle))).hasSum hg₀)
  let ν_lp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := ContinuousMap.toLp 2 volume ℂ ν
  have hν_coeff : ∀ n : Fin d → ℤ, UnitAddTorus.mFourierCoeff ν_lp n = c n := fun n ↦ by
    have hae_ν : (fun t : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-n) t • ν_lp t) =ᵐ[volume]
        fun t ↦ UnitAddTorus.mFourier (-n) t • ν t :=
      (ν.coeFn_toLp (p := 2) (𝕜 := ℂ) (μ := volume)).mono fun t ht ↦ by
        dsimp only [ν_lp]; rw [ht]
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, integral_congr_ae hae_ν]
    have hser : ∀ t : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-n) t • ν t =
        ∑' k : Fin d → ℤ, c k * (UnitAddTorus.mFourier (-n) t * UnitAddTorus.mFourier k t) :=
      fun t ↦ by
        have hts : ν t = ∑' k, c k • UnitAddTorus.mFourier k t :=
          ((ContinuousMap.evalCLM ℂ t).hasSum hν_hasSum).tsum_eq.symm
        have hsm : Summable (fun k ↦ c k • UnitAddTorus.mFourier k t) :=
          ((ContinuousMap.evalCLM ℂ t).hasSum hν_hasSum).summable
        rw [hts, smul_eq_mul, ← hsm.tsum_mul_left]; congr 1 with k
        simp only [smul_eq_mul]; ring
    simp_rw [hser]
    have hF_int : ∀ k : Fin d → ℤ, Integrable (fun t : UnitAddTorus (Fin d) ↦
        c k * (UnitAddTorus.mFourier (-n) t * UnitAddTorus.mFourier k t)) volume := fun k ↦
      ((UnitAddTorus.mFourier (-n)).continuous.mul
        (UnitAddTorus.mFourier k).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.const_mul _
    have hF_sum : Summable (fun k : Fin d → ℤ ↦ ∫ t : UnitAddTorus (Fin d),
        ‖c k * (UnitAddTorus.mFourier (-n) t * UnitAddTorus.mFourier k t)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
        (integral_mono (hF_int k).norm (integrable_const ‖c k‖) fun t ↦ by
          have h1 : ‖UnitAddTorus.mFourier (-n) t‖ ≤ 1 :=
            (UnitAddTorus.mFourier (-n)).norm_coe_le_norm t |>.trans_eq UnitAddTorus.mFourier_norm
          have h2 : ‖UnitAddTorus.mFourier k t‖ ≤ 1 :=
            (UnitAddTorus.mFourier k).norm_coe_le_norm t |>.trans_eq UnitAddTorus.mFourier_norm
          rw [norm_mul, norm_mul, norm_mul]
          exact mul_le_of_le_one_right (by positivity)
            ((mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))).trans_eq
          (by simp)) hc_sum
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, tsum_eq_single n]
    · simp_rw [integral_const_mul, ← UnitAddTorus.mFourier_add, neg_add_cancel,
        UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, integral_const, probReal_univ,
        one_smul, mul_one]
    · intro k hk; rw [integral_const_mul]
      rw [show (fun t : UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-n) t * UnitAddTorus.mFourier k t) =
        fun t ↦ UnitAddTorus.mFourier (k - n) t from funext fun t ↦ by
          rw [← UnitAddTorus.mFourier_add, sub_eq_neg_add],
        TauCeti.UnitAddTorus.integral_mFourier]
      split_ifs with h0
      · exact absurd h0 (sub_ne_zero.mpr hk)
      · exact mul_zero _
  have hΔ_zero : G_lp - ν_lp = 0 := by
    have hcoeff0 : ∀ n : Fin d → ℤ, UnitAddTorus.mFourierCoeff (G_lp - ν_lp) n = 0 := fun n ↦ by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have hae : (fun t : UnitAddTorus (Fin d) ↦
          UnitAddTorus.mFourier (-n) t • (G_lp - ν_lp) t) =ᵐ[volume]
          fun t ↦ UnitAddTorus.mFourier (-n) t • G_lp t - UnitAddTorus.mFourier (-n) t • ν_lp t :=
        (Lp.coeFn_sub G_lp ν_lp).mono fun t ht ↦ by dsimp only; rw [ht, Pi.sub_apply, smul_sub]
      rw [integral_congr_ae hae, integral_sub]
      · rw [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          mFourierCoeff_fourier_torus hL hfL n, hν_coeff n, sub_self]
      · exact (L2.integrable_inner (ContinuousMap.toLp 2 volume ℂ (UnitAddTorus.mFourier n))
          G_lp).congr ((ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
            (UnitAddTorus.mFourier n)).mono fun t ht ↦ by
          dsimp only; rw [ht, RCLike.inner_apply, mul_comm, UnitAddTorus.mFourier_neg, smul_eq_mul])
      · exact (L2.integrable_inner (ContinuousMap.toLp 2 volume ℂ (UnitAddTorus.mFourier n))
          ν_lp).congr ((ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
            (UnitAddTorus.mFourier n)).mono fun t ht ↦ by
          dsimp only; rw [ht, RCLike.inner_apply, mul_comm, UnitAddTorus.mFourier_neg, smul_eq_mul])
    have hparseval := hasSum_sq_mFourierCoeff_vol (G_lp - ν_lp)
    simp_rw [hcoeff0, norm_zero, zero_pow two_ne_zero] at hparseval
    have hnorm0 : ‖G_lp - ν_lp‖ ^ 2 = 0 := by
      rw [lp_norm_sq_eq_integral_norm_sq]; exact hparseval.unique hasSum_zero
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hAe_torus : (fun t : UnitAddTorus (Fin d) ↦ (⇑Ff) (torusScaleMap L t)) =ᵐ[volume]
      fun t ↦ (((L : ℝ) ^ d : ℂ))⁻¹ * sampleSeries L f (torusScaleMap L t) := by
    have hG_eq_ν : (G_lp : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] ν :=
      (sub_eq_zero.mp hΔ_zero) ▸ (ν.coeFn_toLp (p := 2) (𝕜 := ℂ) (μ := volume))
    filter_upwards [hT_mem.coeFn_toLp, hG_eq_ν] with t ht1 ht2
    rw [ht1.symm.trans ht2]
    let a : Fin d → ℝ := fun _ ↦ -(1 / 2 : ℝ)
    let y := UnitAddTorus.measurableEquivPiIoc a t
    have ht_repr : t = fun i ↦ (y.1 i : UnitAddCircle) :=
      ((UnitAddTorus.measurableEquivPiIoc a).symm_apply_apply t).symm
    change ν_fun t = _; rw [ht_repr, hν_eq y.1]; dsimp only [S_per]
    rw [torusScaleMap_coe_of_mem_Ioc L fun i ↦ by
      have hy := y.2 i; dsimp only [a] at hy; exact ⟨hy.1, by linarith [hy.2]⟩]
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | (⇑Ff) v ≠ (((L : ℝ) ^ d : ℂ))⁻¹ * sampleSeries L f v}
  have hB_meas : MeasurableSet B := ((Lp.stronglyMeasurable Ff).measurableSet_eq_fun
    (continuous_const.mul (continuous_sampleSeries hsum)).stronglyMeasurable).compl
  have hlin := lintegral_torus_comp_torusScaleMap hL (B.indicator (fun _ ↦ 1))
    (measurable_one.indicator hB_meas)
  have hzero_lhs : (∫⁻ t : UnitAddTorus (Fin d), B.indicator (fun _ ↦ 1) (torusScaleMap L t)) = 0 :=
    lintegral_eq_zero_of_ae_eq_zero (hAe_torus.mono fun t ht ↦ by
      dsimp only; rw [Pi.zero_apply, Set.indicator_of_notMem (by simpa [B] using ht)])
  rw [hzero_lhs, eq_comm, mul_eq_zero] at hlin
  have hLpos : (0 : ℝ) < ((L : ℝ) ^ d)⁻¹ := inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hL) d)
  rcases hlin with hne | hlin_rhs
  · exact absurd hne (ENNReal.ofReal_pos.mpr hLpos).ne'
  · have hmeas0 : volume (closedCube d ((L : ℝ) / 2) ∩ B) = 0 := by
      simpa [lintegral_indicator hB_meas, Measure.restrict_restrict hB_meas, Set.inter_comm]
        using hlin_rhs
    rw [ae_iff]; exact measure_mono_null (fun v hv ↦ by
      simp only [Set.mem_ofPred_eq, not_imp] at hv; exact ⟨hv.1, hv.2⟩) hmeas0

/-- Exact pointwise spectral identity on $[-L/2, L/2]^d$: $\hat{f}(\boldsymbol{v}) =
L^{-d} \hat{\nu}(\boldsymbol{v})$ for every $\boldsymbol{v} \in [-L/2, L/2]^d$. -/
theorem fourier_eq_inv_pow_mul_sampleSeries {d M L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hf₁ : Integrable f volume) (hL : 0 < L) (hML : M ≤ L)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ closedCube d ((L : ℝ) / 2)) :
    𝓕 f v = (((L : ℝ) ^ d : ℂ))⁻¹ * sampleSeries L f v := by
  have hsum := summable_norm_samples_of_integrable hf hf₁ hL
  have hcont₁ : Continuous (𝓕 f) := hf₁.continuous_fourier
  have hcont₂ : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
      (((L : ℝ) ^ d : ℂ))⁻¹ * sampleSeries L f w) :=
    continuous_const.mul (continuous_sampleSeries hsum)
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {w | ∀ i : Fin d, w i ∈ Set.Ioo (-(L : ℝ) / 2) ((L : ℝ) / 2)}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin d, (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) ⁻¹'
        Set.Ioo (-(L : ℝ) / 2) ((L : ℝ) / 2) from by ext w; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  have hAeU : (𝓕 f) =ᵐ[volume.restrict U]
      fun w ↦ (((L : ℝ) ^ d : ℂ))⁻¹ * sampleSeries L f w := by
    change ∀ᵐ w ∂volume.restrict U, 𝓕 f w = (((L : ℝ) ^ d : ℂ))⁻¹ * sampleSeries L f w
    rw [ae_restrict_iff' hU_open.measurableSet]
    filter_upwards [hf.coeFn_fourier_toLp_ae_eq hf₁,
      fourier_toLp_ae_eq_sampleSeries hf hsum hL hML] with w hw1 hw2 hwU
    exact hw1.symm.trans (hw2 (mem_closedCube_iff.mpr fun i ↦
      ⟨by simpa [neg_div] using (hwU i).1.le, (hwU i).2.le⟩))
  have hEqOnU := Measure.eqOn_open_of_ae_eq hAeU hU_open hcont₁.continuousOn hcont₂.continuousOn
  have hcl : closedCube d ((L : ℝ) / 2) ⊆ closure U := by
    have hL2 : -(L : ℝ) / 2 < (L : ℝ) / 2 := by
      have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL; linarith
    have heq_U : U = (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-(L : ℝ) / 2) ((L : ℝ) / 2)) := by
      ext w; simp [U, PiLp.homeomorph]
    have heq_C : closedCube d ((L : ℝ) / 2) = (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-(L : ℝ) / 2) ((L : ℝ) / 2)) := by
      ext w; simp only [mem_closedCube_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
        forall_true_left, Set.mem_Icc, neg_div]; rfl
    rw [heq_U, heq_C, ← (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).preimage_closure, closure_pi_set]
    intro w hw i hi; simpa [closure_Ioo hL2.ne] using hw i hi
  exact hEqOnU.closure hcont₁ hcont₂ (hcl hv)

theorem integrable_regShannonApprox {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (_ : 0 < L) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsum : Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖)) :
    Integrable (regShannonApprox L φ f) volume := by
  have hcont : Continuous (regShannonApprox L φ f) := by
    rw [show regShannonApprox L φ f = fun x ↦
        ∑' ℓ : Fin d → ℤ, f (gridPoint L ℓ) * regSincComplex L φ (x - gridPoint L ℓ) from
      funext fun x ↦ by
        simp_rw [regSincComplex_apply]; exact regShannonApprox_eq_tsum_regSinc L φ f x]
    refine continuous_tsum (fun ℓ ↦ ?_) hsum fun ℓ x ↦ ?_
    · simp_rw [regSincComplex_apply]
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_regSinc (d := d) hφ).comp (continuous_id.sub continuous_const)))
    · rw [norm_mul, regSincComplex_apply, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_regSinc_le_one hφ _)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hterm_int : ∀ ℓ : Fin d → ℤ,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        f (gridPoint L ℓ) * regSincComplex L φ (x - gridPoint L ℓ)) volume := fun ℓ ↦
    ((integrable_regSincComplex (d := d) hφ).comp_sub_right (gridPoint L ℓ)).const_mul _
  have hsum_norm : Summable (fun ℓ : Fin d → ℤ ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        ‖f (gridPoint L ℓ) * regSincComplex L φ (x - gridPoint L ℓ)‖) :=
    (hsum.mul_right (∫ y : EuclideanSpace ℝ (Fin d), ‖regSincComplex L φ y‖)).congr fun ℓ ↦ by
      simp_rw [norm_mul]
      rw [integral_const_mul, integral_sub_right_eq_self (fun y ↦ ‖regSincComplex L φ y‖)]
  have htsum_lt : (∑' ℓ : Fin d → ℤ,
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖f (gridPoint L ℓ) * regSincComplex L φ (x - gridPoint L ℓ)‖ₑ) < ⊤ := by
    simp_rw [fun ℓ ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hterm_int ℓ)).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun ℓ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt ?_ htsum_lt
  calc (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖regShannonApprox L φ f x‖ₑ)
      ≤ ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ∑' ℓ : Fin d → ℤ, ‖f (gridPoint L ℓ) * regSincComplex L φ (x - gridPoint L ℓ)‖ₑ :=
        lintegral_mono fun x ↦ by
          rw [regShannonApprox_eq_tsum_regSinc]; simp_rw [← regSincComplex_apply]
          exact eNorm_tsum_le_tsum_eNorm
    _ = ∑' ℓ : Fin d → ℤ,
          ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖f (gridPoint L ℓ) * regSincComplex L φ (x - gridPoint L ℓ)‖ₑ :=
        lintegral_tsum fun ℓ ↦ (hterm_int ℓ).aestronglyMeasurable.eNorm

/-- **Fubini–Tonelli Fourier factorization of $R_{\varphi,m} f$**:
$\widehat{R_{\varphi,m} f}(\boldsymbol{v}) = \hat{\nu}(\boldsymbol{v}) \cdot
\hat{\psi}(\boldsymbol{v})$. -/
theorem fourier_regShannonApprox_eq {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (_ : 0 < L) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsum : Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖))
    (v : EuclideanSpace ℝ (Fin d)) :
    𝓕 (regShannonApprox L φ f) v = sampleSeries L f v * regSincFourier L φ v := by
  let F_term : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ := fun ℓ x ↦
    𝐞 (-⟪x, v⟫_ℝ) • (f (gridPoint L ℓ) * regSincComplex L φ (x - gridPoint L ℓ))
  have hψ_int : Integrable (regSincComplex (d := d) L φ) volume := integrable_regSincComplex hφ
  have hF_int : ∀ ℓ : Fin d → ℤ, Integrable (F_term ℓ) volume := fun ℓ ↦
    (Real.fourierIntegral_convergent_iff v).mpr
      ((hψ_int.comp_sub_right (gridPoint L ℓ)).const_mul (f (gridPoint L ℓ)))
  have hF_sum : Summable (fun ℓ : Fin d → ℤ ↦ ∫ x : EuclideanSpace ℝ (Fin d), ‖F_term ℓ x‖) :=
    (hsum.mul_right (∫ y : EuclideanSpace ℝ (Fin d), ‖regSincComplex L φ y‖)).congr fun ℓ ↦ by
      simp_rw [show ∀ x : EuclideanSpace ℝ (Fin d),
        ‖F_term ℓ x‖ = ‖f (gridPoint L ℓ)‖ * ‖regSincComplex L φ (x - gridPoint L ℓ)‖ from
        fun x ↦ by simp [F_term, Circle.norm_smul]]
      rw [integral_const_mul, integral_sub_right_eq_self (fun y ↦ ‖regSincComplex L φ y‖)]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      𝐞 (-⟪x, v⟫_ℝ) • regShannonApprox L φ f x = ∑' ℓ : Fin d → ℤ, F_term ℓ x := fun x ↦ by
    rw [regShannonApprox_eq_tsum_regSinc]; simp_rw [← regSincComplex_apply]
    have hs : Summable (fun ℓ : Fin d → ℤ ↦
        f (gridPoint L ℓ) * regSincComplex L φ (x - gridPoint L ℓ)) :=
      Summable.of_norm_bounded (g := fun ℓ ↦ ‖f (gridPoint L ℓ)‖) hsum fun ℓ ↦ by
        rw [norm_mul, regSincComplex_apply, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) (abs_regSinc_le_one hφ _)
    rw [Circle.smul_def, smul_eq_mul, ← hs.tsum_mul_left]
    exact tsum_congr fun ℓ ↦ by dsimp only [F_term]; rw [Circle.smul_def, smul_eq_mul]
  rw [Real.fourier_eq]; simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm_eq : ∀ ℓ : Fin d → ℤ,
      (∫ x : EuclideanSpace ℝ (Fin d), F_term ℓ x) =
        (f (gridPoint L ℓ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ))) *
          regSincFourier L φ v := fun ℓ ↦ by
    rw [show (∫ x : EuclideanSpace ℝ (Fin d), F_term ℓ x) =
        ∫ y : EuclideanSpace ℝ (Fin d), F_term ℓ (y + gridPoint L ℓ) from by
      simpa using (integral_add_right_eq_self (F_term ℓ) (gridPoint L ℓ)).symm]
    have hker : ∀ y : EuclideanSpace ℝ (Fin d),
        F_term ℓ (y + gridPoint L ℓ) =
          (f (gridPoint L ℓ) *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ))) *
            (𝐞 (-⟪y, v⟫_ℝ) • regSincComplex L φ y) := fun y ↦ by
      dsimp only [F_term]
      simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, add_sub_cancel_right,
        inner_add_left, gridPoint_def, real_inner_smul_left]
      rw [← mul_assoc (Complex.exp _) (f _), mul_comm (Complex.exp _) (f _), mul_assoc (f _),
        mul_assoc (f _), ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
      congr 2; congr 1; push_cast; ring
    simp_rw [hker]; rw [integral_const_mul, ← Real.fourier_eq, ← regSincFourier_def]
  simp_rw [hterm_eq]; rw [tsum_mul_right, ← sampleSeries_def]

end Papers.arxiv_2502_07155
