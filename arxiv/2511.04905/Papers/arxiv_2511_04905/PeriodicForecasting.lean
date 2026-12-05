module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04905.ClassicalForecasting

/-!
# Finite-Horizon, Single-Coordinate, and Periodic Scalar Forecasting

Formalizes the finite-horizon and periodic-increment consequences of Theorem 3.1 from Sections 3.1
and 3.3 of Luz and Moklyachuk (`arXiv:2511.04905`, lines 954--1208 and 1543--1668): Corollary 3.2
(two-part spectral characteristic decomposition), Theorem 3.2 (`thm_classicalForecast_fin`),
Corollary 3.3 (`cor_classicalForecast_singleCoord`), Gladyshev scalar-to-vector functional
identities, Theorem 3.4 (`thm_periodicForecast_inf`), Theorem 3.5 (`thm_periodicForecast_fin`), and
Corollary 3.4 (`cor_periodicForecast_single`).

## Source correspondence & errata

Corresponds to `ArXiv-Luz-Mokl-Extrapol.tex` (`arXiv:2511.04905`):
Sec. 3.1 (L954--1208) and Sec. 3.3 (L1543--1668). Source discrepancies: none.
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Corollary 3.2, Theorem 3.2, and Corollary 3.3 -/

section CorollariesAndFiniteHorizon
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r T : ℕ}

/-- First component $\vec{h}_{\overline{\mu}}^1(\lambda)$ (`poh A1_e_st.n_d`, L958--966)
corresponding to the optimal estimate $\widehat{B}\vec{\zeta}$. -/
noncomputable def optSpectralCharPart1 (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (a c₁ : ℕ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
    (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) •
      ((combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c₁ lam)
/-- Definitional unfolding of `optSpectralCharPart1`. -/
lemma optSpectralCharPart1_def (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (a c₁ : ℕ → Fin T → ℂ) (lam : ℝ) :
    optSpectralCharPart1 d s μ f g a c₁ lam =
      gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
        (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) •
          ((combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c₁ lam) := by rfl

/-- Second component $\vec{h}_{\overline{\mu}}^2(\lambda)$ (`poh A2_e_st.n_d`, L969--981)
corresponding to the optimal estimate $\widehat{A}\vec{\eta}$. -/
noncomputable def optSpectralCharPart2 (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (a c₂ : ℕ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) •
    ((g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ *ᵥ
        fourierSeriesVec (gmFilteredCoeff d s μ a) lam -
      (combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c₂ lam)
/-- Definitional unfolding of `optSpectralCharPart2`. -/
lemma optSpectralCharPart2_def (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (a c₂ : ℕ → Fin T → ℂ) (lam : ℝ) :
    optSpectralCharPart2 d s μ f g a c₂ lam =
      (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) •
        ((g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ *ᵥ
            fourierSeriesVec (gmFilteredCoeff d s μ a) lam -
          (combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c₂ lam) := by rfl

/-- **Corollary 3.2 (L954--984)**: decomposition $\vec{h}_{\overline{\mu}}(\lambda) =
\vec{h}_{\overline{\mu}}^1(\lambda) - \vec{h}_{\overline{\mu}}^2(\lambda)$ for
$\mathbf{c} = \mathbf{c}_1 - \mathbf{c}_2$. -/
theorem optSpectralChar_eq_sub (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (a : ℕ → Fin T → ℂ) {c₁ c₂ : ℕ → Fin T → ℂ} (hc₁ : Summable fun k : ℕ ↦ ‖c₁ k‖)
    (hc₂ : Summable fun k : ℕ ↦ ‖c₂ k‖) (lam : ℝ) :
    optSpectralChar d s μ f g a (c₁ - c₂) lam =
      optSpectralCharPart1 d s μ f g a c₁ lam - optSpectralCharPart2 d s μ f g a c₂ lam := by
  have hsub : fourierSeriesVec (c₁ - c₂) lam =
      fourierSeriesVec c₁ lam - fourierSeriesVec c₂ lam := by
    ext q; simp only [fourierSeriesVec_apply, Pi.sub_apply, sub_mul]
    exact ((summable_norm_coord_of_summable_norm hc₁ q).of_norm_bounded fun k ↦ by
      rw [norm_mul, norm_exp_I_nat, mul_one]).tsum_sub
      ((summable_norm_coord_of_summable_norm hc₂ q).of_norm_bounded fun k ↦ by
        rw [norm_mul, norm_exp_I_nat, mul_one])
  rw [optSpectralChar_def, optSpectralCharPart1_def, optSpectralCharPart2_def, hsub,
    Matrix.mulVec_sub, smul_add, smul_sub, smul_sub]; abel

/-- `gmCoeffTransformFin` vanishes for $k > N$. -/
theorem gmCoeffTransformFin_eq_zero_of_gt (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    {k : ℕ} (hk : N < k) : gmCoeffTransformFin d s μ N a k = 0 := by
  ext p; rw [gmCoeffTransformFin_def, show N + 1 - k = 0 by omega]; simp

/-- `gmFilteredCoeffFin` vanishes for $m > N + n(\gamma)$ (L1024--1026). -/
theorem gmFilteredCoeffFin_eq_zero_of_gt (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    {m : ℕ} (hm : N + gmLagDegree d s μ < m) : gmFilteredCoeffFin d s μ N a m = 0 := by
  ext p; rw [gmFilteredCoeffFin_def, Finset.Icc_eq_empty (by omega)]; simp

/-- Finite Fourier polynomial $\vec{A}_N(e^{i\lambda})$ of `truncCoeff N a`. -/
theorem fourierSeriesVec_truncCoeff (N : ℕ) (a : ℕ → Fin T → ℂ) (lam : ℝ) :
    fourierSeriesVec (truncCoeff N a) lam =
      ∑ k ∈ Finset.range (N + 1), Complex.exp (Complex.I * (k : ℂ) * (lam : ℂ)) • a k := by
  ext p; rw [fourierSeriesVec_apply, Finset.sum_apply, tsum_eq_sum (s := Finset.range (N + 1))]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [show k ≤ N by omega, mul_comm]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk; simp [show ¬ k ≤ N by omega]

/-- Finite Fourier polynomial $\vec{B}_{\overline{\mu}, N}(e^{i\lambda})$ (L1019). -/
theorem fourierSeriesVec_gmCoeffTransform_truncCoeff (d s μ : Fin r → ℕ) (N : ℕ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) :
    fourierSeriesVec (gmCoeffTransform d s μ (truncCoeff N a)) lam =
      ∑ k ∈ Finset.range (N + 1),
        Complex.exp (Complex.I * (k : ℂ) * (lam : ℂ)) • gmCoeffTransformFin d s μ N a k := by
  ext p; rw [fourierSeriesVec_apply, Finset.sum_apply, tsum_eq_sum (s := Finset.range (N + 1))]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      simp [gmCoeffTransform_truncCoeff, mul_comm]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    rw [gmCoeffTransform_truncCoeff, gmCoeffTransformFin_def, show N + 1 - k = 0 by omega]; simp

/-- Finite Fourier polynomial $\vec{A}_{\overline{\mu}, N}(e^{i\lambda})$ with exact support
$0 \le m \le N + n(\gamma)$ (L1024--1026). -/
theorem fourierSeriesVec_gmFilteredCoeff_truncCoeff (d s μ : Fin r → ℕ) (N : ℕ)
    (a : ℕ → Fin T → ℂ) (lam : ℝ) :
    fourierSeriesVec (gmFilteredCoeff d s μ (truncCoeff N a)) lam =
      ∑ m ∈ Finset.range (N + gmLagDegree d s μ + 1),
        Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) • gmFilteredCoeffFin d s μ N a m := by
  ext p; rw [fourierSeriesVec_apply, Finset.sum_apply,
    tsum_eq_sum (s := Finset.range (N + gmLagDegree d s μ + 1))]
  · exact Finset.sum_congr rfl fun m _ ↦ by simp [gmFilteredCoeff_truncCoeff, mul_comm]
  · intro m hm; rw [Finset.mem_range, not_lt] at hm
    rw [gmFilteredCoeff_truncCoeff, gmFilteredCoeffFin_eq_zero_of_gt d s μ N a (by omega)]; simp

/-- **Theorem 3.2 (`thm2AN`, L1091--1107)**: finite-horizon optimal forecast of $A_N\vec{\xi}$,
obtaining orthogonality, uniqueness of $\mathbf{c}$, and the finite-$N$ operator MSE formula
(`pohybka33`, L1082--1083). -/
theorem thm_classicalForecast_fin {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef)
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    (N : ℕ) {a c : ℕ → Fin T → ℂ} (hc : Summable fun k : ℕ ↦ ‖c k‖)
    (hsol : ∀ j : ℕ, gmCoeffTransformFin d s μ N a j -
        ∑ m ∈ Finset.range (N + gmLagDegree d s μ + 1),
          fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ gmFilteredCoeffFin d s μ N a m =
      ∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k) :
    (∀ (k : ℤ), k ≤ -1 → ∀ l : Fin T,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (((combinedSpectralDensity d s f g lam)ᵀ *ᵥ
            (gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ (truncCoeff N a)) lam -
              optSpectralChar d s μ f g (truncCoeff N a) c lam) -
          star (gmBeta d s lam) • ((g lam)ᵀ *ᵥ fourierSeriesVec (truncCoeff N a) lam)) l) *
          (star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) / star (gmBeta d s lam)) *
          Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) = 0) ∧
    (∀ c' : ℕ → Fin T → ℂ, Summable (fun k ↦ ‖c' k‖) →
      IsSpectralOperatorSolution d s μ f g (truncCoeff N a) c' → c' = c) ∧
    spectralMSE d s μ f g (truncCoeff N a) (optSpectralChar d s μ f g (truncCoeff N a) c) =
      (∑' j : ℕ, (gmCoeffTransformFin d s μ N a j -
          ∑ m ∈ Finset.range (N + gmLagDegree d s μ + 1),
            fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ gmFilteredCoeffFin d s μ N a m) ⬝ᵥ
          star (c j) +
        ∑ j ∈ Finset.range (N + 1),
          (∑ k ∈ Finset.range (N + 1), fourierQ d s f g j k *ᵥ a k) ⬝ᵥ star (a j)).re := by
  have ha_adm : IsAdmissibleForecastCoeff (truncCoeff N a) :=
    isAdmissibleForecastCoeff_of_finite_support N fun k hk ↦ by
      ext p; simp [show ¬ k ≤ N by omega]
  have hT_fin : ∀ j : ℕ, ∑' m : ℕ, fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ
      gmFilteredCoeff d s μ (truncCoeff N a) m =
      ∑ m ∈ Finset.range (N + gmLagDegree d s μ + 1),
        fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ gmFilteredCoeffFin d s μ N a m := fun j ↦ by
    rw [tsum_eq_sum (s := Finset.range (N + gmLagDegree d s μ + 1))]
    · exact Finset.sum_congr rfl fun m _ ↦ by
        congr 1; ext p; exact gmFilteredCoeff_truncCoeff d s μ N a m p
    · intro m hm; rw [Finset.mem_range, not_lt] at hm
      rw [show gmFilteredCoeff d s μ (truncCoeff N a) m = 0 by
        ext p; rw [gmFilteredCoeff_truncCoeff,
          gmFilteredCoeffFin_eq_zero_of_gt d s μ N a (by omega)], Matrix.mulVec_zero]
  have hsol' : IsSpectralOperatorSolution d s μ f g (truncCoeff N a) c :=
    isSpectralOperatorSolution_iff.mpr fun j ↦ by
      rw [hT_fin j, show gmCoeffTransform d s μ (truncCoeff N a) j = gmCoeffTransformFin d s μ N a j
        by ext p; exact gmCoeffTransform_truncCoeff d s μ N a j p]; exact hsol j
  obtain ⟨horth, huniq, hmse⟩ := thm_classicalForecast_inf hpos hμ hf_psd hg_psd hf_int hg_int hmin
    ha_adm hc hsol'
  refine ⟨horth, huniq, ?_⟩
  rw [hmse]; congr 1; congr 1
  · exact tsum_congr fun j ↦ by
      rw [hT_fin j, show gmCoeffTransform d s μ (truncCoeff N a) j = gmCoeffTransformFin d s μ N a j
        by ext p; exact gmCoeffTransform_truncCoeff d s μ N a j p]
  · rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [show truncCoeff N a j = a j by ext p; simp [show j ≤ N by omega]]
      congr 1; rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk
          rw [show truncCoeff N a k = a k by ext p; simp [show k ≤ N by omega]]
      · intro k hk; rw [Finset.mem_range, not_lt] at hk
        rw [show truncCoeff N a k = 0 by ext p; simp [show ¬ k ≤ N by omega], Matrix.mulVec_zero]
    · intro j hj; rw [Finset.mem_range, not_lt] at hj
      rw [show truncCoeff N a j = 0 by ext p; simp [show ¬ j ≤ N by omega], star_zero,
        dotProduct_zero]

/-- Single-coordinate forecasting coefficient sequence $a_{N,p}(k) = \mathbf{1}_{k=N}\vec{\delta}_p$
for Corollary 3.3 (`nas xi_e_d`). -/
def singleCoordCoeff (N : ℕ) (p : Fin T) (k : ℕ) (q : Fin T) : ℂ :=
  if k = N ∧ q = p then 1 else 0
/-- Definitional unfolding of `singleCoordCoeff`. -/
lemma singleCoordCoeff_def (N : ℕ) (p : Fin T) :
    singleCoordCoeff N p = fun k q ↦ if k = N ∧ q = p then 1 else 0 := by rfl
/-- Pointwise evaluation of `singleCoordCoeff`. -/
@[simp] lemma singleCoordCoeff_apply (N : ℕ) (p : Fin T) (k : ℕ) (q : Fin T) :
    singleCoordCoeff N p k q = if k = N ∧ q = p then 1 else 0 := by rfl

/-- `singleCoordCoeff N p` is invariant under `truncCoeff N`. -/
@[simp] theorem truncCoeff_singleCoordCoeff (N : ℕ) (p : Fin T) :
    truncCoeff N (singleCoordCoeff N p) = singleCoordCoeff N p := by
  ext k q; by_cases hk : k = N
  · subst hk; simp
  · simp [hk]

/-- `forecastFunctionalFin N (singleCoordCoeff N p) ξ = ξ N p` (L1114). -/
theorem forecastFunctionalFin_singleCoordCoeff (N : ℕ) (p : Fin T) (ξ : ℤ → Fin T → H) :
    forecastFunctionalFin N (singleCoordCoeff N p) ξ = ξ (N : ℤ) p := by
  rw [forecastFunctionalFin_def, Finset.sum_eq_single N (fun k _ hk ↦ by simp [hk])
    (by simp [Finset.mem_range]), Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq])
    (by simp)]
  simp

/-- `gmCoeffTransformFin` on `singleCoordCoeff N p` equals $\mathbf{d}_{\overline{\mu}, N, p}$
(L1145). -/
theorem gmCoeffTransformFin_singleCoordCoeff (d s μ : Fin r → ℕ) (N : ℕ) (p : Fin T) (k : ℕ)
    (q : Fin T) :
    gmCoeffTransformFin d s μ N (singleCoordCoeff N p) k q =
      if k ≤ N ∧ q = p then (gmInvCoeff d s μ (N - k) : ℂ) else 0 := by
  rw [gmCoeffTransformFin_def]
  by_cases hk : k ≤ N
  · rw [Finset.sum_eq_single (N - k) (fun j _ hj ↦ by simp [show k + j ≠ N by omega])
      (by intro h; exfalso; exact h (Finset.mem_range.mpr (by omega)))]
    by_cases hq : q = p <;> simp [hk, hq, Nat.add_sub_of_le hk]
  · simp [show N + 1 - k = 0 by omega, hk]

/-- `gmFilteredCoeffFin` on `singleCoordCoeff N p` equals $\vec{\mathbf{a}}_{\overline{\mu}, N, p}$
supported on $N \le m \le N + n(\gamma)$ (L1147--1149). -/
theorem gmFilteredCoeffFin_singleCoordCoeff (d s μ : Fin r → ℕ) (N : ℕ) (p : Fin T) (m : ℕ)
    (q : Fin T) :
    gmFilteredCoeffFin d s μ N (singleCoordCoeff N p) m q =
      if N ≤ m ∧ m ≤ N + gmLagDegree d s μ ∧ q = p then (gmCoeff d s μ (m - N) : ℂ) else 0 := by
  rw [gmFilteredCoeffFin_def]
  by_cases hm : N ≤ m ∧ m ≤ N + gmLagDegree d s μ
  · rw [Finset.sum_eq_single N (fun l _ hl ↦ by simp [hl])
      (by intro h; exfalso; exact h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))]
    by_cases hq : q = p <;> simp [hm.1, hm.2, hq]
  · refine (Finset.sum_eq_zero fun l hl ↦ ?_).trans ?_
    · rw [Finset.mem_Icc] at hl; simp [show l ≠ N by omega]
    · symm; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hm

/-- Fourier series of `singleCoordCoeff N p` equals $e^{i N \lambda} \vec{\delta}_p$. -/
theorem fourierSeriesVec_singleCoordCoeff (N : ℕ) (p : Fin T) (lam : ℝ) :
    fourierSeriesVec (singleCoordCoeff N p) lam =
      Complex.exp (Complex.I * (N : ℂ) * (lam : ℂ)) • Pi.single p 1 := by
  ext q; rw [fourierSeriesVec_apply, tsum_eq_single N (fun k hk ↦ by simp [hk])]
  by_cases hq : q = p <;> simp [hq]

/-- **Corollary 3.3 (`nas xi_e_d`, L1118--1203)**: optimal linear forecast of the single unobserved
coordinate $\xi_p(N)$ ($N \ge 0$, $p \in \mathrm{Fin}\,T$), giving the simplified spectral
characteristic (`sph_est_xi_N`) and MSE formula (`poh xi_p_e_st.n_d`) with $Q_{0,0}$. -/
theorem cor_classicalForecast_singleCoord {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef)
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    (N : ℕ) (p : Fin T) {c : ℕ → Fin T → ℂ} (hc : Summable fun k : ℕ ↦ ‖c k‖)
    (hsol : ∀ j : ℕ, gmCoeffTransformFin d s μ N (singleCoordCoeff N p) j -
        ∑ m ∈ Finset.Icc N (N + gmLagDegree d s μ),
          fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ
            ((gmCoeff d s μ (m - N) : ℂ) • Pi.single p 1) =
      ∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k) :
    (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      optSpectralChar d s μ f g (singleCoordCoeff N p) c lam =
        gmRatio d s μ lam •
          (∑ k ∈ Finset.range (N + 1),
            ((gmInvCoeff d s μ (N - k) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (lam : ℂ))) •
              Pi.single p 1) -
        star (gmBeta d s lam) • ((g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ *ᵥ
          (Complex.exp (Complex.I * (N : ℂ) * (lam : ℂ)) • Pi.single p 1)) -
        (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) •
          ((combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam)) ∧
    (∀ c' : ℕ → Fin T → ℂ, Summable (fun k ↦ ‖c' k‖) →
      IsSpectralOperatorSolution d s μ f g (singleCoordCoeff N p) c' → c' = c) ∧
    spectralMSE d s μ f g (singleCoordCoeff N p)
        (optSpectralChar d s μ f g (singleCoordCoeff N p) c) =
      (∑' j : ℕ, (gmCoeffTransformFin d s μ N (singleCoordCoeff N p) j -
          ∑ m ∈ Finset.Icc N (N + gmLagDegree d s μ),
            fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ
              ((gmCoeff d s μ (m - N) : ℂ) • Pi.single p 1)) ⬝ᵥ star (c j) +
        fourierQ d s f g 0 0 p p).re := by
  have hT_eq : ∀ j : ℕ, ∑ m ∈ Finset.range (N + gmLagDegree d s μ + 1),
      fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ
        gmFilteredCoeffFin d s μ N (singleCoordCoeff N p) m =
      ∑ m ∈ Finset.Icc N (N + gmLagDegree d s μ),
        fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ
          ((gmCoeff d s μ (m - N) : ℂ) • Pi.single p 1) := fun j ↦ by
    refine (Finset.sum_subset
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
      fun m hm hnot ↦ by
        rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hnot
        rw [show gmFilteredCoeffFin d s μ N (singleCoordCoeff N p) m = 0 by
          ext q; rw [gmFilteredCoeffFin_singleCoordCoeff]
          exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hnot,
          Matrix.mulVec_zero]).symm.trans
      (Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_Icc] at hm; congr 1; ext q
        rw [gmFilteredCoeffFin_singleCoordCoeff]; by_cases hq : q = p <;> simp [hm.1, hm.2, hq])
  have hsol_fin : ∀ j : ℕ, gmCoeffTransformFin d s μ N (singleCoordCoeff N p) j -
      ∑ m ∈ Finset.range (N + gmLagDegree d s μ + 1),
        fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ
          gmFilteredCoeffFin d s μ N (singleCoordCoeff N p) m =
      ∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k := fun j ↦ by
    rw [hT_eq j]; exact hsol j
  have ha1 : Summable fun k : ℕ ↦ ‖singleCoordCoeff N p k‖ :=
    (isAdmissibleForecastCoeff_iff.mp (isAdmissibleForecastCoeff_of_finite_support N fun k hk ↦ by
      ext q; simp [show k ≠ N by omega])).1
  obtain ⟨_, huniq, hmse⟩ := thm_classicalForecast_fin hpos hμ hf_psd hg_psd hf_int hg_int hmin N
    hc hsol_fin
  rw [truncCoeff_singleCoordCoeff] at huniq hmse
  refine ⟨?_, huniq, ?_⟩
  · filter_upwards [gmFreqChar_ne_zero_ae hpos hμ] with lam hχ
    have hχs : star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) ≠ 0 := star_ne_zero.mpr hχ
    rw [optSpectralChar_def, ← truncCoeff_singleCoordCoeff N p,
      fourierSeriesVec_gmCoeffTransform_truncCoeff, truncCoeff_singleCoordCoeff,
      fourierSeriesVec_gmFilteredCoeff d s μ ha1 lam, fourierSeriesVec_singleCoordCoeff,
      Matrix.mulVec_smul, smul_add, smul_smul, div_mul_cancel₀ _ hχs, sub_add_eq_sub_sub]
    congr 2; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; ext q; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      gmCoeffTransformFin_singleCoordCoeff]
    by_cases hq : q = p <;> simp [show k ≤ N by omega, hq, mul_comm]
  · rw [hmse]; congr 1; congr 1
    · exact tsum_congr fun j ↦ by rw [hT_eq j]
    · rw [Finset.sum_eq_single N (fun j _ hj ↦ by
          rw [show singleCoordCoeff N p j = 0 by ext q; simp [hj], star_zero, dotProduct_zero])
        (by simp [Finset.mem_range]),
        Finset.sum_eq_single N (fun k _ hk ↦ by
          rw [show singleCoordCoeff N p k = 0 by ext q; simp [hk], Matrix.mulVec_zero])
        (by simp [Finset.mem_range])]
      have hQ0 : fourierQ d s f g N N = fourierQ d s f g 0 0 := by
        simpa only [fourierQ_def, zero_add] using matrixFourierCoeff_add_right
          (fun lam ↦ (f lam * (combinedSpectralDensity d s f g lam)⁻¹ * g lam)ᵀ) 0 0 N
      rw [hQ0, show singleCoordCoeff N p N = Pi.single p 1 by
        ext q; by_cases hq : q = p <;> simp [hq]]
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]

end CorollariesAndFiniteHorizon

/-! ### Section 2: Periodic Scalar Forecasting (Subsec. 3.3: Thms 3.4--3.5, Cor 3.4) -/

section PeriodicForecasting
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r T : ℕ}

/-- Infinite-horizon scalar forecasting functional $A\vartheta = \sum_{k=0}^\infty a(k)\vartheta(k)$
(L1548). -/
noncomputable def scalarForecastFunctional (a : ℕ → ℂ) (ϑ : ℤ → H) : H :=
  ∑' k : ℕ, a k • ϑ (k : ℤ)
/-- Definitional unfolding of `scalarForecastFunctional`. -/
lemma scalarForecastFunctional_def (a : ℕ → ℂ) (ϑ : ℤ → H) :
    scalarForecastFunctional a ϑ = ∑' k : ℕ, a k • ϑ (k : ℤ) := by rfl

/-- Finite-horizon scalar forecasting functional $A_M\vartheta = \sum_{k=0}^M a(k)\vartheta(k)$
(L1549). -/
def scalarForecastFunctionalFin (M : ℕ) (a : ℕ → ℂ) (ϑ : ℤ → H) : H :=
  ∑ k ∈ Finset.range (M + 1), a k • ϑ (k : ℤ)
/-- Definitional unfolding of `scalarForecastFunctionalFin`. -/
lemma scalarForecastFunctionalFin_def (M : ℕ) (a : ℕ → ℂ) (ϑ : ℤ → H) :
    scalarForecastFunctionalFin M a ϑ = ∑ k ∈ Finset.range (M + 1), a k • ϑ (k : ℤ) := by rfl

/-- Scalar-to-vector functional identity $A\vartheta = A\vec{\xi}$ under Gladyshev vectorization
(L1559--1563). -/
theorem scalarForecastFunctional_eq_gladyshev (hT : 0 < T) {a : ℕ → ℂ} {ϑ : ℤ → H}
    (hsum : Summable fun k : ℕ ↦ a k • ϑ (k : ℤ)) :
    scalarForecastFunctional a ϑ =
      forecastFunctional (gladyshevCoeff T a) (gladyshevVec T ϑ) := by
  let e : ℕ × Fin T ≃ ℕ :=
    { toFun := fun mp ↦ mp.1 * T + mp.2.1
      invFun := fun k ↦ (k / T, ⟨k % T, Nat.mod_lt k hT⟩)
      left_inv := fun ⟨m, ⟨p, hp⟩⟩ ↦ Prod.ext
        (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt hp, add_zero])
        (Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]))
      right_inv := fun k ↦ by dsimp only; exact Nat.div_add_mod' k T }
  have hprod : Summable fun mp : ℕ × Fin T ↦ a (e mp) • ϑ ((e mp : ℕ) : ℤ) :=
    (e.summable_iff (f := fun k : ℕ ↦ a k • ϑ (k : ℤ))).mpr hsum
  rw [scalarForecastFunctional_def, forecastFunctional_def, ← e.tsum_eq,
    hprod.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
  exact tsum_congr fun m ↦ by
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp [e, gladyshevCoeff_apply, gladyshevVec_apply]

/-- Finite-horizon scalar-to-vector functional identity $A_M\vartheta = A_{\lfloor M/T\rfloor}
\vec{\xi}$ (L1602--1614). -/
theorem scalarForecastFunctionalFin_eq_gladyshev (hT : 0 < T) (M : ℕ) (a : ℕ → ℂ) (ϑ : ℤ → H) :
    scalarForecastFunctionalFin M a ϑ =
      forecastFunctionalFin (M / T) (gladyshevCoeffFin T M a) (gladyshevVec T ϑ) := by
  let aM : ℕ → ℂ := fun k ↦ if k ≤ M then a k else 0
  have h1 : scalarForecastFunctionalFin M a ϑ = scalarForecastFunctional aM ϑ := by
    rw [scalarForecastFunctionalFin_def, scalarForecastFunctional_def,
      tsum_eq_sum (s := Finset.range (M + 1))]
    · exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; simp [aM, show k ≤ M by omega]
    · intro k hk; rw [Finset.mem_range, not_lt] at hk; simp [aM, show ¬ k ≤ M by omega]
  have hsum : Summable fun k : ℕ ↦ aM k • ϑ (k : ℤ) :=
    summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [aM, show ¬ k ≤ M by omega]
  have h2 : gladyshevCoeff T aM = truncCoeff (M / T) (gladyshevCoeffFin T M a) := by
    ext m p; by_cases hm : m ≤ M / T
    · simp [aM, hm]
    · have hgt : ¬ m * T + p.1 ≤ M := by
        have h1 : M / T + 1 ≤ m := Nat.lt_of_not_ge hm
        have h2 : M < (M / T + 1) * T := by
          rw [add_mul, one_mul]; linarith [Nat.div_add_mod' M T, Nat.mod_lt M hT]
        have h3 : (M / T + 1) * T ≤ m * T := Nat.mul_le_mul_right T h1
        omega
      simp [aM, hm, hgt]
  rw [h1, scalarForecastFunctional_eq_gladyshev hT hsum, h2, forecastFunctional_truncCoeff]

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
/-- Single-coordinate evaluation identity $\vartheta(M) = \vec{\xi}(\lfloor M/T\rfloor)_{M \bmod T}$
(L1644). -/
theorem scalar_eval_eq_gladyshevVec (hT : 0 < T) (M : ℕ) (ϑ : ℤ → H) :
    ϑ (M : ℤ) = gladyshevVec T ϑ ((M / T : ℕ) : ℤ) ⟨M % T, Nat.mod_lt M hT⟩ := by
  rw [gladyshevVec_apply]; congr 1; exact_mod_cast (Nat.div_add_mod' M T).symm

/-- **Theorem 3.4 (`thm_est_Azeta`, L1577--1595)**: optimal linear forecast of $A\vartheta$ for a
scalar sequence $\vartheta$ with periodically stationary GM increments of period $T$, reducing via
Gladyshev vectorization to Theorem 3.1. -/
theorem thm_periodicForecast_inf {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {ϑ : ℤ → H} (hϑ : IsPeriodicHilbertGMIncrements d s T ϑ)
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef)
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    {a : ℕ → ℂ} (hsum : Summable fun k : ℕ ↦ a k • ϑ (k : ℤ))
    (ha : IsAdmissibleForecastCoeff (gladyshevCoeff T a))
    {c : ℕ → Fin T → ℂ} (hc : Summable fun k : ℕ ↦ ‖c k‖)
    (hsol : IsSpectralOperatorSolution d s μ f g (gladyshevCoeff T a) c) :
    IsHilbertStationaryGMIncrements d s (gladyshevVec T ϑ) ∧
    scalarForecastFunctional a ϑ = forecastFunctional (gladyshevCoeff T a) (gladyshevVec T ϑ) ∧
    (∀ c' : ℕ → Fin T → ℂ, Summable (fun k ↦ ‖c' k‖) →
      IsSpectralOperatorSolution d s μ f g (gladyshevCoeff T a) c' → c' = c) ∧
    spectralMSE d s μ f g (gladyshevCoeff T a)
        (optSpectralChar d s μ f g (gladyshevCoeff T a) c) =
      (∑' j : ℕ, (gmCoeffTransform d s μ (gladyshevCoeff T a) j -
          ∑' m : ℕ, fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ
            gmFilteredCoeff d s μ (gladyshevCoeff T a) m) ⬝ᵥ star (c j) +
        ∑' j : ℕ, (∑' k : ℕ, fourierQ d s f g j k *ᵥ gladyshevCoeff T a k) ⬝ᵥ
          star (gladyshevCoeff T a j)).re := by
  obtain ⟨_, huniq, hmse⟩ := thm_classicalForecast_inf hpos hμ hf_psd hg_psd hf_int hg_int hmin ha
    hc hsol
  exact ⟨isHilbertStationaryGMIncrements_gladyshevVec hϑ,
    scalarForecastFunctional_eq_gladyshev (isPeriodicHilbertGMIncrements_iff.mp hϑ).1 hsum,
    huniq, hmse⟩

/-- **Theorem 3.5 (`thm_est_A_Nzeta`, L1620--1637)**: finite-horizon optimal linear forecast of
$A_M\vartheta$ for a scalar sequence $\vartheta$ with periodically stationary GM increments of
period $T$, reducing via Gladyshev vectorization to Theorem 3.2 with $N = \lfloor M/T\rfloor$. -/
theorem thm_periodicForecast_fin {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {ϑ : ℤ → H} (hϑ : IsPeriodicHilbertGMIncrements d s T ϑ)
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef)
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    (M : ℕ) {a : ℕ → ℂ} {c : ℕ → Fin T → ℂ} (hc : Summable fun k : ℕ ↦ ‖c k‖)
    (hsol : ∀ j : ℕ, gmCoeffTransformFin d s μ (M / T) (gladyshevCoeffFin T M a) j -
        ∑ m ∈ Finset.range (M / T + gmLagDegree d s μ + 1),
          fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ
            gmFilteredCoeffFin d s μ (M / T) (gladyshevCoeffFin T M a) m =
      ∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k) :
    IsHilbertStationaryGMIncrements d s (gladyshevVec T ϑ) ∧
    scalarForecastFunctionalFin M a ϑ =
      forecastFunctionalFin (M / T) (gladyshevCoeffFin T M a) (gladyshevVec T ϑ) ∧
    spectralMSE d s μ f g (gladyshevCoeffFin T M a)
        (optSpectralChar d s μ f g (gladyshevCoeffFin T M a) c) =
      (∑' j : ℕ, (gmCoeffTransformFin d s μ (M / T) (gladyshevCoeffFin T M a) j -
          ∑ m ∈ Finset.range (M / T + gmLagDegree d s μ + 1),
            fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ
              gmFilteredCoeffFin d s μ (M / T) (gladyshevCoeffFin T M a) m) ⬝ᵥ star (c j) +
        ∑ j ∈ Finset.range (M / T + 1),
          (∑ k ∈ Finset.range (M / T + 1), fourierQ d s f g j k *ᵥ gladyshevCoeffFin T M a k) ⬝ᵥ
            star (gladyshevCoeffFin T M a j)).re := by
  have hT := (isPeriodicHilbertGMIncrements_iff.mp hϑ).1
  have htr : truncCoeff (M / T) (gladyshevCoeffFin T M a) = gladyshevCoeffFin T M a := by
    ext k p; by_cases hk : k ≤ M / T
    · simp [hk]
    · have hgt : ¬ k * T + p.1 ≤ M := by
        have h1 : M / T + 1 ≤ k := Nat.lt_of_not_ge hk
        have h2 : M < (M / T + 1) * T := by
          rw [add_mul, one_mul]; linarith [Nat.div_add_mod' M T, Nat.mod_lt M hT]
        have h3 : (M / T + 1) * T ≤ k * T := Nat.mul_le_mul_right T h1
        omega
      simp [hk, hgt]
  obtain ⟨_, _, hmse⟩ := thm_classicalForecast_fin hpos hμ hf_psd hg_psd hf_int hg_int hmin (M / T)
    hc hsol
  rw [htr] at hmse
  exact ⟨isHilbertStationaryGMIncrements_gladyshevVec hϑ,
    scalarForecastFunctionalFin_eq_gladyshev hT M a ϑ, hmse⟩

/-- **Corollary 3.4 (`nas zeta_e_d`, L1647--1666)**: optimal linear forecast of a single unobserved
scalar value $\vartheta(M)$ ($M \ge 0$) of a sequence with periodically stationary GM increments of
period $T$, reducing to Corollary 3.3 with $N = \lfloor M/T\rfloor$ and $p = M \bmod T$. -/
theorem cor_periodicForecast_single {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {ϑ : ℤ → H} (hϑ : IsPeriodicHilbertGMIncrements d s T ϑ)
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef)
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    (M : ℕ) {c : ℕ → Fin T → ℂ} (hc : Summable fun k : ℕ ↦ ‖c k‖)
    (hsol : ∀ j : ℕ, gmCoeffTransformFin d s μ (M / T)
          (singleCoordCoeff (M / T)
            ⟨M % T, Nat.mod_lt M (isPeriodicHilbertGMIncrements_iff.mp hϑ).1⟩) j -
        ∑ m ∈ Finset.Icc (M / T) (M / T + gmLagDegree d s μ),
          fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ
            ((gmCoeff d s μ (m - M / T) : ℂ) •
              Pi.single ⟨M % T, Nat.mod_lt M (isPeriodicHilbertGMIncrements_iff.mp hϑ).1⟩ 1) =
      ∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k) :
    let hT := (isPeriodicHilbertGMIncrements_iff.mp hϑ).1
    let p : Fin T := ⟨M % T, Nat.mod_lt M hT⟩
    IsHilbertStationaryGMIncrements d s (gladyshevVec T ϑ) ∧
    ϑ (M : ℤ) = forecastFunctionalFin (M / T) (singleCoordCoeff (M / T) p) (gladyshevVec T ϑ) ∧
    spectralMSE d s μ f g (singleCoordCoeff (M / T) p)
        (optSpectralChar d s μ f g (singleCoordCoeff (M / T) p) c) =
      (∑' j : ℕ, (gmCoeffTransformFin d s μ (M / T) (singleCoordCoeff (M / T) p) j -
          ∑ m ∈ Finset.Icc (M / T) (M / T + gmLagDegree d s μ),
            fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ
              ((gmCoeff d s μ (m - M / T) : ℂ) • Pi.single p 1)) ⬝ᵥ star (c j) +
        fourierQ d s f g 0 0 p p).re := by
  have hT := (isPeriodicHilbertGMIncrements_iff.mp hϑ).1
  let p : Fin T := ⟨M % T, Nat.mod_lt M hT⟩
  obtain ⟨_, _, hmse⟩ := cor_classicalForecast_singleCoord hpos hμ hf_psd hg_psd hf_int hg_int hmin
    (M / T) p hc hsol
  exact ⟨isHilbertStationaryGMIncrements_gladyshevVec hϑ,
    (scalar_eval_eq_gladyshevVec hT M ϑ).trans
      (forecastFunctionalFin_singleCoordCoeff (M / T) p (gladyshevVec T ϑ)).symm, hmse⟩

end PeriodicForecasting

end Papers.arxiv_2511_04905
