module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03427.EmpiricalForm
public import Papers.arxiv_2504_03427.HoeffdingKernelBounds

/-!
# Empirical Hodge Laplacians: Concentration and Main Dirichlet-Form Error Bound

This module combines the discrete empirical Hodge calculus (`GraphHodge`, `EmpiricalForm`), the
continuous Hodge bias bound (`ContinuousHodge`, `BiasBound`), and the finite-sample U-statistic
concentration and Hoeffding projection bounds (`HoeffdingUStat`, `HoeffdingKernelBounds`, via
`hoeffdingKernelConst` and `hoeffdingKernel_hodgeUStatKernel_bounds`) to establish the main
results of `arXiv:2504.03427v2`.

## Main declarations

* `uStat_concentration_hodge`: high-probability concentration of the empirical U-statistic
  `U_n(ℓ, t)` around its heat-kernel population integral (combining `HoeffdingKernelBounds` with
  `uStat_concentration_of_iIndepFun`).
* `empiricalWeights`, `isSymmetricWeight_empiricalWeights`, `empiricalWeights_pos`,
  `discreteInner_empiricalForm_upHodgeLaplacian_eq`: heat-kernel empirical weights and exact
  identification of the empirical up-Hodge Dirichlet form with the scaled U-statistic.
* `mainConst`, `empiricalHodge_dirichlet_error_bound`: main high-probability Dirichlet-form error
  bound between the empirical and continuous up Hodge Laplacians.
* `empiricalForm_const_finOne`, `contUpDirichletEnergy_ofFunction`,
  `empiricalHodge_dirichlet_error_bound_zeroForm`: $0$-form graph Laplacian specialization.

## Source correspondence

Corresponds to `arXiv:2504.03427v2`, Section `\label{section:mainResult}`
(`\eqref{eq:definition:weights}`, Theorem `\label{thm:main:result}`, and the $\ell = 0$
rate discussion), Section `\label{section:variance}` (Proposition
`\label{Prop:conc:U:statistic}`, building on `HoeffdingKernelBounds` for Corollary
`\label{corollary:bound:kernel:HD}`), and Section `\label{section:end:proof}`.
-/

@[expose] public section

noncomputable section

open Bundle Matrix MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2504_03427

/-! ### Section 1: Proposition 2 (U-statistic concentration for the Hodge kernel) -/

section UStatConcentration


/-- Finite-sample high-probability concentration of the empirical U-statistic `U_n(ℓ, t)` around
its heat-kernel population integral for i.i.d. uniform samples on a closed connected unit-volume
Riemannian manifold. -/
theorem uStat_concentration_hodge
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℓ n : ℕ} {k : ℝ → M → M → ℝ} {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t A : ℝ}
    (hvol : riemannianTotalVolume I M = 1) (hk : IsHeatKernel I k)
    (hG : IsGaussianHeatKernelBounded I k c₁ C₁) (hS : IsHeatTaylorBounded I k f C₂)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hA : 0 < A) (hn : 2 + 2 * ℓ ≤ n)
    {X : Fin n → Ω → M} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = riemannianVolume I M) :
    1 - (n : ℝ) ^ (-A) ≤
      P.real
        {s : Ω |
          |((n.choose (ℓ + 1) : ℝ)⁻¹) *
              (∑ e : Fin (ℓ + 1) ↪o Fin n, hodgeUStatKernel k t f (fun r ↦ X (e r) s)) -
            t ^ (-(ℓ : ℝ)) *
              ∫ x₀ : M, (∫ y : Fin ℓ → M,
                (detDiff f (Fin.cons x₀ y)) ^ 2 * (∏ b : Fin ℓ, k t x₀ (y b))
                ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ∂riemannianVolume I M| ≤
          uStatConcConst ℓ A (hoeffdingKernelConst ℓ c₁ C₁ C₂) *
            ∑ j : Fin (ℓ + 1),
              ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
                  (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 4) *
                    (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
                (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
                  (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 2) *
                    (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2)))} := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) :=
    ⟨by rw [← ofReal_riemannianTotalVolume, hvol, ENNReal.ofReal_one]⟩
  obtain ⟨hc₁, hC₁, _⟩ := (isGaussianHeatKernelBounded_iff I k c₁ C₁).mp hG
  have hC₂ : 0 < C₂ := ((isHeatTaylorBounded_iff I k f C₂).mp hS).1
  have hB_pos : 0 < hoeffdingKernelConst ℓ c₁ C₁ C₂ :=
    hoeffdingKernelConst_pos ℓ hc₁ hC₁ hC₂
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_hodgeUStatKernel hk ht.1 hf
  have hconc := uStat_concentration_of_iIndepFun (d := Module.finrank ℝ E)
    ht hA hB_pos hn hX_meas hX_indep hX_law
    (isSymmetricKernel_hodgeUStatKernel k t f)
    (measurable_hodgeUStatKernel hk ht.1 hf)
    ⟨M₀, hM₀⟩
    (fun j ↦ (hoeffdingKernel_hodgeUStatKernel_bounds hvol hk hG hS hf ht j).1)
    (fun j ↦ (hoeffdingKernel_hodgeUStatKernel_bounds hvol hk hG hS hf ht j).2)
  rwa [← integral_hodgeUStatKernel_eq hk hf ht.1]

end UStatConcentration

/-! ### Section 2: Empirical weights and Theorem 1 (main Dirichlet form error bound) -/

section MainTheorem

/-- Empirical heat-kernel tuple weights on `(r + 1)`-tuples of sample points `X : Fin n → M`:
`k_{i_0 … i_r} = C(n, r + 1)⁻¹ * (r! / (2t)^r) * ((r + 1)⁻¹ ∑_a ∏_{b ≠ a} k_t(X_{i_a}, X_{i_b}))`.
-/
def empiricalWeights {M : Type*} (k : ℝ → M → M → ℝ) (t : ℝ) (n r : ℕ)
    (X : Fin n → M) (idx : Fin (r + 1) → Fin n) : ℝ :=
  ((n.choose (r + 1) : ℝ)⁻¹) * ((r.factorial : ℝ) / (2 * t) ^ r) *
    (((r + 1 : ℝ)⁻¹) * ∑ a : Fin (r + 1), ∏ b ∈ Finset.univ.erase a, k t (X (idx a)) (X (idx b)))

/-- Unfolding lemma for `empiricalWeights`. -/
theorem empiricalWeights_def {M : Type*} (k : ℝ → M → M → ℝ) (t : ℝ) (n r : ℕ)
    (X : Fin n → M) (idx : Fin (r + 1) → Fin n) :
    empiricalWeights k t n r X idx =
      ((n.choose (r + 1) : ℝ)⁻¹) * ((r.factorial : ℝ) / (2 * t) ^ r) *
        (((r + 1 : ℝ)⁻¹) *
          ∑ a : Fin (r + 1), ∏ b ∈ Finset.univ.erase a, k t (X (idx a)) (X (idx b))) :=
  (rfl)

private lemma prod_erase_perm_weights {α : Type*} [CommMonoid α] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (a : Fin n) (g : Fin n → α) :
    ∏ b ∈ Finset.univ.erase a, g (σ b) = ∏ b ∈ Finset.univ.erase (σ a), g b :=
  Finset.prod_bij (fun b _ ↦ σ b)
    (fun _ hb ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (σ.injective h),
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun b' hb' ↦ ⟨σ.symm b', Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb').1
      (by have := congrArg σ h; simpa using this), Finset.mem_univ _⟩, by simp⟩)
    (fun _ _ ↦ rfl)

/-- Symmetry of the empirical weights `empiricalWeights` under all coordinate permutations. -/
theorem isSymmetricWeight_empiricalWeights {M : Type*} (k : ℝ → M → M → ℝ) (t : ℝ)
    (n r : ℕ) (X : Fin n → M) :
    IsSymmetricWeight (empiricalWeights k t n r X) := by
  rw [isSymmetricWeight_iff]
  intro σ idx
  simp only [empiricalWeights_def, Function.comp_apply]
  congr 2
  exact Fintype.sum_equiv σ _ _ fun a ↦
    prod_erase_perm_weights σ a (fun b ↦ k t (X (idx (σ a))) (X (idx b)))

/-- Strict positivity of `empiricalWeights` when `r + 1 ≤ n`, `0 < t`, and `k` is a heat kernel.
-/
theorem empiricalWeights_pos
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {k : ℝ → M → M → ℝ} (hk : IsHeatKernel I k) {t : ℝ} (ht : 0 < t)
    {n r : ℕ} (hnr : r + 1 ≤ n) (X : Fin n → M) (idx : Fin (r + 1) → Fin n) :
    0 < empiricalWeights k t n r X idx := by
  obtain ⟨_, _, hk_pos, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t ht
  rw [empiricalWeights_def]
  have hc : 0 < (n.choose (r + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnr)
  have hf : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hsum : 0 < ∑ a : Fin (r + 1), ∏ b ∈ Finset.univ.erase a, k t (X (idx a)) (X (idx b)) :=
    Finset.sum_pos (fun a _ ↦ Finset.prod_pos fun b _ ↦ hk_pos _ _) Finset.univ_nonempty
  positivity

/-- Exact bridge between the empirical up-Hodge Dirichlet form with `empiricalWeights` and the
order-`(m + 2)` U-statistic built from `hodgeUStatKernel`:
`⟨ω_n, \mathscr{L}_m^{\mathrm{up}} ω_n⟩_n = (((m + 1)! * 2 ^ (m + 1))⁻¹) * U_n(m + 1, t)`. -/
theorem discreteInner_empiricalForm_upHodgeLaplacian_eq {M : Type*} {m n : ℕ}
    (k : ℝ → M → M → ℝ) {t : ℝ} (ht : 0 < t)
    (X : Fin n → M) (f : Fin (m + 1) → M → ℝ)
    (hk₀_pos : ∀ idx, 0 < empiricalWeights k t n m X idx) :
    discreteInner (empiricalWeights k t n m X)
        (empiricalForm (fun a i ↦ f a (X i)))
        (upHodgeLaplacian (empiricalWeights k t n m X) (empiricalWeights k t n (m + 1) X)
          (isSymmetricWeight_empiricalWeights k t n m X)
          (isSymmetricWeight_empiricalWeights k t n (m + 1) X)
          (empiricalForm (fun a i ↦ f a (X i)))) =
      (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1))⁻¹ *
        (((n.choose (m + 2) : ℝ)⁻¹) *
          ∑ e : Fin (m + 2) ↪o Fin n, hodgeUStatKernel k t f (fun r ↦ X (e r))) := by
  rw [discreteInner_empiricalForm_upHodgeLaplacian
    (isSymmetricWeight_empiricalWeights k t n m X)
    (isSymmetricWeight_empiricalWeights k t n (m + 1) X)
    hk₀_pos]
  simp only [empiricalWeights_def, hodgeUStatKernel_def, detDiff_def]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hprod_eq (a : Fin (m + 2)) :
      (∏ b ∈ Finset.univ.erase a, (t⁻¹ * k t (X (e a)) (X (e b)))) =
        (t ^ (m + 1))⁻¹ * ∏ b ∈ Finset.univ.erase a, k t (X (e a)) (X (e b)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      show m + 2 - 1 = m + 1 by omega, inv_pow]
  simp_rw [hprod_eq, ← Finset.mul_sum]
  have hfac : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ht2 : (2 * t) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * t ^ (m + 1) := mul_pow 2 t (m + 1)
  rw [ht2]
  have ht_ne : t ^ (m + 1) ≠ 0 := pow_ne_zero _ ht.ne'
  have h2_ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  field_simp [hfac, ht_ne, h2_ne]

/-- Combined positive constant `mainConst m A c₁ C₁ C₂` for the empirical Hodge Dirichlet-form
error bound, depending only on `m`, `A`, `c₁`, `C₁`, and `C₂`. -/
def mainConst (m : ℕ) (A c₁ C₁ C₂ : ℝ) : ℝ :=
  max (biasConst (m + 1) C₂)
    ((((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1))⁻¹ *
      uStatConcConst (m + 1) A (hoeffdingKernelConst (m + 1) c₁ C₁ C₂))

/-- Unfolding lemma for `mainConst`. -/
theorem mainConst_def (m : ℕ) (A c₁ C₁ C₂ : ℝ) :
    mainConst m A c₁ C₁ C₂ =
      max (biasConst (m + 1) C₂)
        ((((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1))⁻¹ *
          uStatConcConst (m + 1) A (hoeffdingKernelConst (m + 1) c₁ C₁ C₂)) :=
  (rfl)

/-- Positivity of `mainConst` whenever `0 < C₂`. -/
theorem mainConst_pos (m : ℕ) (A c₁ C₁ : ℝ) {C₂ : ℝ} (hC₂ : 0 < C₂) :
    0 < mainConst m A c₁ C₁ C₂ :=
  lt_of_lt_of_le (biasConst_pos (m + 1) hC₂) (le_max_left _ _)

/-- High-probability non-asymptotic Dirichlet-form error bound between the empirical up Hodge
Laplacian `\mathscr{L}_m^{\mathrm{up}}` on `m`-forms (for any `m ≥ 0`, built from `m + 1` smooth
functions `f_0, …, f_m`) and the continuous up Laplace--Beltrami operator `\Delta_m^{\mathrm{up}}`
under the manifold hypothesis, global Gaussian heat-kernel bound, and heat-Taylor smoothness
bound. -/
theorem empiricalHodge_dirichlet_error_bound
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {k : ℝ → M → M → ℝ} {f : Fin (m + 1) → M → ℝ}
    {c₁ C₁ C₂ t A : ℝ}
    (hvol : riemannianTotalVolume I M = 1) (hk : IsHeatKernel I k)
    (hG : IsGaussianHeatKernelBounded I k c₁ C₁) (hS : IsHeatTaylorBounded I k f C₂)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hA : 0 < A) (hn : 4 + 2 * m ≤ n)
    {X : Fin n → Ω → M} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = riemannianVolume I M) :
    1 - (n : ℝ) ^ (-A) ≤
      P.real
        {s : Ω |
          |discreteInner (empiricalWeights k t n m (fun i ↦ X i s))
              (empiricalForm (fun a i ↦ f a (X i s)))
              (upHodgeLaplacian
                (empiricalWeights k t n m (fun i ↦ X i s))
                (empiricalWeights k t n (m + 1) (fun i ↦ X i s))
                (isSymmetricWeight_empiricalWeights k t n m (fun i ↦ X i s))
                (isSymmetricWeight_empiricalWeights k t n (m + 1) (fun i ↦ X i s))
                (empiricalForm (fun a i ↦ f a (X i s)))) -
            contUpDirichletEnergy I (contEmpiricalForm (I := I) f hf)| ≤
          mainConst m A c₁ C₁ C₂ *
            (t + ∑ j : Fin (m + 2),
              ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
                  (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 4) *
                    (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
                (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
                  (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 2) *
                    (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))))} := by
  have hconc := uStat_concentration_hodge (ℓ := m + 1) (n := n) (f := f)
    hvol hk hG hS hf ht hA (by omega) hX_meas hX_indep hX_law
  have hbias := bias_bound hvol hf hk hS ht
  have _hP_fin : IsFiniteMeasure P := by
    have hX0 := hX_law ⟨0, by omega⟩
    have hmap : (P.map (X ⟨0, by omega⟩)) Set.univ = 1 := by
      rw [hX0, ← ofReal_riemannianTotalVolume, hvol, ENNReal.ofReal_one]
    rw [Measure.map_apply (hX_meas _) MeasurableSet.univ, Set.preimage_univ] at hmap
    exact ⟨by rw [hmap]; exact ENNReal.one_lt_top⟩
  refine hconc.trans (measureReal_mono fun s hs ↦ ?_)
  change _ ≤ _
  change _ ≤ _ at hs
  let α : ℝ := (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1))⁻¹
  have hα_nn : 0 ≤ α := by positivity
  have heq_emp :
      discreteInner (empiricalWeights k t n m (fun i ↦ X i s))
          (empiricalForm (fun a i ↦ f a (X i s)))
          (upHodgeLaplacian
            (empiricalWeights k t n m (fun i ↦ X i s))
            (empiricalWeights k t n (m + 1) (fun i ↦ X i s))
            (isSymmetricWeight_empiricalWeights k t n m (fun i ↦ X i s))
            (isSymmetricWeight_empiricalWeights k t n (m + 1) (fun i ↦ X i s))
            (empiricalForm (fun a i ↦ f a (X i s)))) =
        α * (((n.choose (m + 2) : ℝ)⁻¹) *
          ∑ e : Fin (m + 2) ↪o Fin n, hodgeUStatKernel k t f (fun r ↦ X (e r) s)) :=
    discreteInner_empiricalForm_upHodgeLaplacian_eq k ht.1
      (fun i ↦ X i s) f (empiricalWeights_pos hk ht.1 (by omega) (fun i ↦ X i s))
  let I_pop : ℝ :=
    ∫ x₀ : M, (∫ y : Fin (m + 1) → M,
      (detDiff f (Fin.cons x₀ y)) ^ 2 * (∏ b : Fin (m + 1), k t x₀ (y b))
      ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ∂riemannianVolume I M
  have hcons_eq : ∀ (x₀ : M) (y : Fin (m + 1) → M),
      (Matrix.of fun a b : Fin (m + 1) ↦ f a (y b) - f a x₀).det =
        detDiff f (Fin.cons x₀ y) := fun x₀ y ↦ by
    rw [detDiff_def]; congr 1
  have hI_eq :
      (((m + 1).factorial : ℝ) * (2 * t) ^ (m + 1))⁻¹ *
          ∫ x₀ : M, (∫ y : Fin (m + 1) → M,
            ((Matrix.of fun a b : Fin (m + 1) ↦ f a (y b) - f a x₀).det) ^ 2 *
              (∏ b : Fin (m + 1), k t x₀ (y b))
            ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ∂riemannianVolume I M =
        α * (t ^ (-((m + 1 : ℕ) : ℝ)) * I_pop) := by
    simp_rw [hcons_eq]
    change (((m + 1).factorial : ℝ) * (2 * t) ^ (m + 1))⁻¹ * I_pop =
      α * (t ^ (-((m + 1 : ℕ) : ℝ)) * I_pop)
    rw [mul_pow, Real.rpow_neg ht.1.le, Real.rpow_natCast, mul_inv, mul_inv]
    dsimp only [α]
    ring
  have hvar_bd :
      |α * (((n.choose (m + 2) : ℝ)⁻¹) *
            ∑ e : Fin (m + 2) ↪o Fin n, hodgeUStatKernel k t f (fun r ↦ X (e r) s)) -
          α * (t ^ (-((m + 1 : ℕ) : ℝ)) * I_pop)| ≤
        (α * uStatConcConst (m + 1) A (hoeffdingKernelConst (m + 1) c₁ C₁ C₂)) *
          ∑ j : Fin (m + 2),
            ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
                (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 4) *
                  (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
              (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
                (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 2) *
                  (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hα_nn, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs hα_nn
  have hbias' :
      |contUpDirichletEnergy I (contEmpiricalForm (I := I) f hf) -
          α * (t ^ (-((m + 1 : ℕ) : ℝ)) * I_pop)| ≤
        biasConst (m + 1) C₂ * t := by
    rwa [← hI_eq]
  have htri := abs_sub_le
    (α * (((n.choose (m + 2) : ℝ)⁻¹) *
      ∑ e : Fin (m + 2) ↪o Fin n, hodgeUStatKernel k t f (fun r ↦ X (e r) s)))
    (α * (t ^ (-((m + 1 : ℕ) : ℝ)) * I_pop))
    (contUpDirichletEnergy I (contEmpiricalForm (I := I) f hf))
  rw [heq_emp]
  refine htri.trans ?_
  have hsum_nn : 0 ≤ ∑ j : Fin (m + 2),
      ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
          (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 4) *
            (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
        (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
          (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 2) *
            (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have ht_pos : 0 < t := ht.1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  have h1 : biasConst (m + 1) C₂ * t ≤ mainConst m A c₁ C₁ C₂ * t :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1.le
  have h2 : α * uStatConcConst (m + 1) A (hoeffdingKernelConst (m + 1) c₁ C₁ C₂) *
        (∑ j : Fin (m + 2),
          ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
              (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 4) *
                (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
            (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
              (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 2) *
                (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2)))) ≤
      mainConst m A c₁ C₁ C₂ *
        (∑ j : Fin (m + 2),
          ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
              (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 4) *
                (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
            (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
              (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 2) *
                (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2)))) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn
  rw [abs_sub_comm (α * (t ^ (-((m + 1 : ℕ) : ℝ)) * I_pop)) _]
  linarith [mul_add (mainConst m A c₁ C₁ C₂) t (∑ j : Fin (m + 2),
    ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
        (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 4) *
          (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
      (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
        (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 2) *
          (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))))]

/-- For a single vertex function `g : Fin n → ℝ`, the empirical `0`-form `empiricalForm (fun _ ↦ g)`
coincides with `ofZeroForm g`. -/
@[simp]
theorem empiricalForm_const_finOne {n : ℕ} (g : Fin n → ℝ) :
    empiricalForm (fun _ : Fin 1 ↦ g) = ofZeroForm g := by
  ext idx
  rw [empiricalForm_def, zeroWedge_apply]
  have h1 : (wedgeCoboundary 0 (fun _ : Fin 0 ↦ g)).1 idx = 1 := by simp [wedgeCoboundary_apply]
  simp [h1]

/-- For a smooth `0`-form `g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯`, the continuous up Dirichlet energy of
`SmoothForm.ofFunction` equals `∫ x, ‖∇g(x)‖² dVol(x)`. -/
theorem contUpDirichletEnergy_ofFunction
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    contUpDirichletEnergy I (SmoothForm.ofFunction (I := I) g) =
      ∫ x, ‖TauCeti.Manifold.mgradient I g x‖ ^ 2 ∂riemannianVolume I M := by
  rw [contUpDirichletEnergy_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [SmoothForm.coe_ofFunction]
  exact (alternatingFormInner_mextDeriv_ofFunction (I := I) g g x).trans
    (real_inner_self_eq_norm_sq _)

/-- Graph Laplacian (`m = 0`) specialization: for a single smooth function
`g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯`, the empirical graph Laplacian Dirichlet form `⟨g_n, \mathscr{L}_0 g_n⟩_n`
approximates `⟨g, \Delta g⟩ = ∫ ‖∇g‖² dVol` with rate
`t + (log n)^(1/2) / n^(1/2) + (log n) / (n * t^(d/4)) + (log n)^(3/2) / (n^(3/2) * t^(d/2))`. -/
theorem empiricalHodge_dirichlet_error_bound_zeroForm
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {k : ℝ → M → M → ℝ} (g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    {c₁ C₁ C₂ t A : ℝ}
    (hvol : riemannianTotalVolume I M = 1) (hk : IsHeatKernel I k)
    (hG : IsGaussianHeatKernelBounded I k c₁ C₁)
    (hS : IsHeatTaylorBounded I k (fun _ : Fin 1 ↦ (g : M → ℝ)) C₂)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hA : 0 < A) (hn : 4 ≤ n)
    {X : Fin n → Ω → M} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = riemannianVolume I M) :
    1 - (n : ℝ) ^ (-A) ≤
      P.real
        {s : Ω |
          |discreteInner (empiricalWeights k t n 0 (fun i ↦ X i s))
              (ofZeroForm (fun i ↦ g (X i s)))
              (upHodgeLaplacian
                (empiricalWeights k t n 0 (fun i ↦ X i s))
                (empiricalWeights k t n 1 (fun i ↦ X i s))
                (isSymmetricWeight_empiricalWeights k t n 0 (fun i ↦ X i s))
                (isSymmetricWeight_empiricalWeights k t n 1 (fun i ↦ X i s))
                (ofZeroForm (fun i ↦ g (X i s)))) -
            contUpDirichletEnergy I (SmoothForm.ofFunction (I := I) g)| ≤
          (2 * mainConst 0 A c₁ C₁ C₂) *
            (t + (Real.log n) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) +
              Real.log n / ((n : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 4)) +
              (Real.log n) ^ (3 / 2 : ℝ) /
                ((n : ℝ) ^ (3 / 2 : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 2)))} := by
  have hg : ContMDiff I 𝓘(ℝ) ∞ (g : M → ℝ) := g.contMDiff
  have hmain := empiricalHodge_dirichlet_error_bound (m := 0) (f := fun _ : Fin 1 ↦ (g : M → ℝ))
    hvol hk hG hS (fun _ ↦ hg) ht hA (by omega) hX_meas hX_indep hX_law
  have _hP_fin : IsFiniteMeasure P := by
    have hX0 := hX_law ⟨0, by omega⟩
    have hmap : (P.map (X ⟨0, by omega⟩)) Set.univ = 1 := by
      rw [hX0, ← ofReal_riemannianTotalVolume, hvol, ENNReal.ofReal_one]
    rw [Measure.map_apply (hX_meas _) MeasurableSet.univ, Set.preimage_univ] at hmap
    exact ⟨by rw [hmap]; exact ENNReal.one_lt_top⟩
  refine hmain.trans (measureReal_mono fun s hs ↦ ?_)
  change _ ≤ _
  change _ ≤ _ at hs
  have hcont_eq :
      contUpDirichletEnergy I (contEmpiricalForm (I := I) (fun _ : Fin 1 ↦ (g : M → ℝ))
          (fun _ ↦ hg)) =
        contUpDirichletEnergy I (SmoothForm.ofFunction (I := I) g) := by
    rw [contUpDirichletEnergy_contEmpiricalForm, contUpDirichletEnergy_ofFunction]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Matrix.det_fin_one, Matrix.of_apply, real_inner_self_eq_norm_sq]
  have heq_emp :
      empiricalForm (fun (_ : Fin 1) i ↦ g (X i s)) = ofZeroForm (fun i ↦ g (X i s)) :=
    empiricalForm_const_finOne (fun i ↦ g (X i s))
  rw [heq_emp, hcont_eq] at hs
  refine hs.trans ?_
  have hsum2 :
      ∑ j : Fin 2,
          ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
              (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 4) * (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
            (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
              (t ^ ((Module.finrank ℝ E * j.1 : ℝ) / 2) * (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))) =
        ((Real.log n) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) + Real.log n / (n : ℝ)) +
          (Real.log n / (t ^ ((Module.finrank ℝ E : ℝ) / 4) * (n : ℝ)) +
            (Real.log n) ^ (3 / 2 : ℝ) /
              (t ^ ((Module.finrank ℝ E : ℝ) / 2) * (n : ℝ) ^ (3 / 2 : ℝ))) := by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div,
      Real.rpow_zero, one_mul, mul_one, zero_add, Nat.cast_ofNat]
    norm_num [Real.rpow_one]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ht_rpow_le : t ^ ((Module.finrank ℝ E : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one ht.1.le ht.2 (by positivity)
  have ht_rpow_pos : 0 < t ^ ((Module.finrank ℝ E : ℝ) / 4) := Real.rpow_pos_of_pos ht.1 _
  have hmid_le : Real.log n / (n : ℝ) ≤
      Real.log n / ((n : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 4)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    refine div_le_div_of_nonneg_left hlog_nn (mul_pos hn_pos ht_rpow_pos) ?_
    calc (n : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 4) ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left ht_rpow_le hn_pos.le
      _ = (n : ℝ) := mul_one _
  have hC_nn : 0 ≤ mainConst 0 A c₁ C₁ C₂ :=
    (mainConst_pos 0 A c₁ C₁ ((isHeatTaylorBounded_iff I k _ C₂).mp hS).1).le
  rw [hsum2, mul_comm (t ^ ((Module.finrank ℝ E : ℝ) / 4)) (n : ℝ),
    mul_comm (t ^ ((Module.finrank ℝ E : ℝ) / 2)) ((n : ℝ) ^ (3 / 2 : ℝ))]
  have hsum_le :
      t + ((Real.log n) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) + Real.log n / (n : ℝ) +
          (Real.log n / ((n : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 4)) +
            (Real.log n) ^ (3 / 2 : ℝ) /
              ((n : ℝ) ^ (3 / 2 : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 2)))) ≤
        2 * (t + (Real.log n) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) +
          Real.log n / ((n : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 4)) +
          (Real.log n) ^ (3 / 2 : ℝ) /
            ((n : ℝ) ^ (3 / 2 : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 2))) := by
    have ht_pos : 0 < t := ht.1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hterm_nn : 0 ≤ (Real.log n) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hterm2_nn : 0 ≤ (Real.log n) ^ (3 / 2 : ℝ) /
        ((n : ℝ) ^ (3 / 2 : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 2)) := by positivity
    linarith [ht.1]
  calc mainConst 0 A c₁ C₁ C₂ *
          (t + ((Real.log n) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) + Real.log n / (n : ℝ) +
            (Real.log n / ((n : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 4)) +
              (Real.log n) ^ (3 / 2 : ℝ) /
                ((n : ℝ) ^ (3 / 2 : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 2)))))
      ≤ mainConst 0 A c₁ C₁ C₂ *
          (2 * (t + (Real.log n) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) +
            Real.log n / ((n : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 4)) +
            (Real.log n) ^ (3 / 2 : ℝ) /
              ((n : ℝ) ^ (3 / 2 : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 2)))) :=
        mul_le_mul_of_nonneg_left hsum_le hC_nn
    _ = (2 * mainConst 0 A c₁ C₁ C₂) *
          (t + (Real.log n) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) +
            Real.log n / ((n : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 4)) +
            (Real.log n) ^ (3 / 2 : ℝ) /
              ((n : ℝ) ^ (3 / 2 : ℝ) * t ^ ((Module.finrank ℝ E : ℝ) / 2))) := by ring

end MainTheorem


end Papers.arxiv_2504_03427
