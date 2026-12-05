module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Konstantin Avrachenkov,
   Carlos Hoppen, Hariprasad Manjunath, Lucas Siviero Sibemberg, "Multi-Community Spectral
   Clustering for Geometric Graphs", arXiv:2508.00893 (v1), https://arxiv.org/abs/2508.00893.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00893.Combinatorics
public import Papers.arxiv_2508_00893.LimitingMoments

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Moments of the Limiting Spectral Measure and Expected Empirical Moments

Formalization of the limiting spectral measure moments and first-step moment convergence
(`\label{expectedmeasure}`, `main.tex:491-583`) of *Multi-Community Spectral Clustering for
Geometric Graphs* (`arXiv:2508.00893v1`), proved under standard Lean axioms:

1. Support on `[-1, 1]` (`limitingSpectralMeasure_compl_Icc_eq_zero`), `L^1` integrability of `t^m`
   (`integrable_pow_limitingSpectralMeasure`), and exact Fourier expansion for `m ≥ 2`
   (`integral_pow_limitingSpectralMeasure`).
2. Convergence of expected empirical spectral moments `E[μ_n(P_m)] → μ(P_m)` for `m ≥ 3`
   (`expectedSpectralMoment_tendsto`).
3. Counterexample at `m = 2` for constant non-`{0, 1}` SGBM kernels (`errata_eq492_moment2_fails`).

## Source correspondence

- `main.tex:491-583`: `integrable_pow_limitingSpectralMeasure`,
  `integral_pow_limitingSpectralMeasure`, and `expectedSpectralMoment_tendsto` (`m ≥ 3`).

## Formalization Notes

- `main.tex:492, 518`: the proof of `\eqref{expectedmeasure}` claims `E[μ_n(P_m)] → μ(P_m)` for all
  `m ≥ 1`, which fails at `m = 2` for non-`{0, 1}` SGBM kernels because repeated undirected edges
  contribute `E[A_{ij}^2] = E[A_{ij}]` (`errata_eq492_moment2_fails`); only `m ≥ 3` is needed
  in the tilted moment method (`t^4 dμ_n → t^4 dμ`).
-/

public section

namespace Papers.arxiv_2508_00893

open Filter MeasureTheory ProbabilityTheory Matrix UnitAddTorus
open scoped ENNReal NNReal Topology

/-! ### 1. Support and Moments of `limitingSpectralMeasure` (`m ≥ 2`) -/

section LimitingMeasureMoments

private noncomputable def limitingAtom1 {d : ℕ} (k : ℕ)
    (F_in F_out : UnitAddTorus (Fin d) → ℝ) (z : Fin d → ℤ) : ℝ :=
  (realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z) / (k : ℝ)

private noncomputable def limitingAtom2 {d : ℕ} (k : ℕ)
    (F_in F_out : UnitAddTorus (Fin d) → ℝ) (z : Fin d → ℤ) : ℝ :=
  (realFourierCoeff F_in z - realFourierCoeff F_out z) / (k : ℝ)

private lemma abs_limitingAtom1_le_one {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (z : Fin d → ℤ) : |limitingAtom1 k F_in F_out z| ≤ 1 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ha := abs_realFourierCoeff_le_one h_in z
  have hb := abs_realFourierCoeff_le_one h_out z
  have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [limitingAtom1, abs_div, abs_of_pos hk0, div_le_one hk0]
  calc |realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z|
    ≤ |realFourierCoeff F_in z| + ((k - 1 : ℕ) : ℝ) * |realFourierCoeff F_out z| := by
        simpa only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ))]
          using abs_add_le (realFourierCoeff F_in z)
            (((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z)
    _ ≤ 1 + ((k - 1 : ℕ) : ℝ) * 1 := by gcongr
    _ = (k : ℝ) := by rw [hkm]; ring

private lemma abs_limitingAtom2_le_one {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (z : Fin d → ℤ) : |limitingAtom2 k F_in F_out z| ≤ 1 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ha := abs_realFourierCoeff_le_one h_in z
  have hb := abs_realFourierCoeff_le_one h_out z
  rw [limitingAtom2, abs_div, abs_of_pos hk0, div_le_one hk0]
  exact (abs_sub _ _).trans (by linarith)

private lemma limitingAtom_sq_sum_le {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ} (z : Fin d → ℤ) :
    limitingAtom1 k F_in F_out z ^ 2 +
        ((k - 1 : ℕ) : ℝ) * limitingAtom2 k F_in F_out z ^ 2 ≤
      4 * (realFourierCoeff F_in z ^ 2 + realFourierCoeff F_out z ^ 2) := by
  set a := realFourierCoeff F_in z
  set b := realFourierCoeff F_out z
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : limitingAtom1 k F_in F_out z ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    rw [limitingAtom1, div_pow, div_le_iff₀ (sq_pos_of_pos hk0)]
    have hsq : (a + ((k - 1 : ℕ) : ℝ) * b) ^ 2 ≤
        2 * (a ^ 2 + (((k - 1 : ℕ) : ℝ) * b) ^ 2) := by
      nlinarith [sq_nonneg (a - ((k - 1 : ℕ) : ℝ) * b)]
    have hkm_sq : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by rw [hkm]; nlinarith
    calc (a + ((k - 1 : ℕ) : ℝ) * b) ^ 2
        ≤ 2 * (a ^ 2 + ((k - 1 : ℕ) : ℝ) ^ 2 * b ^ 2) := by
          rw [← mul_pow]; exact hsq
      _ ≤ 2 * (a ^ 2 * (k : ℝ) ^ 2 + (k : ℝ) ^ 2 * b ^ 2) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          have ha : a ^ 2 ≤ a ^ 2 * (k : ℝ) ^ 2 := le_mul_of_one_le_right (sq_nonneg a) hk1
          have hb : ((k - 1 : ℕ) : ℝ) ^ 2 * b ^ 2 ≤ (k : ℝ) ^ 2 * b ^ 2 :=
            mul_le_mul_of_nonneg_right hkm_sq (sq_nonneg b)
          linarith
      _ = 2 * (a ^ 2 + b ^ 2) * (k : ℝ) ^ 2 := by ring
  have h2 : ((k - 1 : ℕ) : ℝ) * limitingAtom2 k F_in F_out z ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    rw [limitingAtom2, div_pow, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hk0)]
    have hsq : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
    have hkm_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by rw [hkm]; nlinarith
    nlinarith [sq_nonneg a, sq_nonneg b,
      show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) from Nat.cast_nonneg _]
  linarith

/-- For `k ≥ 2` and `[0, 1]`-valued kernels `F_in, F_out`, the limiting spectral counting measure
is supported on `[-1, 1]`. -/
theorem limitingSpectralMeasure_compl_Icc_eq_zero {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    limitingSpectralMeasure k F_in F_out (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [limitingSpectralMeasure_apply k F_in F_out measurableSet_Icc.compl]
  have hz : ∀ z : Fin d → ℤ,
      ((Set.Icc (-1 : ℝ) 1)ᶜ.indicator 1 (limitingAtom1 k F_in F_out z) +
        ((k - 1 : ℕ) : ℝ≥0∞) *
          (Set.Icc (-1 : ℝ) 1)ᶜ.indicator 1 (limitingAtom2 k F_in F_out z)) = 0 := fun z ↦ by
    have h1 := abs_le.mp (abs_limitingAtom1_le_one hk h_in h_out z)
    have h2 := abs_le.mp (abs_limitingAtom2_le_one hk h_in h_out z)
    simp [Set.indicator_of_notMem, h1, h2]
  change ∑' z : Fin d → ℤ,
      ((Set.Icc (-1 : ℝ) 1)ᶜ.indicator 1 (limitingAtom1 k F_in F_out z) +
        ((k - 1 : ℕ) : ℝ≥0∞) *
          (Set.Icc (-1 : ℝ) 1)ᶜ.indicator 1 (limitingAtom2 k F_in F_out z)) = 0
  simp_rw [hz, tsum_zero]

private noncomputable def limitingZMeasure {d : ℕ} (k : ℕ)
    (F_in F_out : UnitAddTorus (Fin d) → ℝ) (z : Fin d → ℤ) : Measure ℝ :=
  Measure.dirac (limitingAtom1 k F_in F_out z) +
    ((k - 1 : ℕ) : ℝ≥0∞) • Measure.dirac (limitingAtom2 k F_in F_out z)

private lemma integrable_limitingZMeasure {d : ℕ} (k : ℕ)
    (F_in F_out : UnitAddTorus (Fin d) → ℝ) (z : Fin d → ℤ) (g : ℝ → ℝ) :
    Integrable g (limitingZMeasure k F_in F_out z) :=
  (integrable_dirac (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (ENNReal.natCast_ne_top (k - 1)))

private lemma integral_limitingZMeasure {d : ℕ} (k : ℕ)
    (F_in F_out : UnitAddTorus (Fin d) → ℝ) (z : Fin d → ℤ) (g : ℝ → ℝ) :
    ∫ t, g t ∂limitingZMeasure k F_in F_out z =
      g (limitingAtom1 k F_in F_out z) +
        ((k - 1 : ℕ) : ℝ) * g (limitingAtom2 k F_in F_out z) := by
  have h1 : Integrable g (Measure.dirac (limitingAtom1 k F_in F_out z)) :=
    integrable_dirac (by simp)
  have h2 : Integrable g
      (((k - 1 : ℕ) : ℝ≥0∞) • Measure.dirac (limitingAtom2 k F_in F_out z)) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.natCast_ne_top (k - 1))
  rw [limitingZMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_natCast, smul_eq_mul]

/-- For `k ≥ 2` and `m ≥ 2`, `t ↦ t ^ m` is integrable against `limitingSpectralMeasure`. -/
theorem integrable_pow_limitingSpectralMeasure {d k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ t ^ m) (limitingSpectralMeasure k F_in F_out) := by
  rw [limitingSpectralMeasure_def]
  change Integrable (fun t : ℝ ↦ t ^ m) (Measure.sum (limitingZMeasure k F_in F_out))
  refine integrable_sum_measure (fun z ↦ integrable_limitingZMeasure k F_in F_out z _) ?_
  have hsum4 : Summable (fun z : Fin d → ℤ ↦
      4 * (realFourierCoeff F_in z ^ 2 + realFourierCoeff F_out z ^ 2)) :=
    ((summable_sq_realFourierCoeff_of_mem_Icc hm_in h_in).add
      (summable_sq_realFourierCoeff_of_mem_Icc hm_out h_out)).mul_left 4
  refine hsum4.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun z ↦ ?_
  rw [integral_limitingZMeasure k F_in F_out z (fun t ↦ ‖t ^ m‖)]
  simp only [Real.norm_eq_abs, abs_pow]
  have hp1 : |limitingAtom1 k F_in F_out z| ^ m ≤ limitingAtom1 k F_in F_out z ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) (abs_limitingAtom1_le_one hk h_in h_out z) hm
  have hp2 : |limitingAtom2 k F_in F_out z| ^ m ≤ limitingAtom2 k F_in F_out z ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) (abs_limitingAtom2_le_one hk h_in h_out z) hm
  calc |limitingAtom1 k F_in F_out z| ^ m +
        ((k - 1 : ℕ) : ℝ) * |limitingAtom2 k F_in F_out z| ^ m
      ≤ limitingAtom1 k F_in F_out z ^ 2 +
          ((k - 1 : ℕ) : ℝ) * limitingAtom2 k F_in F_out z ^ 2 := by gcongr
    _ ≤ 4 * (realFourierCoeff F_in z ^ 2 + realFourierCoeff F_out z ^ 2) :=
        limitingAtom_sq_sum_le hk z

/-- Exact Fourier series expansion of the `m`-th moment (`m ≥ 2`) of `limitingSpectralMeasure`. -/
theorem integral_pow_limitingSpectralMeasure {d k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t, t ^ m ∂limitingSpectralMeasure k F_in F_out =
      ∑' z : Fin d → ℤ,
        (((realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z) /
            (k : ℝ)) ^ m +
          ((k - 1 : ℕ) : ℝ) *
            ((realFourierCoeff F_in z - realFourierCoeff F_out z) / (k : ℝ)) ^ m) := by
  have hint := integrable_pow_limitingSpectralMeasure hk hm hm_in hm_out h_in h_out
  rw [limitingSpectralMeasure_def] at hint ⊢
  change Integrable (fun t : ℝ ↦ t ^ m) (Measure.sum (limitingZMeasure k F_in F_out)) at hint
  change ∫ t, t ^ m ∂Measure.sum (limitingZMeasure k F_in F_out) = _
  rw [integral_sum_measure hint]
  refine tsum_congr fun z ↦ ?_
  rw [integral_limitingZMeasure k F_in F_out z (fun t : ℝ ↦ t ^ m)]
  rfl

end LimitingMeasureMoments

/-! ### 2. Convergence of Expected Spectral Moments (`m ≥ 3`) and `m = 2` Erratum -/

section ExpectedSpectralMoments

private lemma abs_realFourierCoeff_pow_mul_pow_le {d m p : ℕ} (hm : 2 ≤ m) (hp : p ≤ m)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (z : Fin d → ℤ) :
    |realFourierCoeff F_in z ^ (m - p) * realFourierCoeff F_out z ^ p| ≤
      realFourierCoeff F_in z ^ 2 + realFourierCoeff F_out z ^ 2 := by
  set a := realFourierCoeff F_in z
  set b := realFourierCoeff F_out z
  have ha := abs_realFourierCoeff_le_one h_in z
  have hb := abs_realFourierCoeff_le_one h_out z
  rw [abs_mul, abs_pow, abs_pow]
  rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp0
  · rw [Nat.sub_zero, pow_zero, mul_one, ← sq_abs a]
    exact (pow_le_pow_of_le_one (abs_nonneg _) ha hm).trans
      (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
  · rcases eq_or_lt_of_le hp with rfl | hpm
    · rw [Nat.sub_self, pow_zero, one_mul, ← sq_abs b]
      exact (pow_le_pow_of_le_one (abs_nonneg _) hb hm).trans
        (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
    · have ha_pow : |a| ^ (m - p) ≤ |a| := pow_le_of_le_one (abs_nonneg _) ha (by omega)
      have hb_pow : |b| ^ p ≤ |b| := pow_le_of_le_one (abs_nonneg _) hb (by omega)
      calc |a| ^ (m - p) * |b| ^ p ≤ |a| * |b| :=
            mul_le_mul ha_pow hb_pow (by positivity) (abs_nonneg _)
        _ ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

private lemma summable_realFourierCoeff_pow_mul_pow {d m p : ℕ} (hm : 2 ≤ m) (hp : p ≤ m)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun z : Fin d → ℤ ↦
      realFourierCoeff F_in z ^ (m - p) * realFourierCoeff F_out z ^ p) :=
  ((summable_sq_realFourierCoeff_of_mem_Icc hm_in h_in).add
    (summable_sq_realFourierCoeff_of_mem_Icc hm_out h_out)).of_norm_bounded fun z ↦
    by simpa only [Real.norm_eq_abs] using abs_realFourierCoeff_pow_mul_pow_le hm hp h_in h_out z

private lemma measurePreserving_pi_comp_embedding {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n m : ℕ} (e : Fin m ↪ Fin n) :
    MeasurePreserving (fun (X : Fin n → α) (t : Fin m) ↦ X (e t))
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
  classical
  let φ : (Fin n → α) → (Fin m → α) := fun X t ↦ X (e t)
  have hm : Measurable φ := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (e t)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  let s' : Fin n → Set α := fun i ↦
    if h : i ∈ Set.range e then s (Set.mem_range.mp h).choose else Set.univ
  have hpre : φ ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext X
    simp only [φ, Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun hX i ↦ ?_, fun hX t ↦ ?_⟩
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨t, rfl⟩ := hi
        dsimp only [s']
        split_ifs with h
        · rw [e.injective (Set.mem_range.mp h).choose_spec]
          exact hX _
        · exact absurd ⟨t, rfl⟩ h
      · dsimp only [s']
        split_ifs
        trivial
    · have ht := hX (e t)
      have hre : e t ∈ Set.range e := ⟨t, rfl⟩
      simp only [s', hre, ↓reduceDIte] at ht
      rwa [e.injective (Set.mem_range.mp hre).choose_spec] at ht
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  have hsub : ∏ i : Fin n, μ (s' i) = ∏ i ∈ Finset.univ.image e, μ (s' i) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnot : i ∉ Set.range e := by simpa [Finset.mem_image] using hi
    have hsp : s' i = Set.univ := by
      dsimp only [s']
      split_ifs
      rfl
    simp [hsp]
  rw [hsub, Finset.prod_image fun _ _ _ _ h ↦ e.injective h]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hre : e t ∈ Set.range e := ⟨t, rfl⟩
  simp only [s', hre, ↓reduceDIte]
  rw [e.injective (Set.mem_range.mp hre).choose_spec]

private lemma fin_ne_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (t : Fin m) : t ≠ t + 1 := by
  intro h
  have h01 : (0 : Fin m) = 1 := by simpa using congrArg (fun x : Fin m ↦ x - t) h
  have hv := congrArg Fin.val h01
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hm] at hv
  omega

private lemma fin_ne_add_two {m : ℕ} [NeZero m] (hm : 3 ≤ m) (t : Fin m) : t ≠ t + 2 := by
  intro h
  have h02 : (0 : Fin m) = 2 := by simpa using congrArg (fun x : Fin m ↦ x - t) h
  have hv := congrArg Fin.val h02
  simp [Nat.mod_eq_of_lt hm] at hv

private def walkEdge {n m : ℕ} [NeZero m] (hm : 2 ≤ m) (α : CircularPerm n m) (t : Fin m) :
    UpperPair n :=
  if h : α t < α (t + 1) then ⟨(α t, α (t + 1)), h⟩
  else ⟨(α (t + 1), α t), lt_of_le_of_ne (not_lt.mp h)
    fun heq ↦ fin_ne_add_one hm t (α.injective heq.symm)⟩

private lemma walkEdge_injective {n m : ℕ} [NeZero m] (hm : 3 ≤ m) (α : CircularPerm n m) :
    Function.Injective (walkEdge (by omega) α) := by
  intro t₁ t₂ h
  have hval := congrArg Subtype.val h
  dsimp [walkEdge] at hval
  split_ifs at hval with h1 h2 h2
  · exact α.injective (congrArg Prod.fst hval)
  · exact absurd (by
      have ha : t₁ = t₂ + 1 := α.injective (congrArg Prod.fst hval)
      have hb : t₁ + 1 = t₂ := α.injective (congrArg Prod.snd hval)
      have h2' : (1 : Fin m) + 1 = 2 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
      calc t₂ = t₁ + 1 := hb.symm
        _ = (t₂ + 1) + 1 := by rw [ha]
        _ = t₂ + 2 := by rw [add_assoc, h2']) (fin_ne_add_two hm t₂)
  · exact absurd (by
      have ha : t₁ + 1 = t₂ := α.injective (congrArg Prod.fst hval)
      have hb : t₁ = t₂ + 1 := α.injective (congrArg Prod.snd hval)
      have h2' : (1 : Fin m) + 1 = 2 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
      calc t₂ = t₁ + 1 := ha.symm
        _ = (t₂ + 1) + 1 := by rw [hb]
        _ = t₂ + 2 := by rw [add_assoc, h2']) (fin_ne_add_two hm t₂)
  · exact α.injective (congrArg Prod.snd hval)

private lemma edgeBit_walkEdge {n m : ℕ} [NeZero m] (hm : 2 ≤ m) (ω : EdgeConfig n)
    (α : CircularPerm n m) (t : Fin m) :
    edgeBit ω (α t) (α (t + 1)) = ω (walkEdge hm α t) := by
  dsimp [walkEdge]; split_ifs with h
  · exact edgeBit_lt ω h
  · exact edgeBit_gt ω (lt_of_le_of_ne (not_lt.mp h)
      fun heq ↦ fin_ne_add_one hm t (α.injective heq.symm))

private lemma integral_walkProd_circularPerm {d n k m : ℕ} (hm : 3 ≤ m) (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (X : Fin n → UnitAddTorus (Fin d)) (α : CircularPerm n m) :
    let _ : NeZero m := ⟨by omega⟩
    (∫ ω, (∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1)))
        ∂sgbmEdgeMeasure σ h_in h_out X) =
      ∏ t : Fin m,
        sgbmKernel F_in F_out (X (α t) - X (α (t + 1))) (σ (α t)) (σ (α (t + 1))) := by
  classical
  have : NeZero m := ⟨by omega⟩
  let E : Set (EdgeConfig n) := {ω | ∀ t : Fin m, ω (walkEdge (by omega) α t) = true}
  let s : UpperPair n → Set Bool := fun p ↦
    if p ∈ Set.range (walkEdge (by omega) α) then {true} else Set.univ
  have hE_eq : E = Set.univ.pi s := by
    ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun h p ↦ ?_, fun h t ↦ by have ht := h (walkEdge (by omega) α t); simpa [s] using ht⟩
    by_cases hp : p ∈ Set.range (walkEdge (by omega) α)
    · obtain ⟨t, ht⟩ := hp
      rw [← ht]
      dsimp only [s]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨t, rfl⟩ hnot, Set.mem_singleton_iff]
      exact h t
    · dsimp only [s]
      rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hp]
      trivial
  have hind : ∀ ω : EdgeConfig n,
      (∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1))) = E.indicator (fun _ ↦ (1 : ℝ)) ω :=
    fun ω ↦ by
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        exact Finset.prod_eq_one fun t _ ↦ by
          simp [adjMatrixOfEdges_apply, edgeBit_walkEdge (by omega) ω α t, hω t]
      · rw [Set.indicator_of_notMem hω]
        obtain ⟨t, ht⟩ : ∃ t : Fin m, ω (walkEdge (by omega) α t) ≠ true := by simpa [E] using hω
        exact Finset.prod_eq_zero (Finset.mem_univ t)
          (by simp [adjMatrixOfEdges_apply, edgeBit_walkEdge (by omega) ω α t, ht])
  simp_rw [hind]
  rw [integral_indicator (MeasurableSet.of_discrete (s := E)), setIntegral_const, smul_eq_mul,
    mul_one, hE_eq, MeasureTheory.measureReal_def, sgbmEdgeMeasure_def, Measure.pi_pi]
  have hsub :
      ∏ p : UpperPair n,
          ProbabilityTheory.bernoulliMeasure true false (sgbmEdgeProb σ h_in h_out X p) (s p) =
        ∏ p ∈ Finset.univ.image (walkEdge (by omega) α),
          ProbabilityTheory.bernoulliMeasure true false (sgbmEdgeProb σ h_in h_out X p) (s p) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    have hnot : p ∉ Set.range (walkEdge (by omega) α) := by simpa [Finset.mem_image] using hp
    have hsp : s p = Set.univ := by
      dsimp only [s]
      exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot
    simp [hsp]
  rw [hsub, ENNReal.toReal_prod, Finset.prod_image fun _ _ _ _ h ↦ walkEdge_injective hm α h]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hs : s (walkEdge (by omega) α t) = {true} := by simp [s]
  rw [hs, ← MeasureTheory.measureReal_def,
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by simp), sgbmEdgeProb_coe]
  dsimp [walkEdge]; split_ifs with hlt
  · rfl
  · rw [sgbmKernel_symm_comm, ← sgbmKernel_neg heven_in heven_out, neg_sub]

private lemma expected_walkProd_circularPerm {d n k m : ℕ} (hm : 3 ≤ m) (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (α : CircularPerm n m) :
    let _ : NeZero m := ⟨by omega⟩
    (∫ X : Fin n → UnitAddTorus (Fin d),
        ∫ ω, (∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1)))
          ∂sgbmEdgeMeasure σ h_in h_out X
        ∂sgbmVertexMeasure d n) =
      ∑' z : Fin d → ℤ,
        realFourierCoeff F_in z ^ (m - disagreeCount (fun t ↦ σ (α t))) *
          realFourierCoeff F_out z ^ disagreeCount (fun t ↦ σ (α t)) := by
  have : NeZero m := ⟨by omega⟩
  simp_rw [integral_walkProd_circularPerm hm σ h_in h_out heven_in heven_out _ α]
  let F_pat : Fin m → UnitAddTorus (Fin d) → ℝ := fun t u ↦
    if σ (α t) = σ (α (t + 1)) then F_in u else F_out u
  have hk_eq : ∀ (X : Fin n → UnitAddTorus (Fin d)) (t : Fin m),
      sgbmKernel F_in F_out (X (α t) - X (α (t + 1))) (σ (α t)) (σ (α (t + 1))) =
        F_pat t (X (α t) - X (α (t + 1))) := fun X t ↦ by
    by_cases h : σ (α t) = σ (α (t + 1)) <;> simp [F_pat, h]
  simp_rw [hk_eq]
  have hm_pat : ∀ t, Measurable (F_pat t) := fun t ↦ by
    by_cases h : σ (α t) = σ (α (t + 1)) <;> simp [F_pat, h, hm_in, hm_out]
  have hmp := measurePreserving_pi_comp_embedding (volume : Measure (UnitAddTorus (Fin d))) α
  have heq_int :
      (∫ X : Fin n → UnitAddTorus (Fin d),
          ∏ t : Fin m, F_pat t (X (α t) - X (α (t + 1))) ∂sgbmVertexMeasure d n) =
        cyclicTorusIntegral F_pat := by
    rw [sgbmVertexMeasure_def, cyclicTorusIntegral_eq_add_one]
    have hm_map : AEMeasurable (fun (X : Fin n → UnitAddTorus (Fin d)) t ↦ X (α t))
        (Measure.pi fun _ ↦ (volume : Measure (UnitAddTorus (Fin d)))) :=
      (Measurable.of_eval fun t ↦ measurable_pi_apply (α t)).aemeasurable
    have hm_prod : AEStronglyMeasurable
        (fun y : Fin m → UnitAddTorus (Fin d) ↦ ∏ t : Fin m, F_pat t (y t - y (t + 1)))
        (Measure.pi fun _ ↦ (volume : Measure (UnitAddTorus (Fin d)))) :=
      (Finset.measurable_prod _ fun t _ ↦
        (hm_pat t).comp ((measurable_pi_apply t).sub
          (measurable_pi_apply (t + 1)))).aestronglyMeasurable
    have hm_prod_map : AEStronglyMeasurable
        (fun y : Fin m → UnitAddTorus (Fin d) ↦ ∏ t : Fin m, F_pat t (y t - y (t + 1)))
        ((Measure.pi fun _ ↦ (volume : Measure (UnitAddTorus (Fin d)))).map
          fun (X : Fin n → UnitAddTorus (Fin d)) t ↦ X (α t)) := by
      rw [hmp.map_eq]; exact hm_prod
    have h_map := integral_map hm_map hm_prod_map
    rw [hmp.map_eq] at h_map
    exact h_map.symm
  have hb_pat : ∀ t x, |F_pat t x| ≤ (1 : ℝ) := fun t x ↦ by
    by_cases h : σ (α t) = σ (α (t + 1))
    · simp [F_pat, h, abs_of_nonneg (h_in x).1, (h_in x).2]
    · simp [F_pat, h, abs_of_nonneg (h_out x).1, (h_out x).2]
  have hev_pat : ∀ t x, F_pat t (-x) = F_pat t x := fun t x ↦ by
    by_cases h : σ (α t) = σ (α (t + 1)) <;> simp [F_pat, h, heven_in x, heven_out x]
  rw [heq_int, cyclicTorusIntegral_eq_tsum_realFourierCoeff (by omega) hm_pat hb_pat hev_pat]
  refine tsum_congr fun z ↦ ?_
  have hcoeff : ∀ t : Fin m,
      realFourierCoeff (F_pat t) z =
        if σ (α t) = σ (α (t + 1)) then realFourierCoeff F_in z else realFourierCoeff F_out z :=
    fun t ↦ by by_cases h : σ (α t) = σ (α (t + 1)) <;> simp [F_pat, h]
  simp_rw [hcoeff]; classical
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hmod : ∀ t : Fin m, (⟨(t.1 + 1) % m, Nat.mod_lt _ t.pos⟩ : Fin m) = t + 1 := fun t ↦ by
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
  have h1 := agreeCount_add_disagreeCount (fun t ↦ σ (α t))
  rw [agreeCount_def] at h1; simp_rw [hmod] at h1
  have h2 : (Finset.univ.filter fun t : Fin m ↦ ¬ (σ (α t) = σ (α (t + 1)))).card =
      disagreeCount (fun t ↦ σ (α t)) := by
    rw [disagreeCount_def]; simp_rw [hmod]
  rw [show (Finset.univ.filter fun t : Fin m ↦ σ (α t) = σ (α (t + 1))).card =
    m - disagreeCount (fun t ↦ σ (α t)) by omega, h2]

private lemma integrable_integral_walkProd {d n k m : ℕ} [NeZero m] (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (α : Fin m → Fin n) :
    let fWalk : EdgeConfig n → ℝ := fun ω ↦ ∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1))
    Integrable (fun X : Fin n → UnitAddTorus (Fin d) ↦
        ∫ ω, fWalk ω ∂sgbmEdgeMeasure σ h_in h_out X) (sgbmVertexMeasure d n) ∧
      ∀ X, (∫ ω, fWalk ω ∂sgbmEdgeMeasure σ h_in h_out X) ∈ Set.Icc (0 : ℝ) 1 := by
  intro fWalk
  have hIcc : ∀ X, (∫ ω, fWalk ω ∂sgbmEdgeMeasure σ h_in h_out X) ∈ Set.Icc (0 : ℝ) 1 := fun X ↦
    ⟨integral_nonneg fun ω ↦ Finset.prod_nonneg fun t _ ↦ (adjMatrixOfEdges_mem_Icc ω _ _).1,
      (integral_mono Integrable.of_finite (integrable_const 1) fun ω ↦
        Finset.prod_le_one₀ (fun t _ ↦ (adjMatrixOfEdges_mem_Icc ω _ _).1)
          fun t _ ↦ (adjMatrixOfEdges_mem_Icc ω _ _).2).trans_eq (by simp)⟩
  have hmeas : Measurable (fun X : Fin n → UnitAddTorus (Fin d) ↦
      ∫ ω, fWalk ω ∂sgbmEdgeMeasure σ h_in h_out X) := by
    have hsum : ∀ X, (∫ ω, fWalk ω ∂sgbmEdgeMeasure σ h_in h_out X) =
        ∑ ω : EdgeConfig n, (sgbmEdgeMeasure σ h_in h_out X).real {ω} * fWalk ω := fun X ↦ by
      rw [MeasureTheory.integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul]
    simp_rw [funext hsum]
    refine Finset.measurable_sum _ fun ω _ ↦ Measurable.mul_const ?_ _
    simp_rw [sgbmEdgeMeasure_singleton_real]
    refine Finset.measurable_prod _ fun p _ ↦ ?_
    have hsub := (@measurable_pi_apply (Fin n) (fun _ ↦ UnitAddTorus (Fin d)) _ p.1.1).sub
      (@measurable_pi_apply (Fin n) (fun _ ↦ UnitAddTorus (Fin d)) _ p.1.2)
    have hm : Measurable (fun X ↦ (sgbmEdgeProb σ h_in h_out X p : ℝ)) := by
      by_cases h : σ p.1.1 = σ p.1.2
      · simpa [sgbmEdgeProb_coe, h, Function.comp_def] using hm_in.comp hsub
      · simpa [sgbmEdgeProb_coe, h, Function.comp_def] using hm_out.comp hsub
    cases h : ω p
    · simpa [Pi.sub_def] using (measurable_const (a := (1 : ℝ))).sub hm
    · simpa using hm
  exact ⟨Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun X ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hIcc X).1]; exact (hIcc X).2), hIcc⟩

/-- **Expected spectral moment convergence**: for `k ≥ 2`, `m ≥ 3`,
even `[0, 1]`-valued measurable kernels `F_in, F_out`, and balanced assignments `σ`,
`E[μ_n(P_m)] → μ(P_m)` as `N → ∞` (`n = k * (N + 1)`). -/
theorem expectedSpectralMoment_tendsto {d k m : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N)) :
    let _ : NeZero k := ⟨by omega⟩
    Tendsto
      (fun N : ℕ ↦
        ∫ p, spectralMoment p.2 m ∂sgbmJointMeasure (σ N) hm_in hm_out h_in h_out)
      atTop (nhds (∫ t, t ^ m ∂limitingSpectralMeasure k F_in F_out)) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hm_nz : NeZero m := ⟨by omega⟩
  set a : (Fin d → ℤ) → ℝ := realFourierCoeff F_in
  set b : (Fin d → ℤ) → ℝ := realFourierCoeff F_out
  let L : ℝ := ∫ t, t ^ m ∂limitingSpectralMeasure k F_in F_out
  let S (p : ℕ) : ℝ := ∑' z : Fin d → ℤ, a z ^ (m - p) * b z ^ p
  have hS_sum : ∀ p ∈ Finset.range (m + 1),
      Summable (fun z : Fin d → ℤ ↦ a z ^ (m - p) * b z ^ p) := fun p hp ↦
    summable_realFourierCoeff_pow_mul_pow (by omega)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) hm_in hm_out h_in h_out
  let M₂ : ℝ := ∑' z : Fin d → ℤ, (a z ^ 2 + b z ^ 2)
  have hM₂_nn : 0 ≤ M₂ := tsum_nonneg fun z ↦ by positivity
  have hS_bd : ∀ p ∈ Finset.range (m + 1), |S p| ≤ M₂ := fun p hp ↦ by
    have hsum2 : Summable (fun z : Fin d → ℤ ↦ a z ^ 2 + b z ^ 2) :=
      (summable_sq_realFourierCoeff_of_mem_Icc hm_in h_in).add
        (summable_sq_realFourierCoeff_of_mem_Icc hm_out h_out)
    have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    exact (norm_tsum_le_tsum_norm (hS_sum p hp).norm).trans <|
      Summable.tsum_le_tsum (fun z ↦ by
        simpa only [Real.norm_eq_abs] using abs_realFourierCoeff_pow_mul_pow_le (by omega) hpm
          h_in h_out z) (hS_sum p hp).norm hsum2
  have hL_eq : L = ∑ p ∈ Finset.range (m + 1),
      ((Nat.choose m p : ℝ) * (((k - 1 : ℝ) ^ p + (-1 : ℝ) ^ p * (k - 1 : ℝ)) / (k : ℝ) ^ m)) *
        S p := by
    have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [show L = ∑' z : Fin d → ℤ, ∑ p ∈ Finset.range (m + 1),
        ((Nat.choose m p : ℝ) *
          (((k - 1 : ℝ) ^ p + (-1 : ℝ) ^ p * (k - 1 : ℝ)) / (k : ℝ) ^ m)) *
          (a z ^ (m - p) * b z ^ p) from ?_]
    · rw [Summable.tsum_finsetSum fun p hp ↦ (hS_sum p hp).mul_left _]
      exact Finset.sum_congr rfl fun p _ ↦ tsum_mul_left
    · rw [show L = ∫ t, t ^ m ∂limitingSpectralMeasure k F_in F_out from rfl,
        integral_pow_limitingSpectralMeasure hk (by omega) hm_in hm_out h_in h_out]
      refine tsum_congr fun z ↦ ?_
      have h1 : (a z + ((k - 1 : ℕ) : ℝ) * b z) ^ m = ∑ p ∈ Finset.range (m + 1),
          ((k - 1 : ℝ) * b z) ^ p * (a z ^ (m - p) * (Nat.choose m p : ℝ)) := by
        rw [add_comm (a z), hkm]
        simpa [mul_assoc] using add_pow ((k - 1 : ℝ) * b z) (a z) m
      have h2 : (a z - b z) ^ m = ∑ p ∈ Finset.range (m + 1),
          (-b z) ^ p * (a z ^ (m - p) * (Nat.choose m p : ℝ)) := by
        rw [sub_eq_add_neg, add_comm (a z)]
        simpa [mul_assoc] using add_pow (-b z) (a z) m
      rw [div_pow, div_pow, h1, h2, Finset.sum_div, Finset.sum_div, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hkm, mul_pow, show (-b z) ^ p = (-1 : ℝ) ^ p * b z ^ p by rw [← mul_pow]; simp]
      ring
  have hdiff_le : ∀ N : ℕ,
      |∫ p, spectralMoment p.2 m ∂sgbmJointMeasure (σ N) hm_in hm_out h_in h_out - L| ≤
        (m : ℝ) * ((m : ℝ) - 1) / (2 * ((k * (N + 1) : ℕ) : ℝ)) +
          (m + 1 : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((N + 1 : ℕ) : ℝ)) * M₂) := by
    intro N
    set n := k * (N + 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hint_X : ∀ α : Fin m → Fin n,
        Integrable (fun X ↦ ∫ ω, (∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1)))
          ∂sgbmEdgeMeasure (σ N) h_in h_out X) (sgbmVertexMeasure d n) :=
      fun α ↦ (integrable_integral_walkProd (σ N) hm_in hm_out h_in h_out α).1
    let g : (Fin m → Fin n) → ℝ := fun α ↦
      ∫ X, ∫ ω, (∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1)))
        ∂sgbmEdgeMeasure (σ N) h_in h_out X ∂sgbmVertexMeasure d n
    have hsplit :
        ∫ p, spectralMoment p.2 m ∂sgbmJointMeasure (σ N) hm_in hm_out h_in h_out =
          ((n : ℝ) ^ m)⁻¹ * ∑ α : Fin m → Fin n, g α := by
      rw [integral_sgbmJointMeasure (σ N) hm_in hm_out h_in h_out
        (integrable_spectralMoment_joint (by omega) (σ N) hm_in hm_out h_in h_out)]
      simp_rw [spectralMoment_apply, trace_pow_eq_sum_walk, integral_const_mul,
        integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      rw [integral_finsetSum _ fun α _ ↦ hint_X α]
    have hg_Icc : ∀ α, g α ∈ Set.Icc (0 : ℝ) 1 := fun α ↦
      ⟨integral_nonneg fun X ↦
          (integrable_integral_walkProd (σ N) hm_in hm_out h_in h_out α).2 X |>.1,
        (integral_mono (hint_X α) (integrable_const 1) fun X ↦
          (integrable_integral_walkProd (σ N) hm_in hm_out h_in h_out α).2 X |>.2).trans_eq
            (by simp)⟩
    let A_walks := Finset.univ.filter (fun α : Fin m → Fin n ↦ Function.Injective α)
    have hsum_A : ∑ α ∈ A_walks, g α = ∑ α : CircularPerm n m, g α := by
      symm
      exact Finset.sum_bij (fun α _ ↦ (α : Fin m → Fin n))
        (fun α _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.injective⟩)
        (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
        (fun α hα ↦ ⟨⟨α, (Finset.mem_filter.mp hα).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hcard_compl :
        (Finset.univ.filter (fun α : Fin m → Fin n ↦ ¬ Function.Injective α)).card =
          n ^ m - Fintype.card (CircularPerm n m) := by
      have hcard_A : A_walks.card = Fintype.card (CircularPerm n m) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr ⟨fun α ↦ ⟨α.1, (Finset.mem_filter.mp α.2).2⟩,
          fun α ↦ ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.injective⟩⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m → Fin n))) Function.Injective
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot
      change A_walks.card + _ = n ^ m at htot; omega
    have htail1 : |((n : ℝ) ^ m)⁻¹ * ∑ α : Fin m → Fin n, g α -
        ((n : ℝ) ^ m)⁻¹ * ∑ α : CircularPerm n m, g α| ≤
        (m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ)) := by
      rw [← mul_sub, abs_mul, abs_inv, abs_pow, abs_of_nonneg hn_pos.le, ← hsum_A,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun α : Fin m → Fin n ↦ Function.Injective α), add_sub_cancel_left]
      set F_bad := Finset.univ.filter (fun α : Fin m → Fin n ↦ ¬ Function.Injective α)
      have hnn : 0 ≤ ∑ α ∈ F_bad, g α := Finset.sum_nonneg fun α _ ↦ (hg_Icc α).1
      have hle : ∑ α ∈ F_bad, g α ≤ (m : ℝ) * ((m : ℝ) - 1) * (n : ℝ) ^ (m - 1) / 2 :=
        calc ∑ α ∈ F_bad, g α ≤ (F_bad.card : ℝ) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using
                Finset.sum_le_sum fun α _ ↦ (hg_Icc α).2
          _ = ((n ^ m - Fintype.card (CircularPerm n m) : ℕ) : ℝ) := by rw [hcard_compl]
          _ ≤ _ := by
              have hce : Fintype.card (CircularPerm n m) ≤ n ^ m := by
                rw [card_circularPerm]; exact Nat.descFactorial_le_pow n m
              rw [Nat.cast_sub hce, Nat.cast_pow]; exact pow_sub_card_circularPerm_le_real n m
      rw [abs_of_nonneg hnn]
      calc ((n : ℝ) ^ m)⁻¹ * ∑ α ∈ F_bad, g α
          ≤ ((n : ℝ) ^ m)⁻¹ * ((m : ℝ) * ((m : ℝ) - 1) * (n : ℝ) ^ (m - 1) / 2) := by gcongr
        _ = (m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ)) := by
            have hpow : (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
            rw [hpow]; have hpn : (n : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
            field_simp [hn_pos.ne', hpn]
    let C (p : ℕ) : Finset (CircularPerm n m) :=
      Finset.univ.filter fun α : CircularPerm n m ↦ agreeCount (fun t ↦ σ N (α t)) = m - p
    have hcirc : ((n : ℝ) ^ m)⁻¹ * ∑ α : CircularPerm n m, g α =
        ∑ p ∈ Finset.range (m + 1), ((n : ℝ) ^ m)⁻¹ * ((C p).card : ℝ) * S p := by
      have hfiber : (∑ α : CircularPerm n m, g α) =
          ∑ p ∈ Finset.range (m + 1),
            ∑ α ∈ Finset.univ.filter (fun α : CircularPerm n m ↦
              disagreeCount (fun t ↦ σ N (α t)) = p), g α := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1))
          (g := fun α : CircularPerm n m ↦ disagreeCount (fun t ↦ σ N (α t)))]
        intro α _; rw [Finset.mem_range, Nat.lt_succ_iff, disagreeCount_def]
        exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
      rw [hfiber, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have heq_f : (Finset.univ.filter fun α : CircularPerm n m ↦
            disagreeCount (fun t ↦ σ N (α t)) = p) = C p := by
        ext α; have hsum := agreeCount_add_disagreeCount (fun t ↦ σ N (α t))
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [heq_f, Finset.sum_congr rfl fun α _ ↦
        expected_walkProd_circularPerm hm (σ N) hm_in hm_out h_in h_out heven_in heven_out α]
      have heq_s : ∀ α ∈ C p, (∑' z : Fin d → ℤ,
            a z ^ (m - disagreeCount (fun t ↦ σ N (α t))) *
              b z ^ disagreeCount (fun t ↦ σ N (α t))) = S p := fun α hα ↦ by
        have hmem := (Finset.mem_filter.mp hα).2
        have hsum := agreeCount_add_disagreeCount (fun t ↦ σ N (α t))
        rw [show disagreeCount (fun t ↦ σ N (α t)) = p by omega]
      rw [Finset.sum_congr rfl heq_s, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have htail2 : |((n : ℝ) ^ m)⁻¹ * ∑ α : CircularPerm n m, g α - L| ≤
        (m + 1 : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((N + 1 : ℕ) : ℝ)) * M₂) := by
      rw [hcirc, hL_eq, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq (by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
      have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hcard_err := card_circularPerm_agreeCount_error_bound (by omega) hpm (by omega) (hσ N)
      have hn_eq : (n : ℝ) = (k : ℝ) * ((N + 1 : ℕ) : ℝ) := by simp [n, Nat.cast_mul]
      have hN_pow : ((N + 1 : ℕ) : ℝ) ^ m ≠ 0 := pow_ne_zero _ hN_pos.ne'
      have hk_pow : (k : ℝ) ^ m ≠ 0 := pow_ne_zero _ hk_pos.ne'
      have hfac :
          ((n : ℝ) ^ m)⁻¹ * ((C p).card : ℝ) * S p -
            (Nat.choose m p : ℝ) *
              (((k - 1 : ℝ) ^ p + (-1 : ℝ) ^ p * (k - 1 : ℝ)) / (k : ℝ) ^ m) * S p =
          ((n : ℝ) ^ m)⁻¹ * (((C p).card : ℝ) - ((N + 1 : ℕ) : ℝ) ^ m * (Nat.choose m p : ℝ) *
            ((k - 1 : ℝ) ^ p + (-1 : ℝ) ^ p * (k - 1 : ℝ))) * S p := by
        rw [hn_eq, mul_pow]; field_simp [hN_pow, hk_pow]
      rw [hfac, abs_mul, abs_mul, abs_inv, abs_pow, abs_of_nonneg hn_pos.le]
      have hprod1 :
          ((n : ℝ) ^ m)⁻¹ * |((C p).card : ℝ) - ((N + 1 : ℕ) : ℝ) ^ m * (Nat.choose m p : ℝ) *
            ((k - 1 : ℝ) ^ p + (-1 : ℝ) ^ p * (k - 1 : ℝ))| ≤
          (m : ℝ) * ((m : ℝ) - 1) / (2 * ((N + 1 : ℕ) : ℝ)) := by
        calc _ ≤ ((n : ℝ) ^ m)⁻¹ *
              ((k : ℝ) ^ m * ((m : ℝ) * ((m : ℝ) - 1) / 2) * ((N + 1 : ℕ) : ℝ) ^ (m - 1)) :=
                mul_le_mul_of_nonneg_left (by simpa [C, n] using hcard_err) (by positivity)
          _ = (m : ℝ) * ((m : ℝ) - 1) / (2 * ((N + 1 : ℕ) : ℝ)) := by
              have hpow : ((N + 1 : ℕ) : ℝ) ^ m =
                  ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (m - 1) := by
                conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              have hNp : ((N + 1 : ℕ) : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hN_pos.ne'
              rw [hn_eq, mul_pow, hpow]; field_simp [hk_pow, hNp, hN_pos.ne']
      have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        linarith
      exact mul_le_mul hprod1 (hS_bd p hp) (abs_nonneg _)
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hm1) (by positivity))
    rw [hsplit]
    exact (abs_sub_le _ (((n : ℝ) ^ m)⁻¹ * ∑ α : CircularPerm n m, g α) _).trans
      (add_le_add htail1 htail2)
  have hinv_lin : ∀ c : ℕ, 0 < c →
      Tendsto (fun N : ℕ ↦ ((c * (N + 1) : ℕ) : ℝ)⁻¹) atTop (nhds 0) := fun c hc ↦
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun N hN ↦
        (by omega : b ≤ N + 1).trans (Nat.le_mul_of_pos_left _ hc)⟩))
  have ht1 : Tendsto (fun N : ℕ ↦ (m : ℝ) * ((m : ℝ) - 1) / (2 * ((k * (N + 1) : ℕ) : ℝ)))
      atTop (nhds 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
      (hinv_lin k (by omega)).const_mul ((m : ℝ) * ((m : ℝ) - 1) / 2)
  have ht2 : Tendsto (fun N : ℕ ↦
      (m + 1 : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((N + 1 : ℕ) : ℝ)) * M₂))
      atTop (nhds 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
      (hinv_lin 1 one_pos).const_mul ((m + 1 : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) / 2 * M₂))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ by simpa [Real.norm_eq_abs] using hdiff_le N) (by simpa using ht1.add ht2)

private lemma integral_adjMatrixOfEdges_const_half {d n : ℕ}
    (σ : Fin n → Fin 2) (hF : ∀ _x : UnitAddTorus (Fin d), (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → UnitAddTorus (Fin d)) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, adjMatrixOfEdges ω i j ∂sgbmEdgeMeasure σ hF hF X = (1 / 2 : ℝ) := by
  classical
  let e : UpperPair n :=
    if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩
  have he : ∀ ω : EdgeConfig n, edgeBit ω i j = ω e := fun ω ↦ by
    dsimp [e]; split_ifs with h
    · exact edgeBit_lt ω h
    · exact edgeBit_gt ω (lt_of_le_of_ne (not_lt.mp h) hij.symm)
  let E : Set (EdgeConfig n) := {ω | ω e = true}
  have hE_eq : E = Set.univ.pi (fun p : UpperPair n ↦ if p = e then {true} else Set.univ) := by
    ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun h p ↦ ?_, fun h ↦ by simpa using h e⟩
    by_cases hp : p = e
    · subst hp; simpa using h
    · simp [hp]
  have hind : ∀ ω : EdgeConfig n, adjMatrixOfEdges ω i j = E.indicator (fun _ ↦ (1 : ℝ)) ω :=
    fun ω ↦ by
      by_cases hω : ω ∈ E
      · have hω' : ω e = true := hω
        simp [adjMatrixOfEdges_apply, he ω, E, hω']
      · have hω' : ω e = false := Bool.eq_false_iff.mpr hω
        simp [adjMatrixOfEdges_apply, he ω, E, hω']
  simp_rw [hind]
  rw [integral_indicator (MeasurableSet.of_discrete (s := E)), setIntegral_const, smul_eq_mul,
    mul_one, hE_eq, MeasureTheory.measureReal_def, sgbmEdgeMeasure_def, Measure.pi_pi]
  have hprod : ∏ p : UpperPair n, ProbabilityTheory.bernoulliMeasure true false
        (sgbmEdgeProb σ hF hF X p) (if p = e then {true} else Set.univ) =
      ProbabilityTheory.bernoulliMeasure true false (sgbmEdgeProb σ hF hF X e) {true} :=
    Finset.prod_eq_single e (fun p _ hpe ↦ by simp [hpe])
      (fun hne ↦ absurd (Finset.mem_univ e) hne) |>.trans (by simp)
  rw [hprod, ← MeasureTheory.measureReal_def,
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by simp), sgbmEdgeProb_coe]
  by_cases hc : σ e.1.1 = σ e.1.2 <;> simp [hc]

/-- **Erratum (`main.tex:492, 518`)**: at `m = 2`, `E[μ_n(P_2)]` does not converge to `μ(P_2)`
for a constant non-`{0, 1}` SGBM kernel `F_in = F_out = 1 / 2`: `E[μ_n(P_2)] → 1 / 2`, whereas
`μ(P_2) = 1 / 4`. -/
theorem errata_eq492_moment2_fails :
    let F : UnitAddTorus (Fin 1) → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let hm : Measurable F := measurable_const
    let hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by norm_num
    let σ : ∀ N : ℕ, Fin (2 * (N + 1)) → Fin 2 :=
      fun N ↦ canonicalAssignment 2 (N + 1) (Nat.succ_pos N)
    Tendsto
      (fun N : ℕ ↦
        ∫ p, spectralMoment p.2 2 ∂sgbmJointMeasure (σ N) hm hm hF hF)
      atTop (nhds (1 / 2 : ℝ)) ∧
    ∫ t, t ^ 2 ∂limitingSpectralMeasure 2 F F = (1 / 4 : ℝ) := by
  intro F hm hF σ
  refine ⟨?_, ?_⟩
  · have heval : ∀ N : ℕ,
        (∫ p, spectralMoment p.2 2 ∂sgbmJointMeasure (σ N) hm hm hF hF) =
          (1 - 1 / ((2 * (N + 1) : ℕ) : ℝ)) * (1 / 2 : ℝ) := fun N ↦ by
      set n := 2 * (N + 1)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have htr : ∀ ω : EdgeConfig n,
          (adjMatrixOfEdges ω ^ 2).trace = ∑ i : Fin n, ∑ j : Fin n, adjMatrixOfEdges ω i j :=
        fun ω ↦ by
          rw [pow_two, Matrix.trace]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.diag_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show adjMatrixOfEdges ω j i = adjMatrixOfEdges ω i j by
            simp [adjMatrixOfEdges_apply, edgeBit_symm]]
          rcases adjMatrixOfEdges_mem_zero_one ω i j with hval | hval <;> rw [hval] <;> ring
      rw [integral_sgbmJointMeasure (σ N) hm hm hF hF
        (integrable_spectralMoment_joint (by decide) (σ N) hm hm hF hF)]
      simp_rw [spectralMoment_apply, htr, integral_const_mul,
        integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      have hinner : ∀ X : Fin n → UnitAddTorus (Fin 1),
          (∑ i : Fin n, ∑ j : Fin n, ∫ ω, adjMatrixOfEdges ω i j ∂sgbmEdgeMeasure (σ N) hF hF X) =
            ((n : ℝ) * ((n : ℝ) - 1)) * (1 / 2 : ℝ) := fun X ↦ by
        have hrow : ∀ i : Fin n,
            (∑ j : Fin n, ∫ ω, adjMatrixOfEdges ω i j ∂sgbmEdgeMeasure (σ N) hF hF X) =
              ((n : ℝ) - 1) * (1 / 2 : ℝ) := fun i ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hii : ∫ ω, adjMatrixOfEdges ω i i ∂sgbmEdgeMeasure (σ N) hF hF X = 0 := by simp
          have hrest : ∑ j ∈ Finset.univ.erase i,
              ∫ ω, adjMatrixOfEdges ω i j ∂sgbmEdgeMeasure (σ N) hF hF X =
              ∑ _j ∈ Finset.univ.erase i, (1 / 2 : ℝ) :=
            Finset.sum_congr rfl fun j hj ↦
              integral_adjMatrixOfEdges_const_half (σ N) hF X (Finset.ne_of_mem_erase hj).symm
          rw [hii, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      simp_rw [hinner, integral_const, smul_eq_mul, probReal_univ, one_mul]
      field_simp [hn0]; ring
    simp_rw [heval]
    have hinv : Tendsto (fun N : ℕ ↦ ((2 * (N + 1) : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun N hN ↦ by omega⟩))
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (1 / 2 : ℝ)
  · rw [integral_pow_limitingSpectralMeasure (by decide) (by decide) hm hm hF hF]
    have hF_coeff : ∀ z : Fin 1 → ℤ,
        realFourierCoeff F z = if z = 0 then (1 / 2 : ℝ) else 0 :=
      fun z ↦ realFourierCoeff_const_eq_ite 1 (1 / 2 : ℝ) z
    have hterm : ∀ z : Fin 1 → ℤ,
        ((realFourierCoeff F z + ((2 - 1 : ℕ) : ℝ) * realFourierCoeff F z) / ((2 : ℕ) : ℝ)) ^ 2 +
          ((2 - 1 : ℕ) : ℝ) *
            ((realFourierCoeff F z - realFourierCoeff F z) / ((2 : ℕ) : ℝ)) ^ 2 =
        if z = 0 then (1 / 4 : ℝ) else 0 := fun z ↦ by
      rw [hF_coeff z]
      by_cases hz : z = 0 <;> simp [hz]
      norm_num
    simp_rw [hterm, tsum_ite_eq]

end ExpectedSpectralMoments

end Papers.arxiv_2508_00893
