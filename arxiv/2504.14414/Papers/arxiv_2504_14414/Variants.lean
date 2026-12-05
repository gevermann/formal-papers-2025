module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "A Smooth Analytical
   Approximation of the Prime Characteristic Function", arXiv:2504.14414 (v1),
   https://arxiv.org/abs/2504.14414v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14414.Defs
public import Papers.arxiv_2504_14414.Kernels
public import Papers.arxiv_2504_14414.BellFunctions

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Summed, Reduced, and Smoothed Variants of Semenov's Prime Indicator

Formalization of the summed triple-integral variant, synchronized 1D reduction, continuous-divisor
smoothed variants (instantiated for localized Gaussian and compactly supported bump bell profiles),
and Fubini integral reordering from Stanislav Semenov, *A Smooth Analytical Approximation of the
Prime Characteristic Function* (`arXiv:2504.14414v1`). All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2504_14414.summedPrimeIndicator`,
  `Papers.arxiv_2504_14414.summedPrimeIndicator_asymptotic_separation`: summed triple-integral
  variant and asymptotic prime/composite separation for `n ≥ 3`.
- `Papers.arxiv_2504_14414.reducedPrimeIndicator`,
  `Papers.arxiv_2504_14414.quarticBump`, `Papers.arxiv_2504_14414.reducedRatio_eq`:
  synchronized 1D reduction, quartic bump, and ratio decomposition identity.
- `Papers.arxiv_2504_14414.smoothedPrimeIndicator`,
  `Papers.arxiv_2504_14414.smoothedPrimeIndicator1D`,
  `Papers.arxiv_2504_14414.smoothedPrimeIndicator_contDiffOn`,
  `Papers.arxiv_2504_14414.smoothedPrimeIndicator_gaussian_contDiffOn`,
  `Papers.arxiv_2504_14414.smoothedPrimeIndicator_bump_contDiffOn`,
  `Papers.arxiv_2504_14414.smoothedPrimeIndicator1D_eq_reordered`: continuous-divisor smoothed
  variants, `C^∞` regularity on `(2, ∞)` (including Gaussian and bump localizations), and Fubini
  integral reordering.

## Source correspondence

- `main.tex:509-563` (Section 3.1): `summedPrimeIndicator` and limit/separation theorems.
- `main.tex:565-664` (Section 3.2): `reducedPrimeIndicator`, `reducedRatio_eq`, `quarticBump`.
- `main.tex:716-782` (Sections 3.4–3.5): `smoothedPrimeIndicator`, `smoothedPrimeIndicator1D`,
  and instantiations for the Section 3.3 bell localizations.
- `main.tex:783-809` (Section 4.1): `smoothedPrimeIndicator1D_eq_reordered`.
-/

namespace Papers.arxiv_2504_14414

open Filter MeasureTheory Set Topology

public section

/-! ### Section 3.1: Summed Integral Variant -/

/-- The summed triple-integral variant of Semenov's prime indicator. -/
noncomputable def summedPrimeIndicator (φ : ℝ × ℝ × ℝ → ℝ) (K : ℝ → ℕ → ℝ → ℝ)
    (δ ε : ℝ) (p n : ℕ) : ℝ :=
  ((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n,
    ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      φ (t, u, v) * K ε p (((n : ℝ) + δ * bumpPsi t) / ((m : ℝ) + δ * bumpPsi v))

theorem summedPrimeIndicator_eq (φ : ℝ × ℝ × ℝ → ℝ) (K : ℝ → ℕ → ℝ → ℝ) (δ ε : ℝ) (p n : ℕ) :
    summedPrimeIndicator φ K δ ε p n = ((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n,
      ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        φ (t, u, v) * K ε p (((n : ℝ) + δ * bumpPsi t) / ((m : ℝ) + δ * bumpPsi v)) := by
  unfold summedPrimeIndicator; rfl

private theorem tendsto_sum_finset {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert _ _ hi ih =>
    simpa only [Finset.sum_insert hi] using (hf _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuousOn_ratio_pair_cube {x m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ (x + δ * bumpPsi q.1) / (m + δ * bumpPsi q.2.2))
      unitCube :=
  ContinuousOn.div
    (Continuous.continuousOn
      (continuous_const.add (continuous_const.mul (continuous_bumpPsi.comp continuous_fst))))
    (Continuous.continuousOn (continuous_const.add (continuous_const.mul
      (continuous_bumpPsi.comp (continuous_snd.comp continuous_snd)))))
    fun q _ ↦ by have := mul_nonneg hδ (bumpPsi_nonneg q.2.2); linarith

private theorem pairTripleIntegral_eq_cubeMeasure {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    {ε : ℝ} {p : ℕ} {x m δ : ℝ} (hφ : ContinuousOn φ unitCube) (hK : Continuous (K ε p))
    (hm : 0 < m) (hδ : 0 ≤ δ) :
    (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      φ (t, u, v) * K ε p ((x + δ * bumpPsi t) / (m + δ * bumpPsi v))) =
      ∫ q, φ q * K ε p ((x + δ * bumpPsi q.1) / (m + δ * bumpPsi q.2.2)) ∂cubeMeasure :=
  (integral_cubeMeasure_eq_triple
    (hφ.mul (hK.comp_continuousOn (continuousOn_ratio_pair_cube hm hδ)))).symm

private theorem pairTripleIntegral_mem_Icc {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    {p : ℕ} (hp : 1 ≤ p) {x m : ℝ} (hm : 0 < m) :
    (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      φ (t, u, v) * K ε p ((x + δ * bumpPsi t) / (m + δ * bumpPsi v))) ∈ Icc (0 : ℝ) 1 := by
  rw [pairTripleIntegral_eq_cubeMeasure hφ.continuousOn (hK.continuous hε hp) hm hδ]
  refine ⟨integral_nonneg_of_ae (ae_mem_cubeMeasure.mono fun q hq ↦
    mul_nonneg (hφ.nonneg hq) (hK.nonneg hε hp _)),
    (integral_mono_ae (integrable_cubeMeasure_of_continuousOn (hφ.continuousOn.mul
      ((hK.continuous hε hp).comp_continuousOn (continuousOn_ratio_pair_cube hm hδ))))
    hφ.integrable_cubeMeasure (ae_mem_cubeMeasure.mono fun q hq ↦
      mul_le_of_le_one_right (hφ.nonneg hq) (hK.le_one hε hp _))).trans_eq
    hφ.cubeMeasure_integral_eq_one⟩

private theorem average_ico_mem_Icc {n : ℕ} (hn : 3 ≤ n) {g : ℕ → ℝ}
    (hg : ∀ m ∈ Finset.Ico 2 n, g m ∈ Icc (0 : ℝ) 1) :
    ((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n, g m ∈ Icc (0 : ℝ) 1 := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < n))
  refine ⟨mul_nonneg (inv_nonneg.mpr hn2.le) (Finset.sum_nonneg fun m hm ↦ (hg m hm).1), ?_⟩
  rw [← div_eq_inv_mul, div_le_one hn2]
  exact (Finset.sum_le_sum fun m hm ↦ (hg m hm).2).trans_eq (by
    simp [Nat.card_Ico, Nat.cast_sub (by omega : 2 ≤ n)])

/-- For `n ≥ 3` and admissible `φ, K`, `summedPrimeIndicator φ K δ ε p n ∈ [0, 1]`. -/
theorem summedPrimeIndicator_mem_Icc {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 3 ≤ n) :
    summedPrimeIndicator φ K δ ε p n ∈ Icc (0 : ℝ) 1 := by
  rw [summedPrimeIndicator_eq]
  exact average_ico_mem_Icc hn fun m hm ↦ pairTripleIntegral_mem_Icc hφ hK hδ.le hε hp
    (Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hm).1; omega))

private theorem tendsto_ratio_delta_zero {K : ℝ → ℕ → ℝ → ℝ} {ε a b : ℝ} {p : ℕ}
    (hK : Continuous (K ε p)) (hb : 0 < b) (c₁ c₂ : ℝ) :
    Tendsto (fun δ : ℝ ↦ K ε p ((a + δ * c₁) / (b + δ * c₂))) (𝓝[>] 0) (𝓝 (K ε p (a / b))) := by
  have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun δ : ℝ ↦ a + δ * c₁) (𝓝[>] 0) (𝓝 a) := by
    simpa using tendsto_const_nhds.add (hid.mul_const c₁)
  have h2 : Tendsto (fun δ : ℝ ↦ b + δ * c₂) (𝓝[>] 0) (𝓝 b) := by
    simpa using tendsto_const_nhds.add (hid.mul_const c₂)
  exact hK.continuousAt.tendsto.comp (h1.div h2 hb.ne')

/-- As `δ → 0⁺`, `summedPrimeIndicator φ K δ ε p n` converges to the uniform average of
`K ε p (n / m)` over `2 ≤ m < n`. -/
theorem summedPrimeIndicator_tendsto_delta_zero {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K) {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : 1 ≤ p) (n : ℕ) :
    Tendsto (fun δ ↦ summedPrimeIndicator φ K δ ε p n) (𝓝[>] 0)
      (𝓝 (((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n, K ε p ((n : ℝ) / (m : ℝ)))) := by
  simp_rw [summedPrimeIndicator_eq]
  refine Tendsto.const_mul _ (tendsto_sum_finset _ fun m hm ↦ ?_)
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hm).1; omega)
  rw [show K ε p ((n : ℝ) / (m : ℝ)) = ∫ q, φ q * K ε p ((n : ℝ) / (m : ℝ)) ∂cubeMeasure from by
    rw [integral_mul_const, hφ.cubeMeasure_integral_eq_one, one_mul]]
  exact Tendsto.congr' (eventually_nhdsWithin_of_forall fun _ hδ ↦
      (pairTripleIntegral_eq_cubeMeasure hφ.continuousOn (hK.continuous hε hp) hm_pos hδ.le).symm)
    (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖φ q‖)
      (eventually_nhdsWithin_of_forall fun _ hδ ↦ (integrable_cubeMeasure_of_continuousOn
        (hφ.continuousOn.mul ((hK.continuous hε hp).comp_continuousOn
          (continuousOn_ratio_pair_cube hm_pos hδ.le)))).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun _ _ ↦ ae_mem_cubeMeasure.mono fun q hq ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.nonneg hq),
          abs_of_nonneg (hK.nonneg hε hp _), Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg hq)]
        exact mul_le_of_le_one_right (hφ.nonneg hq) (hK.le_one hε hp _))
      hφ.integrable_cubeMeasure.norm (ae_of_all _ fun q ↦ tendsto_const_nhds.mul
        (tendsto_ratio_delta_zero (hK.continuous hε hp) hm_pos (bumpPsi q.1) (bumpPsi q.2.2))))

private theorem discreteKernelAverage_tendsto_eps_zero {K : ℝ → ℕ → ℝ → ℝ}
    (hK : IsAdmissibleKernel K) {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun ε ↦ ((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n, K ε p ((n : ℝ) / (m : ℝ)))
      (𝓝[>] 0) (𝓝 ((((Finset.Ico 2 n).filter (fun m ↦ ¬ m ∣ n)).card : ℝ) / ((n : ℝ) - 2))) := by
  have hsum_eq : ((((Finset.Ico 2 n).filter (fun m ↦ ¬ m ∣ n)).card : ℝ) / ((n : ℝ) - 2)) =
      ((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n, (if m ∣ n then (0 : ℝ) else 1) := by
    rw [div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp)
  rw [hsum_eq]
  refine Tendsto.const_mul _ (tendsto_sum_finset _ fun m hm ↦ ?_)
  have hm_pos : 0 < m := by have := (Finset.mem_Ico.mp hm).1; omega
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  by_cases hdvd : m ∣ n
  · simp only [hdvd, ↓reduceIte]; rcases hdvd with ⟨k, hk⟩
    exact (show (n : ℝ) / (m : ℝ) = ((k : ℤ) : ℝ) from by
      rw [hk, Nat.cast_mul, mul_div_cancel_left₀ _ hm_ne]; norm_cast) ▸ hK.tendsto_int k hp
  · simp only [hdvd, ↓reduceIte]
    refine hK.tendsto_not_int (fun k hk ↦ ?_) hp
    have hk_pos : 0 < k := Int.cast_pos.mp (hk ▸ (by positivity : (0 : ℝ) < (n : ℝ) / (m : ℝ)))
    have hmul : (n : ℝ) = ((k.toNat : ℕ) : ℝ) * (m : ℝ) := by
      rw [← show (k : ℝ) = (k.toNat : ℝ) from by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hk_pos.le],
        ← hk, div_mul_cancel₀ _ hm_ne]
    exact hdvd ⟨k.toNat, Nat.cast_injective (R := ℝ) (by push_cast; linarith)⟩

/-- As `ε → 0⁺`, the `δ → 0⁺` limit of `summedPrimeIndicator` converges to the fraction of
integers `m ∈ {2, ..., n - 1}` not dividing `n`. -/
theorem summedPrimeIndicator_limit_eps_zero {K : ℝ → ℕ → ℝ → ℝ}
    (hK : IsAdmissibleKernel K) {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun ε ↦ ((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n, K ε p ((n : ℝ) / (m : ℝ)))
      (𝓝[>] 0) (𝓝 ((((Finset.Ico 2 n).filter (fun m ↦ ¬ m ∣ n)).card : ℝ) / ((n : ℝ) - 2))) :=
  discreteKernelAverage_tendsto_eps_zero hK hp hn

/-- For odd prime `n ≥ 3`, the limiting non-divisor fraction equals `1`. -/
theorem summedLimitRatio_eq_one_of_prime {n : ℕ} (hn : 3 ≤ n) (hprime : n.Prime) :
    (((Finset.Ico 2 n).filter (fun m ↦ ¬ m ∣ n)).card : ℝ) / ((n : ℝ) - 2) = 1 := by
  have hfilt : (Finset.Ico 2 n).filter (fun m ↦ ¬ m ∣ n) = Finset.Ico 2 n := by
    rw [Finset.filter_eq_self]; intro m hm hdvd; rcases Finset.mem_Ico.mp hm with ⟨hm2, hmn⟩
    rcases hprime.eq_one_or_self_of_dvd m hdvd with rfl | rfl <;> omega
  rw [hfilt, Nat.card_Ico, Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_self (by linarith)

/-- For composite `n ≥ 3`, the limiting non-divisor fraction is strictly less than `1`. -/
theorem summedLimitRatio_lt_one_of_not_prime {n : ℕ} (hn : 3 ≤ n) (hcomp : ¬ n.Prime) :
    (((Finset.Ico 2 n).filter (fun m ↦ ¬ m ∣ n)).card : ℝ) / ((n : ℝ) - 2) < 1 := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < n))
  have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hssub : (Finset.Ico 2 n).filter (fun m ↦ ¬ m ∣ n) ⊂ Finset.Ico 2 n := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    have hmem : n.minFac ∈ Finset.Ico 2 n := Finset.mem_Ico.mpr
      ⟨hmin_p.two_le, lt_of_le_of_ne (Nat.minFac_le (by omega)) fun h ↦ hcomp (h ▸ hmin_p)⟩
    rw [← heq] at hmem; exact (Finset.mem_filter.mp hmem).2 (Nat.minFac_dvd n)
  rw [div_lt_one hn2]
  have hrc : (((Finset.Ico 2 n).filter (fun m ↦ ¬ m ∣ n)).card : ℝ) < ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [Nat.card_Ico] using Finset.card_lt_card hssub)
  rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at hrc

/-- For `n ≥ 4`, the limiting non-divisor fraction is strictly positive. -/
theorem summedLimitRatio_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < (((Finset.Ico 2 n).filter (fun m ↦ ¬ m ∣ n)).card : ℝ) / ((n : ℝ) - 2) := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < n))
  have hndvd : ¬ (n - 1) ∣ n := fun hdvd ↦ by
    have heq : (n - 1) + 1 = n := by omega
    have hle : n - 1 ≤ 1 := Nat.le_of_dvd one_pos ((Nat.dvd_add_right dvd_rfl).mp (heq ▸ hdvd))
    omega
  have hpos : 0 < ((Finset.Ico 2 n).filter (fun m ↦ ¬ m ∣ n)).card := Finset.card_pos.mpr
    ⟨n - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hndvd⟩⟩
  exact div_pos (by exact_mod_cast hpos) hn2

/-- For prime `n ≥ 3`, the `ε → 0⁺` limit of the `δ → 0⁺` limit of `summedPrimeIndicator` is `1`. -/
theorem summedPrimeIndicator_limit_eps_zero_prime {K : ℝ → ℕ → ℝ → ℝ}
    (hK : IsAdmissibleKernel K) {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 3 ≤ n) (hprime : n.Prime) :
    Tendsto (fun ε ↦ ((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n, K ε p ((n : ℝ) / (m : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  simpa [summedLimitRatio_eq_one_of_prime hn hprime] using
    summedPrimeIndicator_limit_eps_zero hK hp hn

private theorem asymptotic_separation_of_tendsto {K : ℝ → ℕ → ℝ → ℝ}
    (hK : IsAdmissibleKernel K) {p : ℕ} (hp : 1 ≤ p) {n m : ℕ} (hn : n.Prime) (hn3 : 3 ≤ n)
    (hm4 : 4 ≤ m) (hm : ¬ m.Prime) {F : ℝ → ℝ → ℕ → ℝ}
    (htend : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 3 ≤ k →
      Tendsto (fun δ ↦ F δ ε k) (𝓝[>] 0)
        (𝓝 (((k : ℝ) - 2)⁻¹ * ∑ j ∈ Finset.Ico 2 k, K ε p ((k : ℝ) / (j : ℝ))))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), F δ ε m < F δ ε n := by
  let L : ℕ → ℝ := fun k ↦
    (((Finset.Ico 2 k).filter (fun j ↦ ¬ j ∣ k)).card : ℝ) / ((k : ℝ) - 2)
  let S : ℕ → ℝ → ℝ := fun k ε ↦
    ((k : ℝ) - 2)⁻¹ * ∑ j ∈ Finset.Ico 2 k, K ε p ((k : ℝ) / (j : ℝ))
  have hLm : L m < 1 := summedLimitRatio_lt_one_of_not_prime (by omega) hm
  filter_upwards [self_mem_nhdsWithin,
    (discreteKernelAverage_tendsto_eps_zero hK hp (by omega : 3 ≤ m)).eventually
      (gt_mem_nhds (by linarith : L m < (L m + 1) / 2)),
    (summedPrimeIndicator_limit_eps_zero_prime hK hp hn3 hn).eventually
      (lt_mem_nhds (by linarith : (L m + 1) / 2 < 1))] with ε hε hSm hSn
  have hS : S m ε < S n ε := hSm.trans hSn
  filter_upwards
    [(htend ε hε m (by omega)).eventually
      (gt_mem_nhds (by linarith : S m ε < (S m ε + S n ε) / 2)),
     (htend ε hε n hn3).eventually
      (lt_mem_nhds (by linarith : (S m ε + S n ε) / 2 < S n ε))] with δ hm_lt hn_gt
  exact hm_lt.trans hn_gt

/-- Asymptotic prime/composite separation for `summedPrimeIndicator`. -/
theorem summedPrimeIndicator_asymptotic_separation {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K) {p : ℕ} (hp : 1 ≤ p)
    {n m : ℕ} (hn : n.Prime) (hn3 : 3 ≤ n) (hm4 : 4 ≤ m) (hm : ¬ m.Prime) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      summedPrimeIndicator φ K δ ε p m < summedPrimeIndicator φ K δ ε p n :=
  asymptotic_separation_of_tendsto hK hp hn hn3 hm4 hm
    fun _ hε k _ ↦ summedPrimeIndicator_tendsto_delta_zero hφ hK hε hp k

/-! ### Section 3.2: Reduced One-Dimensional Variant -/

/-- The synchronized one-dimensional reduced prime indicator. -/
noncomputable def reducedPrimeIndicator (K : ℝ → ℕ → ℝ → ℝ) (δ ε : ℝ) (p n : ℕ) : ℝ :=
  ((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n,
    ∫ t in (0 : ℝ)..1, K ε p (((n : ℝ) + δ * bumpPsi t) / ((m : ℝ) + δ * bumpPsi t))

theorem reducedPrimeIndicator_eq (K : ℝ → ℕ → ℝ → ℝ) (δ ε : ℝ) (p n : ℕ) :
    reducedPrimeIndicator K δ ε p n = ((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n,
      ∫ t in (0 : ℝ)..1, K ε p (((n : ℝ) + δ * bumpPsi t) / ((m : ℝ) + δ * bumpPsi t)) := by
  unfold reducedPrimeIndicator; rfl

/-- Ratio decomposition identity for the synchronized one-dimensional path. -/
theorem reducedRatio_eq {n m δ t : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ) :
    (n + δ * bumpPsi t) / (m + δ * bumpPsi t) =
      n / m + (δ / m) * (bumpPsi t * (m - n) / (m + δ * bumpPsi t)) := by
  have hden : 0 < m + δ * bumpPsi t := by have := mul_nonneg hδ (bumpPsi_nonneg t); linarith
  field_simp [hm.ne', hden.ne']; ring

/-- The quartic bump function `t^2 (1 - t)^2`. -/
@[expose] def quarticBump (t : ℝ) : ℝ := t ^ 2 * (1 - t) ^ 2

theorem quarticBump_eq (t : ℝ) : quarticBump t = t ^ 2 * (1 - t) ^ 2 := rfl
@[simp] theorem quarticBump_zero : quarticBump 0 = 0 := by simp [quarticBump]
@[simp] theorem quarticBump_one : quarticBump 1 = 0 := by simp [quarticBump]
theorem quarticBump_nonneg (t : ℝ) : 0 ≤ quarticBump t := mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `quarticBump` is `C^∞` on `ℝ`. -/
theorem contDiff_quarticBump : ContDiff ℝ (⊤ : ℕ∞) quarticBump := by
  unfold quarticBump; exact (contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)

private theorem continuous_ratio_1d {x m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ) :
    Continuous (fun t : ℝ ↦ (x + δ * bumpPsi t) / (m + δ * bumpPsi t)) :=
  Continuous.div (continuous_const.add (continuous_const.mul continuous_bumpPsi))
    (continuous_const.add (continuous_const.mul continuous_bumpPsi)) fun t ↦
      ne_of_gt (by have := mul_nonneg hδ (bumpPsi_nonneg t); linarith)

private theorem reducedIntegral_mem_Icc {K : ℝ → ℕ → ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) {x m : ℝ} (hm : 0 < m) :
    (∫ t in (0 : ℝ)..1, K ε p ((x + δ * bumpPsi t) / (m + δ * bumpPsi t))) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hK.nonneg hε hp _, ?_⟩
  simpa using intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    (((hK.continuous hε hp).comp (continuous_ratio_1d hm hδ)).intervalIntegrable 0 1)
    (intervalIntegrable_const (μ := volume)) (fun t _ ↦ hK.le_one hε hp _)

/-- For `n ≥ 3` and admissible `K`, `reducedPrimeIndicator K δ ε p n ∈ [0, 1]`. -/
theorem reducedPrimeIndicator_mem_Icc {K : ℝ → ℕ → ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 3 ≤ n) :
    reducedPrimeIndicator K δ ε p n ∈ Icc (0 : ℝ) 1 := by
  rw [reducedPrimeIndicator_eq]
  exact average_ico_mem_Icc hn fun m hm ↦ reducedIntegral_mem_Icc hK hδ.le hε hp
    (Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hm).1; omega))

/-- As `δ → 0⁺`, `reducedPrimeIndicator K δ ε p n` converges to the same discrete average of
`K ε p (n / m)` over `2 ≤ m < n`. -/
theorem reducedPrimeIndicator_tendsto_delta_zero {K : ℝ → ℕ → ℝ → ℝ}
    (hK : IsAdmissibleKernel K) {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    Tendsto (fun δ ↦ reducedPrimeIndicator K δ ε p n) (𝓝[>] 0)
      (𝓝 (((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n, K ε p ((n : ℝ) / (m : ℝ)))) := by
  simp_rw [reducedPrimeIndicator_eq]
  refine Tendsto.const_mul _ (tendsto_sum_finset _ fun m hm ↦ ?_)
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hm).1; omega)
  simp_rw [intervalIntegral_zero_one_eq_unitIntervalMeasure]
  rw [show K ε p ((n : ℝ) / (m : ℝ)) = ∫ _t : ℝ, K ε p ((n : ℝ) / (m : ℝ)) ∂unitIntervalMeasure
    from by simp [unitIntervalMeasure_real_univ]]
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (eventually_nhdsWithin_of_forall fun _ hδ ↦
      ((hK.continuous hε hp).comp (continuous_ratio_1d hm_pos hδ.le)).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun _ _ ↦ Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hK.nonneg hε hp _)]; exact hK.le_one hε hp _)
    (integrable_const (1 : ℝ)) (ae_of_all _ fun t ↦
      tendsto_ratio_delta_zero (hK.continuous hε hp) hm_pos (bumpPsi t) (bumpPsi t))

/-- As `ε → 0⁺`, the `δ → 0⁺` limit of `reducedPrimeIndicator` converges to the non-divisor
fraction over `2 ≤ m < n`. -/
theorem reducedPrimeIndicator_limit_eps_zero {K : ℝ → ℕ → ℝ → ℝ}
    (hK : IsAdmissibleKernel K) {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun ε ↦ ((n : ℝ) - 2)⁻¹ * ∑ m ∈ Finset.Ico 2 n, K ε p ((n : ℝ) / (m : ℝ)))
      (𝓝[>] 0) (𝓝 ((((Finset.Ico 2 n).filter (fun m ↦ ¬ m ∣ n)).card : ℝ) / ((n : ℝ) - 2))) :=
  discreteKernelAverage_tendsto_eps_zero hK hp hn

/-- Asymptotic prime/composite separation for `reducedPrimeIndicator`. -/
theorem reducedPrimeIndicator_asymptotic_separation {K : ℝ → ℕ → ℝ → ℝ}
    (hK : IsAdmissibleKernel K) {p : ℕ} (hp : 1 ≤ p)
    {n m : ℕ} (hn : n.Prime) (hn3 : 3 ≤ n) (hm4 : 4 ≤ m) (hm : ¬ m.Prime) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      reducedPrimeIndicator K δ ε p m < reducedPrimeIndicator K δ ε p n :=
  asymptotic_separation_of_tendsto hK hp hn hn3 hm4 hm
    fun _ hε k _ ↦ reducedPrimeIndicator_tendsto_delta_zero hK hε hp k

/-! ### Sections 3.4, 3.5 & 4.1: Smoothed Variants, Regularity, and Reordering -/

/-- The continuous-divisor smoothed triple-integral prime indicator. -/
noncomputable def smoothedPrimeIndicator (φ : ℝ × ℝ × ℝ → ℝ) (K : ℝ → ℕ → ℝ → ℝ)
    (Φσ : ℝ → ℝ) (δ ε : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  (∫ m in (2 : ℝ)..x, Φσ m)⁻¹ * ∫ m in (2 : ℝ)..x, Φσ m *
    ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      φ (t, u, v) * K ε p ((x + δ * bumpPsi t) / (m + δ * bumpPsi v))

/-- The continuous-divisor smoothed 1D prime indicator. -/
noncomputable def smoothedPrimeIndicator1D (K : ℝ → ℕ → ℝ → ℝ)
    (Φσ : ℝ → ℝ) (δ ε : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  (∫ m in (2 : ℝ)..x, Φσ m)⁻¹ * ∫ m in (2 : ℝ)..x, Φσ m *
    ∫ t in (0 : ℝ)..1, K ε p ((x + δ * bumpPsi t) / (m + δ * bumpPsi t))

theorem smoothedPrimeIndicator_eq (φ : ℝ × ℝ × ℝ → ℝ) (K : ℝ → ℕ → ℝ → ℝ)
    (Φσ : ℝ → ℝ) (δ ε : ℝ) (p : ℕ) (x : ℝ) : smoothedPrimeIndicator φ K Φσ δ ε p x =
      (∫ m in (2 : ℝ)..x, Φσ m)⁻¹ * ∫ m in (2 : ℝ)..x, Φσ m *
        ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          φ (t, u, v) * K ε p ((x + δ * bumpPsi t) / (m + δ * bumpPsi v)) := by
  unfold smoothedPrimeIndicator; rfl

theorem smoothedPrimeIndicator1D_eq (K : ℝ → ℕ → ℝ → ℝ) (Φσ : ℝ → ℝ) (δ ε : ℝ) (p : ℕ) (x : ℝ) :
    smoothedPrimeIndicator1D K Φσ δ ε p x = (∫ m in (2 : ℝ)..x, Φσ m)⁻¹ *
      ∫ m in (2 : ℝ)..x, Φσ m * ∫ t in (0 : ℝ)..1,
        K ε p ((x + δ * bumpPsi t) / (m + δ * bumpPsi t)) := by
  unfold smoothedPrimeIndicator1D; rfl

private noncomputable def inner3DKernel (φ : ℝ × ℝ × ℝ → ℝ) (K : ℝ → ℕ → ℝ → ℝ)
    (δ ε : ℝ) (p : ℕ) (xm : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    φ (t, u, v) * K ε p ((xm.1 + δ * bumpPsi t) / (xm.2 + δ * bumpPsi v))

private noncomputable def inner1DKernel (K : ℝ → ℕ → ℝ → ℝ) (δ ε : ℝ) (p : ℕ) (xm : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, K ε p ((xm.1 + δ * bumpPsi t) / (xm.2 + δ * bumpPsi t))

private theorem contDiffOn_inner3D {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    {p : ℕ} (hp : 1 ≤ p) :
    ContDiffOn ℝ (⊤ : ℕ∞) (inner3DKernel φ K δ ε p) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  have : CompactSpace unitCube := isCompact_iff_compactSpace.mp isCompact_unitCube
  let μ₀ : Measure unitCube := cubeMeasure.comap Subtype.val
  have hclosed : IsClosed unitCube := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  have hfin : IsFiniteMeasure μ₀ := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective
      hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image' _
      MeasurableSet.univ]
    exact lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top cubeMeasure univ)⟩
  have hg : Integrable (fun y : unitCube ↦ φ y.1) μ₀ := integrableOn_univ.mp
    ((hφ.continuousOn.comp_continuous continuous_subtype_val fun y ↦
      y.2).continuousOn.integrableOn_compact isCompact_univ)
  let ι : unitCube → ℝ × ℝ := fun y ↦ (bumpPsi y.1.1, bumpPsi y.1.2.2)
  have hι : Continuous ι :=
    (continuous_bumpPsi.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_bumpPsi.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  let W : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | 0 < q.1.2 + δ * q.2.2}
  have hW : IsOpen W := isOpen_lt continuous_const ((continuous_snd.comp continuous_fst).add
    (continuous_const.mul (continuous_snd.comp continuous_snd)))
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ K ε p ((q.1.1 + δ * q.2.1) / (q.1.2 + δ * q.2.2))
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F W := (hK.contDiff hε hp).comp_contDiffOn <| ContDiffOn.div
    ((contDiff_fst.comp contDiff_fst).add
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).contDiffOn
    ((contDiff_snd.comp contDiff_fst).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).contDiffOn fun _ hq ↦ ne_of_gt hq
  have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ₀) (ι := ι) hg hι hW hF
    (U := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) fun xm hxm y ↦ by
      have hm : 0 < xm.2 := hxm.2
      have hb : 0 ≤ δ * bumpPsi y.1.2.2 := mul_nonneg hδ (bumpPsi_nonneg _)
      exact show 0 < xm.2 + δ * bumpPsi y.1.2.2 by linarith
  refine hcd.congr fun xm hxm ↦ ?_
  rw [inner3DKernel,
    pairTripleIntegral_eq_cubeMeasure hφ.continuousOn (hK.continuous hε hp) hxm.2 hδ]
  change (∫ q, φ q * F (xm, (bumpPsi q.1, bumpPsi q.2.2)) ∂cubeMeasure) =
    ∫ y : unitCube, φ y.1 • F (xm, ι y) ∂μ₀
  dsimp only [μ₀, ι]; simp_rw [smul_eq_mul]
  rw [MeasureTheory.integral_subtype_comap hclosed.measurableSet
      (fun q ↦ φ q * F (xm, (bumpPsi q.1, bumpPsi q.2.2))),
    ← MeasureTheory.integral_indicator hclosed.measurableSet]
  exact integral_congr_ae (ae_mem_cubeMeasure.mono fun q hq ↦
    (Set.indicator_of_mem hq (fun q ↦ φ q * F (xm, (bumpPsi q.1, bumpPsi q.2.2)))).symm)

private theorem contDiffOn_inner1D {K : ℝ → ℕ → ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) :
    ContDiffOn ℝ (⊤ : ℕ∞) (inner1DKernel K δ ε p) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun xm t ↦ K ε p ((xm.1 + δ * bumpPsi t) / (xm.2 + δ * bumpPsi t))
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F.uncurry ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ uIcc (0 : ℝ) 1) :=
    (hK.contDiff hε hp).comp_contDiffOn <| ContDiffOn.div
      ((contDiff_fst.comp contDiff_fst).add
        (contDiff_const.mul (contDiff_bumpPsi.comp contDiff_snd))).contDiffOn
      ((contDiff_snd.comp contDiff_fst).add
        (contDiff_const.mul (contDiff_bumpPsi.comp contDiff_snd))).contDiffOn
      fun q hq ↦ by
        have hm : 0 < q.1.2 := hq.1.2
        have hb : 0 ≤ δ * bumpPsi q.2 := mul_nonneg hδ (bumpPsi_nonneg q.2)
        linarith
  exact hF.parametric_intervalIntegral (isOpen_Ioi.prod isOpen_Ioi)

private theorem mem_Icc_smoothed_ratio {Φσ : ℝ → ℝ} {inner : ℝ × ℝ → ℝ} {x : ℝ} (hx : 2 < x)
    (hΦ : ContinuousOn Φσ (Icc 2 x)) (hΦ_nonneg : ∀ m ∈ Icc 2 x, 0 ≤ Φσ m)
    (hΦ_int_pos : 0 < ∫ m in (2 : ℝ)..x, Φσ m)
    (hinner_cont : ContinuousOn inner (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
    (hinner_mem : ∀ m ∈ Icc 2 x, inner (x, m) ∈ Icc (0 : ℝ) 1) :
    (∫ m in (2 : ℝ)..x, Φσ m)⁻¹ * ∫ m in (2 : ℝ)..x, Φσ m * inner (x, m) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (inv_nonneg.mpr hΦ_int_pos.le) (intervalIntegral.integral_nonneg hx.le
    fun m hm ↦ mul_nonneg (hΦ_nonneg m hm) (hinner_mem m hm).1), ?_⟩
  rw [← div_eq_inv_mul, div_le_one hΦ_int_pos]
  have hic : ContinuousOn (fun m ↦ inner (x, m)) (Icc 2 x) :=
    hinner_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hm ↦ ⟨lt_trans two_pos hx, lt_of_lt_of_le two_pos hm.1⟩
  exact intervalIntegral.integral_mono_on hx.le
    (((hΦ.mul hic).mono (by rw [uIcc_of_le hx.le])).intervalIntegrable)
    ((hΦ.mono (by rw [uIcc_of_le hx.le])).intervalIntegrable)
    fun m hm ↦ mul_le_of_le_one_right (hΦ_nonneg m hm) (hinner_mem m hm).2

/-- For `x > 2` and continuous nonnegative `Φσ` with `0 < ∫_2^x Φσ`,
`smoothedPrimeIndicator φ K Φσ δ ε p x ∈ [0, 1]`. -/
theorem smoothedPrimeIndicator_mem_Icc {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    {Φσ : ℝ → ℝ} {δ ε x : ℝ} {p : ℕ} (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    (hx : 2 < x) (hΦ : ContinuousOn Φσ (Icc 2 x)) (hΦ_nonneg : ∀ m ∈ Icc 2 x, 0 ≤ Φσ m)
    (hΦ_int_pos : 0 < ∫ m in (2 : ℝ)..x, Φσ m) (hδ : 0 < δ) (hε : 0 < ε) (hp : 1 ≤ p) :
    smoothedPrimeIndicator φ K Φσ δ ε p x ∈ Icc (0 : ℝ) 1 :=
  (smoothedPrimeIndicator_eq φ K Φσ δ ε p x).symm ▸
    mem_Icc_smoothed_ratio hx hΦ hΦ_nonneg hΦ_int_pos
      (contDiffOn_inner3D hφ hK hδ.le hε hp).continuousOn
      fun _ hm ↦ pairTripleIntegral_mem_Icc hφ hK hδ.le hε hp (lt_of_lt_of_le two_pos hm.1)

/-- For `x > 2` and continuous nonnegative `Φσ` with `0 < ∫_2^x Φσ`,
`smoothedPrimeIndicator1D K Φσ δ ε p x ∈ [0, 1]`. -/
theorem smoothedPrimeIndicator1D_mem_Icc {K : ℝ → ℕ → ℝ → ℝ} {Φσ : ℝ → ℝ} {δ ε x : ℝ} {p : ℕ}
    (hK : IsAdmissibleKernel K) (hx : 2 < x) (hΦ : ContinuousOn Φσ (Icc 2 x))
    (hΦ_nonneg : ∀ m ∈ Icc 2 x, 0 ≤ Φσ m) (hΦ_int_pos : 0 < ∫ m in (2 : ℝ)..x, Φσ m)
    (hδ : 0 < δ) (hε : 0 < ε) (hp : 1 ≤ p) :
    smoothedPrimeIndicator1D K Φσ δ ε p x ∈ Icc (0 : ℝ) 1 :=
  (smoothedPrimeIndicator1D_eq K Φσ δ ε p x).symm ▸
    mem_Icc_smoothed_ratio hx hΦ hΦ_nonneg hΦ_int_pos
      (contDiffOn_inner1D hK hδ.le hε hp).continuousOn
      fun _ hm ↦ reducedIntegral_mem_Icc hK hδ.le hε hp (lt_of_lt_of_le two_pos hm.1)

private theorem intervalIntegral_two_to_eq (x : ℝ) (f : ℝ → ℝ) :
    (∫ m in (2 : ℝ)..x, f m) = (x - 2) * ∫ s in (0 : ℝ)..1, f (2 + (x - 2) * s) := by
  have h := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (f := f) (x - 2) 2
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h
  rw [← h]; exact congr_arg ((x - 2) * ·) (intervalIntegral.integral_congr fun s _ ↦ by ring_nf)

private theorem contDiffOn_smoothed_ratio {Φσ : ℝ → ℝ} {inner : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φσ (Ici 2))
    (hΦ_int_pos : ∀ x ∈ Ioi (2 : ℝ), 0 < ∫ m in (2 : ℝ)..x, Φσ m)
    (hinner : ContDiffOn ℝ (⊤ : ℕ∞) inner (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ ↦ (∫ m in (2 : ℝ)..x, Φσ m)⁻¹ * ∫ m in (2 : ℝ)..x, Φσ m * inner (x, m))
      (Ioi (2 : ℝ)) := by
  let denom : ℝ → ℝ := fun x ↦ (x - 2) * ∫ s in (0 : ℝ)..1, Φσ (2 + (x - 2) * s)
  let num : ℝ → ℝ := fun x ↦ (x - 2) * ∫ s in (0 : ℝ)..1,
    Φσ (2 + (x - 2) * s) * inner (x, 2 + (x - 2) * s)
  have hmaps1 : MapsTo (fun q : ℝ × ℝ ↦ 2 + (q.1 - 2) * q.2)
      (Ioi (2 : ℝ) ×ˢ uIcc (0 : ℝ) 1) (Ici 2) := fun q hq ↦ by
    have hq1 : 2 < q.1 := hq.1
    have hq2 : 0 ≤ q.2 := (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hq.2).1
    exact mem_Ici.mpr (by nlinarith)
  have hmaps2 : MapsTo (fun q : ℝ × ℝ ↦ (q.1, 2 + (q.1 - 2) * q.2))
      (Ioi (2 : ℝ) ×ˢ uIcc (0 : ℝ) 1) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := fun q hq ↦
    ⟨lt_trans two_pos hq.1, lt_of_lt_of_le two_pos (hmaps1 hq)⟩
  have harg1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ 2 + (q.1 - 2) * q.2) :=
    contDiff_const.add ((contDiff_fst.sub contDiff_const).mul contDiff_snd)
  have hdenom_cd : ContDiffOn ℝ (⊤ : ℕ∞) denom (Ioi (2 : ℝ)) :=
    (contDiff_id.sub contDiff_const).contDiffOn.mul
      ((hΦ.comp harg1.contDiffOn hmaps1).parametric_intervalIntegral isOpen_Ioi)
  have hdenom_ne : ∀ x ∈ Ioi (2 : ℝ), denom x ≠ 0 := fun x hx2 ↦ by
    rw [show denom x = ∫ m in (2 : ℝ)..x, Φσ m from (intervalIntegral_two_to_eq x Φσ).symm]
    exact (hΦ_int_pos x hx2).ne'
  have hnum_cd : ContDiffOn ℝ (⊤ : ℕ∞) num (Ioi (2 : ℝ)) :=
    (contDiff_id.sub contDiff_const).contDiffOn.mul
      (((hΦ.comp harg1.contDiffOn hmaps1).mul
        (hinner.comp (contDiff_fst.prodMk harg1).contDiffOn hmaps2)).parametric_intervalIntegral
          isOpen_Ioi)
  refine ((hdenom_cd.inv hdenom_ne).mul hnum_cd).congr fun x _ ↦ ?_
  dsimp [denom, num]
  rw [intervalIntegral_two_to_eq x Φσ, intervalIntegral_two_to_eq x (fun m ↦ Φσ m * inner (x, m))]

/-- For `C^∞` `Φσ` on `[2, ∞)` with `0 < ∫_2^x Φσ` for `x > 2`, `smoothedPrimeIndicator` is `C^∞`
on `(2, ∞)`. -/
theorem smoothedPrimeIndicator_contDiffOn {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    {Φσ : ℝ → ℝ} {δ ε : ℝ} {p : ℕ} (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φσ (Ici 2))
    (hΦ_int_pos : ∀ x ∈ Ioi (2 : ℝ), 0 < ∫ m in (2 : ℝ)..x, Φσ m)
    (hδ : 0 < δ) (hε : 0 < ε) (hp : 1 ≤ p) :
    ContDiffOn ℝ (⊤ : ℕ∞) (smoothedPrimeIndicator φ K Φσ δ ε p) (Ioi (2 : ℝ)) :=
  (funext (smoothedPrimeIndicator_eq φ K Φσ δ ε p) : smoothedPrimeIndicator φ K Φσ δ ε p =
      fun x ↦ (∫ m in (2 : ℝ)..x, Φσ m)⁻¹ * ∫ m in (2 : ℝ)..x, Φσ m *
        inner3DKernel φ K δ ε p (x, m)) ▸
    contDiffOn_smoothed_ratio hΦ hΦ_int_pos (contDiffOn_inner3D hφ hK hδ.le hε hp)

/-- For `C^∞` `Φσ` on `[2, ∞)` with `0 < ∫_2^x Φσ` for `x > 2`, `smoothedPrimeIndicator1D` is
`C^∞` on `(2, ∞)`. -/
theorem smoothedPrimeIndicator1D_contDiffOn {K : ℝ → ℕ → ℝ → ℝ} {Φσ : ℝ → ℝ} {δ ε : ℝ} {p : ℕ}
    (hK : IsAdmissibleKernel K) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φσ (Ici 2))
    (hΦ_int_pos : ∀ x ∈ Ioi (2 : ℝ), 0 < ∫ m in (2 : ℝ)..x, Φσ m)
    (hδ : 0 < δ) (hε : 0 < ε) (hp : 1 ≤ p) :
    ContDiffOn ℝ (⊤ : ℕ∞) (smoothedPrimeIndicator1D K Φσ δ ε p) (Ioi (2 : ℝ)) :=
  (funext (smoothedPrimeIndicator1D_eq K Φσ δ ε p) : smoothedPrimeIndicator1D K Φσ δ ε p =
      fun x ↦ (∫ m in (2 : ℝ)..x, Φσ m)⁻¹ * ∫ m in (2 : ℝ)..x, Φσ m *
        inner1DKernel K δ ε p (x, m)) ▸
    contDiffOn_smoothed_ratio hΦ hΦ_int_pos (contDiffOn_inner1D hK hδ.le hε hp)

/-- For `σ > 0` and `x > 2`, `smoothedPrimeIndicator` with the Gaussian bell localization takes
values in `[0, 1]`. -/
theorem smoothedPrimeIndicator_gaussian_mem_Icc {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    {σ δ ε x : ℝ} {p : ℕ} (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    (hσ : 0 < σ) (hx : 2 < x) (hδ : 0 < δ) (hε : 0 < ε) (hp : 1 ≤ p) :
    smoothedPrimeIndicator φ K (bellLocalization bellGaussian σ) δ ε p x ∈ Icc (0 : ℝ) 1 :=
  smoothedPrimeIndicator_mem_Icc hφ hK hx
    (contDiff_bellLocalization_gaussian hσ).continuous.continuousOn
    (fun m _ ↦ bellLocalization_gaussian_nonneg σ m)
    (integral_bellLocalization_gaussian_pos hσ hx) hδ hε hp

/-- For `σ > 0` and `x > 2`, `smoothedPrimeIndicator` with the compactly supported bump
localization takes values in `[0, 1]`. -/
theorem smoothedPrimeIndicator_bump_mem_Icc {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    {σ δ ε x : ℝ} {p : ℕ} (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    (hσ : 0 < σ) (hx : 2 < x) (hδ : 0 < δ) (hε : 0 < ε) (hp : 1 ≤ p) :
    smoothedPrimeIndicator φ K (bellLocalization bellBump σ) δ ε p x ∈ Icc (0 : ℝ) 1 :=
  smoothedPrimeIndicator_mem_Icc hφ hK hx
    (contDiff_bellLocalization_bump hσ).continuous.continuousOn
    (fun m _ ↦ bellLocalization_bump_nonneg σ m)
    (integral_bellLocalization_bump_pos hσ hx) hδ hε hp

/-- For `σ > 0` and `x > 2`, `smoothedPrimeIndicator1D` with the Gaussian bell localization takes
values in `[0, 1]`. -/
theorem smoothedPrimeIndicator1D_gaussian_mem_Icc {K : ℝ → ℕ → ℝ → ℝ} {σ δ ε x : ℝ} {p : ℕ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hx : 2 < x) (hδ : 0 < δ) (hε : 0 < ε)
    (hp : 1 ≤ p) :
    smoothedPrimeIndicator1D K (bellLocalization bellGaussian σ) δ ε p x ∈ Icc (0 : ℝ) 1 :=
  smoothedPrimeIndicator1D_mem_Icc hK hx
    (contDiff_bellLocalization_gaussian hσ).continuous.continuousOn
    (fun m _ ↦ bellLocalization_gaussian_nonneg σ m)
    (integral_bellLocalization_gaussian_pos hσ hx) hδ hε hp

/-- For `σ > 0` and `x > 2`, `smoothedPrimeIndicator1D` with the compactly supported bump
localization takes values in `[0, 1]`. -/
theorem smoothedPrimeIndicator1D_bump_mem_Icc {K : ℝ → ℕ → ℝ → ℝ} {σ δ ε x : ℝ} {p : ℕ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hx : 2 < x) (hδ : 0 < δ) (hε : 0 < ε)
    (hp : 1 ≤ p) :
    smoothedPrimeIndicator1D K (bellLocalization bellBump σ) δ ε p x ∈ Icc (0 : ℝ) 1 :=
  smoothedPrimeIndicator1D_mem_Icc hK hx
    (contDiff_bellLocalization_bump hσ).continuous.continuousOn
    (fun m _ ↦ bellLocalization_bump_nonneg σ m)
    (integral_bellLocalization_bump_pos hσ hx) hδ hε hp

/-- For `σ > 0`, `smoothedPrimeIndicator` with the Gaussian bell localization is `C^∞` on
`(2, ∞)`. -/
theorem smoothedPrimeIndicator_gaussian_contDiffOn {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    {σ δ ε : ℝ} {p : ℕ} (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    (hσ : 0 < σ) (hδ : 0 < δ) (hε : 0 < ε) (hp : 1 ≤ p) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (smoothedPrimeIndicator φ K (bellLocalization bellGaussian σ) δ ε p) (Ioi (2 : ℝ)) :=
  smoothedPrimeIndicator_contDiffOn hφ hK (contDiff_bellLocalization_gaussian hσ).contDiffOn
    (fun _ hx ↦ integral_bellLocalization_gaussian_pos hσ hx) hδ hε hp

/-- For `σ > 0`, `smoothedPrimeIndicator` with the compactly supported bump localization is `C^∞`
on `(2, ∞)`. -/
theorem smoothedPrimeIndicator_bump_contDiffOn {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    {σ δ ε : ℝ} {p : ℕ} (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    (hσ : 0 < σ) (hδ : 0 < δ) (hε : 0 < ε) (hp : 1 ≤ p) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (smoothedPrimeIndicator φ K (bellLocalization bellBump σ) δ ε p) (Ioi (2 : ℝ)) :=
  smoothedPrimeIndicator_contDiffOn hφ hK (contDiff_bellLocalization_bump hσ).contDiffOn
    (fun _ hx ↦ integral_bellLocalization_bump_pos hσ hx) hδ hε hp

/-- For `σ > 0`, `smoothedPrimeIndicator1D` with the Gaussian bell localization is `C^∞` on
`(2, ∞)`. -/
theorem smoothedPrimeIndicator1D_gaussian_contDiffOn {K : ℝ → ℕ → ℝ → ℝ} {σ δ ε : ℝ} {p : ℕ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hδ : 0 < δ) (hε : 0 < ε) (hp : 1 ≤ p) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (smoothedPrimeIndicator1D K (bellLocalization bellGaussian σ) δ ε p) (Ioi (2 : ℝ)) :=
  smoothedPrimeIndicator1D_contDiffOn hK (contDiff_bellLocalization_gaussian hσ).contDiffOn
    (fun _ hx ↦ integral_bellLocalization_gaussian_pos hσ hx) hδ hε hp

/-- For `σ > 0`, `smoothedPrimeIndicator1D` with the compactly supported bump localization is
`C^∞` on `(2, ∞)`. -/
theorem smoothedPrimeIndicator1D_bump_contDiffOn {K : ℝ → ℕ → ℝ → ℝ} {σ δ ε : ℝ} {p : ℕ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hδ : 0 < δ) (hε : 0 < ε) (hp : 1 ≤ p) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (smoothedPrimeIndicator1D K (bellLocalization bellBump σ) δ ε p) (Ioi (2 : ℝ)) :=
  smoothedPrimeIndicator1D_contDiffOn hK (contDiff_bellLocalization_bump hσ).contDiffOn
    (fun _ hx ↦ integral_bellLocalization_bump_pos hσ hx) hδ hε hp

/-- Fubini reordering of the one-dimensional continuous-divisor smoothed prime indicator. -/
theorem smoothedPrimeIndicator1D_eq_reordered {K : ℝ → ℕ → ℝ → ℝ} {Φσ : ℝ → ℝ}
    {δ ε x : ℝ} {p : ℕ} (hK : IsAdmissibleKernel K) (hx : 2 < x)
    (hΦ : ContinuousOn Φσ (Icc 2 x)) (hδ : 0 ≤ δ) (hε : 0 < ε) (hp : 1 ≤ p) :
    smoothedPrimeIndicator1D K Φσ δ ε p x =
      ∫ t in (0 : ℝ)..1, (∫ m in (2 : ℝ)..x, Φσ m)⁻¹ *
        ∫ m in (2 : ℝ)..x, Φσ m * K ε p ((x + δ * bumpPsi t) / (m + δ * bumpPsi t)) := by
  rw [smoothedPrimeIndicator1D_eq]
  let F : ℝ → ℝ → ℝ := fun m t ↦ Φσ m * K ε p ((x + δ * bumpPsi t) / (m + δ * bumpPsi t))
  rw [show (fun m ↦ Φσ m * ∫ t in (0 : ℝ)..1, K ε p ((x + δ * bumpPsi t) / (m + δ * bumpPsi t))) =
      fun m ↦ ∫ t in (0 : ℝ)..1, F m t from
    funext fun m ↦ (intervalIntegral.integral_const_mul _ _).symm]
  have hcont : ContinuousOn F.uncurry (uIcc (2 : ℝ) x ×ˢ uIcc (0 : ℝ) 1) :=
    (hΦ.comp continuous_fst.continuousOn (fun _ hq ↦ uIcc_of_le hx.le ▸ hq.1)).mul
      ((hK.continuous hε hp).comp_continuousOn <| ContinuousOn.div
        (Continuous.continuousOn (continuous_const.add
          (continuous_const.mul (continuous_bumpPsi.comp continuous_snd))))
        (Continuous.continuousOn (continuous_fst.add
          (continuous_const.mul (continuous_bumpPsi.comp continuous_snd))))
        fun q hq ↦ by
          have hm : 2 ≤ q.1 := (uIcc_of_le hx.le ▸ hq.1).1
          have hb : 0 ≤ δ * bumpPsi q.2 := mul_nonneg hδ (bumpPsi_nonneg q.2)
          linarith)
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
      ((hcont.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)),
    ← intervalIntegral.integral_const_mul]

end

end Papers.arxiv_2504_14414
