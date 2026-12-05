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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2504_03427.HoeffdingUStat
public import Papers.arxiv_2504_03427.KernelBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# i.i.d. U-Statistic Concentration and Hoeffding Projection Bounds for the Hodge Kernel

This module transfers the finite-sample product-measure $U$-statistic tail and high-probability
concentration inequalities to i.i.d. observations on an arbitrary probability space and establishes
uniform $L^\infty$ and $L^2$ bounds for every Hoeffding projection kernel of `hodgeUStatKernel`.

## Main declarations

* `uStat_tail_of_iIndepFun`, `uStat_concentration_of_iIndepFun`: i.i.d. sample tail and
  high-probability concentration bounds for centered $U$-statistics.
* `hoeffdingKernelConst`, `hoeffdingKernelConst_def`, `hoeffdingKernelConst_pos`: explicit constant
  for the Hoeffding projection bounds.
* `hoeffdingKernel_hodgeUStatKernel_bounds`: uniform $L^\infty$ and $L^2$ bounds for every
  Hoeffding projection kernel of `hodgeUStatKernel`.

## Source correspondence

Corresponds to `arXiv:2504.03427v2`, Section `\label{section:variance}`,
Proposition `\label{Prop:conc:U:statistic}` and Corollary `\label{corollary:bound:kernel:HD}`.
-/

@[expose] public section

noncomputable section

open Bundle Matrix MeasureTheory Set TauCeti
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_03427

/-! ### Section 1: Transfer of U-statistic concentration to i.i.d. observations -/

section Concentration

variable {α : Type*} [MeasurableSpace α]

/-- **Tail Probability Bound for i.i.d. Samples from Hoeffding Kernel Bounds**:
transfer of `uStat_tail_of_hoeffding_bounds` to an arbitrary probability space $(\Omega, P)$
carrying mutually independent measurable observations $X_0, \dots, X_{n - 1} : \Omega \to \alpha$
with common marginal law $\mu$. -/
theorem uStat_tail_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℓ d n : ℕ} {t A B : ℝ}
    (ht : t ∈ Set.Ioc 0 1) (hA : 0 < A) (hB : 0 < B) (hn : 2 + 2 * ℓ ≤ n)
    {μ : Measure α} [IsProbabilityMeasure μ] {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = μ) {h : (Fin (ℓ + 1) → α) → ℝ}
    (hh_sym : ProbabilityTheory.IsSymmetricKernel h) (hh_meas : Measurable h)
    (hbdd : ∃ M, ∀ y, |h y| ≤ M)
    (h_inf : ∀ j : Fin (ℓ + 1), ∀ x,
      |hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) x| ≤
        B / t ^ ((d * j.1 : ℝ) / 2))
    (h_two : ∀ j : Fin (ℓ + 1),
      (∫ x, (hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) x) ^ 2
        ∂(Measure.pi fun _ ↦ μ)) ^ (1 / 2 : ℝ) ≤
        B / t ^ ((d * j.1 : ℝ) / 4)) :
    P.real
      {ω : Ω |
        uStatConcConst ℓ A B *
          ∑ j : Fin (ℓ + 1),
            ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
                (t ^ ((d * j.1 : ℝ) / 4) * (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
              (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
                (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))) <
        |((n.choose (ℓ + 1) : ℝ)⁻¹) * (∑ e : Fin (ℓ + 1) ↪o Fin n, h (fun r ↦ X (e r) ω)) -
          ∫ y, h y ∂(Measure.pi fun _ ↦ μ)|} ≤
      (n : ℝ) ^ (-A) := by
  let Φ : Ω → Fin n → α := fun ω i ↦ X i ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hX_meas
  have hmp : MeasurePreserving Φ P (Measure.pi fun _ : Fin n ↦ μ) := by
    refine ⟨hΦ_meas, ?_⟩
    rw [hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable]
    congr 1; funext i; exact hX_law i
  let S : Set (Fin n → α) :=
    {x : Fin n → α |
      uStatConcConst ℓ A B *
        ∑ j : Fin (ℓ + 1),
          ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
              (t ^ ((d * j.1 : ℝ) / 4) * (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
            (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
              (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))) <
      |((n.choose (ℓ + 1) : ℝ)⁻¹) * (∑ e : Fin (ℓ + 1) ↪o Fin n, h (x ∘ e)) -
        ∫ y, h y ∂(Measure.pi fun _ ↦ μ)|}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const <|
      continuous_abs.measurable.comp <|
        (measurable_const.mul (Finset.measurable_sum _ fun e _ ↦
          hh_meas.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r)))).sub
          measurable_const
  have heq : P.real (Φ ⁻¹' S) = (Measure.pi fun _ : Fin n ↦ μ).real S := by
    simp only [Measure.real, ← hmp.map_eq, Measure.map_apply hΦ_meas hS_meas]
  exact heq.trans_le (uStat_tail_of_hoeffding_bounds ht hA hB hn hh_sym hh_meas hbdd h_inf h_two)

/-- **High-Probability Concentration for i.i.d. Samples from Hoeffding Kernel Bounds**:
for mutually independent observations $X_0, \dots, X_{n - 1} : \Omega \to \alpha$ on a probability
space $(\Omega, P)$ each having law $\mu$, the centered empirical $U$-statistic satisfies the
multi-scale deviation bound with $P$-probability at least $1 - n^{-A}$ for all $n \ge 2 + 2 \ell$.
-/
theorem uStat_concentration_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℓ d n : ℕ} {t A B : ℝ}
    (ht : t ∈ Set.Ioc 0 1) (hA : 0 < A) (hB : 0 < B) (hn : 2 + 2 * ℓ ≤ n)
    {μ : Measure α} [IsProbabilityMeasure μ] {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = μ) {h : (Fin (ℓ + 1) → α) → ℝ}
    (hh_sym : ProbabilityTheory.IsSymmetricKernel h) (hh_meas : Measurable h)
    (hbdd : ∃ M, ∀ y, |h y| ≤ M)
    (h_inf : ∀ j : Fin (ℓ + 1), ∀ x,
      |hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) x| ≤
        B / t ^ ((d * j.1 : ℝ) / 2))
    (h_two : ∀ j : Fin (ℓ + 1),
      (∫ x, (hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) x) ^ 2
        ∂(Measure.pi fun _ ↦ μ)) ^ (1 / 2 : ℝ) ≤
        B / t ^ ((d * j.1 : ℝ) / 4)) :
    1 - (n : ℝ) ^ (-A) ≤
      P.real
        {ω : Ω |
          |((n.choose (ℓ + 1) : ℝ)⁻¹) * (∑ e : Fin (ℓ + 1) ↪o Fin n, h (fun r ↦ X (e r) ω)) -
            ∫ y, h y ∂(Measure.pi fun _ ↦ μ)| ≤
          uStatConcConst ℓ A B *
            ∑ j : Fin (ℓ + 1),
              ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
                  (t ^ ((d * j.1 : ℝ) / 4) * (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
                (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
                  (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2)))} := by
  let Φ : Ω → Fin n → α := fun ω i ↦ X i ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hX_meas
  have hmp : MeasurePreserving Φ P (Measure.pi fun _ : Fin n ↦ μ) := by
    refine ⟨hΦ_meas, ?_⟩
    rw [hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable]
    congr 1; funext i; exact hX_law i
  let G : Set (Fin n → α) :=
    {x : Fin n → α |
      |((n.choose (ℓ + 1) : ℝ)⁻¹) * (∑ e : Fin (ℓ + 1) ↪o Fin n, h (x ∘ e)) -
        ∫ y, h y ∂(Measure.pi fun _ ↦ μ)| ≤
      uStatConcConst ℓ A B *
        ∑ j : Fin (ℓ + 1),
          ((Real.log n) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
              (t ^ ((d * j.1 : ℝ) / 4) * (n : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
            (Real.log n) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
              (t ^ ((d * j.1 : ℝ) / 2) * (n : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2)))}
  have hG_meas : MeasurableSet G :=
    measurableSet_le
      (continuous_abs.measurable.comp <|
        (measurable_const.mul (Finset.measurable_sum _ fun e _ ↦
          hh_meas.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r)))).sub
          measurable_const)
      measurable_const
  have heq : P.real (Φ ⁻¹' G) = (Measure.pi fun _ : Fin n ↦ μ).real G := by
    simp only [Measure.real, ← hmp.map_eq, Measure.map_apply hΦ_meas hG_meas]
  exact (uStat_concentration_of_hoeffding_bounds ht hA hB hn hh_sym hh_meas hbdd h_inf h_two
    ).trans_eq heq.symm

end Concentration

/-! ### Section 2: Hoeffding projection bounds for `hodgeUStatKernel` -/

section HoeffdingKernelBounds

open scoped ContDiff InnerProductSpace Manifold Topology

private lemma hoeffdingKernel_reindex {M : Type*} [MeasurableSpace M] {ℓ : ℕ} (ν : Measure M)
    (h : (Fin (ℓ + 1) → M) → ℝ) (j : ℕ) (hj : j ≤ ℓ) (x : Fin (j + 1) → M) :
    hoeffdingKernel ν h j hj x =
      ∑ J : Finset (Fin (j + 1)),
        (-1 : ℝ) ^ ((j + 1) - J.card) *
          ∫ y : Fin (ℓ + 1) → M,
            h (fun i : Fin (ℓ + 1) ↦
              if hi : i.1 < j + 1 then (if ⟨i.1, hi⟩ ∈ J then x ⟨i.1, hi⟩ else y i) else y i)
            ∂(Measure.pi fun _ ↦ ν) := by
  rw [hoeffdingKernel_def, Finset.powerset_univ]

private def liftSubsetFin {ℓ j : ℕ} (hj : j ≤ ℓ) (J : Finset (Fin (j + 1))) :
    Finset (Fin (ℓ + 1)) :=
  J.image (Fin.castLE (Nat.succ_le_succ hj))

private lemma card_liftSubsetFin {ℓ j : ℕ} (hj : j ≤ ℓ) (J : Finset (Fin (j + 1))) :
    (liftSubsetFin hj J).card = J.card :=
  Finset.card_image_of_injective J (Fin.castLE_injective _)

private lemma mem_liftSubsetFin_iff {ℓ j : ℕ} (hj : j ≤ ℓ) (J : Finset (Fin (j + 1)))
    (i : Fin (ℓ + 1)) :
    i ∈ liftSubsetFin hj J ↔ ∃ hi : i.1 < j + 1, (⟨i.1, hi⟩ : Fin (j + 1)) ∈ J := by
  simp only [liftSubsetFin, Finset.mem_image, Fin.ext_iff, Fin.val_castLE]
  constructor
  · rintro ⟨a, ha, hai⟩
    have hi : i.1 < j + 1 := hai ▸ a.2
    refine ⟨hi, ?_⟩
    convert ha using 1
    exact Fin.ext hai.symm
  · rintro ⟨hi, hmem⟩
    exact ⟨⟨i.1, hi⟩, hmem, rfl⟩

/-- Explicit positive constant bounding the $L^\infty$ and $L^2$ norms of the Hoeffding
projection kernels of `hodgeUStatKernel`. -/
def hoeffdingKernelConst (ℓ : ℕ) (c₁ C₁ C₂ : ℝ) : ℝ :=
  (2 : ℝ) ^ (ℓ + 1) * subsetKernelConst ℓ c₁ C₁ C₂

/-- Unfolding lemma for `hoeffdingKernelConst`. -/
theorem hoeffdingKernelConst_def (ℓ : ℕ) (c₁ C₁ C₂ : ℝ) :
    hoeffdingKernelConst ℓ c₁ C₁ C₂ = (2 : ℝ) ^ (ℓ + 1) * subsetKernelConst ℓ c₁ C₁ C₂ :=
  (rfl)

/-- Positivity of `hoeffdingKernelConst`. -/
theorem hoeffdingKernelConst_pos (ℓ : ℕ) {c₁ C₁ C₂ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    0 < hoeffdingKernelConst ℓ c₁ C₁ C₂ :=
  mul_pos (by positivity) (subsetKernelConst_pos ℓ hc₁ hC₁ hC₂)

private lemma rpow_div_mono_Ioc {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {a b : ℕ} (hab : a ≤ b)
    (c : ℝ) (hc : 0 ≤ c) :
    (t ^ ((a : ℝ) / c))⁻¹ ≤ (t ^ ((b : ℝ) / c))⁻¹ := by
  have h1 : t ^ ((b : ℝ) / c) ≤ t ^ ((a : ℝ) / c) := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · have _hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hdiv : (a : ℝ) / c ≤ (b : ℝ) / c := div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hc
      exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hdiv
  exact inv_anti₀ (Real.rpow_pos_of_pos ht.1 _) h1

private lemma div_rpow_mono_Ioc {B t : ℝ} (hB : 0 ≤ B) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    {a b : ℕ} (hab : a ≤ b) (c : ℝ) (hc : 0 ≤ c) :
    B / t ^ ((a : ℝ) / c) ≤ B / t ^ ((b : ℝ) / c) := by
  rw [div_eq_mul_inv B, div_eq_mul_inv B]
  exact mul_le_mul_of_nonneg_left (rpow_div_mono_Ioc ht hab c hc) hB

/-- Uniform `L^∞` and `L^2` bounds for every Hoeffding projection kernel
`hoeffdingKernel (riemannianVolume I M) (hodgeUStatKernel k t f) j _`. -/
theorem hoeffdingKernel_hodgeUStatKernel_bounds
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ℓ : ℕ} {k : ℝ → M → M → ℝ} {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ}
    (hvol : riemannianTotalVolume I M = 1) (hk : IsHeatKernel I k)
    (hG : IsGaussianHeatKernelBounded I k c₁ C₁) (hS : IsHeatTaylorBounded I k f C₂)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (j : Fin (ℓ + 1)) :
    (∀ x : Fin (j.1 + 1) → M,
        |hoeffdingKernel (riemannianVolume I M) (hodgeUStatKernel k t f) j.1
            (Nat.lt_succ_iff.mp j.2) x| ≤
          hoeffdingKernelConst ℓ c₁ C₁ C₂ /
            t ^ (((Module.finrank ℝ E) * j.1 : ℝ) / 2)) ∧
      ((∫ x : Fin (j.1 + 1) → M,
          (hoeffdingKernel (riemannianVolume I M) (hodgeUStatKernel k t f) j.1
              (Nat.lt_succ_iff.mp j.2) x) ^ 2
            ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ (1 / 2 : ℝ) ≤
          hoeffdingKernelConst ℓ c₁ C₁ C₂ /
            t ^ (((Module.finrank ℝ E) * j.1 : ℝ) / 4)) := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) :=
    ⟨by rw [← ofReal_riemannianTotalVolume, hvol, ENNReal.ofReal_one]⟩
  let _ := I.secondCountableTopology
  let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ν : Measure M := riemannianVolume I M
  let d : ℕ := Module.finrank ℝ E
  let h : (Fin (ℓ + 1) → M) → ℝ := hodgeUStatKernel k t f
  let hj : j.1 ≤ ℓ := Nat.lt_succ_iff.mp j.2
  obtain ⟨hc₁, hC₁, _⟩ := (isGaussianHeatKernelBounded_iff I k c₁ C₁).mp hG
  have hC₂ : 0 < C₂ := ((isHeatTaylorBounded_iff I k f C₂).mp hS).1
  have hS_pos : 0 < subsetKernelConst ℓ c₁ C₁ C₂ := subsetKernelConst_pos ℓ hc₁ hC₁ hC₂
  let B₀ : ℝ := subsetKernelConst ℓ c₁ C₁ C₂
  have hcard_pow : (Finset.univ : Finset (Finset (Fin (j.1 + 1)))).card ≤ 2 ^ (ℓ + 1) := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hblend (J : Finset (Fin (j.1 + 1))) (x : Fin (j.1 + 1) → M) (y : Fin (ℓ + 1) → M) :
      (fun i : Fin (ℓ + 1) ↦
          if hi : i.1 < j.1 + 1 then (if ⟨i.1, hi⟩ ∈ J then x ⟨i.1, hi⟩ else y i) else y i) =
        fun i : Fin (ℓ + 1) ↦
          if i ∈ liftSubsetFin hj J then
            (fun r : Fin (ℓ + 1) ↦
              if hr : r.1 < j.1 + 1 then x ⟨r.1, hr⟩ else Classical.arbitrary M) i
          else y i := by
    funext i
    by_cases hi : i.1 < j.1 + 1
    · have hmem : i ∈ liftSubsetFin hj J ↔ (⟨i.1, hi⟩ : Fin (j.1 + 1)) ∈ J := by
        rw [mem_liftSubsetFin_iff hj]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hi, h⟩⟩
      simp only [hi, ↓reduceDIte, hmem]
    · have hnmem : i ∉ liftSubsetFin hj J := by
        rw [mem_liftSubsetFin_iff hj]
        rintro ⟨h, _⟩; exact hi h
      simp [hi, hnmem]
  have hterm_linfty (J : Finset (Fin (j.1 + 1))) (x : Fin (j.1 + 1) → M) :
      |(-1 : ℝ) ^ ((j.1 + 1) - J.card) *
          ∫ y : Fin (ℓ + 1) → M,
            h (fun i : Fin (ℓ + 1) ↦
              if hi : i.1 < j.1 + 1 then (if ⟨i.1, hi⟩ ∈ J then x ⟨i.1, hi⟩ else y i) else y i)
            ∂(Measure.pi fun _ ↦ ν)| ≤
        B₀ / t ^ (((d : ℝ) * j.1) / 2) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simp_rw [hblend J x]
    have hbd := (subset_integral_hodgeUStatKernel_bounds hvol hk hG hS hf ht
      (liftSubsetFin hj J)).1
      (fun r : Fin (ℓ + 1) ↦ if hr : r.1 < j.1 + 1 then x ⟨r.1, hr⟩ else Classical.arbitrary M)
    have hcard_le : (liftSubsetFin hj J).card - 1 ≤ j.1 := by
      rw [card_liftSubsetFin hj]
      have hJ : J.card ≤ j.1 + 1 := by simpa using Finset.card_le_univ J
      omega
    refine hbd.trans ?_
    have hmono := div_rpow_mono_Ioc hS_pos.le ht
      (Nat.mul_le_mul_left d hcard_le) (2 : ℝ) (by norm_num)
    simpa [B₀, d, Nat.cast_mul] using hmono
  constructor
  · intro x
    rw [hoeffdingKernel_reindex ν h j.1 hj x]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J : Finset (Fin (j.1 + 1)),
            |(-1 : ℝ) ^ ((j.1 + 1) - J.card) *
              ∫ y : Fin (ℓ + 1) → M,
                h (fun i : Fin (ℓ + 1) ↦
                  if hi : i.1 < j.1 + 1 then (if ⟨i.1, hi⟩ ∈ J then x ⟨i.1, hi⟩ else y i)
                  else y i)
                ∂(Measure.pi fun _ ↦ ν)|
        ≤ ∑ _J : Finset (Fin (j.1 + 1)), (B₀ / t ^ (((d : ℝ) * j.1) / 2)) :=
          Finset.sum_le_sum fun J _ ↦ hterm_linfty J x
      _ = ((Finset.univ : Finset (Finset (Fin (j.1 + 1)))).card : ℝ) *
            (B₀ / t ^ (((d : ℝ) * j.1) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (ℓ + 1) * (B₀ / t ^ (((d : ℝ) * j.1) / 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pow)
            (div_nonneg hS_pos.le (Real.rpow_nonneg ht.1.le _))
      _ = hoeffdingKernelConst ℓ c₁ C₁ C₂ / t ^ (((d : ℝ) * j.1) / 2) := by
          rw [hoeffdingKernelConst_def]; dsimp only [B₀]; ring
  · let emb : Fin (j.1 + 1) ↪ Fin (ℓ + 1) :=
      ⟨Fin.castLE (Nat.succ_le_succ hj), Fin.castLE_injective _⟩
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (ℓ + 1) ↦ ν) emb
    let T_fun : Finset (Fin (j.1 + 1)) → (Fin (j.1 + 1) → M) → ℝ := fun J x ↦
      (-1 : ℝ) ^ ((j.1 + 1) - J.card) *
        ∫ y : Fin (ℓ + 1) → M,
          h (fun i : Fin (ℓ + 1) ↦
            if hi : i.1 < j.1 + 1 then (if ⟨i.1, hi⟩ ∈ J then x ⟨i.1, hi⟩ else y i) else y i)
          ∂(Measure.pi fun _ ↦ ν)
    let μj : Measure (Fin (j.1 + 1) → M) := Measure.pi fun _ ↦ ν
    let μℓ : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ ν
    have hhk_eq : hoeffdingKernel ν h j.1 hj = fun x ↦ ∑ J : Finset (Fin (j.1 + 1)), T_fun J x :=
      funext fun x ↦ hoeffdingKernel_reindex ν h j.1 hj x
    have hh_meas : Measurable h := measurable_hodgeUStatKernel hk ht.1 hf
    have hT_meas (J : Finset (Fin (j.1 + 1))) : Measurable (T_fun J) := by
      have hsub : T_fun J = fun x ↦ (-1 : ℝ) ^ ((j.1 + 1) - J.card) *
          ∫ y : Fin (ℓ + 1) → M, h (fun i : Fin (ℓ + 1) ↦
            if i ∈ liftSubsetFin hj J then
              (if hi : i.1 < j.1 + 1 then x ⟨i.1, hi⟩ else Classical.arbitrary M)
            else y i) ∂μℓ := by
        funext x; dsimp only [T_fun]; simp_rw [hblend J x]; rfl
      rw [hsub]
      refine measurable_const.mul ?_
      have hcomp : Measurable (fun p : (Fin (j.1 + 1) → M) × (Fin (ℓ + 1) → M) ↦
          h (fun i : Fin (ℓ + 1) ↦
            if i ∈ liftSubsetFin hj J then
              (if hi : i.1 < j.1 + 1 then p.1 ⟨i.1, hi⟩ else Classical.arbitrary M)
            else p.2 i)) := by
        refine hh_meas.comp (measurable_pi_iff.mpr fun i ↦ ?_)
        split_ifs
        · exact (measurable_pi_apply _).comp measurable_fst
        · exact measurable_const
        · exact (measurable_pi_apply i).comp measurable_snd
      exact hcomp.stronglyMeasurable.integral_prod_right'.measurable
    have hT_sq_bound (J : Finset (Fin (j.1 + 1))) :
        ∫ x : Fin (j.1 + 1) → M, (T_fun J x) ^ 2 ∂μj ≤
          (B₀ / t ^ (((d : ℝ) * j.1) / 4)) ^ 2 := by
      let J' := liftSubsetFin hj J
      let G : (Fin (ℓ + 1) → M) → ℝ := fun z ↦
        (∫ y : Fin (ℓ + 1) → M, h (fun i ↦ if i ∈ J' then z i else y i) ∂μℓ) ^ 2
      have hT_sq_eq (z : Fin (ℓ + 1) → M) : (T_fun J (z ∘ emb)) ^ 2 = G z := by
        dsimp only [T_fun, G]
        rw [mul_pow, pow_right_comm (-1 : ℝ), show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [hblend J (z ∘ emb) y]
        congr 1; funext i
        by_cases hiJ : i ∈ J'
        · have hi : i.1 < j.1 + 1 := ((mem_liftSubsetFin_iff hj J i).mp hiJ).1
          simp only [J', hiJ, ↓reduceIte, hi, ↓reduceDIte, Function.comp_apply, emb]
          rfl
        · simp [J', hiJ]
      have hcomp_eq : ∫ x : Fin (j.1 + 1) → M, (T_fun J x) ^ 2 ∂μj =
          ∫ z : Fin (ℓ + 1) → M, (T_fun J (z ∘ emb)) ^ 2 ∂μℓ := by
        have h1 : ∫ x : Fin (j.1 + 1) → M, (T_fun J x) ^ 2 ∂μj =
            ∫ x : Fin (j.1 + 1) → M, (T_fun J x) ^ 2 ∂(Measure.map (fun z i ↦ z (emb i)) μℓ) := by
          rw [hmp.map_eq]
        rw [h1, integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact ((hT_meas J).pow_const 2).aestronglyMeasurable)]
        rfl
      rw [hcomp_eq]; simp_rw [hT_sq_eq]
      have hbd2 := (subset_integral_hodgeUStatKernel_bounds hvol hk hG hS hf ht J').2
      have hcard_le : J'.card - 1 ≤ j.1 := by
        dsimp only [J']
        rw [card_liftSubsetFin hj]
        have hJ : J.card ≤ j.1 + 1 := by simpa using Finset.card_le_univ J
        omega
      have hmono := div_rpow_mono_Ioc hS_pos.le ht
        (Nat.mul_le_mul_left d hcard_le) (4 : ℝ) (by norm_num)
      have hl2_le : (∫ z : Fin (ℓ + 1) → M, G z ∂μℓ) ^ (1 / 2 : ℝ) ≤
          B₀ / t ^ (((d : ℝ) * j.1) / 4) := by
        refine hbd2.trans ?_
        simpa [B₀, d, Nat.cast_mul] using hmono
      have hG_nn : 0 ≤ ∫ z : Fin (ℓ + 1) → M, G z ∂μℓ := integral_nonneg fun z ↦ sq_nonneg _
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hG_nn _) hl2_le 2
      rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hG_nn,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
    have hhk_meas : Measurable (hoeffdingKernel ν h j.1 hj) := by
      rw [hhk_eq]; exact Finset.measurable_sum _ fun J _ ↦ hT_meas J
    have hT_int (J : Finset (Fin (j.1 + 1))) : Integrable (fun x ↦ (T_fun J x) ^ 2) μj := by
      obtain ⟨M', _, hM'⟩ := exists_bound_hodgeUStatKernel (k := k) (f := f) (t := t) hk ht.1 hf
      refine Integrable.of_bound ((hT_meas J).pow_const 2).aestronglyMeasurable (M' ^ 2)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      dsimp only [T_fun]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_integral_le_integral_abs.trans <| (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const M')
        (ae_of_all _ fun _ ↦ hM' _)).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    have hhk_int : Integrable (fun x ↦ (hoeffdingKernel ν h j.1 hj x) ^ 2) μj := by
      rw [hhk_eq]
      refine Integrable.mono' ((integrable_finsetSum Finset.univ fun J _ ↦ hT_int J).const_mul
        ((2 : ℝ) ^ (j.1 + 1))) ((hhk_meas.pow_const 2).aestronglyMeasurable.congr
        (ae_of_all _ fun x ↦ by rw [← hhk_eq])) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Finset (Fin (j.1 + 1)))))
        (f := fun J ↦ T_fun J x)
      simpa using hcs
    have hcard_sq :
        ((Finset.univ : Finset (Finset (Fin (j.1 + 1)))).card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (ℓ + 1)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard_pow) 2
    have hsq_int :
        ∫ x : Fin (j.1 + 1) → M, (hoeffdingKernel ν h j.1 hj x) ^ 2 ∂μj ≤
          (hoeffdingKernelConst ℓ c₁ C₁ C₂ / t ^ (((d : ℝ) * j.1) / 4)) ^ 2 := by
      have hpt : ∀ x, (hoeffdingKernel ν h j.1 hj x) ^ 2 ≤
          ((Finset.univ : Finset (Finset (Fin (j.1 + 1)))).card : ℝ) *
            ∑ J : Finset (Fin (j.1 + 1)), (T_fun J x) ^ 2 := fun x ↦ by
        rw [hhk_eq]
        exact sq_sum_le_card_mul_sum_sq
      calc ∫ x, (hoeffdingKernel ν h j.1 hj x) ^ 2 ∂μj
          ≤ ∫ x, ((Finset.univ : Finset (Finset (Fin (j.1 + 1)))).card : ℝ) *
              ∑ J : Finset (Fin (j.1 + 1)), (T_fun J x) ^ 2 ∂μj :=
            integral_mono hhk_int ((integrable_finsetSum _ fun J _ ↦ hT_int J).const_mul _) hpt
        _ = ((Finset.univ : Finset (Finset (Fin (j.1 + 1)))).card : ℝ) *
              ∑ J : Finset (Fin (j.1 + 1)), ∫ x, (T_fun J x) ^ 2 ∂μj := by
            rw [integral_const_mul, integral_finsetSum _ fun J _ ↦ hT_int J]
        _ ≤ ((Finset.univ : Finset (Finset (Fin (j.1 + 1)))).card : ℝ) *
              ∑ _J : Finset (Fin (j.1 + 1)), (B₀ / t ^ (((d : ℝ) * j.1) / 4)) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun J _ ↦ hT_sq_bound J)
              (Nat.cast_nonneg _)
        _ = ((Finset.univ : Finset (Finset (Fin (j.1 + 1)))).card : ℝ) ^ 2 *
              (B₀ / t ^ (((d : ℝ) * j.1) / 4)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((2 : ℝ) ^ (ℓ + 1)) ^ 2 * (B₀ / t ^ (((d : ℝ) * j.1) / 4)) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_sq (sq_nonneg _)
        _ = (hoeffdingKernelConst ℓ c₁ C₁ C₂ / t ^ (((d : ℝ) * j.1) / 4)) ^ 2 := by
            rw [hoeffdingKernelConst_def]; dsimp only [B₀]; ring
    have hnn : 0 ≤ ∫ x, (hoeffdingKernel ν h j.1 hj x) ^ 2 ∂μj :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hr := Real.rpow_le_rpow hnn hsq_int (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine hr.trans_eq ?_
    have hC_pos := hoeffdingKernelConst_pos ℓ hc₁ hC₁ hC₂
    have ht_pos : 0 < t := ht.1
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num [d]

end HoeffdingKernelBounds

end Papers.arxiv_2504_03427
