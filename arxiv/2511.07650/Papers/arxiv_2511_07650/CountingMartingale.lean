module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import Papers.arxiv_2511_07650.PointProcessQueue

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.ConditionalExpectation
import Papers.arxiv_2511_07650.EmpiricalSurvival
import Papers.arxiv_2511_07650.MarkedCountingHelpers
import Papers.arxiv_2511_07650.MarkedMartingaleStep
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Adapted Counting-Integral Martingale Fourth-Moment Bounds

Provides the discrete-time martingale discretization and `L^4` Burkholder–Davis–Gundy bound for
compensated stochastic integrals with adapted, left-continuous integrands against a marked Poisson
counting measure (`arXiv:2511.07650v2`, `\label{eq:BDG-M_n}`, `\label{eq:sup-X-4th}`):

- `integral_pow_four_marked_sub_intensity_le`: proves via dyadic predictable approximation,
  discrete BDG at exponent `4` (`Martingale.integral_abs_rpow_le_quadraticVariation`),
  Poisson fourth-moment bounds, and Fatou's lemma that
  `E[|∫_{Ioc 0 t × univ} H(u) ψ(u, x) M(du, dx) - ∫_{Ioc 0 t} H(u) (∫ ψ(u, x) dG) dΛ|^4]
    ≤ discreteBdgConst 4 * (40 * Λ(0, t]^2 + 120 * Λ(0, t])`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section DyadicBDGMartingale

private lemma dyadic_martingale_level_bound {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Init : Ω → α} (hInit : Measurable Init)
    {A : Ω → Measure ℝ} {Λ : Measure ℝ} (hA : TauCeti.Probability.IsPoissonRandomMeasure P A Λ)
    [NullSingletonClass Λ] (hΛ : ∀ T ≥ 0, Λ (Ioc 0 T) < ∞) (hA_ord : IsOrderlyCountingMeasure A P)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    {G : Measure ℝ} [IsProbabilityMeasure G] (hV_law : ∀ i, HasLaw (V i) G P)
    (hInitA : IndepFun Init A P)
    (hInitA_V : IndepFun (fun ω ↦ (Init ω, A ω)) (fun ω i ↦ V i ω) P)
    {t : ℝ} (ht_pos : 0 < t) (m : ℕ)
    {H' : ℕ → Ω → ℝ}
    (hH'_prop : ∀ k : ℕ,
      Measurable[(MeasurableSpace.comap
        (fun ω ↦ (Init ω, (A ω).restrict (Ioc 0 ((k : ℝ) * t / (2 : ℝ) ^ m)),
          fun i : ℕ ↦ if i < ⌊(A ω).real (Ioc 0 ((k : ℝ) * t / (2 : ℝ) ^ m))⌋₊
            then V i ω else 0))
        inferInstance)] (H' k) ∧
      (∀ ω, 0 ≤ H' k ω ∧ H' k ω ≤ 1))
    {ψ : ℝ → ℝ → ℝ} (hψ_meas : Measurable (Function.uncurry ψ))
    (hψ_bd : ∀ u x, 0 ≤ ψ u x ∧ ψ u x ≤ 1)
    {Ψ : ℝ → ℝ} (hΨ_def : ∀ u, Ψ u = ∫ x, ψ u x ∂G) (hΨ_bd : ∀ u, 0 ≤ Ψ u ∧ Ψ u ≤ 1)
    (hm_le1 : ∀ k : ℕ, k < 2 ^ m →
      Λ.real (Ioc ((k : ℝ) * t / (2 : ℝ) ^ m) (((k : ℝ) + 1) * t / (2 : ℝ) ^ m)) ≤ 1) :
    ∃ M_m : Ω → ℝ, Measurable M_m ∧
      (M_m =ᵐ[P] fun ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        let u0 := (k : ℝ) * t / (2 : ℝ) ^ m
        let u1 := ((k : ℝ) + 1) * t / (2 : ℝ) ^ m
        H' k ω *
          ((∫ p in Ioc u0 u1 ×ˢ univ, ψ p.1 p.2 ∂(markedCountingMeasure A V ω)) -
            ∫ x in Ioc u0 u1, Ψ x ∂Λ)) ∧
      Integrable (fun ω ↦ |M_m ω| ^ (4 : ℕ)) P ∧
      ∫ ω, |M_m ω| ^ (4 : ℕ) ∂P ≤
        discreteBdgConst 4 * (40 * (Λ.real (Ioc 0 t)) ^ 2 + 120 * Λ.real (Ioc 0 t)) := by
  let u (k : ℕ) : ℝ := (k : ℝ) * t / (2 : ℝ) ^ m
  have hu_mono : Monotone u := fun a b hab ↦ by dsimp only [u]; gcongr
  have hu_nn (k : ℕ) : 0 ≤ u k := by dsimp only [u]; positivity
  let Ik (k : ℕ) : Set ℝ := Ioc (u k) (u (k + 1))
  let g (k : ℕ) (ω : Ω) : α × Measure ℝ × (ℕ → ℝ) :=
    (Init ω, (A ω).restrict (Ioc 0 (u k)),
      fun i : ℕ ↦ if i < ⌊(A ω).real (Ioc 0 (u k))⌋₊ then V i ω else 0)
  have hg_meas (k : ℕ) : Measurable (g k) := by
    refine hInit.prodMk (((hA.restrict measurableSet_Ioc).measurable).prodMk ?_)
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hK_meas : Measurable fun ω ↦ ⌊(A ω).real (Ioc 0 (u k))⌋₊ :=
      Nat.measurable_floor.comp ((measurable_measure_real measurableSet_Ioc).comp hA.measurable)
    exact (hV_meas i).ite (measurableSet_lt measurable_const hK_meas) measurable_const
  let sigmaPast (k : ℕ) : MeasurableSpace Ω := MeasurableSpace.comap (g k) inferInstance
  let ℱ : Filtration ℕ inferInstance := {
    seq := fun k ↦ ⨆ j ≤ k, sigmaPast j
    mono' := fun a b hab ↦ biSup_mono fun j hj ↦ hj.trans hab
    le' := fun k ↦ iSup₂_le fun j _ ↦ (hg_meas j).comap_le
  }
  let termSum (k : ℕ) (μ : Measure ℝ) (v : ℕ → ℝ) : ℝ :=
    ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (u (k + 1)))⌋₊,
      if countingJumpTime μ i ≠ ∞ ∧ u k < (countingJumpTime μ i).toReal ∧
          (countingJumpTime μ i).toReal ≤ u (k + 1)
      then ψ (countingJumpTime μ i).toReal (v i) else 0
  let Δ (k : ℕ) (ω : Ω) : ℝ :=
    if k < 2 ^ m then
      termSum k ((A ω).restrict (Ioc 0 (u (k + 1)))) (fun i ↦ V i ω) - ∫ x in Ik k, Ψ x ∂Λ
    else 0
  have htermSum_meas (k : ℕ) :
      Measurable fun p : Measure ℝ × (ℕ → ℝ) ↦ termSum k p.1 p.2 := by
    refine measurable_finsetRange_sum
      (fun p : Measure ℝ × (ℕ → ℝ) ↦ ⌊p.1.real (Ioc 0 (u (k + 1)))⌋₊)
      (Nat.measurable_floor.comp ((measurable_measure_real measurableSet_Ioc).comp measurable_fst))
      (fun i (p : Measure ℝ × (ℕ → ℝ)) ↦
        if countingJumpTime p.1 i ≠ ∞ ∧ u k < (countingJumpTime p.1 i).toReal ∧
            (countingJumpTime p.1 i).toReal ≤ u (k + 1)
        then ψ (countingJumpTime p.1 i).toReal (p.2 i) else 0) fun i ↦ ?_
    have hTi : Measurable fun p : Measure ℝ × (ℕ → ℝ) ↦ countingJumpTime p.1 i :=
      (measurable_countingJumpTime i).comp measurable_fst
    have hTr : Measurable fun p : Measure ℝ × (ℕ → ℝ) ↦ (countingJumpTime p.1 i).toReal :=
      ENNReal.measurable_toReal.comp hTi
    have hcond : MeasurableSet {p : Measure ℝ × (ℕ → ℝ) |
        countingJumpTime p.1 i ≠ ∞ ∧ u k < (countingJumpTime p.1 i).toReal ∧
          (countingJumpTime p.1 i).toReal ≤ u (k + 1)} :=
      (measurableSet_eq_fun hTi measurable_const).compl.inter
        ((measurableSet_lt measurable_const hTr).inter (measurableSet_le hTr measurable_const))
    exact (hψ_meas.comp (hTr.prodMk ((measurable_pi_apply i).comp measurable_snd))).ite hcond
      measurable_const
  have hΔ_meas (k : ℕ) : Measurable[ℱ (k + 1)] (Δ k) := by
    by_cases hk : k < 2 ^ m
    · let φ : (α × Measure ℝ × (ℕ → ℝ)) → ℝ := fun x ↦
        termSum k x.2.1 x.2.2 - ∫ y in Ik k, Ψ y ∂Λ
      have hφ_meas : Measurable φ :=
        (htermSum_meas k).comp measurable_snd |>.sub_const (∫ y in Ik k, Ψ y ∂Λ)
      have hcomp : Δ k = φ ∘ g (k + 1) := by
        ext ω
        simp only [Δ, hk, ↓reduceIte, Function.comp_apply, φ, termSum]
        have hreal : ((A ω).restrict (Ioc 0 (u (k + 1)))).real (Ioc 0 (u (k + 1))) =
            (A ω).real (Ioc 0 (u (k + 1))) := by
          rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_self,
            measureReal_def]
        dsimp only [g]
        rw [hreal]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < ⌊(A ω).real (Ioc 0 (u (k + 1)))⌋₊ := Finset.mem_range.mp hi
        simp only [hi_lt, ↓reduceIte]
      rw [hcomp]
      intro s hs
      exact le_iSup₂ (f := fun j (_ : j ≤ k + 1) ↦ sigmaPast j) (k + 1) le_rfl _
        ⟨φ ⁻¹' s, hφ_meas hs, rfl⟩
    · simp only [Δ, hk, ↓reduceIte]
      exact measurable_const
  have hΨ_meas : Measurable Ψ := by
    rw [show Ψ = fun u ↦ ∫ x, ψ u x ∂G from funext hΨ_def]
    exact hψ_meas.stronglyMeasurable.integral_prod_right.measurable
  have hΔ_le (k : ℕ) (ω : Ω) :
      |Δ k ω| ≤ (⌊(A ω).real (Ioc 0 (u (k + 1)))⌋₊ : ℝ) + Λ.real (Ik k) := by
    by_cases hk : k < 2 ^ m
    · simp only [Δ, hk, ↓reduceIte]
      have hsum_nn : 0 ≤ termSum k ((A ω).restrict (Ioc 0 (u (k + 1)))) (fun i ↦ V i ω) := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        split_ifs
        · exact (hψ_bd _ _).1
        · exact le_rfl
      have hsum_le : termSum k ((A ω).restrict (Ioc 0 (u (k + 1)))) (fun i ↦ V i ω) ≤
          ⌊(A ω).real (Ioc 0 (u (k + 1)))⌋₊ := by
        have hreal : ((A ω).restrict (Ioc 0 (u (k + 1)))).real (Ioc 0 (u (k + 1))) =
            (A ω).real (Ioc 0 (u (k + 1))) := by
          rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_self,
            measureReal_def]
        dsimp only [termSum]
        rw [hreal]
        calc _ ≤ ∑ _i ∈ Finset.range ⌊(A ω).real (Ioc 0 (u (k + 1)))⌋₊, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs
              · exact (hψ_bd _ _).2
              · exact zero_le_one
          _ = ⌊(A ω).real (Ioc 0 (u (k + 1)))⌋₊ := by simp
      have hInt_nn : 0 ≤ ∫ x in Ik k, Ψ x ∂Λ :=
        setIntegral_nonneg measurableSet_Ioc fun x _ ↦ (hΨ_bd x).1
      have hInt_le : ∫ x in Ik k, Ψ x ∂Λ ≤ Λ.real (Ik k) := by
        have hΛ_Ik : Λ (Ik k) < ∞ :=
          (measure_mono (Ioc_subset_Ioc_left (hu_nn k))).trans_lt (hΛ (u (k + 1)) (hu_nn (k + 1)))
        have : IsFiniteMeasure (Λ.restrict (Ik k)) := ⟨by simpa using hΛ_Ik⟩
        have hΨ_int : IntegrableOn Ψ (Ik k) Λ :=
          Integrable.of_bound hΨ_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (hΨ_bd x).1]; exact (hΨ_bd x).2)
        calc ∫ x in Ik k, Ψ x ∂Λ ≤ ∫ _x in Ik k, (1 : ℝ) ∂Λ :=
              setIntegral_mono_on hΨ_int (integrableOn_const hΛ_Ik.ne) measurableSet_Ioc
                fun x _ ↦ (hΨ_bd x).2
          _ = Λ.real (Ik k) := by simp
      rw [abs_le]
      have hK_nn : (0 : ℝ) ≤ ⌊(A ω).real (Ioc 0 (u (k + 1)))⌋₊ := Nat.cast_nonneg _
      have hL_nn : 0 ≤ Λ.real (Ik k) := ENNReal.toReal_nonneg
      exact ⟨by linarith, by linarith⟩
    · simp only [Δ, hk, ↓reduceIte, abs_zero]
      positivity
  have hfloor_L4 (S : Set ℝ) (hS : MeasurableSet S) (hΛS : Λ S < ∞) :
      Integrable (fun ω ↦ (⌊(A ω).real S⌋₊ : ℝ) ^ (4 : ℕ)) P := by
    let rS : ℝ≥0 := (Λ S).toNNReal
    have hlaw : HasLaw (fun ω ↦ ⌊(A ω).real S⌋₊) (poissonMeasure rS) P := by
      convert hA.hasLaw_natFloor hS hΛS using 2 with ω
      rw [measureReal_def, floor_toReal_eq_floor_toNNReal]
    have hpow : Integrable (fun k : ℕ ↦ (k : ℝ) ^ (4 : ℕ)) (poissonMeasure rS) := by
      simpa [Real.rpow_natCast] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure rS (by norm_num : (0 : ℝ) ≤ 4)
    exact hlaw.integrable_fun_comp hpow
  have hnat_cast_meas : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hΔ_L4 (k : ℕ) : MemLp (Δ k) 4 P := by
    have hK_meas : Measurable fun ω ↦ (⌊(A ω).real (Ioc 0 (u (k + 1)))⌋₊ : ℝ) :=
      hnat_cast_meas.comp (Nat.measurable_floor.comp
        ((measurable_measure_real measurableSet_Ioc).comp hA.measurable))
    have hK_L4 : MemLp (fun ω ↦ (⌊(A ω).real (Ioc 0 (u (k + 1)))⌋₊ : ℝ)) 4 P := by
      refine (memLp_norm_rpow_iff hK_meas.aestronglyMeasurable
        (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp)).mp ?_
      rw [ENNReal.div_self (by norm_num) (by simp), memLp_one_iff_integrable]
      simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast] using
        hfloor_L4 (Ioc 0 (u (k + 1))) measurableSet_Ioc (hΛ (u (k + 1)) (hu_nn (k + 1)))
    have hbd_L4 : MemLp (fun ω ↦ (⌊(A ω).real (Ioc 0 (u (k + 1)))⌋₊ : ℝ) + Λ.real (Ik k)) 4 P :=
      hK_L4.add (memLp_const _)
    refine hbd_L4.mono' ((hΔ_meas k).mono (ℱ.le (k + 1)) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hΔ_le k ω
  have hstep_L4 (k : ℕ) : MemLp (fun ω ↦ H' k ω * Δ k ω) 4 P :=
    (hΔ_L4 k).mono (((hH'_prop k).1.mono ((le_iSup₂ (f := fun j (_ : j ≤ k) ↦ sigmaPast j) k
        le_rfl).trans (ℱ.le k)) le_rfl).mul
      ((hΔ_meas k).mono (ℱ.le (k + 1)) le_rfl)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simp_rw [Real.norm_eq_abs]
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (by
          rw [abs_of_nonneg ((hH'_prop k).2 ω).1]; exact ((hH'_prop k).2 ω).2))
  have hstep_int (k : ℕ) : Integrable (fun ω ↦ H' k ω * Δ k ω) P :=
    (hstep_L4 k).integrable (by norm_num)
  have hΔ_ae_eq : ∀ᵐ ω ∂P, ∀ k < 2 ^ m,
      Δ k ω = (∫ p in Ik k ×ˢ univ, ψ p.1 p.2 ∂(markedCountingMeasure A V ω)) -
        ∫ x in Ik k, Ψ x ∂Λ := by
    filter_upwards [hA_ord] with ω hω k hk
    simp only [Δ, hk, ↓reduceIte]
    congr 1
    let q := ⌊(A ω).real (Ioc 0 (u k))⌋₊
    let mIk := ⌊(A ω).real (Ik k)⌋₊
    let mJ := ⌊(A ω).real (Ioc 0 (u (k + 1)))⌋₊
    have hshift0 := restrict_Ioc_shift_jumpTimes (μ := A ω) hω.1 hω.2.2 le_rfl (hu_nn (k + 1))
    have hq0 : ⌊(A ω).real (Ioc 0 0)⌋₊ = 0 := by simp
    simp only [hq0, zero_add] at hshift0
    have hshiftk := restrict_Ioc_shift_jumpTimes (μ := A ω) hω.1 hω.2.2 (hu_nn k)
      (hu_mono (Nat.le_succ k))
    obtain ⟨m0', hm0', hm0'r⟩ := orderly_count_nat hω.1 hω.2.2 (hu_nn k)
    obtain ⟨m1', hm1', hm1'r⟩ := orderly_count_nat hω.1 hω.2.2 (hu_nn (k + 1))
    have hsub_union : Ioc 0 (u (k + 1)) = Ioc 0 (u k) ∪ Ik k :=
      (Ioc_union_Ioc_eq_Ioc (hu_nn k) (hu_mono (Nat.le_succ k))).symm
    have hdisj_ik : Disjoint (Ioc 0 (u k)) (Ik k) := Ioc_disjoint_Ioc_of_le le_rfl
    have hm_add : (A ω) (Ioc 0 (u (k + 1))) = (A ω) (Ioc 0 (u k)) + (A ω) (Ik k) := by
      rw [hsub_union, measure_union hdisj_ik measurableSet_Ioc]
    have hIk_lt : (A ω) (Ik k) < ∞ :=
      (measure_mono (Ioc_subset_Ioc_left (hu_nn k))).trans_lt (hω.2.2 _ (hu_nn (k + 1)))
    have hreal_add : (A ω).real (Ioc 0 (u (k + 1))) =
        (A ω).real (Ioc 0 (u k)) + (A ω).real (Ik k) := by
      rw [measureReal_def, hm_add, ENNReal.toReal_add (hω.2.2 _ (hu_nn k)).ne hIk_lt.ne,
        measureReal_def, measureReal_def]
    have hq_eq : q = m0' := by dsimp [q]; rw [hm0'r, Nat.floor_natCast]
    have hmJ_eq : mJ = m1' := by dsimp [mJ]; rw [hm1'r, Nat.floor_natCast]
    have hm_le : m0' ≤ m1' := by
      have : (m0' : ℝ≥0∞) ≤ m1' := hm0' ▸ hm1' ▸
        measure_mono (Ioc_subset_Ioc_right (hu_mono (Nat.le_succ k)))
      exact_mod_cast this
    have hIk_real : (A ω).real (Ik k) = ((m1' - m0' : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm_le]
      linarith [hm0'r, hm1'r, hreal_add]
    have hmIk_eq : mIk = m1' - m0' := by dsimp [mIk]; rw [hIk_real, Nat.floor_natCast]
    have hmJ_add : mJ = q + mIk := by rw [hmJ_eq, hq_eq, hmIk_eq]; omega
    have hsum_eq : termSum k ((A ω).restrict (Ioc 0 (u (k + 1)))) (fun i ↦ V i ω) =
        ∑ r ∈ Finset.range mIk,
          ψ (countingJumpTime (A ω) (q + r)).toReal (V (q + r) ω) := by
      have hreal : ((A ω).restrict (Ioc 0 (u (k + 1)))).real (Ioc 0 (u (k + 1))) =
          (A ω).real (Ioc 0 (u (k + 1))) := by
        rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_self, measureReal_def]
      dsimp only [termSum]
      rw [hreal]
      change ∑ i ∈ Finset.range mJ, _ = _
      have hterm_eq : ∑ i ∈ Finset.range mJ,
          (if countingJumpTime ((A ω).restrict (Ioc 0 (u (k + 1)))) i ≠ ∞ ∧
              u k < (countingJumpTime ((A ω).restrict (Ioc 0 (u (k + 1)))) i).toReal ∧
              (countingJumpTime ((A ω).restrict (Ioc 0 (u (k + 1)))) i).toReal ≤ u (k + 1)
          then ψ (countingJumpTime ((A ω).restrict (Ioc 0 (u (k + 1)))) i).toReal (V i ω)
          else 0) =
          ∑ i ∈ Finset.range mJ,
            if q ≤ i ∧ i < q + mIk then ψ (countingJumpTime (A ω) i).toReal (V i ω) else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i < mJ := Finset.mem_range.mp hi
        have hjt := hshift0.1 i hi'
        rw [hjt]
        have hcond : (countingJumpTime (A ω) i ≠ ∞ ∧ u k < (countingJumpTime (A ω) i).toReal ∧
            (countingJumpTime (A ω) i).toReal ≤ u (k + 1)) ↔ (q ≤ i ∧ i < q + mIk) := by
          simpa [Ik, mem_Ioc, and_assoc] using hshiftk.2 i
        simp_rw [hcond]
      rw [hterm_eq, hmJ_add, Finset.sum_range_add]
      have hzero : ∑ i ∈ Finset.range q,
          (if q ≤ i ∧ i < q + mIk then ψ (countingJumpTime (A ω) i).toReal (V i ω) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have : ¬ (q ≤ i) := Nat.not_le_of_lt (Finset.mem_range.mp hi)
          simp [this]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : q ≤ q + r ∧ q + r < q + mIk := ⟨Nat.le_add_right q r,
        Nat.add_lt_add_left (Finset.mem_range.mp hr) q⟩
      simp [hr']
    rw [hsum_eq, setIntegral_markedCountingMeasure_subinterval_sum (A := A) (V := V) hω.1 hω.2.2
      (hu_nn k) (hu_mono (Nat.le_succ k)) (fun p ↦ ψ p.1 p.2)]
  let M : ℕ → Ω → ℝ := fun r ω ↦ ∑ k ∈ Finset.range r, H' k ω * Δ k ω
  have hM_adapt : StronglyAdapted ℱ M := fun r ↦ by
    change StronglyMeasurable[ℱ r] fun ω ↦ ∑ k ∈ Finset.range r, H' k ω * Δ k ω
    refine Finset.stronglyMeasurable_fun_sum (Finset.range r) fun k hk ↦ ?_
    have hk_lt : k + 1 ≤ r := Finset.mem_range.mp hk
    have hH_sm : StronglyMeasurable[ℱ r] (H' k) :=
      ((hH'_prop k).1.mono ((le_iSup₂ (f := fun j (_ : j ≤ k) ↦ sigmaPast j) k le_rfl).trans
        (ℱ.mono (Nat.le_of_succ_le hk_lt))) le_rfl).stronglyMeasurable
    have hΔ_sm : StronglyMeasurable[ℱ r] (Δ k) :=
      ((hΔ_meas k).mono (ℱ.mono hk_lt) le_rfl).stronglyMeasurable
    exact hH_sm.mul hΔ_sm
  have hM_int (r : ℕ) : Integrable (M r) P := by
    change Integrable (fun ω ↦ ∑ k ∈ Finset.range r, H' k ω * Δ k ω) P
    exact integrable_finsetSum _ fun k _ ↦ hstep_int k
  have hstep_zero (k : ℕ) : P[fun ω ↦ H' k ω * Δ k ω | ℱ k] =ᵐ[P] 0 := by
    by_cases hk : k < 2 ^ m
    · have h0 : P[fun ω ↦ H' k ω * Δ k ω | sigmaPast k] =ᵐ[P] 0 :=
        dyadic_step_condExp_zero hInit hA hΛ hA_ord hV_meas hV_indep hV_law hInitA
          hInitA_V (hu_nn k) (hu_mono (Nat.le_succ k)) (hH'_prop k).1 (hH'_prop k).2
          hψ_meas hψ_bd hΨ_def ((hΔ_L4 k).integrable (by norm_num))
          (by filter_upwards [hΔ_ae_eq] with ω hω; exact hω k hk)
      let Ek : Set Ω := {ω | A ω (Ioc 0 (u k)) < ∞}
      have hEk_past : MeasurableSet[sigmaPast k] Ek := by
        let Tk : Set (α × Measure ℝ × (ℕ → ℝ)) := {x | x.2.1 (Ioc 0 (u k)) < ∞}
        have hTk : MeasurableSet Tk :=
          ((Measure.measurable_coe measurableSet_Ioc).comp
            (measurable_fst.comp measurable_snd)) measurableSet_Iio
        have heq : Ek = g k ⁻¹' Tk := by
          ext ω
          simp [Ek, Tk, g, Measure.restrict_apply measurableSet_Ioc]
        rw [heq]
        exact ⟨Tk, hTk, rfl⟩
      have hEk_ae : ∀ᵐ ω ∂P, ω ∈ Ek := hA.ae_lt_top measurableSet_Ioc (hΛ (u k) (hu_nn k))
      let mS : MeasurableSpace Ω := {
        MeasurableSet' := fun C ↦ MeasurableSet[sigmaPast k] (C ∩ Ek)
        measurableSet_empty := by simp [MeasurableSet.empty]
        measurableSet_compl := fun C hC ↦ by
          have hcompl : Cᶜ ∩ Ek = Ek \ (C ∩ Ek) := by
            ext ω
            by_cases hCω : ω ∈ C <;> by_cases hEω : ω ∈ Ek <;> simp [hCω, hEω]
          rw [hcompl]
          exact hEk_past.diff hC
        measurableSet_iUnion := fun f hf ↦ by
          rw [iUnion_inter]
          exact MeasurableSet.iUnion hf
      }
      have hFk_le_mS : ℱ k ≤ mS := by
        refine iSup₂_le fun j hjk C ⟨T, hT, hCT⟩ ↦ ?_
        subst hCT
        let π : (α × Measure ℝ × (ℕ → ℝ)) → (α × Measure ℝ × (ℕ → ℝ)) := fun x ↦
          (x.1, x.2.1.restrict (Ioc 0 (u j)),
            fun i ↦ if i < ⌊x.2.1.real (Ioc 0 (u j))⌋₊ then x.2.2 i else 0)
        have hπ_meas : Measurable π := by
          refine measurable_fst.prodMk ((measurable_measure_restrict measurableSet_Ioc).comp
            (measurable_fst.comp measurable_snd) |>.prodMk ?_)
          refine measurable_pi_iff.mpr fun i ↦ ?_
          have hK_meas : Measurable fun x : α × Measure ℝ × (ℕ → ℝ) ↦
              ⌊x.2.1.real (Ioc 0 (u j))⌋₊ :=
            Nat.measurable_floor.comp ((measurable_measure_real measurableSet_Ioc).comp
              (measurable_fst.comp measurable_snd))
          exact (measurable_pi_apply i |>.comp (measurable_snd.comp measurable_snd)).ite
            (measurableSet_lt measurable_const hK_meas) measurable_const
        have hcomp_Ek : ∀ ω ∈ Ek, g j ω = π (g k ω) := by
          intro ω hω
          simp only [g, π, Prod.mk.injEq, true_and]
          have hsub : Ioc 0 (u j) ⊆ Ioc 0 (u k) := Ioc_subset_Ioc_right (hu_mono hjk)
          have hres : (A ω).restrict (Ioc 0 (u j)) =
              ((A ω).restrict (Ioc 0 (u k))).restrict (Ioc 0 (u j)) := by
            rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
          have hreal : ((A ω).restrict (Ioc 0 (u k))).real (Ioc 0 (u j)) =
              (A ω).real (Ioc 0 (u j)) := by
            rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
              inter_eq_left.mpr hsub, measureReal_def]
          refine ⟨hres, funext fun i ↦ ?_⟩
          rw [hreal]
          by_cases h1 : i < ⌊(A ω).real (Ioc 0 (u j))⌋₊
          · have hle_num : ⌊(A ω).real (Ioc 0 (u j))⌋₊ ≤ ⌊(A ω).real (Ioc 0 (u k))⌋₊ :=
              Nat.floor_mono (measureReal_mono hsub hω.ne)
            have h2 : i < ⌊(A ω).real (Ioc 0 (u k))⌋₊ := h1.trans_le hle_num
            simp [h1, h2]
          · simp [h1]
        have heq : (g j ⁻¹' T) ∩ Ek = (g k ⁻¹' (π ⁻¹' T)) ∩ Ek := by
          ext ω
          simp only [mem_inter_iff, mem_preimage]
          exact and_congr_left fun hω ↦ by rw [hcomp_Ek ω hω]
        change MeasurableSet[sigmaPast k] ((g j ⁻¹' T) ∩ Ek)
        rw [heq]
        exact MeasurableSet.inter ⟨π ⁻¹' T, hπ_meas hT, rfl⟩ hEk_past
      refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (hstep_int k)
        (fun _ _ _ ↦ integrableOn_zero) (fun B hB _ ↦ ?_)
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      simp only [integral_zero]
      have hBE_past : MeasurableSet[sigmaPast k] (B ∩ Ek) := hFk_le_mS B hB
      have hBE_ae : (B : Set Ω) =ᵐ[P] (B ∩ Ek : Set Ω) := by
        filter_upwards [hEk_ae] with ω hω
        simp [hω]
      rw [setIntegral_congr_set hBE_ae,
        ← setIntegral_condExp (hg_meas k).comap_le (hstep_int k) hBE_past]
      rw [setIntegral_congr_ae ((hg_meas k).comap_le _ hBE_past) (h0.mono fun _ h _ ↦ h)]
      simp
    · simp only [Δ, hk, ↓reduceIte, mul_zero]
      exact (condExp_zero : P[(0 : Ω → ℝ) | ℱ k] = 0).eventuallyEq
  have hM_mg : Martingale M ℱ P := by
    refine ⟨hM_adapt, fun a b hab ↦ ?_⟩
    induction b, hab using Nat.le_induction with
    | base => exact (condExp_of_stronglyMeasurable (ℱ.le a) (hM_adapt a) (hM_int a)).eventuallyEq
    | succ b hab' ih =>
      have hM_succ : M (b + 1) = M b + fun ω ↦ H' b ω * Δ b ω := by
        ext ω; exact Finset.sum_range_succ _ b
      rw [hM_succ]
      refine (condExp_add (hM_int b) (hstep_int b) (ℱ a)).trans ?_
      have hcond_step : P[fun ω ↦ H' b ω * Δ b ω | ℱ a] =ᵐ[P] 0 := by
        have htower := (condExp_condExp_of_le (ℱ.mono hab') (ℱ.le b) (μ := P)
          (f := fun ω ↦ H' b ω * Δ b ω)).symm
        have hzero : P[P[fun ω ↦ H' b ω * Δ b ω | ℱ b] | ℱ a] =ᵐ[P] P[(0 : Ω → ℝ) | ℱ a] :=
          condExp_congr_ae (hstep_zero b)
        exact htower.trans (hzero.trans (by rw [condExp_zero]))
      filter_upwards [ih, hcond_step] with ω h1 h2
      simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
      linarith
  have hM0 : ∀ ω, M 0 ω = 0 := fun ω ↦ by simp [M]
  let Z_k (k : ℕ) (ω : Ω) : ℝ :=
    if k < 2 ^ m then 2 * (⌊(A ω).real (Ik k)⌋₊ : ℝ) ^ 2 + 2 * (Λ.real (Ik k)) ^ 2 else 0
  have hZ_k_meas (k : ℕ) : Measurable (Z_k k) := by
    by_cases hk : k < 2 ^ m
    · simp only [Z_k, hk, ↓reduceIte]
      exact ((hnat_cast_meas.comp (Nat.measurable_floor.comp
        ((measurable_measure_real measurableSet_Ioc).comp hA.measurable))).pow_const 2
        |>.const_mul 2).add_const _
    · simp only [Z_k, hk, ↓reduceIte]; exact measurable_const
  have hZ_k_nn (k : ℕ) (ω : Ω) : 0 ≤ Z_k k ω := by
    dsimp only [Z_k]; split_ifs <;> positivity
  have hZ_k_indep : iIndepFun Z_k P := by
    have hdisj_Ik : Pairwise (Disjoint on Ik) := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with h | h
      · exact Ioc_disjoint_Ioc_of_le (hu_mono (Nat.succ_le_of_lt h))
      · exact (Ioc_disjoint_Ioc_of_le (hu_mono (Nat.succ_le_of_lt h))).symm
    have hA_indep := hA.iIndepFun_restrict (fun _ ↦ measurableSet_Ioc) hdisj_Ik
    let ψ_k (k : ℕ) (μ : Measure ℝ) : ℝ :=
      if k < 2 ^ m then 2 * (⌊μ.real (Ik k)⌋₊ : ℝ) ^ 2 + 2 * (Λ.real (Ik k)) ^ 2 else 0
    have hψ_k_meas (k : ℕ) : Measurable (ψ_k k) := by
      by_cases hk : k < 2 ^ m
      · simp only [ψ_k, hk, ↓reduceIte]
        exact ((hnat_cast_meas.comp (Nat.measurable_floor.comp
          (measurable_measure_real measurableSet_Ioc))).pow_const 2
          |>.const_mul 2).add_const _
      · simp only [ψ_k, hk, ↓reduceIte]; exact measurable_const
    have hcomp : Z_k = fun k ω ↦ ψ_k k ((A ω).restrict (Ik k)) := by
      funext k ω
      dsimp only [Z_k, ψ_k]
      split_ifs
      · simp only [Ik, measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_self]
      · rfl
    rw [hcomp]
    exact hA_indep.comp ψ_k hψ_k_meas
  have hZ_k_props (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      (Integrable (fun ω ↦ Z_k k ω ^ 2) P ∧ Integrable (Z_k k) P) ∧
        (∫ ω, Z_k k ω ∂P ≤ 6 * Λ.real (Ik k) ∧ ∫ ω, Z_k k ω ^ 2 ∂P ≤ 80 * Λ.real (Ik k)) := by
    have hk' : k < 2 ^ m := Finset.mem_range.mp hk
    have hΛ_Ik : Λ (Ik k) < ∞ :=
      (measure_mono (Ioc_subset_Ioc_left (hu_nn k))).trans_lt (hΛ (u (k + 1)) (hu_nn (k + 1)))
    let r_k : ℝ≥0 := (Λ (Ik k)).toNNReal
    have hr_eq : (r_k : ℝ) = Λ.real (Ik k) := rfl
    have hr1 : (r_k : ℝ) ≤ 1 := by
      rw [hr_eq]; simpa [Ik, u, Nat.cast_add, Nat.cast_one] using hm_le1 k hk'
    have hmom := poisson_sq_add_const_moments r_k hr1
    have hlaw_cast : HasLaw (fun ω ↦ (⌊(A ω).real (Ik k)⌋₊ : ℝ)) Po(ℝ, r_k) P := by
      have hlaw0 : HasLaw (fun ω ↦ ⌊(A ω).real (Ik k)⌋₊) (poissonMeasure r_k) P := by
        convert hA.hasLaw_natFloor measurableSet_Ioc hΛ_Ik using 2 with ω
        rw [measureReal_def, floor_toReal_eq_floor_toNNReal]
      exact (hasLaw_map (P := poissonMeasure r_k) hnat_cast_meas.aemeasurable).comp hlaw0
    let f_z : ℝ → ℝ := fun x ↦ 2 * x ^ 2 + 2 * (r_k : ℝ) ^ 2
    have hfz_meas : Measurable f_z := ((measurable_id.pow_const 2).const_mul 2).add_const _
    have hZ_eq_fz : Z_k k = f_z ∘ (fun ω ↦ (⌊(A ω).real (Ik k)⌋₊ : ℝ)) := by
      ext ω; simp [Z_k, hk', f_z, hr_eq]
    have hInt1 : Integrable (Z_k k) P := by
      rw [hZ_eq_fz]; exact hlaw_cast.integrable_comp hmom.2.1
    have hInt2 : Integrable (fun ω ↦ Z_k k ω ^ 2) P := by
      rw [show (fun ω ↦ Z_k k ω ^ 2) = (fun x ↦ (f_z x) ^ 2) ∘
          (fun ω ↦ (⌊(A ω).real (Ik k)⌋₊ : ℝ)) by ext ω; simp [Z_k, hk', f_z, hr_eq]]
      exact hlaw_cast.integrable_comp hmom.1
    have hE1 : ∫ ω, Z_k k ω ∂P ≤ 6 * Λ.real (Ik k) := by
      rw [hZ_eq_fz, hlaw_cast.integral_comp hfz_meas.aestronglyMeasurable, ← hr_eq]
      exact hmom.2.2.1
    have hE2 : ∫ ω, Z_k k ω ^ 2 ∂P ≤ 80 * Λ.real (Ik k) := by
      rw [show (fun ω ↦ Z_k k ω ^ 2) = (fun x ↦ (f_z x) ^ 2) ∘
          (fun ω ↦ (⌊(A ω).real (Ik k)⌋₊ : ℝ)) by ext ω; simp [Z_k, hk', f_z, hr_eq],
        hlaw_cast.integral_comp (hfz_meas.pow_const 2).aestronglyMeasurable, ← hr_eq]
      exact hmom.2.2.2
    exact ⟨⟨hInt2, hInt1⟩, ⟨hE1, hE2⟩⟩
  have hsum_bd := indep_sum_sq_bound hZ_k_meas hZ_k_nn hZ_k_indep (Finset.range (2 ^ m))
    (fun k ↦ Λ.real (Ik k)) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun k hk ↦ (hZ_k_props k hk).1) (fun k hk ↦ (hZ_k_props k hk).2)
  have hsum_Λ : ∑ k ∈ Finset.range (2 ^ m), Λ.real (Ik k) = Λ.real (Ioc 0 t) := by
    have hrec : ∀ r : ℕ, ∑ k ∈ Finset.range r, Λ.real (Ik k) = Λ.real (Ioc 0 (u r)) := by
      intro r
      induction r with
      | zero => simp [u]
      | succ r ih =>
        rw [Finset.sum_range_succ, ih]
        have hsub : Ioc 0 (u (r + 1)) = Ioc 0 (u r) ∪ Ik r :=
          (Ioc_union_Ioc_eq_Ioc (hu_nn r) (hu_mono (Nat.le_succ r))).symm
        have hdisj : Disjoint (Ioc 0 (u r)) (Ik r) := Ioc_disjoint_Ioc_of_le le_rfl
        have h1 : Λ (Ioc 0 (u r)) ≠ ∞ := (hΛ (u r) (hu_nn r)).ne
        have h2 : Λ (Ik r) ≠ ∞ :=
          ((measure_mono (Ioc_subset_Ioc_left (hu_nn r))).trans_lt
            (hΛ (u (r + 1)) (hu_nn (r + 1)))).ne
        rw [measureReal_def, measureReal_def, measureReal_def, hsub,
          measure_union hdisj measurableSet_Ioc, ENNReal.toReal_add h1 h2]
    have hu_top : u (2 ^ m) = t := by dsimp only [u]; push_cast; field_simp
    rw [hrec (2 ^ m), hu_top]
  rw [hsum_Λ] at hsum_bd
  have hqv_le_ae : ∀ᵐ ω ∂P, quadraticVariation M (2 ^ m) ω ≤
      ∑ k ∈ Finset.range (2 ^ m), Z_k k ω := by
    filter_upwards [hA_ord, hΔ_ae_eq] with ω hω hΔω
    rw [quadraticVariation_def]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' : k < 2 ^ m := Finset.mem_range.mp hk
    have hdiff : M (k + 1) ω - M k ω = H' k ω * Δ k ω := by
      dsimp only [M]; rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [hdiff, Real.norm_eq_abs, sq_abs]
    have hH2 : (H' k ω * Δ k ω) ^ 2 ≤ (Δ k ω) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ ((hH'_prop k).2 ω).1 ((hH'_prop k).2 ω).2)
    have hΔ_int_bd : |Δ k ω| ≤ (⌊(A ω).real (Ik k)⌋₊ : ℝ) + Λ.real (Ik k) := by
      rw [hΔω k hk', setIntegral_markedCountingMeasure_subinterval_sum (A := A) (V := V)
        hω.1 hω.2.2 (hu_nn k) (hu_mono (Nat.le_succ k)) (fun p ↦ ψ p.1 p.2)]
      have h1_nn : 0 ≤ ∑ r ∈ Finset.range ⌊(A ω).real (Ik k)⌋₊,
          ψ (countingJumpTime (A ω) (⌊(A ω).real (Ioc 0 (u k))⌋₊ + r)).toReal
            (V (⌊(A ω).real (Ioc 0 (u k))⌋₊ + r) ω) :=
        Finset.sum_nonneg fun _ _ ↦ (hψ_bd _ _).1
      have h1_le : ∑ r ∈ Finset.range ⌊(A ω).real (Ik k)⌋₊,
          ψ (countingJumpTime (A ω) (⌊(A ω).real (Ioc 0 (u k))⌋₊ + r)).toReal
            (V (⌊(A ω).real (Ioc 0 (u k))⌋₊ + r) ω) ≤ (⌊(A ω).real (Ik k)⌋₊ : ℝ) := by
        calc _ ≤ ∑ _r ∈ Finset.range ⌊(A ω).real (Ik k)⌋₊, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ (hψ_bd _ _).2
          _ = ⌊(A ω).real (Ik k)⌋₊ := by simp
      have h2_nn : 0 ≤ ∫ x in Ik k, Ψ x ∂Λ :=
        setIntegral_nonneg measurableSet_Ioc fun x _ ↦ (hΨ_bd x).1
      have h2_le : ∫ x in Ik k, Ψ x ∂Λ ≤ Λ.real (Ik k) := by
        have hΛ_Ik : Λ (Ik k) < ∞ :=
          (measure_mono (Ioc_subset_Ioc_left (hu_nn k))).trans_lt
            (hΛ (u (k + 1)) (hu_nn (k + 1)))
        have : IsFiniteMeasure (Λ.restrict (Ik k)) := ⟨by simpa using hΛ_Ik⟩
        have hΨ_int : IntegrableOn Ψ (Ik k) Λ :=
          Integrable.of_bound hΨ_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (hΨ_bd x).1]; exact (hΨ_bd x).2)
        calc ∫ x in Ik k, Ψ x ∂Λ ≤ ∫ _x in Ik k, (1 : ℝ) ∂Λ :=
              setIntegral_mono_on hΨ_int (integrableOn_const hΛ_Ik.ne) measurableSet_Ioc
                fun x _ ↦ (hΨ_bd x).2
          _ = Λ.real (Ik k) := by simp
      rw [abs_le]
      have hK_nn : (0 : ℝ) ≤ ⌊(A ω).real (Ik k)⌋₊ := Nat.cast_nonneg _
      have hL_nn : 0 ≤ Λ.real (Ik k) := ENNReal.toReal_nonneg
      exact ⟨by linarith, by linarith⟩
    have hΔ2 : (Δ k ω) ^ 2 ≤ Z_k k ω := by
      simp only [Z_k, hk', ↓reduceIte]
      have hsq : (Δ k ω) ^ 2 ≤ ((⌊(A ω).real (Ik k)⌋₊ : ℝ) + Λ.real (Ik k)) ^ 2 := by
        rw [← sq_abs (Δ k ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hΔ_int_bd 2
      nlinarith [sq_nonneg ((⌊(A ω).real (Ik k)⌋₊ : ℝ) - Λ.real (Ik k))]
    exact hH2.trans hΔ2
  have hqv_int : Integrable (fun ω ↦ quadraticVariation M (2 ^ m) ω ^ ((4 : ℝ) / 2)) P := by
    have hqv_meas : Measurable (quadraticVariation M (2 ^ m)) :=
      ((hM_adapt.quadraticVariation (2 ^ m)).mono (ℱ.le (2 ^ m))).measurable
    refine hsum_bd.1.mono' (hqv_meas.pow_const ((4 : ℝ) / 2)).aestronglyMeasurable ?_
    filter_upwards [hqv_le_ae] with ω hω
    have hpow_eq : quadraticVariation M (2 ^ m) ω ^ ((4 : ℝ) / 2) =
        quadraticVariation M (2 ^ m) ω ^ 2 := by
      rw [show (4 : ℝ) / 2 = (2 : ℝ) by norm_num, ← Real.rpow_natCast]; norm_num
    rw [hpow_eq, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (quadraticVariation_nonneg M (2 ^ m) ω) hω 2
  have hbdg := hM_mg.integral_abs_rpow_le_quadraticVariation (ae_of_all P hM0)
    (by norm_num : (1 : ℝ) ≤ 4) (2 ^ m) hqv_int
  have hM_meas : Measurable (M (2 ^ m)) := ((hM_adapt (2 ^ m)).mono (ℱ.le (2 ^ m))).measurable
  have hM_L4 : MemLp (M (2 ^ m)) 4 P := by
    change MemLp (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m), H' k ω * Δ k ω) 4 P
    exact memLp_finsetSum (Finset.range (2 ^ m)) fun k _ ↦ hstep_L4 k
  have hM_int4 : Integrable (fun ω ↦ |M (2 ^ m) ω| ^ (4 : ℕ)) P := by
    have hint_rpow := (hM_L4.norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp)).integrable
      (by norm_num)
    refine hint_rpow.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat]
  have hM_ae : M (2 ^ m) =ᵐ[P] fun ω ↦ ∑ k ∈ Finset.range (2 ^ m),
      let u0 := (k : ℝ) * t / (2 : ℝ) ^ m
      let u1 := ((k : ℝ) + 1) * t / (2 : ℝ) ^ m
      H' k ω *
        ((∫ p in Ioc u0 u1 ×ˢ univ, ψ p.1 p.2 ∂(markedCountingMeasure A V ω)) -
          ∫ x in Ioc u0 u1, Ψ x ∂Λ) := by
    filter_upwards [hΔ_ae_eq] with ω hω
    exact Finset.sum_congr rfl fun k hk ↦ by
      congr 1
      simpa [Ik, u, Nat.cast_add, Nat.cast_one] using hω k (Finset.mem_range.mp hk)
  have hM_bd : ∫ ω, |M (2 ^ m) ω| ^ (4 : ℕ) ∂P ≤
      discreteBdgConst 4 * (40 * (Λ.real (Ioc 0 t)) ^ 2 + 120 * Λ.real (Ioc 0 t)) := by
    calc ∫ ω, |M (2 ^ m) ω| ^ (4 : ℕ) ∂P
        = ∫ ω, |M (2 ^ m) ω| ^ (4 : ℝ) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp_rw [← Real.rpow_natCast]; norm_num
      _ ≤ discreteBdgConst 4 * ∫ ω, quadraticVariation M (2 ^ m) ω ^ ((4 : ℝ) / 2) ∂P := hbdg
      _ ≤ discreteBdgConst 4 * ∫ ω, (∑ k ∈ Finset.range (2 ^ m), Z_k k ω) ^ 2 ∂P := by
          refine mul_le_mul_of_nonneg_left (integral_mono_ae hqv_int hsum_bd.1 ?_)
            (discreteBdgConst_pos 4).le
          filter_upwards [hqv_le_ae] with ω hω
          rw [show (4 : ℝ) / 2 = (2 : ℝ) by norm_num, ← Real.rpow_natCast]; norm_num
          exact pow_le_pow_left₀ (quadraticVariation_nonneg M (2 ^ m) ω) hω 2
      _ ≤ discreteBdgConst 4 * (40 * (Λ.real (Ioc 0 t)) ^ 2 + 120 * Λ.real (Ioc 0 t)) :=
          mul_le_mul_of_nonneg_left hsum_bd.2 (discreteBdgConst_pos 4).le
  exact ⟨M (2 ^ m), hM_meas, hM_ae, hM_int4, hM_bd⟩

private lemma dyadic_Ioc_partition {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (∀ k : ℕ, k < 2 ^ m →
      Ioc ((k : ℝ) * t / (2 : ℝ) ^ m) (((k : ℝ) + 1) * t / (2 : ℝ) ^ m) ⊆ Ioc 0 t) ∧
      Pairwise (fun i j : ℕ ↦
        Disjoint (Ioc ((i : ℝ) * t / (2 : ℝ) ^ m) (((i : ℝ) + 1) * t / (2 : ℝ) ^ m))
          (Ioc ((j : ℝ) * t / (2 : ℝ) ^ m) (((j : ℝ) + 1) * t / (2 : ℝ) ^ m))) ∧
      (∀ x ∈ Ioc 0 t, ∃ k : ℕ, k < 2 ^ m ∧
        x ∈ Ioc ((k : ℝ) * t / (2 : ℝ) ^ m) (((k : ℝ) + 1) * t / (2 : ℝ) ^ m) ∧
        x - t / (2 : ℝ) ^ m ≤ (k : ℝ) * t / (2 : ℝ) ^ m) := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine ⟨fun k hk ↦ ?_, fun i j hij ↦ ?_, fun x hx ↦ ?_⟩
  · refine Ioc_subset_Ioc (by positivity) ?_
    rw [div_le_iff₀ h2m]
    have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.succ_le_of_lt hk
    exact (mul_le_mul_of_nonneg_right hk1 ht.le).trans_eq (mul_comm _ _)
  · rcases lt_or_gt_of_ne hij with h | h
    · refine disjoint_left.mpr fun x hxi hxj ↦ ?_
      have hi1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      have hle : ((i : ℝ) + 1) * t / (2 : ℝ) ^ m ≤ (j : ℝ) * t / (2 : ℝ) ^ m := by gcongr
      exact hle.not_gt (hxj.1.trans_le hxi.2)
    · refine disjoint_left.mpr fun x hxi hxj ↦ ?_
      have hj1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      have hle : ((j : ℝ) + 1) * t / (2 : ℝ) ^ m ≤ (i : ℝ) * t / (2 : ℝ) ^ m := by gcongr
      exact hle.not_gt (hxi.1.trans_le hxj.2)
  · let n : ℕ := Nat.ceil (x * (2 : ℝ) ^ m / t)
    have hx0 : 0 < x * (2 : ℝ) ^ m / t := div_pos (mul_pos hx.1 h2m) ht
    have hn_pos : 1 ≤ n := Nat.one_le_ceil_iff.mpr hx0
    have hn_le : n ≤ 2 ^ m := by
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ ht, Nat.cast_pow, Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_right hx.2 h2m.le).trans_eq (mul_comm _ _)
    refine ⟨n - 1, by omega, ⟨?_, ?_⟩, ?_⟩
    · rw [div_lt_iff₀ h2m, ← lt_div_iff₀ ht]
      by_contra hle
      push Not at hle
      have hce : n ≤ n - 1 := Nat.ceil_le.mpr hle
      omega
    · rw [Nat.cast_sub hn_pos, Nat.cast_one, sub_add_cancel, le_div_iff₀ h2m, ← div_le_iff₀ ht]
      exact Nat.le_ceil _
    · have hub : x ≤ ((n - 1 : ℕ) + 1 : ℝ) * t / (2 : ℝ) ^ m := by
        rw [Nat.cast_sub hn_pos, Nat.cast_one, sub_add_cancel, le_div_iff₀ h2m, ← div_le_iff₀ ht]
        exact Nat.le_ceil _
      linarith [show ((n - 1 : ℕ) + 1 : ℝ) * t / (2 : ℝ) ^ m =
        ((n - 1 : ℕ) : ℝ) * t / (2 : ℝ) ^ m + t / (2 : ℝ) ^ m by ring]

/-- **Adapted counting-integral fourth-moment bound**: for a bounded, adapted, left-continuous
integrand `H` and bounded measurable kernel `ψ` on `[0, t]`, the compensated marked Poisson
integral satisfies
`E[|Z|^4] ≤ discreteBdgConst 4 * (40 * Λ(0, t]^2 + 120 * Λ(0, t])`. -/
theorem integral_pow_four_marked_sub_intensity_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {Init : Ω → α}
    (hInit : Measurable Init) {A : Ω → Measure ℝ} {Λ : Measure ℝ}
    (hA : TauCeti.Probability.IsPoissonRandomMeasure P A Λ) [NullSingletonClass Λ]
    (hΛ : ∀ T ≥ 0, Λ (Ioc 0 T) < ∞) {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, Measurable (V i))
    (hV_indep : iIndepFun V P) {G : Measure ℝ} [IsProbabilityMeasure G]
    (hV_law : ∀ i, HasLaw (V i) G P) (hInitA : IndepFun Init A P)
    (hInitA_V : IndepFun (fun ω ↦ (Init ω, A ω)) (fun ω i ↦ V i ω) P)
    {t : ℝ} (ht : 0 ≤ t) {H : ℝ → Ω → ℝ}
    (hH_bd : ∀ u ω, 0 ≤ H u ω ∧ H u ω ≤ 1)
    (hH_ae_meas : ∀ᵐ ω ∂P, Measurable (fun u ↦ H u ω))
    (hH_left : ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 t,
      Tendsto (fun s ↦ H s ω) (𝓝[<] u) (𝓝 (H u ω)))
    (hH_adapt : ∀ u, 0 ≤ u →
      ∃ H' : Ω → ℝ,
        Measurable[(MeasurableSpace.comap
          (fun ω ↦ (Init ω, (A ω).restrict (Ioc 0 u),
            fun i : ℕ ↦ if i < ⌊(A ω).real (Ioc 0 u)⌋₊ then V i ω else 0)) inferInstance)] H' ∧
        (∀ ω, 0 ≤ H' ω ∧ H' ω ≤ 1) ∧ H u =ᵐ[P] H')
    {ψ : ℝ → ℝ → ℝ} (hψ_meas : Measurable (Function.uncurry ψ))
    (hψ_bd : ∀ u x, 0 ≤ ψ u x ∧ ψ u x ≤ 1)
    (Z : Ω → ℝ)
    (hZ_eq : Z =ᵐ[P] fun ω ↦
      ∫ p in Ioc 0 t ×ˢ univ, H p.1 ω * ψ p.1 p.2 ∂(markedCountingMeasure A V ω) -
        ∫ u in Ioc 0 t, H u ω * (∫ x, ψ u x ∂G) ∂Λ)
    (hZ_meas : Measurable Z) :
    Integrable (fun ω ↦ |Z ω| ^ (4 : ℕ)) P ∧
      ∫ ω, |Z ω| ^ (4 : ℕ) ∂P ≤
        discreteBdgConst 4 * (40 * (Λ.real (Ioc 0 t)) ^ 2 + 120 * Λ.real (Ioc 0 t)) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hZ0 : Z =ᵐ[P] 0 := by
      filter_upwards [hZ_eq] with ω hω
      simpa using hω
    have hZ4_0 : (fun ω ↦ |Z ω| ^ (4 : ℕ)) =ᵐ[P] 0 := by
      filter_upwards [hZ0] with ω hω
      simp [hω]
    refine ⟨(integrable_zero Ω ℝ P).congr hZ4_0.symm, ?_⟩
    rw [integral_congr_ae hZ4_0]
    simp
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hA_ord : IsOrderlyCountingMeasure A P :=
      isOrderlyCountingMeasure_of_isPoissonRandomMeasure hA hΛ
    let Ψ (u : ℝ) : ℝ := ∫ x, ψ u x ∂G
    have hΨ_meas : Measurable Ψ := hψ_meas.stronglyMeasurable.integral_prod_right.measurable
    have hΨ_bd (u : ℝ) : 0 ≤ Ψ u ∧ Ψ u ≤ 1 := by
      refine ⟨integral_nonneg fun x ↦ (hψ_bd u x).1, ?_⟩
      calc ∫ x, ψ u x ∂G ≤ ∫ _x : ℝ, (1 : ℝ) ∂G :=
            integral_mono_of_nonneg (ae_of_all _ fun x ↦ (hψ_bd u x).1) (integrable_const 1)
              (ae_of_all _ fun x ↦ (hψ_bd u x).2)
        _ = 1 := by simp
    have hΛt : Λ (Ioc 0 t) < ∞ := hΛ t ht
    obtain ⟨m₀, hm₀⟩ := exists_dyadic_level_measure_le_one ht hΛt
    let u (m k : ℕ) : ℝ := (k : ℝ) * t / (2 : ℝ) ^ m
    let H_step (m k : ℕ) : Ω → ℝ := Classical.choose (hH_adapt (u m k) (by dsimp [u]; positivity))
    have hH_step_spec (m k : ℕ) :=
      Classical.choose_spec (hH_adapt (u m k) (by dsimp [u]; positivity))
    have hM_level (r : ℕ) :=
      dyadic_martingale_level_bound hInit hA hΛ hA_ord hV_meas hV_indep hV_law hInitA hInitA_V
        ht_pos (m₀ + r) (H' := H_step (m₀ + r))
        (fun k ↦ ⟨(hH_step_spec (m₀ + r) k).1, (hH_step_spec (m₀ + r) k).2.1⟩)
        hψ_meas hψ_bd (fun _ ↦ rfl) hΨ_bd (hm₀ (m₀ + r) (Nat.le_add_right m₀ r))
    let M_seq (r : ℕ) : Ω → ℝ := Classical.choose (hM_level r)
    have hM_seq_spec (r : ℕ) := Classical.choose_spec (hM_level r)
    let H_app (m : ℕ) (ω : Ω) (x : ℝ) : ℝ :=
      ∑ k ∈ Finset.range (2 ^ m), if x ∈ Ioc (u m k) (u m (k + 1)) then H (u m k) ω else 0
    let Z_m (m : ℕ) (ω : Ω) : ℝ :=
      ∑ k ∈ Finset.range (2 ^ m), H (u m k) ω *
        ((∫ p in Ioc (u m k) (u m (k + 1)) ×ˢ univ, ψ p.1 p.2 ∂(markedCountingMeasure A V ω)) -
          ∫ x in Ioc (u m k) (u m (k + 1)), Ψ x ∂Λ)
    have hMZ_ae (r : ℕ) : M_seq r =ᵐ[P] Z_m (m₀ + r) := by
      have hall_k : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (2 ^ (m₀ + r)),
          H (u (m₀ + r) k) ω = H_step (m₀ + r) k ω :=
        (ae_ball_iff (Finset.range (2 ^ (m₀ + r))).countable_toSet).mpr
          fun k _ ↦ (hH_step_spec (m₀ + r) k).2.2
      filter_upwards [(hM_seq_spec r).2.1, hall_k] with ω hMω hkω
      dsimp only [M_seq, Z_m]
      rw [hMω]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_eq := hkω k hk
      dsimp only [u] at hk_eq ⊢
      rw [hk_eq]
      simp [Ψ, Nat.cast_add, Nat.cast_one]
    have hMZ_all : ∀ᵐ ω ∂P, ∀ r : ℕ, M_seq r ω = Z_m (m₀ + r) ω := ae_all_iff.mpr hMZ_ae
    have hZm_eq (m : ℕ) {ω : Ω} (hω_int : ((A ω).restrict (Ioi 0)).IsIntegerValued)
        (hω_fin : ∀ T ≥ 0, A ω (Ioc 0 T) < ∞) :
        Z_m m ω =
          (∫ p in Ioc 0 t ×ˢ univ, H_app m ω p.1 * ψ p.1 p.2 ∂(markedCountingMeasure A V ω)) -
            ∫ x in Ioc 0 t, H_app m ω x * Ψ x ∂Λ := by
      have hpart := dyadic_Ioc_partition ht_pos m
      have hM_sum : ∑ k ∈ Finset.range (2 ^ m), H (u m k) ω *
          (∫ p in Ioc (u m k) (u m (k + 1)) ×ˢ univ, ψ p.1 p.2 ∂(markedCountingMeasure A V ω)) =
          ∫ p in Ioc 0 t ×ˢ univ, H_app m ω p.1 * ψ p.1 p.2 ∂(markedCountingMeasure A V ω) := by
        have hshift0 := restrict_Ioc_shift_jumpTimes (μ := A ω) hω_int hω_fin le_rfl ht
        have hq0 : ⌊(A ω).real (Ioc 0 0)⌋₊ = 0 := by simp
        simp only [hq0, zero_add] at hshift0
        have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
            ∫ p in Ioc (u m k) (u m (k + 1)) ×ˢ univ, ψ p.1 p.2 ∂(markedCountingMeasure A V ω) =
              ∑ i ∈ Finset.range ⌊(A ω).real (Ioc 0 t)⌋₊,
                if (countingJumpTime (A ω) i).toReal ∈ Ioc (u m k) (u m (k + 1)) then
                  ψ (countingJumpTime (A ω) i).toReal (V i ω) else 0 := by
          have hk' : k < 2 ^ m := Finset.mem_range.mp hk
          have huk_nn : 0 ≤ u m k := by dsimp [u]; positivity
          have huk_mono : u m k ≤ u m (k + 1) := by dsimp [u]; gcongr; linarith
          rw [setIntegral_markedCountingMeasure_subinterval_sum (A := A) (V := V) hω_int hω_fin
            huk_nn huk_mono (fun p ↦ ψ p.1 p.2)]
          let q := ⌊(A ω).real (Ioc 0 (u m k))⌋₊
          let mIk := ⌊(A ω).real (Ioc (u m k) (u m (k + 1)))⌋₊
          have hshiftk := restrict_Ioc_shift_jumpTimes (μ := A ω) hω_int hω_fin huk_nn huk_mono
          have hIco_sub : Finset.Ico q (q + mIk) ⊆ Finset.range ⌊(A ω).real (Ioc 0 t)⌋₊ := by
            intro i hi
            rw [Finset.mem_Ico] at hi
            have hmem_k := (hshiftk.2 i).mpr hi
            exact Finset.mem_range.mpr ((hshift0.2 i).mp ⟨hmem_k.1, hpart.1 k hk'
              (by simpa [u, Nat.cast_add, Nat.cast_one] using hmem_k.2)⟩).2
          have hbij : ∑ r ∈ Finset.range mIk,
              ψ (countingJumpTime (A ω) (q + r)).toReal (V (q + r) ω) =
              ∑ i ∈ Finset.Ico q (q + mIk),
                ψ (countingJumpTime (A ω) i).toReal (V i ω) := by
            have hIco_eq : Finset.Ico q (q + mIk) = (Finset.range mIk).image (fun r ↦ q + r) := by
              ext i; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i - q, by omega, by omega⟩,
                fun ⟨r, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
            rw [hIco_eq, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
          rw [hbij, ← Finset.sum_sdiff hIco_sub]
          have hzero_diff : ∑ i ∈ Finset.range ⌊(A ω).real (Ioc 0 t)⌋₊ \ Finset.Ico q (q + mIk),
              (if (countingJumpTime (A ω) i).toReal ∈ Ioc (u m k) (u m (k + 1)) then
                ψ (countingJumpTime (A ω) i).toReal (V i ω) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hi
            have hne := ((hshift0.2 i).mpr ⟨Nat.zero_le i, hi.1⟩).1
            have hnot : ¬ ((countingJumpTime (A ω) i).toReal ∈ Ioc (u m k) (u m (k + 1))) :=
              fun hmem ↦ hi.2 ((hshiftk.2 i).mp ⟨hne, hmem⟩)
            simp only [hnot, ↓reduceIte]
          have hkeep_Ico : ∑ i ∈ Finset.Ico q (q + mIk),
              (if (countingJumpTime (A ω) i).toReal ∈ Ioc (u m k) (u m (k + 1)) then
                ψ (countingJumpTime (A ω) i).toReal (V i ω) else 0) =
              ∑ i ∈ Finset.Ico q (q + mIk),
                ψ (countingJumpTime (A ω) i).toReal (V i ω) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [((hshiftk.2 i).mpr (Finset.mem_Ico.mp hi)).2, ↓reduceIte]
          rw [hzero_diff, zero_add, hkeep_Ico]
        calc ∑ k ∈ Finset.range (2 ^ m), H (u m k) ω *
              (∫ p in Ioc (u m k) (u m (k + 1)) ×ˢ univ,
                ψ p.1 p.2 ∂(markedCountingMeasure A V ω))
            = ∑ k ∈ Finset.range (2 ^ m), ∑ i ∈ Finset.range ⌊(A ω).real (Ioc 0 t)⌋₊,
                H (u m k) ω * (if (countingJumpTime (A ω) i).toReal ∈ Ioc (u m k) (u m (k + 1))
                  then ψ (countingJumpTime (A ω) i).toReal (V i ω) else 0) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [hterm k hk, Finset.mul_sum]
          _ = ∑ i ∈ Finset.range ⌊(A ω).real (Ioc 0 t)⌋₊, ∑ k ∈ Finset.range (2 ^ m),
                (if (countingJumpTime (A ω) i).toReal ∈ Ioc (u m k) (u m (k + 1))
                  then H (u m k) ω else 0) * ψ (countingJumpTime (A ω) i).toReal (V i ω) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              split_ifs <;> ring
          _ = ∑ i ∈ Finset.range ⌊(A ω).real (Ioc 0 t)⌋₊,
                H_app m ω (countingJumpTime (A ω) i).toReal *
                  ψ (countingJumpTime (A ω) i).toReal (V i ω) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_mul]
          _ = ∫ p in Ioc 0 t ×ˢ univ, H_app m ω p.1 * ψ p.1 p.2 ∂(markedCountingMeasure A V ω) :=
              (setIntegral_markedCountingMeasure_Ioc hω_int hω_fin ht
                (fun p ↦ H_app m ω p.1 * ψ p.1 p.2)).symm
      have hΛ_sum : ∑ k ∈ Finset.range (2 ^ m), H (u m k) ω * ∫ x in Ioc (u m k) (u m (k + 1)),
          Ψ x ∂Λ = ∫ x in Ioc 0 t, H_app m ω x * Ψ x ∂Λ := by
        have : IsFiniteMeasure (Λ.restrict (Ioc 0 t)) := ⟨by simpa using hΛt⟩
        have hfun_eq : (fun x ↦ H_app m ω x * Ψ x) = fun x ↦ ∑ k ∈ Finset.range (2 ^ m),
            (Ioc (u m k) (u m (k + 1))).indicator (fun y ↦ H (u m k) ω * Ψ y) x := by
          ext x
          simp only [H_app, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hx : x ∈ Ioc (u m k) (u m (k + 1))
          · simp [hx]
          · simp [hx]
        have hint_k (k : ℕ) : IntegrableOn
            (fun x ↦ (Ioc (u m k) (u m (k + 1))).indicator (fun y ↦ H (u m k) ω * Ψ y) x)
            (Ioc 0 t) Λ := by
          change Integrable _ (Λ.restrict (Ioc 0 t))
          refine Integrable.of_bound
            ((hΨ_meas.const_mul (H (u m k) ω)).indicator measurableSet_Ioc).aestronglyMeasurable
            1 (ae_of_all _ fun x ↦ ?_)
          by_cases hx : x ∈ Ioc (u m k) (u m (k + 1))
          · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (hH_bd (u m k) ω).1, abs_of_nonneg (hΨ_bd x).1]
            exact (mul_le_of_le_one_left (hΨ_bd x).1 (hH_bd (u m k) ω).2).trans (hΨ_bd x).2
          · simp [hx]
        rw [hfun_eq, integral_finsetSum (Finset.range (2 ^ m)) fun k _ ↦ hint_k k]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hsub_k : Ioc (u m k) (u m (k + 1)) ⊆ Ioc 0 t := by
          simpa [u, Nat.cast_add, Nat.cast_one] using hpart.1 k (Finset.mem_range.mp hk)
        rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub_k,
          integral_const_mul]
      dsimp only [Z_m]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hM_sum, hΛ_sum]
    have hM_tendsto : ∀ᵐ ω ∂P, Tendsto (fun r ↦ M_seq r ω) atTop (𝓝 (Z ω)) := by
      filter_upwards [hA_ord, hH_ae_meas, hH_left, hZ_eq, hMZ_all] with
          ω hω hH_m hH_l hZω hMZω
      simp_rw [hMZω]
      have hH_app_pt (x : ℝ) (hx : x ∈ Ioc 0 t) :
          Tendsto (fun r ↦ H_app (m₀ + r) ω x) atTop (𝓝 (H x ω)) := by
        let k_of (r : ℕ) : ℕ := Classical.choose ((dyadic_Ioc_partition ht_pos (m₀ + r)).2.2 x hx)
        have hk_spec (r : ℕ) :=
          Classical.choose_spec ((dyadic_Ioc_partition ht_pos (m₀ + r)).2.2 x hx)
        have hval (r : ℕ) : H_app (m₀ + r) ω x = H (u (m₀ + r) (k_of r)) ω := by
          have hmem_k : x ∈ Ioc (u (m₀ + r) (k_of r)) (u (m₀ + r) (k_of r + 1)) := by
            simpa [u, k_of, Nat.cast_add, Nat.cast_one] using (hk_spec r).2.1
          have hsum_single : (∑ k ∈ Finset.range (2 ^ (m₀ + r)),
              if x ∈ Ioc (u (m₀ + r) k) (u (m₀ + r) (k + 1)) then H (u (m₀ + r) k) ω else 0) =
              if x ∈ Ioc (u (m₀ + r) (k_of r)) (u (m₀ + r) (k_of r + 1)) then
                H (u (m₀ + r) (k_of r)) ω else 0 := by
            refine Finset.sum_eq_single (k_of r) (fun j _ hj ↦ ?_) (fun hnot ↦ ?_)
            · simp only [ite_eq_right_iff]
              intro hmem
              have hdisj := disjoint_left.mp ((dyadic_Ioc_partition ht_pos (m₀ + r)).2.1 hj)
                (by simpa [u, Nat.cast_add, Nat.cast_one] using hmem) (hk_spec r).2.1
              exact False.elim hdisj
            · exact False.elim (hnot (Finset.mem_range.mpr (hk_spec r).1))
          dsimp only [H_app]
          rw [hsum_single]
          simp only [hmem_k, ↓reduceIte]
        simp_rw [hval]
        refine (hH_l x hx).comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun r ↦ (hk_spec r).2.1.1⟩
        have h_sub : Tendsto (fun r : ℕ ↦ x - t / (2 : ℝ) ^ (m₀ + r)) atTop (𝓝 x) := by
          have h0 : Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (m₀ + r)) atTop (𝓝 0) := by
            simp_rw [Nat.add_comm m₀]
            exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
              (tendsto_add_atTop_nat m₀)
          have h0' : Tendsto (fun r : ℕ ↦ t / (2 : ℝ) ^ (m₀ + r)) atTop (𝓝 0) := by
            simpa [one_div, inv_pow, div_eq_mul_inv, mul_zero] using h0.const_mul t
          simpa [sub_zero] using (tendsto_const_nhds (x := x)).sub h0'
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_sub tendsto_const_nhds
          (fun r ↦ (hk_spec r).2.2) (fun r ↦ (hk_spec r).2.1.1.le)
      have hM_part_tend : Tendsto (fun r ↦ ∫ p in Ioc 0 t ×ˢ univ,
          H_app (m₀ + r) ω p.1 * ψ p.1 p.2 ∂(markedCountingMeasure A V ω)) atTop
          (𝓝 (∫ p in Ioc 0 t ×ˢ univ, H p.1 ω * ψ p.1 p.2 ∂(markedCountingMeasure A V ω))) := by
        have hshift0 := restrict_Ioc_shift_jumpTimes (μ := A ω) hω.1 hω.2.2 le_rfl ht
        have hq0 : ⌊(A ω).real (Ioc 0 0)⌋₊ = 0 := by simp
        simp only [hq0, zero_add] at hshift0
        have h1 (r : ℕ) : ∫ p in Ioc 0 t ×ˢ univ,
            H_app (m₀ + r) ω p.1 * ψ p.1 p.2 ∂(markedCountingMeasure A V ω) =
            ∑ i ∈ Finset.range ⌊(A ω).real (Ioc 0 t)⌋₊,
              H_app (m₀ + r) ω (countingJumpTime (A ω) i).toReal *
                ψ (countingJumpTime (A ω) i).toReal (V i ω) :=
          setIntegral_markedCountingMeasure_Ioc hω.1 hω.2.2 ht
            (fun p ↦ H_app (m₀ + r) ω p.1 * ψ p.1 p.2)
        have h2 : ∫ p in Ioc 0 t ×ˢ univ, H p.1 ω * ψ p.1 p.2 ∂(markedCountingMeasure A V ω) =
            ∑ i ∈ Finset.range ⌊(A ω).real (Ioc 0 t)⌋₊,
              H (countingJumpTime (A ω) i).toReal ω *
                ψ (countingJumpTime (A ω) i).toReal (V i ω) :=
          setIntegral_markedCountingMeasure_Ioc hω.1 hω.2.2 ht (fun p ↦ H p.1 ω * ψ p.1 p.2)
        simp_rw [h1, h2]
        refine tendsto_finsetSum _ fun i hi ↦ ?_
        have hmem_i : (countingJumpTime (A ω) i).toReal ∈ Ioc 0 t :=
          ((hshift0.2 i).mpr ⟨Nat.zero_le i, Finset.mem_range.mp hi⟩).2
        exact (hH_app_pt _ hmem_i).mul_const _
      have hΛ_part_tend : Tendsto (fun r ↦ ∫ x in Ioc 0 t, H_app (m₀ + r) ω x * Ψ x ∂Λ) atTop
          (𝓝 (∫ x in Ioc 0 t, H x ω * Ψ x ∂Λ)) := by
        have : IsFiniteMeasure (Λ.restrict (Ioc 0 t)) := ⟨by simpa using hΛt⟩
        refine tendsto_integral_of_dominated_convergence (F := fun r x ↦ H_app (m₀ + r) ω x * Ψ x)
          (f := fun x ↦ H x ω * Ψ x) (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
        · intro r
          refine (Measurable.mul ?_ hΨ_meas).aestronglyMeasurable
          exact Finset.measurable_sum _ fun k _ ↦
            Measurable.ite measurableSet_Ioc measurable_const measurable_const
        · intro r
          refine ae_of_all _ fun x ↦ ?_
          have happ_bd : 0 ≤ H_app (m₀ + r) ω x ∧ H_app (m₀ + r) ω x ≤ 1 := by
            by_cases hx : x ∈ Ioc 0 t
            · obtain ⟨k₀, hk₀, hmem₀, _⟩ := (dyadic_Ioc_partition ht_pos (m₀ + r)).2.2 x hx
              have heq0 : H_app (m₀ + r) ω x = H (u (m₀ + r) k₀) ω := by
                have hmem₀' : x ∈ Ioc (u (m₀ + r) k₀) (u (m₀ + r) (k₀ + 1)) := by
                  simpa [u, Nat.cast_add, Nat.cast_one] using hmem₀
                have hsum_single : (∑ k ∈ Finset.range (2 ^ (m₀ + r)),
                    if x ∈ Ioc (u (m₀ + r) k) (u (m₀ + r) (k + 1)) then
                      H (u (m₀ + r) k) ω else 0) =
                    if x ∈ Ioc (u (m₀ + r) k₀) (u (m₀ + r) (k₀ + 1)) then
                      H (u (m₀ + r) k₀) ω else 0 := by
                  refine Finset.sum_eq_single k₀ (fun j _ hj ↦ ?_) (fun hnot ↦ ?_)
                  · simp only [ite_eq_right_iff]
                    intro hj_mem
                    exact False.elim (disjoint_left.mp
                      ((dyadic_Ioc_partition ht_pos (m₀ + r)).2.1 hj)
                      (by simpa [u, Nat.cast_add, Nat.cast_one] using hj_mem) hmem₀)
                  · exact False.elim (hnot (Finset.mem_range.mpr hk₀))
                dsimp only [H_app]
                rw [hsum_single]
                simp only [hmem₀', ↓reduceIte]
              rw [heq0]
              exact hH_bd _ _
            · have heq0 : H_app (m₀ + r) ω x = 0 := Finset.sum_eq_zero fun k hk ↦ by
                simp only [ite_eq_right_iff]
                intro hmem
                exact False.elim (hx ((dyadic_Ioc_partition ht_pos (m₀ + r)).1 k
                  (Finset.mem_range.mp hk) (by simpa [u, Nat.cast_add, Nat.cast_one] using hmem)))
              rw [heq0]
              exact ⟨le_rfl, zero_le_one⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg happ_bd.1, abs_of_nonneg (hΨ_bd x).1]
          exact (mul_le_of_le_one_left (hΨ_bd x).1 happ_bd.2).trans (hΨ_bd x).2
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact (hH_app_pt x hx).mul_const (Ψ x)
      simp_rw [fun r ↦ hZm_eq (m₀ + r) hω.1 hω.2.2]
      rw [hZω]
      exact hM_part_tend.sub hΛ_part_tend
    let B : ℝ := discreteBdgConst 4 * (40 * (Λ.real (Ioc 0 t)) ^ 2 + 120 * Λ.real (Ioc 0 t))
    have hB_nn : 0 ≤ B := mul_nonneg (discreteBdgConst_pos 4).le (by positivity)
    have hZ4_meas : Measurable fun ω ↦ |Z ω| ^ (4 : ℕ) :=
      (continuous_abs.measurable.comp hZ_meas).pow_const 4
    have hM4_meas (r : ℕ) : Measurable fun ω ↦ |M_seq r ω| ^ (4 : ℕ) :=
      (continuous_abs.measurable.comp (hM_seq_spec r).1).pow_const 4
    have hlim_enorm : ∀ᵐ ω ∂P, ENNReal.ofReal (|Z ω| ^ (4 : ℕ)) ≤
        liminf (fun r ↦ ENNReal.ofReal (|M_seq r ω| ^ (4 : ℕ))) atTop := by
      filter_upwards [hM_tendsto] with ω hω
      have htend : Tendsto (fun r ↦ ENNReal.ofReal (|M_seq r ω| ^ (4 : ℕ))) atTop
          (𝓝 (ENNReal.ofReal (|Z ω| ^ (4 : ℕ)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((continuous_abs.continuousAt.tendsto.comp hω).pow 4)
      rw [htend.liminf_eq]
    have hlin_le : ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ (4 : ℕ)) ∂P ≤ ENNReal.ofReal B := by
      calc ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ (4 : ℕ)) ∂P
          ≤ ∫⁻ ω, liminf (fun r ↦ ENNReal.ofReal (|M_seq r ω| ^ (4 : ℕ))) atTop ∂P :=
            lintegral_mono_ae hlim_enorm
        _ ≤ liminf (fun r ↦ ∫⁻ ω, ENNReal.ofReal (|M_seq r ω| ^ (4 : ℕ)) ∂P) atTop :=
            lintegral_liminf_le fun r ↦ (hM4_meas r).ennreal_ofReal
        _ ≤ ENNReal.ofReal B := by
            refine liminf_le_of_frequently_le' (Eventually.of_forall fun r ↦ ?_).frequently
            rw [← ofReal_integral_eq_lintegral_ofReal (hM_seq_spec r).2.2.1
              (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) _)]
            exact ENNReal.ofReal_le_ofReal (hM_seq_spec r).2.2.2
    have hZ4_int : Integrable (fun ω ↦ |Z ω| ^ (4 : ℕ)) P := by
      refine ⟨hZ4_meas.aestronglyMeasurable, ?_⟩
      have heq : (fun ω ↦ ‖|Z ω| ^ (4 : ℕ)‖ₑ) = fun ω ↦ ENNReal.ofReal (|Z ω| ^ (4 : ℕ)) := by
        ext ω
        rw [← ofReal_norm, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      rw [HasFiniteIntegral, heq]
      exact hlin_le.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hZ4_int, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hB_nn,
      ofReal_integral_eq_lintegral_ofReal hZ4_int (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) _)]
    exact hlin_le

end DyadicBDGMartingale

end Papers.arxiv_2511_07650
