module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jaenada, Juan Manuel Millán, Leandro
   Pardo, "Robust Estimation in Step-Stress Experiments under Exponential Lifetime
   Distributions", arXiv:2506.04445 (v1), https://arxiv.org/abs/2506.04445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2506_04445.MixedExpectation

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-! # Measurable Selection of Empirical Minimizers and i.i.d. SSALT Product-Space Witnesses

Constructs measurable minimizers of Carathéodory objectives on compact intervals and compact
2-dimensional parameter boxes in `EuclideanSpace ℝ (Fin 2)`, and instantiates an i.i.d.
product probability space `(ℕ → ℝ, Measure.infinitePi)` carrying measurable empirical MDPDE/MLE
minimizers for the SSALT mixed-measure criterion under standard Lean axioms.

## Main definitions
* `ssaltParamBox` — compact axis-aligned 2D parameter rectangle in `EuclideanSpace ℝ (Fin 2)`.

## Main results
* `exists_measurable_isMinOn_Icc` — measurable selection of a minimizer on a compact interval.
* `isCompact_ssaltParamBox`, `mem_interior_ssaltParamBox` — compactness and interior points of
  `ssaltParamBox`.
* `exists_measurable_isMinOn_ssaltParamBox` — measurable lexicographic selection of a minimizer
  on `ssaltParamBox`.
* `exists_ssalt_iid_mdpde_witness` — genuine i.i.d. product probability space witness with
  compact parameter neighborhoods and measurable empirical MDPDE/MLE minimizers.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set WithLp
open scoped Topology

namespace Papers.arxiv_2506_04445

/-! ### 1. Elementary Measurable Selection of Minimizers on Compact Intervals & 2D Rectangles -/

private lemma sInf_image_eq_of_isMinOn {α : Type*} {K : Set α} {f : α → ℝ} {x₀ : α}
    (hx₀ : x₀ ∈ K) (hmin : IsMinOn f K x₀) : sInf (f '' K) = f x₀ := by
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩ ⟨x₀, hx₀, rfl⟩
  · exact le_csInf ⟨f x₀, ⟨x₀, hx₀, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin hx)

private lemma bddBelow_image_of_compact {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) (hKne : K.Nonempty) {f : α → ℝ} (hf : ContinuousOn f K) :
    BddBelow (f '' K) := by
  obtain ⟨x₀, _, hmin⟩ := hK.exists_isMinOn hKne hf
  exact ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩

private lemma measurable_sInf_image_of_compact {Ω α : Type*} [MeasurableSpace Ω]
    [TopologicalSpace α] [SecondCountableTopology α] {K : Set α}
    (hK : IsCompact K) (hKne : K.Nonempty) {F : Ω → α → ℝ}
    (hF_meas : ∀ x ∈ K, Measurable (fun ω ↦ F ω x))
    (hF_cont : ∀ ω, ContinuousOn (F ω) K) :
    Measurable (fun ω ↦ sInf (F ω '' K)) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense K
  have : Countable S := hSc.to_subtype
  refine measurable_of_Iio fun c ↦ ?_
  have hset : (fun ω ↦ sInf (F ω '' K)) ⁻¹' Iio c = ⋃ q : S, (fun ω ↦ F ω q.1.1) ⁻¹' Iio c := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨y, ⟨x₀, hx₀, rfl⟩, hyc⟩ := exists_lt_of_csInf_lt (hKne.image (F ω)) hlt
      have hopen : IsOpen {u : K | F ω u.1 < c} :=
        isOpen_Iio.preimage (continuousOn_iff_continuous_domRestrict.mp (hF_cont ω))
      obtain ⟨q, hqU, hqS⟩ := hSd.inter_open_nonempty _ hopen ⟨⟨x₀, hx₀⟩, hyc⟩
      exact ⟨⟨q, hqS⟩, hqU⟩
    · rintro ⟨q, hq⟩
      exact (csInf_le (bddBelow_image_of_compact hK hKne (hF_cont ω)) ⟨q.1.1, q.1.2, rfl⟩).trans_lt
        hq
  rw [hset]
  exact MeasurableSet.iUnion fun q ↦ hF_meas q.1.1 q.1.2 measurableSet_Iio

/-- Measurable selection of a minimizer for a Carathéodory function on a compact interval. -/
theorem exists_measurable_isMinOn_Icc {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (hab : a ≤ b)
    {F : Ω → ℝ → ℝ} (hF_meas : ∀ x ∈ Set.Icc a b, Measurable (fun ω ↦ F ω x))
    (hF_cont : ∀ ω, ContinuousOn (F ω) (Set.Icc a b)) :
    ∃ x_hat : Ω → ℝ, Measurable x_hat ∧ (∀ ω, x_hat ω ∈ Set.Icc a b) ∧
      (∀ ω, IsMinOn (F ω) (Set.Icc a b) (x_hat ω)) := by
  let m : Ω → ℝ := fun ω ↦ sInf (F ω '' Icc a b)
  have hm_meas : Measurable m :=
    measurable_sInf_image_of_compact isCompact_Icc (nonempty_Icc.mpr hab) hF_meas hF_cont
  let A : Ω → Set ℝ := fun ω ↦ {x ∈ Icc a b | F ω x = m ω}
  have hA_ne : ∀ ω, (A ω).Nonempty := fun ω ↦ by
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) (hF_cont ω)
    exact ⟨x₀, hx₀, (sInf_image_eq_of_isMinOn hx₀ hmin).symm⟩
  have hA_closed : ∀ ω, IsClosed (A ω) := fun ω ↦
    (hF_cont ω).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hA_bdd : ∀ ω, BddBelow (A ω) := fun ω ↦ ⟨a, fun _ hx ↦ hx.1.1⟩
  let x_hat : Ω → ℝ := fun ω ↦ sInf (A ω)
  have hx_mem_A : ∀ ω, x_hat ω ∈ A ω := fun ω ↦
    (hA_closed ω).csInf_mem (hA_ne ω) (hA_bdd ω)
  refine ⟨x_hat, ?_, fun ω ↦ (hx_mem_A ω).1, fun ω y hy ↦ ?_⟩
  · refine measurable_of_Iic fun c ↦ ?_
    by_cases hca : c < a
    · have hemp : x_hat ⁻¹' Iic c = ∅ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hca.trans_le (hx_mem_A ω).1.1
      rw [hemp]; exact MeasurableSet.empty
    · push Not at hca
      by_cases hbc : b ≤ c
      · have huniv : x_hat ⁻¹' Iic c = univ := by
          ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
          exact (hx_mem_A ω).1.2.trans hbc
        rw [huniv]; exact MeasurableSet.univ
      · push Not at hbc
        have heq : x_hat ⁻¹' Iic c = {ω | sInf (F ω '' Icc a c) = m ω} := by
          ext ω
          simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
          constructor
          · intro hxc
            refine le_antisymm ?_ ?_
            · exact (csInf_le (bddBelow_image_of_compact isCompact_Icc (nonempty_Icc.mpr hca)
                ((hF_cont ω).mono (Icc_subset_Icc_right hbc.le)))
                ⟨x_hat ω, ⟨(hx_mem_A ω).1.1, hxc⟩, rfl⟩).trans_eq (hx_mem_A ω).2
            · exact le_csInf ((nonempty_Icc.mpr hca).image (F ω)) (by
                rintro _ ⟨x, hx, rfl⟩
                exact csInf_le (bddBelow_image_of_compact isCompact_Icc (nonempty_Icc.mpr hab)
                  (hF_cont ω)) ⟨x, Icc_subset_Icc_right hbc.le hx, rfl⟩)
          · intro hinf
            obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hca)
              ((hF_cont ω).mono (Icc_subset_Icc_right hbc.le))
            have hx₀A : x₀ ∈ A ω :=
              ⟨Icc_subset_Icc_right hbc.le hx₀, (sInf_image_eq_of_isMinOn hx₀ hmin).symm.trans hinf⟩
            exact (csInf_le (hA_bdd ω) hx₀A).trans hx₀.2
        rw [heq]
        have hm_c : Measurable (fun ω ↦ sInf (F ω '' Icc a c)) :=
          measurable_sInf_image_of_compact isCompact_Icc (nonempty_Icc.mpr hca)
            (fun x hx ↦ hF_meas x (Icc_subset_Icc_right hbc.le hx))
            (fun ω ↦ (hF_cont ω).mono (Icc_subset_Icc_right hbc.le))
        exact measurableSet_eq_fun hm_c hm_meas
  · rw [mem_ofPred_eq, (hx_mem_A ω).2]
    exact csInf_le (bddBelow_image_of_compact isCompact_Icc (nonempty_Icc.mpr hab) (hF_cont ω))
      ⟨y, hy, rfl⟩

/-- Compact axis-aligned 2-dimensional parameter box in `EuclideanSpace ℝ (Fin 2)`. -/
def ssaltParamBox (a₀ b₀ a₁ b₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 ∈ Set.Icc a₀ b₀ ∧ θ 1 ∈ Set.Icc a₁ b₁}

theorem mem_ssaltParamBox {a₀ b₀ a₁ b₁ : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ ssaltParamBox a₀ b₀ a₁ b₁ ↔ θ 0 ∈ Set.Icc a₀ b₀ ∧ θ 1 ∈ Set.Icc a₁ b₁ := Iff.rfl

private lemma continuous_mkE2 : Continuous (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] :
    EuclideanSpace ℝ (Fin 2))) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private lemma mkE2_eta (θ : EuclideanSpace ℝ (Fin 2)) : !₂[θ 0, θ 1] = θ := by
  ext i; fin_cases i <;> rfl

/-- Any axis-aligned parameter box `ssaltParamBox a₀ b₀ a₁ b₁` is compact. -/
theorem isCompact_ssaltParamBox (a₀ b₀ a₁ b₁ : ℝ) :
    IsCompact (ssaltParamBox a₀ b₀ a₁ b₁) := by
  have himg : ssaltParamBox a₀ b₀ a₁ b₁ =
      (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Icc a₀ b₀ ×ˢ Icc a₁ b₁) := by
    ext θ
    simp only [mem_ssaltParamBox, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨θ 0, θ 1, ⟨h0, h1⟩, mkE2_eta θ⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩; exact ⟨hx, hy⟩
  rw [himg]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_mkE2

/-- A point strictly inside all coordinate bounds lies in the interior of `ssaltParamBox`. -/
theorem mem_interior_ssaltParamBox {a₀ b₀ a₁ b₁ c₀ c₁ : ℝ}
    (h0l : a₀ < c₀) (h0u : c₀ < b₀) (h1l : a₁ < c₁) (h1u : c₁ < b₁) :
    !₂[c₀, c₁] ∈ interior (ssaltParamBox a₀ b₀ a₁ b₁) := by
  refine mem_interior.mpr ⟨{θ : EuclideanSpace ℝ (Fin 2) | θ 0 ∈ Ioo a₀ b₀ ∧ θ 1 ∈ Ioo a₁ b₁},
    fun θ hθ ↦ ⟨Ioo_subset_Icc_self hθ.1, Ioo_subset_Icc_self hθ.2⟩, ?_, ?_⟩
  · exact (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  · exact ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩

private lemma measurable_caratheodory_Icc {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (hab : a ≤ b)
    {G : Ω → ℝ → ℝ} (hG_meas : ∀ x ∈ Icc a b, Measurable (fun ω ↦ G ω x))
    (hG_cont : ∀ ω, ContinuousOn (G ω) (Icc a b))
    {x_hat : Ω → ℝ} (hx_meas : Measurable x_hat) (hx_mem : ∀ ω, x_hat ω ∈ Icc a b) :
    Measurable (fun ω ↦ G ω (x_hat ω)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hEq : (fun ω ↦ G ω (x_hat ω)) = fun ω ↦ G ω a := by
      ext ω; congr 1; exact le_antisymm (hx_mem ω).2 (hx_mem ω).1
    rw [hEq]; exact hG_meas a (left_mem_Icc.mpr le_rfl)
  · have hba : 0 < b - a := sub_pos.mpr hlt
    let grid : ℕ → ℕ → ℝ := fun n k ↦ a + ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) * (b - a)
    let kn : ℕ → Ω → ℕ := fun n ω ↦ Nat.floor (((n + 1 : ℕ) : ℝ) * ((x_hat ω - a) / (b - a)))
    have hgrid_mem : ∀ n k, k ≤ n + 1 → grid n k ∈ Icc a b := fun n k hk ↦ by
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hle : (k : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast hk)
      refine ⟨by dsimp [grid]; nlinarith [div_nonneg (Nat.cast_nonneg k) hpos.le], ?_⟩
      dsimp [grid]; nlinarith
    have hkn_le : ∀ n ω, kn n ω ≤ n + 1 := fun n ω ↦ by
      refine Nat.floor_le_of_le ?_
      have hdiv : (x_hat ω - a) / (b - a) ≤ 1 :=
        (div_le_one hba).mpr (sub_le_sub_right (hx_mem ω).2 a)
      have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have hkn_meas : ∀ n, Measurable (kn n) := fun n ↦
      (measurable_const.mul ((hx_meas.sub measurable_const).div_const (b - a))).nat_floor
    have hstep_meas : ∀ n, Measurable (fun ω ↦ G ω (grid n (kn n ω))) := fun n ↦ by
      have hsum : (fun ω ↦ G ω (grid n (kn n ω))) = fun ω ↦
          ∑ k ∈ Finset.range (n + 2), if k = kn n ω then G ω (grid n k) else 0 := by
        ext ω
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr (Nat.lt_succ_of_le (hkn_le n ω))]
      rw [hsum]
      refine Finset.measurable_sum _ fun k hk ↦ ?_
      have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Measurable.ite (measurableSet_eq_fun measurable_const (hkn_meas n))
        (hG_meas (grid n k) (hgrid_mem n k hk_le)) measurable_const
    refine measurable_of_tendsto_metrizable hstep_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    have hgrid_tend : Tendsto (fun n ↦ grid n (kn n ω)) atTop (𝓝 (x_hat ω)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hu_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) * ((x_hat ω - a) / (b - a)) :=
        mul_nonneg hpos.le (div_nonneg (sub_nonneg.mpr (hx_mem ω).1) hba.le)
      have hfl1 : (kn n ω : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((x_hat ω - a) / (b - a)) :=
        Nat.floor_le hu_nn
      have hfl2 : ((n + 1 : ℕ) : ℝ) * ((x_hat ω - a) / (b - a)) < (kn n ω : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdiff1 : grid n (kn n ω) ≤ x_hat ω := by
        dsimp [grid]
        have h1 : (kn n ω : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (x_hat ω - a) / (b - a) :=
          (div_le_iff₀ hpos).mpr (by linarith)
        have h2 := mul_le_mul_of_nonneg_right h1 hba.le
        rw [div_mul_cancel₀ _ hba.ne'] at h2
        linarith
      have hdiff2 : x_hat ω - grid n (kn n ω) < (b - a) / ((n + 1 : ℕ) : ℝ) := by
        dsimp [grid]
        have h1 : (x_hat ω - a) / (b - a) - (kn n ω : ℝ) / ((n + 1 : ℕ) : ℝ) <
            1 / ((n + 1 : ℕ) : ℝ) := by
          have hlt' : (x_hat ω - a) / (b - a) < ((kn n ω : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
            rw [lt_div_iff₀ hpos]; linarith
          rw [add_div] at hlt'
          linarith
        have h2 := mul_lt_mul_of_pos_right h1 hba
        rw [sub_mul, div_mul_cancel₀ _ hba.ne', one_div_mul_eq_div] at h2
        linarith
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hdiff1), neg_sub]
      have hNlt : (b - a) / ((n + 1 : ℕ) : ℝ) < ε := by
        rw [div_lt_iff₀ hpos]
        have hNn : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
        have hba_lt : b - a < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      exact hdiff2.trans hNlt
    exact ((hG_cont ω (x_hat ω) (hx_mem ω)).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hgrid_tend
        (Eventually.of_forall fun n ↦ hgrid_mem n (kn n ω) (hkn_le n ω)))

/-- Measurable lexicographic selection of a minimizer on a compact 2D parameter box. -/
theorem exists_measurable_isMinOn_ssaltParamBox {Ω : Type*} [MeasurableSpace Ω]
    {a₀ b₀ a₁ b₁ : ℝ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁)
    {F : Ω → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF_meas : ∀ θ ∈ ssaltParamBox a₀ b₀ a₁ b₁, Measurable (fun ω ↦ F ω θ))
    (hF_cont : ∀ ω, ContinuousOn (F ω) (ssaltParamBox a₀ b₀ a₁ b₁)) :
    ∃ θ_hat : Ω → EuclideanSpace ℝ (Fin 2), Measurable θ_hat ∧
      (∀ ω, θ_hat ω ∈ ssaltParamBox a₀ b₀ a₁ b₁) ∧
      (∀ ω, IsMinOn (F ω) (ssaltParamBox a₀ b₀ a₁ b₁) (θ_hat ω)) := by
  let B := ssaltParamBox a₀ b₀ a₁ b₁
  have hB_comp : IsCompact B := isCompact_ssaltParamBox a₀ b₀ a₁ b₁
  have hB_ne : B.Nonempty := ⟨!₂[a₀, a₁], ⟨left_mem_Icc.mpr h0, left_mem_Icc.mpr h1⟩⟩
  let m : Ω → ℝ := fun ω ↦ sInf (F ω '' B)
  have hm_meas : Measurable m :=
    measurable_sInf_image_of_compact hB_comp hB_ne hF_meas hF_cont
  let A₁ : Ω → Set ℝ := fun ω ↦ {x ∈ Icc a₀ b₀ | ∃ y ∈ Icc a₁ b₁, F ω !₂[x, y] = m ω}
  have hA₁_ne : ∀ ω, (A₁ ω).Nonempty := fun ω ↦ by
    obtain ⟨θ, hθB, hmin⟩ := hB_comp.exists_isMinOn hB_ne (hF_cont ω)
    exact ⟨θ 0, hθB.1, θ 1, hθB.2, by rw [mkE2_eta]; exact (sInf_image_eq_of_isMinOn hθB hmin).symm⟩
  have hA₁_closed : ∀ ω, IsClosed (A₁ ω) := fun ω ↦ by
    have hcomp_M : IsCompact {θ ∈ B | F ω θ = m ω} :=
      hB_comp.of_isClosed_subset
        ((hF_cont ω).preimage_isClosed_of_isClosed hB_comp.isClosed isClosed_singleton)
        (fun _ h ↦ h.1)
    have himg : A₁ ω = (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) '' {θ ∈ B | F ω θ = m ω} := by
      ext x
      simp only [A₁, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨hx, y, hy, hFxy⟩
        exact ⟨!₂[x, y], ⟨⟨hx, hy⟩, hFxy⟩, rfl⟩
      · rintro ⟨θ, ⟨⟨hθ0, hθ1⟩, hFθ⟩, rfl⟩
        exact ⟨hθ0, θ 1, hθ1, by rw [mkE2_eta]; exact hFθ⟩
    rw [himg]
    exact (hcomp_M.image (EuclideanSpace.proj (0 : Fin 2)).continuous).isClosed
  have hA₁_bdd : ∀ ω, BddBelow (A₁ ω) := fun ω ↦ ⟨a₀, fun _ hx ↦ hx.1.1⟩
  let x_hat : Ω → ℝ := fun ω ↦ sInf (A₁ ω)
  have hx_mem_A₁ : ∀ ω, x_hat ω ∈ A₁ ω := fun ω ↦
    (hA₁_closed ω).csInf_mem (hA₁_ne ω) (hA₁_bdd ω)
  have hx_meas : Measurable x_hat := by
    refine measurable_of_Iic fun c ↦ ?_
    by_cases hca : c < a₀
    · have hemp : x_hat ⁻¹' Iic c = ∅ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hca.trans_le (hx_mem_A₁ ω).1.1
      rw [hemp]; exact MeasurableSet.empty
    · push Not at hca
      by_cases hbc : b₀ ≤ c
      · have huniv : x_hat ⁻¹' Iic c = univ := by
          ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
          exact (hx_mem_A₁ ω).1.2.trans hbc
        rw [huniv]; exact MeasurableSet.univ
      · push Not at hbc
        let Bc := ssaltParamBox a₀ c a₁ b₁
        have hBc_sub : Bc ⊆ B := fun θ hθ ↦ ⟨Icc_subset_Icc_right hbc.le hθ.1, hθ.2⟩
        have hBc_comp : IsCompact Bc := isCompact_ssaltParamBox a₀ c a₁ b₁
        have hBc_ne : Bc.Nonempty := ⟨!₂[a₀, a₁], ⟨left_mem_Icc.mpr hca, left_mem_Icc.mpr h1⟩⟩
        have heq : x_hat ⁻¹' Iic c = {ω | sInf (F ω '' Bc) = m ω} := by
          ext ω
          simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
          constructor
          · intro hxc
            obtain ⟨hxI, y, hy, hFxy⟩ := hx_mem_A₁ ω
            refine le_antisymm ?_ ?_
            · exact (csInf_le (bddBelow_image_of_compact hBc_comp hBc_ne
                ((hF_cont ω).mono hBc_sub)) ⟨!₂[x_hat ω, y], ⟨⟨hxI.1, hxc⟩, hy⟩, rfl⟩).trans_eq hFxy
            · exact le_csInf (hBc_ne.image (F ω)) (by
                rintro _ ⟨θ, hθ, rfl⟩
                exact csInf_le (bddBelow_image_of_compact hB_comp hB_ne (hF_cont ω))
                  ⟨θ, hBc_sub hθ, rfl⟩)
          · intro hinf
            obtain ⟨θ, hθBc, hmin⟩ := hBc_comp.exists_isMinOn hBc_ne ((hF_cont ω).mono hBc_sub)
            have hθ0A : θ 0 ∈ A₁ ω := ⟨Icc_subset_Icc_right hbc.le hθBc.1, θ 1, hθBc.2, by
              rw [mkE2_eta]; exact (sInf_image_eq_of_isMinOn hθBc hmin).symm.trans hinf⟩
            exact (csInf_le (hA₁_bdd ω) hθ0A).trans hθBc.1.2
        rw [heq]
        have hm_c : Measurable (fun ω ↦ sInf (F ω '' Bc)) :=
          measurable_sInf_image_of_compact hBc_comp hBc_ne
            (fun θ hθ ↦ hF_meas θ (hBc_sub hθ)) (fun ω ↦ (hF_cont ω).mono hBc_sub)
        exact measurableSet_eq_fun hm_c hm_meas
  let G : Ω → ℝ → ℝ := fun ω y ↦ F ω !₂[x_hat ω, y]
  have hG_meas : ∀ y ∈ Icc a₁ b₁, Measurable (fun ω ↦ G ω y) := fun y hy ↦ by
    refine measurable_caratheodory_Icc h0 (G := fun ω x ↦ F ω !₂[x, y])
      (fun x hx ↦ hF_meas !₂[x, y] ⟨hx, hy⟩) (fun ω ↦ ?_) hx_meas (fun ω ↦ (hx_mem_A₁ ω).1)
    exact (hF_cont ω).comp
      (continuous_mkE2.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun x hx ↦ ⟨hx, hy⟩)
  have hG_cont : ∀ ω, ContinuousOn (G ω) (Icc a₁ b₁) := fun ω ↦
    (hF_cont ω).comp (continuous_mkE2.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy ↦ ⟨(hx_mem_A₁ ω).1, hy⟩)
  obtain ⟨y_hat, hy_meas, hy_mem, hy_min⟩ := exists_measurable_isMinOn_Icc h1 hG_meas hG_cont
  refine ⟨fun ω ↦ !₂[x_hat ω, y_hat ω], continuous_mkE2.measurable.comp (hx_meas.prodMk hy_meas),
    fun ω ↦ ⟨(hx_mem_A₁ ω).1, hy_mem ω⟩, fun ω θ hθ ↦ ?_⟩
  obtain ⟨_, y₀, hy₀, hFy₀⟩ := hx_mem_A₁ ω
  have hle_m : F ω !₂[x_hat ω, y_hat ω] ≤ m ω := (hy_min ω hy₀).trans_eq hFy₀
  exact hle_m.trans (csInf_le (bddBelow_image_of_compact hB_comp hB_ne (hF_cont ω)) ⟨θ, hθ, rfl⟩)

/-! ### 2. Genuine i.i.d. SSALT Product Probability Space & Empirical MDPDE/MLE Witnesses -/

/-- Genuine i.i.d. product probability space witness for the SSALT mixed measure equipped with
compact neighborhoods and measurable empirical MDPDE/MLE minimizers in the 2D and 1D settings. -/
theorem exists_ssalt_iid_mdpde_witness (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (D₂ : Set (EuclideanSpace ℝ (Fin 2))) (D₀ D₁ : Set ℝ)
      (θ_hat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2))
      (a0_hat a1_hat : ℕ → (ℕ → ℝ) → ℝ),
      IsCompact D₂ ∧ !₂[a₀, a₁] ∈ interior D₂ ∧
      IsCompact D₀ ∧ a₀ ∈ interior D₀ ∧
      IsCompact D₁ ∧ a₁ ∈ interior D₁ ∧
      ProbabilityTheory.iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) P ∧
      (∀ k, ProbabilityTheory.HasLaw (fun (ω : ℕ → ℝ) ↦ ω k)
        (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P) ∧
      (∀ N, AEMeasurable (θ_hat N) P) ∧
      (∀ N ω, θ_hat N ω ∈ D₂) ∧
      (∀ (N : ℕ) ω, IsMinOn
        (fun θ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω k) θ)
        D₂ (θ_hat N ω)) ∧
      (∀ N, AEMeasurable (a0_hat N) P) ∧
      (∀ N ω, a0_hat N ω ∈ D₀) ∧
      (∀ (N : ℕ) ω, IsMinOn
        (fun b₀ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω k) !₂[b₀, a₁])
        D₀ (a0_hat N ω)) ∧
      (∀ N, AEMeasurable (a1_hat N) P) ∧
      (∀ N ω, a1_hat N ω ∈ D₁) ∧
      (∀ (N : ℕ) ω, IsMinOn
        (fun b₁ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω k) !₂[a₀, b₁])
        D₁ (a1_hat N ω)) := by
  let μ₀ := ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂
  have : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos ..) (ssaltScale_pos ..) hτ₁ hτ
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have : IsProbabilityMeasure P := inferInstance
  let D₂ := ssaltParamBox (a₀ - 1) (a₀ + 1) (a₁ - 1) (a₁ + 1)
  let D₀ := Icc (a₀ - 1) (a₀ + 1)
  let D₁ := Icc (a₁ - 1) (a₁ + 1)
  have hF2_meas : ∀ (N : ℕ) (θ : EuclideanSpace ℝ (Fin 2)),
      Measurable (fun ω : ℕ → ℝ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω k) θ) := fun N θ ↦
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      (measurable_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ θ).comp (measurable_pi_apply k))
  have hF2_cont : ∀ (N : ℕ) (ω : ℕ → ℝ),
      Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω k) θ) := fun N ω ↦ by
    refine continuous_const.mul ?_
    induction Finset.range N using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω a)).add ih
  have hθ_ex : ∀ N : ℕ, ∃ f : (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2),
      Measurable f ∧ (∀ ω, f ω ∈ D₂) ∧
      (∀ ω, IsMinOn (fun θ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω k) θ) D₂ (f ω)) := fun N ↦
    exists_measurable_isMinOn_ssaltParamBox (by linarith) (by linarith)
      (fun θ _ ↦ hF2_meas N θ) (fun ω ↦ (hF2_cont N ω).continuousOn)
  have ha0_ex : ∀ N : ℕ, ∃ f : (ℕ → ℝ) → ℝ,
      Measurable f ∧ (∀ ω, f ω ∈ D₀) ∧
      (∀ ω, IsMinOn (fun b₀ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω k) !₂[b₀, a₁]) D₀ (f ω)) := fun N ↦
    exists_measurable_isMinOn_Icc (by linarith)
      (fun b₀ _ ↦ hF2_meas N !₂[b₀, a₁])
      (fun ω ↦ ((hF2_cont N ω).comp (continuous_mkE2.comp
        (continuous_id.prodMk continuous_const))).continuousOn)
  have ha1_ex : ∀ N : ℕ, ∃ f : (ℕ → ℝ) → ℝ,
      Measurable f ∧ (∀ ω, f ω ∈ D₁) ∧
      (∀ ω, IsMinOn (fun b₁ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (ω k) !₂[a₀, b₁]) D₁ (f ω)) := fun N ↦
    exists_measurable_isMinOn_Icc (by linarith)
      (fun b₁ _ ↦ hF2_meas N !₂[a₀, b₁])
      (fun ω ↦ ((hF2_cont N ω).comp (continuous_mkE2.comp
        (continuous_const.prodMk continuous_id))).continuousOn)
  choose θ_hat hθ_m hθ_mem hθ_min using hθ_ex
  choose a0_hat ha0_m ha0_mem ha0_min using ha0_ex
  choose a1_hat ha1_m ha1_mem ha1_min using ha1_ex
  refine ⟨P, inferInstance, D₂, D₀, D₁, θ_hat, a0_hat, a1_hat,
    isCompact_ssaltParamBox ..,
    mem_interior_ssaltParamBox (by linarith) (by linarith) (by linarith) (by linarith),
    isCompact_Icc,
    mem_interior.mpr ⟨Ioo (a₀ - 1) (a₀ +
      1), Ioo_subset_Icc_self, isOpen_Ioo, by linarith, by linarith⟩,
    isCompact_Icc,
    mem_interior.mpr ⟨Ioo (a₁ - 1) (a₁ +
      1), Ioo_subset_Icc_self, isOpen_Ioo, by linarith, by linarith⟩,
    iIndepFun_infinitePi (fun _ ↦ measurable_id),
    fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (μ :=
      fun _ : ℕ ↦ μ₀) k⟩,
    fun N ↦ (hθ_m N).aemeasurable, hθ_mem, hθ_min,
    fun N ↦ (ha0_m N).aemeasurable, ha0_mem, ha0_min,
    fun N ↦ (ha1_m N).aemeasurable, ha1_mem, ha1_min⟩

end Papers.arxiv_2506_04445
