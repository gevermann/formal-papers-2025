module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, "An Elementary Characterization of the
Gauss--Kuzmin Measure in the Theory of Continued Fractions", arXiv:2511.01992 (v1),
https://arxiv.org/abs/2511.01992v1 (Integers 25 (2025), Paper No. A89, 32 pp.). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2511_01992.Characterization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimality of the Gauss--Kuzmin Reversal-Symmetry Characterization

Sharpness of the infinite-length-set hypothesis in the reversal-symmetry characterization of the
Gauss--Kuzmin measure under standard Lean axioms: (1) downward propagation of reversal symmetry
from agreement with `gaussMeasure` on all positive-digit cylinders (or fundamental intervals) of
exact length `N` to reversal symmetry on all positive-digit strings of length at most `N`
(`cfCylinder_reverse_of_eq_gaussMeasure_length`,
`fundamentalInterval_reverse_of_eq_gaussMeasure_length`); and (2) explicit smooth
cubic-perturbation construction of Borel probability measures `μ ≠ gaussMeasure` on `[0, 1]` with
continuous nonnegative densities satisfying reversal symmetry on all positive-digit strings of
length at most `N` (`exists_ne_gaussMeasure_with_reverse_symmetry`).

## Main declarations

`cfCylinder_reverse_of_eq_gaussMeasure_length`,
`fundamentalInterval_reverse_of_eq_gaussMeasure_length`,
`exists_ne_gaussMeasure_with_reverse_symmetry`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- `\label{lem:proof1.2-lem}`, `\label{eq:proof1.2-lem1}`:
  `cfCylinder_reverse_of_eq_gaussMeasure_length`,
  `fundamentalInterval_reverse_of_eq_gaussMeasure_length`.
- `\label{thm:gk-characterization-optimality}`,
  `\label{eq:proof1.2-f-def}`--`\label{eq:proof1.2-f0-property3}`:
  `exists_ne_gaussMeasure_with_reverse_symmetry`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01992

open Filter Function GenContFract MeasureTheory Set Topology
open scoped ENNReal

section Optimality

private def posDigitList {k : ℕ} (f : Fin k → {d : ℕ // 1 ≤ d}) : List ℕ :=
  List.ofFn fun i ↦ (f i).1

private lemma length_posDigitList {k : ℕ} (f : Fin k → {d : ℕ // 1 ≤ d}) :
    (posDigitList f).length = k := by
  simp [posDigitList]

private lemma one_le_mem_posDigitList {k : ℕ} (f : Fin k → {d : ℕ // 1 ≤ d}) :
    ∀ d ∈ posDigitList f, 1 ≤ d := by
  intro d hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  exact (f i).2

private lemma posDigitList_injective {k : ℕ} :
    Injective (posDigitList (k := k)) := by
  intro f g hfg
  funext i
  refine Subtype.ext ?_
  have hi := congrArg (fun l : List ℕ ↦ l[i.1]?) hfg
  simpa [posDigitList] using hi

/-- If `1 ≤ N` and a Borel probability measure `μ` supported on `[0, 1]` agrees with
`gaussMeasure` on `cfCylinder a` for every positive-integer string `a` of length `N`, then
`μ (cfCylinder a) = μ (cfCylinder a.reverse)` for every positive-integer string `a` of length at
most `N`. -/
theorem cfCylinder_reverse_of_eq_gaussMeasure_length {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 1)ᶜ = 0)
    (heq : ∀ a : List ℕ, a.length = N → (∀ d ∈ a, 1 ≤ d) →
      μ (cfCylinder a) = gaussMeasure (cfCylinder a)) :
    ∀ a : List ℕ, a.length ≤ N → (∀ d ∈ a, 1 ≤ d) →
      μ (cfCylinder a) = μ (cfCylinder a.reverse) := by
  let U : Set ℝ := ⋃ f : Fin N → {d : ℕ // 1 ≤ d}, cfCylinder (posDigitList f)
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun f ↦ measurableSet_cfCylinder (posDigitList f)
  have hU_sub_Ioo : U ⊆ Ioo (0 : ℝ) 1 := by
    refine iUnion_subset fun f x hx ↦ ?_
    obtain ⟨hx_Ico, hd⟩ := mem_cfCylinder_iff.mp hx
    have h0_lt : 0 < N := hN
    have hd1 : cfDigit x 1 = (f ⟨0, h0_lt⟩).1 := by
      simpa [posDigitList] using hd 0 (by simp [posDigitList]; omega)
    have h1_le : 1 ≤ cfDigit x 1 := hd1 ▸ (f ⟨0, h0_lt⟩).2
    have hx_pos : 0 < x := by simpa using (one_le_cfDigit_succ_iff hx_Ico 0).mp h1_le
    exact ⟨hx_pos, hx_Ico.2⟩
  have hU_sub_Icc : U ⊆ Icc (0 : ℝ) 1 := hU_sub_Ioo.trans Ioo_subset_Icc_self
  have hdisj_U : Pairwise fun f g : Fin N → {d : ℕ // 1 ≤ d} ↦
      Disjoint (cfCylinder (posDigitList f)) (cfCylinder (posDigitList g)) :=
    fun _ _ hne ↦ disjoint_cfCylinder_of_ne (by simp [length_posDigitList])
      (fun he ↦ hne (posDigitList_injective he))
  have hdiff_sub_rat : Icc (0 : ℝ) 1 \ U ⊆ range ((↑) : ℚ → ℝ) := by
    intro x ⟨hx_Icc, hxU⟩
    rcases eq_or_lt_of_le hx_Icc.1 with rfl | hx_pos
    · exact ⟨0, by norm_num⟩
    rcases eq_or_lt_of_le hx_Icc.2 with rfl | hx_lt1
    · exact ⟨1, by norm_num⟩
    by_contra hx_irr
    have hirr : Irrational x := hx_irr
    have hx_Ico : x ∈ Ico (0 : ℝ) 1 := ⟨hx_pos.le, hx_lt1⟩
    have hd := (irrational_iff_forall_one_le_cfDigit hx_Ico).mp hirr
    let f : Fin N → {d : ℕ // 1 ≤ d} := fun i ↦ ⟨cfDigit x (i.1 + 1), hd (i.1 + 1) (by omega)⟩
    apply hxU
    refine mem_iUnion.mpr ⟨f, mem_cfCylinder_iff.mpr ⟨hx_Ico, fun i hi ↦ ?_⟩⟩
    rw [length_posDigitList] at hi
    simp [posDigitList, f]
  have hgauss_diff : gaussMeasure (Icc (0 : ℝ) 1 \ U) = 0 :=
    measure_mono_null hdiff_sub_rat ((countable_range _).measure_zero gaussMeasure)
  have hgauss_Icc : gaussMeasure (Icc (0 : ℝ) 1) = 1 := by
    have huniv : gaussMeasure (Icc (0 : ℝ) 1 ∪ (Icc (0 : ℝ) 1)ᶜ) = 1 := by
      rw [union_compl_self, measure_univ]
    rwa [measure_union disjoint_compl_right measurableSet_Icc.compl, gaussMeasure_compl_Icc,
      add_zero] at huniv
  have hgauss_U : gaussMeasure U = 1 := by
    have hsplit := measure_inter_add_sdiff (Icc (0 : ℝ) 1) hU_meas (μ := gaussMeasure)
    rwa [inter_eq_self_of_subset_right hU_sub_Icc, hgauss_diff, add_zero, hgauss_Icc] at hsplit
  have hμ_U : μ U = 1 := by
    rw [measure_iUnion hdisj_U fun f ↦ measurableSet_cfCylinder (posDigitList f)]
    have hterm : ∀ f : Fin N → {d : ℕ // 1 ≤ d},
        μ (cfCylinder (posDigitList f)) = gaussMeasure (cfCylinder (posDigitList f)) :=
      fun f ↦ heq (posDigitList f) (length_posDigitList f) (one_le_mem_posDigitList f)
    simp_rw [hterm]
    rw [← measure_iUnion hdisj_U fun f ↦ measurableSet_cfCylinder (posDigitList f), hgauss_U]
  have hμ_Icc : μ (Icc (0 : ℝ) 1) = 1 := by
    have huniv : μ (Icc (0 : ℝ) 1 ∪ (Icc (0 : ℝ) 1)ᶜ) = 1 := by
      rw [union_compl_self, measure_univ]
    rwa [measure_union disjoint_compl_right measurableSet_Icc.compl, hsupp, add_zero] at huniv
  have hμ_diff : μ (Icc (0 : ℝ) 1 \ U) = 0 := by
    rw [measure_sdiff hU_sub_Icc hU_meas.nullMeasurableSet (measure_ne_top μ _), hμ_Icc, hμ_U,
      tsub_self]
  have heq_le : ∀ b : List ℕ, b ≠ [] → b.length ≤ N → (∀ d ∈ b, 1 ≤ d) →
      μ (cfCylinder b) = gaussMeasure (cfCylinder b) := by
    intro b hb_ne hblen hb
    have hb_Ioo : cfCylinder b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ by
      obtain ⟨hx_Ico, hd⟩ := mem_cfCylinder_iff.mp hx
      have hlen_pos : 0 < b.length := List.length_pos_of_ne_nil hb_ne
      have h1_le : 1 ≤ cfDigit x 1 := by
        rw [hd 0 hlen_pos]
        exact hb _ (List.getElem_mem _)
      exact ⟨by simpa using (one_le_cfDigit_succ_iff hx_Ico 0).mp h1_le, hx_Ico.2⟩
    have hb_diff_sub : cfCylinder b \ U ⊆ Icc (0 : ℝ) 1 \ U :=
      fun _ ⟨hxb, hxU⟩ ↦ ⟨Ioo_subset_Icc_self (hb_Ioo hxb), hxU⟩
    have hμ_b_diff : μ (cfCylinder b \ U) = 0 := measure_mono_null hb_diff_sub hμ_diff
    have hg_b_diff : gaussMeasure (cfCylinder b \ U) = 0 :=
      measure_mono_null hb_diff_sub hgauss_diff
    have hinter_eq : cfCylinder b ∩ U =
        ⋃ g : Fin (N - b.length) → {d : ℕ // 1 ≤ d}, cfCylinder (b ++ posDigitList g) := by
      ext x
      simp only [mem_inter_iff, U, mem_iUnion]
      constructor
      · rintro ⟨hxb, f, hxf⟩
        let g : Fin (N - b.length) → {d : ℕ // 1 ≤ d} :=
          fun j ↦ f ⟨b.length + j.1, by omega⟩
        refine ⟨g, ?_⟩
        have hlist_eq : posDigitList f = b ++ posDigitList g :=
          List.ext_getElem (by simp [length_posDigitList]; omega) fun i h1 _ ↦ by
            by_cases hib : i < b.length
            · rw [List.getElem_append_left hib, ← (mem_cfCylinder_iff.mp hxb).2 i hib,
                (mem_cfCylinder_iff.mp hxf).2 i h1]
            · rw [List.getElem_append_right (Nat.le_of_not_lt hib)]
              simp [posDigitList, g, show b.length + (i - b.length) = i by omega]
        rwa [← hlist_eq]
      · rintro ⟨g, hxg⟩
        refine ⟨cfCylinder_append_subset_left b (posDigitList g) hxg, ?_⟩
        have hlen_bg : (b ++ posDigitList g).length = N := by
          rw [List.length_append, length_posDigitList]
          omega
        have hpos_bg : ∀ d ∈ b ++ posDigitList g, 1 ≤ d := fun d hd ↦ by
          rcases List.mem_append.mp hd with hd | hd
          · exact hb d hd
          · exact one_le_mem_posDigitList g d hd
        let f : Fin N → {d : ℕ // 1 ≤ d} := fun i ↦
          ⟨(b ++ posDigitList g)[i.1]'(by omega), hpos_bg _ (List.getElem_mem _)⟩
        have hlist_eq : posDigitList f = b ++ posDigitList g :=
          List.ext_getElem (by rw [length_posDigitList, hlen_bg]) fun i _ _ ↦ by
            simp [posDigitList, f]
        exact ⟨f, by rwa [hlist_eq]⟩
    have hdisj_b : Pairwise fun g₁ g₂ : Fin (N - b.length) → {d : ℕ // 1 ≤ d} ↦
        Disjoint (cfCylinder (b ++ posDigitList g₁)) (cfCylinder (b ++ posDigitList g₂)) :=
      fun _ _ hne ↦ disjoint_cfCylinder_of_ne (by simp [length_posDigitList])
        (fun he ↦ hne (posDigitList_injective (List.append_cancel_left he)))
    have hinter_meas : μ (cfCylinder b ∩ U) = gaussMeasure (cfCylinder b ∩ U) := by
      rw [hinter_eq,
        measure_iUnion hdisj_b fun g ↦ measurableSet_cfCylinder (b ++ posDigitList g)]
      have hterm : ∀ g : Fin (N - b.length) → {d : ℕ // 1 ≤ d},
          μ (cfCylinder (b ++ posDigitList g)) =
            gaussMeasure (cfCylinder (b ++ posDigitList g)) := fun g ↦ by
        refine heq (b ++ posDigitList g)
          (by rw [List.length_append, length_posDigitList]; omega) fun d hd ↦ ?_
        rcases List.mem_append.mp hd with hd | hd
        · exact hb d hd
        · exact one_le_mem_posDigitList g d hd
      simp_rw [hterm]
      rw [← measure_iUnion hdisj_b fun g ↦ measurableSet_cfCylinder (b ++ posDigitList g)]
    rw [← measure_inter_add_sdiff (cfCylinder b) hU_meas,
      ← measure_inter_add_sdiff (cfCylinder b) hU_meas (μ := gaussMeasure),
      hμ_b_diff, hg_b_diff, add_zero, add_zero, hinter_meas]
  intro a halen ha
  by_cases ha_ne : a = []
  · subst ha_ne; simp
  have har_ne : a.reverse ≠ [] := by simpa using ha_ne
  have har_len : a.reverse.length ≤ N := by simpa using halen
  have har : ∀ d ∈ a.reverse, 1 ≤ d := by simpa using ha
  rw [heq_le a ha_ne halen ha, heq_le a.reverse har_ne har_len har,
    gaussMeasure_cfCylinder_reverse ha]

/-- Non-atomic fundamental-interval form: if `1 ≤ N` and a non-atomic Borel probability measure
`μ` supported on `[0, 1]` agrees with `gaussMeasure` on `fundamentalInterval a` for every
positive-integer string `a` of length `N`, then
`μ (fundamentalInterval a) = μ (fundamentalInterval a.reverse)` for every positive-integer string
`a` of length at most `N`. -/
theorem fundamentalInterval_reverse_of_eq_gaussMeasure_length {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsupp : μ (Icc 0 1)ᶜ = 0)
    (heq : ∀ a : List ℕ, a.length = N → (∀ d ∈ a, 1 ≤ d) →
      μ (fundamentalInterval a) = gaussMeasure (fundamentalInterval a)) :
    ∀ a : List ℕ, a.length ≤ N → (∀ d ∈ a, 1 ≤ d) →
      μ (fundamentalInterval a) = μ (fundamentalInterval a.reverse) := by
  have heq_cyl : ∀ a : List ℕ, a.length = N → (∀ d ∈ a, 1 ≤ d) →
      μ (cfCylinder a) = gaussMeasure (cfCylinder a) := fun a hlen ha ↦ by
    rw [measure_cfCylinder_eq_fundamentalInterval ha,
      measure_cfCylinder_eq_fundamentalInterval ha, heq a hlen ha]
  have hrev := cfCylinder_reverse_of_eq_gaussMeasure_length hN hsupp heq_cyl
  intro a halen ha
  have har : ∀ d ∈ a.reverse, 1 ≤ d := by simpa using ha
  rw [← measure_cfCylinder_eq_fundamentalInterval ha,
    ← measure_cfCylinder_eq_fundamentalInterval har, hrev a halen ha]

private noncomputable def cubicPerturb (α β x : ℝ) : ℝ :=
  if x ≤ α then 0 else if β ≤ x then 0 else (x - α) * (β - x) * (x - (α + β) / 2)

private lemma continuous_cubicPerturb (α β : ℝ) : Continuous (cubicPerturb α β) := by
  let m : ℝ := (α + β) / 2
  let h : ℝ → ℝ := fun x ↦ if β ≤ x then 0 else (x - α) * (β - x) * (x - m)
  have hh_cont : Continuous h := by
    refine continuous_const.if_le
      (((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)).mul
        (continuous_id.sub continuous_const))
      continuous_const continuous_id fun x hx ↦ ?_
    subst hx; ring
  change Continuous fun x ↦ if x ≤ α then 0 else h x
  refine continuous_const.if_le hh_cont continuous_id continuous_const fun x hx ↦ ?_
  subst hx
  dsimp only [h]
  split_ifs <;> ring

private lemma neg_one_le_cubicPerturb {α β : ℝ} (hα0 : 0 ≤ α) (hβ1 : β ≤ 1) (x : ℝ) :
    -1 ≤ cubicPerturb α β x := by
  dsimp only [cubicPerturb]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    have h1' : 0 ≤ x - α ∧ x - α ≤ 1 := ⟨by linarith, by linarith⟩
    have h2' : 0 ≤ β - x ∧ β - x ≤ 1 := ⟨by linarith, by linarith⟩
    have hm' : -1 ≤ x - (α + β) / 2 := by linarith
    have hprod_le : (x - α) * (β - x) ≤ 1 := by nlinarith
    have hprod_nn : 0 ≤ (x - α) * (β - x) := mul_nonneg h1'.1 h2'.1
    nlinarith

private lemma setIntegral_cubicPerturb {α β u v : ℝ} (hu : α ≤ u) (huv : u ≤ v) (hv : v ≤ β) :
    let m : ℝ := (α + β) / 2
    let G : ℝ → ℝ := fun x ↦ -(x - m) ^ 4 / 4 + ((β - α) / 2) ^ 2 * (x - m) ^ 2 / 2
    (∫ x in Icc u v, cubicPerturb α β x) = G v - G u := by
  intro m G
  have hcongr : EqOn (cubicPerturb α β)
      (fun x : ℝ ↦ (x - α) * (β - x) * (x - m)) (Ioc u v) := fun x hx ↦ by
    have hxα : α ≤ x := hu.trans hx.1.le
    have hxβ : x ≤ β := hx.2.trans hv
    dsimp only [cubicPerturb, m]
    split_ifs with h1 h2
    · have : x = α := le_antisymm h1 hxα
      subst this; ring
    · have : x = β := le_antisymm hxβ h2
      subst this; ring
    · rfl
  rw [integral_Icc_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le huv]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun x _ ↦ ?_) ?_
  · have hd_sub : HasDerivAt (fun x : ℝ ↦ x - m) 1 x := (hasDerivAt_id x).sub_const m
    have hd4 : HasDerivAt (fun x : ℝ ↦ -(x - m) ^ 4 / 4) (-(x - m) ^ 3) x := by
      convert ((hd_sub.pow 4).neg).div_const 4 using 1
      ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ ((β - α) / 2) ^ 2 * (x - m) ^ 2 / 2)
        (((β - α) / 2) ^ 2 * (x - m)) x := by
      convert (((hd_sub.pow 2).const_mul (((β - α) / 2) ^ 2)).div_const 2) using 1
      ring
    convert hd4.add hd2 using 1
    dsimp only [m]
    ring
  · exact ((((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).mul
        (continuous_id.sub continuous_const)).continuousOn).intervalIntegrable_of_Icc huv

private lemma measure_apply_withDensity_unit {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ f x)
    (hμ : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x))
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E ⊆ Icc (0 : ℝ) 1) :
    μ E = ENNReal.ofReal (∫ x in E, f x) := by
  rw [hμ, withDensity_apply _ hE, Measure.restrict_restrict hE, inter_eq_left.mpr hsub]
  have hint : Integrable f (volume.restrict E) := hf_cont.integrableOn_Icc.mono_set hsub
  have hae : 0 ≤ᵐ[volume.restrict E] f :=
    ae_restrict_of_forall_mem hE fun x hx ↦ hf_nonneg x (hsub hx)
  exact (ofReal_integral_eq_lintegral_ofReal hint hae).symm

private lemma measure_real_apply_withDensity_unit {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ f x)
    (hμ : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x))
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E ⊆ Icc (0 : ℝ) 1) :
    μ.real E = ∫ x in E, f x := by
  have hae : 0 ≤ᵐ[volume.restrict E] f :=
    ae_restrict_of_forall_mem hE fun x hx ↦ hf_nonneg x (hsub hx)
  rw [measureReal_def, measure_apply_withDensity_unit hf_cont hf_nonneg hμ hE hsub,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae)]

private lemma exists_ne_gaussMeasure_pos {N : ℕ} (hN : 1 ≤ N) :
    ∃ (μ : Measure ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ ContinuousOn f (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, 0 ≤ f x) ∧
      μ = (volume.restrict (Icc 0 1)).withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      (∀ a : List ℕ, a.length ≤ N → (∀ d ∈ a, 1 ≤ d) →
        μ (cfCylinder a) = μ (cfCylinder a.reverse)) ∧
      (∀ a : List ℕ, a.length ≤ N → (∀ d ∈ a, 1 ≤ d) →
        μ (fundamentalInterval a) = μ (fundamentalInterval a.reverse)) ∧
      μ ≠ gaussMeasure := by
  let a₀ : List ℕ := List.replicate N 2
  have ha₀_len : a₀.length = N := List.length_replicate
  have ha₀ : ∀ d ∈ a₀, 1 ≤ d := fun d hd ↦ by
    have := List.eq_of_mem_replicate hd
    omega
  set s₀ : ℕ → ℕ := cfStringSeq a₀
  have hs₀ : ∀ j, 1 ≤ j → j ≤ N → 1 ≤ s₀ j := by
    simpa [s₀, ha₀_len] using one_le_cfStringSeq_of_pos ha₀
  set α : ℝ := cylinderLeft s₀ N
  set β : ℝ := cylinderRight s₀ N
  have hαβ : α < β := cylinderLeft_lt_cylinderRight hs₀
  have hIcc_sub : Icc α β ⊆ Icc (0 : ℝ) 1 := by
    rw [← closedCylinder_def]
    exact closedCylinder_subset_Icc_zero_one hs₀
  have hα0 : 0 ≤ α := (hIcc_sub ⟨le_rfl, hαβ.le⟩).1
  have hβ1 : β ≤ 1 := (hIcc_sub ⟨hαβ.le, le_rfl⟩).2
  let g : ℝ → ℝ := cubicPerturb α β
  have hg_cont : Continuous g := continuous_cubicPerturb α β
  let f : ℝ → ℝ := fun x ↦ gaussDensity x + (1 / 4 : ℝ) * g x
  let μ : Measure ℝ := (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (f x)
  have : NullSingletonClass μ := nullSingletonClass_of_withDensity rfl
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    have hgd : ContinuousOn gaussDensity (Icc 0 1) := by
      rw [funext gaussDensity_def]
      exact continuousOn_genGaussDensity_unit zero_lt_one
    exact hgd.add (continuous_const.mul hg_cont).continuousOn
  have hf_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := fun x hx ↦ by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hden_pos : 0 < Real.log 2 * (1 + x) := mul_pos hlog2_pos (by linarith [hx.1])
    have hden_lt2 : Real.log 2 * (1 + x) < 2 := by nlinarith [hx.2]
    have hgd_gt : 1 / 2 < gaussDensity x := by
      rw [gaussDensity_eq_one_div]
      exact one_div_lt_one_div_of_lt hden_pos hden_lt2
    have hg_lb := neg_one_le_cubicPerturb hα0 hβ1 x
    dsimp only [f, g]
    linarith
  have hg_int_αβ : ∫ x in Icc α β, g x = 0 := by
    have hftc := setIntegral_cubicPerturb le_rfl hαβ.le le_rfl
    dsimp only [g] at *
    rw [hftc]
    ring
  have hg_int_unit : ∫ x in Icc (0 : ℝ) 1, g x = 0 := by
    have hunion : Icc (0 : ℝ) 1 = Icc α β ∪ (Icc (0 : ℝ) 1 \ Icc α β) :=
      (union_sdiff_cancel hIcc_sub).symm
    have hg_zero_diff : ∀ x ∈ Icc (0 : ℝ) 1 \ Icc α β, g x = 0 := fun x ⟨_, hx_not⟩ ↦ by
      dsimp only [g, cubicPerturb]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exfalso; exact hx_not ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩
    rw [hunion, setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Icc.diff measurableSet_Icc) hg_cont.integrableOn_Icc
      (hg_cont.integrableOn_Icc.mono_set sdiff_subset),
      hg_int_αβ, setIntegral_eq_zero_of_forall_eq_zero hg_zero_diff, add_zero]
  have hf_int_eq : ∀ {E : Set ℝ}, MeasurableSet E → E ⊆ Icc (0 : ℝ) 1 →
      ∫ x in E, f x = (∫ x in E, gaussDensity x) + (1 / 4 : ℝ) * ∫ x in E, g x :=
    fun {E} _ hsub ↦ by
      have hint_gd : IntegrableOn gaussDensity E volume := by
        rw [funext gaussDensity_def]
        exact (integrableOn_genGaussDensity_unit zero_lt_one).mono_set hsub
      have hint_g : IntegrableOn g E volume := hg_cont.integrableOn_Icc.mono_set hsub
      dsimp only [f]
      rw [integral_add hint_gd (hint_g.const_mul _), integral_const_mul]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have huniv : μ univ = μ (Icc (0 : ℝ) 1) := by
      dsimp only [μ]
      rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ measurableSet_Icc,
        Measure.restrict_restrict MeasurableSet.univ,
        Measure.restrict_restrict measurableSet_Icc, univ_inter, inter_self]
    rw [huniv, measure_apply_withDensity_unit hf_cont hf_nonneg rfl measurableSet_Icc Subset.rfl,
      hf_int_eq measurableSet_Icc Subset.rfl, setIntegral_gaussDensity_unit, hg_int_unit,
      mul_zero, add_zero, ENNReal.ofReal_one]
  have hsupp : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    dsimp only [μ]
    rw [withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure]
  have heq_fund : ∀ a : List ℕ, a.length = N → (∀ d ∈ a, 1 ≤ d) →
      μ (fundamentalInterval a) = gaussMeasure (fundamentalInterval a) := fun a halen ha ↦ by
    have hmeas_a := measurableSet_fundamentalInterval a
    have hsub_a := fundamentalInterval_subset_Icc ha
    have hg_int_a : ∫ x in fundamentalInterval a, g x = 0 := by
      by_cases ha_eq : a = a₀
      · subst ha_eq
        rw [fundamentalInterval_def, ha₀_len, cylinder_def]
        split_ifs
        · rw [← integral_Icc_eq_integral_Ico, hg_int_αβ]
        · rw [← integral_Icc_eq_integral_Ioc, hg_int_αβ]
      · have hdisj := disjoint_fundamentalInterval_of_ne ha ha₀ (halen.trans ha₀_len.symm) ha_eq
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        dsimp only [g, cubicPerturb]
        split_ifs with h1 h2
        · rfl
        · rfl
        · exfalso
          have hx_open : x ∈ openCylinder s₀ N := by
            rw [openCylinder_def]
            exact ⟨not_le.mp h1, not_le.mp h2⟩
          have hx_a₀ : x ∈ fundamentalInterval a₀ := by
            rw [fundamentalInterval_def, ha₀_len]
            exact openCylinder_subset_cylinder s₀ N hx_open
          exact disjoint_left.mp hdisj hx hx_a₀
    rw [measure_apply_withDensity_unit hf_cont hf_nonneg rfl hmeas_a hsub_a,
      hf_int_eq hmeas_a hsub_a, hg_int_a, mul_zero, add_zero, gaussMeasure_def,
      genGaussMeasure_apply zero_lt_one hmeas_a, inter_eq_left.mpr hsub_a]
    simp_rw [← gaussDensity_def]
  have heq_cyl : ∀ a : List ℕ, a.length = N → (∀ d ∈ a, 1 ≤ d) →
      μ (cfCylinder a) = gaussMeasure (cfCylinder a) := fun a halen ha ↦ by
    rw [measure_cfCylinder_eq_fundamentalInterval ha,
      measure_cfCylinder_eq_fundamentalInterval ha, heq_fund a halen ha]
  have hne : μ ≠ gaussMeasure := by
    intro hμ_eq
    set m : ℝ := (α + β) / 2
    have hαm : α ≤ m := by dsimp only [m]; linarith
    have hmβ : m ≤ β := by dsimp only [m]; linarith
    have hsub_αm : Icc α m ⊆ Icc (0 : ℝ) 1 := (Icc_subset_Icc_right hmβ).trans hIcc_sub
    have hg_neg : ∫ x in Icc α m, g x < 0 := by
      have hftc := setIntegral_cubicPerturb le_rfl hαm hmβ
      dsimp only [g] at *
      rw [hftc]
      have hval : (-(m - (α + β) / 2) ^ 4 / 4 +
            ((β - α) / 2) ^ 2 * (m - (α + β) / 2) ^ 2 / 2) -
          (-(α - (α + β) / 2) ^ 4 / 4 + ((β - α) / 2) ^ 2 * (α - (α + β) / 2) ^ 2 / 2) =
          -(β - α) ^ 4 / 64 := by
        dsimp only [m]; ring
      rw [hval]
      have hpos : 0 < (β - α) ^ 4 / 64 := by
        have : 0 < β - α := sub_pos.mpr hαβ
        positivity
      linarith
    have hμ_real : μ.real (Icc α m) = ∫ x in Icc α m, f x :=
      measure_real_apply_withDensity_unit hf_cont hf_nonneg rfl measurableSet_Icc hsub_αm
    have hg_real : gaussMeasure.real (Icc α m) = ∫ x in Icc α m, gaussDensity x := by
      rw [gaussMeasure_def, genGaussMeasure_real_apply zero_lt_one measurableSet_Icc,
        inter_eq_left.mpr hsub_αm]
      simp_rw [← gaussDensity_def]
    rw [hμ_eq, hg_real, hf_int_eq measurableSet_Icc hsub_αm] at hμ_real
    linarith
  exact ⟨μ, f, hprob, hf_cont, hf_nonneg, rfl,
    cfCylinder_reverse_of_eq_gaussMeasure_length hN hsupp heq_cyl,
    fundamentalInterval_reverse_of_eq_gaussMeasure_length hN hsupp heq_fund, hne⟩

/-- Optimality of the infinite-length-set hypothesis: for every `N : ℕ`, there exists a Borel
probability measure `μ ≠ gaussMeasure` on `[0, 1]` with continuous nonnegative density `f` that
satisfies reversal symmetry on both `cfCylinder` and `fundamentalInterval` for all positive-integer
strings of length at most `N`. -/
theorem exists_ne_gaussMeasure_with_reverse_symmetry (N : ℕ) :
    ∃ (μ : Measure ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ ContinuousOn f (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, 0 ≤ f x) ∧
      μ = (volume.restrict (Icc 0 1)).withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      (∀ a : List ℕ, a.length ≤ N → (∀ d ∈ a, 1 ≤ d) →
        μ (cfCylinder a) = μ (cfCylinder a.reverse)) ∧
      (∀ a : List ℕ, a.length ≤ N → (∀ d ∈ a, 1 ≤ d) →
        μ (fundamentalInterval a) = μ (fundamentalInterval a.reverse)) ∧
      μ ≠ gaussMeasure := by
  obtain ⟨μ, f, hprob, hf_cont, hf_nn, hμ, hcyl, hfund, hne⟩ :=
    exists_ne_gaussMeasure_pos (N := max N 1) (le_max_right N 1)
  exact ⟨μ, f, hprob, hf_cont, hf_nn, hμ,
    fun a halen ha ↦ hcyl a (halen.trans (le_max_left N 1)) ha,
    fun a halen ha ↦ hfund a (halen.trans (le_max_left N 1)) ha, hne⟩

end Optimality

end Papers.arxiv_2511_01992
