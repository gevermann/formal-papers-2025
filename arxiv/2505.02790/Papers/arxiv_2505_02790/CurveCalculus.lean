module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Di Marco, Gianluca Somma, Davide
   Vittone, "A note on the diameter of small sub-Riemannian balls", arXiv:2505.02790,
   https://arxiv.org/abs/2505.02790, DOI: https://doi.org/10.1515/agms-2025-0037. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02790.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Curve Operations, Manifold Absolute Continuity, and AC FTC

This module establishes the absolutely continuous curve calculus on smooth manifolds for
`arXiv:2505.02790` under standard Lean axioms:

1. Curve concatenation (`curveConcat`) and curve reversal (`curveReverse`), together with endpoint
   and shift/reflection derivative identities.
2. Uniform compactness-subdivision helpers (`iUnion_subdivision_Icc`, `exists_chart_subdivision`)
   covering continuous curves on `[a, b]` by finitely many smooth chart intervals.
3. Manifold absolute continuity (`IsAbsContCurveOn`): monotonicity, constant curves, local chart
   characterization, `C¹` sufficiency, a.e. manifold differentiability, concatenation, and reversal.
4. Fundamental Theorem of Calculus along absolutely continuous curves for `C¹` functions on open
   subsets of `M`.

## Main declarations

- `Papers.arxiv_2505_02790.curveConcat`, `Papers.arxiv_2505_02790.curveReverse`.
- `Papers.arxiv_2505_02790.exists_chart_subdivision`,
  `Papers.arxiv_2505_02790.iUnion_subdivision_Icc`.
- `Papers.arxiv_2505_02790.isAbsContCurveOn_of_locally_chart_absCont`,
  `Papers.arxiv_2505_02790.isAbsContCurveOn_of_single_chart`,
  `Papers.arxiv_2505_02790.isAbsContCurveOn_of_chart_hasDerivAt`,
  `Papers.arxiv_2505_02790.isAbsContCurveOn_of_contMDiffOn`,
  `Papers.arxiv_2505_02790.IsAbsContCurveOn.ae_mdifferentiableAt`,
  `Papers.arxiv_2505_02790.IsAbsContCurveOn.concat`,
  `Papers.arxiv_2505_02790.IsAbsContCurveOn.reverse`.
- `Papers.arxiv_2505_02790.IsAbsContCurveOn.absolutelyContinuousOnInterval_comp`,
  `Papers.arxiv_2505_02790.IsAbsContCurveOn.integral_mfderiv_eq_sub`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti
open TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal Real Topology

namespace Papers.arxiv_2505_02790

/-! ### 1. Curve Concatenation and Reversal -/

section CurveOperations

variable {M : Type*}

/-- Concatenation of `γ₁` on `[a₁, b₁]` and `γ₂` on `[a₂, b₂]`, parametrized on
`[0, (b₁ - a₁) + (b₂ - a₂)]`. -/
def curveConcat (γ₁ : ℝ → M) (a₁ b₁ : ℝ) (γ₂ : ℝ → M) (a₂ : ℝ) (t : ℝ) : M :=
  if t ≤ b₁ - a₁ then γ₁ (a₁ + t) else γ₂ (a₂ + (t - (b₁ - a₁)))

/-- Definitional formula for `curveConcat`. -/
theorem curveConcat_def (γ₁ : ℝ → M) (a₁ b₁ : ℝ) (γ₂ : ℝ → M) (a₂ : ℝ) (t : ℝ) :
    curveConcat γ₁ a₁ b₁ γ₂ a₂ t =
      if t ≤ b₁ - a₁ then γ₁ (a₁ + t) else γ₂ (a₂ + (t - (b₁ - a₁))) := by rfl

theorem curveConcat_of_le {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ t : ℝ} (ht : t ≤ b₁ - a₁) :
    curveConcat γ₁ a₁ b₁ γ₂ a₂ t = γ₁ (a₁ + t) := by
  rw [curveConcat_def, ite_eq_left_iff]
  exact fun h ↦ (h ht).elim

theorem curveConcat_of_gt {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ t : ℝ} (ht : b₁ - a₁ < t) :
    curveConcat γ₁ a₁ b₁ γ₂ a₂ t = γ₂ (a₂ + (t - (b₁ - a₁))) := by
  rw [curveConcat_def, ite_eq_right_iff]
  exact fun h ↦ (not_le_of_gt ht h).elim

theorem curveConcat_of_ge {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ t : ℝ}
    (hjoin : γ₁ b₁ = γ₂ a₂) (ht : b₁ - a₁ ≤ t) :
    curveConcat γ₁ a₁ b₁ γ₂ a₂ t = γ₂ (a₂ + (t - (b₁ - a₁))) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [curveConcat_of_le le_rfl]; simp [hjoin]
  · exact curveConcat_of_gt hlt

theorem curveConcat_zero {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ : ℝ} (h₁ : a₁ ≤ b₁) :
    curveConcat γ₁ a₁ b₁ γ₂ a₂ 0 = γ₁ a₁ := by
  rw [curveConcat_of_le (sub_nonneg.mpr h₁), add_zero]

theorem curveConcat_end {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ b₂ : ℝ} (h₂ : a₂ ≤ b₂)
    (hjoin : γ₁ b₁ = γ₂ a₂) :
    curveConcat γ₁ a₁ b₁ γ₂ a₂ ((b₁ - a₁) + (b₂ - a₂)) = γ₂ b₂ := by
  rw [curveConcat_of_ge hjoin (by linarith)]
  ring_nf

/-- Reversal of a curve `γ` on `[a, b]`, defined by `t ↦ γ (a + b - t)`. -/
def curveReverse (γ : ℝ → M) (a b t : ℝ) : M := γ (a + b - t)

/-- Definitional formula for `curveReverse`. -/
theorem curveReverse_def (γ : ℝ → M) (a b t : ℝ) :
    curveReverse γ a b t = γ (a + b - t) := by rfl

@[simp, grind =]
theorem curveReverse_apply (γ : ℝ → M) (a b t : ℝ) :
    curveReverse γ a b t = γ (a + b - t) := by rfl

theorem curveReverse_left (γ : ℝ → M) (a b : ℝ) : curveReverse γ a b a = γ b := by
  simp [curveReverse_apply]

theorem curveReverse_right (γ : ℝ → M) (a b : ℝ) : curveReverse γ a b b = γ a := by
  simp [curveReverse_apply]

end CurveOperations

/-! ### 2. Subdivision, Shift/Reflection Measure Helpers & Manifold Absolute Continuity -/

section AbsContCurves

/-- Lebesgue-number uniform subdivision of `[c, d]` subordinate to an open cover. -/
private theorem exists_uniform_subdivision_mem {c d : ℝ} (hcd : c ≤ d)
    {U : ℝ → Set ℝ} (hU : ∀ t ∈ Icc c d, IsOpen (U t) ∧ t ∈ U t) :
    ∃ (N : ℕ) (s : Fin (N + 1) → ℝ),
      s 0 = c ∧ s (Fin.last N) = d ∧ Monotone s ∧
      ∀ i : Fin N, ∃ t ∈ Icc c d, Icc (s i.castSucc) (s i.succ) ⊆ U t := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · exact ⟨0, fun _ ↦ c, rfl, rfl, fun _ _ _ ↦ le_rfl, fun i ↦ Fin.elim0 i⟩
  · have hcov : Icc c d ⊆ ⋃ t : Icc c d, U t.1 := fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, (hU x hx).2⟩
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
      (fun t : Icc c d ↦ (hU t.1 t.2).1) hcov
    obtain ⟨K, hK⟩ := exists_nat_gt ((d - c) / δ)
    let N : ℕ := K + 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hstep : (d - c) / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      have hK' : (d - c) / δ < (N : ℝ) := lt_trans hK (by exact_mod_cast Nat.lt_succ_self K)
      linarith [(div_lt_iff₀ hδ).mp hK']
    let s : Fin (N + 1) → ℝ := fun k ↦ c + (k : ℝ) / (N : ℝ) * (d - c)
    refine ⟨N, s, by simp [s], by simp [s, ne_of_gt hNpos], ?_, ?_⟩
    · intro i j hij
      dsimp only [s]
      have hdiv : (i : ℝ) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hij) hNpos.le
      nlinarith [sub_nonneg.mpr hcd]
    · intro i
      have hi_mem : s i.castSucc ∈ Icc c d := by
        dsimp only [s]
        simp only [Fin.val_castSucc]
        have hfrac0 : 0 ≤ (i.1 : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNpos.le
        have hfrac1 : (i.1 : ℝ) / (N : ℝ) ≤ 1 :=
          (div_le_one hNpos).mpr (by exact_mod_cast le_of_lt i.2)
        constructor <;> nlinarith [sub_nonneg.mpr hcd]
      obtain ⟨⟨t, ht⟩, hball⟩ := hleb (s i.castSucc) hi_mem
      refine ⟨t, ht, fun y hy ↦ hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      have hdiff : s i.succ - s i.castSucc = (d - c) / (N : ℝ) := by
        dsimp only [s]
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        field_simp [ne_of_gt hNpos]; ring
      linarith [hy.2]

/-- A finite monotone subdivision covers `[s 0, s (Fin.last N)]` by its consecutive subintervals. -/
theorem iUnion_subdivision_Icc {N : ℕ} {s : Fin (N + 1) → ℝ} (hs : Monotone s) (hN : 0 < N) :
    (⋃ i : Fin N, Icc (s i.castSucc) (s i.succ)) = Icc (s 0) (s (Fin.last N)) := by
  ext x
  simp only [mem_iUnion, mem_Icc]
  refine ⟨fun ⟨i, h1, h2⟩ ↦ ⟨le_trans (hs (Fin.zero_le _)) h1, le_trans h2 (hs (Fin.le_last _))⟩,
    fun h ↦ ?_⟩
  rcases h with ⟨h0, hlast⟩
  induction N with
  | zero => exact (Nat.lt_irrefl 0 hN).elim
  | succ M ih =>
    by_cases hM : M = 0
    · subst hM; exact ⟨⟨0, Nat.zero_lt_one⟩, h0, hlast⟩
    · by_cases hx : x ≤ s (Fin.castSucc (Fin.last M))
      · have h0' : s (Fin.castSucc (0 : Fin (M + 1))) ≤ x := by
          simpa only [Fin.castSucc_zero] using h0
        obtain ⟨i, hi1, hi2⟩ := ih (s := fun k : Fin (M + 1) ↦ s k.castSucc)
          (fun a b hab ↦ hs (Fin.castSucc_le_castSucc_iff.mpr hab))
          (Nat.pos_of_ne_zero hM) h0' hx
        exact ⟨i.castSucc, hi1, hi2⟩
      · exact ⟨Fin.last M, le_of_not_ge hx, hlast⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Shared chart-subdivision lemma: any continuous curve on `[a, b]` admits a uniform subdivision
whose pieces each map into a chart source `e.source` with `e ∈ atlas H M`. -/
theorem exists_chart_subdivision (I : ModelWithCorners ℝ E H) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) :
    ∃ (N : ℕ) (s : Fin (N + 1) → ℝ),
      s 0 = a ∧ s (Fin.last N) = b ∧ Monotone s ∧
      ∀ i : Fin N, ∃ e ∈ atlas H M,
        Icc (s i.castSucc) (s i.succ) ⊆ Icc a b ∧
        MapsTo γ (Icc (s i.castSucc) (s i.succ)) e.source := by
  have _ := I
  have hopen_pre : ∀ t ∈ Icc a b,
      ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ MapsTo γ (Icc a b ∩ U) (chartAt H (γ t)).source := by
    intro t ht
    have hnhds : γ ⁻¹' (chartAt H (γ t)).source ∈ 𝓝[Icc a b] t :=
      hcont t ht ((chartAt H (γ t)).open_source.mem_nhds (mem_chart_source H (γ t)))
    rw [mem_nhdsWithin] at hnhds
    obtain ⟨U, hUopen, htU, hUsub⟩ := hnhds
    exact ⟨U, hUopen, htU, fun y ⟨hy1, hy2⟩ ↦ hUsub ⟨hy2, hy1⟩⟩
  choose U hUopen htU hUmaps using hopen_pre
  let V : ℝ → Set ℝ := fun t ↦ if ht : t ∈ Icc a b then U t ht else Set.univ
  have hV : ∀ t ∈ Icc a b, IsOpen (V t) ∧ t ∈ V t := fun t ht ↦ by
    simp only [V, ht, dite_true]; exact ⟨hUopen t ht, htU t ht⟩
  obtain ⟨N, s, hs0, hslast, hsmono, hcov⟩ := exists_uniform_subdivision_mem hab hV
  refine ⟨N, s, hs0, hslast, hsmono, fun i ↦ ?_⟩
  obtain ⟨t, ht, hsi_sub⟩ := hcov i
  have hsi_ab : Icc (s i.castSucc) (s i.succ) ⊆ Icc a b := fun y hy ↦
    ⟨le_trans (hs0 ▸ hsmono (Fin.zero_le _)) hy.1,
      le_trans hy.2 (hslast ▸ hsmono (Fin.le_last _))⟩
  refine ⟨chartAt H (γ t), chart_mem_atlas H (γ t), hsi_ab, fun y hy ↦ ?_⟩
  have hyU : y ∈ U t ht := by simpa only [V, ht, dite_true] using hsi_sub hy
  exact hUmaps t ht ⟨hsi_ab hy, hyU⟩

/-- Restricting an absolutely continuous manifold curve to a compact subinterval preserves
absolute continuity. -/
theorem IsAbsContCurveOn.mono {γ : ℝ → M} {a b c d : ℝ}
    (hγ : IsAbsContCurveOn I γ a b) (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    IsAbsContCurveOn I γ c d where
  le := hcd
  continuousOn := hγ.continuousOn.mono hsub
  chart_absCont := fun e he c' d' hc'd' hsub' hmaps ↦
    hγ.chart_absCont e he c' d' hc'd' (hsub'.trans hsub) hmaps

/-- Every constant curve on `[a, b]` (`a ≤ b`) is absolutely continuous on `M`. -/
theorem isAbsContCurveOn_const (p : M) {a b : ℝ} (hab : a ≤ b) :
    IsAbsContCurveOn I (fun _ ↦ p) a b where
  le := hab
  continuousOn := continuousOn_const
  chart_absCont := fun e _ _c _d _ _ _ ↦
    (contDiffOn_const (c := (e.extend I) p)).absolutelyContinuousOnInterval

/-- A curve on `[a, b]` that is continuous and locally absolutely continuous in smooth charts is
globally `IsAbsContCurveOn I γ a b`. -/
theorem isAbsContCurveOn_of_locally_chart_absCont [I.Boundaryless] [IsManifold I ∞ M]
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b))
    (hloc : ∀ t ∈ Icc a b, ∃ e ∈ atlas H M, ∃ δ > 0,
      MapsTo γ (Icc a b ∩ Icc (t - δ) (t + δ)) e.source ∧
      AbsolutelyContinuousOnInterval ((e.extend I) ∘ γ) (max a (t - δ)) (min b (t + δ))) :
    IsAbsContCurveOn I γ a b where
  le := hab
  continuousOn := hcont
  chart_absCont := by
    intro e' he' c d hcd hsub hmaps'
    choose e_of he_of δ_of hδ_of hmaps_of hac_of using hloc
    let U : ℝ → Set ℝ := fun t ↦ if ht : t ∈ Icc a b then Ioo (t - δ_of t ht) (t + δ_of t ht)
      else Set.univ
    have hU : ∀ t ∈ Icc c d, IsOpen (U t) ∧ t ∈ U t := fun t ht ↦ by
      have htab : t ∈ Icc a b := hsub ht
      simp only [U, htab, dite_true]
      exact ⟨isOpen_Ioo, ⟨by linarith [hδ_of t htab], by linarith [hδ_of t htab]⟩⟩
    obtain ⟨N, s, hs0, hslast, hsmono, hsub_cov⟩ := exists_uniform_subdivision_mem hcd hU
    rw [← hs0, ← hslast]
    refine AbsolutelyContinuousOnInterval.of_subdivision (s := s) fun i ↦ ?_
    obtain ⟨t, htcd, hsi_sub⟩ := hsub_cov i
    have htab : t ∈ Icc a b := hsub htcd
    have hsi_le : s i.castSucc ≤ s i.succ := hsmono (Fin.castSucc_le_succ i)
    have hsi_cd : Icc (s i.castSucc) (s i.succ) ⊆ Icc c d := fun y hy ↦
      ⟨le_trans (hs0 ▸ hsmono (Fin.zero_le _)) hy.1,
        le_trans hy.2 (hslast ▸ hsmono (Fin.le_last _))⟩
    have hsi_loc : Icc (s i.castSucc) (s i.succ) ⊆ Icc (max a (t - δ_of t htab))
        (min b (t + δ_of t htab)) := fun y hy ↦ by
      have hyab := hsub (hsi_cd hy)
      have hyU : y ∈ Ioo (t - δ_of t htab) (t + δ_of t htab) := by
        simpa only [U, htab, dite_true] using hsi_sub hy
      exact ⟨max_le hyab.1 hyU.1.le, le_min hyab.2 hyU.2.le⟩
    have hmax_le : max a (t - δ_of t htab) ≤ min b (t + δ_of t htab) :=
      le_trans (max_le htab.1 (by linarith [hδ_of t htab]))
        (le_min htab.2 (by linarith [hδ_of t htab]))
    let e₀ := e_of t htab
    have he₀ : e₀ ∈ atlas H M := he_of t htab
    have hac_i : AbsolutelyContinuousOnInterval ((e₀.extend I) ∘ γ) (s i.castSucc) (s i.succ) := by
      refine (hac_of t htab).mono ?_
      rw [uIcc_of_le hsi_le, uIcc_of_le hmax_le]
      exact hsi_loc
    have h1 : ContMDiffOn 𝓘(ℝ, E) I ∞ (e₀.extend I).symm (e₀.extend I).target := by
      rw [e₀.extend_target, ← I.image_eq]
      exact contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas (n := ∞) he₀)
    have h2 : ContMDiffOn I 𝓘(ℝ, E) ∞ (e'.extend I) (e'.extend I).source := by
      rw [e'.extend_source]
      exact e'.contMDiffOn_extend (IsManifold.subset_maximalAtlas (n := ∞) he')
    have hopen_targ : IsOpen (e₀.extend I).target := by
      rw [e₀.extend_target, I.range_eq_univ, inter_univ]
      exact e₀.open_target.preimage I.continuous_symm
    have hopen_dom :
        IsOpen ((e₀.extend I).target ∩ (e₀.extend I).symm ⁻¹' (e'.extend I).source) :=
      h1.continuousOn.isOpen_inter_preimage hopen_targ
        (by rw [e'.extend_source]; exact e'.open_source)
    have hcd_on : ContDiffOn ℝ 1 ((e'.extend I) ∘ (e₀.extend I).symm)
        ((e₀.extend I).target ∩ (e₀.extend I).symm ⁻¹' (e'.extend I).source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((h2.comp (h1.mono inter_subset_left) fun _ hz ↦ hz.2).of_le (by norm_num))
    have hcomp_ac : AbsolutelyContinuousOnInterval
        (((e'.extend I) ∘ (e₀.extend I).symm) ∘ ((e₀.extend I) ∘ γ)) (s i.castSucc) (s i.succ) := by
      refine hac_i.comp_of_contDiffAt fun x hx ↦ ?_
      rw [uIcc_of_le hsi_le] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hy_loc := hsi_loc hy
      have hy_src0 : γ y ∈ (e₀.extend I).source := by
        rw [e₀.extend_source]
        exact hmaps_of t htab ⟨hsub (hsi_cd hy),
          ⟨le_trans (le_max_right _ _) hy_loc.1, le_trans hy_loc.2 (min_le_right _ _)⟩⟩
      refine hcd_on.contDiffAt (hopen_dom.mem_nhds ⟨(e₀.extend I).map_source hy_src0, ?_⟩)
      dsimp only [Function.comp_def]
      rw [mem_preimage, (e₀.extend I).left_inv hy_src0, e'.extend_source]
      exact hmaps' (hsi_cd hy)
    refine hcomp_ac.congr fun y hy ↦ ?_
    rw [uIcc_of_le hsi_le] at hy
    have hy_loc := hsi_loc hy
    have hy_src0 : γ y ∈ (e₀.extend I).source := by
      rw [e₀.extend_source]
      exact hmaps_of t htab ⟨hsub (hsi_cd hy),
        ⟨le_trans (le_max_right _ _) hy_loc.1, le_trans hy_loc.2 (min_le_right _ _)⟩⟩
    change (e'.extend I) ((e₀.extend I).symm ((e₀.extend I) (γ y))) = (e'.extend I) (γ y)
    rw [(e₀.extend I).left_inv hy_src0]

/-- A curve mapped into a single chart source whose chart coordinate is absolutely continuous on
`[a, b]` is `IsAbsContCurveOn I γ a b`. -/
theorem isAbsContCurveOn_of_single_chart [I.Boundaryless] [IsManifold I ∞ M]
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M)
    (hmaps : MapsTo γ (Icc a b) e.source)
    (hac : AbsolutelyContinuousOnInterval ((e.extend I) ∘ γ) a b) :
    IsAbsContCurveOn I γ a b := by
  have hcont_ext : ContinuousOn ((e.extend I) ∘ γ) (Icc a b) := by
    rw [← uIcc_of_le hab]; exact hac.continuousOn
  have hcont_symm : ContinuousOn (e.extend I).symm (e.extend I).target := by
    rw [e.extend_target, ← I.image_eq]
    exact (contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas (n := ∞) he)).continuousOn
  have hcont_γ : ContinuousOn γ (Icc a b) := by
    have hcomp : ContinuousOn ((e.extend I).symm ∘ ((e.extend I) ∘ γ)) (Icc a b) :=
      hcont_symm.comp hcont_ext fun t ht ↦
        (e.extend I).map_source (by rw [e.extend_source]; exact hmaps ht)
    exact hcomp.congr fun t ht ↦
      ((e.extend I).left_inv (by rw [e.extend_source]; exact hmaps ht)).symm
  refine isAbsContCurveOn_of_locally_chart_absCont hab hcont_γ fun t ht ↦ ?_
  refine ⟨e, he, 1, zero_lt_one, hmaps.mono_left inter_subset_left, hac.mono ?_⟩
  rw [uIcc_of_le hab]
  exact uIcc_subset_Icc ⟨le_max_left _ _, max_le hab (by linarith [ht.2])⟩
    ⟨le_min hab (by linarith [ht.1]), min_le_left _ _⟩

/-- A curve in a single chart whose coordinate is continuous on `[a, b]` and has an
`IntervalIntegrable` derivative on `(a, b)` is `IsAbsContCurveOn I γ a b`. -/
theorem isAbsContCurveOn_of_chart_hasDerivAt [I.Boundaryless] [IsManifold I ∞ M]
    {γ : ℝ → M} {v : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M)
    (hmaps : MapsTo γ (Icc a b) e.source)
    (hcont : ContinuousOn ((e.extend I) ∘ γ) (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt ((e.extend I) ∘ γ) (v t) t)
    (hint : IntervalIntegrable v volume a b) :
    IsAbsContCurveOn I γ a b := by
  refine isAbsContCurveOn_of_single_chart hab he hmaps ?_
  have hcont' : ContinuousOn ((e.extend I) ∘ γ) (uIcc a b) := by rwa [uIcc_of_le hab]
  refine hcont'.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (s := (∅ : Set ℝ)) countable_empty ?_ hint
  intro t ht
  rw [Set.sdiff_empty, min_eq_left hab, max_eq_right hab] at ht
  exact hderiv t ht

/-- Every `C¹` curve on `[a, b]` (`a ≤ b`) is `IsAbsContCurveOn I γ a b`. -/
theorem isAbsContCurveOn_of_contMDiffOn [IsManifold I ∞ M]
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    IsAbsContCurveOn I γ a b where
  le := hab
  continuousOn := hγ.continuousOn
  chart_absCont := fun e he c d hcd hsub hmaps ↦ by
    have he_cd : ContMDiffOn I 𝓘(ℝ, E) 1 (e.extend I) (e.extend I).source := by
      rw [e.extend_source]
      exact (e.contMDiffOn_extend (IsManifold.subset_maximalAtlas (n := ∞) he)).of_le (by norm_num)
    have hcomp := contMDiffOn_iff_contDiffOn.mp
      (he_cd.comp (hγ.mono hsub) fun t ht ↦ by rw [e.extend_source]; exact hmaps ht)
    rw [← uIcc_of_le hcd] at hcomp
    exact hcomp.absolutelyContinuousOnInterval

/-- Finite-dimensional vector-valued absolutely continuous curves are differentiable a.e. on
`uIcc a b`. -/
private theorem absolutelyContinuousOnInterval_ae_differentiableAt [FiniteDimensional ℝ E]
    {φ : ℝ → E} {a b : ℝ} (hφ : AbsolutelyContinuousOnInterval φ a b) :
    ∀ᵐ t ∂volume.restrict (uIcc a b), DifferentiableAt ℝ φ t := by
  let bE := Module.finBasis ℝ E
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      ∀ᵐ t ∂volume.restrict (uIcc a b), DifferentiableAt ℝ (fun s ↦ bE.repr (φ s) i) t := by
    intro i
    let f : E →L[ℝ] ℝ := ((LinearMap.proj i).comp bE.equivFun.toLinearMap).toContinuousLinearMap
    have hac_i : AbsolutelyContinuousOnInterval (f ∘ φ) a b :=
      f.lipschitzWith.comp_absolutelyContinuousOnInterval hφ
    rw [ae_restrict_iff' measurableSet_uIcc]
    exact hac_i.ae_differentiableAt
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with t ht
  have hback := (bE.equivFun.symm.toContinuousLinearEquiv.differentiableAt).comp t
    (differentiableAt_pi.mpr ht)
  convert hback using 1
  ext s; simp

/-- An absolutely continuous curve on a finite-dimensional smooth boundaryless manifold is
manifold-differentiable almost everywhere on `[a, b]`. -/
theorem IsAbsContCurveOn.ae_mdifferentiableAt [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] {γ : ℝ → M} {a b : ℝ} (hγ : IsAbsContCurveOn I γ a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
  rcases eq_or_lt_of_le hγ.le with rfl | hlt
  · rw [Measure.restrict_eq_zero.mpr (by simp : volume (Icc a a) = 0)]
    simp
  · obtain ⟨N, s, hs0, hslast, hsmono, hcov⟩ := exists_chart_subdivision I hγ.le hγ.continuousOn
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      subst hN0; linarith [hs0.symm.trans hslast]
    have hunion : Icc a b = ⋃ i : Fin N, Icc (s i.castSucc) (s i.succ) := by
      rw [← hs0, ← hslast]; exact (iUnion_subdivision_Icc hsmono hNpos).symm
    rw [hunion, ae_restrict_iUnion_iff]
    intro i
    obtain ⟨e, he, hsi_ab, hmaps⟩ := hcov i
    have hsi_le : s i.castSucc ≤ s i.succ := hsmono (Fin.castSucc_le_succ i)
    have hdiff := absolutelyContinuousOnInterval_ae_differentiableAt
      (hγ.chart_absCont e he (s i.castSucc) (s i.succ) hsi_le hsi_ab hmaps)
    rw [uIcc_of_le hsi_le] at hdiff
    have hioo_ae : ∀ᵐ y ∂volume.restrict (Icc (s i.castSucc) (s i.succ)),
        y ∈ Ioo (s i.castSucc) (s i.succ) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    have hcd : ContMDiffOn 𝓘(ℝ, E) I ∞ (e.extend I).symm (e.extend I).target := by
      rw [e.extend_target, ← I.image_eq]
      exact contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas (n := ∞) he)
    have hopen : IsOpen (e.extend I).target := by
      rw [e.extend_target, I.range_eq_univ, inter_univ]
      exact e.open_target.preimage I.continuous_symm
    filter_upwards [hdiff, hioo_ae] with y hy_diff hy_ioo
    have hy_src : γ y ∈ (e.extend I).source := by
      rw [e.extend_source]; exact hmaps (Ioo_subset_Icc_self hy_ioo)
    have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, E) I (e.extend I).symm ((e.extend I) (γ y)) :=
      (hcd.mdifferentiableOn (by norm_num)).mdifferentiableAt
        (hopen.mem_nhds ((e.extend I).map_source hy_src))
    have heq : (e.extend I).symm ∘ ((e.extend I) ∘ γ) =ᶠ[𝓝 y] γ := by
      filter_upwards [isOpen_Ioo.mem_nhds hy_ioo] with z hz
      exact (e.extend I).left_inv (by rw [e.extend_source]; exact hmaps (Ioo_subset_Icc_self hz))
    exact (hsymm_mdiff.comp y hy_diff.mdifferentiableAt).congr_of_eventuallyEq heq.symm

/-- Concatenation of two absolutely continuous manifold curves meeting at their common endpoint is
absolutely continuous. -/
theorem IsAbsContCurveOn.concat {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsAbsContCurveOn I γ₁ a₁ b₁) (h₂ : IsAbsContCurveOn I γ₂ a₂ b₂)
    (hjoin : γ₁ b₁ = γ₂ a₂) :
    IsAbsContCurveOn I (curveConcat γ₁ a₁ b₁ γ₂ a₂) 0 ((b₁ - a₁) + (b₂ - a₂)) := by
  let L₁ := b₁ - a₁
  let L₂ := b₂ - a₂
  have hL₁ : 0 ≤ L₁ := sub_nonneg.mpr h₁.le
  have hL₂ : 0 ≤ L₂ := sub_nonneg.mpr h₂.le
  refine ⟨by linarith, ?_, ?_⟩
  · have hleft : ContinuousOn (curveConcat γ₁ a₁ b₁ γ₂ a₂) (Icc 0 L₁) :=
      (h₁.continuousOn.comp (by fun_prop : ContinuousOn (fun t ↦ a₁ + t) (Icc 0 L₁))
        fun t ht ↦ by
          dsimp only [L₁] at ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
        fun t ht ↦ curveConcat_of_le (γ₁ := γ₁) (γ₂ := γ₂) (a₁ := a₁) (a₂ := a₂) ht.2
    have hright : ContinuousOn (curveConcat γ₁ a₁ b₁ γ₂ a₂) (Icc L₁ (L₁ + L₂)) :=
      (h₂.continuousOn.comp
        (by fun_prop : ContinuousOn (fun t ↦ a₂ + (t - L₁)) (Icc L₁ (L₁ + L₂)))
        fun t ht ↦ by
          dsimp only [L₁, L₂] at ht ⊢
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
        fun t ht ↦ curveConcat_of_ge hjoin ht.1
    rw [← Icc_union_Icc_eq_Icc hL₁ (by linarith)]
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  · intro e he c d hcd hsub hmaps
    have hpiece_left : ∀ c' d', c' ≤ d' → Icc c' d' ⊆ Icc c d → d' ≤ L₁ →
        AbsolutelyContinuousOnInterval ((e.extend I) ∘ curveConcat γ₁ a₁ b₁ γ₂ a₂) c' d' := by
      intro c' d' hc'd' hsub' hd'
      have hmap1 : MapsTo γ₁ (Icc (a₁ + c') (a₁ + d')) e.source := fun s hs ↦ by
        have ht : s - a₁ ∈ Icc c' d' := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hEq : curveConcat γ₁ a₁ b₁ γ₂ a₂ (s - a₁) = γ₁ s := by
          rw [curveConcat_of_le (le_trans ht.2 hd')]; ring_nf
        exact hEq ▸ hmaps (hsub' ht)
      have hsub1 : Icc (a₁ + c') (a₁ + d') ⊆ Icc a₁ b₁ := fun s hs ↦
        ⟨by linarith [hs.1, (hsub (hsub' ⟨le_rfl, hc'd'⟩)).1], by
          dsimp only [L₁] at hd'; linarith [hs.2]⟩
      have haff := (h₁.chart_absCont e he (a₁ + c') (a₁ + d') (by linarith) hsub1 hmap1).comp_affine
        1 a₁ (a := c') (b := d') (by
          rw [uIcc_of_le hc'd', uIcc_of_le (by linarith : a₁ + c' ≤ a₁ + d')]
          intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      refine haff.congr fun t ht ↦ ?_
      rw [uIcc_of_le hc'd'] at ht
      change (e.extend I) (γ₁ (1 * t + a₁)) = (e.extend I) (curveConcat γ₁ a₁ b₁ γ₂ a₂ t)
      rw [curveConcat_of_le (le_trans ht.2 hd'), one_mul, add_comm]
    have hpiece_right : ∀ c' d', c' ≤ d' → Icc c' d' ⊆ Icc c d → L₁ ≤ c' →
        AbsolutelyContinuousOnInterval ((e.extend I) ∘ curveConcat γ₁ a₁ b₁ γ₂ a₂) c' d' := by
      intro c' d' hc'd' hsub' hc'
      have hmap2 : MapsTo γ₂ (Icc (a₂ + (c' - L₁)) (a₂ + (d' - L₁))) e.source := fun s hs ↦ by
        have ht : s - a₂ + L₁ ∈ Icc c' d' := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hEq : curveConcat γ₁ a₁ b₁ γ₂ a₂ (s - a₂ + L₁) = γ₂ s := by
          rw [curveConcat_of_ge hjoin (le_trans hc' ht.1)]
          congr 1; dsimp only [L₁]; ring
        exact hEq ▸ hmaps (hsub' ht)
      have hsub2 : Icc (a₂ + (c' - L₁)) (a₂ + (d' - L₁)) ⊆ Icc a₂ b₂ := fun s hs ↦
        ⟨by linarith [hs.1], by
          dsimp only [L₁, L₂] at hs
          have hd_le : d' ≤ L₁ + L₂ := (hsub (hsub' ⟨hc'd', le_rfl⟩)).2
          dsimp only [L₁, L₂] at hd_le
          linarith [hs.2]⟩
      have haff := (h₂.chart_absCont e he (a₂ + (c' - L₁)) (a₂ + (d' - L₁))
        (by linarith) hsub2 hmap2).comp_affine 1 (a₂ - L₁) (a := c') (b := d') (by
          rw [uIcc_of_le hc'd', uIcc_of_le (by linarith : a₂ + (c' - L₁) ≤ a₂ + (d' - L₁))]
          intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      refine haff.congr fun t ht ↦ ?_
      rw [uIcc_of_le hc'd'] at ht
      change (e.extend I) (γ₂ (1 * t + (a₂ - L₁))) = (e.extend I) (curveConcat γ₁ a₁ b₁ γ₂ a₂ t)
      rw [curveConcat_of_ge hjoin (le_trans hc' ht.1)]
      congr 2; dsimp only [L₁]; ring
    by_cases hdL : d ≤ L₁
    · exact hpiece_left c d hcd Subset.rfl hdL
    · by_cases hcL : L₁ ≤ c
      · exact hpiece_right c d hcd Subset.rfl hcL
      · push Not at hdL hcL
        exact (hpiece_left c L₁ hcL.le (Icc_subset_Icc_right hdL.le) le_rfl).trans
          (hpiece_right L₁ d hdL.le (Icc_subset_Icc_left hcL.le) le_rfl)

/-- Reversal of an absolutely continuous curve on `[a, b]` is absolutely continuous on `[a, b]`. -/
theorem IsAbsContCurveOn.reverse {γ : ℝ → M} {a b : ℝ} (hγ : IsAbsContCurveOn I γ a b) :
    IsAbsContCurveOn I (curveReverse γ a b) a b where
  le := hγ.le
  continuousOn := hγ.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  chart_absCont := fun e he c d hcd hsub hmaps ↦ by
    have hsub' : Icc (a + b - d) (a + b - c) ⊆ Icc a b := fun s hs ↦
      ⟨by linarith [hs.1, (hsub ⟨hcd, le_rfl⟩).2], by linarith [hs.2, (hsub ⟨le_rfl, hcd⟩).1]⟩
    have hmap' : MapsTo γ (Icc (a + b - d) (a + b - c)) e.source := fun s hs ↦ by
      have ht : a + b - s ∈ Icc c d := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hEq : curveReverse γ a b (a + b - s) = γ s := by rw [curveReverse_apply]; ring_nf
      exact hEq ▸ hmaps ht
    have haff :=
      (hγ.chart_absCont e he (a + b - d) (a + b - c) (by linarith) hsub' hmap').comp_affine
        (-1) (a + b) (a := c) (b := d) (by
          rw [uIcc_of_le hcd, uIcc_of_le (by linarith : a + b - d ≤ a + b - c)]
          intro t ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    refine haff.congr fun t _ ↦ ?_
    change (e.extend I) (γ ((-1) * t + (a + b))) = (e.extend I) (curveReverse γ a b t)
    rw [curveReverse_apply]; congr 2; ring

/-- Translation of an a.e. property on `Icc a₁ b₁` to `Ioo 0 (b₁ - a₁)`. -/
theorem ae_shift_left {P : ℝ → Prop} {a₁ b₁ : ℝ}
    (h : ∀ᵐ s ∂volume.restrict (Icc a₁ b₁), P s) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (b₁ - a₁)), P (a₁ + t) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ a₁ + t) volume volume := measurePreserving_add_left _ a₁
  have hae_icc : ∀ᵐ t ∂volume.restrict (Icc 0 (b₁ - a₁)), P (a₁ + t) := by
    rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
    filter_upwards [hmp.quasiMeasurePreserving.ae h] with t ht hmem
    exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae_icc

/-- Translation of an a.e. property on `Icc a₂ b₂` to `Ioo L₁ (L₁ + (b₂ - a₂))`. -/
theorem ae_shift_right {P : ℝ → Prop} {L₁ a₂ b₂ : ℝ}
    (h : ∀ᵐ s ∂volume.restrict (Icc a₂ b₂), P s) :
    ∀ᵐ t ∂volume.restrict (Ioo L₁ (L₁ + (b₂ - a₂))), P (a₂ + (t - L₁)) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ (a₂ - L₁) + t) volume volume :=
    measurePreserving_add_left _ (a₂ - L₁)
  have hae_icc : ∀ᵐ t ∂volume.restrict (Icc L₁ (L₁ + (b₂ - a₂))), P (a₂ + (t - L₁)) := by
    rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
    filter_upwards [hmp.quasiMeasurePreserving.ae h] with t ht hmem
    have := ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    convert this using 1; ring
  exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae_icc

/-- Reflection `t ↦ c - t` preserves Lebesgue measure on `ℝ`. -/
theorem volume_measurePreserving_sub_left (c : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ c - t) volume volume := by
  have hneg : MeasurePreserving (fun t : ℝ ↦ -t) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure ℝ))
      (f := -(LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (by simp)
    rw [show (fun t : ℝ ↦ -t) = ⇑(-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)) from rfl]
    simpa using hmap
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure ℝ) c).comp hneg

/-- Reflection of an a.e. property on `Icc a b`. -/
theorem ae_reflect_Icc {P : ℝ → Prop} {a b : ℝ}
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), P s) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P (a + b - t) := by
  have hmp := volume_measurePreserving_sub_left (a + b)
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with t ht hmem
  exact ht ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Shared differentiability + velocity identity on the left branch of `curveConcat`. -/
theorem curveConcat_mdiff_velocity_left (I : ModelWithCorners ℝ E H) {γ₁ γ₂ : ℝ → M}
    {a₁ b₁ a₂ t : ℝ} (ht : t < b₁ - a₁) (h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I γ₁ (a₁ + t)) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (curveConcat γ₁ a₁ b₁ γ₂ a₂) t ∧
      curveVelocity I (curveConcat γ₁ a₁ b₁ γ₂ a₂) t = curveVelocity I γ₁ (a₁ + t) := by
  have heq : curveConcat γ₁ a₁ b₁ γ₂ a₂ =ᶠ[𝓝 t] (γ₁ ∘ fun τ : ℝ ↦ a₁ + τ) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with τ hτ
    exact curveConcat_of_le hτ.le
  have hd : HasDerivAt (fun τ : ℝ ↦ a₁ + τ) 1 t := (hasDerivAt_id t).const_add a₁
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (γ₁ ∘ fun τ : ℝ ↦ a₁ + τ) t :=
    h1.comp t hd.differentiableAt.mdifferentiableAt
  have hvc : curveVelocity I (γ₁ ∘ fun τ : ℝ ↦ a₁ + τ) t = curveVelocity I γ₁ (a₁ + t) := by
    simpa using curveVelocity_comp hd h1
  refine ⟨hmd.congr_of_eventuallyEq heq, ?_⟩
  exact heq.curveVelocity_eq.trans hvc

/-- Shared differentiability + velocity identity on the right branch of `curveConcat`. -/
theorem curveConcat_mdiff_velocity_right (I : ModelWithCorners ℝ E H) {γ₁ γ₂ : ℝ → M}
    {a₁ b₁ a₂ t : ℝ} (ht : b₁ - a₁ < t)
    (h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I γ₂ (a₂ + (t - (b₁ - a₁)))) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (curveConcat γ₁ a₁ b₁ γ₂ a₂) t ∧
      curveVelocity I (curveConcat γ₁ a₁ b₁ γ₂ a₂) t =
        curveVelocity I γ₂ (a₂ + (t - (b₁ - a₁))) := by
  have heq : curveConcat γ₁ a₁ b₁ γ₂ a₂ =ᶠ[𝓝 t] (γ₂ ∘ fun τ : ℝ ↦ a₂ + (τ - (b₁ - a₁))) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
    exact curveConcat_of_gt hτ
  have hd : HasDerivAt (fun τ : ℝ ↦ a₂ + (τ - (b₁ - a₁))) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const (b₁ - a₁)).const_add a₂
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (γ₂ ∘ fun τ : ℝ ↦ a₂ + (τ - (b₁ - a₁))) t :=
    h2.comp t hd.differentiableAt.mdifferentiableAt
  have hvc : curveVelocity I (γ₂ ∘ fun τ : ℝ ↦ a₂ + (τ - (b₁ - a₁))) t =
      curveVelocity I γ₂ (a₂ + (t - (b₁ - a₁))) := by
    simpa using curveVelocity_comp hd h2
  refine ⟨hmd.congr_of_eventuallyEq heq, ?_⟩
  exact heq.curveVelocity_eq.trans hvc

/-- Shared differentiability + velocity identity for `curveReverse`. -/
theorem curveReverse_mdiff_velocity (I : ModelWithCorners ℝ E H) {γ : ℝ → M} {a b t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (a + b - t)) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (curveReverse γ a b) t ∧
      curveVelocity I (curveReverse γ a b) t = -curveVelocity I γ (a + b - t) := by
  have hd : HasDerivAt (fun τ : ℝ ↦ a + b - τ) (-1) t := (hasDerivAt_id t).const_sub (a + b)
  have hfun : curveReverse γ a b = γ ∘ fun τ : ℝ ↦ a + b - τ := rfl
  refine ⟨hγ.comp t hd.differentiableAt.mdifferentiableAt, ?_⟩
  rw [hfun]
  simpa using curveVelocity_comp hd hγ

end AbsContCurves

/-! ### 3. AC Fundamental Theorem of Calculus on Open Subsets of `M` -/

section ManifoldFTC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Composition of a `C¹` function on an open set `W ⊆ M` with an absolutely continuous curve
staying inside `W` is `AbsolutelyContinuousOnInterval` on `[a, b]`. -/
theorem IsAbsContCurveOn.absolutelyContinuousOnInterval_comp [I.Boundaryless] [IsManifold I ∞ M]
    {γ : ℝ → M} {a b : ℝ} (hγ : IsAbsContCurveOn I γ a b)
    {W : Set M} (hW : IsOpen W) (hmaps : MapsTo γ (Icc a b) W)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f W) :
    AbsolutelyContinuousOnInterval (f ∘ γ) a b := by
  obtain ⟨N, s, hs0, hslast, hsmono, hcov⟩ := exists_chart_subdivision I hγ.le hγ.continuousOn
  rw [← hs0, ← hslast]
  refine AbsolutelyContinuousOnInterval.of_subdivision (s := s) fun i ↦ ?_
  obtain ⟨e, he, hsi_ab, hmaps_e⟩ := hcov i
  have hsi_le : s i.castSucc ≤ s i.succ := hsmono (Fin.castSucc_le_succ i)
  have hac_e := hγ.chart_absCont e he (s i.castSucc) (s i.succ) hsi_le hsi_ab hmaps_e
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I 1 (e.extend I).symm (e.extend I).target := by
    rw [e.extend_target, ← I.image_eq]
    exact (contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas (n := ∞) he)).of_le (by norm_num)
  have hopen_targ : IsOpen (e.extend I).target := by
    rw [e.extend_target, I.range_eq_univ, inter_univ]
    exact e.open_target.preimage I.continuous_symm
  have hopen_dom : IsOpen ((e.extend I).target ∩ (e.extend I).symm ⁻¹' W) :=
    hsymm.continuousOn.isOpen_inter_preimage hopen_targ hW
  have hcd : ContDiffOn ℝ 1 (f ∘ (e.extend I).symm)
      ((e.extend I).target ∩ (e.extend I).symm ⁻¹' W) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp (hsymm.mono inter_subset_left) fun _ hz ↦ hz.2)
  have hcomp_ac : AbsolutelyContinuousOnInterval ((f ∘ (e.extend I).symm) ∘ ((e.extend I) ∘ γ))
      (s i.castSucc) (s i.succ) := by
    refine hac_e.comp_of_contDiffAt fun x hx ↦ ?_
    rw [uIcc_of_le hsi_le] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy_src : γ y ∈ (e.extend I).source := by rw [e.extend_source]; exact hmaps_e hy
    refine hcd.contDiffAt (hopen_dom.mem_nhds ⟨(e.extend I).map_source hy_src, ?_⟩)
    dsimp only [Function.comp_def]
    rw [mem_preimage, (e.extend I).left_inv hy_src]
    exact hmaps (hsi_ab hy)
  refine hcomp_ac.congr fun y hy ↦ ?_
  rw [uIcc_of_le hsi_le] at hy
  change f ((e.extend I).symm ((e.extend I) (γ y))) = f (γ y)
  rw [(e.extend I).left_inv (by rw [e.extend_source]; exact hmaps_e hy)]

/-- Fundamental Theorem of Calculus along an absolutely continuous manifold curve:
`t ↦ mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t)` is interval-integrable on `[a, b]` and
integrates to `f (γ b) - f (γ a)`. -/
theorem IsAbsContCurveOn.intervalIntegrable_and_integral_mfderiv_eq_sub
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    {γ : ℝ → M} {a b : ℝ} (hγ : IsAbsContCurveOn I γ a b)
    {W : Set M} (hW : IsOpen W) (hmaps : MapsTo γ (Icc a b) W)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f W) :
    IntervalIntegrable (fun t ↦ mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t)) volume a b ∧
      ∫ t in a..b, mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t) = f (γ b) - f (γ a) := by
  have hac := hγ.absolutelyContinuousOnInterval_comp hW hmaps hf
  have hV : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (f ∘ γ) (mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t)) t := by
    have hdiff := hγ.ae_mdifferentiableAt
    rw [ae_restrict_iff' measurableSet_Icc] at hdiff
    filter_upwards [hdiff] with t ht hmem
    rw [uIoc_of_le hγ.le] at hmem
    have hmem_icc : t ∈ Icc a b := Ioc_subset_Icc_self hmem
    have hf_md : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t) :=
      (hf.mdifferentiableOn (by norm_num)).mdifferentiableAt (hW.mem_nhds (hmaps hmem_icc))
    exact hasDerivAt_comp_curve hf_md (hasMFDerivAt_curveVelocity (ht hmem_icc))
  exact ⟨hac.intervalIntegrable_of_ae_hasDerivAt hV, hac.integral_eq_sub_of_ae_hasDerivAt hV⟩

/-- Interval integrability of `t ↦ mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t)` along an
absolutely continuous curve `γ`. -/
theorem IsAbsContCurveOn.intervalIntegrable_mfderiv
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    {γ : ℝ → M} {a b : ℝ} (hγ : IsAbsContCurveOn I γ a b)
    {W : Set M} (hW : IsOpen W) (hmaps : MapsTo γ (Icc a b) W)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f W) :
    IntervalIntegrable (fun t ↦ mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t)) volume a b :=
  (hγ.intervalIntegrable_and_integral_mfderiv_eq_sub hW hmaps hf).1

/-- Fundamental Theorem of Calculus along an absolutely continuous curve `γ` on `[a, b]`:
`∫ t in a..b, mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t) = f (γ b) - f (γ a)`. -/
theorem IsAbsContCurveOn.integral_mfderiv_eq_sub
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    {γ : ℝ → M} {a b : ℝ} (hγ : IsAbsContCurveOn I γ a b)
    {W : Set M} (hW : IsOpen W) (hmaps : MapsTo γ (Icc a b) W)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f W) :
    ∫ t in a..b, mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t) = f (γ b) - f (γ a) :=
  (hγ.intervalIntegrable_and_integral_mfderiv_eq_sub hW hmaps hf).2

end ManifoldFTC

end Papers.arxiv_2505_02790
