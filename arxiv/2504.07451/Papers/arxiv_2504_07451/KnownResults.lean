module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Westerhout, Xin Guo, Hien Duy Nguyen,
   "Continuity conditions weaker than lower semi-continuity", arXiv:2504.07451,
   https://arxiv.org/abs/2504.07451v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07451.GlobalImplications
public import Papers.arxiv_2504_07451.CounterexamplesPart1
public import Papers.arxiv_2504_07451.CounterexamplesPart2

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuity Conditions Weaker Than Lower Semi-Continuity: Known Results and Separations

This module formalizes all previously reported implications and counterexample separations from the
Appendix of Jacob Westerhout, Xin Guo, and Hien Duy Nguyen, *"Continuity conditions weaker than
lower semi-continuity"* (`arXiv:2504.07451v1`), together with non-implication summary theorems for
the main separating counterexamples.

Specifically, we formalize:
- **Additional separating counterexamples**:
  - `spikeZeroEx`: indicator of $\{0\}$ on $\mathbb{R}$, separating `WLC` (and `LQC`, `SLQC`) from
    `RGI` and `ISLSC`.
  - `isSDSC_cex2Fun` and `not_isLSCAAt_cex2Fun`: establishing `SDSC ⇏ LSCA` for `cex2Fun`.
  - `twlcNotQrgiEx`: function on $\mathbb{R}$ separating `TWLC` from `QRGI`.
  - `stwlcNotTwlcEx`: function on `CocountableReal` separating `STWLC` from `TWLC`.
  - `twlcNotLqcEx`: function on $\mathbb{R}$ separating `TWLC` from `LQC`.
- **Main counterexample summaries (`not_imp_of_cex1` through `not_imp_of_cex12`)**: explicit
  conjunctions recording the primary non-implications established by each of the main
  counterexamples.
- **Appendix catalog (`knownResult_01` through `knownResult_51`)**: all positive implications
  (including properness conditions where needed) and existential non-implications across general
  and first-countable topological spaces.

## Main declarations

- `spikeZeroEx`, `spikeZeroEx_def`, `spikeZeroEx_bounds`, `iInf_spikeZeroEx_eq_zero`,
  `isWLC_spikeZeroEx`, `not_isISLSCAt_spikeZeroEx`, `not_isISLSC_spikeZeroEx`,
  `not_isRGIAt_spikeZeroEx`, `not_isRGI_spikeZeroEx`.
- `isSDSC_cex2Fun`, `not_isLSCAAt_cex2Fun`, `not_isLSCA_cex2Fun`.
- `twlcNotQrgiEx`, `twlcNotQrgiEx_def`, `twlcNotQrgiEx_nonneg`, `iInf_twlcNotQrgiEx_eq_zero`,
  `isTWLC_twlcNotQrgiEx`, `not_isQRGIAt_twlcNotQrgiEx`, `not_isQRGI_twlcNotQrgiEx`.
- `stwlcNotTwlcEx`, `stwlcNotTwlcEx_def`, `isSTWLC_stwlcNotTwlcEx`,
  `not_isTWLCAt_stwlcNotTwlcEx`, `not_isTWLC_stwlcNotTwlcEx`.
- `twlcNotLqcEx`, `twlcNotLqcEx_def`, `twlcNotLqcEx_nonneg`, `iInf_twlcNotLqcEx_eq_zero`,
  `isTWLC_twlcNotLqcEx`, `not_isLQCAt_twlcNotLqcEx`, `not_isLQC_twlcNotLqcEx`.
- `not_imp_of_cex1`, `not_imp_of_cex2`, `not_imp_of_cex3`, `not_imp_of_cex4`,
  `not_imp_of_cex4_morgan`, `not_imp_of_cex5`, `not_imp_of_cex6`, `not_imp_of_cex7`,
  `not_imp_of_cex8`, `not_imp_of_cex9`, `not_imp_of_cex10`, `not_imp_of_cex11`, `not_imp_of_cex12`.
- `knownResult_01` through `knownResult_51` (with global counterparts `knownResult_08_global`,
  `knownResult_20_global`, `knownResult_39_global`, `knownResult_41_global`).

## Source correspondence

- Source file: `main.tex` (Appendix and counterexamples section).

## Formalization Notes

- For constant $+\infty$ functions, $(\inf f, \infty]$ is empty, so implications from `IsLSCA` into
  `IsUBSLSCA` and from `IsISLSC` (with first countability) into `IsBSLSCA` include the properness
  assumption `(⨅ z, f z) < ⊤`.
-/

@[expose] public section

namespace Papers.arxiv_2504_07451

open Filter Function Set Topology

universe u

/-! ### 1. Private Helpers -/

section Helpers

private theorem tendsto_one_div_add_nat_nhds_zero (k : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + k)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private theorem tendsto_coe_ereal_of_tendsto {α : Type*} {F : Filter α} {g : α → ℝ} {r : ℝ}
    (hg : Tendsto g F (𝓝 r)) :
    Tendsto (fun a ↦ (g a : EReal)) F (𝓝 (r : EReal)) :=
  continuous_coe_real_ereal.continuousAt.tendsto.comp hg

private theorem iInf_eq_zero_of_nonneg_of_mem {X : Type*} {f : X → EReal}
    (h0 : ∀ x, 0 ≤ f x) {x₀ : X} (hx₀ : f x₀ = 0) :
    (⨅ x, f x) = 0 :=
  le_antisymm ((iInf_le f x₀).trans_eq hx₀) (le_iInf h0)

private theorem isTWLC_of_eq_iInf {X : Type*} [TopologicalSpace X] {f : X → EReal} {y : X}
    (hy : f y = ⨅ z, f z) : IsTWLC f := by
  rw [isTWLC_def]
  intro x
  rw [isTWLCAt_iff_forall_mem]
  exact ⟨y, Set.univ, univ_mem, fun z _ ↦ hy.symm ▸ iInf_le f z⟩

private theorem not_strictAnti_two_values {X : Type*} {f : X → EReal}
    (hval : ∀ x, f x = 0 ∨ f x = 1) (u : ℕ → X) :
    ¬ StrictAnti (f ∘ u) := by
  intro hstrict
  have h1 : f (u 1) < f (u 0) := hstrict zero_lt_one
  have h2 : f (u 2) < f (u 1) := hstrict one_lt_two
  rcases hval (u 0) with h | h <;> rw [h] at h1 <;>
    rcases hval (u 1) with h' | h' <;> rw [h'] at h1 h2 <;>
    rcases hval (u 2) with h'' | h'' <;> rw [h''] at h2 <;>
    first
    | exact absurd h1 (lt_irrefl _)
    | exact absurd h1 (not_lt.mpr zero_le_one)
    | exact absurd h2 (lt_irrefl _)
    | exact absurd h2 (not_lt.mpr zero_le_one)

private theorem not_isISLSCAt_of_witness {X : Type*} [TopologicalSpace X] {f : X → EReal} {x : X}
    (hne : f x ≠ ⨅ z, f z) (u : ℕ → X) (hu : Tendsto u atTop (𝓝 x))
    (hmin : IsMinimizingSeq f u) : ¬ IsISLSCAt f x := by
  rw [isISLSCAt_def]
  rintro (hfx | hno)
  · exact hne hfx
  · exact hno ⟨u, hu, hmin⟩

private theorem not_isSQRGIAt_of_witness {X : Type*} [TopologicalSpace X] {f : X → EReal} {x : X}
    (u : ℕ → X) (hu : Tendsto u atTop (𝓝 x)) (hmin : IsMinimizingSeq f u)
    (hno : ¬ ∃ v : ℕ → X, (∀ n, v n ∈ argmin f) ∧ Tendsto v atTop (𝓝 x)) :
    ¬ IsSQRGIAt f x := by
  rw [isSQRGIAt_def]
  rintro (hnone | hex)
  · exact hnone ⟨u, hu, hmin⟩
  · exact hno hex

private theorem tendsto_cocountableReal_eventually_const {u : ℕ → CocountableReal}
    {x : CocountableReal} (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ n in atTop, u n = x := by
  let S : Set CocountableReal := (Set.range u) \ {x}
  have hSc : S.Countable := (Set.countable_range u).mono Set.sdiff_subset
  have hUopen : IsOpen Sᶜ := isOpen_cocountableReal_iff.mpr (Or.inr (by simpa using hSc))
  have hxU : x ∈ Sᶜ := fun hxS ↦ hxS.2 rfl
  refine (hu.eventually (hUopen.mem_nhds hxU)).mono fun n hn ↦ ?_
  by_contra hne
  exact hn ⟨⟨n, rfl⟩, hne⟩

private theorem exists_mem_nhds_Ioo_cocountableReal {x : CocountableReal} {U : Set CocountableReal}
    (hU : U ∈ 𝓝 x) (a : ℝ) :
    ∃ r ∈ Set.Ioo a (a + 1), (⟨r⟩ : CocountableReal) ∈ U := by
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  rw [isOpen_cocountableReal_iff] at hVopen
  rcases hVopen with rfl | hVc
  · exact False.elim hxV
  · let φ : Set.Ioo a (a + 1) → CocountableReal := fun r ↦ ⟨r.1⟩
    have hφ_inj : Function.Injective φ :=
      fun u v huv ↦ Subtype.ext (congrArg CocountableReal.val huv)
    have hnot_sub : ¬ (Set.range φ ⊆ Vᶜ) := by
      intro hsub
      have hcnt_range : (Set.range φ).Countable := hVc.mono hsub
      have hle : Cardinal.mk (Set.range φ) ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr hcnt_range
      rw [← Cardinal.lift_id (Cardinal.mk (Set.range φ)),
        Cardinal.mk_range_eq_of_injective hφ_inj, Cardinal.lift_id,
        Cardinal.mk_Ioo_real (lt_add_one a)] at hle
      exact Cardinal.aleph0_lt_continuum.not_ge hle
    rw [Set.not_subset] at hnot_sub
    obtain ⟨z, ⟨⟨r, hr⟩, rfl⟩, hzVc⟩ := hnot_sub
    exact ⟨r, hr, hVU (not_not.mp hzVc)⟩

end Helpers

/-! ### 2. Additional Appendix Counterexamples -/

section AdditionalCounterexamples

/-! #### 2.1 Indicator of `{0}` on `ℝ`: `WLC ⇏ RGI` and `SLQC ⇏ ISLSC` -/

/-- Indicator function of `{0}` on `ℝ`, equal to `1` at `0` and `0` elsewhere. -/
noncomputable def spikeZeroEx (x : ℝ) : EReal :=
  if x = 0 then 1 else 0

/-- Definitional unfolding of `spikeZeroEx`. -/
theorem spikeZeroEx_def (x : ℝ) :
    spikeZeroEx x = if x = 0 then 1 else 0 := rfl

/-- Boundedness of `spikeZeroEx` between `0` and `1`. -/
theorem spikeZeroEx_bounds (x : ℝ) :
    0 ≤ spikeZeroEx x ∧ spikeZeroEx x ≤ 1 := by
  rw [spikeZeroEx_def]
  split_ifs <;> norm_num

/-- Global infimum of `spikeZeroEx` is `0`. -/
theorem iInf_spikeZeroEx_eq_zero : (⨅ x : ℝ, spikeZeroEx x) = 0 :=
  iInf_eq_zero_of_nonneg_of_mem (fun x ↦ (spikeZeroEx_bounds x).1)
    (by rw [spikeZeroEx_def, ite_eq_right one_ne_zero])

/-- `spikeZeroEx` is weakly lower continuous (`WLC`). -/
theorem isWLC_spikeZeroEx : IsWLC spikeZeroEx := by
  rw [isWLC_def]
  intro x
  rw [isWLCAt_def]
  intro y hy
  have hy0 : spikeZeroEx y = 0 := by
    by_cases hyz : y = 0
    · have hy1 : spikeZeroEx y = 1 := by rw [spikeZeroEx_def, ite_eq_left hyz]
      rw [hy1] at hy
      exact False.elim (hy.not_ge (spikeZeroEx_bounds x).2)
    · rw [spikeZeroEx_def, ite_eq_right hyz]
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  rw [hy0]
  exact le_iInf₂ fun z _ ↦ (spikeZeroEx_bounds z).1

/-- `spikeZeroEx` fails `ISLSC` at `0`, witnessed by `xₙ = 1 / (n + 1)`. -/
theorem not_isISLSCAt_spikeZeroEx : ¬ IsISLSCAt spikeZeroEx 0 := by
  refine not_isISLSCAt_of_witness ?_ (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
    (tendsto_one_div_add_nat_nhds_zero 1) ?_
  · rw [iInf_spikeZeroEx_eq_zero, spikeZeroEx_def, ite_eq_left rfl]
    exact one_ne_zero
  · rw [isMinimizingSeq_def, iInf_spikeZeroEx_eq_zero]
    have hcomp : spikeZeroEx ∘ (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) = fun _ ↦ 0 := by
      ext n
      have hne : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
      rw [Function.comp_apply, spikeZeroEx_def, ite_eq_right hne]
    rw [hcomp]
    exact tendsto_const_nhds

/-- Global failure of `ISLSC` for `spikeZeroEx`. -/
theorem not_isISLSC_spikeZeroEx : ¬ IsISLSC spikeZeroEx :=
  fun h ↦ not_isISLSCAt_spikeZeroEx (by rw [isISLSC_def] at h; exact h 0)

/-- `spikeZeroEx` fails `RGI` at `0`. -/
theorem not_isRGIAt_spikeZeroEx : ¬ IsRGIAt spikeZeroEx 0 :=
  fun h ↦ not_isISLSCAt_spikeZeroEx h.isISLSCAt

/-- Global failure of `RGI` for `spikeZeroEx`. -/
theorem not_isRGI_spikeZeroEx : ¬ IsRGI spikeZeroEx :=
  fun h ↦ not_isRGIAt_spikeZeroEx (by rw [isRGI_def] at h; exact h 0)

/-! #### 2.2 Additional Properties of `cex2Fun` and `cex10Fun` -/

/-- `cex2Fun` is sequentially decreasing semi-continuous (`SDSC`), as its range is contained in
`{0, 1}`. -/
theorem isSDSC_cex2Fun : IsSDSC cex2Fun := by
  rw [isSDSC_def]
  intro x
  rw [isSDSCAt_def]
  intro u _ hstrict _ _
  refine False.elim (not_strictAnti_two_values (fun z ↦ ?_) u hstrict)
  rw [cex2Fun_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `cex2Fun` fails `LSCA` at `0`. -/
theorem not_isLSCAAt_cex2Fun : ¬ IsLSCAAt cex2Fun 0 :=
  fun h ↦ not_isISLSCAt_cex2Fun h.isISLSCAt

/-- Global failure of `LSCA` for `cex2Fun`. -/
theorem not_isLSCA_cex2Fun : ¬ IsLSCA cex2Fun :=
  fun h ↦ not_isLSCAAt_cex2Fun (by rw [isLSCA_def] at h; exact h 0)

private theorem not_isISLSCAt_cex10Fun : ¬ IsISLSCAt cex10Fun ⟨0, by norm_num⟩ := by
  let u : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 / ((n : ℝ) + 2), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
  refine not_isISLSCAt_of_witness ?_ u ?_ ?_
  · rw [iInf_cex10Fun_eq_zero, cex10Fun_def, ite_eq_left rfl]
    norm_num
  · rw [tendsto_subtype_rng]
    simpa [u] using tendsto_one_div_add_nat_nhds_zero 2
  · rw [isMinimizingSeq_def, iInf_cex10Fun_eq_zero]
    have hcomp : cex10Fun ∘ u = fun _ ↦ 0 := by
      ext n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      rw [Function.comp_apply, cex10Fun_def, ite_eq_right hpos.ne', ite_eq_left hlt]
    rw [hcomp]
    exact tendsto_const_nhds

private theorem not_isRGI_cex10Fun : ¬ IsRGI cex10Fun := by
  intro h
  have h' := h.isISLSC
  rw [isISLSC_def] at h'
  exact not_isISLSCAt_cex10Fun (h' ⟨0, by norm_num⟩)

/-! #### 2.3 Function on `ℝ` Separating `TWLC` from `QRGI` -/

/-- Function on `ℝ` equal to `0` at `-2`, `1` at `0`, and `|x|` elsewhere, separating `TWLC`
from `QRGI`. -/
noncomputable def twlcNotQrgiEx (x : ℝ) : EReal :=
  if x = (-2 : ℝ) then 0 else if x = 0 then 1 else ((|x| : ℝ) : EReal)

/-- Definitional unfolding of `twlcNotQrgiEx`. -/
theorem twlcNotQrgiEx_def (x : ℝ) :
    twlcNotQrgiEx x =
      if x = (-2 : ℝ) then 0 else if x = 0 then 1 else ((|x| : ℝ) : EReal) := rfl

/-- Non-negativity of `twlcNotQrgiEx`. -/
theorem twlcNotQrgiEx_nonneg (x : ℝ) : 0 ≤ twlcNotQrgiEx x := by
  rw [twlcNotQrgiEx_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact EReal.coe_nonneg.mpr (abs_nonneg x)

/-- Global infimum of `twlcNotQrgiEx` is `0`. -/
theorem iInf_twlcNotQrgiEx_eq_zero : (⨅ x : ℝ, twlcNotQrgiEx x) = 0 :=
  iInf_eq_zero_of_nonneg_of_mem twlcNotQrgiEx_nonneg
    (by rw [twlcNotQrgiEx_def, ite_eq_left rfl])

/-- `twlcNotQrgiEx` is transfer weakly lower continuous (`TWLC`), attaining its global infimum at
`-2`. -/
theorem isTWLC_twlcNotQrgiEx : IsTWLC twlcNotQrgiEx :=
  isTWLC_of_eq_iInf (y := -2)
    (by rw [iInf_twlcNotQrgiEx_eq_zero, twlcNotQrgiEx_def, ite_eq_left rfl])

/-- `twlcNotQrgiEx` fails `QRGI` at `0`, as `xₙ = 1 / (n + 1)` is a minimizing sequence converging
to `0` while `argmin twlcNotQrgiEx = {-2}`. -/
theorem not_isQRGIAt_twlcNotQrgiEx : ¬ IsQRGIAt twlcNotQrgiEx 0 := by
  rw [isQRGIAt_iff_isSQRGIAt]
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_nat_nhds_zero 1
  have hu_min : IsMinimizingSeq twlcNotQrgiEx u := by
    rw [isMinimizingSeq_def, iInf_twlcNotQrgiEx_eq_zero]
    have hval : ∀ n : ℕ, twlcNotQrgiEx (u n) = ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      intro n
      have hpos : (0 : ℝ) < u n := by dsimp [u]; positivity
      have hne2 : u n ≠ (-2 : ℝ) := by linarith
      rw [twlcNotQrgiEx_def, ite_eq_right hne2, ite_eq_right hpos.ne', abs_of_pos hpos]
    simp only [Function.comp_def, hval]
    rw [← EReal.coe_zero]
    exact tendsto_coe_ereal_of_tendsto (tendsto_one_div_add_nat_nhds_zero 1)
  refine not_isSQRGIAt_of_witness u hu_lim hu_min ?_
  rintro ⟨v, hv_min, hv_lim⟩
  have hv_eq : ∀ n : ℕ, v n = (-2 : ℝ) := by
    intro n
    have hmin := hv_min n
    rw [mem_argmin_iff, iInf_twlcNotQrgiEx_eq_zero, twlcNotQrgiEx_def] at hmin
    by_contra hne2
    rw [ite_eq_right hne2] at hmin
    split_ifs at hmin with h0
    · exact one_ne_zero hmin
    · have hpos : (0 : EReal) < ((|v n| : ℝ) : EReal) := EReal.coe_pos.mpr (abs_pos.mpr h0)
      exact hpos.ne' hmin
  have hv_const : Tendsto v atTop (𝓝 (-2 : ℝ)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hv_eq n).symm)
  have h02 : (0 : ℝ) = -2 := tendsto_nhds_unique hv_lim hv_const
  norm_num at h02

/-- Global failure of `QRGI` for `twlcNotQrgiEx`. -/
theorem not_isQRGI_twlcNotQrgiEx : ¬ IsQRGI twlcNotQrgiEx :=
  fun h ↦ not_isQRGIAt_twlcNotQrgiEx (by rw [isQRGI_def] at h; exact h 0)

/-! #### 2.4 Function on `CocountableReal` Separating `STWLC` from `TWLC` -/

/-- Function on `CocountableReal` sending `x` to `1 / (1 + |x.val|)`, separating `STWLC` from
`TWLC`. -/
noncomputable def stwlcNotTwlcEx (x : CocountableReal) : EReal :=
  ((1 / (1 + |x.val|) : ℝ) : EReal)

/-- Definitional unfolding of `stwlcNotTwlcEx`. -/
theorem stwlcNotTwlcEx_def (x : CocountableReal) :
    stwlcNotTwlcEx x = ((1 / (1 + |x.val|) : ℝ) : EReal) := rfl

/-- `stwlcNotTwlcEx` is sequentially transfer weakly lower continuous (`STWLC`), because every
convergent sequence in `CocountableReal` is eventually constant. -/
theorem isSTWLC_stwlcNotTwlcEx : IsSTWLC stwlcNotTwlcEx := by
  rw [isSTWLC_def]
  intro x
  rw [isSTWLCAt_def]
  refine ⟨x, fun u hu ↦ ?_⟩
  have hev : ∀ᶠ n in atTop, stwlcNotTwlcEx (u n) = stwlcNotTwlcEx x :=
    (tendsto_cocountableReal_eventually_const hu).mono fun n hn ↦ congrArg stwlcNotTwlcEx hn
  have hconv : Tendsto (stwlcNotTwlcEx ∘ u) atTop (𝓝 (stwlcNotTwlcEx x)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  rw [hconv.liminf_eq]

/-- `stwlcNotTwlcEx` fails `TWLC` at `⟨0⟩`, as every nonempty open neighborhood has countable
complement and thus meets `{z | |y.val| < |z.val|}`. -/
theorem not_isTWLCAt_stwlcNotTwlcEx : ¬ IsTWLCAt stwlcNotTwlcEx ⟨0⟩ := by
  rw [isTWLCAt_def]
  rintro ⟨y, U, hU, hyU⟩
  obtain ⟨r, hr, hzU⟩ := exists_mem_nhds_Ioo_cocountableReal hU |y.val|
  have hinf_le : (⨅ w ∈ U, stwlcNotTwlcEx w) ≤ stwlcNotTwlcEx ⟨r⟩ :=
    biInf_le stwlcNotTwlcEx hzU
  have hr_pos : 0 < r := (abs_nonneg y.val).trans_lt hr.1
  have hlt : stwlcNotTwlcEx ⟨r⟩ < stwlcNotTwlcEx y := by
    rw [stwlcNotTwlcEx_def, stwlcNotTwlcEx_def, EReal.coe_lt_coe_iff, abs_of_pos hr_pos]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [hr.1])
  exact (hyU.trans hinf_le).not_gt hlt

/-- Global failure of `TWLC` for `stwlcNotTwlcEx`. -/
theorem not_isTWLC_stwlcNotTwlcEx : ¬ IsTWLC stwlcNotTwlcEx :=
  fun h ↦ not_isTWLCAt_stwlcNotTwlcEx (by rw [isTWLC_def] at h; exact h ⟨0⟩)

/-! #### 2.5 Function on `ℝ` Separating `TWLC` from `LQC` -/

/-- Function on `ℝ` equal to `0` on `(-∞, -1]`, `2` at `0`, `1` at `1`, and `|x|` elsewhere,
separating `TWLC` from `LQC`. -/
noncomputable def twlcNotLqcEx (x : ℝ) : EReal :=
  if x ≤ (-1 : ℝ) then 0 else if x = 0 then 2 else if x = 1 then 1 else ((|x| : ℝ) : EReal)

/-- Definitional unfolding of `twlcNotLqcEx`. -/
theorem twlcNotLqcEx_def (x : ℝ) :
    twlcNotLqcEx x =
      if x ≤ (-1 : ℝ) then 0 else if x = 0 then 2 else if x = 1 then 1 else ((|x| : ℝ) : EReal) :=
  rfl

/-- Non-negativity of `twlcNotLqcEx`. -/
theorem twlcNotLqcEx_nonneg (x : ℝ) : 0 ≤ twlcNotLqcEx x := by
  rw [twlcNotLqcEx_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_two
  · exact zero_le_one
  · exact EReal.coe_nonneg.mpr (abs_nonneg x)

/-- Global infimum of `twlcNotLqcEx` is `0`. -/
theorem iInf_twlcNotLqcEx_eq_zero : (⨅ x : ℝ, twlcNotLqcEx x) = 0 :=
  iInf_eq_zero_of_nonneg_of_mem twlcNotLqcEx_nonneg
    (by rw [twlcNotLqcEx_def, ite_eq_left le_rfl])

/-- `twlcNotLqcEx` is transfer weakly lower continuous (`TWLC`), attaining its global infimum at
`-1`. -/
theorem isTWLC_twlcNotLqcEx : IsTWLC twlcNotLqcEx :=
  isTWLC_of_eq_iInf (y := -1)
    (by rw [iInf_twlcNotLqcEx_eq_zero, twlcNotLqcEx_def, ite_eq_left le_rfl])

/-- `twlcNotLqcEx` fails `LQC` at `0`, witnessed by `y = 1` and `xₙ = 1 / (n + 2)`. -/
theorem not_isLQCAt_twlcNotLqcEx : ¬ IsLQCAt twlcNotLqcEx 0 := by
  intro hLQC
  have hSLQC : IsSLQCAt twlcNotLqcEx 0 := hLQC.isSLQCAt
  rw [isSLQCAt_def] at hSLQC
  have hy1 : twlcNotLqcEx 1 = 1 := by
    rw [twlcNotLqcEx_def, ite_eq_right (by norm_num), ite_eq_right one_ne_zero, ite_eq_left rfl]
  have hx0 : twlcNotLqcEx 0 = 2 := by
    rw [twlcNotLqcEx_def, ite_eq_right (by norm_num), ite_eq_left rfl]
  have hlt : twlcNotLqcEx 1 < twlcNotLqcEx 0 := by
    rw [hy1, hx0]
    norm_num
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_nat_nhds_zero 2
  have hle := hSLQC 1 hlt u hu_lim
  have hval : ∀ n : ℕ, twlcNotLqcEx (u n) = ((1 / ((n : ℝ) + 2) : ℝ) : EReal) := by
    intro n
    have hpos : (0 : ℝ) < u n := by dsimp [u]; positivity
    have hle_half : u n ≤ 1 / 2 := by
      dsimp [u]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hn1 : ¬ u n ≤ (-1 : ℝ) := by linarith
    have hne1 : u n ≠ 1 := by linarith
    rw [twlcNotLqcEx_def, ite_eq_right hn1, ite_eq_right hpos.ne', ite_eq_right hne1,
      abs_of_pos hpos]
  have hlim : Tendsto (twlcNotLqcEx ∘ u) atTop (𝓝 (0 : EReal)) := by
    simp only [Function.comp_def, hval]
    rw [← EReal.coe_zero]
    exact tendsto_coe_ereal_of_tendsto (tendsto_one_div_add_nat_nhds_zero 2)
  rw [hlim.liminf_eq, hy1] at hle
  exact (by norm_num : ¬ (1 : EReal) ≤ 0) hle

/-- Global failure of `LQC` for `twlcNotLqcEx`. -/
theorem not_isLQC_twlcNotLqcEx : ¬ IsLQC twlcNotLqcEx :=
  fun h ↦ not_isLQCAt_twlcNotLqcEx (by rw [isLQC_def] at h; exact h 0)

end AdditionalCounterexamples

/-! ### 3. Main Counterexample Non-Implication Summaries -/

section MainCounterexampleSummaries

/-- Primary non-implication for `cex1Fun`: `SLSC` does not imply `TWLC`. -/
theorem not_imp_of_cex1 : IsSLSC cex1Fun ∧ ¬ IsTWLC cex1Fun :=
  ⟨isSLSC_cex1Fun, not_isTWLC_cex1Fun⟩

/-- Primary non-implications for `cex2Fun`: `WLC` implies neither `STLC` nor `ISLSC`. -/
theorem not_imp_of_cex2 : IsWLC cex2Fun ∧ ¬ IsSTLC cex2Fun ∧ ¬ IsISLSC cex2Fun :=
  ⟨isWLC_cex2Fun, not_isSTLC_cex2Fun, not_isISLSC_cex2Fun⟩

/-- Primary non-implication for `cex3Fun`: `LQC` does not imply `SWLC`. -/
theorem not_imp_of_cex3 : IsLQC cex3Fun ∧ ¬ IsSWLC cex3Fun :=
  ⟨isLQC_cex3Fun, not_isSWLC_cex3Fun⟩

/-- Primary non-implication for `cex4Fun`: `LPC` does not imply `SLSC`. -/
theorem not_imp_of_cex4 : IsLPC cex4Fun ∧ ¬ IsSLSC cex4Fun :=
  ⟨isLPC_cex4Fun, not_isSLSC_cex4Fun⟩

/-- Primary non-implication for `cex4MorganFun`: `LPC` does not imply `LSC`. -/
theorem not_imp_of_cex4_morgan : IsLPC cex4MorganFun ∧ ¬ IsLSC cex4MorganFun :=
  ⟨isLPC_cex4MorganFun, not_isLSC_cex4MorganFun⟩

/-- Primary non-implication for `cex5Fun`: `LM` does not imply `STWLC`. -/
theorem not_imp_of_cex5 : IsLM cex5Fun ∧ ¬ IsSTWLC cex5Fun :=
  ⟨isLM_cex5Fun, not_isSTWLC_cex5Fun⟩

/-- Primary non-implication for `cex6Fun`: `UBLSCA` does not imply `SDSC`. -/
theorem not_imp_of_cex6 : IsUBLSCA cex6Fun ∧ ¬ IsSDSC cex6Fun :=
  ⟨isUBLSCA_cex6Fun, not_isSDSC_cex6Fun⟩

/-- Primary non-implications for `cex7Fun`: `RGI` and `BLSCA` do not imply `UBSLSCA`. -/
theorem not_imp_of_cex7 : IsRGI cex7Fun ∧ IsBLSCA cex7Fun ∧ ¬ IsUBSLSCA cex7Fun :=
  ⟨isRGI_cex7Fun, isBLSCA_cex7Fun, not_isUBSLSCA_cex7Fun⟩

/-- Primary non-implication for `cex8Fun`: `ISLSC` does not imply `BSLSCA`. -/
theorem not_imp_of_cex8 : IsISLSC cex8Fun ∧ ¬ IsBSLSCA cex8Fun :=
  ⟨isISLSC_cex8Fun, not_isBSLSCA_cex8Fun⟩

/-- Primary non-implication for `cex9Fun`: `TLC` does not imply `SQRGI`. -/
theorem not_imp_of_cex9 : IsTLC cex9Fun ∧ ¬ IsSQRGI cex9Fun :=
  ⟨isTLC_cex9Fun, not_isSQRGI_cex9Fun⟩

/-- Primary non-implication for `cex10Fun`: `PLC` does not imply `SLQC`. -/
theorem not_imp_of_cex10 : IsPLC cex10Fun ∧ ¬ IsSLQC cex10Fun :=
  ⟨isPLC_cex10Fun, not_isSLQC_cex10Fun⟩

/-- Primary non-implication for `cex11Fun`: `SM` does not imply `SPLC`. -/
theorem not_imp_of_cex11 : IsSM cex11Fun ∧ ¬ IsSPLC cex11Fun :=
  ⟨isSM_cex11Fun, not_isSPLC_cex11Fun⟩

/-- Primary non-implication for `cex12Fun`: `QRGI` does not imply `SQRGI`. -/
theorem not_imp_of_cex12 : IsQRGI cex12Fun ∧ ¬ IsSQRGI cex12Fun :=
  ⟨isQRGI_cex12Fun, not_isSQRGI_cex12Fun⟩

end MainCounterexampleSummaries

/-! ### 4. Appendix Known Implications and Counterexamples -/

section KnownResults

/-- Global `LSC` implies global `LPC`. -/
theorem knownResult_01 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsLSC f → IsLPC f :=
  IsLSC.isLPC

/-- There exists a first-countable space and a function that is `LPC` but not `LSC`. -/
theorem knownResult_02 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsLPC f ∧ ¬ IsLSC f :=
  ⟨Set.Ioc (0 : ℝ) 1, inferInstance, inferInstance, cex4Fun, isLPC_cex4Fun,
    fun h ↦ not_isSLSC_cex4Fun h.isSLSC⟩

/-- Global `LSC` implies global `LSCA`. -/
theorem knownResult_03 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsLSC f → IsLSCA f :=
  IsLSC.isLSCA

/-- There exists a first-countable space and a function that is `LSCA` but not `LSC`. -/
theorem knownResult_04 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsLSCA f ∧ ¬ IsLSC f :=
  ⟨Set.Ioc (0 : ℝ) 1, inferInstance, inferInstance, cex4Fun, isLPC_cex4Fun.isSM.isLSCA,
    fun h ↦ not_isSLSC_cex4Fun h.isSLSC⟩

/-- Global `SLSC` implies global `SLPC`. -/
theorem knownResult_05 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsSLSC f → IsSLPC f :=
  IsSLSC.isSLPC

/-- There exists a first-countable space and a function that is `SLPC` but not `SLSC`. -/
theorem knownResult_06 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsSLPC f ∧ ¬ IsSLSC f :=
  ⟨Set.Ioc (0 : ℝ) 1, inferInstance, inferInstance, cex4Fun, isLPC_cex4Fun.isSLPC,
    not_isSLSC_cex4Fun⟩

/-- There exists a topological space and a function that is `SLSC` but not `TWLC`. -/
theorem knownResult_07 :
    ∃ (X : Type) (_ : TopologicalSpace X) (f : X → EReal),
      IsSLSC f ∧ ¬ IsTWLC f :=
  ⟨CocountableUnitInterval, inferInstance, cex1Fun, isSLSC_cex1Fun, not_isTWLC_cex1Fun⟩

/-- Pointwise `LPC` at `x` implies pointwise `RGI` at `x`. -/
theorem knownResult_08 {X : Type u} [TopologicalSpace X] {f : X → EReal} {x : X} :
    IsLPCAt f x → IsRGIAt f x :=
  IsLPCAt.isRGIAt

/-- Global `LPC` implies global `RGI`. -/
theorem knownResult_08_global {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsLPC f → IsRGI f :=
  IsLPC.isRGI

/-- Global `LPC` implies global `SLPC`. -/
theorem knownResult_09 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsLPC f → IsSLPC f :=
  IsLPC.isSLPC

/-- On a first-countable space, global `SLPC` implies global `LPC`. -/
theorem knownResult_10 {X : Type u} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → EReal} :
    IsSLPC f → IsLPC f :=
  IsSLPC.isLPC

/-- Global `LPC` implies global `TLC`. -/
theorem knownResult_11 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsLPC f → IsTLC f :=
  IsLPC.isTLC

/-- There exists a first-countable space and a function that is `TLC` but not `LPC`. -/
theorem knownResult_12 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsTLC f ∧ ¬ IsLPC f :=
  ⟨Set.Icc (-1 : ℝ) 1, inferInstance, inferInstance, cex9Fun, isTLC_cex9Fun,
    fun h ↦ not_isSQRGI_cex9Fun h.isSQRGI⟩

/-- There exists a topological space and a function that is `SLPC` but not `LPC`. -/
theorem knownResult_13 :
    ∃ (X : Type) (_ : TopologicalSpace X) (f : X → EReal),
      IsSLPC f ∧ ¬ IsLPC f :=
  ⟨CocountableUnitInterval, inferInstance, cex1Fun, isSLSC_cex1Fun.isSLPC,
    fun h ↦ not_isTWLC_cex1Fun h.isTWLC⟩

/-- Global `LPC` implies global `WLC`. -/
theorem knownResult_14 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsLPC f → IsWLC f :=
  IsLPC.isWLC

/-- Global `SLPC` implies global `SLQC`. -/
theorem knownResult_15 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsSLPC f → IsSLQC f :=
  IsSLPC.isSLQC

/-- Global `SLPC` implies global `ISLSC`. -/
theorem knownResult_16 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsSLPC f → IsISLSC f :=
  IsSLPC.isISLSC

/-- There exists a first-countable space and a function that is `SLQC` but not `SLPC`. -/
theorem knownResult_17 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsSLQC f ∧ ¬ IsSLPC f :=
  ⟨Set.Icc (-1 : ℝ) 2, inferInstance, inferInstance, cex3Fun, isLQC_cex3Fun.isSLQC,
    fun h ↦ not_isSWLC_cex3Fun h.isSWLC⟩

/-- Global `WLC` implies global `LQC`. -/
theorem knownResult_18 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsWLC f → IsLQC f :=
  IsWLC.isLQC

/-- There exists a first-countable space and a function that is `LQC` but not `WLC`. -/
theorem knownResult_19 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsLQC f ∧ ¬ IsWLC f :=
  ⟨Set.Icc (-1 : ℝ) 2, inferInstance, inferInstance, cex3Fun, isLQC_cex3Fun,
    fun h ↦ not_isSWLC_cex3Fun h.isSWLC⟩

/-- Pointwise `LQC` at `x` implies pointwise `QRGI` at `x`. -/
theorem knownResult_20 {X : Type u} [TopologicalSpace X] {f : X → EReal} {x : X} :
    IsLQCAt f x → IsQRGIAt f x :=
  IsLQCAt.isQRGIAt

/-- Global `LQC` implies global `QRGI`. -/
theorem knownResult_20_global {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsLQC f → IsQRGI f :=
  IsLQC.isQRGI

/-- There exists a first-countable space and a function that is `QRGI` but not `LQC`. -/
theorem knownResult_21 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsQRGI f ∧ ¬ IsLQC f :=
  ⟨Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, cex10Fun, isPLC_cex10Fun.isQRGI,
    fun h ↦ not_isSLQC_cex10Fun h.isSLQC⟩

/-- There exists a first-countable space and a function that is `LQC` but not `RGI`. -/
theorem knownResult_22 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsLQC f ∧ ¬ IsRGI f :=
  ⟨ℝ, inferInstance, inferInstance, spikeZeroEx, isWLC_spikeZeroEx.isLQC,
    not_isRGI_spikeZeroEx⟩

/-- Global `LQC` implies global `SLQC`. -/
theorem knownResult_23 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsLQC f → IsSLQC f :=
  IsLQC.isSLQC

/-- On a first-countable space, global `SLQC` implies global `LQC`. -/
theorem knownResult_24 {X : Type u} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → EReal} :
    IsSLQC f → IsLQC f :=
  IsSLQC.isLQC

/-- There exists a first-countable space and a function that is `SLQC` but not `ISLSC`. -/
theorem knownResult_25 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsSLQC f ∧ ¬ IsISLSC f :=
  ⟨ℝ, inferInstance, inferInstance, spikeZeroEx, isWLC_spikeZeroEx.isLQC.isSLQC,
    not_isISLSC_spikeZeroEx⟩

/-- There exists a first-countable space and a function that is `ISLSC` but not `SLQC`. -/
theorem knownResult_26 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsISLSC f ∧ ¬ IsSLQC f :=
  ⟨Set.Icc (0 : ℝ) 3, inferInstance, inferInstance, cex11Fun, isSM_cex11Fun.isISLSC,
    fun h ↦ not_isSPLC_cex11Fun h.isSPLC⟩

/-- Global `SLQC` implies global `STWLC`. -/
theorem knownResult_27 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsSLQC f → IsSTWLC f :=
  IsSLQC.isSTWLC

/-- Global `LSCA` implies global `UBSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem knownResult_28 {X : Type u} [TopologicalSpace X] {f : X → EReal}
    (hlt : (⨅ z, f z) < ⊤) (hf : IsLSCA f) :
    IsUBSLSCA f :=
  hf.isUBSLSCA hlt

/-- Global `LSCA` implies global `SDSC`. -/
theorem knownResult_29 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsLSCA f → IsSDSC f :=
  IsLSCA.isSDSC

/-- There exists a first-countable space and a function that is `SDSC` but not `LSCA`. -/
theorem knownResult_30 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsSDSC f ∧ ¬ IsLSCA f :=
  ⟨ℝ, inferInstance, inferInstance, cex2Fun, isSDSC_cex2Fun, not_isLSCA_cex2Fun⟩

/-- There exists a first-countable space and a function that is `UBSLSCA` but not `LSCA`. -/
theorem knownResult_31 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsUBSLSCA f ∧ ¬ IsLSCA f :=
  ⟨Set.Icc (-1 : ℝ) 1, inferInstance, inferInstance, cex6Fun, isUBLSCA_cex6Fun.isUBSLSCA,
    fun h ↦ not_isSDSC_cex6Fun h.isSDSC⟩

/-- Global `UBSLSCA` implies global `BSLSCA`. -/
theorem knownResult_32 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsUBSLSCA f → IsBSLSCA f :=
  IsUBSLSCA.isBSLSCA

/-- There exists a first-countable space and a function that is `BLSCA` but not `UBSLSCA`. -/
theorem knownResult_33 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsBLSCA f ∧ ¬ IsUBSLSCA f :=
  ⟨ℝ, inferInstance, inferInstance, cex7Fun, isBLSCA_cex7Fun, not_isUBSLSCA_cex7Fun⟩

/-- Global `BSLSCA` implies global `ISLSC`. -/
theorem knownResult_34 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsBSLSCA f → IsISLSC f :=
  IsBSLSCA.isISLSC

/-- On a first-countable space, global `ISLSC` implies global `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem knownResult_35 {X : Type u} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → EReal} (hlt : (⨅ z, f z) < ⊤) (hf : IsISLSC f) :
    IsBSLSCA f :=
  hf.isBSLSCA hlt

/-- There exists a topological space and a function that is `ISLSC` but not `BSLSCA`. -/
theorem knownResult_36 :
    ∃ (X : Type) (_ : TopologicalSpace X) (f : X → EReal),
      IsISLSC f ∧ ¬ IsBSLSCA f :=
  ⟨WeakL2Seq, inferInstance, cex8Fun, isISLSC_cex8Fun, not_isBSLSCA_cex8Fun⟩

/-- There exists a topological space and a function that is `QRGI` but not `RGI`. -/
theorem knownResult_37 :
    ∃ (X : Type) (_ : TopologicalSpace X) (f : X → EReal),
      IsQRGI f ∧ ¬ IsRGI f :=
  ⟨Set.Icc (0 : ℝ) 1, inferInstance, cex10Fun, isPLC_cex10Fun.isQRGI, not_isRGI_cex10Fun⟩

/-- Global `RGI` implies global `QRGI`. -/
theorem knownResult_38 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsRGI f → IsQRGI f :=
  IsRGI.isQRGI

/-- Pointwise `RGI` at `x` implies pointwise `TLC` at `x`. -/
theorem knownResult_39 {X : Type u} [TopologicalSpace X] {f : X → EReal} {x : X} :
    IsRGIAt f x → IsTLCAt f x :=
  IsRGIAt.isTLCAt

/-- Global `RGI` implies global `TLC`. -/
theorem knownResult_39_global {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsRGI f → IsTLC f :=
  IsRGI.isTLC

/-- There exists a first-countable space and a function that is `TLC` but not `RGI`. -/
theorem knownResult_40 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsTLC f ∧ ¬ IsRGI f :=
  ⟨Set.Icc (-1 : ℝ) 1, inferInstance, inferInstance, cex9Fun, isTLC_cex9Fun,
    fun h ↦ not_isSQRGI_cex9Fun h.isSQRGI⟩

/-- Pointwise `QRGI` at `x` implies pointwise `TWLC` at `x`. -/
theorem knownResult_41 {X : Type u} [TopologicalSpace X] {f : X → EReal} {x : X} :
    IsQRGIAt f x → IsTWLCAt f x :=
  IsQRGIAt.isTWLCAt

/-- Global `QRGI` implies global `TWLC`. -/
theorem knownResult_41_global {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsQRGI f → IsTWLC f :=
  IsQRGI.isTWLC

/-- There exists a first-countable space and a function that is `TWLC` but not `QRGI`. -/
theorem knownResult_42 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsTWLC f ∧ ¬ IsQRGI f :=
  ⟨ℝ, inferInstance, inferInstance, twlcNotQrgiEx, isTWLC_twlcNotQrgiEx,
    not_isQRGI_twlcNotQrgiEx⟩

/-- Global `LSCA` implies global `ISLSC`. -/
theorem knownResult_43 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsLSCA f → IsISLSC f :=
  IsLSCA.isISLSC

/-- On a first-countable space, global `ISLSC` implies global `STWLC`. -/
theorem knownResult_44 {X : Type u} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → EReal} :
    IsISLSC f → IsSTWLC f :=
  IsISLSC.isSTWLC

/-- There exists a topological space and a function that is `ISLSC` but not `STWLC`. -/
theorem knownResult_45 :
    ∃ (X : Type) (_ : TopologicalSpace X) (f : X → EReal),
      IsISLSC f ∧ ¬ IsSTWLC f :=
  ⟨Quotient cex5Setoid, inferInstance, cex5Fun, isLM_cex5Fun.isISLSC, not_isSTWLC_cex5Fun⟩

/-- Global `TLC` implies global `TWLC`. -/
theorem knownResult_46 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsTLC f → IsTWLC f :=
  IsTLC.isTWLC

/-- There exists a first-countable space and a function that is `TWLC` but not `TLC`. -/
theorem knownResult_47 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsTWLC f ∧ ¬ IsTLC f :=
  ⟨ℝ, inferInstance, inferInstance, cex2Fun, isWLC_cex2Fun.isTWLC,
    fun h ↦ not_isSTLC_cex2Fun h.isSTLC⟩

/-- Global `TWLC` implies global `STWLC`. -/
theorem knownResult_48 {X : Type u} [TopologicalSpace X] {f : X → EReal} :
    IsTWLC f → IsSTWLC f :=
  IsTWLC.isSTWLC

/-- There exists a topological space and a function that is `STWLC` but not `TWLC`. -/
theorem knownResult_49 :
    ∃ (X : Type) (_ : TopologicalSpace X) (f : X → EReal),
      IsSTWLC f ∧ ¬ IsTWLC f :=
  ⟨CocountableReal, inferInstance, stwlcNotTwlcEx, isSTWLC_stwlcNotTwlcEx,
    not_isTWLC_stwlcNotTwlcEx⟩

/-- On a first-countable space, global `STWLC` implies global `TWLC`. -/
theorem knownResult_50 {X : Type u} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → EReal} :
    IsSTWLC f → IsTWLC f :=
  IsSTWLC.isTWLC

/-- There exists a first-countable space and a function that is `TWLC` but not `LQC`. -/
theorem knownResult_51 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : FirstCountableTopology X) (f : X → EReal),
      IsTWLC f ∧ ¬ IsLQC f :=
  ⟨ℝ, inferInstance, inferInstance, twlcNotLqcEx, isTWLC_twlcNotLqcEx,
    not_isLQC_twlcNotLqcEx⟩

end KnownResults

end Papers.arxiv_2504_07451
