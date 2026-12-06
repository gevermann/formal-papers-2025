module

/- Source paper attribution (adapted work):
   Title: "Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked
     Hawkes Processes"
   Authors: Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk
   Source: arXiv:2510.24293 (arXiv:2510.24293v1), https://arxiv.org/abs/2510.24293
   Copyright © 2025 Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and
     Anatoliy Swishchuk.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code (including Section 5 disclaimer of warranties, provided without warranties):
     https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
     from the source preprint above. No endorsement by the original authors is implied. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Marked Point Processes, Random Point Measures, and Counting Processes

Formalizes marked point processes $((T_n, X_n))_{n \ge 1}$ with cemetery value `none` when
$T_n = \infty$, explosion times $T_\infty$, associated integer-valued random point measures
$N(dt, dx)$, counting processes $N(t, A)$ and $N(t)$, sample-path right-continuity, and finite-sum
measure-restriction decompositions (`arXiv:2510.24293v1`, Section 2.1).

## Main declarations

- `MarkedPointProcess`, `MarkedPointProcess.empty`, `MarkedPointProcess.natGrid`
- `MarkedPointProcess.explosionTime`, `MarkedPointProcess.measurable_explosionTime`,
  `MarkedPointProcess.tendsto_jumpTime_explosionTime`,
  `MarkedPointProcess.exists_ofReal_lt_jumpTime_of_explosionTime_eq_top`
- `MarkedPointProcess.pointMeasure`, `MarkedPointProcess.measurable_pointMeasure`,
  `MarkedPointProcess.isIntegerValued_pointMeasure`,
  `MarkedPointProcess.pointMeasure_Ioc_prod_eq_sum_range`,
  `MarkedPointProcess.pointMeasure_Ioc_prod_lt_top`
- `MarkedPointProcess.countNat`, `MarkedPointProcess.count`,
  `MarkedPointProcess.totalCountNat`, `MarkedPointProcess.totalCount`,
  `MarkedPointProcess.count_eq_tsum`, `MarkedPointProcess.continuousWithinAt_Ici_count`,
  `MarkedPointProcess.jumpTime_le_ofReal_iff_lt_totalCountNat`,
  `MarkedPointProcess.restrict_Ioc_prod_univ_eq_sum_range`,
  `MarkedPointProcess.restrict_Ioo_prod_univ_eq_sum_range_of_le`,
  `MarkedPointProcess.setIntegral_Ioc_pointMeasure_eq_sum_range`

## Source correspondence

`arXiv:2510.24293v1`, Section 2.1:
- `(2.1)`: `MarkedPointProcess`, `explosionTime`
- `(2.2)`: `pointMeasure`, `countNat`, `count`, `totalCountNat`, `totalCount`,
  `count_eq_tsum`

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_24293

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Marked Point Processes and Benchmarks -/

/-- A marked point process on a measurable space `Ω` with mark space `𝒳`: a sequence of
strictly positive nondecreasing jump times `T_n : Ω → ℝ≥0∞` (strictly increasing while finite)
paired with optional marks `X_n : Ω → Option 𝒳` whose cemetery value `none` occurs precisely when
`T_n = ⊤`. -/
@[ext]
structure MarkedPointProcess (Ω 𝒳 : Type*) [MeasurableSpace Ω] [MeasurableSpace 𝒳] where
  /-- The `n`-th jump time `T_{n+1}`, taking values in `(0, ∞]`. -/
  jumpTime : ℕ → Ω → ℝ≥0∞
  /-- The `n`-th mark `X_{n+1}`, taking values in `Option 𝒳` with `none` as the cemetery
  point. -/
  mark : ℕ → Ω → Option 𝒳
  /-- Measurability of each jump time `jumpTime n`. -/
  measurable_jumpTime : ∀ n, Measurable (jumpTime n)
  /-- Measurability of each mark `mark n` with respect to the optional measurable structure. -/
  measurable_mark : ∀ n, Measurable (mark n)
  /-- Strict positivity of every jump time: `0 < jumpTime n ω`. -/
  jumpTime_pos : ∀ n ω, 0 < jumpTime n ω
  /-- Monotonicity of jump times: `jumpTime n ω ≤ jumpTime (n + 1) ω`. -/
  jumpTime_mono : ∀ n ω, jumpTime n ω ≤ jumpTime (n + 1) ω
  /-- Strict monotonicity of finite jump times:
  `jumpTime n ω < ⊤ → jumpTime n ω < jumpTime (n + 1) ω`. -/
  jumpTime_strictMono_of_lt_top : ∀ n ω, jumpTime n ω < ⊤ → jumpTime n ω < jumpTime (n + 1) ω
  /-- The mark takes the cemetery value `none` if and only if the jump time is infinite. -/
  mark_eq_none_iff : ∀ n ω, mark n ω = none ↔ jumpTime n ω = ⊤

namespace MarkedPointProcess

section Basic

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- Every jump time of a marked point process is nonzero. -/
theorem jumpTime_ne_zero (N : MarkedPointProcess Ω 𝒳) (n : ℕ) (ω : Ω) :
    N.jumpTime n ω ≠ 0 := (N.jumpTime_pos n ω).ne'

/-- Sample-path monotonicity `Monotone (fun n ↦ N.jumpTime n ω)`. -/
theorem monotone_jumpTime (N : MarkedPointProcess Ω 𝒳) (ω : Ω) :
    Monotone (fun n ↦ N.jumpTime n ω) :=
  monotone_nat_of_le_succ fun n ↦ N.jumpTime_mono n ω

/-- If `m < n` and `N.jumpTime m ω < ⊤`, then `N.jumpTime m ω < N.jumpTime n ω`. -/
theorem jumpTime_strictMono_of_lt (N : MarkedPointProcess Ω 𝒳) {m n : ℕ} {ω : Ω}
    (hmn : m < n) (hm : N.jumpTime m ω < ⊤) : N.jumpTime m ω < N.jumpTime n ω :=
  (N.jumpTime_strictMono_of_lt_top m ω hm).trans_le (N.monotone_jumpTime ω (Nat.succ_le_of_lt hmn))

/-- `N.mark n ω ≠ none` if and only if `N.jumpTime n ω < ⊤`. -/
theorem mark_ne_none_iff (N : MarkedPointProcess Ω 𝒳) (n : ℕ) (ω : Ω) :
    N.mark n ω ≠ none ↔ N.jumpTime n ω < ⊤ :=
  (not_congr (N.mark_eq_none_iff n ω)).trans lt_top_iff_ne_top.symm

/-- `(N.mark n ω).isSome` if and only if `N.jumpTime n ω < ⊤`. -/
theorem mark_isSome_iff (N : MarkedPointProcess Ω 𝒳) (n : ℕ) (ω : Ω) :
    (N.mark n ω).isSome ↔ N.jumpTime n ω < ⊤ :=
  Option.isSome_iff_ne_none.trans (N.mark_ne_none_iff n ω)

/-- The empty marked point process with no finite jumps (`jumpTime _ _ = ⊤`, `mark _ _ = none`). -/
def empty : MarkedPointProcess Ω 𝒳 where
  jumpTime _ _ := ⊤
  mark _ _ := none
  measurable_jumpTime _ := measurable_const
  measurable_mark _ := measurable_const
  jumpTime_pos _ _ := ENNReal.zero_lt_top
  jumpTime_mono _ _ := le_rfl
  jumpTime_strictMono_of_lt_top _ _ h := (lt_irrefl _ h).elim
  mark_eq_none_iff _ _ := by simp

@[simp, grind =] theorem empty_jumpTime (n : ℕ) (ω : Ω) :
    (empty : MarkedPointProcess Ω 𝒳).jumpTime n ω = ⊤ := by rfl

@[simp, grind =] theorem empty_mark (n : ℕ) (ω : Ω) :
    (empty : MarkedPointProcess Ω 𝒳).mark n ω = none := by rfl

/-- Deterministic non-explosive marked point process with unit-spaced jumps at `n + 1` and
constant mark `x₀`. -/
def natGrid (x₀ : 𝒳) : MarkedPointProcess Ω 𝒳 where
  jumpTime n _ := (n + 1 : ℝ≥0∞)
  mark _ _ := some x₀
  measurable_jumpTime _ := measurable_const
  measurable_mark _ := measurable_const
  jumpTime_pos _ _ := by positivity
  jumpTime_mono n _ := by
    have hle : (n : ℝ≥0∞) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    gcongr
  jumpTime_strictMono_of_lt_top _ _ _ := by norm_cast; omega
  mark_eq_none_iff _ _ := by simp [ENNReal.add_eq_top]

@[simp, grind =] theorem natGrid_jumpTime (x₀ : 𝒳) (n : ℕ) (ω : Ω) :
    (natGrid x₀ : MarkedPointProcess Ω 𝒳).jumpTime n ω = (n + 1 : ℝ≥0∞) := by rfl

@[simp, grind =] theorem natGrid_mark (x₀ : 𝒳) (n : ℕ) (ω : Ω) :
    (natGrid x₀ : MarkedPointProcess Ω 𝒳).mark n ω = some x₀ := by rfl

/-! ### 2. Explosion Time, Random Point Measure, and Counting Processes -/

/-- The explosion time `⨆ n : ℕ, N.jumpTime n ω` of a marked point process `N`. -/
def explosionTime (N : MarkedPointProcess Ω 𝒳) (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ, N.jumpTime n ω

/-- Function-level unfolding of `explosionTime`. -/
theorem explosionTime_def (N : MarkedPointProcess Ω 𝒳) :
    N.explosionTime = fun ω ↦ ⨆ n : ℕ, N.jumpTime n ω := by rfl

@[simp, grind =] theorem explosionTime_apply (N : MarkedPointProcess Ω 𝒳) (ω : Ω) :
    N.explosionTime ω = ⨆ n : ℕ, N.jumpTime n ω := by rfl

/-- Measurability of `explosionTime`. -/
@[fun_prop] theorem measurable_explosionTime (N : MarkedPointProcess Ω 𝒳) :
    Measurable N.explosionTime := .iSup N.measurable_jumpTime

/-- Jump times converge monotonically to `explosionTime` along `atTop`. -/
theorem tendsto_jumpTime_explosionTime (N : MarkedPointProcess Ω 𝒳) (ω : Ω) :
    Tendsto (fun n ↦ N.jumpTime n ω) atTop (𝓝 (N.explosionTime ω)) :=
  tendsto_atTop_iSup (N.monotone_jumpTime ω)

/-- `natGrid x₀` is non-explosive (`explosionTime ω = ⊤`). -/
theorem natGrid_explosionTime (x₀ : 𝒳) (ω : Ω) :
    (natGrid x₀ : MarkedPointProcess Ω 𝒳).explosionTime ω = ⊤ := by
  rw [explosionTime_apply]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (r : ℝ)
  have hr : (r : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn.le
  exact (hr.trans le_self_add).trans (le_iSup (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)) n)

/-- Whenever `ENNReal.ofReal t < N.explosionTime ω`, some jump index `M` satisfies
`ENNReal.ofReal t < N.jumpTime M ω`. -/
theorem exists_ofReal_lt_jumpTime (N : MarkedPointProcess Ω 𝒳) {t : ℝ} {ω : Ω}
    (ht : ENNReal.ofReal t < N.explosionTime ω) :
    ∃ M : ℕ, ENNReal.ofReal t < N.jumpTime M ω := by
  rw [N.explosionTime_apply] at ht
  exact lt_iSup_iff.mp ht

/-- For a non-explosive sample path (`N.explosionTime ω = ⊤`), every real horizon `t` is strictly
exceeded by some jump time `N.jumpTime M ω`. -/
theorem exists_ofReal_lt_jumpTime_of_explosionTime_eq_top (N : MarkedPointProcess Ω 𝒳)
    (t : ℝ) {ω : Ω} (hexp : N.explosionTime ω = ⊤) :
    ∃ M : ℕ, ENNReal.ofReal t < N.jumpTime M ω :=
  N.exists_ofReal_lt_jumpTime (hexp ▸ ENNReal.ofReal_lt_top)

/-- The integer-valued random measure on `ℝ × 𝒳` associated with `N`, summing Dirac masses at
`((N.jumpTime n ω).toReal, x)` over all finite jumps with present mark `some x`. -/
def pointMeasure (N : MarkedPointProcess Ω 𝒳) (ω : Ω) : Measure (ℝ × 𝒳) :=
  Measure.sum fun n ↦ match N.mark n ω with
    | some x => if N.jumpTime n ω < ⊤ then Measure.dirac ((N.jumpTime n ω).toReal, x) else 0
    | none => 0

/-- Definitional unfolding of `pointMeasure`. -/
theorem pointMeasure_def (N : MarkedPointProcess Ω 𝒳) (ω : Ω) :
    N.pointMeasure ω = Measure.sum fun n ↦ match N.mark n ω with
      | some x => if N.jumpTime n ω < ⊤ then Measure.dirac ((N.jumpTime n ω).toReal, x) else 0
      | none => 0 := by rfl

private def jumpAtom (N : MarkedPointProcess Ω 𝒳) (n : ℕ) (ω : Ω) : Measure (ℝ × 𝒳) :=
  match N.mark n ω with
  | some x => if N.jumpTime n ω < ⊤ then Measure.dirac ((N.jumpTime n ω).toReal, x) else 0
  | none => 0

private lemma pointMeasure_eq_sum_jumpAtom (N : MarkedPointProcess Ω 𝒳) (ω : Ω) :
    N.pointMeasure ω = Measure.sum fun n ↦ N.jumpAtom n ω := rfl

/-- When the mark space `𝒳` is empty, `N.pointMeasure ω = 0`. -/
theorem pointMeasure_eq_zero_of_isEmpty (N : MarkedPointProcess Ω 𝒳) [IsEmpty 𝒳] (ω : Ω) :
    N.pointMeasure ω = 0 := by
  ext s hs; rw [pointMeasure_eq_sum_jumpAtom, Measure.sum_apply _ hs]
  have hz (n : ℕ) : N.jumpAtom n ω s = 0 := by
    dsimp [jumpAtom]
    cases N.mark n ω with
    | none => simp
    | some x => exact (IsEmpty.false x).elim
  simp [hz]

/-- Measurability of `pointMeasure : Ω → Measure (ℝ × 𝒳)` with respect to the Giry σ-algebra. -/
@[fun_prop] theorem measurable_pointMeasure (N : MarkedPointProcess Ω 𝒳) :
    Measurable N.pointMeasure := by
  by_cases h𝒳 : Nonempty 𝒳
  · obtain ⟨x₀⟩ := h𝒳
    have hterm (n : ℕ) : Measurable (fun ω ↦ N.jumpAtom n ω) := by
      let g : Ω → 𝒳 := fun ω ↦ (N.mark n ω).elim x₀ id
      have hg : Measurable g := (Option.measurable_elim x₀ measurable_id).comp (N.measurable_mark n)
      have heq : (fun ω ↦ N.jumpAtom n ω) = fun ω ↦
          if N.jumpTime n ω < ⊤ then Measure.dirac ((N.jumpTime n ω).toReal, g ω) else 0 := by
        ext ω : 1; dsimp [jumpAtom, g]
        cases hm : N.mark n ω with
        | none => simp [(N.mark_eq_none_iff n ω).mp hm]
        | some _ => rfl
      rw [heq]
      exact Measurable.ite (measurableSet_lt (N.measurable_jumpTime n) measurable_const)
        (Measure.measurable_dirac.comp ((N.measurable_jumpTime n).ennreal_toReal.prodMk hg))
        measurable_const
    exact Measure.measurable_sum.comp (measurable_pi_iff.mpr hterm)
  · have : IsEmpty 𝒳 := not_nonempty_iff.mp h𝒳
    exact (funext N.pointMeasure_eq_zero_of_isEmpty) ▸ measurable_const

/-- Every sample path of `pointMeasure` is an integer-valued measure. -/
@[simp] theorem isIntegerValued_pointMeasure (N : MarkedPointProcess Ω 𝒳) (ω : Ω) :
    (N.pointMeasure ω).IsIntegerValued := by
  rw [pointMeasure_eq_sum_jumpAtom]
  refine Measure.IsIntegerValued.sum fun n ↦ ?_
  dsimp [jumpAtom]; cases N.mark n ω with
  | none => exact Measure.isIntegerValued_zero
  | some _ => split_ifs; exacts [Measure.isIntegerValued_dirac _, Measure.isIntegerValued_zero]

/-- `pointMeasure ω` assigns zero mass outside `(0, ∞) × 𝒳`. -/
@[simp] theorem pointMeasure_compl_Ioi_prod_univ (N : MarkedPointProcess Ω 𝒳) (ω : Ω) :
    (N.pointMeasure ω) ((Ioi (0 : ℝ) ×ˢ (univ : Set 𝒳))ᶜ) = 0 := by
  have hmeas : MeasurableSet ((Ioi (0 : ℝ) ×ˢ (univ : Set 𝒳))ᶜ) :=
    (measurableSet_Ioi.prod MeasurableSet.univ).compl
  rw [pointMeasure_eq_sum_jumpAtom, Measure.sum_apply _ hmeas]
  have hz (n : ℕ) : N.jumpAtom n ω ((Ioi (0 : ℝ) ×ˢ (univ : Set 𝒳))ᶜ) = 0 := by
    dsimp [jumpAtom]; cases N.mark n ω with
    | none => simp
    | some _ =>
      split_ifs with hlt
      · rw [Measure.dirac_apply' _ hmeas]
        simp [ENNReal.toReal_pos (N.jumpTime_ne_zero n ω) hlt.ne]
      · simp
  simp [hz]

private lemma jumpAtom_Ioc_prod_eq_zero_of_lt (N : MarkedPointProcess Ω 𝒳) {t : ℝ} {k : ℕ}
    {ω : Ω} (A : Set 𝒳) (hkt : ENNReal.ofReal t < N.jumpTime k ω) :
    N.jumpAtom k ω (Ioc 0 t ×ˢ A) = 0 := by
  dsimp [jumpAtom]; cases N.mark k ω with
  | none => simp
  | some x =>
    split_ifs with hlt
    · rcases lt_or_ge t 0 with ht | ht
      · simp [Ioc_eq_empty (by linarith : ¬ (0 : ℝ) < t)]
      · have hgt : t < (N.jumpTime k ω).toReal := by
          simpa [ENNReal.toReal_ofReal ht] using
            (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hlt.ne).mpr hkt
        have hle : Measure.dirac ((N.jumpTime k ω).toReal, x) (Ioc 0 t ×ˢ A) ≤
            Measure.dirac ((N.jumpTime k ω).toReal, x) (Ioc 0 t ×ˢ univ) :=
          measure_mono (prod_mono Subset.rfl (subset_univ A))
        have h0 : Measure.dirac ((N.jumpTime k ω).toReal, x) (Ioc 0 t ×ˢ univ) = 0 := by
          rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ)]
          simp [hgt.not_ge]
        exact le_antisymm (hle.trans_eq h0) zero_le
    · simp

private lemma jumpAtom_Ioc_prod_eq_ite (N : MarkedPointProcess Ω 𝒳) (t : ℝ) {A : Set 𝒳}
    (hA : MeasurableSet A) (k : ℕ) (ω : Ω) :
    N.jumpAtom k ω (Ioc 0 t ×ˢ A) =
      @ite _ (N.jumpTime k ω ≤ ENNReal.ofReal t ∧ N.mark k ω ∈ some '' A)
        (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) 1 0 := by
  classical
  have hmeas : MeasurableSet (Ioc 0 t ×ˢ A) := measurableSet_Ioc.prod hA
  dsimp [jumpAtom]; cases hm : N.mark k ω with
  | none => simp
  | some x =>
    have hmem_some : (some x ∈ some '' A) ↔ x ∈ A := (Option.some_injective 𝒳).mem_set_image
    by_cases hlt : N.jumpTime k ω < ⊤
    · by_cases hcond : N.jumpTime k ω ≤ ENNReal.ofReal t ∧ some x ∈ some '' A
      · simp only [hlt, ite_true, hcond, Measure.dirac_apply' _ hmeas]
        rcases le_or_gt t 0 with ht | ht
        · exact ((N.jumpTime_pos k ω).not_ge
            (by simpa [ENNReal.ofReal_of_nonpos ht] using hcond.1)).elim
        · have hin : ((N.jumpTime k ω).toReal, x) ∈ Ioc 0 t ×ˢ A :=
            ⟨⟨ENNReal.toReal_pos (N.jumpTime_ne_zero k ω) hlt.ne,
              ENNReal.toReal_le_of_le_ofReal ht.le hcond.1⟩, hmem_some.mp hcond.2⟩
          simp [hin]
      · simp only [hlt, ite_true, hcond, ite_false, Measure.dirac_apply' _ hmeas]
        have hnot : ((N.jumpTime k ω).toReal, x) ∉ Ioc 0 t ×ˢ A := fun ⟨⟨hpos, hle_t⟩, hx⟩ ↦
          hcond ⟨(ENNReal.le_ofReal_iff_toReal_le hlt.ne (hpos.le.trans hle_t)).mpr hle_t,
            hmem_some.mpr hx⟩
        simp [hnot]
    · simp only [hlt, ite_false, FunLike.coe_zero, Pi.zero_apply]
      exact (ite_eq_right_iff.mpr fun hc ↦ (hlt (hc.1.trans_lt ENNReal.ofReal_lt_top)).elim).symm

/-- Whenever `ENNReal.ofReal t < N.jumpTime M ω` and `A` is measurable, `(N.pointMeasure ω)` on
`(0, t] × A` reduces to the finite indicator sum over `k ∈ Finset.range M`. -/
theorem pointMeasure_Ioc_prod_eq_sum_range (N : MarkedPointProcess Ω 𝒳) {t : ℝ} {A : Set 𝒳}
    (hA : MeasurableSet A) {M : ℕ} {ω : Ω} (hM : ENNReal.ofReal t < N.jumpTime M ω) :
    (N.pointMeasure ω) (Ioc 0 t ×ˢ A) = ∑ k ∈ Finset.range M,
      @ite _ (N.jumpTime k ω ≤ ENNReal.ofReal t ∧ N.mark k ω ∈ some '' A)
        (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) 1 0 := by
  rw [pointMeasure_eq_sum_jumpAtom, Measure.sum_apply _ (measurableSet_Ioc.prod hA),
    tsum_eq_sum (s := Finset.range M)]
  · exact Finset.sum_congr rfl fun k _ ↦ N.jumpAtom_Ioc_prod_eq_ite t hA k ω
  · intro k hk
    exact N.jumpAtom_Ioc_prod_eq_zero_of_lt A
      (hM.trans_le (N.monotone_jumpTime ω (not_lt.mp (Finset.mem_range.not.mp hk))))

/-- Whenever `ENNReal.ofReal t < N.explosionTime ω`, `(N.pointMeasure ω) (Ioc 0 t ×ˢ A) < ⊤`. -/
theorem pointMeasure_Ioc_prod_lt_top (N : MarkedPointProcess Ω 𝒳) {t : ℝ} (A : Set 𝒳) {ω : Ω}
    (ht : ENNReal.ofReal t < N.explosionTime ω) :
    (N.pointMeasure ω) (Ioc 0 t ×ˢ A) < ⊤ := by
  classical
  obtain ⟨M, hM⟩ := N.exists_ofReal_lt_jumpTime ht
  calc (N.pointMeasure ω) (Ioc 0 t ×ˢ A)
      ≤ (N.pointMeasure ω) (Ioc 0 t ×ˢ univ) := measure_mono (prod_mono Subset.rfl (subset_univ A))
    _ = ∑ k ∈ Finset.range M,
          @ite _ (N.jumpTime k ω ≤ ENNReal.ofReal t ∧ N.mark k ω ∈ some '' (univ : Set 𝒳))
            (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) 1 0 :=
        N.pointMeasure_Ioc_prod_eq_sum_range MeasurableSet.univ hM
    _ ≤ ∑ _k ∈ Finset.range M, (1 : ℝ≥0∞) := by gcongr with k; split_ifs <;> simp
    _ = (M : ℝ≥0∞) := by simp
    _ < ⊤ := ENNReal.natCast_lt_top M

/-- For a non-explosive sample path (`N.explosionTime ω = ⊤`), every rectangle `(0, t] × A` has
finite `pointMeasure`. -/
theorem pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top (N : MarkedPointProcess Ω 𝒳)
    (t : ℝ) (A : Set 𝒳) {ω : Ω} (hexp : N.explosionTime ω = ⊤) :
    (N.pointMeasure ω) (Ioc 0 t ×ˢ A) < ⊤ :=
  N.pointMeasure_Ioc_prod_lt_top A (hexp ▸ ENNReal.ofReal_lt_top)

/-- Natural-valued counting process `⌊(N.pointMeasure ω).real (Ioc 0 t ×ˢ A)⌋₊`. -/
def countNat (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) (ω : Ω) : ℕ :=
  ⌊(N.pointMeasure ω).real (Ioc 0 t ×ˢ A)⌋₊

/-- Real-valued counting process `N(t, A) = (N.pointMeasure ω).real (Ioc 0 t ×ˢ A)`. -/
def count (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) (ω : Ω) : ℝ :=
  (N.pointMeasure ω).real (Ioc 0 t ×ˢ A)

/-- Natural-valued total counting process `N.countNat t univ ω`. -/
def totalCountNat (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (ω : Ω) : ℕ := N.countNat t univ ω

/-- Real-valued total counting process `N(t) = N.count t univ ω`. -/
def totalCount (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (ω : Ω) : ℝ := N.count t univ ω

/-- Definitional unfolding of `countNat`. -/
theorem countNat_def (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) (ω : Ω) :
    N.countNat t A ω = ⌊(N.pointMeasure ω).real (Ioc 0 t ×ˢ A)⌋₊ := by rfl

/-- Definitional unfolding of `count`. -/
theorem count_def (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) (ω : Ω) :
    N.count t A ω = (N.pointMeasure ω).real (Ioc 0 t ×ˢ A) := by rfl

/-- Definitional unfolding of `totalCountNat`. -/
theorem totalCountNat_def (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (ω : Ω) :
    N.totalCountNat t ω = N.countNat t univ ω := by rfl

/-- Definitional unfolding of `totalCount`. -/
theorem totalCount_def (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (ω : Ω) :
    N.totalCount t ω = N.count t univ ω := by rfl

/-- `N.count t A ω = 0` for `t ≤ 0`. -/
@[grind =] theorem count_of_nonpos (N : MarkedPointProcess Ω 𝒳) {t : ℝ} (ht : t ≤ 0)
    (A : Set 𝒳) (ω : Ω) : N.count t A ω = 0 := by simp [count_def, Ioc_eq_empty (not_lt.mpr ht)]

@[simp, grind =] theorem count_zero (N : MarkedPointProcess Ω 𝒳) (A : Set 𝒳) (ω : Ω) :
    N.count 0 A ω = 0 := N.count_of_nonpos le_rfl A ω

/-- `N.totalCount t ω = 0` for `t ≤ 0`. -/
@[grind =] theorem totalCount_of_nonpos (N : MarkedPointProcess Ω 𝒳) {t : ℝ} (ht : t ≤ 0)
    (ω : Ω) : N.totalCount t ω = 0 := N.count_of_nonpos ht univ ω

@[simp, grind =] theorem totalCount_zero (N : MarkedPointProcess Ω 𝒳) (ω : Ω) :
    N.totalCount 0 ω = 0 := N.totalCount_of_nonpos le_rfl ω

/-- `N.countNat t A ω = 0` for `t ≤ 0`. -/
@[grind =] theorem countNat_of_nonpos (N : MarkedPointProcess Ω 𝒳) {t : ℝ} (ht : t ≤ 0)
    (A : Set 𝒳) (ω : Ω) : N.countNat t A ω = 0 := by
  simp [countNat_def, Ioc_eq_empty (not_lt.mpr ht)]

@[simp, grind =] theorem countNat_zero (N : MarkedPointProcess Ω 𝒳) (A : Set 𝒳) (ω : Ω) :
    N.countNat 0 A ω = 0 := N.countNat_of_nonpos le_rfl A ω

/-- `N.totalCountNat t ω = 0` for `t ≤ 0`. -/
@[grind =] theorem totalCountNat_of_nonpos (N : MarkedPointProcess Ω 𝒳) {t : ℝ} (ht : t ≤ 0)
    (ω : Ω) : N.totalCountNat t ω = 0 := N.countNat_of_nonpos ht univ ω

@[simp, grind =] theorem totalCountNat_zero (N : MarkedPointProcess Ω 𝒳) (ω : Ω) :
    N.totalCountNat 0 ω = 0 := N.totalCountNat_of_nonpos le_rfl ω

/-- Nonnegativity of `count`. -/
theorem count_nonneg (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) (ω : Ω) :
    0 ≤ N.count t A ω := by rw [N.count_def]; exact measureReal_nonneg

/-- Nonnegativity of `totalCount`. -/
theorem totalCount_nonneg (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (ω : Ω) :
    0 ≤ N.totalCount t ω := by rw [N.totalCount_def]; exact measureReal_nonneg

private lemma pointMeasure_Ioc_prod_eq_natCast_countNat_of_lt_explosionTime
    (N : MarkedPointProcess Ω 𝒳) {t : ℝ} (A : Set 𝒳) {ω : Ω}
    (ht : ENNReal.ofReal t < N.explosionTime ω) :
    (N.pointMeasure ω) (Ioc 0 t ×ˢ A) = (N.countNat t A ω : ℝ≥0∞) := by
  have hfin : (N.pointMeasure ω) (Ioc 0 t ×ˢ A) < ⊤ := N.pointMeasure_Ioc_prod_lt_top A ht
  rw [← measure_toMeasurable (Ioc 0 t ×ˢ A)] at hfin
  obtain ⟨m, hm⟩ := (N.isIntegerValued_pointMeasure ω).exists_eq_natCast
    (measurableSet_toMeasurable _ _) hfin
  rw [measure_toMeasurable] at hm
  have hfloor : N.countNat t A ω = m := by simp [countNat_def, measureReal_def, hm]
  rw [hm, hfloor]

/-- When `ENNReal.ofReal t < N.explosionTime ω`, `(N.countNat t A ω : ℝ) = N.count t A ω`. -/
theorem natCast_countNat_eq_count_of_lt_explosionTime (N : MarkedPointProcess Ω 𝒳)
    {t : ℝ} (A : Set 𝒳) {ω : Ω} (ht : ENNReal.ofReal t < N.explosionTime ω) :
    (N.countNat t A ω : ℝ) = N.count t A ω := by
  have hm := N.pointMeasure_Ioc_prod_eq_natCast_countNat_of_lt_explosionTime A ht
  simp [count_def, measureReal_def, hm]

/-- When `N.explosionTime ω = ⊤`, `(N.countNat t A ω : ℝ) = N.count t A ω`. -/
theorem natCast_countNat_eq_count (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) {ω : Ω}
    (hexp : N.explosionTime ω = ⊤) : (N.countNat t A ω : ℝ) = N.count t A ω :=
  N.natCast_countNat_eq_count_of_lt_explosionTime A (hexp ▸ ENNReal.ofReal_lt_top)

/-- When `N.explosionTime ω = ⊤`, `(N.totalCountNat t ω : ℝ) = N.totalCount t ω`. -/
theorem natCast_totalCountNat_eq_totalCount (N : MarkedPointProcess Ω 𝒳) (t : ℝ) {ω : Ω}
    (hexp : N.explosionTime ω = ⊤) : (N.totalCountNat t ω : ℝ) = N.totalCount t ω :=
  N.natCast_countNat_eq_count t univ hexp

/-- Infinite series representation `N(t, A) = ∑' n, if T_n ≤ t ∧ X_n ∈ A then 1 else 0` when
`N.explosionTime ω = ⊤` and `A` is measurable. -/
theorem count_eq_tsum (N : MarkedPointProcess Ω 𝒳) (t : ℝ) {A : Set 𝒳} (hA : MeasurableSet A)
    {ω : Ω} (hexp : N.explosionTime ω = ⊤) :
    N.count t A ω = ∑' n : ℕ,
      @ite _ (N.jumpTime n ω ≤ ENNReal.ofReal t ∧ N.mark n ω ∈ some '' A)
        (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) (1 : ℝ) 0 := by
  classical
  obtain ⟨M, hM⟩ := N.exists_ofReal_lt_jumpTime_of_explosionTime_eq_top t hexp
  have hzero (k : ℕ) (hk : k ∉ Finset.range M) :
      (@ite _ (N.jumpTime k ω ≤ ENNReal.ofReal t ∧ N.mark k ω ∈ some '' A)
        (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) (1 : ℝ) 0) = 0 := by
    have hgt : ENNReal.ofReal t < N.jumpTime k ω :=
      hM.trans_le (N.monotone_jumpTime ω (not_lt.mp (Finset.mem_range.not.mp hk)))
    exact ite_eq_right_iff.mpr fun hc ↦ (hgt.not_ge hc.1).elim
  rw [tsum_eq_sum hzero, count_def, measureReal_def, N.pointMeasure_Ioc_prod_eq_sum_range hA hM,
    ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
  · intro k _; split_ifs <;> simp

/-- Time monotonicity of `count` when `ENNReal.ofReal t < N.explosionTime ω`. -/
theorem count_mono_time_of_lt_explosionTime (N : MarkedPointProcess Ω 𝒳) {s t : ℝ} (hst : s ≤ t)
    (A : Set 𝒳) {ω : Ω} (ht : ENNReal.ofReal t < N.explosionTime ω) :
    N.count s A ω ≤ N.count t A ω :=
  measureReal_mono (prod_mono (Ioc_subset_Ioc_right hst) Subset.rfl)
    (N.pointMeasure_Ioc_prod_lt_top A ht).ne

/-- Time monotonicity of `count` along non-explosive sample paths (`N.explosionTime ω = ⊤`). -/
theorem count_mono_time (N : MarkedPointProcess Ω 𝒳) {s t : ℝ} (hst : s ≤ t) (A : Set 𝒳)
    {ω : Ω} (hexp : N.explosionTime ω = ⊤) : N.count s A ω ≤ N.count t A ω :=
  N.count_mono_time_of_lt_explosionTime hst A (hexp ▸ ENNReal.ofReal_lt_top)

/-- Time monotonicity of `countNat` along non-explosive sample paths
(`N.explosionTime ω = ⊤`). -/
theorem countNat_mono_time (N : MarkedPointProcess Ω 𝒳) {s t : ℝ} (hst : s ≤ t) (A : Set 𝒳)
    {ω : Ω} (hexp : N.explosionTime ω = ⊤) : N.countNat s A ω ≤ N.countNat t A ω :=
  Nat.floor_mono (N.count_mono_time hst A hexp)

/-- Set monotonicity `N.count t A ω ≤ N.totalCount t ω` when `N.explosionTime ω = ⊤`. -/
theorem count_le_totalCount (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) {ω : Ω}
    (hexp : N.explosionTime ω = ⊤) : N.count t A ω ≤ N.totalCount t ω :=
  measureReal_mono (prod_mono Subset.rfl (subset_univ A))
    (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top t univ hexp).ne

/-- Measurability of `ω ↦ N.count t A ω` for measurable `A`. -/
@[fun_prop] theorem measurable_count (N : MarkedPointProcess Ω 𝒳) (t : ℝ) {A : Set 𝒳}
    (hA : MeasurableSet A) : Measurable (N.count t A) :=
  ((Measure.measurable_coe (measurableSet_Ioc.prod hA)).comp
    N.measurable_pointMeasure).ennreal_toReal

/-- Measurability of `ω ↦ N.countNat t A ω` for measurable `A`. -/
@[fun_prop] theorem measurable_countNat (N : MarkedPointProcess Ω 𝒳) (t : ℝ) {A : Set 𝒳}
    (hA : MeasurableSet A) : Measurable (N.countNat t A) := (N.measurable_count t hA).nat_floor

/-- Measurability of `N.totalCount t`. -/
@[fun_prop] theorem measurable_totalCount (N : MarkedPointProcess Ω 𝒳) (t : ℝ) :
    Measurable (N.totalCount t) := N.measurable_count t MeasurableSet.univ

/-- Measurability of `N.totalCountNat t`. -/
@[fun_prop] theorem measurable_totalCountNat (N : MarkedPointProcess Ω 𝒳) (t : ℝ) :
    Measurable (N.totalCountNat t) := N.measurable_countNat t MeasurableSet.univ

/-- Sample-path right-continuity `ContinuousWithinAt (fun s ↦ N.count s A ω) (Ici t) t` when
`N.explosionTime ω = ⊤`. -/
theorem continuousWithinAt_Ici_count (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) {ω : Ω}
    (hexp : N.explosionTime ω = ⊤) :
    ContinuousWithinAt (fun s ↦ N.count s A ω) (Ici t) t := by
  classical
  let U : ℝ := max t 0 + 1
  obtain ⟨M, hM⟩ := N.exists_ofReal_lt_jumpTime_of_explosionTime_eq_top U hexp
  have hsum (s : ℝ) (hsU : s ≤ U) :
      (N.pointMeasure ω) (Ioc 0 s ×ˢ A) = ∑ k ∈ Finset.range M, N.jumpAtom k ω (Ioc 0 s ×ˢ A) := by
    rw [pointMeasure_eq_sum_jumpAtom, Measure.sum_apply_of_countable,
      tsum_eq_sum (s := Finset.range M)]
    intro k hk
    exact N.jumpAtom_Ioc_prod_eq_zero_of_lt A ((ENNReal.ofReal_le_ofReal hsU).trans_lt
      (hM.trans_le (N.monotone_jumpTime ω (not_lt.mp (Finset.mem_range.not.mp hk)))))
  have hterm_ev (k : ℕ) : ∀ᶠ s in 𝓝[≥] t,
      N.jumpAtom k ω (Ioc 0 s ×ˢ A) = N.jumpAtom k ω (Ioc 0 t ×ˢ A) := by
    dsimp [jumpAtom]; cases N.mark k ω with
    | none => exact Eventually.of_forall fun _ ↦ rfl
    | some x =>
      split_ifs with hlt
      · let τ : ℝ := (N.jumpTime k ω).toReal
        have hτ_pos : 0 < τ := ENNReal.toReal_pos (N.jumpTime_ne_zero k ω) hlt.ne
        have hconst (s : ℝ) (hτs : τ ≤ s) :
            Measure.dirac (τ, x) (Ioc 0 s ×ˢ A) = Measure.dirac (τ, x) ({τ} ×ˢ A) := by
          have hsub1 : {τ} ×ˢ A ⊆ Ioc 0 s ×ˢ A :=
            prod_mono (singleton_subset_iff.mpr ⟨hτ_pos, hτs⟩) Subset.rfl
          have hsub2 : Ioc 0 s ×ˢ A ⊆ ({τ} ×ˢ A) ∪ ({τ}ᶜ ×ˢ (univ : Set 𝒳)) :=
            fun ⟨r, y⟩ ⟨_, hy⟩ ↦
              if hrτ : r = τ then Or.inl ⟨hrτ, hy⟩ else Or.inr ⟨hrτ, trivial⟩
          have hnull : Measure.dirac (τ, x) ({τ}ᶜ ×ˢ (univ : Set 𝒳)) = 0 := by
            rw [Measure.dirac_apply' _ (((measurableSet_singleton τ).compl).prod .univ)]; simp
          exact le_antisymm
            ((measure_mono hsub2).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero])))
            (measure_mono hsub1)
        rcases le_or_gt τ t with hτt | htτ
        · filter_upwards [self_mem_nhdsWithin] with s hs
          rw [hconst s (hτt.trans hs), hconst t hτt]
        · have hzero (s : ℝ) (hsτ : s < τ) : Measure.dirac (τ, x) (Ioc 0 s ×ˢ A) = 0 := by
            have hle : Measure.dirac (τ, x) (Ioc 0 s ×ˢ A) ≤
                Measure.dirac (τ, x) (Ioc 0 s ×ˢ univ) :=
              measure_mono (prod_mono Subset.rfl (subset_univ A))
            have h0 : Measure.dirac (τ, x) (Ioc 0 s ×ˢ univ) = 0 := by
              rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ)]
              simp [hsτ.not_ge]
            exact le_antisymm (hle.trans_eq h0) zero_le
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htτ)] with s hs
          rw [hzero s hs, hzero t htτ]
      · exact Eventually.of_forall fun _ ↦ rfl
  have htU : t < U := by dsimp [U]; linarith [le_max_left t 0]
  have hev_all : (fun _ : ℝ ↦ N.count t A ω) =ᶠ[𝓝[≥] t] (fun s ↦ N.count s A ω) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htU),
      (eventually_all_finset (Finset.range M)).mpr fun k _ ↦ hterm_ev k] with s hsU hs_eq
    simp only [count_def, measureReal_def, hsum s hsU.le, hsum t htU.le]
    exact congrArg ENNReal.toReal (Finset.sum_congr rfl fun k hk ↦ (hs_eq k hk).symm)
  exact tendsto_const_nhds.congr' hev_all

/-- For `N.explosionTime ω = ⊤`, `N.jumpTime k ω ≤ ENNReal.ofReal t` holds if and only if
`k < N.totalCountNat t ω`. -/
theorem jumpTime_le_ofReal_iff_lt_totalCountNat (N : MarkedPointProcess Ω 𝒳) (t : ℝ)
    {ω : Ω} (hexp : N.explosionTime ω = ⊤) (k : ℕ) :
    N.jumpTime k ω ≤ ENNReal.ofReal t ↔ k < N.totalCountNat t ω := by
  classical
  obtain ⟨M, hM⟩ := N.exists_ofReal_lt_jumpTime_of_explosionTime_eq_top t hexp
  let S : Finset ℕ := (Finset.range M).filter fun j ↦ N.jumpTime j ω ≤ ENNReal.ofReal t
  have hmem_S (j : ℕ) : j ∈ S ↔ N.jumpTime j ω ≤ ENNReal.ofReal t := by
    simp only [S, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hj ↦ by_contra fun hnot ↦
      (hM.trans_le (N.monotone_jumpTime ω (not_lt.mp hnot))).not_ge hj
  have hdown {i j : ℕ} (hij : i ≤ j) (hj : j ∈ S) : i ∈ S :=
    (hmem_S i).mpr ((N.monotone_jumpTime ω hij).trans ((hmem_S j).mp hj))
  have hcard : N.totalCountNat t ω = S.card := by
    have hpm := N.pointMeasure_Ioc_prod_eq_sum_range MeasurableSet.univ hM
    have hcond (j : ℕ) :
        (N.jumpTime j ω ≤ ENNReal.ofReal t ∧ N.mark j ω ∈ some '' (univ : Set 𝒳)) ↔
          N.jumpTime j ω ≤ ENNReal.ofReal t := by
      refine ⟨And.left, fun hj ↦ ⟨hj, ?_⟩⟩
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp
        ((N.mark_ne_none_iff j ω).mpr (hj.trans_lt ENNReal.ofReal_lt_top))
      exact ⟨x, trivial, hx.symm⟩
    have hsum_card : (N.pointMeasure ω) (Ioc 0 t ×ˢ univ) = (S.card : ℝ≥0∞) := by
      rw [hpm]; simp_rw [hcond, S, Finset.card_filter]; push_cast; rfl
    have hnt := N.pointMeasure_Ioc_prod_eq_natCast_countNat_of_lt_explosionTime univ
      (t := t) (hexp ▸ ENNReal.ofReal_lt_top)
    exact Nat.cast_injective (R := ℝ≥0∞) (hnt.symm.trans hsum_card)
  have hS_eq : S = Finset.range S.card := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) (by simp)
    by_contra hiS
    have hsub : S ⊆ Finset.range i := fun j hj ↦
      Finset.mem_range.mpr (by_contra fun hji ↦ hiS (hdown (not_lt.mp hji) hj))
    exact (Finset.mem_range.mp hi).not_ge
      ((Finset.card_le_card hsub).trans_eq (Finset.card_range i))
  have hmem_range : k ∈ S ↔ k < S.card := by
    conv_lhs => rw [hS_eq]
    exact Finset.mem_range
  rw [← hmem_S, hcard, hmem_range]

/-- Finite-sum decomposition of `(N.pointMeasure ω).restrict (Ioc 0 t ×ˢ univ)` for `0 ≤ t` and
non-explosive `ω`. -/
theorem restrict_Ioc_prod_univ_eq_sum_range (N : MarkedPointProcess Ω 𝒳) {t : ℝ}
    (ht : 0 ≤ t) {ω : Ω} (hexp : N.explosionTime ω = ⊤) :
    (N.pointMeasure ω).restrict (Ioc 0 t ×ˢ univ) =
      ∑ k ∈ Finset.range (N.totalCountNat t ω),
        (N.mark k ω).elim 0 fun x ↦ Measure.dirac ((N.jumpTime k ω).toReal, x) := by
  classical
  ext s hs
  rw [Measure.restrict_apply hs, pointMeasure_eq_sum_jumpAtom,
    Measure.sum_apply _ (hs.inter (measurableSet_Ioc.prod MeasurableSet.univ)),
    FunLike.coe_sum, Finset.sum_apply, tsum_eq_sum (s := Finset.range (N.totalCountNat t ω))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : N.jumpTime k ω ≤ ENNReal.ofReal t :=
      (N.jumpTime_le_ofReal_iff_lt_totalCountNat t hexp k).mpr (Finset.mem_range.mp hk)
    have hk_lt : N.jumpTime k ω < ⊤ := hk_le.trans_lt ENNReal.ofReal_lt_top
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp ((N.mark_ne_none_iff k ω).mpr hk_lt)
    have hin_Ioc : ((N.jumpTime k ω).toReal, x) ∈ Ioc 0 t ×ˢ (univ : Set 𝒳) :=
      ⟨⟨ENNReal.toReal_pos (N.jumpTime_ne_zero k ω) hk_lt.ne,
        ENNReal.toReal_le_of_le_ofReal ht hk_le⟩, trivial⟩
    dsimp [jumpAtom]; rw [hx]
    simp only [hk_lt, ite_true,
      Measure.dirac_apply' _ (hs.inter (measurableSet_Ioc.prod MeasurableSet.univ)),
      Measure.dirac_apply' _ hs, Option.elim_some]
    by_cases hxs : ((N.jumpTime k ω).toReal, x) ∈ s <;> simp [hxs, hin_Ioc]
  · intro k hk
    have hgt : ENNReal.ofReal t < N.jumpTime k ω :=
      lt_of_not_ge ((N.jumpTime_le_ofReal_iff_lt_totalCountNat t hexp k).not.mpr
        (Finset.mem_range.not.mp hk))
    exact le_antisymm ((measure_mono inter_subset_right).trans_eq
      (N.jumpAtom_Ioc_prod_eq_zero_of_lt univ hgt)) zero_le

/-- Finite-sum decomposition of `(N.pointMeasure ω).restrict (Ioo 0 s ×ˢ univ)` for `0 ≤ s ≤ T`
and non-explosive `ω`. -/
theorem restrict_Ioo_prod_univ_eq_sum_range_of_le (N : MarkedPointProcess Ω 𝒳) {s T : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) {ω : Ω} (hexp : N.explosionTime ω = ⊤) :
    (N.pointMeasure ω).restrict (Ioo 0 s ×ˢ univ) =
      ∑ k ∈ Finset.range (N.totalCountNat T ω),
        if (N.jumpTime k ω).toReal < s then
          (N.mark k ω).elim 0 fun x ↦ Measure.dirac ((N.jumpTime k ω).toReal, x)
        else 0 := by
  classical
  have hT : 0 ≤ T := hs.trans hsT
  have hsub : Ioo 0 s ×ˢ (univ : Set 𝒳) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hsT)) Subset.rfl
  rw [show (N.pointMeasure ω).restrict (Ioo 0 s ×ˢ univ) =
      ((N.pointMeasure ω).restrict (Ioc 0 T ×ˢ univ)).restrict (Ioo 0 s ×ˢ univ) by
    rw [Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
      inter_eq_self_of_subset_left hsub],
    N.restrict_Ioc_prod_univ_eq_sum_range hT hexp]
  ext E hE
  rw [Measure.restrict_apply hE, FunLike.coe_sum, FunLike.coe_sum,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : N.jumpTime k ω ≤ ENNReal.ofReal T :=
    (N.jumpTime_le_ofReal_iff_lt_totalCountNat T hexp k).mpr (Finset.mem_range.mp hk)
  have hk_lt : N.jumpTime k ω < ⊤ := hk_le.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp ((N.mark_ne_none_iff k ω).mpr hk_lt)
  have hpos : 0 < (N.jumpTime k ω).toReal :=
    ENNReal.toReal_pos (N.jumpTime_ne_zero k ω) hk_lt.ne
  rw [hx]; simp only [Option.elim_some]
  split_ifs with hlt_s
  · simp only [Measure.dirac_apply' _ (hE.inter (measurableSet_Ioo.prod MeasurableSet.univ)),
      Measure.dirac_apply' _ hE]
    by_cases hxE : ((N.jumpTime k ω).toReal, x) ∈ E <;> simp [hxE, hpos, hlt_s]
  · have hnot : ((N.jumpTime k ω).toReal, x) ∉ E ∩ (Ioo 0 s ×ˢ univ) := fun hm ↦ hlt_s hm.2.1.2
    simp [Measure.dirac_apply' _ (hE.inter (measurableSet_Ioo.prod MeasurableSet.univ)), hnot]

/-- Finite-sum evaluation of `∫ p in Ioc 0 t ×ˢ univ, h p ∂(N.pointMeasure ω)` for measurable
`h`, `0 ≤ t`, and non-explosive `ω`. -/
theorem setIntegral_Ioc_pointMeasure_eq_sum_range (N : MarkedPointProcess Ω 𝒳) {t : ℝ}
    (ht : 0 ≤ t) {h : ℝ × 𝒳 → ℝ} (hh : Measurable h) {ω : Ω} (hexp : N.explosionTime ω = ⊤) :
    ∫ p in Ioc 0 t ×ˢ univ, h p ∂(N.pointMeasure ω) =
      ∑ k ∈ Finset.range (N.totalCountNat t ω),
        (N.mark k ω).elim 0 fun x ↦ h ((N.jumpTime k ω).toReal, x) := by
  rw [N.restrict_Ioc_prod_univ_eq_sum_range ht hexp, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases N.mark k ω with
    | none => simp
    | some _ => simp [integral_dirac' h _ hh.stronglyMeasurable]
  · intro k _
    cases N.mark k ω with
    | none => simp
    | some _ => exact integrable_dirac' hh.stronglyMeasurable (by simp)

end Basic

end MarkedPointProcess

end Papers.arxiv_2510_24293
