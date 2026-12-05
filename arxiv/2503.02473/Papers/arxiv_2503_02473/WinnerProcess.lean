module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youri Davydov, Vladimir Rotar, "Point
   Process Approach to the Winner Problem", arXiv:2503.02473, https://arxiv.org/abs/2503.02473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.02473/README.md.
-/

public import Papers.arxiv_2503_02473.Basic
public import PaperLib.Probability.SkorokhodSpace.UnitInterval
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.SkorokhodSpace.Cylindrical
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Basic.Real.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite

/-!
# Argmaxima, Maxima, and Ladder Functionals

This module formalizes the finite-sample and point-process functionals from Section 3 of
Davydov–Rotar (`arXiv:2503.02473`): discrete maxima and argmaxima (`maxFin`, `argmaxFinIdx`,
`argmaxFin`), the functionals $M : \mathbb{K} \to \mathbb{R}_+$, $A : \mathbb{K} \to [0, 1]$,
and time-reversed càdlàg ladder process $L : \mathbb{K} \to \mathcal{D}[0, 1]$ on
`LocallyFiniteMeasure (I × RPlus)`, threshold characterizations and Borel measurability of
$M, A, L$, agreement with discrete samples on empirical configurations, and piecewise-linear
homeomorphic time changes `bumpTimeChange` in `ProbabilityTheory.TimeChange01` used in
`LadderContinuity`.

## Main declarations

- `Papers.«arxiv-2503.02473».RPlus.instLinearOrder`, `Papers.«arxiv-2503.02473».maxFin`,
  `Papers.«arxiv-2503.02473».argmaxFinIdx`, `Papers.«arxiv-2503.02473».argmaxFin`: total order on
  $\mathbb{R}_+ = (0, \infty]$ and discrete finite-sample maximum and argmax on `Fin n → RPlus`.
- `Papers.«arxiv-2503.02473».maxVal`, `Papers.«arxiv-2503.02473».maxFunctional`,
  `Papers.«arxiv-2503.02473».argmaxFunctional`: functionals $M : \mathbb{K} \to \mathbb{R}_+$
  and $A : \mathbb{K} \to [0, 1]$ on `LocallyFiniteMeasure (I × RPlus)` with threshold
  characterizations (`le_maxVal_iff`, `le_argmaxFunctional_iff`).
- `Papers.«arxiv-2503.02473».revI`, `Papers.«arxiv-2503.02473».ladderStep`,
  `Papers.«arxiv-2503.02473».isCadlagOnIcc_ladderStep_of_top_lt`,
  `Papers.«arxiv-2503.02473».ladderFunctional`: time-reversal $u \mapsto 1 - u$, ladder height
  $L(\kappa)(1 - u)$, càdlàg verification, and $L : \mathbb{K} \to \mathcal{D}[0, 1]$ valued in
  `ProbabilityTheory.SkorokhodD01`.
- `Papers.«arxiv-2503.02473».measurable_maxFunctional`,
  `Papers.«arxiv-2503.02473».measurable_argmaxFunctional`,
  `Papers.«arxiv-2503.02473».measurable_ladderFunctional`: Borel measurability of $M, A, L$.
- `Papers.«arxiv-2503.02473».empiricalSample`,
  `Papers.«arxiv-2503.02473».maxFunctional_empiricalPointProcess`,
  `Papers.«arxiv-2503.02473».argmaxFunctional_empiricalPointProcess`: coincidence of $M$ and $A$
  with `maxFin` and `argmaxFin` on empirical point configurations.
- `Papers.«arxiv-2503.02473».bumpReal`, `Papers.«arxiv-2503.02473».bumpTimeChange`:
  piecewise-linear `TimeChange01` deformations supported on $[a, b] \subseteq [0, 1]$.

## Source correspondence

- `main.tex` (Section 3, lines 277–300):
  - Discrete maxima and argmaxima: `maxFin`, `argmaxFinIdx`, `argmaxFin`.
  - Functionals $M, A, L$ (`main.tex:289-299`): `maxVal`, `maxFunctional`, `argmaxFunctional`,
    `ladderStep`, `isCadlagOnIcc_ladderStep_of_top_lt`, `ladderFunctional`,
    `measurable_maxFunctional`, `measurable_argmaxFunctional`, `measurable_ladderFunctional`.
  - Empirical point-process agreement: `maxFunctional_empiricalPointProcess`,
    `argmaxFunctional_empiricalPointProcess`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

/-! ### 1. Order structure on `RPlus` and finite-sample functionals -/

section FiniteSample

/-- Total order on `RPlus` induced by `RPlus.val : RPlus → ℝ≥0∞`. -/
noncomputable instance RPlus.instLinearOrder : LinearOrder RPlus :=
  LinearOrder.lift' RPlus.val fun _ _ h ↦ RPlus.ext h

@[simp, grind =]
theorem RPlus.le_iff_val_le {x y : RPlus} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp, grind =]
theorem RPlus.lt_iff_val_lt {x y : RPlus} : x < y ↔ x.val < y.val := Iff.rfl

theorem RPlus.le_top (x : RPlus) : x ≤ RPlus.top := OrderTop.le_top x.val

theorem RPlus.ofReal_le_ofReal_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RPlus.ofReal ha ≤ RPlus.ofReal hb ↔ a ≤ b :=
  ENNReal.ofReal_le_ofReal_iff hb.le

theorem RPlus.ofReal_lt_ofReal_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RPlus.ofReal ha < RPlus.ofReal hb ↔ a < b :=
  ENNReal.ofReal_lt_ofReal_iff hb

/-- Discrete sample maximum $\max_{j \le n} x_j$ for `0 < n` and `x : Fin n → RPlus`. -/
def maxFin {n : ℕ} (hn : 0 < n) (x : Fin n → RPlus) : RPlus :=
  (Finset.univ.image x).max' (Finset.Nonempty.image ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _)

theorem le_maxFin {n : ℕ} (hn : 0 < n) (x : Fin n → RPlus) (j : Fin n) :
    x j ≤ maxFin hn x :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

theorem maxFin_le_iff {n : ℕ} (hn : 0 < n) (x : Fin n → RPlus) (y : RPlus) :
    maxFin hn x ≤ y ↔ ∀ j : Fin n, x j ≤ y := by
  simp only [maxFin, Finset.max'_le_iff, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]

theorem exists_eq_maxFin {n : ℕ} (hn : 0 < n) (x : Fin n → RPlus) :
    ∃ j : Fin n, x j = maxFin hn x := by
  have hmem : maxFin hn x ∈ Finset.univ.image x := Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

/-- First index $j \in \{0, \dots, n - 1\}$ achieving `maxFin hn x`. -/
def argmaxFinIdx {n : ℕ} (hn : 0 < n) (x : Fin n → RPlus) : Fin n :=
  (Finset.univ.filter fun j : Fin n ↦ x j = maxFin hn x).min' (by
    obtain ⟨j, hj⟩ := exists_eq_maxFin hn x
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

theorem apply_argmaxFinIdx {n : ℕ} (hn : 0 < n) (x : Fin n → RPlus) :
    x (argmaxFinIdx hn x) = maxFin hn x := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun j : Fin n ↦ x j = maxFin hn x) (by
    obtain ⟨j, hj⟩ := exists_eq_maxFin hn x
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

theorem argmaxFinIdx_eq_of_injective {n : ℕ} (hn : 0 < n) {x : Fin n → RPlus}
    (hx : Injective x) {j : Fin n} (hj : x j = maxFin hn x) :
    argmaxFinIdx hn x = j :=
  hx ((apply_argmaxFinIdx hn x).trans hj.symm)

/-- Discrete sample argmax $\mathrm{argmax}_{j \le n} x_j \in [0, 1]$ on the grid $j/n$. -/
def argmaxFin {n : ℕ} (hn : 0 < n) (x : Fin n → RPlus) : I :=
  gridPoint n (argmaxFinIdx hn x)

theorem argmaxFin_def {n : ℕ} (hn : 0 < n) (x : Fin n → RPlus) :
    argmaxFin hn x = gridPoint n (argmaxFinIdx hn x) := rfl

end FiniteSample

/-! ### 2. Functionals `M`, `A`, and `L` on `LocallyFiniteMeasure (I × RPlus)` -/

section Functionals

open RPlus

private lemma isCompact_setOf_le_val {v : ℝ≥0∞} (hv : 0 < v) :
    IsCompact { y : RPlus | v ≤ y.val } := by
  by_cases htop : v = ⊤
  · subst htop
    have heq : { y : RPlus | (⊤ : ℝ≥0∞) ≤ y.val } = {RPlus.top} := by
      ext y; simp [RPlus.ext_iff]
    rw [heq]
    exact isCompact_singleton
  · have hr : 0 < v.toReal := ENNReal.toReal_pos hv.ne' htop
    have heq : { y : RPlus | v ≤ y.val } = tailSet v.toReal hr := by
      ext y; simp [tailSet, ENNReal.ofReal_toReal htop]
    rw [heq]
    exact isCompact_tailSet hr

private lemma isClosed_setOf_le_val (v : ℝ≥0∞) : IsClosed { y : RPlus | v ≤ y.val } := by
  by_cases hv : 0 < v
  · exact (isCompact_setOf_le_val hv).isClosed
  · have hv0 : v = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hv)
    subst hv0
    have heq : { y : RPlus | (0 : ℝ≥0∞) ≤ y.val } = Set.univ := by ext y; simp
    rw [heq]; exact isClosed_univ

private lemma measurableSet_setOf_le_val (v : ℝ≥0∞) :
    MeasurableSet { y : RPlus | v ≤ y.val } :=
  (isClosed_setOf_le_val v).measurableSet

private lemma isCompact_Ici_prod_setOf_le_val (t : I) {v : ℝ≥0∞} (hv : 0 < v) :
    IsCompact (Set.Ici t ×ˢ { y : RPlus | v ≤ y.val }) :=
  IsCompact.prod isClosed_Ici.isCompact (isCompact_setOf_le_val hv)

private lemma measurableSet_Ici_prod_setOf_le_val (t : I) (v : ℝ≥0∞) :
    MeasurableSet (Set.Ici t ×ˢ { y : RPlus | v ≤ y.val }) :=
  measurableSet_Ici.prod (measurableSet_setOf_le_val v)

/-- Thresholded supremum value $M(\kappa) \in [0, \infty]$ for a locally finite measure $\kappa$ on
$[0, 1] \times \mathbb{R}_+$. -/
def maxVal (κ : LocallyFiniteMeasure (I × RPlus)) : ℝ≥0∞ :=
  sSup { v : ℝ≥0∞ | 0 < v ∧
    1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.univ ×ˢ { y : RPlus | v ≤ y.val }) }

theorem maxVal_def (κ : LocallyFiniteMeasure (I × RPlus)) :
    maxVal κ = sSup { v : ℝ≥0∞ | 0 < v ∧
      1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.univ ×ˢ { y : RPlus | v ≤ y.val }) } :=
  rfl

/-- Maximum functional $M : \mathbb{K} \to \mathbb{R}_+$ (`\eqref{M}`), taking the fixed sentinel
`RPlus.ofReal 1` when `maxVal κ = 0`. -/
def maxFunctional (κ : LocallyFiniteMeasure (I × RPlus)) : RPlus :=
  if h : 0 < maxVal κ then ⟨maxVal κ, h⟩ else RPlus.ofReal zero_lt_one

theorem maxFunctional_of_pos {κ : LocallyFiniteMeasure (I × RPlus)} (h : 0 < maxVal κ) :
    maxFunctional κ = ⟨maxVal κ, h⟩ := by
  dsimp only [maxFunctional]; split_ifs; rfl

theorem maxFunctional_of_eq_zero {κ : LocallyFiniteMeasure (I × RPlus)} (h : maxVal κ = 0) :
    maxFunctional κ = RPlus.ofReal zero_lt_one := by
  dsimp only [maxFunctional]; split_ifs with hp
  · exact absurd h hp.ne'
  · rfl

/-- Argmax functional $A : \mathbb{K} \to [0, 1]$ (`\eqref{A}`), returning `0` when the
thresholded superlevel set is empty. -/
def argmaxFunctional (κ : LocallyFiniteMeasure (I × RPlus)) : I :=
  sSup { t : I | 1 / 4 ≤ (κ : Measure (I × RPlus))
    (Set.Ici t ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val }) }

theorem argmaxFunctional_def (κ : LocallyFiniteMeasure (I × RPlus)) :
    argmaxFunctional κ =
      sSup { t : I | 1 / 4 ≤ (κ : Measure (I × RPlus))
        (Set.Ici t ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val }) } :=
  rfl

/-- Time-reversal involution $u \mapsto 1 - u$ on `[0, 1]`. -/
def revI (u : I) : I :=
  ⟨1 - (u : ℝ), sub_nonneg.mpr u.2.2, sub_le_self 1 u.2.1⟩

@[simp, grind =]
theorem revI_apply (u : I) : (revI u : ℝ) = 1 - (u : ℝ) := rfl

@[simp, grind =]
theorem revI_revI (u : I) : revI (revI u) = u := by
  ext; simp

@[simp]
theorem revI_zero : revI 0 = 1 := by ext; simp

@[simp]
theorem revI_one : revI 1 = 0 := by ext; simp

theorem revI_le_revI_iff {u v : I} : revI u ≤ revI v ↔ v ≤ u := by
  constructor <;> intro h
  · have h1 : (revI u : ℝ) ≤ (revI v : ℝ) := h
    rw [revI_apply, revI_apply] at h1
    exact Subtype.coe_le_coe.mp (by linarith)
  · have h1 : (v : ℝ) ≤ (u : ℝ) := h
    exact Subtype.coe_le_coe.mp (by simp only [revI_apply]; linarith)

theorem revI_lt_revI_iff {u v : I} : revI u < revI v ↔ v < u := by
  constructor <;> intro h
  · have h1 : (revI u : ℝ) < (revI v : ℝ) := h
    rw [revI_apply, revI_apply] at h1
    exact Subtype.coe_lt_coe.mp (by linarith)
  · have h1 : (v : ℝ) < (u : ℝ) := h
    exact Subtype.coe_lt_coe.mp (by simp only [revI_apply]; linarith)

/-- Time-reversed ladder height $L(\kappa)(1 - u)$ for $u \in [0, 1]$. -/
def ladderStep (κ : LocallyFiniteMeasure (I × RPlus)) (u : I) : ℝ :=
  sSup { r : ℝ | ∃ hr : 0 < r,
    1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet r hr) }

theorem ladderStep_def (κ : LocallyFiniteMeasure (I × RPlus)) (u : I) :
    ladderStep κ u = sSup { r : ℝ | ∃ hr : 0 < r,
      1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet r hr) } :=
  rfl

theorem ladderStep_nonneg (κ : LocallyFiniteMeasure (I × RPlus)) (u : I) :
    0 ≤ ladderStep κ u :=
  Real.sSup_nonneg fun _ ⟨hr, _⟩ ↦ hr.le

private def leftApproxI (t : I) (n : ℕ) : I :=
  ⟨max 0 ((t : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹), le_max_left _ _,
    max_le zero_le_one ((sub_le_self (t : ℝ) (by positivity)).trans t.2.2)⟩

private lemma leftApproxI_coe (t : I) (n : ℕ) :
    (leftApproxI t n : ℝ) = max 0 ((t : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹) := rfl

private lemma leftApproxI_le (t : I) (n : ℕ) : leftApproxI t n ≤ t :=
  Subtype.coe_le_coe.mp (max_le t.2.1 (sub_le_self _ (by positivity)))

private lemma leftApproxI_mono (t : I) : Monotone (leftApproxI t) := by
  intro m n hmn
  apply Subtype.coe_le_coe.mp
  rw [leftApproxI_coe, leftApproxI_coe]
  have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  exact max_le_max_left 0 (by linarith)

private lemma tendsto_measure_Ici_approx (κ : LocallyFiniteMeasure (I × RPlus))
    {v : ℝ≥0∞} (hv : 0 < v) (t : I) :
    Tendsto (fun n : ℕ ↦ (κ : Measure (I × RPlus))
        (Set.Ici (leftApproxI t n) ×ˢ { y : RPlus | v ≤ y.val }))
      atTop (𝓝 ((κ : Measure (I × RPlus)) (Set.Ici t ×ˢ { y : RPlus | v ≤ y.val }))) := by
  have hanti : Antitone (fun n : ℕ ↦ Set.Ici (leftApproxI t n) ×ˢ { y : RPlus | v ≤ y.val }) :=
    fun _ _ hmn ↦ Set.prod_mono (Set.Ici_subset_Ici.mpr (leftApproxI_mono t hmn)) Set.Subset.rfl
  have hinter : (⋂ n : ℕ, Set.Ici (leftApproxI t n) ×ˢ { y : RPlus | v ≤ y.val }) =
      Set.Ici t ×ˢ { y : RPlus | v ≤ y.val } := by
    ext p
    simp only [mem_iInter, mem_prod, Set.mem_Ici, mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨?_, (h 0).2⟩, fun h n ↦ ⟨(leftApproxI_le t n).trans h.1, h.2⟩⟩
    refine Subtype.coe_le_coe.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h1 : (leftApproxI t n : ℝ) ≤ (p.1 : ℝ) := (h n).1
    have h2 : (t : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (leftApproxI t n : ℝ) := le_max_right _ _
    have h3 : (1 : ℝ) / ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
    linarith
  rw [← hinter]
  exact tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_Ici_prod_setOf_le_val (leftApproxI t n) v).nullMeasurableSet)
    hanti ⟨0, (isCompact_Ici_prod_setOf_le_val (leftApproxI t 0) hv).measure_lt_top.ne⟩

theorem le_maxVal_iff (κ : LocallyFiniteMeasure (I × RPlus)) {v : ℝ≥0∞} (hv : 0 < v) :
    v ≤ maxVal κ ↔ 1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.univ ×ˢ { y : RPlus | v ≤ y.val }) := by
  constructor
  · intro hle
    let w : ℕ → ℝ≥0∞ := fun n ↦
      if htop : v = ⊤ then ENNReal.ofReal ((n + 1 : ℕ) : ℝ)
      else ENNReal.ofReal (v.toReal * (1 - ((n + 2 : ℕ) : ℝ)⁻¹))
    have hw_pos : ∀ n, 0 < w n := by
      intro n; dsimp only [w]; split_ifs with htop
      · exact ENNReal.ofReal_pos.mpr (by positivity)
      · have hr : 0 < v.toReal := ENNReal.toReal_pos hv.ne' htop
        have h1 : (0 : ℝ) < 1 - ((n + 2 : ℕ) : ℝ)⁻¹ := by
          have : ((n + 2 : ℕ) : ℝ)⁻¹ < 1 :=
            inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 2))
          linarith
        exact ENNReal.ofReal_pos.mpr (mul_pos hr h1)
    have hw_lt : ∀ n, w n < v := by
      intro n; dsimp only [w]; split_ifs with htop
      · subst htop; exact ENNReal.ofReal_lt_top
      · have hr : 0 < v.toReal := ENNReal.toReal_pos hv.ne' htop
        have h1 : v.toReal * (1 - ((n + 2 : ℕ) : ℝ)⁻¹) < v.toReal := by
          have : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := by positivity
          nlinarith
        simpa [ENNReal.ofReal_toReal htop] using (ENNReal.ofReal_lt_ofReal_iff hr).mpr h1
    have hw_mono : Monotone w := by
      intro m n hmn; dsimp only [w]; split_ifs with htop
      · exact ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.succ_le_succ hmn)
      · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
        have hinv : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ ((m + 2 : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
        linarith
    have hw_iSup : (⨆ n, w n) = v := by
      apply le_antisymm (iSup_le fun n ↦ (hw_lt n).le)
      by_cases htop : v = ⊤
      · subst htop
        refine le_of_forall_lt_imp_le_of_dense (α := ℝ≥0∞) fun c hc ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_ge c.toReal
        have h1 : c ≤ w n := by
          have hw_eq : w n = ENNReal.ofReal ((n + 1 : ℕ) : ℝ) := dite_eq_left rfl
          rw [hw_eq, ← ENNReal.ofReal_toReal hc.ne]
          exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
        exact h1.trans (le_iSup w n)
      · have hr : 0 < v.toReal := ENNReal.toReal_pos hv.ne' htop
        have hne_top : (⨆ n, w n) ≠ ⊤ :=
          ne_top_of_le_ne_top htop (iSup_le fun n ↦ (hw_lt n).le)
        rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_toReal hne_top]
        refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε hr)
        have h1 : w n ≤ ⨆ m, w m := le_iSup w n
        have h2 : (w n).toReal ≤ (⨆ m, w m).toReal :=
          (ENNReal.toReal_le_toReal (hw_lt n).ne_top hne_top).mpr h1
        have hw_n : (w n).toReal = v.toReal * (1 - ((n + 2 : ℕ) : ℝ)⁻¹) := by
          have hw_eq : w n = ENNReal.ofReal (v.toReal * (1 - ((n + 2 : ℕ) : ℝ)⁻¹)) :=
            dite_eq_right htop
          rw [hw_eq]
          exact ENNReal.toReal_ofReal (mul_nonneg hr.le (by
            have : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 2))
            linarith))
        have h3 : v.toReal * ((n + 2 : ℕ) : ℝ)⁻¹ ≤ ε := by
          have h4 : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
            rw [one_div]; exact inv_anti₀ (by positivity) (by push_cast; linarith)
          exact (le_div_iff₀' hr).mp (h4.trans hn.le)
        linarith
    have hanti : Antitone (fun n : ℕ ↦ (Set.univ : Set I) ×ˢ { y : RPlus | w n ≤ y.val }) :=
      fun _ _ hmn ↦ Set.prod_mono (Set.Subset.rfl : (Set.univ : Set I) ⊆ Set.univ)
        fun _ hy ↦ (hw_mono hmn).trans hy
    have hinter : (⋂ n : ℕ, (Set.univ : Set I) ×ˢ { y : RPlus | w n ≤ y.val }) =
        (Set.univ : Set I) ×ˢ { y : RPlus | v ≤ y.val } := by
      ext p
      simp only [mem_iInter, mem_prod, mem_univ, true_and, mem_ofPred_eq]
      rw [← hw_iSup, iSup_le_iff]
    have htend : Tendsto (fun n ↦ (κ : Measure (I × RPlus))
          ((Set.univ : Set I) ×ˢ { y : RPlus | w n ≤ y.val }))
        atTop (𝓝 ((κ : Measure (I × RPlus))
          ((Set.univ : Set I) ×ˢ { y : RPlus | v ≤ y.val }))) := by
      rw [← hinter]
      refine tendsto_measure_iInter_atTop
        (fun n ↦ (MeasurableSet.univ.prod (measurableSet_setOf_le_val (w n))).nullMeasurableSet)
        hanti ⟨0, ?_⟩
      have heq : (Set.univ : Set I) = Set.Ici (0 : I) := by ext x; simp
      rw [heq]
      exact (isCompact_Ici_prod_setOf_le_val 0 (hw_pos 0)).measure_lt_top.ne
    refine ge_of_tendsto' htend fun n ↦ ?_
    obtain ⟨w', hw'mem, hw'gt⟩ := lt_sSup_iff.mp ((hw_lt n).trans_le hle)
    exact hw'mem.2.trans
      (measure_mono (Set.prod_mono (Set.Subset.rfl : (Set.univ : Set I) ⊆ Set.univ)
        fun _ hy ↦ hw'gt.le.trans hy))
  · intro hge
    exact le_sSup ⟨hv, hge⟩

theorem le_argmaxFunctional_iff (κ : LocallyFiniteMeasure (I × RPlus)) {t : I} (ht : 0 < t) :
    t ≤ argmaxFunctional κ ↔
      1 / 4 ≤ (κ : Measure (I × RPlus))
        (Set.Ici t ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val }) := by
  let v := (maxFunctional κ).val
  have hv : 0 < v := (maxFunctional κ).pos
  constructor
  · intro hle
    have hev : ∀ᶠ n : ℕ in atTop,
        1 / 4 ≤ (κ : Measure (I × RPlus))
          (Set.Ici (leftApproxI t n) ×ˢ { y : RPlus | v ≤ y.val }) := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (t : ℝ) from ht)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hinv_lt : ((n + 1 : ℕ) : ℝ)⁻¹ < (t : ℝ) := by
        have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        have h2 : ((N + 1 : ℕ) : ℝ)⁻¹ = 1 / ((N : ℝ) + 1) := by push_cast; rw [one_div]
        linarith
      have hsn_lt : leftApproxI t n < t := by
        apply Subtype.coe_lt_coe.mp
        rw [leftApproxI_coe]
        have hinv_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        exact max_lt ht (by linarith)
      obtain ⟨s', hs'mem, hs'gt⟩ := lt_sSup_iff.mp (hsn_lt.trans_le hle)
      exact hs'mem.trans
        (measure_mono (Set.prod_mono (Set.Ici_subset_Ici.mpr hs'gt.le)
          (Set.Subset.rfl : { y : RPlus | v ≤ y.val } ⊆ _)))
    exact ge_of_tendsto (tendsto_measure_Ici_approx κ hv t) hev
  · intro hge
    exact le_sSup hge

private lemma ladderStep_eq_zero_of_top_ge (κ : LocallyFiniteMeasure (I × RPlus)) {u : I}
    (htop : 1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ {RPlus.top})) :
    ladderStep κ u = 0 := by
  have heq : { r : ℝ | ∃ hr : 0 < r,
      1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet r hr) } = Set.Ioi 0 := by
    ext r
    simp only [mem_ofPred_eq, Set.mem_Ioi]
    refine ⟨fun ⟨hr, _⟩ ↦ hr, fun hr ↦ ⟨hr, htop.trans (measure_mono ?_)⟩⟩
    exact Set.prod_mono (Set.Subset.rfl : Set.Ici (revI u) ⊆ _)
      (singleton_subset_iff.mpr (top_mem_tailSet hr))
  rw [ladderStep_def, heq]
  refine Real.sSup_of_not_bddAbove fun ⟨b, hb⟩ ↦ ?_
  have hmem : max b 0 + 1 ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi]; linarith [le_max_right b 0]
  linarith [hb hmem, le_max_left b 0]

private lemma exists_nat_tailSet_lt_half (κ : LocallyFiniteMeasure (I × RPlus)) {t : I}
    (htop : (κ : Measure (I × RPlus)) (Set.Ici t ×ˢ {RPlus.top}) < 1 / 2) :
    ∃ N : ℕ, (κ : Measure (I × RPlus))
      (Set.Ici t ×ˢ tailSet ((N + 1 : ℕ) : ℝ) (by positivity)) < 1 / 2 := by
  let E : ℕ → Set (I × RPlus) := fun n ↦ Set.Ici t ×ˢ tailSet ((n + 1 : ℕ) : ℝ) (by positivity)
  have hanti : Antitone E := fun m n hmn ↦
    Set.prod_mono (Set.Subset.rfl : Set.Ici t ⊆ _) fun y hy ↦ by
      rw [mem_tailSet] at hy ⊢
      exact (ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.succ_le_succ hmn)).trans hy
  have hinter : (⋂ n : ℕ, E n) = Set.Ici t ×ˢ {RPlus.top} := by
    ext p
    simp only [E, mem_iInter, mem_prod, Set.mem_Ici, mem_tailSet, mem_singleton_iff]
    refine ⟨fun h ↦ ⟨(h 0).1, ?_⟩, fun h n ↦ ⟨h.1, by simp [h.2]⟩⟩
    ext
    rw [RPlus.val_top, eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense (α := ℝ≥0∞) fun c hc ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge c.toReal
    have h1 : c ≤ ENNReal.ofReal ((n + 1 : ℕ) : ℝ) := by
      rw [← ENNReal.ofReal_toReal hc.ne]
      exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
    exact h1.trans (h n).2
  have htend : Tendsto (fun n : ℕ ↦ (κ : Measure (I × RPlus)) (E n)) atTop
      (𝓝 ((κ : Measure (I × RPlus)) (Set.Ici t ×ˢ {RPlus.top}))) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_Ici.prod (measurableSet_tailSet _)).nullMeasurableSet)
      hanti ⟨0, (IsCompact.prod isClosed_Ici.isCompact (isCompact_tailSet _)).measure_lt_top.ne⟩
  exact (htend.eventually_lt_const htop).exists

private lemma bddAbove_ladderSet_of_top_lt (κ : LocallyFiniteMeasure (I × RPlus)) {u : I}
    (htop : (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ {RPlus.top}) < 1 / 2) :
    BddAbove { r : ℝ | ∃ hr : 0 < r,
      1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet r hr) } := by
  obtain ⟨N, hN⟩ := exists_nat_tailSet_lt_half κ htop
  refine ⟨(N + 1 : ℕ), fun r ⟨hr, hge⟩ ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hsub : tailSet r hr ⊆ tailSet ((N + 1 : ℕ) : ℝ) (by positivity) := by
    intro y hy
    rw [mem_tailSet] at hy ⊢
    exact (ENNReal.ofReal_le_ofReal hgt.le).trans hy
  have hle : (κ : Measure (I × RPlus))
      (Set.Ici (revI u) ×ˢ tailSet ((N + 1 : ℕ) : ℝ) (by positivity)) ≥ 1 / 2 :=
    hge.trans (measure_mono (Set.prod_mono (Set.Subset.rfl : Set.Ici (revI u) ⊆ _) hsub))
  exact not_lt_of_ge hle hN

/-- Threshold characterization of `ladderStep κ u` when `(Set.Ici (revI u) ×ˢ {RPlus.top})`
has measure strictly less than `1 / 2`. -/
theorem le_ladderStep_iff_of_top_lt (κ : LocallyFiniteMeasure (I × RPlus)) {u : I}
    (htop : (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ {RPlus.top}) < 1 / 2)
    {r : ℝ} (hr : 0 < r) :
    r ≤ ladderStep κ u ↔
      1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet r hr) := by
  have hbdd := bddAbove_ladderSet_of_top_lt κ htop
  let κu : LocallyFiniteMeasure (I × RPlus) :=
    ⟨(κ : Measure (I × RPlus)).restrict (Set.Ici (revI u) ×ˢ Set.univ), inferInstance⟩
  have hslice (s : ℝ) (hs : 0 < s) :
      (κu : Measure (I × RPlus)) (Set.univ ×ˢ { y : RPlus | ENNReal.ofReal s ≤ y.val }) =
        (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet s hs) := by
    change ((κ : Measure (I × RPlus)).restrict (Set.Ici (revI u) ×ˢ Set.univ))
        (Set.univ ×ˢ { y : RPlus | ENNReal.ofReal s ≤ y.val }) =
      (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet s hs)
    rw [Measure.restrict_apply (MeasurableSet.univ.prod (measurableSet_setOf_le_val _))]
    congr 1; ext p; simp [tailSet, and_comm]
  rw [← hslice r hr, ← le_maxVal_iff κu (ENNReal.ofReal_pos.mpr hr)]
  constructor
  · intro hle
    have hne : { s : ℝ | ∃ hs : 0 < s,
        1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet s hs) }.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 : ladderStep κ u = 0 := by rw [ladderStep_def, hemp, Real.sSup_empty]
      linarith
    have h1 : ∀ n : ℕ, ENNReal.ofReal (r * (1 - ((n + 2 : ℕ) : ℝ)⁻¹)) ≤ maxVal κu := by
      intro n
      have hpos : 0 < r * (1 - ((n + 2 : ℕ) : ℝ)⁻¹) := by
        have : ((n + 2 : ℕ) : ℝ)⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 2))
        exact mul_pos hr (by linarith)
      have hlt : r * (1 - ((n + 2 : ℕ) : ℝ)⁻¹) < r := by
        have : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := by positivity
        nlinarith
      obtain ⟨s', ⟨hs'pos, hs'ge⟩, hs'gt⟩ := (lt_csSup_iff hbdd hne).mp (hlt.trans_le hle)
      rw [le_maxVal_iff κu (ENNReal.ofReal_pos.mpr hpos), hslice _ hpos]
      exact hs'ge.trans (measure_mono (Set.prod_mono (Set.Subset.rfl : Set.Ici (revI u) ⊆ _)
        fun y hy ↦ by
          rw [mem_tailSet] at hy ⊢
          exact (ENNReal.ofReal_le_ofReal hs'gt.le).trans hy))
    rw [← ENNReal.ofReal_toReal (ENNReal.ofReal_ne_top (r := r))]
    refine le_of_forall_lt_imp_le_of_dense (α := ℝ≥0∞) fun c hc ↦ ?_
    have hc_top : c ≠ ⊤ := hc.ne_top
    have hc_lt : c.toReal < r := by
      have h2 := (ENNReal.toReal_lt_toReal hc_top ENNReal.ofReal_ne_top).mpr hc
      simp only [ENNReal.toReal_ofReal hr.le] at h2
      exact h2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hc_lt) hr)
    have h2 : c ≤ ENNReal.ofReal (r * (1 - ((n + 2 : ℕ) : ℝ)⁻¹)) := by
      rw [← ENNReal.ofReal_toReal hc_top]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
        rw [one_div]; exact inv_anti₀ (by positivity) (by push_cast; linarith)
      have h5 : r * ((n + 2 : ℕ) : ℝ)⁻¹ ≤ r - c.toReal :=
        (le_div_iff₀' hr).mp (h4.trans hn.le)
      linarith
    exact h2.trans (h1 n)
  · intro hge
    rw [le_maxVal_iff κu (ENNReal.ofReal_pos.mpr hr), hslice r hr] at hge
    exact le_csSup hbdd ⟨hr, hge⟩

/-- Monotonicity of `ladderStep κ` on `[0, u₂]` whenever `Set.Ici (revI u₂) ×ˢ {RPlus.top}`
has measure strictly less than `1 / 2`. -/
theorem ladderStep_monoOn (κ : LocallyFiniteMeasure (I × RPlus)) {u₁ u₂ : I}
    (hu : u₁ ≤ u₂)
    (htop : (κ : Measure (I × RPlus)) (Set.Ici (revI u₂) ×ˢ {RPlus.top}) < 1 / 2) :
    ladderStep κ u₁ ≤ ladderStep κ u₂ := by
  by_cases h0 : ladderStep κ u₁ ≤ 0
  · exact h0.trans (ladderStep_nonneg κ u₂)
  · push Not at h0
    have htop₁ : (κ : Measure (I × RPlus)) (Set.Ici (revI u₁) ×ˢ {RPlus.top}) < 1 / 2 :=
      ((κ : Measure (I × RPlus)).mono (Set.prod_mono
        (Set.Ici_subset_Ici.mpr (revI_le_revI_iff.mpr hu))
        (Set.Subset.rfl : ({RPlus.top} : Set RPlus) ⊆ _))).trans_lt htop
    have h1 := (le_ladderStep_iff_of_top_lt κ htop₁ h0).mp le_rfl
    rw [le_ladderStep_iff_of_top_lt κ htop h0]
    exact h1.trans ((κ : Measure (I × RPlus)).mono (Set.prod_mono
      (Set.Ici_subset_Ici.mpr (revI_le_revI_iff.mpr hu))
      (Set.Subset.rfl : tailSet (ladderStep κ u₁) h0 ⊆ _)))

/-- For every locally finite measure $\kappa$ on $[0, 1] \times \mathbb{R}_+$ with
$\kappa([0, 1] \times \{+\infty\}) < 1/2$, the time-reversed ladder path
$u \mapsto \mathrm{ladderStep}(\kappa, u)$ is càdlàg on $[0, 1]$. -/
theorem isCadlagOnIcc_ladderStep_of_top_lt (κ : LocallyFiniteMeasure (I × RPlus))
    (htop_all : (κ : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) < 1 / 2) :
    IsCadlagOnIcc (ladderStep κ) := by
  refine ⟨fun u₀ hu₀ ↦ ?_, fun u₀ hu₀ ↦ ?_⟩
  · have htop : (κ : Measure (I × RPlus)) (Set.Ici (revI u₀) ×ˢ {RPlus.top}) < 1 / 2 :=
      (measure_mono (μ := (κ : Measure (I × RPlus)))
        (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)).trans_lt htop_all
    obtain ⟨N, hN⟩ := exists_nat_tailSet_lt_half κ htop
    have htendN : Tendsto (fun n : ℕ ↦ (κ : Measure (I × RPlus))
          (Set.Ici (leftApproxI (revI u₀) n) ×ˢ
            { y : RPlus | ENNReal.ofReal ((N + 1 : ℕ) : ℝ) ≤ y.val }))
        atTop (𝓝 ((κ : Measure (I × RPlus))
          (Set.Ici (revI u₀) ×ˢ tailSet ((N + 1 : ℕ) : ℝ) (by positivity)))) := by
      simpa [tailSet] using tendsto_measure_Ici_approx κ (ENNReal.ofReal_pos.mpr
        (by positivity : (0 : ℝ) < (N + 1 : ℕ))) (revI u₀)
    obtain ⟨M₀, hM₀⟩ := (htendN.eventually_lt_const hN).exists
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let r := ladderStep κ u₀ + ε / 2
    have hr : 0 < r := add_pos_of_nonneg_of_pos (ladderStep_nonneg κ u₀) (half_pos hε)
    have hlt_r : (κ : Measure (I × RPlus)) (Set.Ici (revI u₀) ×ˢ tailSet r hr) < 1 / 2 := by
      by_contra hge
      push Not at hge
      have hle := (le_ladderStep_iff_of_top_lt κ htop hr).mpr hge
      dsimp only [r] at hle
      linarith
    have htend_r : Tendsto (fun n : ℕ ↦ (κ : Measure (I × RPlus))
          (Set.Ici (leftApproxI (revI u₀) n) ×ˢ { y : RPlus | ENNReal.ofReal r ≤ y.val }))
        atTop (𝓝 ((κ : Measure (I × RPlus)) (Set.Ici (revI u₀) ×ˢ tailSet r hr))) := by
      simpa [tailSet] using tendsto_measure_Ici_approx κ (ENNReal.ofReal_pos.mpr hr) (revI u₀)
    obtain ⟨M₁, hM₁⟩ := (htend_r.eventually_lt_const hlt_r).exists
    let M := max M₀ M₁
    refine ⟨((M + 1 : ℕ) : ℝ)⁻¹, by positivity, fun u (hu : u₀ < u) hdist ↦ ?_⟩
    have hleft_le : leftApproxI (revI u₀) M ≤ revI u := by
      apply Subtype.coe_le_coe.mp
      rw [leftApproxI_coe, revI_apply, revI_apply]
      have hdu : (u : ℝ) - (u₀ : ℝ) < ((M + 1 : ℕ) : ℝ)⁻¹ := by
        have hd : dist u u₀ < ((M + 1 : ℕ) : ℝ)⁻¹ := hdist
        rw [Subtype.dist_eq, Real.dist_eq,
          abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hu))] at hd
        exact hd
      exact max_le (revI u).2.1 (by linarith)
    have hN_u : (κ : Measure (I × RPlus))
        (Set.Ici (revI u) ×ˢ tailSet ((N + 1 : ℕ) : ℝ) (by positivity)) < 1 / 2 := by
      refine ((κ : Measure (I × RPlus)).mono (Set.prod_mono
        (Set.Ici_subset_Ici.mpr hleft_le)
        (Set.Subset.rfl : tailSet ((N + 1 : ℕ) : ℝ) _ ⊆ _))).trans_lt ?_
      exact ((κ : Measure (I × RPlus)).mono (Set.prod_mono (Set.Ici_subset_Ici.mpr
        (leftApproxI_mono (revI u₀) (le_max_left M₀ M₁)))
        (Set.Subset.rfl : tailSet ((N + 1 : ℕ) : ℝ) _ ⊆ _))).trans_lt hM₀
    have htop_u : (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ {RPlus.top}) < 1 / 2 :=
      ((κ : Measure (I × RPlus)).mono (Set.prod_mono (Set.Subset.rfl : Set.Ici (revI u) ⊆ _)
        (singleton_subset_iff.mpr (top_mem_tailSet _)))).trans_lt hN_u
    have hr_u : (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet r hr) < 1 / 2 := by
      refine ((κ : Measure (I × RPlus)).mono (Set.prod_mono
        (Set.Ici_subset_Ici.mpr hleft_le)
        (Set.Subset.rfl : tailSet r hr ⊆ _))).trans_lt ?_
      exact ((κ : Measure (I × RPlus)).mono (Set.prod_mono (Set.Ici_subset_Ici.mpr
        (leftApproxI_mono (revI u₀) (le_max_right M₀ M₁)))
        (Set.Subset.rfl : tailSet r hr ⊆ _))).trans_lt hM₁
    have hge_u0 : ladderStep κ u₀ ≤ ladderStep κ u := ladderStep_monoOn κ hu.le htop_u
    have hle_r : ladderStep κ u ≤ r := by
      by_contra hgt
      push Not at hgt
      have hge := (le_ladderStep_iff_of_top_lt κ htop_u hr).mp hgt.le
      exact not_lt_of_ge hge hr_u
    dsimp only [r] at hle_r
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_u0)]
    have hsub : ladderStep κ u - ladderStep κ u₀ ≤ ε / 2 :=
      sub_le_iff_le_add.mpr (by convert hle_r using 1; exact add_comm _ _)
    exact hsub.trans_lt (half_lt_self hε)
  · have htop0 : (κ : Measure (I × RPlus)) (Set.Ici 0 ×ˢ {RPlus.top}) < 1 / 2 :=
      (measure_mono (μ := (κ : Measure (I × RPlus)))
        (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)).trans_lt htop_all
    obtain ⟨N, hN⟩ := exists_nat_tailSet_lt_half κ htop0
    have hmono : MonotoneOn (ladderStep κ) (Set.Ioo 0 u₀) := by
      intro a _ b _ hab
      have htop_b : (κ : Measure (I × RPlus)) (Set.Ici (revI b) ×ˢ {RPlus.top}) < 1 / 2 :=
        (measure_mono (μ := (κ : Measure (I × RPlus)))
          (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)).trans_lt htop_all
      exact ladderStep_monoOn κ hab htop_b
    have hbdd : BddAbove (ladderStep κ '' Set.Ioo 0 u₀) := by
      refine ⟨(N + 1 : ℕ), ?_⟩
      rintro _ ⟨u, _, rfl⟩
      have hN_u : (κ : Measure (I × RPlus))
          (Set.Ici (revI u) ×ˢ tailSet ((N + 1 : ℕ) : ℝ) (by positivity)) < 1 / 2 :=
        (measure_mono (μ := (κ : Measure (I × RPlus)))
          (Set.prod_mono (Set.Ici_subset_Ici.mpr unitInterval.nonneg') Set.Subset.rfl)).trans_lt hN
      have htop_u : (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ {RPlus.top}) < 1 / 2 :=
        (measure_mono (μ := (κ : Measure (I × RPlus)))
          (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)).trans_lt htop_all
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge ((le_ladderStep_iff_of_top_lt κ htop_u (by positivity)).mp hgt.le) hN_u
    let L := sSup (ladderStep κ '' Set.Ioo 0 u₀)
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hne_img : (ladderStep κ '' Set.Ioo 0 u₀).Nonempty := by
      obtain ⟨um, hum⟩ := exists_between hu₀
      exact ⟨ladderStep κ um, um, hum, rfl⟩
    obtain ⟨_, ⟨u₂, hu₂, rfl⟩, hgt_u₂⟩ := (lt_csSup_iff hbdd hne_img).mp (sub_lt_self L hε)
    refine ⟨(u₀ : ℝ) - (u₂ : ℝ), sub_pos.mpr (Subtype.coe_lt_coe.mpr hu₂.2),
      fun u (hu : u < u₀) hdist ↦ ?_⟩
    have hu_gt : u₂ < u := by
      apply Subtype.coe_lt_coe.mp
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hu)), neg_sub] at hdist
      linarith
    have hu_mem : u ∈ Set.Ioo 0 u₀ := ⟨hu₂.1.trans hu_gt, hu⟩
    have hle_L : ladderStep κ u ≤ L := le_csSup hbdd (mem_image_of_mem _ hu_mem)
    have hge_u₂ : ladderStep κ u₂ ≤ ladderStep κ u := hmono hu₂ hu_mem hu_gt.le
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Time-reversed ladder process functional $L : \mathbb{K} \to \mathcal{D}[0, 1]$ (`\eqref{L}`),
returning `0` on degenerate configurations with $\kappa([0, 1] \times \{+\infty\}) \ge 1/2$. -/
def ladderFunctional (κ : LocallyFiniteMeasure (I × RPlus)) : SkorokhodD01 :=
  if h : (κ : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) < 1 / 2 then
    ⟨ladderStep κ, isCadlagOnIcc_ladderStep_of_top_lt κ h⟩
  else 0

theorem ladderFunctional_apply_of_top_lt {κ : LocallyFiniteMeasure (I × RPlus)}
    (htop : (κ : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) < 1 / 2) (u : I) :
    ladderFunctional κ u = ladderStep κ u := by
  simp only [ladderFunctional, htop, ↓reduceDIte]
  rfl

private lemma measurable_measure_prod_setOf_le (A : Set I) (hA : MeasurableSet A) (v : ℝ≥0∞) :
    Measurable fun κ : LocallyFiniteMeasure (I × RPlus) ↦
      (κ : Measure (I × RPlus)) (A ×ˢ { y : RPlus | v ≤ y.val }) :=
  (Measure.measurable_coe (hA.prod (measurableSet_setOf_le_val v))).comp
    LocallyFiniteMeasure.measurable_toMeasure

private def countableENNRealGrid : Set ℝ≥0∞ :=
  (Set.range fun q : ℚ ↦ ENNReal.ofReal (max (q : ℝ) 0)) ∪ {⊤}

private lemma countable_countableENNRealGrid : countableENNRealGrid.Countable :=
  (Set.countable_range _).union (Set.countable_singleton _)

private lemma exists_mem_countableENNRealGrid_between {a b : ℝ≥0∞} (ha : 0 < a) (hab : a < b) :
    ∃ q ∈ countableENNRealGrid, a < q ∧ q < b := by
  have ha_top : a ≠ ⊤ := hab.ne_top
  by_cases hb_top : b = ⊤
  · subst hb_top
    obtain ⟨q, hq⟩ := exists_rat_gt a.toReal
    refine ⟨ENNReal.ofReal (max (q : ℝ) 0), Or.inl ⟨q, rfl⟩, ?_, ENNReal.ofReal_lt_top⟩
    rw [← ENNReal.ofReal_toReal ha_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg
      (hq.trans_le (le_max_left _ _)))).mpr (hq.trans_le (le_max_left _ _))
  · have hlt := (ENNReal.toReal_lt_toReal ha_top hb_top).mpr hab
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hq1
    refine ⟨ENNReal.ofReal (max (q : ℝ) 0), Or.inl ⟨q, rfl⟩, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal ha_top, max_eq_left hq_pos.le]
      exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq1
    · rw [← ENNReal.ofReal_toReal hb_top, max_eq_left hq_pos.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (ha.trans hab).ne' hb_top)).mpr hq2

private lemma exists_strictMono_countableENNRealGrid (v : ℝ≥0∞) (hv : 0 < v) :
    ∃ q : ℕ → ℝ≥0∞, (∀ n, q n ∈ countableENNRealGrid) ∧ (∀ n, 0 < q n) ∧
      (∀ n, q n < v) ∧ Monotone q ∧ (⨆ n, q n) = v := by
  let w : ℕ → ℝ≥0∞ := fun n ↦
    if htop : v = ⊤ then ENNReal.ofReal ((n + 1 : ℕ) : ℝ)
    else ENNReal.ofReal (v.toReal * (1 - ((n + 2 : ℕ) : ℝ)⁻¹))
  have hw_pos : ∀ n, 0 < w n := by
    intro n; dsimp only [w]; split_ifs with htop
    · exact ENNReal.ofReal_pos.mpr (by positivity)
    · have hr : 0 < v.toReal := ENNReal.toReal_pos hv.ne' htop
      have h1 : (0 : ℝ) < 1 - ((n + 2 : ℕ) : ℝ)⁻¹ := by
        have : ((n + 2 : ℕ) : ℝ)⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 2))
        linarith
      exact ENNReal.ofReal_pos.mpr (mul_pos hr h1)
  have hw_lt : ∀ n, w n < v := by
    intro n; dsimp only [w]; split_ifs with htop
    · subst htop; exact ENNReal.ofReal_lt_top
    · have hr : 0 < v.toReal := ENNReal.toReal_pos hv.ne' htop
      have h1 : v.toReal * (1 - ((n + 2 : ℕ) : ℝ)⁻¹) < v.toReal := by
        have : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := by positivity
        nlinarith
      simpa [ENNReal.ofReal_toReal htop] using (ENNReal.ofReal_lt_ofReal_iff hr).mpr h1
  have hw_iSup : (⨆ n, w n) = v := by
    apply le_antisymm (iSup_le fun n ↦ (hw_lt n).le)
    refine le_of_forall_lt_imp_le_of_dense (α := ℝ≥0∞) fun c hc ↦ ?_
    by_cases hc0 : c = 0
    · subst hc0; exact bot_le
    · by_cases htop : v = ⊤
      · subst htop
        obtain ⟨n, hn⟩ := exists_nat_ge c.toReal
        have h1 : c ≤ w n := by
          simp only [w, ↓reduceDIte]
          rw [← ENNReal.ofReal_toReal hc.ne]
          exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
        exact h1.trans (le_iSup w n)
      · have hr : 0 < v.toReal := ENNReal.toReal_pos hv.ne' htop
        have hlt := (ENNReal.toReal_lt_toReal hc.ne_top htop).mpr hc
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hlt) hr)
        have h1 : c ≤ w n := by
          simp only [w, htop, ↓reduceDIte]
          rw [← ENNReal.ofReal_toReal hc.ne_top]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
            rw [one_div]; exact inv_anti₀ (by positivity) (by push_cast; linarith)
          have h5 : v.toReal * ((n + 2 : ℕ) : ℝ)⁻¹ ≤ v.toReal - c.toReal :=
            (le_div_iff₀' hr).mp (h4.trans hn.le)
          linarith
        exact h1.trans (le_iSup w n)
  choose q0 hq0_mem hq0_gt hq0_lt using fun n ↦
    exists_mem_countableENNRealGrid_between (hw_pos n) (hw_lt n)
  let q : ℕ → ℝ≥0∞ := Nat.rec (q0 0) fun n prev ↦
    if prev ≤ q0 (n + 1) then q0 (n + 1) else prev
  have hq_mem : ∀ n, q n ∈ countableENNRealGrid := by
    intro n; induction n with
    | zero => exact hq0_mem 0
    | succ n ih =>
      dsimp only [q]; split_ifs
      · exact hq0_mem (n + 1)
      · exact ih
  have hq_ge : ∀ n, q0 n ≤ q n := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ n =>
      dsimp only [q]; split_ifs with hle
      · exact le_rfl
      · exact (not_le.mp hle).le
  have hq_lt : ∀ n, q n < v := by
    intro n; induction n with
    | zero => exact hq0_lt 0
    | succ n ih =>
      dsimp only [q]; split_ifs
      · exact hq0_lt (n + 1)
      · exact ih
  have hq_mono : Monotone q := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [q]; split_ifs with hle
    · exact hle
    · exact le_rfl
  refine ⟨q, hq_mem, fun n ↦ (hw_pos n).trans ((hq0_gt n).trans_le (hq_ge n)), hq_lt, hq_mono, ?_⟩
  apply le_antisymm (iSup_le fun n ↦ (hq_lt n).le)
  rw [← hw_iSup]
  exact iSup_mono fun n ↦ (hq0_gt n).le.trans (hq_ge n)

private lemma measurable_val_maxFunctional :
    Measurable (fun κ : LocallyFiniteMeasure (I × RPlus) ↦ (maxFunctional κ).val) := by
  have hpos_set : MeasurableSet { κ : LocallyFiniteMeasure (I × RPlus) | 0 < maxVal κ } := by
    have heq : { κ : LocallyFiniteMeasure (I × RPlus) | 0 < maxVal κ } =
        ⋃ n : ℕ, { κ : LocallyFiniteMeasure (I × RPlus) |
          1 / 2 ≤ (κ : Measure (I × RPlus))
            (Set.univ ×ˢ { y : RPlus | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ y.val }) } := by
      ext κ
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hpos
        obtain ⟨v, hvmem, _⟩ := lt_sSup_iff.mp hpos
        by_cases htop : v = ⊤
        · subst htop
          refine ⟨0, hvmem.2.trans (measure_mono (Set.prod_mono
            (Set.Subset.rfl : (Set.univ : Set I) ⊆ _) fun y hy ↦ ?_))⟩
          rw [mem_ofPred_eq] at hy ⊢
          exact le_top.trans hy
        · have hr : 0 < v.toReal := ENNReal.toReal_pos hvmem.1.ne' htop
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
          refine ⟨n, hvmem.2.trans (measure_mono (Set.prod_mono
            (Set.Subset.rfl : (Set.univ : Set I) ⊆ _) fun y hy ↦ ?_))⟩
          rw [mem_ofPred_eq] at hy ⊢
          rw [← ENNReal.ofReal_toReal htop] at hy
          exact (ENNReal.ofReal_le_ofReal hn.le).trans hy
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        exact hpos.trans_le ((le_maxVal_iff κ hpos).mpr hn)
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      measurableSet_le measurable_const
        (measurable_measure_prod_setOf_le Set.univ MeasurableSet.univ _)
  refine measurable_of_Ici fun v ↦ ?_
  change MeasurableSet { κ : LocallyFiniteMeasure (I × RPlus) | v ≤ (maxFunctional κ).val }
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hv : 0 < v := pos_iff_ne_zero.mpr hv0
    have heq : { κ : LocallyFiniteMeasure (I × RPlus) | v ≤ (maxFunctional κ).val } =
        ({ κ | 0 < maxVal κ } ∩ { κ | v ≤ maxVal κ }) ∪
          ({ κ | ¬ 0 < maxVal κ } ∩ { κ | v ≤ ENNReal.ofReal 1 }) := by
      ext κ
      simp only [mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      by_cases hp : 0 < maxVal κ
      · simp [hp, maxFunctional_of_pos hp]
      · have h0 : maxVal κ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hp)
        simp [hp, maxFunctional_of_eq_zero h0]
    rw [heq]
    refine (hpos_set.inter ?_).union (hpos_set.compl.inter (MeasurableSet.const _))
    have heq2 : { κ : LocallyFiniteMeasure (I × RPlus) | v ≤ maxVal κ } =
        { κ : LocallyFiniteMeasure (I × RPlus) |
          1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.univ ×ˢ { y : RPlus | v ≤ y.val }) } := by
      ext κ; exact le_maxVal_iff κ hv
    rw [heq2]
    exact measurableSet_le measurable_const
      (measurable_measure_prod_setOf_le Set.univ MeasurableSet.univ v)

/-- `maxFunctional : LocallyFiniteMeasure (I × RPlus) → RPlus` is Borel measurable. -/
theorem measurable_maxFunctional : Measurable maxFunctional := by
  have hinv_meas : Measurable (fun κ : LocallyFiniteMeasure (I × RPlus) ↦
      RPlus.invToReal (maxFunctional κ)) :=
    Measurable.subtype_mk
      ((ENNReal.measurable_toReal.comp measurable_inv).comp measurable_val_maxFunctional)
  have hcomp : maxFunctional =
      fun κ ↦ RPlus.invToRealEquiv.symm (RPlus.invToReal (maxFunctional κ)) :=
    funext fun κ ↦ (RPlus.invToRealEquiv.symm_apply_apply (maxFunctional κ)).symm
  rw [hcomp]
  exact RPlus.invToRealEquiv.toHomeomorph.symm.measurable.comp hinv_meas

/-- `argmaxFunctional : LocallyFiniteMeasure (I × RPlus) → I` is Borel measurable. -/
theorem measurable_argmaxFunctional : Measurable argmaxFunctional := by
  refine measurable_of_Ici fun t ↦ ?_
  change MeasurableSet { κ : LocallyFiniteMeasure (I × RPlus) | t ≤ argmaxFunctional κ }
  by_cases ht0 : t = 0
  · subst ht0
    have heq : { κ : LocallyFiniteMeasure (I × RPlus) | (0 : I) ≤ argmaxFunctional κ } =
        Set.univ := by
      ext κ; simp
    rw [heq]; exact MeasurableSet.univ
  · have ht : 0 < t := pos_iff_ne_zero.mpr ht0
    have heq : { κ : LocallyFiniteMeasure (I × RPlus) | t ≤ argmaxFunctional κ } =
        ⋂ q ∈ countableENNRealGrid,
          { κ | q < (maxFunctional κ).val }ᶜ ∪
            { κ | 1 / 4 ≤ (κ : Measure (I × RPlus)) (Set.Ici t ×ˢ { y : RPlus | q ≤ y.val }) } := by
      ext κ
      simp only [mem_ofPred_eq, mem_iInter, Set.mem_union, Set.mem_compl_iff]
      rw [le_argmaxFunctional_iff κ ht]
      constructor
      · intro hge q _
        by_cases hq : q < (maxFunctional κ).val
        · exact Or.inr (hge.trans (measure_mono (Set.prod_mono
            (Set.Subset.rfl : Set.Ici t ⊆ _) fun _ hy ↦ hq.le.trans hy)))
        · exact Or.inl hq
      · intro hall
        obtain ⟨q, hq_mem, hq_pos, hq_lt, hq_mono, hq_iSup⟩ :=
          exists_strictMono_countableENNRealGrid (maxFunctional κ).val (maxFunctional κ).pos
        have hanti : Antitone (fun n : ℕ ↦ Set.Ici t ×ˢ { y : RPlus | q n ≤ y.val }) :=
          fun _ _ hmn ↦ Set.prod_mono (Set.Subset.rfl : Set.Ici t ⊆ _)
            fun _ hy ↦ (hq_mono hmn).trans hy
        have hinter : (⋂ n : ℕ, Set.Ici t ×ˢ { y : RPlus | q n ≤ y.val }) =
            Set.Ici t ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val } := by
          ext p
          simp only [mem_iInter, mem_prod, Set.mem_Ici, mem_ofPred_eq]
          rw [← hq_iSup, iSup_le_iff]
          exact ⟨fun h ↦ ⟨(h 0).1, fun n ↦ (h n).2⟩, fun h n ↦ ⟨h.1, h.2 n⟩⟩
        have htend : Tendsto (fun n : ℕ ↦ (κ : Measure (I × RPlus))
              (Set.Ici t ×ˢ { y : RPlus | q n ≤ y.val }))
            atTop (𝓝 ((κ : Measure (I × RPlus))
              (Set.Ici t ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val }))) := by
          rw [← hinter]
          exact tendsto_measure_iInter_atTop
            (fun n ↦ (measurableSet_Ici_prod_setOf_le_val t (q n)).nullMeasurableSet)
            hanti ⟨0, (isCompact_Ici_prod_setOf_le_val t (hq_pos 0)).measure_lt_top.ne⟩
        refine ge_of_tendsto' htend fun n ↦ ?_
        rcases hall (q n) (hq_mem n) with hnot | hok
        · exact absurd (hq_lt n) hnot
        · exact hok
    rw [heq]
    refine MeasurableSet.biInter countable_countableENNRealGrid fun q _ ↦ MeasurableSet.union ?_ ?_
    · exact (measurableSet_lt measurable_const measurable_val_maxFunctional).compl
    · exact measurableSet_le measurable_const
        (measurable_measure_prod_setOf_le (Set.Ici t) measurableSet_Ici q)

private lemma measurable_ladderStep (u : I) :
    Measurable (fun κ : LocallyFiniteMeasure (I × RPlus) ↦ ladderStep κ u) := by
  refine measurable_of_Ici fun r ↦ ?_
  change MeasurableSet { κ : LocallyFiniteMeasure (I × RPlus) | r ≤ ladderStep κ u }
  by_cases hr : 0 < r
  · have htop_set : MeasurableSet { κ : LocallyFiniteMeasure (I × RPlus) |
        (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ {RPlus.top}) < 1 / 2 } :=
      measurableSet_lt ((Measure.measurable_coe (measurableSet_Ici.prod
        (measurableSet_singleton RPlus.top))).comp LocallyFiniteMeasure.measurable_toMeasure)
        measurable_const
    have heq : { κ : LocallyFiniteMeasure (I × RPlus) | r ≤ ladderStep κ u } =
        { κ : LocallyFiniteMeasure (I × RPlus) |
          (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ {RPlus.top}) < 1 / 2 } ∩
          { κ : LocallyFiniteMeasure (I × RPlus) |
            1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet r hr) } := by
      ext κ
      simp only [mem_ofPred_eq, Set.mem_inter_iff]
      by_cases htop : (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ {RPlus.top}) < 1 / 2
      · simp only [htop, true_and]
        exact le_ladderStep_iff_of_top_lt κ htop hr
      · have hge : 1 / 2 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ {RPlus.top}) :=
          not_lt.mp htop
        have h0 : ladderStep κ u = 0 := ladderStep_eq_zero_of_top_ge κ hge
        rw [h0]
        exact ⟨fun hle ↦ absurd (hr.trans_le hle) (lt_irrefl 0), fun h ↦ absurd h.1 htop⟩
    rw [heq]
    refine htop_set.inter (measurableSet_le measurable_const ?_)
    exact (Measure.measurable_coe (measurableSet_Ici.prod (measurableSet_tailSet hr))).comp
      LocallyFiniteMeasure.measurable_toMeasure
  · have heq : { κ : LocallyFiniteMeasure (I × RPlus) | r ≤ ladderStep κ u } = Set.univ := by
      ext κ; simp only [mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (not_lt.mp hr).trans (ladderStep_nonneg κ u)
    rw [heq]; exact MeasurableSet.univ

/-- `ladderFunctional : LocallyFiniteMeasure (I × RPlus) → SkorokhodD01` is Borel measurable. -/
theorem measurable_ladderFunctional : Measurable ladderFunctional := by
  have hinst : SkorokhodD01.instMeasurableSpace = SkorokhodD01.cylindricalMeasurableSpace :=
    SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace
  rw [measurable_iff_comap_le, hinst,
    SkorokhodD01.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun u ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  have htop_meas : MeasurableSet { κ : LocallyFiniteMeasure (I × RPlus) |
      (κ : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) < (1 / 2 : ℝ≥0∞) } :=
    measurableSet_lt ((Measure.measurable_coe (MeasurableSet.univ.prod
      (measurableSet_singleton RPlus.top))).comp LocallyFiniteMeasure.measurable_toMeasure)
      measurable_const
  have hfun : (fun κ : LocallyFiniteMeasure (I × RPlus) ↦ ladderFunctional κ u) =
      fun κ : LocallyFiniteMeasure (I × RPlus) ↦
        if (κ : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) < (1 / 2 : ℝ≥0∞) then
          ladderStep κ u else 0 := by
    ext κ
    by_cases htop : (κ : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) < (1 / 2 : ℝ≥0∞)
    · simp only [ladderFunctional, htop, ↓reduceDIte, ↓reduceIte]
      rfl
    · simp only [ladderFunctional, htop, ↓reduceDIte, ↓reduceIte]
      rfl
  change Measurable (fun κ : LocallyFiniteMeasure (I × RPlus) ↦ ladderFunctional κ u)
  rw [hfun]
  exact (measurable_ladderStep u).ite htop_meas measurable_const

/-- Embed a single finite sample `x : Fin n → RPlus` into a triangular array of `RPlus` values. -/
def empiricalSample {n : ℕ} (x : Fin n → RPlus) (m : ℕ) (j : Fin m) (_ : Unit) : RPlus :=
  if h : m = n then x (Fin.cast h j) else RPlus.top

@[simp]
theorem empiricalSample_self {n : ℕ} (x : Fin n → RPlus) (j : Fin n) :
    empiricalSample x n j () = x j := by
  simp [empiricalSample]

private lemma empiricalPointProcess_apply {n : ℕ} (x : Fin n → RPlus) {A : Set (I × RPlus)}
    (hA : MeasurableSet A) :
    ((empiricalPointProcess n (empiricalSample x) () : LocallyFiniteMeasure (I × RPlus)) :
      Measure (I × RPlus)) A =
      ∑ j : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (gridPoint n j, x j) := by
  rw [toMeasure_empiricalPointProcess]
  simp only [empiricalSample_self]
  have hsum : (∑ j : Fin n, Measure.dirac (gridPoint n j, x j)) A =
      ∑ j : Fin n, Measure.dirac (gridPoint n j, x j) A := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.dirac_apply' _ hA]
  rfl

private lemma half_le_sum_indicator_iff {n : ℕ} (f : Fin n → I × RPlus) (A : Set (I × RPlus)) :
    (1 / 2 : ℝ≥0∞) ≤ ∑ j : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f j) ↔
      ∃ j : Fin n, f j ∈ A := by
  constructor
  · intro hge
    by_contra hnot
    push Not at hnot
    have hzero : ∑ j : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hnot j) _
    rw [hzero] at hge
    exact not_lt_of_ge hge (by norm_num)
  · rintro ⟨j, hj⟩
    calc (1 / 2 : ℝ≥0∞) ≤ 1 := ENNReal.half_le_self
      _ = A.indicator (fun _ : I × RPlus ↦ (1 : ℝ≥0∞)) (f j) :=
          (Set.indicator_of_mem hj (fun _ : I × RPlus ↦ (1 : ℝ≥0∞))).symm
      _ ≤ ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f i) :=
          Finset.single_le_sum (f := fun i : Fin n ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f i))
            (fun _ _ ↦ bot_le) (Finset.mem_univ j)

/-- On a finite sample $x_1, \dots, x_n \in \mathbb{R}_+$, `maxFunctional` applied to
the empirical point process $\sum_{j=1}^n \delta_{(j/n, x_j)}$ equals $\max_{j \le n} x_j$. -/
theorem maxFunctional_empiricalPointProcess {n : ℕ} (hn : 0 < n) {x : Fin n → RPlus} :
    maxFunctional (empiricalPointProcess n (empiricalSample x) ()) = maxFin hn x := by
  let κ := empiricalPointProcess n (empiricalSample x) ()
  have hval_iff : ∀ v : ℝ≥0∞, 0 < v →
      (v ≤ maxVal κ ↔ v ≤ (maxFin hn x).val) := by
    intro v hv
    rw [le_maxVal_iff κ hv, empiricalPointProcess_apply x
      (MeasurableSet.univ.prod (measurableSet_setOf_le_val v)), half_le_sum_indicator_iff]
    simp only [mem_prod, Set.mem_univ, true_and, mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj⟩
      exact hj.trans (le_maxFin hn x j)
    · intro hle
      obtain ⟨j, hj⟩ := exists_eq_maxFin hn x
      exact ⟨j, by rwa [hj]⟩
  have hmax_eq : maxVal κ = (maxFin hn x).val := by
    apply le_antisymm
    · refine sSup_le fun v ⟨hv, hge⟩ ↦ ?_
      exact (hval_iff v hv).mp (le_sSup ⟨hv, hge⟩)
    · exact (hval_iff (maxFin hn x).val (maxFin hn x).pos).mpr le_rfl
  have hpos : 0 < maxVal κ := by rw [hmax_eq]; exact (maxFin hn x).pos
  rw [maxFunctional_of_pos hpos]
  ext; exact hmax_eq

private lemma quarter_le_sum_indicator_iff {n : ℕ} (f : Fin n → I × RPlus) (A : Set (I × RPlus)) :
    (1 / 4 : ℝ≥0∞) ≤ ∑ j : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f j) ↔
      ∃ j : Fin n, f j ∈ A := by
  constructor
  · intro hge
    by_contra hnot
    push Not at hnot
    have hzero : ∑ j : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hnot j) _
    rw [hzero] at hge
    exact not_lt_of_ge hge (by norm_num)
  · rintro ⟨j, hj⟩
    exact (by norm_num : (1 / 4 : ℝ≥0∞) ≤ 1 / 2).trans ((half_le_sum_indicator_iff f A).mpr ⟨j, hj⟩)

/-- On a finite sample $x_1, \dots, x_n \in \mathbb{R}_+$ with distinct values, `argmaxFunctional`
applied to $\sum_{j=1}^n \delta_{(j/n, x_j)}$ equals `argmaxFin hn x`. -/
theorem argmaxFunctional_empiricalPointProcess {n : ℕ} (hn : 0 < n) {x : Fin n → RPlus}
    (hx : Injective x) :
    argmaxFunctional (empiricalPointProcess n (empiricalSample x) ()) = argmaxFin hn x := by
  let κ := empiricalPointProcess n (empiricalSample x) ()
  have hmax : (maxFunctional κ).val = (maxFin hn x).val := by
    rw [maxFunctional_empiricalPointProcess hn]
  apply le_antisymm
  · refine csSup_le (by
      refine ⟨0, ?_⟩
      change 1 / 4 ≤ (κ : Measure (I × RPlus))
        (Set.Ici 0 ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val })
      rw [empiricalPointProcess_apply x (measurableSet_Ici_prod_setOf_le_val 0 _),
        quarter_le_sum_indicator_iff]
      exact ⟨argmaxFinIdx hn x, by simp [hmax, apply_argmaxFinIdx]⟩) ?_
    intro t ht
    change 1 / 4 ≤ (κ : Measure (I × RPlus))
      (Set.Ici t ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val }) at ht
    rw [empiricalPointProcess_apply x (measurableSet_Ici_prod_setOf_le_val t _),
      quarter_le_sum_indicator_iff] at ht
    obtain ⟨j, hj⟩ := ht
    simp only [mem_prod, Set.mem_Ici, mem_ofPred_eq] at hj
    have hj_eq : x j = maxFin hn x := by
      apply le_antisymm (le_maxFin hn x j)
      change (maxFin hn x).val ≤ (x j).val
      rw [← hmax]
      exact hj.2
    have hidx := argmaxFinIdx_eq_of_injective hn hx hj_eq
    simpa [argmaxFin_def, hidx] using hj.1
  · by_cases h0 : argmaxFin hn x = 0
    · rw [h0]; exact unitInterval.nonneg'
    · rw [le_argmaxFunctional_iff κ (pos_iff_ne_zero.mpr h0),
        empiricalPointProcess_apply x (measurableSet_Ici_prod_setOf_le_val _ _),
        quarter_le_sum_indicator_iff]
      exact ⟨argmaxFinIdx hn x, by simp [argmaxFin_def, hmax, apply_argmaxFinIdx]⟩

/-- Piecewise-linear real function fixing `(-∞, a]` and `[b, ∞)` and mapping `u ↦ v`. -/
def bumpReal (a u v b x : ℝ) : ℝ :=
  if x ≤ a then x
  else if x ≤ u then a + (v - a) * ((x - a) / (u - a))
  else if x ≤ b then v + (b - v) * ((x - u) / (b - u))
  else x

private lemma bumpReal_le_a {a u v b x : ℝ} (hxa : x ≤ a) : bumpReal a u v b x = x :=
  ite_eq_left hxa

private lemma bumpReal_Ioc_au {a u v b x : ℝ} (hax : a < x) (hxu : x ≤ u) :
    bumpReal a u v b x = a + (v - a) * ((x - a) / (u - a)) := by
  rw [bumpReal, ite_eq_right (not_le.mpr hax), ite_eq_left hxu]

private lemma bumpReal_Ioc_ub {a u v b x : ℝ} (hau : a < u) (hux : u < x) (hxb : x ≤ b) :
    bumpReal a u v b x = v + (b - v) * ((x - u) / (b - u)) := by
  rw [bumpReal, ite_eq_right (not_le.mpr (hau.trans hux)), ite_eq_right (not_le.mpr hux),
    ite_eq_left hxb]

private lemma bumpReal_gt_b {a u v b x : ℝ} (hau : a < u) (hub : u < b) (hbx : b < x) :
    bumpReal a u v b x = x := by
  rw [bumpReal, ite_eq_right (not_le.mpr (hau.trans (hub.trans hbx))),
    ite_eq_right (not_le.mpr (hub.trans hbx)), ite_eq_right (not_le.mpr hbx)]

/-- Left-inverse identity for `bumpReal`. -/
theorem bumpReal_left_inv {a u v b : ℝ} (hau : a < u) (hub : u < b) (hav : a < v)
    (hvb : v < b) (x : ℝ) :
    bumpReal a v u b (bumpReal a u v b x) = x := by
  by_cases hxa : x ≤ a
  · rw [bumpReal_le_a hxa, bumpReal_le_a hxa]
  · push Not at hxa
    by_cases hxu : x ≤ u
    · rw [bumpReal_Ioc_au hxa hxu]
      have hpos : 0 < (x - a) / (u - a) := div_pos (sub_pos.mpr hxa) (sub_pos.mpr hau)
      have hle1 : (x - a) / (u - a) ≤ 1 := (div_le_one (sub_pos.mpr hau)).mpr (by linarith)
      have hgt : a < a + (v - a) * ((x - a) / (u - a)) := by nlinarith [sub_pos.mpr hav]
      have hle : a + (v - a) * ((x - a) / (u - a)) ≤ v := by nlinarith [sub_pos.mpr hav]
      rw [bumpReal_Ioc_au hgt hle]
      field_simp [(sub_pos.mpr hau).ne', (sub_pos.mpr hav).ne']
      ring
    · push Not at hxu
      by_cases hxb : x ≤ b
      · rw [bumpReal_Ioc_ub hau hxu hxb]
        have hpos : 0 < (x - u) / (b - u) := div_pos (sub_pos.mpr hxu) (sub_pos.mpr hub)
        have hle1 : (x - u) / (b - u) ≤ 1 := (div_le_one (sub_pos.mpr hub)).mpr (by linarith)
        have hgt : v < v + (b - v) * ((x - u) / (b - u)) := by nlinarith [sub_pos.mpr hvb]
        have hle : v + (b - v) * ((x - u) / (b - u)) ≤ b := by nlinarith [sub_pos.mpr hvb]
        rw [bumpReal_Ioc_ub hav hgt hle]
        field_simp [(sub_pos.mpr hub).ne', (sub_pos.mpr hvb).ne']
        ring
      · push Not at hxb
        rw [bumpReal_gt_b hau hub hxb, bumpReal_gt_b hav hvb hxb]

/-- Strict monotonicity of `bumpReal`. -/
theorem bumpReal_strictMono {a u v b : ℝ} (hau : a < u) (hub : u < b) (hav : a < v)
    (hvb : v < b) : StrictMono (bumpReal a u v b) := by
  have h1 : ∀ x ≤ a, bumpReal a u v b x ≤ a := fun x hx ↦ (bumpReal_le_a hx).trans_le hx
  have h2 : ∀ x, a < x → x ≤ u → a < bumpReal a u v b x ∧ bumpReal a u v b x ≤ v := by
    intro x hax hxu
    rw [bumpReal_Ioc_au hax hxu]
    have hpos : 0 < (x - a) / (u - a) := div_pos (sub_pos.mpr hax) (sub_pos.mpr hau)
    have hle1 : (x - a) / (u - a) ≤ 1 := (div_le_one (sub_pos.mpr hau)).mpr (by linarith)
    exact ⟨by nlinarith [sub_pos.mpr hav], by nlinarith [sub_pos.mpr hav]⟩
  have h3 : ∀ x, u < x → x ≤ b → v < bumpReal a u v b x ∧ bumpReal a u v b x ≤ b := by
    intro x hux hxb
    rw [bumpReal_Ioc_ub hau hux hxb]
    have hpos : 0 < (x - u) / (b - u) := div_pos (sub_pos.mpr hux) (sub_pos.mpr hub)
    have hle1 : (x - u) / (b - u) ≤ 1 := (div_le_one (sub_pos.mpr hub)).mpr (by linarith)
    exact ⟨by nlinarith [sub_pos.mpr hvb], by nlinarith [sub_pos.mpr hvb]⟩
  have h4 : ∀ x, b < x → b < bumpReal a u v b x := fun x hx ↦ by
    rw [bumpReal_gt_b hau hub hx]; exact hx
  have hseg1 : StrictMonoOn (bumpReal a u v b) (Set.Iic a) := fun x hx y hy hxy ↦ by
    rwa [bumpReal_le_a hx, bumpReal_le_a hy]
  have hseg2 : StrictMonoOn (bumpReal a u v b) (Set.Ioc a u) := fun x hx y hy hxy ↦ by
    rw [bumpReal_Ioc_au hx.1 hx.2, bumpReal_Ioc_au hy.1 hy.2]
    have hpos : 0 < (y - x) / (u - a) := div_pos (sub_pos.mpr hxy) (sub_pos.mpr hau)
    have hdiff : (y - a) / (u - a) - (x - a) / (u - a) = (y - x) / (u - a) := by ring
    nlinarith [sub_pos.mpr hav]
  have hseg3 : StrictMonoOn (bumpReal a u v b) (Set.Ioc u b) := fun x hx y hy hxy ↦ by
    rw [bumpReal_Ioc_ub hau hx.1 hx.2, bumpReal_Ioc_ub hau hy.1 hy.2]
    have hpos : 0 < (y - x) / (b - u) := div_pos (sub_pos.mpr hxy) (sub_pos.mpr hub)
    have hdiff : (y - u) / (b - u) - (x - u) / (b - u) = (y - x) / (b - u) := by ring
    nlinarith [sub_pos.mpr hvb]
  have hseg4 : StrictMonoOn (bumpReal a u v b) (Set.Ioi b) := fun x hx y hy hxy ↦ by
    rwa [bumpReal_gt_b hau hub hx, bumpReal_gt_b hau hub hy]
  intro x y hxy
  by_cases hya : y ≤ a
  · exact hseg1 (hxy.le.trans hya) hya hxy
  · push Not at hya
    by_cases hxa : x ≤ a
    · calc bumpReal a u v b x ≤ a := h1 x hxa
        _ < bumpReal a u v b y := by
          by_cases hyu : y ≤ u
          · exact (h2 y hya hyu).1
          · push Not at hyu
            by_cases hyb : y ≤ b
            · exact hav.trans (h3 y hyu hyb).1
            · push Not at hyb
              exact (hav.trans hvb).trans (h4 y hyb)
    · push Not at hxa
      by_cases hyu : y ≤ u
      · exact hseg2 ⟨hxa, hxy.le.trans hyu⟩ ⟨hya, hyu⟩ hxy
      · push Not at hyu
        by_cases hxu : x ≤ u
        · calc bumpReal a u v b x ≤ v := (h2 x hxa hxu).2
            _ < bumpReal a u v b y := by
              by_cases hyb : y ≤ b
              · exact (h3 y hyu hyb).1
              · push Not at hyb
                exact hvb.trans (h4 y hyb)
        · push Not at hxu
          by_cases hyb : y ≤ b
          · exact hseg3 ⟨hxu, hxy.le.trans hyb⟩ ⟨hyu, hyb⟩ hxy
          · push Not at hyb
            by_cases hxb : x ≤ b
            · exact (h3 x hxu hxb).2.trans_lt (h4 y hyb)
            · push Not at hxb
              exact hseg4 hxb hyb hxy

/-- `bumpReal` maps `[0, 1]` into `[0, 1]`. -/
theorem bumpReal_mem_Icc {a u v b x : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hau : a < u)
    (hub : u < b) (hav : a < v) (hvb : v < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    bumpReal a u v b x ∈ I := by
  have hm := bumpReal_strictMono hau hub hav hvb
  refine ⟨?_, ?_⟩
  · have h0 : bumpReal a u v b 0 = 0 := bumpReal_le_a ha0
    exact h0 ▸ hm.monotone hx0
  · have h1 : bumpReal a u v b 1 = 1 := by
      by_cases hb : b = 1
      · rw [hb, bumpReal_Ioc_ub hau (hb ▸ hub) le_rfl]
        field_simp [(sub_pos.mpr (hb ▸ hub)).ne']
        ring
      · exact bumpReal_gt_b hau hub (lt_of_le_of_ne hb1 hb)
    exact h1 ▸ hm.monotone hx1

/-- Piecewise-linear time change in `ProbabilityTheory.TimeChange01` supported on `[a, b]` and
mapping `u` to `v`. -/
def bumpTimeChange {a u v b : I} (hau : a < u) (hub : u < b) (hav : a < v)
    (hvb : v < b) : ProbabilityTheory.TimeChange01 :=
  let iso : I ≃o I :=
    { toFun := fun t ↦
        ⟨bumpReal a u v b t, bumpReal_mem_Icc a.2.1 b.2.2 hau hub hav hvb t.2.1 t.2.2⟩
      invFun := fun t ↦
        ⟨bumpReal a v u b t, bumpReal_mem_Icc a.2.1 b.2.2 hav hvb hau hub t.2.1 t.2.2⟩
      left_inv := fun t ↦ Subtype.ext (bumpReal_left_inv hau hub hav hvb t)
      right_inv := fun t ↦ Subtype.ext (bumpReal_left_inv hav hvb hau hub t)
      map_rel_iff' := StrictMono.le_iff_le (fun _ _ h ↦ bumpReal_strictMono hau hub hav hvb h) }
  { toEquiv := iso.toEquiv
    continuous_toFun := iso.continuous
    continuous_invFun := iso.symm.continuous
    strictMono' := fun _ _ h ↦ bumpReal_strictMono hau hub hav hvb h }

/-- `bumpTimeChange` maps `u` to `v`. -/
theorem bumpTimeChange_apply_mid {a u v b : I} (hau : a < u) (hub : u < b) (hav : a < v)
    (hvb : v < b) : bumpTimeChange hau hub hav hvb u = v := by
  ext
  change bumpReal a u v b u = v
  rw [bumpReal_Ioc_au hau le_rfl]
  field_simp [(sub_pos.mpr (show (a : ℝ) < (u : ℝ) from hau)).ne']
  ring

/-- `bumpTimeChange` fixes every point to the left of `a`. -/
theorem bumpTimeChange_apply_of_le_left {a u v b : I} (hau : a < u) (hub : u < b)
    (hav : a < v) (hvb : v < b) {t : I} (ht : t ≤ a) :
    bumpTimeChange hau hub hav hvb t = t :=
  Subtype.ext (bumpReal_le_a ht)

/-- `bumpTimeChange` fixes every point to the right of `b`. -/
theorem bumpTimeChange_apply_of_right_le {a u v b : I} (hau : a < u) (hub : u < b)
    (hav : a < v) (hvb : v < b) {t : I} (ht : b ≤ t) :
    bumpTimeChange hau hub hav hvb t = t := by
  ext
  change bumpReal a u v b t = t
  rcases eq_or_lt_of_le ht with rfl | hbt
  · rw [bumpReal_Ioc_ub hau hub le_rfl]
    field_simp [(sub_pos.mpr (show (u : ℝ) < (b : ℝ) from hub)).ne']
    ring
  · exact bumpReal_gt_b hau hub hbt

/-- `bumpTimeChange` maps `[a, b]` into `[a, b]`. -/
theorem bumpTimeChange_mem_Icc {a u v b : I} (hau : a < u) (hub : u < b) (hav : a < v)
    (hvb : v < b) {t : I} (hta : a ≤ t) (htb : t ≤ b) :
    a ≤ bumpTimeChange hau hub hav hvb t ∧ bumpTimeChange hau hub hav hvb t ≤ b :=
  ⟨(bumpTimeChange_apply_of_le_left hau hub hav hvb le_rfl).symm.trans_le
      ((bumpTimeChange hau hub hav hvb).monotone hta),
    ((bumpTimeChange hau hub hav hvb).monotone htb).trans_eq
      (bumpTimeChange_apply_of_right_le hau hub hav hvb le_rfl)⟩

end Functionals

end Papers.arxiv_2503_02473
