module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Chen, J. W. Sanders, "Consciousness
   As Entropy Reduction (Short Version)", arXiv:2510.06297 (v1),
   https://arxiv.org/abs/2510.06297. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06297.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Active-Support Normalization, Simplex Modification, and S2C Trajectories

Zero-sum active-support gradient normalization (`normalizeOn`), feasible affine simplex steps
(`stepSimplex`, `maxStepFraction`), recursive boundary-projecting modification (`modifyDist`),
weighted-entropy and S2C gradients (`weightedEntropyGrad`, `s2cGrad`), discrete S2C trajectories
(`s2cIter`, `s2cTiebreakStep`, `s2cTiebreakIter`), and limiting conscious scenario readouts
(`limitScenario`, `s2cChoice`, `s2cTiebreakChoice`) for the CER model of Yifeng Chen and
J. W. Sanders (`arXiv:2510.06297v1`, Subsections 2.5–2.6, `main.tex:176-218`).

In Definition 5 (`main.tex:205`), the side condition printed for the active normalization domain
$S$ reads $x_{\{r\}} = 0 \iff r \in S$, whereas the preceding paragraph (`main.tex:200`) and
active-face projection algorithm (`main.tex:188, 217`) require $S = \{r \mid x_{\{r\}} > 0\}$
(`activeSupport`). See `Papers/arxiv_2510_06297/README.md` (Formalization Notes).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_06297

open Convexity

/-! ### 1. Zero-sum active-support normalization -/

/-- Zero-sum normalization operator $(y \ast S)_r = y_r - \frac{1}{|S|}\sum_{s \in S} y_s$ for
$r \in S$ and $0$ outside $S$. -/
noncomputable def normalizeOn {Ω : Type*} (y : Ω → ℝ) (S : Finset Ω) : Ω → ℝ :=
  by classical exact fun r ↦ if r ∈ S then y r - (∑ s ∈ S, y s) / (S.card : ℝ) else 0

/-- Evaluation of `normalizeOn y S` on an element $r \in S$. -/
theorem normalizeOn_of_mem {Ω : Type*} (y : Ω → ℝ) {S : Finset Ω} {r : Ω} (hr : r ∈ S) :
    normalizeOn y S r = y r - (∑ s ∈ S, y s) / (S.card : ℝ) := by
  classical simp [normalizeOn, hr]

/-- `normalizeOn y S` vanishes outside $S$. -/
theorem normalizeOn_of_notMem {Ω : Type*} (y : Ω → ℝ) {S : Finset Ω} {r : Ω} (hr : r ∉ S) :
    normalizeOn y S r = 0 := by
  classical simp [normalizeOn, hr]

/-- Zero-sum normalization of any vector on a singleton subset `{r}` vanishes identically. -/
@[simp]
theorem normalizeOn_singleton_eq_zero {Ω : Type*} (y : Ω → ℝ) (r : Ω) :
    normalizeOn y {r} = 0 := by
  ext s
  by_cases hs : s = r
  · subst hs; rw [normalizeOn_of_mem y (Finset.mem_singleton_self s)]; simp
  · exact normalizeOn_of_notMem y (Finset.notMem_singleton.mpr hs)

/-- The sum of `normalizeOn y S` over `S` vanishes. -/
@[simp]
theorem sum_normalizeOn_eq_zero {Ω : Type*} (y : Ω → ℝ) (S : Finset Ω) :
    ∑ r ∈ S, normalizeOn y S r = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    rw [Finset.sum_congr rfl (fun r hr ↦ normalizeOn_of_mem y hr),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard, sub_self]

/-- The sum of `normalizeOn y S` over the whole finite type `Ω` vanishes. -/
@[simp]
theorem sum_univ_normalizeOn_eq_zero {Ω : Type*} [Fintype Ω] (y : Ω → ℝ) (S : Finset Ω) :
    ∑ r : Ω, normalizeOn y S r = 0 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · exact sum_normalizeOn_eq_zero y S
  · exact fun r _ hr ↦ normalizeOn_of_notMem y hr

/-- Normalizing a vector on `S` and then restricting and re-normalizing on `T ⊆ S` agrees with
normalizing directly on `T`. -/
theorem normalizeOn_idempotent_subset {Ω : Type*} (y : Ω → ℝ) {S T : Finset Ω} (hTS : T ⊆ S) :
    normalizeOn (normalizeOn y S) T = normalizeOn y T := by
  ext r
  by_cases hrT : r ∈ T
  · have hrS : r ∈ S := hTS hrT
    have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨r, hrT⟩).ne'
    let c : ℝ := (∑ s ∈ S, y s) / (S.card : ℝ)
    have hsumT : ∑ t ∈ T, normalizeOn y S t = (∑ t ∈ T, y t) - (T.card : ℝ) * c := by
      rw [Finset.sum_congr rfl (fun t ht ↦ normalizeOn_of_mem y (hTS ht)),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [normalizeOn_of_mem _ hrT, normalizeOn_of_mem y hrS, normalizeOn_of_mem y hrT, hsumT]
    field_simp [hcard]; ring
  · rw [normalizeOn_of_notMem _ hrT, normalizeOn_of_notMem _ hrT]

/-- Zero-sum normalization commutes with scalar multiplication. -/
theorem normalizeOn_smul {Ω : Type*} (c : ℝ) (y : Ω → ℝ) (S : Finset Ω) :
    normalizeOn (c • y) S = c • normalizeOn y S := by
  ext r
  by_cases hr : r ∈ S
  · simp only [Pi.smul_apply, smul_eq_mul, normalizeOn_of_mem _ hr, ← Finset.mul_sum]; ring
  · simp [normalizeOn_of_notMem _ hr]

/-- The inner product of any vector `y` with its zero-sum projection `normalizeOn y S` equals the
squared Euclidean norm of `normalizeOn y S` on `S`. -/
theorem sum_mul_normalizeOn_self {Ω : Type*} [Fintype Ω] (y : Ω → ℝ) (S : Finset Ω) :
    ∑ r : Ω, y r * normalizeOn y S r = ∑ r ∈ S, (normalizeOn y S r) ^ 2 := by
  classical
  have hsub : ∑ r : Ω, y r * normalizeOn y S r = ∑ r ∈ S, y r * normalizeOn y S r :=
    (Finset.sum_subset (Finset.subset_univ S)
      fun r _ hr ↦ by rw [normalizeOn_of_notMem y hr, mul_zero]).symm
  rw [hsub]
  let c : ℝ := (∑ s ∈ S, y s) / (S.card : ℝ)
  have hsq : ∑ r ∈ S, (normalizeOn y S r) ^ 2 = ∑ r ∈ S, (y r - c) * normalizeOn y S r :=
    Finset.sum_congr rfl fun r hr ↦ by rw [sq, normalizeOn_of_mem y hr]
  have hlin : ∑ r ∈ S, (y r - c) * normalizeOn y S r =
      (∑ r ∈ S, y r * normalizeOn y S r) - c * ∑ r ∈ S, normalizeOn y S r := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsq, hlin, sum_normalizeOn_eq_zero, mul_zero, sub_zero]

/-- The sum of squares of `normalizeOn y S` over `S` is strictly positive if and only if
`normalizeOn y S ≠ 0`. -/
theorem sum_sq_normalizeOn_pos_iff {Ω : Type*} {y : Ω → ℝ} {S : Finset Ω} :
    0 < ∑ r ∈ S, (normalizeOn y S r) ^ 2 ↔ normalizeOn y S ≠ 0 := by
  refine ⟨fun hpos hzero ↦ by simp [hzero] at hpos, fun hne ↦ ?_⟩
  by_contra hnot
  have hnonneg : ∀ r ∈ S, 0 ≤ (normalizeOn y S r) ^ 2 := fun r _ ↦ sq_nonneg _
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
    (le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg hnonneg))
  exact hne (funext fun r ↦ by
    by_cases hr : r ∈ S
    · exact sq_eq_zero_iff.mp (hall0 r hr)
    · exact normalizeOn_of_notMem y hr)

/-! ### 2. Feasible simplex steps and maximum step fraction -/

private lemma weights_eq_zero_of_notMem_activeSupport {Ω : Type*}
    {x : StdSimplex ℝ Ω} {r : Ω} (hr : r ∉ activeSupport x) : x.weights r = 0 :=
  le_antisymm (not_lt.mp (mt mem_activeSupport.mpr hr)) (x.weights_nonneg r)

/-- Single affine simplex step $x + a (y \ast \mathrm{activeSupport}(x))$ preserving
nonnegativity on `activeSupport x` and unit total mass. -/
noncomputable def stepSimplex {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) (y : Ω → ℝ)
    (a : ℝ) (_ha0 : 0 ≤ a)
    (ha : ∀ r ∈ activeSupport x, 0 ≤ x.weights r + a * normalizeOn y (activeSupport x) r) :
    StdSimplex ℝ Ω :=
  mkSimplex (fun r ↦ x.weights r + a * normalizeOn y (activeSupport x) r)
    (fun r ↦ by
      by_cases hr : r ∈ activeSupport x
      · exact ha r hr
      · rw [weights_eq_zero_of_notMem_activeSupport hr, normalizeOn_of_notMem y hr,
          mul_zero, add_zero])
    (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_univ_normalizeOn_eq_zero,
        mul_zero, add_zero, x.total_of_fintype])

/-- Pointwise coordinate formula for `stepSimplex`. -/
@[simp, grind =]
theorem stepSimplex_weights_apply {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) (y : Ω → ℝ)
    (a : ℝ) (ha0 : 0 ≤ a)
    (ha : ∀ r ∈ activeSupport x, 0 ≤ x.weights r + a * normalizeOn y (activeSupport x) r)
    (r : Ω) :
    (stepSimplex x y a ha0 ha).weights r =
      x.weights r + a * normalizeOn y (activeSupport x) r := by
  simp [stepSimplex]

private lemma negFilter_nonempty_of_normalizeOn_ne_zero {Ω : Type*}
    {S : Finset Ω} {y : Ω → ℝ} (hne : normalizeOn y S ≠ 0) :
    (S.filter (fun r ↦ normalizeOn y S r < 0)).Nonempty := by
  classical
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hnonneg : ∀ r ∈ S, 0 ≤ normalizeOn y S r := fun r hr ↦ by
    by_contra hlt
    exact Finset.notMem_empty r (h_empty ▸ Finset.mem_filter.mpr ⟨hr, lt_of_not_ge hlt⟩)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (sum_normalizeOn_eq_zero y S)
  exact hne (funext fun r ↦ by
    by_cases hr : r ∈ S <;> [exact hzero r hr; exact normalizeOn_of_notMem y hr])

/-- Largest step fraction $a \in (0, 1]$ along `normalizeOn y (activeSupport x)` keeping
$x + a (y \ast \mathrm{activeSupport}(x))$ nonnegative on `activeSupport x`. -/
noncomputable def maxStepFraction {Ω : Type*} [Fintype Ω]
    (x : StdSimplex ℝ Ω) (y : Ω → ℝ) : ℝ := by
  classical
  exact if h : normalizeOn y (activeSupport x) = 0 then 1
  else min 1 (((activeSupport x).filter (fun r ↦ normalizeOn y (activeSupport x) r < 0)).inf'
    (negFilter_nonempty_of_normalizeOn_ne_zero h)
    (fun r ↦ x.weights r / (-normalizeOn y (activeSupport x) r)))

/-- `maxStepFraction x y` is strictly positive for every `x` and `y`. -/
theorem maxStepFraction_pos {Ω : Type*} [Fintype Ω]
    (x : StdSimplex ℝ Ω) (y : Ω → ℝ) : 0 < maxStepFraction x y := by
  classical
  dsimp [maxStepFraction]
  split_ifs with h
  · exact zero_lt_one
  · rw [lt_min_iff, Finset.lt_inf'_iff]
    refine ⟨zero_lt_one, fun r hr ↦ ?_⟩
    obtain ⟨hrS, hrneg⟩ := Finset.mem_filter.mp hr
    exact div_pos (mem_activeSupport.mp hrS) (neg_pos.mpr hrneg)

/-- `maxStepFraction x y` never exceeds $1$. -/
theorem maxStepFraction_le_one {Ω : Type*} [Fintype Ω]
    (x : StdSimplex ℝ Ω) (y : Ω → ℝ) : maxStepFraction x y ≤ 1 := by
  classical
  dsimp [maxStepFraction]
  split_ifs with h
  · exact le_rfl
  · exact min_le_left _ _

/-- Any step size $a \in [0, \mathrm{maxStepFraction}(x, y)]$ keeps all active coordinates
nonnegative. -/
theorem step_nonneg_of_le_maxStepFraction {Ω : Type*} [Fintype Ω]
    {x : StdSimplex ℝ Ω} {y : Ω → ℝ} {a : ℝ}
    (ha : a ∈ Set.Icc 0 (maxStepFraction x y)) :
    ∀ r ∈ activeSupport x, 0 ≤ x.weights r + a * normalizeOn y (activeSupport x) r := by
  classical
  obtain ⟨ha0, ha_le⟩ := ha
  intro r hr
  by_cases h0 : normalizeOn y (activeSupport x) = 0
  · simp [h0, x.weights_nonneg r]
  · rcases le_or_gt 0 (normalizeOn y (activeSupport x) r) with hnonneg | hneg
    · exact add_nonneg (x.weights_nonneg r) (mul_nonneg ha0 hnonneg)
    · have ha_inf : a ≤ ((activeSupport x).filter
          (fun s ↦ normalizeOn y (activeSupport x) s < 0)).inf'
          (negFilter_nonempty_of_normalizeOn_ne_zero h0)
          (fun s ↦ x.weights s / (-normalizeOn y (activeSupport x) s)) := by
        refine ha_le.trans ?_
        dsimp [maxStepFraction]; rw [dite_eq_right h0]; exact min_le_right _ _
      have ha_r := ha_inf.trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hr, hneg⟩))
      have hmul := (le_div_iff₀ (neg_pos.mpr hneg)).mp ha_r
      linarith

/-- Conversely, when `normalizeOn y (activeSupport x) ≠ 0`, any feasible step size $a \le 1$ is
at most `maxStepFraction x y`. -/
theorem le_maxStepFraction_of_step_nonneg {Ω : Type*} [Fintype Ω]
    {x : StdSimplex ℝ Ω} {y : Ω → ℝ} {a : ℝ}
    (hne : normalizeOn y (activeSupport x) ≠ 0) (ha1 : a ≤ 1)
    (hkeep : ∀ r ∈ activeSupport x,
      0 ≤ x.weights r + a * normalizeOn y (activeSupport x) r) :
    a ≤ maxStepFraction x y := by
  classical
  dsimp [maxStepFraction]
  rw [dite_eq_right hne, le_min_iff, Finset.le_inf'_iff]
  refine ⟨ha1, fun r hr ↦ ?_⟩
  obtain ⟨hrS, hneg⟩ := Finset.mem_filter.mp hr
  rw [le_div_iff₀ (neg_pos.mpr hneg)]
  linarith [hkeep r hrS]

/-- Whenever `maxStepFraction x y < 1`, stepping by `maxStepFraction x y` annihilates at least
one coordinate in `activeSupport x`. -/
theorem exists_mem_activeSupport_step_eq_zero_of_lt_one {Ω : Type*} [Fintype Ω]
    {x : StdSimplex ℝ Ω} {y : Ω → ℝ} (hlt : maxStepFraction x y < 1) :
    ∃ r ∈ activeSupport x,
      x.weights r + maxStepFraction x y * normalizeOn y (activeSupport x) r = 0 := by
  classical
  have hne : normalizeOn y (activeSupport x) ≠ 0 := fun h0 ↦ by
    have : maxStepFraction x y = 1 := by simp [maxStepFraction, h0]
    linarith
  let F := (activeSupport x).filter (fun r ↦ normalizeOn y (activeSupport x) r < 0)
  let hF : F.Nonempty := negFilter_nonempty_of_normalizeOn_ne_zero hne
  have hmax : maxStepFraction x y =
      F.inf' hF (fun r ↦ x.weights r / (-normalizeOn y (activeSupport x) r)) := by
    have hdef : maxStepFraction x y =
        min 1 (F.inf' hF (fun r ↦ x.weights r / (-normalizeOn y (activeSupport x) r))) := by
      simp [maxStepFraction, hne, F]
    rcases min_cases 1
      (F.inf' hF (fun r ↦ x.weights r / (-normalizeOn y (activeSupport x) r))) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hdef, hmin] at hlt; exact (lt_irrefl 1 hlt).elim
    · exact hdef.trans hmin
  obtain ⟨r, hrF, hr_eq⟩ := Finset.exists_mem_eq_inf' hF
    (fun r ↦ x.weights r / (-normalizeOn y (activeSupport x) r))
  obtain ⟨hrS, hneg⟩ := Finset.mem_filter.mp hrF
  refine ⟨r, hrS, ?_⟩
  rw [hmax.trans hr_eq]
  have hmul : (x.weights r / -normalizeOn y (activeSupport x) r) *
      (-normalizeOn y (activeSupport x) r) = x.weights r :=
    div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'
  linarith

/-! ### 3. Recursive simplex modification and active-support invariance -/

private lemma activeSupport_stepSimplex_subset {Ω : Type*} [Fintype Ω]
    (x : StdSimplex ℝ Ω) (y : Ω → ℝ) (a : ℝ) (ha0 : 0 ≤ a)
    (ha : ∀ r ∈ activeSupport x, 0 ≤ x.weights r + a * normalizeOn y (activeSupport x) r) :
    activeSupport (stepSimplex x y a ha0 ha) ⊆ activeSupport x := by
  intro r hr
  rw [mem_activeSupport, stepSimplex_weights_apply] at hr
  by_contra hnot
  rw [weights_eq_zero_of_notMem_activeSupport hnot, normalizeOn_of_notMem y hnot,
    mul_zero, add_zero] at hr
  exact lt_irrefl 0 hr

private lemma card_activeSupport_stepSimplex_lt_of_lt_one {Ω : Type*} [Fintype Ω]
    {x : StdSimplex ℝ Ω} {y : Ω → ℝ} (hlt : maxStepFraction x y < 1) :
    (activeSupport (stepSimplex x y (maxStepFraction x y) (maxStepFraction_pos x y).le
      (step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos x y).le, le_rfl⟩))).card <
      (activeSupport x).card := by
  classical
  refine Finset.card_lt_card ⟨activeSupport_stepSimplex_subset _ _ _ _ _, ?_⟩
  obtain ⟨r, hrS, hr0⟩ := exists_mem_activeSupport_step_eq_zero_of_lt_one hlt
  intro hsub
  have hr_in := hsub hrS
  rw [mem_activeSupport, stepSimplex_weights_apply, hr0] at hr_in
  exact lt_irrefl 0 hr_in

/-- Recursive simplex modification operator $x \pm y$ along zero-sum active-face projections. -/
noncomputable def modifyDist {Ω : Type*} [Fintype Ω]
    (x : StdSimplex ℝ Ω) (y : Ω → ℝ) : StdSimplex ℝ Ω := by
  classical
  exact if h0 : normalizeOn y (activeSupport x) = 0 then x
  else
    let a := maxStepFraction x y
    let x' := stepSimplex x y a (maxStepFraction_pos x y).le
      (step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos x y).le, le_rfl⟩)
    if h1 : 1 ≤ a then x'
    else
      have hdec : (activeSupport x').card < (activeSupport x).card :=
        card_activeSupport_stepSimplex_lt_of_lt_one (lt_of_not_ge h1)
      modifyDist x' ((1 - a) • normalizeOn y (activeSupport x))
termination_by (activeSupport x).card

/-- If `y` normalizes to zero on `activeSupport x`, `modifyDist x y` leaves `x` unchanged. -/
theorem modifyDist_of_normalizeOn_eq_zero {Ω : Type*} [Fintype Ω]
    {x : StdSimplex ℝ Ω} {y : Ω → ℝ} (h : normalizeOn y (activeSupport x) = 0) :
    modifyDist x y = x := by
  rw [modifyDist]; exact dite_eq_left h

/-- Modifying any distribution along the zero vector leaves it unchanged. -/
@[simp]
theorem modifyDist_zero {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) :
    modifyDist x 0 = x := by
  refine modifyDist_of_normalizeOn_eq_zero (funext fun r ↦ ?_)
  by_cases hr : r ∈ activeSupport x <;> simp [normalizeOn_of_mem, normalizeOn_of_notMem, hr]

/-- When `normalizeOn y (activeSupport x) ≠ 0` and `maxStepFraction x y = 1`, `modifyDist x y`
completes in a single full step. -/
theorem modifyDist_of_maxStepFraction_eq_one {Ω : Type*} [Fintype Ω]
    {x : StdSimplex ℝ Ω} {y : Ω → ℝ}
    (h0 : normalizeOn y (activeSupport x) ≠ 0) (h1 : maxStepFraction x y = 1) :
    modifyDist x y = stepSimplex x y 1 zero_le_one
      (step_nonneg_of_le_maxStepFraction ⟨zero_le_one, h1.symm.le⟩) := by
  rw [modifyDist, dite_eq_right h0]; dsimp only; rw [dite_eq_left h1.symm.le]
  ext r; simp [h1]

/-- When `maxStepFraction x y < 1`, `modifyDist x y` steps to the boundary face and recurses on
the remaining scaled direction `(1 - a) • normalizeOn y (activeSupport x)`. -/
theorem modifyDist_of_maxStepFraction_lt_one {Ω : Type*} [Fintype Ω]
    {x : StdSimplex ℝ Ω} {y : Ω → ℝ} (h1 : maxStepFraction x y < 1) :
    modifyDist x y = modifyDist
      (stepSimplex x y (maxStepFraction x y) (maxStepFraction_pos x y).le
        (step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos x y).le, le_rfl⟩))
      ((1 - maxStepFraction x y) • normalizeOn y (activeSupport x)) := by
  have h0 : normalizeOn y (activeSupport x) ≠ 0 := fun hz ↦ by
    have : maxStepFraction x y = 1 := by simp [maxStepFraction, hz]
    linarith
  rw [modifyDist, dite_eq_right h0]; dsimp only; rw [dite_eq_right (not_le.mpr h1)]

private lemma activeSupport_modifyDist_subset_aux {Ω : Type*} [Fintype Ω] :
    ∀ n : ℕ, ∀ (x : StdSimplex ℝ Ω) (y : Ω → ℝ), (activeSupport x).card = n →
      activeSupport (modifyDist x y) ⊆ activeSupport x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hcard
    by_cases h0 : normalizeOn y (activeSupport x) = 0
    · rw [modifyDist_of_normalizeOn_eq_zero h0]
    · rcases lt_or_eq_of_le (maxStepFraction_le_one x y) with hlt | heq
      · rw [modifyDist_of_maxStepFraction_lt_one hlt]
        exact (ih _ (hcard ▸ card_activeSupport_stepSimplex_lt_of_lt_one hlt) _ _ rfl).trans
          (activeSupport_stepSimplex_subset _ _ _ _ _)
      · rw [modifyDist_of_maxStepFraction_eq_one h0 heq]
        exact activeSupport_stepSimplex_subset _ _ _ _ _

/-- `modifyDist x y` never activates a coordinate outside `activeSupport x`: zero-probability
scenarios remain zero throughout discrete modification. -/
theorem activeSupport_modifyDist_subset {Ω : Type*} [Fintype Ω]
    (x : StdSimplex ℝ Ω) (y : Ω → ℝ) :
    activeSupport (modifyDist x y) ⊆ activeSupport x :=
  activeSupport_modifyDist_subset_aux (activeSupport x).card x y rfl

private lemma activeSupport_stepSimplex_eq_of_lt_maxStepFraction {Ω : Type*} [Fintype Ω]
    {x : StdSimplex ℝ Ω} {y : Ω → ℝ} {a : ℝ} (ha0 : 0 ≤ a)
    (hlt : a < maxStepFraction x y)
    (hkeep : ∀ r ∈ activeSupport x, 0 ≤ x.weights r + a * normalizeOn y (activeSupport x) r) :
    activeSupport (stepSimplex x y a ha0 hkeep) = activeSupport x := by
  refine Finset.Subset.antisymm (activeSupport_stepSimplex_subset _ _ _ _ _) fun r hr ↦ ?_
  rw [mem_activeSupport, stepSimplex_weights_apply]
  have hxr : 0 < x.weights r := mem_activeSupport.mp hr
  by_cases h0 : normalizeOn y (activeSupport x) = 0
  · simpa [h0] using hxr
  · rcases le_or_gt 0 (normalizeOn y (activeSupport x) r) with hnonneg | hneg
    · exact add_pos_of_pos_of_nonneg hxr (mul_nonneg ha0 hnonneg)
    · have hpos_u : 0 < -normalizeOn y (activeSupport x) r := neg_pos.mpr hneg
      have hm_keep := step_nonneg_of_le_maxStepFraction
        ⟨(maxStepFraction_pos x y).le, le_rfl⟩ r hr
      have ha_div : a < x.weights r / (-normalizeOn y (activeSupport x) r) :=
        lt_of_lt_of_le hlt ((le_div_iff₀ hpos_u).mpr (by linarith))
      linarith [(lt_div_iff₀ hpos_u).mp ha_div]

/-- Recursive equational specification of `modifyDist`: for any feasible step parameter
`a ∈ [0, 1]` keeping active coordinates nonnegative, stepping by `a` and modifying by the
remaining `(1 - a)` fraction produces `modifyDist x y`. -/
theorem modifyDist_eq_step {Ω : Type*} [Fintype Ω]
    (x : StdSimplex ℝ Ω) (y : Ω → ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hkeep : ∀ r ∈ activeSupport x, 0 ≤ x.weights r + a * normalizeOn y (activeSupport x) r) :
    modifyDist x y =
      modifyDist (stepSimplex x y a ha0 hkeep) ((1 - a) • normalizeOn y (activeSupport x)) := by
  by_cases h0 : normalizeOn y (activeSupport x) = 0
  · have hstep : stepSimplex x y a ha0 hkeep = x := by ext r; simp [h0]
    rw [modifyDist_of_normalizeOn_eq_zero h0, hstep, h0, smul_zero, modifyDist_zero]
  · have ham : a ≤ maxStepFraction x y := le_maxStepFraction_of_step_nonneg h0 ha1 hkeep
    rcases lt_or_eq_of_le ham with hlt | rfl
    · let xa := stepSimplex x y a ha0 hkeep
      let ya := (1 - a) • normalizeOn y (activeSupport x)
      have hsupp : activeSupport xa = activeSupport x :=
        activeSupport_stepSimplex_eq_of_lt_maxStepFraction ha0 hlt hkeep
      have h1ma_pos : 0 < 1 - a := sub_pos.mpr (lt_of_lt_of_le hlt (maxStepFraction_le_one x y))
      have hnorm_ya : normalizeOn ya (activeSupport xa) = ya := by
        rw [hsupp, normalizeOn_smul, normalizeOn_idempotent_subset y Finset.Subset.rfl]
      have hya_ne : normalizeOn ya (activeSupport xa) ≠ 0 := by
        rw [hnorm_ya]; exact smul_ne_zero h1ma_pos.ne' h0
      let q := (maxStepFraction x y - a) / (1 - a)
      have hq1 : q ≤ 1 := (div_le_one h1ma_pos).mpr (by linarith [maxStepFraction_le_one x y])
      have hq_keep : ∀ r ∈ activeSupport xa,
          0 ≤ xa.weights r + q * normalizeOn ya (activeSupport xa) r := by
        intro r hr
        rw [hnorm_ya]; dsimp [xa, ya, q]; rw [stepSimplex_weights_apply]
        have hcomb : x.weights r + a * normalizeOn y (activeSupport x) r +
            (maxStepFraction x y - a) / (1 - a) *
              ((1 - a) * normalizeOn y (activeSupport x) r) =
            x.weights r + maxStepFraction x y * normalizeOn y (activeSupport x) r := by
          field_simp [h1ma_pos.ne']; ring
        rw [hcomb]
        exact step_nonneg_of_le_maxStepFraction
          ⟨(maxStepFraction_pos x y).le, le_rfl⟩ r (hsupp ▸ hr)
      have hq_le_max : q ≤ maxStepFraction xa ya :=
        le_maxStepFraction_of_step_nonneg hya_ne hq1 hq_keep
      rcases lt_or_eq_of_le (maxStepFraction_le_one x y) with hm_lt | hm_eq
      · have hmax_eq : maxStepFraction xa ya = q := by
          apply le_antisymm _ hq_le_max
          let c := a + (1 - a) * maxStepFraction xa ya
          have hc1 : c ≤ 1 := by
            linarith [mul_le_of_le_one_right h1ma_pos.le (maxStepFraction_le_one xa ya)]
          have hc_keep : ∀ r ∈ activeSupport x,
              0 ≤ x.weights r + c * normalizeOn y (activeSupport x) r := by
            intro r hr
            have hstep_xa := step_nonneg_of_le_maxStepFraction
              ⟨(maxStepFraction_pos xa ya).le, le_rfl⟩ r (hsupp.symm ▸ hr)
            rw [hnorm_ya] at hstep_xa; dsimp [xa, ya] at hstep_xa
            rw [stepSimplex_weights_apply] at hstep_xa; linarith
          rw [le_div_iff₀ h1ma_pos]
          linarith [le_maxStepFraction_of_step_nonneg h0 hc1 hc_keep]
        have hq_lt_one : maxStepFraction xa ya < 1 :=
          hmax_eq ▸ (div_lt_one h1ma_pos).mpr (by linarith)
        rw [modifyDist_of_maxStepFraction_lt_one hm_lt]
        change _ = modifyDist xa ya
        rw [modifyDist_of_maxStepFraction_lt_one hq_lt_one]
        congr 1 <;> ext r <;>
          simp only [stepSimplex_weights_apply, Pi.smul_apply, smul_eq_mul,
            hmax_eq, hnorm_ya, xa, ya, q] <;>
          field_simp [h1ma_pos.ne'] <;> ring
      · have hq_eq_one : q = 1 := by dsimp [q]; rw [hm_eq, div_self h1ma_pos.ne']
        have hmax_eq_one : maxStepFraction xa ya = 1 :=
          le_antisymm (maxStepFraction_le_one xa ya) (hq_eq_one ▸ hq_le_max)
        rw [modifyDist_of_maxStepFraction_eq_one h0 hm_eq]
        change _ = modifyDist xa ya
        rw [modifyDist_of_maxStepFraction_eq_one hya_ne hmax_eq_one]
        ext r; simp [hnorm_ya, xa, ya]; ring
    · rcases lt_or_eq_of_le (maxStepFraction_le_one x y) with hm_lt | hm_eq
      · exact modifyDist_of_maxStepFraction_lt_one hm_lt
      · rw [modifyDist_of_maxStepFraction_eq_one h0 hm_eq]
        simp only [hm_eq, sub_self, zero_smul, modifyDist_zero]

/-- Modifying `x` along the active-support normalization `normalizeOn y (activeSupport x)` equals
`modifyDist x y`. -/
theorem modifyDist_normalizeOn_self {Ω : Type*} [Fintype Ω]
    (x : StdSimplex ℝ Ω) (y : Ω → ℝ) :
    modifyDist x (normalizeOn y (activeSupport x)) = modifyDist x y := by
  have hidem : normalizeOn (normalizeOn y (activeSupport x)) (activeSupport x) =
      normalizeOn y (activeSupport x) :=
    normalizeOn_idempotent_subset y Finset.Subset.rfl
  have hmax : maxStepFraction x (normalizeOn y (activeSupport x)) = maxStepFraction x y := by
    classical
    simp only [maxStepFraction, hidem]
  have hstep_eq : ∀ (a : ℝ) (ha0 : 0 ≤ a)
      (ha1 : ∀ r ∈ activeSupport x,
        0 ≤ x.weights r + a * normalizeOn (normalizeOn y (activeSupport x)) (activeSupport x) r)
      (ha2 : ∀ r ∈ activeSupport x, 0 ≤ x.weights r + a * normalizeOn y (activeSupport x) r),
      stepSimplex x (normalizeOn y (activeSupport x)) a ha0 ha1 = stepSimplex x y a ha0 ha2 := by
    intro a ha0 ha1 ha2
    ext r
    simp [stepSimplex_weights_apply, hidem]
  by_cases h0 : normalizeOn y (activeSupport x) = 0
  · have h0' : normalizeOn (normalizeOn y (activeSupport x)) (activeSupport x) = 0 := by
      rwa [hidem]
    rw [modifyDist_of_normalizeOn_eq_zero h0', modifyDist_of_normalizeOn_eq_zero h0]
  · have h0' : normalizeOn (normalizeOn y (activeSupport x)) (activeSupport x) ≠ 0 := by
      rwa [hidem]
    rcases lt_or_eq_of_le (maxStepFraction_le_one x y) with hlt | heq
    · have hlt' : maxStepFraction x (normalizeOn y (activeSupport x)) < 1 := hmax ▸ hlt
      rw [modifyDist_of_maxStepFraction_lt_one hlt', modifyDist_of_maxStepFraction_lt_one hlt]
      have hstep_lt := hstep_eq (maxStepFraction x (normalizeOn y (activeSupport x)))
        (maxStepFraction_pos _ _).le
        (step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos _ _).le, le_rfl⟩)
        (by simpa only [hmax] using
          step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos x y).le, le_rfl⟩)
      have hstep_max : stepSimplex x y (maxStepFraction x (normalizeOn y (activeSupport x)))
          (maxStepFraction_pos _ _).le
          (by simpa only [hmax] using
            step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos x y).le, le_rfl⟩) =
          stepSimplex x y (maxStepFraction x y) (maxStepFraction_pos x y).le
            (step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos x y).le, le_rfl⟩) := by
        ext r; simp [stepSimplex_weights_apply, hmax]
      rw [hstep_lt, hstep_max, hmax, hidem]
    · have heq' : maxStepFraction x (normalizeOn y (activeSupport x)) = 1 := hmax.trans heq
      rw [modifyDist_of_maxStepFraction_eq_one h0' heq',
        modifyDist_of_maxStepFraction_eq_one h0 heq]
      exact hstep_eq 1 zero_le_one _ _

/-- Recursive equational specification of `modifyDist` with unnormalized remaining direction
`(1 - a) • y`: for any feasible `a ∈ [0, 1]`, stepping by `a` and modifying by `(1 - a) • y`
produces `modifyDist x y`. -/
theorem modifyDist_eq_step_dir {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) (y : Ω → ℝ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hkeep : ∀ r ∈ activeSupport x, 0 ≤ x.weights r + a * normalizeOn y (activeSupport x) r) :
    modifyDist x y = modifyDist (stepSimplex x y a ha0 hkeep) ((1 - a) • y) := by
  rw [modifyDist_eq_step x y ha0 ha1 hkeep, ← modifyDist_normalizeOn_self _ ((1 - a) • y),
    ← modifyDist_normalizeOn_self _ ((1 - a) • normalizeOn y (activeSupport x)),
    normalizeOn_smul, normalizeOn_smul,
    normalizeOn_idempotent_subset y (activeSupport_stepSimplex_subset _ _ _ _ _)]

/-- The active support of a point-mass distribution `StdSimplex.single r` is `{r}`. -/
@[simp]
theorem activeSupport_single {Ω : Type*} (r : Ω) :
    activeSupport (StdSimplex.single (R := ℝ) r) = {r} := by
  rw [activeSupport_def]
  exact StdSimplex.support_weights_eq_singleton.mpr rfl

/-- Modifying a point-mass distribution `StdSimplex.single r` along any direction `y` leaves it
unchanged. -/
@[simp]
theorem modifyDist_single {Ω : Type*} [Fintype Ω] (r : Ω) (y : Ω → ℝ) :
    modifyDist (StdSimplex.single (R := ℝ) r) y = StdSimplex.single r := by
  apply modifyDist_of_normalizeOn_eq_zero
  rw [activeSupport_single, normalizeOn_singleton_eq_zero]

/-! ### 4. Entropy gradients, discrete S2C trajectories, and conscious readout -/

/-- Coordinate partial derivative vector $(\nabla \mathbf{E}_w(x))_r =
\sum_{S \ni r} w_S \log_2(1 / x_S)$ of weighted general entropy. -/
noncomputable def weightedEntropyGrad {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (x : StdSimplex ℝ Ω) (r : Ω) : ℝ :=
  by classical exact ∑ S : Finset Ω with r ∈ S, w S * Real.logb 2 (1 / subsetProb x S)

/-- Pointwise formula for `weightedEntropyGrad`. -/
theorem weightedEntropyGrad_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Finset Ω → ℝ) (x : StdSimplex ℝ Ω) (r : Ω) :
    weightedEntropyGrad w x r =
      ∑ S : Finset Ω with r ∈ S, w S * Real.logb 2 (1 / subsetProb x S) := by
  simp only [weightedEntropyGrad]; congr 1; ext S; simp

/-- Gradient vector $\nabla \mathbf{SC}_{w, \varepsilon}(x) = \nabla \mathbf{E}_w(x) + \varepsilon$
of the S2C entropy functional. -/
@[expose] noncomputable def s2cGrad {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (x : StdSimplex ℝ Ω) (r : Ω) : ℝ :=
  weightedEntropyGrad w x r + ε r

/-- Pointwise formula for `s2cGrad`. -/
@[simp, grind =]
theorem s2cGrad_apply {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (x : StdSimplex ℝ Ω) (r : Ω) :
    s2cGrad w ε x r = weightedEntropyGrad w x r + ε r := rfl

/-- Discrete S2C gradient-descent simulation $x^{(0)} = x \pm \varepsilon$,
$x^{(k+1)} = x^{(k)} \pm \rho \nabla \mathbf{SC}_{w, \varepsilon}(x^{(k)})$. -/
@[expose] noncomputable def s2cIter {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) :
    ℕ → StdSimplex ℝ Ω
  | 0 => modifyDist x ε
  | k + 1 => modifyDist (s2cIter w ε ρ x k) (ρ • s2cGrad w ε (s2cIter w ε ρ x k))

/-- Initial iterate of `s2cIter`. -/
@[simp, grind =]
theorem s2cIter_zero {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) :
    s2cIter w ε ρ x 0 = modifyDist x ε := rfl

/-- Successor recurrence of `s2cIter`. -/
@[simp, grind =]
theorem s2cIter_succ {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) (k : ℕ) :
    s2cIter w ε ρ x (k + 1) =
      modifyDist (s2cIter w ε ρ x k) (ρ • s2cGrad w ε (s2cIter w ε ρ x k)) := rfl

/-- Symmetry-breaking S2C step that applies pure weighted-entropy descent whenever the active
projected gradient is nonzero and breaks stationary ties via $\rho \varepsilon$ when it vanishes. -/
noncomputable def s2cTiebreakStep {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) : StdSimplex ℝ Ω :=
  by classical exact
    if normalizeOn (weightedEntropyGrad w x) (activeSupport x) = 0 then
      modifyDist x (ρ • ε)
    else
      modifyDist x (ρ • weightedEntropyGrad w x)

/-- Tie-breaking branch when the projected weighted-entropy gradient vanishes on
`activeSupport x`. -/
theorem s2cTiebreakStep_of_eq_zero {Ω : Type*} [Fintype Ω]
    {w : Finset Ω → ℝ} {ε : Ω → ℝ} {ρ : ℝ} {x : StdSimplex ℝ Ω}
    (h : normalizeOn (weightedEntropyGrad w x) (activeSupport x) = 0) :
    s2cTiebreakStep w ε ρ x = modifyDist x (ρ • ε) := by
  classical simp [s2cTiebreakStep, h]

/-- Descent branch when the projected weighted-entropy gradient is nonzero on
`activeSupport x`. -/
theorem s2cTiebreakStep_of_ne_zero {Ω : Type*} [Fintype Ω]
    {w : Finset Ω → ℝ} {ε : Ω → ℝ} {ρ : ℝ} {x : StdSimplex ℝ Ω}
    (h : normalizeOn (weightedEntropyGrad w x) (activeSupport x) ≠ 0) :
    s2cTiebreakStep w ε ρ x = modifyDist x (ρ • weightedEntropyGrad w x) := by
  classical simp [s2cTiebreakStep, h]

/-- A point-mass distribution `StdSimplex.single r` is a fixed point of `s2cTiebreakStep`. -/
@[simp]
theorem s2cTiebreakStep_single {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (r : Ω) :
    s2cTiebreakStep w ε ρ (StdSimplex.single (R := ℝ) r) = StdSimplex.single r := by
  have hz : normalizeOn (weightedEntropyGrad w (StdSimplex.single (R := ℝ) r))
      (activeSupport (StdSimplex.single (R := ℝ) r)) = 0 := by
    rw [activeSupport_single, normalizeOn_singleton_eq_zero]
  rw [s2cTiebreakStep_of_eq_zero hz, modifyDist_single]

/-- Iterated symmetry-breaking S2C trajectory starting at `x`. -/
@[expose] noncomputable def s2cTiebreakIter {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) :
    ℕ → StdSimplex ℝ Ω
  | 0 => x
  | k + 1 => s2cTiebreakStep w ε ρ (s2cTiebreakIter w ε ρ x k)

/-- Initial iterate of `s2cTiebreakIter`. -/
@[simp, grind =]
theorem s2cTiebreakIter_zero {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) :
    s2cTiebreakIter w ε ρ x 0 = x := rfl

/-- Successor recurrence of `s2cTiebreakIter`. -/
@[simp, grind =]
theorem s2cTiebreakIter_succ {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) (k : ℕ) :
    s2cTiebreakIter w ε ρ x (k + 1) =
      s2cTiebreakStep w ε ρ (s2cTiebreakIter w ε ρ x k) := rfl

/-- Extract the limiting conscious scenario of a simplex trajectory that eventually stabilizes
at a point-mass distribution `StdSimplex.single r`. -/
noncomputable def limitScenario {Ω : Type*} [Nonempty Ω]
    (seq : ℕ → StdSimplex ℝ Ω) : Ω :=
  by classical exact
    if h : ∃ r : Ω, ∃ K : ℕ, ∀ k ≥ K, seq k = StdSimplex.single r then
      h.choose
    else
      Classical.arbitrary Ω

/-- Whenever `seq` eventually equals `StdSimplex.single r`, `limitScenario seq` returns `r`. -/
theorem limitScenario_eq_of_eventually_single {Ω : Type*} [Nonempty Ω]
    {seq : ℕ → StdSimplex ℝ Ω} {r : Ω}
    (h : ∃ K : ℕ, ∀ k ≥ K, seq k = StdSimplex.single r) :
    limitScenario seq = r := by
  classical
  have hex : ∃ r' : Ω, ∃ K : ℕ, ∀ k ≥ K, seq k = StdSimplex.single r' := ⟨r, h⟩
  have hdef : limitScenario seq = hex.choose := by simp [limitScenario, hex]
  obtain ⟨K₁, hK₁⟩ := hex.choose_spec
  obtain ⟨K₂, hK₂⟩ := h
  rw [hdef]
  exact StdSimplex.single_injective (R := ℝ)
    ((hK₁ _ (le_max_left K₁ K₂)).symm.trans (hK₂ _ (le_max_right K₁ K₂)))

/-- Conscious scenario readout $\mathit{SC}_{w, \varepsilon, \rho}(x)$ of `s2cIter`. -/
@[expose] noncomputable def s2cChoice {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) : Ω :=
  limitScenario (s2cIter w ε ρ x)

/-- Defining formula for `s2cChoice`. -/
theorem s2cChoice_def {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) :
    s2cChoice w ε ρ x = limitScenario (s2cIter w ε ρ x) := rfl

/-- Conscious scenario readout of the tie-breaking S2C trajectory `s2cTiebreakIter`. -/
@[expose] noncomputable def s2cTiebreakChoice {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) : Ω :=
  limitScenario (s2cTiebreakIter w ε ρ x)

/-- Defining formula for `s2cTiebreakChoice`. -/
theorem s2cTiebreakChoice_def {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) :
    s2cTiebreakChoice w ε ρ x = limitScenario (s2cTiebreakIter w ε ρ x) := rfl

end Papers.arxiv_2510_06297
