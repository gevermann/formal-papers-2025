module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00733.BickelWichura
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Tight
public import PaperLib.Probability.FunctionalLimit.PathConvergence

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap

/-!
# Bickel–Wichura Tightness Criterion on $C([0, T], \mathbb{R})$

Formalization of Theorem 2.1 from Section 2 of
`arXiv:2504.00733`, proved under standard Lean axioms:

1. **Box-clamping extension**: `extendBox` extending $C([0, T], \mathbb{R})$ paths continuously to
   $\mathbb{R}^d$ while preserving rectangular increments and axis vanishing.
2. **Bickel–Wichura tightness criterion on $C([0, T], \mathbb{R})$ (Theorem 2.1)**: a sequence
   of axis-vanishing continuous processes $\{Y_n\}_{n \in \mathbb{N}}$ on $[0, T]$ whose
   rectangular increments satisfy $\mathbb{E}[|\Delta_s Y_n(t)|^\gamma] \le \mu_n((s, t])^\beta$
   with $\mu_n \Rightarrow \mu$ and $\mu$ having continuous marginals has tight laws on
   $C([0, T], \mathbb{R})$ (`isTightMeasureSet_of_rectIncrement_moment_le`).

## Main declarations

* `Papers.arxiv_2504_00733.extendBox`,
  `Papers.arxiv_2504_00733.isTightMeasureSet_of_rectIncrement_moment_le`.

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Theorem 2.1 (, lines 177–183):
    `extendBox`, `isTightMeasureSet_of_rectIncrement_moment_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ContinuousMap

namespace Papers.arxiv_2504_00733

/-! ### 3. Box Extension and Bickel–Wichura Tightness Theorem (Theorem 2.1) -/

section BickelWichuraTightness

variable {d : ℕ}

local instance instCompactSpaceParamBox (T : Fin d → ℝ) : CompactSpace (paramBox T) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Clamping extension of a continuous function `γ : C(paramBox T, ℝ)` on $[0, T]$ (`0 ≤ T`)
to all of $\mathbb{R}^d$, via $x_i \mapsto \max(0, \min(x_i, T_i))$. -/
def extendBox {T : Fin d → ℝ} (hT : 0 ≤ T) (γ : C(paramBox T, ℝ)) (x : Fin d → ℝ) : ℝ :=
  γ ⟨fun i ↦ max 0 (min (x i) (T i)),
    ⟨fun _ ↦ le_max_left 0 _, fun i ↦ max_le (hT i) (min_le_right _ _)⟩⟩

/-- Definitional expansion of `extendBox`. -/
theorem extendBox_def {T : Fin d → ℝ} (hT : 0 ≤ T) (γ : C(paramBox T, ℝ)) (x : Fin d → ℝ) :
    extendBox hT γ x =
      γ ⟨fun i ↦ max 0 (min (x i) (T i)),
        ⟨fun _ ↦ le_max_left 0 _, fun i ↦ max_le (hT i) (min_le_right _ _)⟩⟩ := rfl

/-- On `paramBox T`, `extendBox hT γ` agrees with `γ`. -/
@[simp, grind =]
theorem extendBox_coe {T : Fin d → ℝ} (hT : 0 ≤ T) (γ : C(paramBox T, ℝ)) (t : paramBox T) :
    extendBox hT γ t.1 = γ t := by
  dsimp only [extendBox]; congr 1; ext i; dsimp
  rw [min_eq_left (t.2.2 i), max_eq_right (show (0 : ℝ) ≤ t.1 i from t.2.1 i)]

/-- `extendBox hT γ` is continuous on $\mathbb{R}^d$. -/
theorem continuous_extendBox {T : Fin d → ℝ} (hT : 0 ≤ T) (γ : C(paramBox T, ℝ)) :
    Continuous (extendBox hT γ) :=
  γ.continuous.comp (Continuous.subtype_mk
    (continuous_pi fun i ↦ continuous_const.max ((continuous_apply i).min continuous_const)) _)

/-- For fixed $s, t \in \mathbb{R}^d$,
$\gamma \mapsto \Delta_s (\mathrm{extendBox}\; hT\; \gamma)(t)$
is continuous on $C([0, T], \mathbb{R})$. -/
theorem continuous_rectIncrement_extendBox {T : Fin d → ℝ} (hT : 0 ≤ T) (s t : Fin d → ℝ) :
    Continuous (fun γ : C(paramBox T, ℝ) ↦ rectIncrement (extendBox hT γ) s t) := by
  simp only [rectIncrement_def, extendBox_def]
  refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun J A hJ ih ↦ ?_
  simp_rw [Finset.sum_insert hJ]
  exact (continuous_const.mul (continuous_eval_const _)).add ih

/-- For fixed $s, t \in \mathbb{R}^d$,
$\gamma \mapsto \Delta_s (\mathrm{extendBox}\; hT\; \gamma)(t)$
is Borel-measurable on $C([0, T], \mathbb{R})$. -/
theorem measurable_rectIncrement_extendBox {T : Fin d → ℝ} (hT : 0 ≤ T) (s t : Fin d → ℝ) :
    Measurable (fun γ : C(paramBox T, ℝ) ↦ rectIncrement (extendBox hT γ) s t) :=
  (continuous_rectIncrement_extendBox hT s t).measurable

/-- `VanishesOnAxes (extendBox hT γ)` holds iff `γ` vanishes whenever a coordinate is zero. -/
theorem vanishesOnAxes_extendBox_iff {T : Fin d → ℝ} (hT : 0 ≤ T) (γ : C(paramBox T, ℝ)) :
    VanishesOnAxes (extendBox hT γ) ↔ ∀ t : paramBox T, (∃ i : Fin d, t.1 i = 0) → γ t = 0 := by
  refine ⟨fun h t ht ↦ ?_, fun h x ⟨i, hi⟩ ↦ ?_⟩
  · rw [← extendBox_coe hT γ t]; exact h t.1 ht
  · refine h _ ⟨i, ?_⟩; simp [hi]

private lemma rectIncrement_sub_update_const (f : (Fin d → ℝ) → ℝ) (r : Fin d) (c : ℝ)
    (p q : Fin d → ℝ) :
    rectIncrement (fun u ↦ f u - f (Function.update u r c)) p q = rectIncrement f p q := by
  rw [rectIncrement_def, rectIncrement_def]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_self]
  refine Finset.sum_involution (fun J _ ↦ symmDiff J {r}) (fun J _ ↦ ?_)
    (fun J _ h ↦ ?_) (fun J _ ↦ Finset.mem_univ _) (fun J _ ↦ ?_)
  · have hupd : Function.update (rectCorner p q (symmDiff J {r})) r c =
        Function.update (rectCorner p q J) r c := by
      ext j; by_cases hjr : j = r
      · subst hjr; simp
      · simp [Finset.mem_symmDiff, hjr]
    rw [hupd]
    by_cases hmem : r ∈ J
    · have heq : symmDiff J {r} = J.erase r := by
        ext j; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hjr : j = r <;> simp [hjr, hmem]
      have hcard : (symmDiff J {r}).card + 1 = J.card := by
        rw [heq]; exact Finset.card_erase_add_one hmem
      rw [← hcard, pow_succ]; ring
    · have heq : symmDiff J {r} = insert r J := by
        ext j; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hjr : j = r <;> simp [hjr, hmem]
      have hcard : (symmDiff J {r}).card = J.card + 1 := by
        rw [heq]; exact Finset.card_insert_of_notMem hmem
      rw [hcard, pow_succ]; ring
  · exact fun h_eq ↦ Finset.singleton_ne_empty r (symmDiff_eq_left.mp h_eq)
  · exact symmDiff_symmDiff_cancel_right {r} J

private lemma sum_fin_sub (f : ℕ → ℝ) (d : ℕ) :
    ∑ r : Fin d, (f (r.1 + 1) - f r.1) = f d - f 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

private lemma tendsto_affine_dyadic {a b u : ℝ} (hau : a ≤ u) (hub : u ≤ b) (M : ℕ) (hM : 0 < M) :
    Tendsto (fun m : ℕ ↦
      if a < b then
        a + ((min ⌊(u - a) / (b - a) * ((M * 2 ^ m : ℕ) : ℝ)⌋₊ (M * 2 ^ m) : ℕ) : ℝ) /
          ((M * 2 ^ m : ℕ) : ℝ) * (b - a)
      else a) atTop (𝓝 u) := by
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte]
    have hdiff_pos : 0 < b - a := sub_pos.mpr hab
    have hratio0 : 0 ≤ (u - a) / (b - a) := div_nonneg (sub_nonneg.mpr hau) hdiff_pos.le
    have hratio1 : (u - a) / (b - a) ≤ 1 := (div_le_one hdiff_pos).mpr (sub_le_sub_right hub a)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hε hdiff_pos)
    refine eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩
    have hM2m_ge : (K : ℝ) + 1 ≤ ((M * 2 ^ m : ℕ) : ℝ) := by
      have h2m : K + 1 ≤ 2 ^ m := (Nat.add_le_add_right hm 1).trans Nat.lt_two_pow_self
      exact_mod_cast (show K + 1 ≤ M * 2 ^ m by
        calc K + 1 = 1 * (K + 1) := (one_mul _).symm
          _ ≤ M * 2 ^ m := Nat.mul_le_mul hM h2m)
    have hM2m_pos : (0 : ℝ) < ((M * 2 ^ m : ℕ) : ℝ) := by positivity
    let N_r : ℝ := ((M * 2 ^ m : ℕ) : ℝ)
    let x_sc := (u - a) / (b - a) * N_r
    have hx0 : 0 ≤ x_sc := mul_nonneg hratio0 hM2m_pos.le
    have hx1 : x_sc ≤ N_r := (mul_le_mul_of_nonneg_right hratio1 hM2m_pos.le).trans_eq (one_mul _)
    have hfl_le : ⌊x_sc⌋₊ ≤ M * 2 ^ m := Nat.cast_le.mp ((Nat.floor_le hx0).trans hx1)
    rw [min_eq_left hfl_le, Real.dist_eq]
    have hfl1 : (⌊x_sc⌋₊ : ℝ) ≤ x_sc := Nat.floor_le hx0
    have hfl2 : x_sc < (⌊x_sc⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x_sc
    have hx_eq : (u - a) / (b - a) = x_sc / N_r := by
      dsimp only [x_sc]; rw [mul_div_cancel_right₀ _ hM2m_pos.ne']
    have habs_q : |(⌊x_sc⌋₊ : ℝ) / N_r - (u - a) / (b - a)| ≤ 1 / N_r := by
      rw [hx_eq, ← sub_div, abs_div, abs_of_pos hM2m_pos,
        div_le_div_iff_of_pos_right hM2m_pos, abs_le]
      constructor <;> linarith
    have h_eq_diff : a + (⌊x_sc⌋₊ : ℝ) / N_r * (b - a) - u =
        ((⌊x_sc⌋₊ : ℝ) / N_r - (u - a) / (b - a)) * (b - a) := by field_simp; ring
    rw [h_eq_diff, abs_mul, abs_of_pos hdiff_pos]
    have h1_lt : 1 / N_r < ε / (b - a) :=
      (one_div_le_one_div_of_le (by positivity) hM2m_ge).trans_lt hK
    calc |(⌊x_sc⌋₊ : ℝ) / N_r - (u - a) / (b - a)| * (b - a)
        ≤ 1 / N_r * (b - a) := mul_le_mul_of_nonneg_right habs_q hdiff_pos.le
      _ < (ε / (b - a)) * (b - a) := mul_lt_mul_of_pos_right h1_lt hdiff_pos
      _ = ε := div_mul_cancel₀ _ hdiff_pos.ne'
  · simp only [hab, ↓reduceIte]
    rw [le_antisymm (hub.trans (not_lt.mp hab)) hau]; exact tendsto_const_nhds

private lemma exists_step_measure_Icc_lt {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν_atom : ∀ x : ℝ, ν {x} = 0) {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0∞} (hα : 0 < α) :
    ∃ h > 0, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → v - u ≤ h → ν (Set.Icc u v) < α := by
  have h_pt (x : ℝ) : ∃ m : ℕ, ν (Set.Icc (x - 1 / ((m : ℝ) + 1)) (x + 1 / ((m : ℝ) + 1))) < α := by
    have h_inter : (⋂ m : ℕ, Set.Icc (x - 1 / ((m : ℝ) + 1)) (x + 1 / ((m : ℝ) + 1))) = {x} := by
      ext y; simp only [mem_iInter, mem_Icc, mem_singleton_iff]
      refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h m ↦ by
        subst h; constructor <;> linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]⟩
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; linarith [(h m).2]
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; linarith [(h m).1]
    have ht : Tendsto (fun m : ℕ ↦ ν (Set.Icc (x - 1 / ((m : ℝ) + 1)) (x + 1 / ((m : ℝ) + 1))))
        atTop (𝓝 (ν {x})) := by
      rw [← h_inter]
      refine tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Icc.nullMeasurableSet)
        (fun m n hmn ↦ Set.Icc_subset_Icc ?_ ?_) ⟨0, measure_ne_top ν _⟩
      · have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
      · have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
    rw [hν_atom x] at ht; exact ((tendsto_order.1 ht).2 α hα).exists
  choose m hm using h_pt
  let r (x : ℝ) : ℝ := 1 / (2 * ((m x : ℝ) + 1))
  have hr_pos (x : ℝ) : 0 < r x := by dsimp only [r]; positivity
  have hcov : Set.Icc a b ⊆ ⋃ x ∈ Set.Icc a b, Set.Ioo (x - r x) (x + r x) := fun y hy ↦
    mem_iUnion₂.mpr ⟨y, hy, ⟨by linarith [hr_pos y], by linarith [hr_pos y]⟩⟩
  obtain ⟨F, _, hF_fin, hF_cov⟩ :=
    isCompact_Icc.elim_finite_subcover_image (fun x _ ↦ isOpen_Ioo) hcov
  let Fs : Finset ℝ := hF_fin.toFinset
  have hFs_ne : Fs.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨x, hxF, _⟩ := mem_iUnion₂.mp (hF_cov ⟨le_rfl, hab⟩)
    have : x ∈ Fs := hF_fin.mem_toFinset.mpr hxF
    simp [hemp] at this
  let h : ℝ := Fs.inf' hFs_ne r
  have hh_pos : 0 < h := (Finset.lt_inf'_iff hFs_ne).mpr fun x _ ↦ hr_pos x
  refine ⟨h, hh_pos, fun u v hau huv hvb hvu ↦ ?_⟩
  obtain ⟨x, hxF, hux⟩ := mem_iUnion₂.mp (hF_cov ⟨hau, huv.trans hvb⟩)
  have hh_le : h ≤ r x := Finset.inf'_le r (hF_fin.mem_toFinset.mpr hxF)
  have hsub : Set.Icc u v ⊆ Set.Icc (x - 1 / ((m x : ℝ) + 1)) (x + 1 / ((m x : ℝ) + 1)) := by
    intro y hy
    have h2r : 2 * r x = 1 / ((m x : ℝ) + 1) := by dsimp only [r]; field_simp
    exact ⟨by linarith [hy.1, hux.1, hr_pos x, h2r], by linarith [hy.2, hux.2, hvu, hh_le, h2r]⟩
  exact (measure_mono hsub).trans_lt (hm x)

private def gridPt (T : Fin d → ℝ) (N : ℕ) (i : Fin d) (k : ℕ) : ℝ :=
  (k : ℝ) / (N : ℝ) * T i

private lemma gridPt_self {T : Fin d → ℝ} {N : ℕ} (hN : 0 < N) (i : Fin d) :
    gridPt T N i N = T i := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [gridPt, hN']

private lemma gridPt_mono {T : Fin d → ℝ} (hT : 0 ≤ T) (N : ℕ) (i : Fin d) :
    Monotone (gridPt T N i) := fun _ _ hab ↦ mul_le_mul_of_nonneg_right
  (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg N)) (hT i)

private lemma gridPt_le_T {T : Fin d → ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
    (i : Fin d) {k : ℕ} (hk : k ≤ N) : gridPt T N i k ≤ T i :=
  calc gridPt T N i k ≤ gridPt T N i N := gridPt_mono hT N i hk
    _ = T i := gridPt_self hN i

private lemma exists_gridPt_bracket {T : Fin d → ℝ} (_hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
    (i : Fin d) {x y : ℝ} (hx0 : 0 ≤ x) (hxT : x ≤ T i) (hy0 : 0 ≤ y) (hyT : y ≤ T i)
    (hxy : |x - y| * (N : ℝ) < T i ∨ T i = 0) :
    ∃ k : Fin N,
      gridPt T N i k.1 ≤ x ∧ x ≤ gridPt T N i (min (k.1 + 2) N) ∧
      gridPt T N i k.1 ≤ y ∧ y ≤ gridPt T N i (min (k.1 + 2) N) := by
  rcases hxy with hlt | hTi0
  · have hTi_pos : 0 < T i := lt_of_le_of_lt (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg N)) hlt
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let u := min x y
    let v := max x y
    have hu0 : 0 ≤ u := le_min hx0 hy0
    have hvT : v ≤ T i := max_le hxT hyT
    have huv : v - u < T i / (N : ℝ) := by
      have habs : v - u = |x - y| := by
        rcases le_total x y with h | h
        · simp [u, v, min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        · simp [u, v, min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      rw [habs, lt_div_iff₀ hN_pos]; exact hlt
    let idx := min ⌊u * (N : ℝ) / T i⌋₊ (N - 1)
    have hidx_lt : idx < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)
    have hu_ge : gridPt T N i idx ≤ u := by
      have h1 : (idx : ℝ) ≤ u * (N : ℝ) / T i :=
        (Nat.cast_le.mpr (min_le_left _ _)).trans
          (Nat.floor_le (div_nonneg (mul_nonneg hu0 hN_pos.le) hTi_pos.le))
      dsimp only [gridPt]; rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
      exact (mul_le_mul_of_nonneg_right h1 hTi_pos.le).trans_eq (div_mul_cancel₀ _ hTi_pos.ne')
    have hv_le : v ≤ gridPt T N i (min (idx + 2) N) := by
      rcases le_total N (idx + 2) with hge | hle
      · rw [min_eq_right hge, gridPt_self hN i]; exact hvT
      · rw [min_eq_left hle]
        have hfl_lt : u * (N : ℝ) / T i < (idx : ℝ) + 1 := by
          dsimp only [idx]
          by_cases hcase : ⌊u * (N : ℝ) / T i⌋₊ ≤ N - 1
          · rw [min_eq_left hcase]; exact Nat.lt_floor_add_one _
          · push Not at hcase
            have hidx_eq : idx = N - 1 := min_eq_right hcase.le
            omega
        have hu_lt_grid : u < gridPt T N i (idx + 1) := by
          dsimp only [gridPt]
          rw [Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div, lt_div_iff₀ hN_pos]
          exact (div_lt_iff₀ hTi_pos).mp hfl_lt
        have hstep : gridPt T N i (idx + 1) + T i / (N : ℝ) = gridPt T N i (idx + 2) := by
          dsimp only [gridPt]; push_cast; ring
        linarith
    exact ⟨⟨idx, hidx_lt⟩, hu_ge.trans (min_le_left x y), (le_max_left x y).trans hv_le,
      hu_ge.trans (min_le_right x y), (le_max_right x y).trans hv_le⟩
  · rw [hTi0] at hxT hyT
    refine ⟨⟨0, hN⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [gridPt, hTi0, le_antisymm hxT hx0, le_antisymm hyT hy0]

private lemma card_gridPt_Icc_mem_le_three {T : Fin d → ℝ} {N : ℕ} (hN : 0 < N)
    {r : Fin d} (hTr : 0 < T r) (u : paramBox T) :
    (Finset.univ.filter fun j : Fin N ↦
      u.1 r ∈ Set.Icc (gridPt T N r j.1) (gridPt T N r (min (j.1 + 2) N))).card ≤ 3 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let S := Finset.univ.filter fun j : Fin N ↦
    u.1 r ∈ Set.Icc (gridPt T N r j.1) (gridPt T N r (min (j.1 + 2) N))
  change S.card ≤ 3
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le 3
  · let j₀ := S.min' hne
    have hj₀_mem := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    let j₁ : Fin N := ⟨min (j₀.1 + 1) (N - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩
    let j₂ : Fin N := ⟨min (j₀.1 + 2) (N - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩
    have hsub : S ⊆ {j₀, j₁, j₂} := by
      intro j hj
      have hj_ge : j₀.1 ≤ j.1 := Finset.min'_le S j hj
      have hlt_j : j.1 < j₀.1 + 3 := by
        by_contra hge; push Not at hge
        have h_strict : gridPt T N r (j₀.1 + 2) < gridPt T N r j.1 := by
          dsimp only [gridPt]
          refine mul_lt_mul_of_pos_right (div_lt_div_of_pos_right ?_ hN_pos) hTr
          exact_mod_cast (show j₀.1 + 2 < j.1 by omega)
        have h_min_le : gridPt T N r (min (j₀.1 + 2) N) ≤ gridPt T N r (j₀.1 + 2) := by
          dsimp only [gridPt]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hN_pos.le) hTr.le
        linarith [(Finset.mem_filter.mp hj).2.1, hj₀_mem.2]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h0 : j = j₀
      · exact Or.inl h0
      · right
        have hj_ne0 : j.1 ≠ j₀.1 := fun h ↦ h0 (Fin.ext h)
        by_cases h1 : j.1 = j₀.1 + 1
        · left; ext; simp [j₁, h1, min_eq_left (show j₀.1 + 1 ≤ N - 1 by omega)]
        · right; ext
          have h2 : j.1 = j₀.1 + 2 := by omega
          simp [j₂, h2, min_eq_left (show j₀.1 + 2 ≤ N - 1 by omega)]
    have hcard_le : ({j₀, j₁, j₂} : Finset (Fin N)).card ≤ 3 := by
      linarith [Finset.card_insert_le j₀ {j₁, j₂}, Finset.card_insert_le j₁ {j₂},
        Finset.card_singleton j₂]
    exact (Finset.card_le_card hsub).trans hcard_le

/-- **Bickel–Wichura tightness theorem on $C([0, T], \mathbb{R})$ (Theorem 2.1)**: let $T \in
\mathbb{R}_+^d$ ($0 \le T$) and $\{Y_n\}_{n \in \mathbb{N}}$ be a sequence of measurable
continuous processes on $[0, T]$ vanishing along the coordinate axes. Suppose there exist
$\beta > 1$, $\gamma > 0$, and finite measures $\mu, \{\mu_n\}_{n \in \mathbb{N}}$ on $[0, T]$
such that $\mu_n \Rightarrow \mu$, $\mu$ has continuous (atomless) one-dimensional marginals, and
$\mathbb{E}[|\Delta_s Y_n(t)|^\gamma] \le (\mu_n((s, t]))^\beta$ for all $0 \le s \le t \le T$
and $n \in \mathbb{N}$. Then the sequence of laws of $\{Y_n\}_{n \in \mathbb{N}}$ on
$C([0, T], \mathbb{R})$ is tight. -/
theorem isTightMeasureSet_of_rectIncrement_moment_le
    {T : Fin d → ℝ} (hT : 0 ≤ T)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → Ω n → C(paramBox T, ℝ)}
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_axes : ∀ n ω, VanishesOnAxes (extendBox hT (Y n ω)))
    {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    {μ : FiniteMeasure (paramBox T)} {μs : ℕ → FiniteMeasure (paramBox T)}
    (hμ_tendsto : Tendsto μs atTop (𝓝 μ))
    (hμ_cont : ∀ (i : Fin d) (x : ℝ),
      (μ : Measure (paramBox T)).map (fun t : paramBox T ↦ t.1 i) {x} = 0)
    (hY_int : ∀ (n : ℕ) (s t : Fin d → ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      Integrable (fun ω ↦ |rectIncrement (extendBox hT (Y n ω)) s t| ^ γ) (P n))
    (hY_mom : ∀ (n : ℕ) (s t : Fin d → ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      ∫ ω, |rectIncrement (extendBox hT (Y n ω)) s t| ^ γ ∂(P n) ≤
        ((μs n : Measure (paramBox T)).real {u : paramBox T | u.1 ∈ openClosedRect s t}) ^ β) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (Y n)) := by
  have h_univ_tendsto :
      Tendsto (fun n ↦ (μs n : Measure (paramBox T)).real Set.univ) atTop
        (𝓝 ((μ : Measure (paramBox T)).real Set.univ)) := by
    have ht := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ_tendsto 1
    simp only [FunLike.coe_one, Pi.one_apply, ENNReal.coe_one, lintegral_one] at ht
    exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure (paramBox T)) Set.univ)).comp ht
  obtain ⟨M₀, hM₀⟩ := h_univ_tendsto.bddAbove_range
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hμs_univ_le (n : ℕ) : (μs n : Measure (paramBox T)).real Set.univ ≤ M :=
    (hM₀ ⟨n, rfl⟩).trans (le_max_left M₀ 1)
  refine TauCeti.isTightMeasureSet_of_map_eval_of_continuity_modulus dense_univ ?_ ?_
  · intro t _
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top.ne
    let R : ℝ := max 1 ((2 * M ^ β / ε.toReal) ^ (1 / γ))
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only
    rw [Measure.map_map (ContinuousMap.measurable_eval t) (hY_meas n),
      Measure.map_apply ((ContinuousMap.measurable_eval t).comp (hY_meas n))
        isCompact_Icc.measurableSet.compl]
    have hsub : (fun ω ↦ Y n ω t) ⁻¹' (Set.Icc (-R) R)ᶜ ⊆ {ω | R ^ γ ≤ |Y n ω t| ^ γ} := by
      intro ω hω
      simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le] at hω
      have habs : R ≤ |Y n ω t| := by
        rcases hω with hlt | hgt
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl hgt.le)
      exact Real.rpow_le_rpow hR_pos.le habs hγ.le
    have hY_inc (ω : Ω n) : Y n ω t = rectIncrement (extendBox hT (Y n ω)) 0 t.1 := by
      rw [rectIncrement_zero_left_of_vanishesOnAxes (hY_axes n ω) t.1, extendBox_coe]
    have hmarkov : R ^ γ * (P n).real {ω | R ^ γ ≤ |Y n ω t| ^ γ} ≤
        ∫ ω, |Y n ω t| ^ γ ∂(P n) := by
      have hint : Integrable (fun ω ↦ |Y n ω t| ^ γ) (P n) := by
        simpa only [hY_inc] using hY_int n 0 t.1 le_rfl t.2.1 t.2.2
      exact mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint (R ^ γ)
    have hmom : ∫ ω, |Y n ω t| ^ γ ∂(P n) ≤ M ^ β := by
      simp_rw [hY_inc]
      refine (hY_mom n 0 t.1 le_rfl t.2.1 t.2.2).trans ?_
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg
        ((measureReal_mono (Set.subset_univ _)).trans (hμs_univ_le n)) (zero_lt_one.trans hβ).le
    have hRγ_pos : 0 < R ^ γ := Real.rpow_pos_of_pos hR_pos γ
    have hRγ_ge : 2 * M ^ β / ε.toReal ≤ R ^ γ := by
      calc 2 * M ^ β / ε.toReal
          = ((2 * M ^ β / ε.toReal) ^ (1 / γ)) ^ γ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
        _ ≤ R ^ γ := Real.rpow_le_rpow (by positivity) (le_max_right 1 _) hγ.le
    have hreal_le : (P n).real ((fun ω ↦ Y n ω t) ⁻¹' (Set.Icc (-R) R)ᶜ) ≤ ε.toReal := by
      have h1 : (P n).real ((fun ω ↦ Y n ω t) ⁻¹' (Set.Icc (-R) R)ᶜ) ≤ M ^ β / R ^ γ := by
        refine (measureReal_mono hsub).trans ?_
        rw [le_div_iff₀' hRγ_pos]; exact hmarkov.trans hmom
      have h2 : M ^ β / R ^ γ ≤ ε.toReal / 2 := by
        rw [div_le_div_iff₀ hRγ_pos two_pos]
        have := (div_le_iff₀ hε_pos).mp hRγ_ge; linarith
      linarith
    have hmeas_eq : (P n) ((fun f ↦ f t) ∘ Y n ⁻¹' (Set.Icc (-R) R)ᶜ) =
        (P n) ((fun ω ↦ Y n ω t) ⁻¹' (Set.Icc (-R) R)ᶜ) := rfl
    rw [hmeas_eq, ← ENNReal.ofReal_toReal (measure_ne_top (P n) _)]
    exact (ENNReal.ofReal_le_ofReal hreal_le).trans_eq (ENNReal.ofReal_toReal hε_top.ne)
  · intro η hη ε' hε'
    by_cases hT0 : ∀ i : Fin d, T i = 0
    · refine ⟨1, zero_lt_one, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hemp : {γ' : C(paramBox T, ℝ) |
          ∃ s t : paramBox T, dist s t < 1 ∧ η ≤ dist (γ' s) (γ' t)} = ∅ := by
        ext γ'; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro s t _
        have hst : s = t := by
          ext i
          exact (le_antisymm ((s.2.2 i).trans_eq (hT0 i)) (s.2.1 i)).trans
            (le_antisymm ((t.2.2 i).trans_eq (hT0 i)) (t.2.1 i)).symm
        subst hst; simp [hη]
      rw [hemp, measure_empty]; exact bot_le
    · push Not at hT0
      obtain ⟨i₀, hi₀⟩ := hT0
      have hd_pos : 0 < d := Fin.pos i₀
      have : Nonempty (Fin d) := ⟨i₀⟩
      have hTi₀_pos : 0 < T i₀ := lt_of_le_of_ne (hT i₀) (Ne.symm hi₀)
      rcases eq_top_or_lt_top ε' with rfl | hε'_top
      · exact ⟨1, zero_lt_one, fun _ _ ↦ le_top⟩
      have hε'_pos : 0 < ε'.toReal := ENNReal.toReal_pos hε'.ne' hε'_top.ne
      let K_bw : ℝ := bickelWichuraConst d β γ
      have hK_bw_pos : 0 < K_bw := lt_of_lt_of_le zero_lt_one (one_le_bickelWichuraConst d β γ)
      let η_step : ℝ := η / (3 * (d : ℝ))
      have hη_step_pos : 0 < η_step := by
        have : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos; positivity
      let denom : ℝ := K_bw * η_step ^ (-γ) * (d : ℝ) * (3 * M) + 1
      have hdenom_pos : 0 < denom := by
        have : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos; positivity
      let target : ℝ := (ε'.toReal / (2 * denom)) ^ (1 / (β - 1))
      have htarget_pos : 0 < target := Real.rpow_pos_of_pos (by positivity) _
      let α : ℝ := target / 2
      have hα_pos : 0 < α := half_pos htarget_pos
      choose h_coord hh_pos hh_lt using fun i : Fin d ↦
        exists_step_measure_Icc_lt (hμ_cont i) (hT i) (ENNReal.ofReal_pos.mpr hα_pos)
      let h_min : ℝ := Finset.univ.inf' Finset.univ_nonempty h_coord
      have hh_min_pos : 0 < h_min :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hh_pos i
      let T_max : ℝ := Finset.univ.sup' Finset.univ_nonempty T
      have hT_max_pos : 0 < T_max := lt_of_lt_of_le hTi₀_pos (Finset.le_sup' T (Finset.mem_univ i₀))
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * T_max / h_min)
      have hN_pos : 0 < N := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0
        simp at hN_gt; linarith [show 0 < 2 * T_max / h_min by positivity]
      have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      let stripClosed (r : Fin d) (j : Fin N) : Set (paramBox T) :=
        {u : paramBox T | u.1 r ∈ Set.Icc (gridPt T N r j.1) (gridPt T N r (min (j.1 + 2) N))}
      have hstripClosed_isClosed (r : Fin d) (j : Fin N) : IsClosed (stripClosed r j) :=
        isClosed_Icc.preimage ((continuous_apply r).comp continuous_subtype_val)
      have hμ_strip_lt (r : Fin d) (j : Fin N) :
          (μ : Measure (paramBox T)) (stripClosed r j) < ENNReal.ofReal α := by
        have hmap_eq : (μ : Measure (paramBox T)) (stripClosed r j) =
            ((μ : Measure (paramBox T)).map (fun t : paramBox T ↦ t.1 r))
              (Set.Icc (gridPt T N r j.1) (gridPt T N r (min (j.1 + 2) N))) :=
          (Measure.map_apply ((continuous_apply r).comp continuous_subtype_val).measurable
            measurableSet_Icc).symm
        rw [hmap_eq]
        refine hh_lt r _ _
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hT r))
          (gridPt_mono hT N r (Nat.le_min.mpr ⟨Nat.le_add_right _ _, j.2.le⟩))
          (gridPt_le_T hT hN_pos r (min_le_right _ _)) ?_
        have hsub_eq : gridPt T N r (min (j.1 + 2) N) - gridPt T N r j.1 =
            (((min (j.1 + 2) N : ℕ) : ℝ) - (j.1 : ℝ)) / (N : ℝ) * T r := by
          dsimp only [gridPt]; ring
        rw [hsub_eq]
        have hdiff_le : ((min (j.1 + 2) N : ℕ) : ℝ) - (j.1 : ℝ) ≤ 2 := by
          have : ((min (j.1 + 2) N : ℕ) : ℝ) ≤ (j.1 : ℝ) + 2 := by
            exact_mod_cast (min_le_left (j.1 + 2) N)
          linarith
        have hTr_le : T r ≤ T_max := Finset.le_sup' T (Finset.mem_univ r)
        have hTr0 : 0 ≤ T r := hT r
        have h1 : (((min (j.1 + 2) N : ℕ) : ℝ) - (j.1 : ℝ)) / (N : ℝ) * T r ≤
            2 / (N : ℝ) * T_max := by gcongr
        have h2 : 2 / (N : ℝ) * T_max ≤ h_min := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hN_real_pos]
          have := (div_lt_iff₀ hh_min_pos).mp hN_gt; linarith
        exact (h1.trans h2).trans (Finset.inf'_le h_coord (Finset.mem_univ r))
      have h_ev_all : ∀ᶠ n in atTop, ∀ (r : Fin d) (j : Fin N),
          (μs n : Measure (paramBox T)) (stripClosed r j) < ENNReal.ofReal α := by
        have hall := (Filter.eventually_all (ι := Fin d × Fin N)).mpr fun p ↦
          eventually_lt_of_limsup_lt
            ((FiniteMeasure.limsup_measure_closed_le_of_tendsto hμ_tendsto
              (hstripClosed_isClosed p.1 p.2)).trans_lt (hμ_strip_lt p.1 p.2))
        exact hall.mono fun n hn r j ↦ hn (r, j)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_ev_all
      let posCoords : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 0 < T i
      have hpos_ne : posCoords.Nonempty :=
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hTi₀_pos⟩⟩
      let δ_tail : ℝ := (posCoords.inf' hpos_ne T) / (N : ℝ)
      have hδ_tail_pos : 0 < δ_tail := by
        have hinf_pos : 0 < posCoords.inf' hpos_ne T :=
          (Finset.lt_inf'_iff hpos_ne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
        positivity
      have h_tail_bound (n : ℕ) (hn : N₁ ≤ n) :
          ((P n).map (Y n))
            {γ' | ∃ s t : paramBox T, dist s t < δ_tail ∧ η ≤ dist (γ' s) (γ' t)} ≤ ε' := by
        let a_rj (r : Fin d) (j : Fin N) : ℝ := gridPt T N r j.1
        let b_rj (r : Fin d) (j : Fin N) : ℝ := gridPt T N r (min (j.1 + 2) N)
        let refGrid (r : Fin d) (j : Fin N) (m : ℕ) (i : Fin d) (k : ℕ) : ℝ :=
          if i = r then
            a_rj r j + (k : ℝ) / ((1 * 2 ^ m : ℕ) : ℝ) * (b_rj r j - a_rj r j)
          else (k : ℝ) / ((N * 2 ^ m : ℕ) : ℝ) * T i
        let refSize (r : Fin d) (m : ℕ) (i : Fin d) : ℕ :=
          if i = r then 1 * 2 ^ m else N * 2 ^ m
        let shiftVal (r : Fin d) (j : Fin N) (γ' : C(paramBox T, ℝ)) (u : Fin d → ℝ) : ℝ :=
          extendBox hT γ' u - extendBox hT γ' (Function.update u r (a_rj r j))
        let E_m (m : ℕ) : Set C(paramBox T, ℝ) :=
          ⋃ (r ∈ posCoords) (j : Fin N),
            {γ' | η_step ≤ Finset.univ.sup' Finset.univ_nonempty
              fun a : (i : Fin d) → Fin (refSize r m i + 1) ↦
                |shiftVal r j γ' (fun i ↦ refGrid r j m i (a i))|}
        have hE_mono : Monotone E_m := by
          intro m₁ m₂ hm₁₂ γ' hγ'
          simp only [E_m, mem_iUnion] at hγ' ⊢
          obtain ⟨r, hr_pos, j, hsup⟩ := hγ'
          change η_step ≤ _ at hsup; refine ⟨r, hr_pos, j, ?_⟩
          obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun a : (i : Fin d) → Fin (refSize r m₁ i + 1) ↦
              |shiftVal r j γ' (fun i ↦ refGrid r j m₁ i (a i))|)
          rw [ha] at hsup
          let k_pow := 2 ^ (m₂ - m₁)
          have hk_pow_pos : 0 < k_pow := pow_pos (by decide) _
          have hpow_mul : 2 ^ m₁ * k_pow = 2 ^ m₂ := by
            dsimp only [k_pow]; rw [← pow_add, Nat.add_sub_of_le hm₁₂]
          let a' : (i : Fin d) → Fin (refSize r m₂ i + 1) := fun i ↦
            ⟨(a i).1 * k_pow, by
              dsimp only [refSize]
              split_ifs with hir
              · have hai : (a i).1 ≤ 1 * 2 ^ m₁ := by
                  have := (a i).2; dsimp only [refSize] at this; simp [hir] at this; omega
                have : (a i).1 * k_pow ≤ 1 * 2 ^ m₂ := by
                  calc (a i).1 * k_pow ≤ (1 * 2 ^ m₁) * k_pow := Nat.mul_le_mul_right _ hai
                    _ = 1 * 2 ^ m₂ := by rw [mul_assoc, hpow_mul]
                omega
              · have hai : (a i).1 ≤ N * 2 ^ m₁ := by
                  have := (a i).2; dsimp only [refSize] at this; simp [hir] at this; omega
                have : (a i).1 * k_pow ≤ N * 2 ^ m₂ := by
                  calc (a i).1 * k_pow ≤ (N * 2 ^ m₁) * k_pow := Nat.mul_le_mul_right _ hai
                    _ = N * 2 ^ m₂ := by rw [mul_assoc, hpow_mul]
                omega⟩
          have hgrid_eq : (fun i ↦ refGrid r j m₂ i (a' i)) =
              (fun i ↦ refGrid r j m₁ i (a i)) := by
            ext i; dsimp only [refGrid, a']
            have hk_ne : ((k_pow : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pow_pos.ne'
            split_ifs with hir <;>
              · congr 1; rw [← hpow_mul]; push_cast; field_simp
          change η_step ≤ Finset.univ.sup' Finset.univ_nonempty
            fun b : (i : Fin d) → Fin (refSize r m₂ i + 1) ↦
              |shiftVal r j γ' (fun i ↦ refGrid r j m₂ i (b i))|
          have hle := Finset.le_sup'_of_le
            (fun b : (i : Fin d) → Fin (refSize r m₂ i + 1) ↦
              |shiftVal r j γ' (fun i ↦ refGrid r j m₂ i (b i))|)
            (Finset.mem_univ a') le_rfl
          rw [hgrid_eq] at hle; exact hsup.trans hle
        have hbad_sub :
            {γ' : C(paramBox T, ℝ) |
              ∃ s t : paramBox T, dist s t < δ_tail ∧ η ≤ dist (γ' s) (γ' t)} ⊆
              ⋃ m : ℕ, E_m m := by
          intro γ' hγ'
          by_contra hnot
          simp only [mem_iUnion, E_m, mem_ofPred_eq, not_exists, not_le] at hnot
          obtain ⟨s, t, hst, hη_le⟩ := hγ'
          have hcoord_bracket (i : Fin d) :
              ∃ k : Fin N, a_rj i k ≤ s.1 i ∧ s.1 i ≤ b_rj i k ∧
                a_rj i k ≤ t.1 i ∧ t.1 i ≤ b_rj i k := by
            refine exists_gridPt_bracket hT hN_pos i (s.2.1 i) (s.2.2 i) (t.2.1 i) (t.2.2 i) ?_
            by_cases hTi : 0 < T i
            · left
              have hdist_i : |s.1 i - t.1 i| ≤ dist s t := by
                simpa [Subtype.dist_eq, Real.dist_eq] using dist_le_pi_dist s.1 t.1 i
              have hlt2 : |s.1 i - t.1 i| * (N : ℝ) < posCoords.inf' hpos_ne T :=
                (lt_div_iff₀ hN_real_pos).mp (hdist_i.trans_lt hst)
              exact hlt2.trans_le
                (Finset.inf'_le T (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hTi⟩))
            · right; push Not at hTi; exact le_antisymm hTi (hT i)
          choose k_box hk_box using hcoord_bracket
          let base : Fin d → ℝ := fun i ↦ a_rj i (k_box i)
          have hshift_le (r : Fin d) (hr_pos : r ∈ posCoords) (u : Fin d → ℝ)
              (hu_r0 : a_rj r (k_box r) ≤ u r) (hu_r1 : u r ≤ b_rj r (k_box r))
              (hu_box : ∀ i ≠ r, 0 ≤ u i ∧ u i ≤ T i) :
              |shiftVal r (k_box r) γ' u| ≤ η_step := by
            let approx (m : ℕ) (i : Fin d) : Fin (refSize r m i + 1) :=
              if hir : i = r then
                ⟨min ⌊(u r - a_rj r (k_box r)) / (b_rj r (k_box r) - a_rj r (k_box r)) *
                  ((1 * 2 ^ m : ℕ) : ℝ)⌋₊ (1 * 2 ^ m), by dsimp only [refSize]; simp [hir]⟩
              else
                ⟨min ⌊u i / T i * ((N * 2 ^ m : ℕ) : ℝ)⌋₊ (N * 2 ^ m), by
                  dsimp only [refSize]; simp [hir]⟩
            have happrox_tendsto :
                Tendsto (fun m ↦ fun i ↦ refGrid r (k_box r) m i (approx m i)) atTop (𝓝 u) := by
              rw [tendsto_pi_nhds]; intro i; dsimp only [refGrid, approx]
              split_ifs with hir
              · subst hir
                refine (tendsto_affine_dyadic hu_r0 hu_r1 1 zero_lt_one).congr fun m ↦ ?_
                by_cases hab : a_rj i (k_box i) < b_rj i (k_box i)
                · simp [hab]
                · have heq : b_rj i (k_box i) = a_rj i (k_box i) :=
                    le_antisymm (not_lt.mp hab) (hu_r0.trans hu_r1)
                  simp [heq]
              · refine (tendsto_affine_dyadic (hu_box i hir).1 (hu_box i hir).2 N hN_pos).congr
                  fun m ↦ ?_
                by_cases hTi : 0 < T i
                · simp [hTi]
                · have hTi0 : T i = 0 := le_antisymm (not_lt.mp hTi) (hT i)
                  simp [hTi0]
            have hcont_upd :
                Continuous (fun x : Fin d → ℝ ↦ Function.update x r (a_rj r (k_box r))) := by
              refine continuous_pi fun j ↦ ?_
              by_cases hjr : j = r
              · subst hjr; simp [continuous_const]
              · simp only [Function.update, dite_eq_right hjr]; exact continuous_apply j
            have hcont_shift : Continuous (shiftVal r (k_box r) γ') :=
              (continuous_extendBox hT γ').sub ((continuous_extendBox hT γ').comp hcont_upd)
            refine le_of_tendsto'
              ((continuous_abs.tendsto _).comp ((hcont_shift.tendsto u).comp happrox_tendsto))
              fun m ↦ ?_
            exact ((Finset.le_sup'_of_le
              (fun a : (i : Fin d) → Fin (refSize r m i + 1) ↦
                |shiftVal r (k_box r) γ' (fun i ↦ refGrid r (k_box r) m i (a i))|)
              (Finset.mem_univ (approx m)) le_rfl).trans_lt (hnot m r hr_pos (k_box r))).le
          have htelescope (x : paramBox T)
              (hx : ∀ i : Fin d, a_rj i (k_box i) ≤ x.1 i ∧ x.1 i ≤ b_rj i (k_box i)) :
              |γ' x - extendBox hT γ' base| ≤ (d : ℝ) * η_step := by
            rw [← extendBox_coe hT γ' x]
            let z (m : ℕ) : Fin d → ℝ := fun i ↦ if i.1 < m then x.1 i else base i
            have hz0 : z 0 = base := by ext i; simp [z]
            have hzd : z d = x.1 := by ext i; simp [z, i.2]
            rw [← hz0, ← hzd, ← sum_fin_sub (fun m ↦ extendBox hT γ' (z m)) d]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hterm (r : Fin d) :
                |extendBox hT γ' (z (r.1 + 1)) - extendBox hT γ' (z r.1)| ≤ η_step := by
              by_cases hr_pos : r ∈ posCoords
              · have hz_upd : z r.1 = Function.update (z (r.1 + 1)) r (a_rj r (k_box r)) := by
                  ext i; dsimp only [z, Function.update, base]
                  by_cases hir : i = r
                  · subst hir; simp
                  · have hne : i.1 ≠ r.1 := Fin.val_ne_of_ne hir
                    have hiff : i.1 < r.1 ↔ i.1 < r.1 + 1 := by omega
                    simp [hir, hiff]
                have heq_shift :
                    extendBox hT γ' (z (r.1 + 1)) - extendBox hT γ' (z r.1) =
                      shiftVal r (k_box r) γ' (z (r.1 + 1)) := by rw [hz_upd]
                rw [heq_shift]
                refine hshift_le r hr_pos (z (r.1 + 1)) (by simp [z, (hx r).1])
                  (by simp [z, (hx r).2]) fun i _ ↦ ?_
                dsimp only [z]; split_ifs
                · exact ⟨x.2.1 i, x.2.2 i⟩
                · exact ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hT i),
                    gridPt_le_T hT hN_pos i (k_box i).2.le⟩
              · have hTr0 : T r = 0 := by
                  simp only [posCoords, Finset.mem_filter, Finset.mem_univ, true_and,
                    not_lt] at hr_pos
                  exact le_antisymm hr_pos (hT r)
                have hzr_eq : z (r.1 + 1) = z r.1 := by
                  ext i; by_cases hir : i = r
                  · subst hir
                    have hxr0 : x.1 i = 0 := le_antisymm ((x.2.2 i).trans_eq hTr0) (x.2.1 i)
                    simp [z, base, a_rj, gridPt, hxr0, hTr0]
                  · dsimp only [z]
                    have hne : i.1 ≠ r.1 := Fin.val_ne_of_ne hir
                    have hiff : i.1 < r.1 + 1 ↔ i.1 < r.1 := by omega
                    simp [hiff]
                rw [hzr_eq, sub_self, abs_zero]; exact hη_step_pos.le
            calc ∑ r : Fin d, |extendBox hT γ' (z (r.1 + 1)) - extendBox hT γ' (z r.1)|
                ≤ ∑ _r : Fin d, η_step := Finset.sum_le_sum fun r _ ↦ hterm r
              _ = (d : ℝ) * η_step := by simp
          have hs_dist := htelescope s fun i ↦ ⟨(hk_box i).1, (hk_box i).2.1⟩
          have ht_dist := htelescope t fun i ↦ ⟨(hk_box i).2.2.1, (hk_box i).2.2.2⟩
          have h2d : 2 * ((d : ℝ) * η_step) = 2 / 3 * η := by
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
            dsimp only [η_step]; field_simp
          rw [Real.dist_eq] at hη_le
          have htri := abs_sub_le (γ' s) (extendBox hT γ' base) (γ' t)
          rw [abs_sub_comm (extendBox hT γ' base) (γ' t)] at htri
          linarith
        have h_piece_bound (r : Fin d) (j : Fin N) (m : ℕ) :
            ((P n).map (Y n)).real
              {γ' | η_step ≤ Finset.univ.sup' Finset.univ_nonempty
                fun a : (i : Fin d) → Fin (refSize r m i + 1) ↦
                  |shiftVal r j γ' (fun i ↦ refGrid r j m i (a i))|} ≤
              K_bw * η_step ^ (-γ) *
                ((μs n : Measure (paramBox T)).real (stripClosed r j)) ^ β := by
          let E_ev : Set C(paramBox T, ℝ) :=
            {γ' | η_step ≤ Finset.univ.sup' Finset.univ_nonempty
              fun a : (i : Fin d) → Fin (refSize r m i + 1) ↦
                |shiftVal r j γ' (fun i ↦ refGrid r j m i (a i))|}
          have hE_ev_meas : MeasurableSet E_ev := by
            have hcont : Continuous (fun γ' : C(paramBox T, ℝ) ↦
                Finset.univ.sup' Finset.univ_nonempty
                  fun a : (i : Fin d) → Fin (refSize r m i + 1) ↦
                    |shiftVal r j γ' (fun i ↦ refGrid r j m i (a i))|) :=
              Continuous.finset_sup'_apply Finset.univ_nonempty fun _ _ ↦
                ((continuous_eval_const _).sub (continuous_eval_const _)).abs
            exact isClosed_Ici.preimage hcont |>.measurableSet
          rw [Measure.real, Measure.map_apply (hY_meas n) hE_ev_meas]
          let ν_n : Measure (Fin d → ℝ) := (μs n : Measure (paramBox T)).map Subtype.val
          have hν_n_rect (p q : Fin d → ℝ) :
              ν_n.real (openClosedRect p q) =
                (μs n : Measure (paramBox T)).real {u : paramBox T | u.1 ∈ openClosedRect p q} := by
            simp only [Measure.real, ν_n]
            rw [Measure.map_apply continuous_subtype_val.measurable
              (measurableSet_openClosedRect p q)]
            rfl
          let X_proc : (Fin d → ℝ) → Ω n → ℝ := fun x ω ↦ shiftVal r j (Y n ω) x
          have hgrid_mono (i : Fin d) : Monotone (refGrid r j m i) := by
            intro a b hab; dsimp only [refGrid]
            split_ifs with hir
            · have hab_le : a_rj r j ≤ b_rj r j :=
                gridPt_mono hT N r (Nat.le_min.mpr ⟨Nat.le_add_right _ _, j.2.le⟩)
              gcongr
            · exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg _)) (hT i)
          have hX_face (x : Fin d → ℝ) (ω : Ω n) (hx : ∃ i : Fin d, x i = refGrid r j m i 0) :
              X_proc x ω = 0 := by
            obtain ⟨i, hi⟩ := hx; dsimp only [X_proc, shiftVal]
            by_cases hir : i = r
            · subst hir; have hxr : x i = a_rj i j := by simpa [refGrid] using hi
              have hupd : Function.update x i (a_rj i j) = x :=
                Function.update_eq_self_iff.mpr hxr.symm
              rw [hupd, sub_self]
            · have hxi0 : x i = 0 := by simpa [refGrid, hir] using hi
              rw [hY_axes n ω x ⟨i, hxi0⟩, hY_axes n ω _ ⟨i, by simp [hir, hxi0]⟩, sub_self]
          have h_inc_eq (a b : (i : Fin d) → Fin (refSize r m i + 1)) (ω : Ω n) :
              rectIncrement (fun x ↦ X_proc x ω)
                (fun i ↦ refGrid r j m i (a i)) (fun i ↦ refGrid r j m i (b i)) =
                rectIncrement (extendBox hT (Y n ω))
                  (fun i ↦ refGrid r j m i (a i)) (fun i ↦ refGrid r j m i (b i)) :=
            rectIncrement_sub_update_const (extendBox hT (Y n ω)) r (a_rj r j) _ _
          have hgrid_box (a : (i : Fin d) → Fin (refSize r m i + 1)) :
              0 ≤ (fun i ↦ refGrid r j m i (a i)) ∧ (fun i ↦ refGrid r j m i (a i)) ≤ T := by
            refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
            · dsimp only [refGrid]; split_ifs with hir
              · subst hir
                have ha0 : 0 ≤ a_rj i j :=
                  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hT i)
                have hab_le : a_rj i j ≤ b_rj i j :=
                  gridPt_mono hT N i (Nat.le_min.mpr ⟨Nat.le_add_right _ _, j.2.le⟩)
                have hterm0 : 0 ≤ ((a i).1 : ℝ) / ((1 * 2 ^ m : ℕ) : ℝ) * (b_rj i j - a_rj i j) :=
                  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                    (sub_nonneg.mpr hab_le)
                exact add_nonneg ha0 hterm0
              · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hT i)
            · dsimp only [refGrid]; split_ifs with hir
              · subst hir
                have hai : (a i).1 ≤ 1 * 2 ^ m := by
                  have := (a i).2; dsimp only [refSize] at this; simp at this; omega
                have ha_le : ((a i).1 : ℝ) / ((1 * 2 ^ m : ℕ) : ℝ) ≤ 1 :=
                  (div_le_one (by positivity)).mpr (by exact_mod_cast hai)
                have hab_le : a_rj i j ≤ b_rj i j :=
                  gridPt_mono hT N i (Nat.le_min.mpr ⟨Nat.le_add_right _ _, j.2.le⟩)
                have hb_le_T : b_rj i j ≤ T i := gridPt_le_T hT hN_pos i (min_le_right _ _)
                nlinarith
              · have hai : (a i).1 ≤ N * 2 ^ m := by
                  have := (a i).2; dsimp only [refSize] at this; simp [hir] at this; omega
                have hdiv_le : ((a i).1 : ℝ) / ((N * 2 ^ m : ℕ) : ℝ) ≤ 1 :=
                  (div_le_one (by positivity)).mpr (by exact_mod_cast hai)
                exact (mul_le_mul_of_nonneg_right hdiv_le (hT i)).trans_eq (one_mul _)
          have hbw := bickelWichura_max_ineq hβ hγ d (refSize r m)
            (fun i k ↦ refGrid r j m i k.1) X_proc ν_n
            (fun i a b hab ↦ hgrid_mono i hab) hX_face
            (fun a b hab ↦ by
              simp_rw [h_inc_eq a b]
              exact hY_int n _ _ (hgrid_box a).1 (fun i ↦ hgrid_mono i (hab i)) (hgrid_box b).2)
            (fun a b hab ↦ by
              simp_rw [h_inc_eq a b]; rw [hν_n_rect]
              exact hY_mom n _ _ (hgrid_box a).1 (fun i ↦ hgrid_mono i (hab i)) (hgrid_box b).2)
            η_step hη_step_pos
          refine hbw.trans ?_; rw [hν_n_rect]
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ENNReal.toReal_nonneg (measureReal_mono ?_)
              (zero_lt_one.trans hβ).le)
            (mul_nonneg hK_bw_pos.le (Real.rpow_nonneg hη_step_pos.le _))
          intro u hu; change ∀ i : Fin d, _ at hu; have hur := hu r
          have h0 : refGrid r j m r 0 = a_rj r j := by simp [refGrid]
          have hlast : refGrid r j m r (Fin.last (refSize r m r)) = b_rj r j := by
            have h1 : refGrid r j m r (Fin.last (refSize r m r)) =
                a_rj r j + ((1 * 2 ^ m : ℕ) : ℝ) / ((1 * 2 ^ m : ℕ) : ℝ) *
                  (b_rj r j - a_rj r j) := by simp [refGrid, refSize]
            rw [h1]; have h2m_ne : ((1 * 2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp; ring
          dsimp only at hur; simp only [Fin.val_zero] at hur; rw [h0, hlast] at hur
          exact ⟨(hur (Set.mem_univ r)).1.le, (hur (Set.mem_univ r)).2⟩
        have h_Em_bound (m : ℕ) : ((P n).map (Y n)).real (E_m m) ≤ ε'.toReal / 2 := by
          have hsub_union : ((P n).map (Y n)).real (E_m m) ≤
              ∑ r ∈ posCoords, ∑ j : Fin N,
                ((P n).map (Y n)).real
                  {γ' | η_step ≤ Finset.univ.sup' Finset.univ_nonempty
                    fun a : (i : Fin d) → Fin (refSize r m i + 1) ↦
                      |shiftVal r j γ' (fun i ↦ refGrid r j m i (a i))|} := by
            have h1 := measureReal_biUnion_finset_le (μ := (P n).map (Y n)) posCoords
              (fun r ↦ ⋃ j : Fin N, {γ' | η_step ≤ Finset.univ.sup' Finset.univ_nonempty
                fun a : (i : Fin d) → Fin (refSize r m i + 1) ↦
                  |shiftVal r j γ' (fun i ↦ refGrid r j m i (a i))|})
            refine h1.trans (Finset.sum_le_sum fun r _ ↦ ?_)
            simpa using measureReal_biUnion_finset_le (μ := (P n).map (Y n)) Finset.univ
              (fun j : Fin N ↦ {γ' | η_step ≤ Finset.univ.sup' Finset.univ_nonempty
                fun a : (i : Fin d) → Fin (refSize r m i + 1) ↦
                  |shiftVal r j γ' (fun i ↦ refGrid r j m i (a i))|})
          have h_strip_sum (r : Fin d) (hr_pos : r ∈ posCoords) :
              ∑ j : Fin N, ((μs n : Measure (paramBox T)).real (stripClosed r j)) ^ β ≤
                α ^ (β - 1) * (3 * M) := by
            have hTr : 0 < T r := (Finset.mem_filter.mp hr_pos).2
            have hj_le (j : Fin N) :
                ((μs n : Measure (paramBox T)).real (stripClosed r j)) ^ β ≤
                  α ^ (β - 1) * (μs n : Measure (paramBox T)).real (stripClosed r j) := by
              set x := (μs n : Measure (paramBox T)).real (stripClosed r j)
              have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
              have hx_lt : x < α := by
                have hlt2 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hN₁ n hn r j)
                rwa [ENNReal.toReal_ofReal hα_pos.le] at hlt2
              rcases eq_or_lt_of_le hx0 with hx_eq0 | hx_pos
              · rw [← hx_eq0, Real.zero_rpow (zero_lt_one.trans hβ).ne', mul_zero]
              · have hsplit : x ^ β = x ^ (β - 1) * x := by
                  conv_lhs => rw [show β = (β - 1) + 1 by ring]
                  rw [Real.rpow_add hx_pos, Real.rpow_one]
                rw [hsplit]
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hx0 hx_lt.le (sub_nonneg.mpr hβ.le)) hx0
            have hsum_mult :
                ∑ j : Fin N, (μs n : Measure (paramBox T)).real (stripClosed r j) ≤ 3 * M := by
              let νM : Measure (paramBox T) := (μs n : Measure (paramBox T))
              have hint_sum (S : Finset (Fin N)) :
                  Integrable
                    (fun u ↦ ∑ k ∈ S, (stripClosed r k).indicator (fun _ ↦ (1 : ℝ)) u) νM := by
                refine Finset.induction_on S (by simp) fun k B hk ih ↦ ?_
                simp_rw [Finset.sum_insert hk]
                exact ((integrable_const (1 : ℝ)).indicator
                  (hstripClosed_isClosed r k).measurableSet).add ih
              have h_ind (j : Fin N) :
                  νM.real (stripClosed r j) =
                    ∫ u, (stripClosed r j).indicator (fun _ ↦ (1 : ℝ)) u ∂νM := by
                rw [MeasureTheory.integral_indicator (hstripClosed_isClosed r j).measurableSet,
                  setIntegral_const, smul_eq_mul, mul_one]
              have hsum_int :
                  (∑ j : Fin N, ∫ u, (stripClosed r j).indicator (fun _ ↦ (1 : ℝ)) u ∂νM) =
                    ∫ u, (∑ j : Fin N, (stripClosed r j).indicator (fun _ ↦ (1 : ℝ)) u) ∂νM := by
                refine Finset.induction_on Finset.univ (by simp) fun j A hj ih ↦ ?_
                rw [Finset.sum_insert hj, ih]
                simp_rw [Finset.sum_insert hj]
                exact (MeasureTheory.integral_add
                  ((integrable_const (1 : ℝ)).indicator (hstripClosed_isClosed r j).measurableSet)
                  (hint_sum A)).symm
              change ∑ j : Fin N, νM.real (stripClosed r j) ≤ 3 * M
              simp_rw [h_ind]
              rw [hsum_int]
              have hpt_le (u : paramBox T) :
                  (∑ j : Fin N, (stripClosed r j).indicator (fun _ ↦ (1 : ℝ)) u) ≤ 3 := by
                have hsum_card :
                    (∑ j : Fin N, (stripClosed r j).indicator (fun _ ↦ (1 : ℝ)) u) =
                      ((Finset.univ.filter fun j : Fin N ↦ u ∈ stripClosed r j).card : ℝ) := by
                  rw [Finset.card_filter, Nat.cast_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  by_cases hu : u ∈ stripClosed r j <;> simp [hu]
                rw [hsum_card]; exact_mod_cast card_gridPt_Icc_mem_le_three hN_pos hTr u
              calc ∫ u, (∑ j : Fin N, (stripClosed r j).indicator (fun _ ↦ (1 : ℝ)) u) ∂νM
                  ≤ ∫ _u : paramBox T, (3 : ℝ) ∂νM :=
                    integral_mono (hint_sum Finset.univ) (integrable_const (3 : ℝ)) hpt_le
                _ = 3 * νM.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
                _ ≤ 3 * M := mul_le_mul_of_nonneg_left (hμs_univ_le n) (by positivity)
            calc ∑ j : Fin N, ((μs n : Measure (paramBox T)).real (stripClosed r j)) ^ β
                ≤ α ^ (β - 1) *
                    ∑ j : Fin N, (μs n : Measure (paramBox T)).real (stripClosed r j) := by
                  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hj_le j
              _ ≤ α ^ (β - 1) * (3 * M) :=
                  mul_le_mul_of_nonneg_left hsum_mult (Real.rpow_nonneg hα_pos.le _)
          have hcard_pos : (posCoords.card : ℝ) ≤ (d : ℝ) := by
            simpa using (Nat.cast_le.mpr (Finset.card_filter_le _ _) :
              (posCoords.card : ℝ) ≤ ((Finset.univ : Finset (Fin d)).card : ℝ))
          have hα_pow_lt : α ^ (β - 1) ≤ ε'.toReal / (2 * denom) := by
            calc α ^ (β - 1) ≤ target ^ (β - 1) :=
                  Real.rpow_le_rpow hα_pos.le (half_le_self htarget_pos.le) (sub_nonneg.mpr hβ.le)
              _ = ε'.toReal / (2 * denom) := by
                  dsimp only [target]
                  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_ne_zero.mpr hβ.ne'),
                    Real.rpow_one]
          calc ((P n).map (Y n)).real (E_m m)
              ≤ ∑ r ∈ posCoords, K_bw * η_step ^ (-γ) *
                  ∑ j : Fin N, ((μs n : Measure (paramBox T)).real (stripClosed r j)) ^ β := by
                refine hsub_union.trans (Finset.sum_le_sum fun r _ ↦ ?_)
                rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ h_piece_bound r j m
            _ ≤ ∑ _r ∈ posCoords, K_bw * η_step ^ (-γ) * (α ^ (β - 1) * (3 * M)) :=
                Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (h_strip_sum r hr)
                  (mul_nonneg hK_bw_pos.le (Real.rpow_nonneg hη_step_pos.le _))
            _ = (posCoords.card : ℝ) * (K_bw * η_step ^ (-γ) * (3 * M)) * α ^ (β - 1) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ (d : ℝ) * (K_bw * η_step ^ (-γ) * (3 * M)) * (ε'.toReal / (2 * denom)) := by
                have h_nonneg : 0 ≤ (d : ℝ) * (K_bw * η_step ^ (-γ) * (3 * M)) := by positivity
                calc (posCoords.card : ℝ) * (K_bw * η_step ^ (-γ) * (3 * M)) * α ^ (β - 1)
                    ≤ (d : ℝ) * (K_bw * η_step ^ (-γ) * (3 * M)) * α ^ (β - 1) := by gcongr
                  _ ≤ (d : ℝ) * (K_bw * η_step ^ (-γ) * (3 * M)) * (ε'.toReal / (2 * denom)) :=
                      mul_le_mul_of_nonneg_left hα_pow_lt h_nonneg
            _ ≤ denom * (ε'.toReal / (2 * denom)) := by
                have hle_denom : (d : ℝ) * (K_bw * η_step ^ (-γ) * (3 * M)) ≤ denom := by
                  dsimp only [denom]; linarith
                exact mul_le_mul_of_nonneg_right hle_denom (by positivity)
            _ = ε'.toReal / 2 := by
                have hd0 : denom ≠ 0 := hdenom_pos.ne'; field_simp
        have h_union_le : ((P n).map (Y n)) (⋃ m : ℕ, E_m m) ≤ ε' := by
          rw [hE_mono.measure_iUnion]
          refine iSup_le fun m ↦ ?_
          have h1 : ((P n).map (Y n)) (E_m m) ≤ ENNReal.ofReal (ε'.toReal / 2) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ (E_m m))]
            exact ENNReal.ofReal_le_ofReal (h_Em_bound m)
          exact h1.trans ((ENNReal.ofReal_le_ofReal (half_le_self hε'_pos.le)).trans_eq
            (ENNReal.ofReal_toReal hε'_top.ne))
        exact (measure_mono hbad_sub).trans h_union_le
      have h_head_tight : ∀ K : ℕ,
          IsTightMeasureSet {Q : Measure C(paramBox T, ℝ) | ∃ n < K, Q = (P n).map (Y n)} := by
        intro K; induction K with
        | zero =>
          have hemp : {Q : Measure C(paramBox T, ℝ) | ∃ n < 0, Q = (P n).map (Y n)} = ∅ := by
            ext Q; simp
          rw [hemp, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
          exact fun _ _ ↦ ⟨∅, isCompact_empty, by simp⟩
        | succ K ih =>
          have hsub : {Q : Measure C(paramBox T, ℝ) | ∃ n < K + 1, Q = (P n).map (Y n)} ⊆
              {(P K).map (Y K)} ∪
                {Q : Measure C(paramBox T, ℝ) | ∃ n < K, Q = (P n).map (Y n)} := by
            rintro Q ⟨n, hn_lt, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hn_lt with hlt | rfl
            · exact Or.inr ⟨n, hlt, rfl⟩
            · exact Or.inl rfl
          exact ((MeasureTheory.isTightMeasureSet_singleton
            (μ := (P K).map (Y K))).union ih).subset hsub
      obtain ⟨δ_head, hδ_head_pos, h_head_bound⟩ :=
        (h_head_tight N₁).exists_measure_continuity_modulus_le η hη ε' hε'
      refine ⟨min δ_head δ_tail, lt_min hδ_head_pos hδ_tail_pos, ?_⟩
      rintro Q ⟨n, rfl⟩
      by_cases hn : n < N₁
      · refine (measure_mono ?_).trans (h_head_bound _ ⟨n, hn, rfl⟩)
        rintro γ' ⟨s, t, hst, hle⟩; exact ⟨s, t, hst.trans_le (min_le_left _ _), hle⟩
      · push Not at hn
        refine (measure_mono ?_).trans (h_tail_bound n hn)
        rintro γ' ⟨s, t, hst, hle⟩; exact ⟨s, t, hst.trans_le (min_le_right _ _), hle⟩

end BickelWichuraTightness

end Papers.arxiv_2504_00733
