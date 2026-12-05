module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Iterated One-Dimensional Weak Derivatives and $W^{k,1}(\mathbb{R})$ Interpolation

This module defines iterated one-dimensional weak derivatives `HasWeakIterDeriv1D` on $\mathbb{R}$
and proves intermediate $W^{1,1}(\mathbb{R})$ integrability for functions with $u, u^{(k)} \in
L^1(\mathbb{R})$ ($k \ge 1$), supporting the sixth-derivative Fourier estimate in
Efendiev–Vougalter (`arXiv:2504.10628`).

## Main declarations

* `HasWeakIterDeriv1D`
* `hasWeakIterDeriv1D_zero_iff`, `hasWeakIterDeriv1D_succ_iff`
* `ContDiff.hasWeakIterDeriv1D`
* `integrable_first_weakDeriv_of_iter_integrable`

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`):
  * Supporting weak-derivative infrastructure for Assumption 1.1 and `\label{fub1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-- Inductively defined $k$-th weak derivative on $\mathbb{R}$ built from
`TauCeti.HasWeakLineDerivOn`. -/
def HasWeakIterDeriv1D : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | 0, f, f' => f =ᵐ[volume] f'
  | k + 1, f, f' =>
      ∃ g : ℝ → ℝ,
        TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f g (1 : ℝ) ∧
          HasWeakIterDeriv1D k g f'

/-- Unfolding of `HasWeakIterDeriv1D 0`. -/
@[simp]
theorem hasWeakIterDeriv1D_zero_iff (f f' : ℝ → ℝ) :
    HasWeakIterDeriv1D 0 f f' ↔ f =ᵐ[volume] f' :=
  Iff.rfl

/-- Unfolding of `HasWeakIterDeriv1D (k + 1)`. -/
theorem hasWeakIterDeriv1D_succ_iff (k : ℕ) (f f' : ℝ → ℝ) :
    HasWeakIterDeriv1D (k + 1) f f' ↔
      ∃ g : ℝ → ℝ,
        TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f g (1 : ℝ) ∧
          HasWeakIterDeriv1D k g f' :=
  Iff.rfl

/-- A $C^k(\mathbb{R})$ function has iterated weak derivative `iteratedDeriv k f`. -/
theorem ContDiff.hasWeakIterDeriv1D :
    ∀ {k : ℕ} {f : ℝ → ℝ}, ContDiff ℝ k f → HasWeakIterDeriv1D k f (iteratedDeriv k f)
  | 0, f, _ => by simp [iteratedDeriv_zero]
  | k + 1, f, hf => by
      have hf1 : ContDiff ℝ (1 : ℕ) f :=
        hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
      have hder_cont : ContDiff ℝ k (deriv f) :=
        (contDiff_succ_iff_deriv.mp hf).2.2
      refine ⟨deriv f, ?_, ?_⟩
      · refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
          (hf1.continuous.locallyIntegrable.locallyIntegrableOn _)
          ((hf1.continuous_deriv (n := (1 : ℕ))
            (by decide)).locallyIntegrable.locallyIntegrableOn _)
          (fun x _ ↦ ?_)
        have hd_x : HasDerivAt f (deriv f x) (x + id (0 : ℝ)) := by
          simpa using (hf1.differentiable (n := (1 : ℕ)) (by decide) x).hasDerivAt
        have hcomp := hd_x.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add x)
        have hfun : (fun t : ℝ ↦ f (x + t • (1 : ℝ))) = (f ∘ fun t : ℝ ↦ x + id t) := by
          ext t; simp
        rw [HasLineDerivAt, hfun]
        exact mul_one (deriv f x) ▸ hcomp
      · simpa only [iteratedDeriv_succ'] using ContDiff.hasWeakIterDeriv1D hder_cont

/-- Scaled $W^{2,1} \hookrightarrow W^{1,1}$ estimate on an interval $(a, b)$ with $a < b$:
$\int_a^b |u'| \le \frac{9}{b - a} \int_a^b |u| + 3(b - a) \int_a^b |u''|$. -/
private lemma setIntegral_abs_deriv_le_of_second_weakDeriv {u u' u'' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (du : TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1)
    (du' : TauCeti.HasWeakLineDerivOn volume ⊤ u' u'' 1)
    (hu_n : IntegrableOn u (Set.Ioo a b) volume)
    (hu''_n : IntegrableOn u'' (Set.Ioo a b) volume) :
    ∫ t in Set.Ioo a b, |u' t| ≤
      (9 / (b - a)) * (∫ t in Set.Ioo a b, |u t|) +
        3 * (b - a) * (∫ t in Set.Ioo a b, |u'' t|) := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let Ω : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  have hsub_top : (Ω : Set ℝ) ⊆ (⊤ : Opens ℝ) := fun _ _ ↦ trivial
  have du_ab := du.mono hsub_top
  have du'_ab := du'.mono hsub_top
  have hu'_loc : LocallyIntegrable u' volume := by
    simpa [locallyIntegrableOn_univ] using du.locallyIntegrableOn_deriv
  have hu'_n : IntegrableOn u' (Set.Ioo a b) volume :=
    (hu'_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨w, hw_cont, hw_ae⟩ := du_ab.exists_continuousOn_ae_eq hu'_n
  obtain ⟨v, hv_cont, hv_ae⟩ := du'_ab.exists_continuousOn_ae_eq hu''_n
  have hw_norm_int : IntegrableOn (fun s ↦ |w s|) (Set.Ioo a b) volume :=
    (hw_cont.norm.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hx0_ex : ∃ x₀ ∈ Set.Ioo a (a + L / 4),
      |w x₀| ≤ (4 / L) * ∫ s in Set.Ioo a (a + L / 4), |u s| := by
    let I₁ : Set ℝ := Set.Ioo a (a + L / 4)
    have hI₁_sub : I₁ ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_right (by dsimp only [L]; linarith)
    have hI₁_ne : volume I₁ ≠ 0 := by
      simp only [I₁, ne_eq, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
      dsimp only [L]; linarith
    have hI₁_len : volume.real I₁ = L / 4 := by
      simp only [I₁, Measure.real, Real.volume_Ioo]
      rw [ENNReal.toReal_ofReal (by dsimp only [L]; linarith)]
      dsimp only [L]; ring
    have hw_eq_u : ∫ s in I₁, |w s| = ∫ s in I₁, |u s| := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      exact ((ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset hI₁_sub hw_ae)).mono fun _ hx hm ↦
        congrArg abs (hx hm).symm
    by_contra! hall
    let C₁ : ℝ := (4 / L) * ∫ s in I₁, |u s|
    have hdiff_int : IntegrableOn (fun s ↦ |w s| - C₁) I₁ volume :=
      (hw_norm_int.mono_set hI₁_sub).sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    have hdiff_pos : 0 < ∫ s in I₁, (|w s| - C₁) := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr
          (.of_forall fun s hs ↦ sub_nonneg.mpr (hall s hs).le))
        hdiff_int]
      have hsupp_sub : I₁ ⊆ Function.support (fun s ↦ |w s| - C₁) :=
        fun s hs ↦ Function.mem_support.mpr (sub_pos.mpr (hall s hs)).ne'
      have hvol_eq : (volume.restrict I₁) (Function.support (fun s ↦ |w s| - C₁)) = volume I₁ := by
        rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_eq_right.mpr hsupp_sub]
      rw [hvol_eq]
      exact pos_iff_ne_zero.mpr hI₁_ne
    rw [integral_sub (hw_norm_int.mono_set hI₁_sub)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      setIntegral_const, hI₁_len, smul_eq_mul, hw_eq_u] at hdiff_pos
    have hcancel : (L / 4) * C₁ = ∫ s in I₁, |u s| := by
      dsimp only [C₁]; field_simp
    linarith
  have hx1_ex : ∃ x₁ ∈ Set.Ioo (a + 3 * L / 4) b,
      |w x₁| ≤ (4 / L) * ∫ s in Set.Ioo (a + 3 * L / 4) b, |u s| := by
    let I₂ : Set ℝ := Set.Ioo (a + 3 * L / 4) b
    have hI₂_sub : I₂ ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_left (by dsimp only [L]; linarith)
    have hI₂_ne : volume I₂ ≠ 0 := by
      simp only [I₂, ne_eq, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
      dsimp only [L]; linarith
    have hI₂_len : volume.real I₂ = L / 4 := by
      simp only [I₂, Measure.real, Real.volume_Ioo]
      rw [ENNReal.toReal_ofReal (by dsimp only [L]; linarith)]
      dsimp only [L]; ring
    have hw_eq_u : ∫ s in I₂, |w s| = ∫ s in I₂, |u s| := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      exact ((ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset hI₂_sub hw_ae)).mono fun _ hx hm ↦
        congrArg abs (hx hm).symm
    by_contra! hall
    let C₂ : ℝ := (4 / L) * ∫ s in I₂, |u s|
    have hdiff_int : IntegrableOn (fun s ↦ |w s| - C₂) I₂ volume :=
      (hw_norm_int.mono_set hI₂_sub).sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    have hdiff_pos : 0 < ∫ s in I₂, (|w s| - C₂) := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr
          (.of_forall fun s hs ↦ sub_nonneg.mpr (hall s hs).le))
        hdiff_int]
      have hsupp_sub : I₂ ⊆ Function.support (fun s ↦ |w s| - C₂) :=
        fun s hs ↦ Function.mem_support.mpr (sub_pos.mpr (hall s hs)).ne'
      have hvol_eq : (volume.restrict I₂) (Function.support (fun s ↦ |w s| - C₂)) = volume I₂ := by
        rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_eq_right.mpr hsupp_sub]
      rw [hvol_eq]
      exact pos_iff_ne_zero.mpr hI₂_ne
    rw [integral_sub (hw_norm_int.mono_set hI₂_sub)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      setIntegral_const, hI₂_len, smul_eq_mul, hw_eq_u] at hdiff_pos
    have hcancel : (L / 4) * C₂ = ∫ s in I₂, |u s| := by
      dsimp only [C₂]; field_simp
    linarith
  obtain ⟨x₀, hx₀_mem, hx₀_le⟩ := hx0_ex
  obtain ⟨x₁, hx₁_mem, hx₁_le⟩ := hx1_ex
  have hx₀_lt_x₁ : x₀ < x₁ := by linarith [hx₀_mem.2, hx₁_mem.1]
  have hx₀_Icc : x₀ ∈ Set.Icc a b :=
    ⟨hx₀_mem.1.le, by dsimp only [L] at hx₀_mem; linarith [hx₀_mem.2]⟩
  have hx₁_Icc : x₁ ∈ Set.Icc a b :=
    ⟨by dsimp only [L] at hx₁_mem; linarith [hx₁_mem.1], hx₁_mem.2.le⟩
  have hlen_sub : L / 2 ≤ x₁ - x₀ := by linarith [hx₀_mem.2, hx₁_mem.1]
  have hwx_sub : w x₁ - w x₀ = ∫ s in x₀..x₁, v s := by
    rw [← du_ab.integral_eq_sub hu'_n hw_cont hw_ae hx₀_Icc hx₁_Icc]
    simp only [intervalIntegral.integral_of_le hx₀_lt_x₁.le, integral_Ioc_eq_integral_Ioo]
    have hsub_x : Set.Ioo x₀ x₁ ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hx₀_Icc.1 hx₁_Icc.2
    exact setIntegral_congr_ae measurableSet_Ioo
      (((ae_restrict_iff' measurableSet_Ioo).mp hv_ae).mono fun _ hx hm ↦ hx (hsub_x hm))
  have hu''_norm_on : IntegrableOn (fun s ↦ |u'' s|) (Set.Ioo a b) volume := hu''_n.norm
  have hu''_icc : IntegrableOn (fun s ↦ |u'' s|) (Set.Icc a b) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact hu''_norm_on
  have hvt_sub : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
      |v t - v s| ≤ ∫ r in Set.Ioo a b, |u'' r| := by
    intro t ht s hs
    rw [← du'_ab.integral_eq_sub hu''_n hv_cont hv_ae hs ht]
    calc ‖∫ r in s..t, u'' r‖
        ≤ ∫ r in Set.uIoc s t, ‖u'' r‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ r in Set.Ioo a b, |u'' r| := by
          rw [← integral_Icc_eq_integral_Ioo]
          refine setIntegral_mono_set hu''_icc
            (.of_forall fun _ ↦ norm_nonneg _) (.of_forall ?_)
          exact uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
  have hlen : volume.real (Set.Ioo a b) = L := by
    simp [Measure.real, Real.volume_Ioo, hab.le, L]
  have hlen_x : volume.real (Set.Ioo x₀ x₁) = x₁ - x₀ := by
    simp [Measure.real, Real.volume_Ioo, hx₀_lt_x₁.le]
  have hvi : IntegrableOn v (Set.Ioo a b) volume :=
    (hv_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hvi_norm : IntegrableOn (fun s ↦ |v s|) (Set.Ioo a b) volume :=
    (hv_cont.norm.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hsub_x : Set.Ioo x₀ x₁ ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hx₀_Icc.1 hx₁_Icc.2
  have hpt_v : ∀ t ∈ Set.Icc a b,
      (L / 2) * |v t| ≤ |w x₁ - w x₀| + L * ∫ r in Set.Ioo a b, |u'' r| := by
    intro t ht
    have h1 : (x₁ - x₀) * v t = ∫ _ in Set.Ioo x₀ x₁, v t := by
      rw [setIntegral_const, hlen_x, smul_eq_mul]
    have hdiff_int : IntegrableOn (fun s ↦ v t - v s) (Set.Ioo x₀ x₁) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).sub (hvi.mono_set hsub_x)
    have hdiff_norm : IntegrableOn (fun s ↦ |v t - v s|) (Set.Ioo x₀ x₁) volume := hdiff_int.norm
    rw [hwx_sub, intervalIntegral.integral_of_le hx₀_lt_x₁.le, integral_Ioc_eq_integral_Ioo]
    calc (L / 2) * |v t|
        ≤ (x₁ - x₀) * |v t| := mul_le_mul_of_nonneg_right hlen_sub (abs_nonneg _)
      _ = |(x₁ - x₀) * v t| := by rw [abs_mul, abs_of_pos (sub_pos.mpr hx₀_lt_x₁)]
      _ = |∫ s in Set.Ioo x₀ x₁, (v s + (v t - v s))| := by
          congr 1
          have hcongr : ∫ s in Set.Ioo x₀ x₁, (v s + (v t - v s)) = ∫ _ in Set.Ioo x₀ x₁, v t :=
            setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ add_sub_cancel _ _
          rw [hcongr, ← h1]
      _ = |(∫ s in Set.Ioo x₀ x₁, v s) + ∫ s in Set.Ioo x₀ x₁, (v t - v s)| := by
          rw [integral_add (hvi.mono_set hsub_x) hdiff_int]
      _ ≤ |∫ s in Set.Ioo x₀ x₁, v s| + |∫ s in Set.Ioo x₀ x₁, (v t - v s)| := abs_add_le _ _
      _ ≤ |∫ s in Set.Ioo x₀ x₁, v s| + ∫ s in Set.Ioo x₀ x₁, |v t - v s| := by
          gcongr
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun s ↦ v t - v s)
              (μ := volume.restrict (Set.Ioo x₀ x₁)))
      _ ≤ |∫ s in Set.Ioo x₀ x₁, v s| + ∫ _ in Set.Ioo x₀ x₁, (∫ r in Set.Ioo a b, |u'' r|) :=
          add_le_add le_rfl
            (setIntegral_mono_on hdiff_norm (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              measurableSet_Ioo fun s hs ↦ hvt_sub t ht s (Ioo_subset_Icc_self (hsub_x hs)))
      _ = |∫ s in Set.Ioo x₀ x₁, v s| + (x₁ - x₀) * ∫ r in Set.Ioo a b, |u'' r| := by
          rw [setIntegral_const, hlen_x, smul_eq_mul]
      _ ≤ |∫ s in Set.Ioo x₀ x₁, v s| + L * ∫ r in Set.Ioo a b, |u'' r| := by
          have hx_le_L : x₁ - x₀ ≤ L := by dsimp only [L]; linarith [hx₀_Icc.1, hx₁_Icc.2]
          have hu''_nn : 0 ≤ ∫ r in Set.Ioo a b, |u'' r| := integral_nonneg fun _ ↦ abs_nonneg _
          nlinarith
  have hint_v : (L / 2) * ∫ s in Set.Ioo a b, |u' s| ≤
      L * (|w x₁ - w x₀| + L * ∫ r in Set.Ioo a b, |u'' r|) := by
    calc (L / 2) * ∫ s in Set.Ioo a b, |u' s|
        = ∫ s in Set.Ioo a b, ((L / 2) * |v s|) := by
          rw [integral_const_mul]
          congr 1
          exact setIntegral_congr_ae measurableSet_Ioo
            (((ae_restrict_iff' measurableSet_Ioo).mp hv_ae).mono fun _ hx hm ↦
              congrArg abs (hx hm))
      _ ≤ ∫ _ in Set.Ioo a b, (|w x₁ - w x₀| + L * ∫ r in Set.Ioo a b, |u'' r|) :=
          setIntegral_mono_on (hvi_norm.const_mul (L / 2))
            (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun s hs ↦ hpt_v s (Ioo_subset_Icc_self hs)
      _ = L * (|w x₁ - w x₀| + L * ∫ r in Set.Ioo a b, |u'' r|) := by
          rw [setIntegral_const, hlen, smul_eq_mul]
  have hu_norm_on : IntegrableOn (fun s ↦ |u s|) (Set.Ioo a b) volume := hu_n.norm
  have hu_split : (∫ s in Set.Ioo a (a + L / 4), |u s|) +
      (∫ s in Set.Ioo (a + 3 * L / 4) b, |u s|) ≤ ∫ s in Set.Ioo a b, |u s| := by
    rw [← setIntegral_union
      (Set.disjoint_left.mpr fun x (hx1 : x ∈ Set.Ioo _ _) (hx2 : x ∈ Set.Ioo _ _) ↦
        by linarith [hx1.2, hx2.1])
      measurableSet_Ioo
      (hu_norm_on.mono_set (Set.Ioo_subset_Ioo_right (by dsimp only [L]; linarith)))
      (hu_norm_on.mono_set (Set.Ioo_subset_Ioo_left (by dsimp only [L]; linarith)))]
    refine setIntegral_mono_set hu_norm_on (.of_forall fun _ ↦ abs_nonneg _)
      (.of_forall (Set.union_subset (Set.Ioo_subset_Ioo_right (by dsimp only [L]; linarith))
        (Set.Ioo_subset_Ioo_left (by dsimp only [L]; linarith))))
  have hwx_le : |w x₁ - w x₀| ≤ (4 / L) * ∫ s in Set.Ioo a b, |u s| := by
    calc |w x₁ - w x₀| ≤ |w x₁| + |w x₀| := abs_sub _ _
      _ ≤ (4 / L) * (∫ s in Set.Ioo (a + 3 * L / 4) b, |u s|) +
            (4 / L) * (∫ s in Set.Ioo a (a + L / 4), |u s|) := add_le_add hx₁_le hx₀_le
      _ = (4 / L) * ((∫ s in Set.Ioo a (a + L / 4), |u s|) +
            (∫ s in Set.Ioo (a + 3 * L / 4) b, |u s|)) := by ring
      _ ≤ (4 / L) * ∫ s in Set.Ioo a b, |u s| := by gcongr
  have hfinal : L * ∫ t in Set.Ioo a b, |u' t| ≤
      L * ((8 / L) * (∫ t in Set.Ioo a b, |u t|) + 2 * L * ∫ t in Set.Ioo a b, |u'' t|) := by
    calc L * ∫ t in Set.Ioo a b, |u' t|
        = 2 * ((L / 2) * ∫ s in Set.Ioo a b, |u' s|) := by ring
      _ ≤ 2 * (L * (|w x₁ - w x₀| + L * ∫ r in Set.Ioo a b, |u'' r|)) := by gcongr
      _ ≤ 2 * (L * ((4 / L) * (∫ t in Set.Ioo a b, |u t|) + L * ∫ t in Set.Ioo a b, |u'' t|)) := by
          gcongr
      _ = L * ((8 / L) * (∫ t in Set.Ioo a b, |u t|) + 2 * L * ∫ t in Set.Ioo a b, |u'' t|) := by
          ring
  have hdiv : ∫ t in Set.Ioo a b, |u' t| ≤
      (8 / L) * (∫ t in Set.Ioo a b, |u t|) + 2 * L * ∫ t in Set.Ioo a b, |u'' t| :=
    le_of_mul_le_mul_left hfinal hL
  have hu_nn : 0 ≤ ∫ t in Set.Ioo a b, |u t| := integral_nonneg fun _ ↦ abs_nonneg _
  have hu''_nn : 0 ≤ ∫ t in Set.Ioo a b, |u'' t| := integral_nonneg fun _ ↦ abs_nonneg _
  have h89 : (8 / L) * (∫ t in Set.Ioo a b, |u t|) ≤ (9 / L) * (∫ t in Set.Ioo a b, |u t|) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hL.le) hu_nn
  have h23 : 2 * L * (∫ t in Set.Ioo a b, |u'' t|) ≤ 3 * L * (∫ t in Set.Ioo a b, |u'' t|) := by
    nlinarith
  dsimp only [L] at hdiv h89 h23
  linarith

/-- Subdividing $(n, n + 1)$ into $m \ge 1$ equal subintervals gives the parameterized
interpolation bound
$\int_n^{n+1} |u'| \le 9 m \int_n^{n+1} |u| + \frac{3}{m} \int_n^{n+1} |u''|$. -/
private lemma unit_interval_interp_param {u u' u'' : ℝ → ℝ} (n : ℤ) (m : ℕ) (hm : 1 ≤ m)
    (du : TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1)
    (du' : TauCeti.HasWeakLineDerivOn volume ⊤ u' u'' 1)
    (hu_n : IntegrableOn u (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume)
    (hu''_n : IntegrableOn u'' (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume) :
    ∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u' t| ≤
      (9 * (m : ℝ)) * (∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u t|) +
        (3 / (m : ℝ)) * (∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u'' t|) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hu'_loc : LocallyIntegrable u' volume := by
    simpa [locallyIntegrableOn_univ] using du.locallyIntegrableOn_deriv
  have hu'_n : IntegrableOn u' (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume :=
    (hu'_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hsub_piece : ∀ j ∈ Finset.range m,
      ∫ t in Set.Ioo ((n : ℝ) + (j : ℝ) / (m : ℝ))
          ((n : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)), |u' t| ≤
        (9 * (m : ℝ)) *
          (∫ t in Set.Ioo ((n : ℝ) + (j : ℝ) / (m : ℝ))
            ((n : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)), |u t|) +
        (3 / (m : ℝ)) *
          (∫ t in Set.Ioo ((n : ℝ) + (j : ℝ) / (m : ℝ))
            ((n : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)), |u'' t|) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    set aj : ℝ := (n : ℝ) + (j : ℝ) / (m : ℝ)
    set bj : ℝ := (n : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)
    have hdiff : bj - aj = 1 / (m : ℝ) := by
      dsimp only [aj, bj]; push_cast; field_simp; ring
    have haj_bj : aj < bj := by rw [← sub_pos, hdiff]; positivity
    have hsub_Ioo : Set.Ioo aj bj ⊆ Set.Ioo (n : ℝ) (n + 1 : ℝ) := by
      refine Set.Ioo_subset_Ioo ?_ ?_
      · dsimp only [aj]
        have : 0 ≤ (j : ℝ) / (m : ℝ) := by positivity
        linarith
      · dsimp only [bj]
        have : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt hj_lt
        linarith
    have hest := setIntegral_abs_deriv_le_of_second_weakDeriv haj_bj du du'
      (hu_n.mono_set hsub_Ioo) (hu''_n.mono_set hsub_Ioo)
    rw [hdiff] at hest
    have h1 : 9 / (1 / (m : ℝ)) = 9 * (m : ℝ) := by field_simp
    have h2 : 3 * (1 / (m : ℝ)) = 3 / (m : ℝ) := by ring
    rwa [h1, h2] at hest
  have hsum_eq : ∀ {φ : ℝ → ℝ}, IntegrableOn φ (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume →
      ∑ j ∈ Finset.range m,
        ∫ t in Set.Ioo ((n : ℝ) + (j : ℝ) / (m : ℝ))
          ((n : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)), |φ t| =
      ∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |φ t| := by
    intro φ hφ
    have hφ_norm : IntegrableOn (fun t ↦ |φ t|) (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume := hφ.norm
    have hstep : ∀ k : ℕ, k ≤ m →
        ∑ j ∈ Finset.range k,
          ∫ t in Set.Ioo ((n : ℝ) + (j : ℝ) / (m : ℝ))
            ((n : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)), |φ t| =
        ∫ t in Set.Ioo (n : ℝ) ((n : ℝ) + (k : ℝ) / (m : ℝ)), |φ t| := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
          set x0 : ℝ := (n : ℝ)
          set x1 : ℝ := (n : ℝ) + (k : ℝ) / (m : ℝ)
          set x2 : ℝ := (n : ℝ) + ((k + 1 : ℕ) : ℝ) / (m : ℝ)
          have hx01 : x0 ≤ x1 := by
            dsimp only [x0, x1]
            have : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
            linarith
          have hx12 : x1 ≤ x2 := by
            dsimp only [x1, x2]; push_cast
            have : (k : ℝ) / (m : ℝ) ≤ ((k : ℝ) + 1) / (m : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hm_pos.le
            linarith
          have hsub02 : Set.Ioo x0 x2 ⊆ Set.Ioo (n : ℝ) (n + 1 : ℝ) := by
            refine Set.Ioo_subset_Ioo le_rfl ?_
            dsimp only [x2]
            have : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
              rw [div_le_one hm_pos]; exact_mod_cast hk
            linarith
          have h01 : IntervalIntegrable (fun t ↦ |φ t|) volume x0 x1 :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hx01).mpr
              (hφ_norm.mono_set ((Set.Ioo_subset_Ioo_right hx12).trans hsub02))
          have h12 : IntervalIntegrable (fun t ↦ |φ t|) volume x1 x2 :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hx12).mpr
              (hφ_norm.mono_set ((Set.Ioo_subset_Ioo_left hx01).trans hsub02))
          have hadd := intervalIntegral.integral_add_adjacent_intervals h01 h12
          rw [intervalIntegral.integral_of_le hx01, intervalIntegral.integral_of_le hx12,
            intervalIntegral.integral_of_le (hx01.trans hx12),
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo] at hadd
          exact hadd
    have hm_eq := hstep m le_rfl
    have htop : (n : ℝ) + (m : ℝ) / (m : ℝ) = (n : ℝ) + 1 := by
      rw [div_self hm_pos.ne']
    rwa [htop] at hm_eq
  calc ∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u' t|
      = ∑ j ∈ Finset.range m,
          ∫ t in Set.Ioo ((n : ℝ) + (j : ℝ) / (m : ℝ))
            ((n : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)), |u' t| :=
        (hsum_eq hu'_n).symm
    _ ≤ ∑ j ∈ Finset.range m,
          ((9 * (m : ℝ)) *
            (∫ t in Set.Ioo ((n : ℝ) + (j : ℝ) / (m : ℝ))
              ((n : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)), |u t|) +
          (3 / (m : ℝ)) *
            (∫ t in Set.Ioo ((n : ℝ) + (j : ℝ) / (m : ℝ))
              ((n : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)), |u'' t|)) :=
        Finset.sum_le_sum hsub_piece
    _ = (9 * (m : ℝ)) * (∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u t|) +
          (3 / (m : ℝ)) * (∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u'' t|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hsum_eq hu_n, hsum_eq hu''_n]

/-- Inductive unit-interval interpolation: if $u$ has first weak derivative $u'$ and $u'$ has
$(k + 1)$-st weak derivative $u_{k+2}$, then for every $\delta > 0$ there exists $C \ge 0$ such
that $\int_n^{n+1} |u'| \le C \int_n^{n+1} |u| + \delta \int_n^{n+1} |u_{k+2}|$ on every unit
interval $(n, n + 1)$. -/
private lemma unit_interval_iter_succ_bound :
    ∀ (k : ℕ) (δ : ℝ), 0 < δ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (u u' uk : ℝ → ℝ) (n : ℤ),
          TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1 →
          HasWeakIterDeriv1D (k + 1) u' uk →
          IntegrableOn u (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume →
          IntegrableOn uk (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume →
          ∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u' t| ≤
            C * (∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u t|) +
              δ * (∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |uk t|)
  | 0, δ, hδ => by
      obtain ⟨m0, hm0⟩ := exists_nat_gt (3 / δ)
      let m := max m0 1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      refine ⟨9 * (m : ℝ), by positivity, fun u u' uk n du ⟨u'', du', h0⟩ hu_n huk_n ↦ ?_⟩
      have hae : u'' =ᵐ[volume] uk := h0
      have hu''_n : IntegrableOn u'' (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume :=
        huk_n.congr_fun_ae hae.symm.restrict
      have hest := unit_interval_interp_param n m (le_max_right m0 1) du du' hu_n hu''_n
      have heq : ∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u'' t| =
          ∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |uk t| :=
        setIntegral_congr_ae measurableSet_Ioo (hae.mono fun _ hx _ ↦ congrArg abs hx)
      rw [heq] at hest
      have h3m : 3 / (m : ℝ) ≤ δ := by
        rw [div_le_iff₀ hm_pos]
        have hlt : 3 / δ < (m : ℝ) := lt_of_lt_of_le hm0 (Nat.cast_le.mpr (le_max_left m0 1))
        have h1 := (div_lt_iff₀ hδ).mp hlt
        linarith
      exact hest.trans (add_le_add_right (mul_le_mul_of_nonneg_right h3m
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)) _)
  | k + 1, δ, hδ => by
      obtain ⟨C₁, hC₁_nn, ih⟩ := unit_interval_iter_succ_bound k 1 zero_lt_one
      obtain ⟨m0, hm0⟩ := exists_nat_gt (6 * C₁ + 6 / δ)
      let m := max m0 1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      refine ⟨18 * (m : ℝ), by positivity, fun u u' uk n du ⟨u'', du', hk⟩ hu_n huk_n ↦ ?_⟩
      have hu''_loc : LocallyIntegrable u'' volume := by
        simpa [locallyIntegrableOn_univ] using du'.locallyIntegrableOn_deriv
      have hu''_n : IntegrableOn u'' (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume :=
        (hu''_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hu'_loc : LocallyIntegrable u' volume := by
        simpa [locallyIntegrableOn_univ] using du.locallyIntegrableOn_deriv
      have hu'_n : IntegrableOn u' (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume :=
        (hu'_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have h1 := unit_interval_interp_param n m (le_max_right m0 1) du du' hu_n hu''_n
      have h2 := ih u' u'' uk n du' hk hu'_n huk_n
      rw [one_mul] at h2
      have hm_gt : 6 * C₁ + 6 / δ < (m : ℝ) :=
        lt_of_lt_of_le hm0 (Nat.cast_le.mpr (le_max_left m0 1))
      have hcoeff1 : (3 / (m : ℝ)) * C₁ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hm_pos zero_lt_two]
        nlinarith [div_pos (show (0 : ℝ) < 6 by norm_num) hδ]
      have hcoeff2 : (3 / (m : ℝ)) ≤ δ / 2 := by
        rw [div_le_div_iff₀ hm_pos zero_lt_two]
        have h6 : 6 / δ < (m : ℝ) := by linarith
        have := (div_lt_iff₀ hδ).mp h6
        linarith
      have hIu' : 0 ≤ ∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u' t| :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
      have hIuk : 0 ≤ ∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |uk t| :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
      have h2_scaled := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 3 / (m : ℝ) by positivity)
      have hstep1 : ((3 / (m : ℝ)) * C₁) * (∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u' t|) ≤
          (1 / 2) * (∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |u' t|) :=
        mul_le_mul_of_nonneg_right hcoeff1 hIu'
      have hstep2 : (3 / (m : ℝ)) * (∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |uk t|) ≤
          (δ / 2) * (∫ t in Set.Ioo (n : ℝ) (n + 1 : ℝ), |uk t|) :=
        mul_le_mul_of_nonneg_right hcoeff2 hIuk
      linarith

/-- If $u, u^{(k)} \in L^1(\mathbb{R})$ (`k ≥ 1`) in the weak sense (`HasWeakIterDeriv1D`),
then the first weak derivative $u'$ is also integrable on $\mathbb{R}$. -/
theorem integrable_first_weakDeriv_of_iter_integrable :
    ∀ {k : ℕ} {u u' uk : ℝ → ℝ},
      Integrable u volume → Integrable uk volume →
      TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1 →
      HasWeakIterDeriv1D k u' uk →
      Integrable u' volume
  | 0, _, _, _, _, huk, _, h0 => huk.congr h0.symm
  | k + 1, u, u', uk, hu, huk, du, hk => by
      obtain ⟨C, hC_nn, hbound⟩ := unit_interval_iter_succ_bound k 1 zero_lt_one
      have hu'_loc : LocallyIntegrable u' volume := by
        simpa [locallyIntegrableOn_univ] using du.locallyIntegrableOn_deriv
      refine ⟨hu'_loc.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have huniv : (Set.univ : Set ℝ) = ⋃ n : ℤ, Set.Ico (n : ℝ) (n + 1 : ℝ) := by
        ext x
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ico, true_iff]
        exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
      have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Set.Ico (n : ℝ) (n + 1 : ℝ)) := by
        intro m n hmn
        rw [Function.onFun, Set.disjoint_left]
        intro x hxm hxn
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · have : (m + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
          linarith [hxm.2, hxn.1]
        · have : (n + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          linarith [hxn.2, hxm.1]
      rw [← setLIntegral_univ, huniv,
        lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj]
      have hterm : ∀ n : ℤ,
          ∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ‖u' x‖ₑ ∂volume ≤
            ENNReal.ofReal C * (∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ‖u x‖ₑ ∂volume) +
              ENNReal.ofReal 1 * (∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ‖uk x‖ₑ ∂volume) := by
        intro n
        have hIco_Ioo : ∀ φ : ℝ → ℝ,
            ∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ‖φ x‖ₑ ∂volume =
              ∫⁻ x in Set.Ioo (n : ℝ) (n + 1 : ℝ), ‖φ x‖ₑ ∂volume := by
          intro φ
          refine setLIntegral_congr (Filter.eventuallyEqSet_iff.mpr ?_)
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (n : ℝ))] with x hx
          simp only [Set.mem_Ico, Set.mem_Ioo, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
          exact ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩
        rw [hIco_Ioo u', hIco_Ioo u, hIco_Ioo uk]
        have hu'_n : IntegrableOn (fun x ↦ |u' x|) (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume :=
          ((hu'_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self).norm
        have hu_n : IntegrableOn (fun x ↦ |u x|) (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume :=
          hu.norm.integrableOn
        have huk_n : IntegrableOn (fun x ↦ |uk x|) (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume :=
          huk.norm.integrableOn
        have hlin : ∀ {φ : ℝ → ℝ},
            IntegrableOn (fun x ↦ |φ x|) (Set.Ioo (n : ℝ) (n + 1 : ℝ)) volume →
            ENNReal.ofReal (∫ x in Set.Ioo (n : ℝ) (n + 1 : ℝ), |φ x|) =
              ∫⁻ x in Set.Ioo (n : ℝ) (n + 1 : ℝ), ‖φ x‖ₑ ∂volume := by
          intro φ hφ
          rw [ofReal_integral_eq_lintegral_ofReal hφ (.of_forall fun _ ↦ abs_nonneg _)]
          exact setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ofReal_norm (φ x)
        rw [← hlin hu'_n, ← hlin hu_n, ← hlin huk_n,
          ← ENNReal.ofReal_mul hC_nn, ← ENNReal.ofReal_mul zero_le_one,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hbound u u' uk n du hk hu.integrableOn huk.integrableOn)
      calc ∑' n : ℤ, ∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ‖u' x‖ₑ ∂volume
          ≤ ∑' n : ℤ,
              (ENNReal.ofReal C * (∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ‖u x‖ₑ ∂volume) +
                ENNReal.ofReal 1 * (∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ‖uk x‖ₑ ∂volume)) :=
            tsum_le_tsum hterm
        _ = ENNReal.ofReal C * (∑' n : ℤ, ∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ‖u x‖ₑ ∂volume) +
              ENNReal.ofReal 1 *
                (∑' n : ℤ, ∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ‖uk x‖ₑ ∂volume) := by
            rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        _ = ENNReal.ofReal C * (∫⁻ x : ℝ, ‖u x‖ₑ ∂volume) +
              ENNReal.ofReal 1 * (∫⁻ x : ℝ, ‖uk x‖ₑ ∂volume) := by
            rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj, ← huniv, setLIntegral_univ,
              ← lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj, ← huniv, setLIntegral_univ]
        _ < ⊤ := ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2,
              ENNReal.mul_lt_top ENNReal.ofReal_lt_top huk.2⟩

end Papers.arxiv_2504_10628
