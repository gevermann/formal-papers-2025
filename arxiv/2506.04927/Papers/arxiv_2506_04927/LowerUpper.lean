module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, Jean Mawhin, Calin Serban,
   "Periodic solutions for p(t)-Lienard equations with a singular nonlinearity of attractive
   type", arXiv:2506.04927 (v2), https://arxiv.org/abs/2506.04927v2, DOI:
   https://doi.org/10.1016/j.jde.2026.114620. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04927.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Method of Lower and Upper Solutions for Periodic $p(t)$-Liénard Equations

This module formalizes Section 3 of
`JeMaSe-arXiv.tex` (`arXiv:2506.04927v2`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `Papers.arxiv_2506_04927.ivt_crossing_subinterval` (`Lemma \ref{elemlema}`): elementary
   intermediate-value subinterval crossing lemma on $[0, T]$.
2. `Papers.arxiv_2506_04927.existence_between_lower_and_upper` (`Theorem \ref{lemalu}`):
   existence of a positive classical $T$-periodic solution $u$ of `\eqref{pb1}` satisfying
   $\alpha(t) \le u(t) \le \beta(t)$ on $[0, T]$ whenever $\alpha$ and $\beta$ are ordered lower
   and upper solutions, proved via the clamped truncation $\gamma(t, x)$, uniform $L^\infty$ and
   Nagumo-type derivative a priori bounds, the continuation theorem on $B(0, M_1 + M_2)$, and a
   maximum-principle comparison argument.
-/

@[expose] public section

namespace Papers.arxiv_2506_04927

open Filter MeasureTheory PaperLib Set Topology

/-! ### 1. Elementary Intermediate-Value Subinterval Lemma -/

section SubintervalLemma

/-- Elementary intermediate-value subinterval crossing lemma on $[0, T]$.
If $a < b$, $\varphi$ is continuous on $[0, T]$, and $\varphi(\tau_0) \le a$,
$\varphi(\tau_1) \ge b$ for some $\tau_0, \tau_1 \in [0, T]$, then there exist
$t_0, t_1 \in [0, T]$ with $\varphi(t_0) = a$, $\varphi(t_1) = b$, and $\varphi(t) \in [a, b]$
on the closed subinterval between $t_0$ and $t_1$. -/
theorem ivt_crossing_subinterval {T a b τ₀ τ₁ : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hφ : ContinuousOn φ (Set.Icc 0 T))
    (hτ₀ : τ₀ ∈ Set.Icc 0 T) (hτ₁ : τ₁ ∈ Set.Icc 0 T)
    (hφ₀ : φ τ₀ ≤ a) (hφ₁ : b ≤ φ τ₁) :
    ∃ t₀ ∈ Set.Icc 0 T, ∃ t₁ ∈ Set.Icc 0 T, φ t₀ = a ∧ φ t₁ = b ∧
      (t₀ < t₁ → ∀ t ∈ Set.Icc t₀ t₁, φ t ∈ Set.Icc a b) ∧
      (t₁ < t₀ → ∀ t ∈ Set.Icc t₁ t₀, φ t ∈ Set.Icc a b) :=
  ODE.exists_eq_endpoints_mem_Icc_of_continuousOn hab hφ hτ₀ hτ₁ hφ₀ hφ₁

end SubintervalLemma

/-! ### 2. Clamped Truncation and Modified Right-Hand Side -/

section Truncation

private noncomputable def truncClamp {T : ℝ} (hT : 0 ≤ T) (α β : ℝ → ℝ) (t x : ℝ) : ℝ :=
  max (Set.IccExtend hT (fun s : Set.Icc 0 T ↦ α s.1) t)
    (min x (Set.IccExtend hT (fun s : Set.Icc 0 T ↦ β s.1) t))

private noncomputable def modifiedRhs {T : ℝ} (hT : 0 ≤ T) (f g h α β : ℝ → ℝ)
    (t x y : ℝ) : ℝ :=
  h t - g (truncClamp hT α β t x) - f (truncClamp hT α β t x) * y + x - truncClamp hT α β t x

private lemma continuous_truncClamp {T : ℝ} (hT : 0 ≤ T) {α β : ℝ → ℝ}
    (hα : ContinuousOn α (Set.Icc 0 T)) (hβ : ContinuousOn β (Set.Icc 0 T)) :
    Continuous (fun q : ℝ × ℝ ↦ truncClamp hT α β q.1 q.2) := by
  have hα_ext : Continuous (Set.IccExtend hT (fun s : Set.Icc 0 T ↦ α s.1)) :=
    continuous_IccExtend_iff.mpr hα.domRestrict
  have hβ_ext : Continuous (Set.IccExtend hT (fun s : Set.Icc 0 T ↦ β s.1)) :=
    continuous_IccExtend_iff.mpr hβ.domRestrict
  exact (hα_ext.comp continuous_fst).max (continuous_snd.min (hβ_ext.comp continuous_fst))

private lemma truncClamp_of_mem_Icc {T : ℝ} (hT : 0 ≤ T) (α β : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    truncClamp hT α β t x = max (α t) (min x (β t)) := by
  dsimp only [truncClamp]
  rw [Set.IccExtend_of_mem hT _ ht, Set.IccExtend_of_mem hT _ ht]

private lemma truncClamp_mem_Icc {T : ℝ} (hT : 0 ≤ T) (α β : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hαβ : α t ≤ β t) (x : ℝ) :
    truncClamp hT α β t x ∈ Set.Icc (α t) (β t) := by
  rw [truncClamp_of_mem_Icc hT α β ht x]
  exact ⟨le_max_left _ _, max_le hαβ (min_le_right _ _)⟩

private lemma truncClamp_eq_right_of_gt {T : ℝ} (hT : 0 ≤ T) (α β : ℝ → ℝ)
    {t x : ℝ} (ht : t ∈ Set.Icc 0 T) (hαβ : α t ≤ β t) (hx : β t < x) :
    truncClamp hT α β t x = β t := by
  rw [truncClamp_of_mem_Icc hT α β ht x, min_eq_right hx.le, max_eq_right hαβ]

private lemma truncClamp_eq_self_of_mem {T : ℝ} (hT : 0 ≤ T) (α β : ℝ → ℝ)
    {t x : ℝ} (ht : t ∈ Set.Icc 0 T) (hx : x ∈ Set.Icc (α t) (β t)) :
    truncClamp hT α β t x = x := by
  rw [truncClamp_of_mem_Icc hT α β ht x, min_eq_left hx.2, max_eq_right hx.1]

private lemma truncClamp_eq_left_of_lt {T : ℝ} (hT : 0 ≤ T) (α β : ℝ → ℝ)
    {t x : ℝ} (ht : t ∈ Set.Icc 0 T) (hαβ : α t ≤ β t) (hx : x < α t) :
    truncClamp hT α β t x = α t := by
  rw [truncClamp_of_mem_Icc hT α β ht x, min_eq_left (hx.le.trans hαβ), max_eq_left hx.le]

private lemma continuousOn_modifiedRhs {T : ℝ} (hT : 0 < T) {f g h α β : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ioi 0))
    (hh : ContinuousOn h (Set.Icc 0 T)) (hα_pos : ∀ t ∈ Set.Icc 0 T, 0 < α t)
    (hα_cont : ContinuousOn α (Set.Icc 0 T)) (hβ_cont : ContinuousOn β (Set.Icc 0 T))
    (hαβ : ∀ t ∈ Set.Icc 0 T, α t ≤ β t) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ modifiedRhs hT.le f g h α β q.1 q.2.1 q.2.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  have hγ3 : Continuous (fun q : ℝ × ℝ × ℝ ↦ truncClamp hT.le α β q.1 q.2.1) :=
    (continuous_truncClamp hT.le hα_cont hβ_cont).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hh3 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ h q.1) (Set.Icc 0 T ×ˢ Set.univ) :=
    hh.comp continuousOn_fst fun _ hq ↦ hq.1
  have hγ_pos : ∀ q ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (ℝ × ℝ)),
      0 < truncClamp hT.le α β q.1 q.2.1 := fun q hq ↦
    (hα_pos q.1 hq.1).trans_le (truncClamp_mem_Icc hT.le α β hq.1 (hαβ q.1 hq.1) q.2.1).1
  have hg3 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ g (truncClamp hT.le α β q.1 q.2.1))
      (Set.Icc 0 T ×ˢ Set.univ) := hg.comp hγ3.continuousOn fun q hq ↦ hγ_pos q hq
  have hf3 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f (truncClamp hT.le α β q.1 q.2.1))
      (Set.Icc 0 T ×ˢ Set.univ) := hf.comp hγ3.continuousOn fun q hq ↦ (hγ_pos q hq).le
  exact (((hh3.sub hg3).sub (hf3.mul (continuous_snd.comp continuous_snd).continuousOn)).add
    (continuous_fst.comp continuous_snd).continuousOn).sub hγ3.continuousOn

end Truncation

/-! ### 3. Boundary/Interior Extremum and Comparison Helpers -/

section ExtremumComparison

private lemma derivWithin_zero_nonpos_of_isMaxOn {T d : ℝ} {w : ℝ → ℝ} (hT : 0 < T)
    (hd : HasDerivWithinAt w d (Set.Icc 0 T) 0) (hmax : ∀ s ∈ Set.Icc 0 T, w s ≤ w 0) :
    d ≤ 0 := by
  by_contra! hd_pos
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd (d / 2) (half_pos hd_pos)
  set s := min (δ₁ / 2) (T / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ₁) (half_pos hT)
  have hs_mem : s ∈ Set.Icc 0 T \ {(0 : ℝ)} :=
    ⟨⟨hs_pos.le, (min_le_right _ _).trans (by linarith)⟩, hs_pos.ne'⟩
  have hs_dist : dist s 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have h1 := (abs_lt.mp (by rw [← Real.dist_eq]; exact hslope hs_mem hs_dist)).1
  rw [slope_def_field, sub_zero] at h1
  have hle : (w s - w 0) / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax s hs_mem.1)) hs_pos.le
  linarith

private lemma derivWithin_T_nonneg_of_isMaxOn {T d : ℝ} {w : ℝ → ℝ} (hT : 0 < T)
    (hd : HasDerivWithinAt w d (Set.Icc 0 T) T) (hmax : ∀ s ∈ Set.Icc 0 T, w s ≤ w T) :
    0 ≤ d := by
  by_contra! hd_neg
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd ((-d) / 2) (by linarith)
  set h := min (δ₁ / 2) (T / 2)
  have hh_pos : 0 < h := lt_min (half_pos hδ₁) (half_pos hT)
  set s := T - h
  have hs_lt_T : s < T := sub_lt_self T hh_pos
  have hs_mem : s ∈ Set.Icc 0 T \ {T} :=
    ⟨⟨by linarith [show h ≤ T / 2 from min_le_right _ _], hs_lt_T.le⟩, hs_lt_T.ne⟩
  have hs_dist : dist s T < δ₁ := by
    rw [Real.dist_eq, show s - T = -h by dsimp [s]; ring, abs_neg, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have h2 := (abs_lt.mp (by rw [← Real.dist_eq]; exact hslope hs_mem hs_dist)).2
  rw [slope_def_field] at h2
  have hge : 0 ≤ (w s - w T) / (s - T) := div_nonneg_of_nonpos
    (sub_nonpos.mpr (hmax s hs_mem.1)) (sub_nonpos.mpr hs_lt_T.le)
  linarith

private lemma exists_Ico_isMaxOn_deriv_eq_zero {T : ℝ} {w w' : ℝ → ℝ} (hT : 0 < T)
    (hw : ContinuousOn w (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt w (w' t) (Set.Icc 0 T) t)
    (hper : w 0 = w T) (hper' : w' T ≤ w' 0) :
    ∃ t₀ ∈ Set.Ico 0 T, (∀ t ∈ Set.Icc 0 T, w t ≤ w t₀) ∧ w' t₀ = 0 := by
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hw
  rcases eq_or_lt_of_le ht_max.1 with ht0 | ht_gt0
  · have hmax0 : ∀ s ∈ Set.Icc 0 T, w s ≤ w 0 := fun s hs ↦ ht0 ▸ hmax hs
    have hmaxT : ∀ s ∈ Set.Icc 0 T, w s ≤ w T := fun s hs ↦ hper ▸ hmax0 s hs
    have hd0 : w' 0 ≤ 0 := derivWithin_zero_nonpos_of_isMaxOn hT
      (hderiv 0 (left_mem_Icc.mpr hT.le)) hmax0
    have hdT : 0 ≤ w' T := derivWithin_T_nonneg_of_isMaxOn hT
      (hderiv T (right_mem_Icc.mpr hT.le)) hmaxT
    exact ⟨0, ⟨le_rfl, hT⟩, hmax0, by linarith⟩
  · rcases eq_or_lt_of_le ht_max.2 with htT | ht_ltT
    · have hmaxT : ∀ s ∈ Set.Icc 0 T, w s ≤ w T := fun s hs ↦ htT ▸ hmax hs
      have hmax0 : ∀ s ∈ Set.Icc 0 T, w s ≤ w 0 := fun s hs ↦ hper.symm ▸ hmaxT s hs
      have hd0 : w' 0 ≤ 0 := derivWithin_zero_nonpos_of_isMaxOn hT
        (hderiv 0 (left_mem_Icc.mpr hT.le)) hmax0
      have hdT : 0 ≤ w' T := derivWithin_T_nonneg_of_isMaxOn hT
        (hderiv T (right_mem_Icc.mpr hT.le)) hmaxT
      exact ⟨0, ⟨le_rfl, hT⟩, hmax0, by linarith⟩
    · have hloc : IsLocalMax w t_max :=
        Filter.mem_of_superset (Icc_mem_nhds ht_gt0 ht_ltT) fun s hs ↦ hmax hs
      have hd := (hderiv t_max ht_max).hasDerivAt (Icc_mem_nhds ht_gt0 ht_ltT)
      exact ⟨t_max, ⟨ht_max.1, ht_ltT⟩, fun s hs ↦ hmax hs, hloc.hasDerivAt_eq_zero hd⟩

private lemma le_deriv_of_isMaxOn_Icc {T t₀ d₁ d₂ : ℝ} {w w' Φ₁ Φ₂ : ℝ → ℝ}
    (ht₀ : t₀ ∈ Set.Ico 0 T) (hw : ContinuousOn w (Set.Icc 0 T))
    (hderiv_w : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt w (w' t) (Set.Icc 0 T) t)
    (hmax : ∀ t ∈ Set.Icc 0 T, w t ≤ w t₀)
    (hΦ_eq : Φ₁ t₀ = Φ₂ t₀)
    (hd₁ : HasDerivWithinAt Φ₁ d₁ (Set.Icc 0 T) t₀)
    (hd₂ : HasDerivWithinAt Φ₂ d₂ (Set.Icc 0 T) t₀)
    (hmono : ∀ s ∈ Set.Ioo t₀ T, Φ₂ s < Φ₁ s → 0 < w' s) :
    d₁ ≤ d₂ := by
  by_contra! hd_gt
  set ε := (d₁ - d₂) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hd_gt)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd₁ hd₂
  obtain ⟨δ₁, hδ₁, hs₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd₁ ε hε
  obtain ⟨δ₂, hδ₂, hs₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd₂ ε hε
  set δ := min (min δ₁ δ₂) (T - t₀)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr ht₀.2)
  have hw'_pos : ∀ s ∈ Set.Ioo t₀ (t₀ + δ), 0 < w' s := by
    intro s hs
    have hs_IooT : s ∈ Set.Ioo t₀ T :=
      ⟨hs.1, hs.2.trans_le (by linarith [show δ ≤ T - t₀ from min_le_right _ _])⟩
    have hs_mem : s ∈ Set.Icc 0 T \ {t₀} :=
      ⟨⟨ht₀.1.trans hs.1.le, hs_IooT.2.le⟩, hs.1.ne'⟩
    have hs_dist1 : dist s t₀ < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      exact (sub_lt_iff_lt_add'.mpr hs.2).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))
    have hs_dist2 : dist s t₀ < δ₂ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      exact (sub_lt_iff_lt_add'.mpr hs.2).trans_le
        ((min_le_left _ _).trans (min_le_right _ _))
    have h1 := (abs_lt.mp (by rw [← Real.dist_eq]; exact hs₁ hs_mem hs_dist1)).1
    have h2 := (abs_lt.mp (by rw [← Real.dist_eq]; exact hs₂ hs_mem hs_dist2)).2
    rw [slope_def_field] at h1 h2
    dsimp only [ε] at h1 h2
    have hslope_lt : (Φ₂ s - Φ₂ t₀) / (s - t₀) < (Φ₁ s - Φ₁ t₀) / (s - t₀) := by linarith
    have hsub_lt : Φ₂ s - Φ₂ t₀ < Φ₁ s - Φ₁ t₀ :=
      (div_lt_div_iff_of_pos_right (sub_pos.mpr hs.1)).mp hslope_lt
    rw [← hΦ_eq] at hsub_lt
    exact hmono s hs_IooT (by linarith)
  have hsub_icc : Set.Icc t₀ (t₀ + δ / 2) ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc ht₀.1 (by linarith [show δ ≤ T - t₀ from min_le_right _ _])
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (f := w) (f' := w')
    (by linarith : t₀ < t₀ + δ / 2) (hw.mono hsub_icc) fun x hx ↦
    (hderiv_w x (hsub_icc (Set.Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (ht₀.1.trans_lt hx.1)
        (hx.2.trans_le (by linarith [show δ ≤ T - t₀ from min_le_right _ _])))
  have hξ_pos : 0 < w' ξ := hw'_pos ξ ⟨hξ.1, hξ.2.trans (by linarith)⟩
  rw [hξ_eq] at hξ_pos
  have hw_lt : w t₀ < w (t₀ + δ / 2) :=
    sub_pos.mp ((div_pos_iff_of_pos_right (by linarith)).mp hξ_pos)
  linarith [hmax (t₀ + δ / 2) (hsub_icc (Set.right_mem_Icc.mpr (by linarith)))]

end ExtremumComparison

/-! ### 4. Step A, Step B, and Step D A Priori and Comparison Lemmas -/

section AprioriAndComparison

private lemma stepA_val_bound {T M₁ lam : ℝ} {p f g h α β : ℝ → ℝ}
    {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hp : IsPeriodicExponent T p)
    (hℓ_eq : ∀ t x y, ℓ t x y = modifiedRhs hp.nonneg f g h α β t x y)
    (hℓ_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ℓ q.1 q.2.1 q.2.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hαβ : ∀ t ∈ Set.Icc 0 T, α t ≤ β t)
    (hβ_lt : ∀ t ∈ Set.Icc 0 T, β t < M₁)
    (hneg_lt_α : ∀ t ∈ Set.Icc 0 T, -M₁ < α t)
    (hrhs_pos : ∀ t ∈ Set.Icc 0 T, 0 < h t - g (β t) + M₁ - β t)
    (hrhs_neg : ∀ t ∈ Set.Icc 0 T, h t - g (α t) - M₁ - α t < 0)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) {u : ODE.PeriodicC1 T}
    (hsol : IsCaratheodoryBvpSol T p (fun t x y ↦ lam * ℓ t x y) u) :
    ∀ t ∈ Set.Icc 0 T, |u.val hp.nonneg t| < M₁ := by
  have hcont_lam : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ lam * ℓ q.1 q.2.1 q.2.2)
      (Set.Icc 0 T ×ˢ Set.univ) := continuousOn_const.mul hℓ_cont
  have hderiv_phi : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (u.derivVal hp.nonneg s))
        (lam * ℓ t (u.val hp.nonneg t) (u.derivVal hp.nonneg t)) (Set.Icc 0 T) t :=
    fun _ ht ↦ ODE.hasDerivWithinAt_phiPower_of_continuousOn hp.pos hcont_lam hsol ht
  have hupper : ∀ t ∈ Set.Icc 0 T, u.val hp.nonneg t < M₁ := by
    by_contra! hnot
    obtain ⟨t₁, ht₁, hge⟩ := hnot
    obtain ⟨t₀, ht₀, hmax, hdu0⟩ := exists_Ico_isMaxOn_deriv_eq_zero hp.pos
      (u.continuous_val hp.nonneg).continuousOn
      (fun t ht ↦ u.hasDerivWithinAt_val hp.pos ht)
      (u.val_zero_eq_val_T hp.nonneg)
      (u.derivVal_zero_eq_derivVal_T hp.nonneg).ge
    have ht₀_Icc : t₀ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self ht₀
    have hu_ge_M₁ : M₁ ≤ u.val hp.nonneg t₀ := hge.trans (hmax t₁ ht₁)
    have hγ_eq : truncClamp hp.nonneg α β t₀ (u.val hp.nonneg t₀) = β t₀ :=
      truncClamp_eq_right_of_gt hp.nonneg α β ht₀_Icc (hαβ t₀ ht₀_Icc)
        ((hβ_lt t₀ ht₀_Icc).trans_le hu_ge_M₁)
    have hD_pos : 0 < lam * ℓ t₀ (u.val hp.nonneg t₀) (u.derivVal hp.nonneg t₀) := by
      refine mul_pos hlam.1 ?_
      rw [hℓ_eq]
      dsimp only [modifiedRhs]
      rw [hγ_eq, hdu0, mul_zero, sub_zero]
      linarith [hrhs_pos t₀ ht₀_Icc]
    have hΦ0 : ODE.phiPower (p t₀) (u.derivVal hp.nonneg t₀) = 0 := by
      rw [hdu0, ODE.phiPower_zero]
    have hd := hderiv_phi t₀ ht₀_Icc
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    set D := lam * ℓ t₀ (u.val hp.nonneg t₀) (u.derivVal hp.nonneg t₀)
    obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd (D / 2) (half_pos hD_pos)
    set δ := min δ₁ (T - t₀)
    have hδ : 0 < δ := lt_min hδ₁ (sub_pos.mpr ht₀.2)
    have hdu_pos : ∀ s ∈ Set.Ioo t₀ (t₀ + δ), 0 < u.derivVal hp.nonneg s := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc 0 T :=
        ⟨ht₀.1.trans hs.1.le, by linarith [hs.2, show δ ≤ T - t₀ from min_le_right _ _]⟩
      have hs_dist : dist s t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        exact (sub_lt_iff_lt_add'.mpr hs.2).trans_le (min_le_left _ _)
      have h1 := (abs_lt.mp (by rw [← Real.dist_eq]; exact hslope ⟨hs_Icc, hs.1.ne'⟩ hs_dist)).1
      rw [slope_def_field, hΦ0, sub_zero] at h1
      have hΦ_pos : 0 < ODE.phiPower (p s) (u.derivVal hp.nonneg s) :=
        (div_pos_iff_of_pos_right (sub_pos.mpr hs.1)).mp (by linarith)
      exact (ODE.phiPower_pos_iff (hp.one_lt hs_Icc)).mp hΦ_pos
    have hsub_icc : Set.Icc t₀ (t₀ + δ / 2) ⊆ Set.Icc 0 T :=
      Set.Icc_subset_Icc ht₀.1 (by linarith [show δ ≤ T - t₀ from min_le_right _ _])
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (f := u.val hp.nonneg)
      (f' := u.derivVal hp.nonneg) (by linarith : t₀ < t₀ + δ / 2)
      ((u.continuous_val hp.nonneg).continuousOn.mono hsub_icc) fun x hx ↦
      u.hasDerivAt_val hp.pos ⟨ht₀.1.trans_lt hx.1,
        hx.2.trans_le (by linarith [show δ ≤ T - t₀ from min_le_right _ _])⟩
    have hξ_pos : 0 < u.derivVal hp.nonneg ξ := hdu_pos ξ ⟨hξ.1, hξ.2.trans (by linarith)⟩
    rw [hξ_eq] at hξ_pos
    have hu_lt : u.val hp.nonneg t₀ < u.val hp.nonneg (t₀ + δ / 2) :=
      sub_pos.mp ((div_pos_iff_of_pos_right (by linarith)).mp hξ_pos)
    linarith [hmax (t₀ + δ / 2) (hsub_icc (Set.right_mem_Icc.mpr (by linarith)))]
  have hlower : ∀ t ∈ Set.Icc 0 T, -M₁ < u.val hp.nonneg t := by
    by_contra! hnot
    obtain ⟨t₁, ht₁, hle⟩ := hnot
    obtain ⟨t₀, ht₀, hmax, hdu0⟩ := exists_Ico_isMaxOn_deriv_eq_zero hp.pos
      (u.continuous_val hp.nonneg).continuousOn.neg
      (fun t ht ↦ (u.hasDerivWithinAt_val hp.pos ht).neg)
      (by simp only [Pi.neg_apply, u.val_zero_eq_val_T hp.nonneg])
      (by simp only [u.derivVal_zero_eq_derivVal_T hp.nonneg, le_rfl])
    have ht₀_Icc : t₀ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self ht₀
    have hdu0' : u.derivVal hp.nonneg t₀ = 0 := neg_eq_zero.mp hdu0
    have hu_le_negM₁ : u.val hp.nonneg t₀ ≤ -M₁ := by
      have := hmax t₁ ht₁; dsimp only [Pi.neg_apply] at this; linarith
    have hγ_eq : truncClamp hp.nonneg α β t₀ (u.val hp.nonneg t₀) = α t₀ :=
      truncClamp_eq_left_of_lt hp.nonneg α β ht₀_Icc (hαβ t₀ ht₀_Icc)
        (hu_le_negM₁.trans_lt (hneg_lt_α t₀ ht₀_Icc))
    have hD_neg : lam * ℓ t₀ (u.val hp.nonneg t₀) (u.derivVal hp.nonneg t₀) < 0 := by
      refine mul_neg_of_pos_of_neg hlam.1 ?_
      rw [hℓ_eq]
      dsimp only [modifiedRhs]
      rw [hγ_eq, hdu0', mul_zero, sub_zero]
      linarith [hrhs_neg t₀ ht₀_Icc]
    have hΦ0 : ODE.phiPower (p t₀) (u.derivVal hp.nonneg t₀) = 0 := by
      rw [hdu0', ODE.phiPower_zero]
    have hd := hderiv_phi t₀ ht₀_Icc
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    set D := lam * ℓ t₀ (u.val hp.nonneg t₀) (u.derivVal hp.nonneg t₀)
    obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd ((-D) / 2) (by linarith)
    set δ := min δ₁ (T - t₀)
    have hδ : 0 < δ := lt_min hδ₁ (sub_pos.mpr ht₀.2)
    have hdu_neg : ∀ s ∈ Set.Ioo t₀ (t₀ + δ), u.derivVal hp.nonneg s < 0 := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc 0 T :=
        ⟨ht₀.1.trans hs.1.le, by linarith [hs.2, show δ ≤ T - t₀ from min_le_right _ _]⟩
      have hs_dist : dist s t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        exact (sub_lt_iff_lt_add'.mpr hs.2).trans_le (min_le_left _ _)
      have h2 := (abs_lt.mp (by rw [← Real.dist_eq]; exact hslope ⟨hs_Icc, hs.1.ne'⟩ hs_dist)).2
      rw [slope_def_field, hΦ0, sub_zero] at h2
      have hΦ_neg : ODE.phiPower (p s) (u.derivVal hp.nonneg s) < 0 := by
        rcases div_neg_iff.mp (by linarith :
            ODE.phiPower (p s) (u.derivVal hp.nonneg s) / (s - t₀) < 0) with
          ⟨_, hden⟩ | ⟨hnum, _⟩
        · linarith [hs.1]
        · exact hnum
      by_contra! hnn
      exact hΦ_neg.not_ge ((ODE.phiPower_nonneg_iff (hp.one_lt hs_Icc)).mpr hnn)
    have hsub_icc : Set.Icc t₀ (t₀ + δ / 2) ⊆ Set.Icc 0 T :=
      Set.Icc_subset_Icc ht₀.1 (by linarith [show δ ≤ T - t₀ from min_le_right _ _])
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (f := u.val hp.nonneg)
      (f' := u.derivVal hp.nonneg) (by linarith : t₀ < t₀ + δ / 2)
      ((u.continuous_val hp.nonneg).continuousOn.mono hsub_icc) fun x hx ↦
      u.hasDerivAt_val hp.pos ⟨ht₀.1.trans_lt hx.1,
        hx.2.trans_le (by linarith [show δ ≤ T - t₀ from min_le_right _ _])⟩
    have hξ_neg : u.derivVal hp.nonneg ξ < 0 := hdu_neg ξ ⟨hξ.1, hξ.2.trans (by linarith)⟩
    rw [hξ_eq] at hξ_neg
    have hu_gt : u.val hp.nonneg (t₀ + δ / 2) < u.val hp.nonneg t₀ := by
      rcases div_neg_iff.mp hξ_neg with ⟨_, hden⟩ | ⟨hnum, _⟩
      · linarith
      · linarith
    have := hmax (t₀ + δ / 2) (hsub_icc (Set.right_mem_Icc.mpr (by linarith)))
    dsimp only [Pi.neg_apply] at this; linarith
  exact fun t ht ↦ abs_lt.mpr ⟨hlower t ht, hupper t ht⟩

private lemma stepB_derivVal_bound {T M₁ c₃ M₂ lam : ℝ} {p : ℝ → ℝ}
    {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hp : IsPeriodicExponent T p)
    (hℓ_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ℓ q.1 q.2.1 q.2.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hc₃_pos : 0 < c₃)
    (hnagumo : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ {x : ℝ}, |x| ≤ M₁ → ∀ y : ℝ,
      |ℓ t x y| ≤ c₃ * (1 + |y|))
    (hM₂_gt1 : 1 < M₂)
    (hM₂_large : (2 * M₁ / T + 1) ^ (pMax T p - 1) + c₃ * (T + 2 * M₁) <
      M₂ ^ (pMin T p - 1))
    (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) {u : ODE.PeriodicC1 T}
    (hu_bound : ∀ t ∈ Set.Icc 0 T, |u.val hp.nonneg t| < M₁)
    (hsol : IsCaratheodoryBvpSol T p (fun t x y ↦ lam * ℓ t x y) u) :
    ∀ t ∈ Set.Icc 0 T, |u.derivVal hp.nonneg t| < M₂ := by
  set A : ℝ := (2 * M₁ / T + 1) ^ (pMax T p - 1)
  set B : ℝ := M₂ ^ (pMin T p - 1)
  have hM₁_pos : 0 < M₁ := (abs_nonneg _).trans_lt (hu_bound 0 (left_mem_Icc.mpr hp.nonneg))
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by have := hp.pos; positivity) _
  have hA_lt_B : A < B := by
    have : 0 < c₃ * (T + 2 * M₁) := mul_pos hc₃_pos (by linarith [hp.pos])
    linarith
  have hcont_lam : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ lam * ℓ q.1 q.2.1 q.2.2)
      (Set.Icc 0 T ×ˢ Set.univ) := continuousOn_const.mul hℓ_cont
  have hderiv_phi : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (u.derivVal hp.nonneg s))
        (lam * ℓ t (u.val hp.nonneg t) (u.derivVal hp.nonneg t)) (Set.Icc 0 T) t :=
    fun _ ht ↦ ODE.hasDerivWithinAt_phiPower_of_continuousOn hp.pos hcont_lam hsol ht
  let Φ : ℝ → ℝ := fun t ↦ ODE.phiPower (p t) (u.derivVal hp.nonneg t)
  let φ : ℝ → ℝ := fun t ↦ |Φ t|
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    (ODE.continuousOn_phiPower_comp hp.continuousOn hp.2.2.1
      (u.continuous_derivVal hp.nonneg).continuousOn).norm
  obtain ⟨τ₀, hτ₀_oo, hdu_τ₀⟩ := exists_hasDerivAt_eq_zero (f := u.val hp.nonneg)
    (f' := u.derivVal hp.nonneg) hp.pos (u.continuous_val hp.nonneg).continuousOn
    (u.val_zero_eq_val_T hp.nonneg) fun x hx ↦ u.hasDerivAt_val hp.pos hx
  have hτ₀_Icc : τ₀ ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hτ₀_oo
  have hφ_τ₀ : φ τ₀ ≤ A := by
    have : φ τ₀ = 0 := by dsimp [φ, Φ]; rw [hdu_τ₀, ODE.phiPower_zero, abs_zero]
    linarith
  by_contra! hnot
  obtain ⟨τ₁, hτ₁_Icc, hdu_τ₁⟩ := hnot
  have hφ_τ₁ : B ≤ φ τ₁ := by
    have h1 : φ τ₁ = |u.derivVal hp.nonneg τ₁| ^ (p τ₁ - 1) :=
      ODE.abs_phiPower (hp.one_lt hτ₁_Icc)
    rw [h1]
    exact (Real.rpow_le_rpow (by positivity) hdu_τ₁ (sub_pos.mpr (one_lt_pMin hp)).le).trans
      (Real.rpow_le_rpow_of_exponent_le (hM₂_gt1.le.trans hdu_τ₁)
        (sub_le_sub_right (pMin_le hp hτ₁_Icc) 1))
  obtain ⟨t₀, ht₀_Icc, t₁, ht₁_Icc, hφt₀, hφt₁, hord, hrev⟩ :=
    ivt_crossing_subinterval hA_lt_B hφ_cont hτ₀_Icc hτ₁_Icc hφ_τ₀ hφ_τ₁
  set a : ℝ := min t₀ t₁
  set b : ℝ := max t₀ t₁
  have hab_le : a ≤ b := min_le_max
  have hsub_0T : Set.Icc a b ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc (le_min ht₀_Icc.1 ht₁_Icc.1) (max_le ht₀_Icc.2 ht₁_Icc.2)
  have hφ_in_AB : ∀ t ∈ Set.Icc a b, φ t ∈ Set.Icc A B := by
    intro t ht
    rcases lt_trichotomy t₀ t₁ with hlt | rfl | hgt
    · dsimp only [a, b] at ht
      rw [min_eq_left hlt.le, max_eq_right hlt.le] at ht; exact hord hlt t ht
    · exfalso; linarith [hφt₀, hφt₁]
    · dsimp only [a, b] at ht
      rw [min_eq_right hgt.le, max_eq_left hgt.le] at ht; exact hrev hgt t ht
  have hΦ_ne_zero : ∀ t ∈ Set.Icc a b, Φ t ≠ 0 := fun t ht h0 ↦ by
    have : φ t = 0 := by dsimp [φ]; rw [h0, abs_zero]
    linarith [(hφ_in_AB t ht).1]
  have hΦ_cont_ab : ContinuousOn Φ (Set.Icc a b) :=
    (ODE.continuousOn_phiPower_comp hp.continuousOn hp.2.2.1
      (u.continuous_derivVal hp.nonneg).continuousOn).mono hsub_0T
  have hΦ_sign : (∀ t ∈ Set.Icc a b, 0 < Φ t) ∨ (∀ t ∈ Set.Icc a b, Φ t < 0) := by
    rcases lt_or_gt_of_ne (hΦ_ne_zero a (Set.left_mem_Icc.mpr hab_le)) with ha_neg | ha_pos
    · right; intro t ht
      by_contra! ht_nonneg
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (Φ a) (Φ t) := by
        rw [Set.uIcc_of_le (ha_neg.le.trans ht_nonneg)]; exact ⟨ha_neg.le, ht_nonneg⟩
      obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc
        (hΦ_cont_ab.mono (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hab_le) ht)) h0_mem
      exact hΦ_ne_zero s (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hab_le) ht hs) hs0
    · left; intro t ht
      by_contra! ht_nonpos
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (Φ a) (Φ t) := by
        rw [Set.uIcc_of_ge (ht_nonpos.trans ha_pos.le)]; exact ⟨ht_nonpos, ha_pos.le⟩
      obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc
        (hΦ_cont_ab.mono (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hab_le) ht)) h0_mem
      exact hΦ_ne_zero s (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hab_le) ht hs) hs0
  let σ : ℝ := if 0 < Φ a then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_Φ : ∀ t ∈ Set.Icc a b, φ t = σ * Φ t := by
    intro t ht
    rcases hΦ_sign with hpos | hneg
    · have ha : 0 < Φ a := hpos a (Set.left_mem_Icc.mpr hab_le)
      dsimp [φ, σ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), one_mul, abs_of_pos (hpos t ht)]
    · have ha : ¬ 0 < Φ a := not_lt.mpr (hneg a (Set.left_mem_Icc.mpr hab_le)).le
      dsimp [φ, σ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), abs_of_neg (hneg t ht)]; ring
  have hσ_du : ∀ t ∈ Set.Icc a b, |u.derivVal hp.nonneg t| = σ * u.derivVal hp.nonneg t := by
    intro t ht
    have hp_gt1 := hp.one_lt (hsub_0T ht)
    rcases hΦ_sign with hpos | hneg
    · have ha : 0 < Φ a := hpos a (Set.left_mem_Icc.mpr hab_le)
      have hdu : 0 < u.derivVal hp.nonneg t := (ODE.phiPower_pos_iff hp_gt1).mp (hpos t ht)
      dsimp [σ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), one_mul, abs_of_pos hdu]
    · have ha : ¬ 0 < Φ a := not_lt.mpr (hneg a (Set.left_mem_Icc.mpr hab_le)).le
      have hdu : u.derivVal hp.nonneg t < 0 := by
        by_contra! hnn
        exact (hneg t ht).not_ge ((ODE.phiPower_nonneg_iff hp_gt1).mpr hnn)
      dsimp [σ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), abs_of_neg hdu]; ring
  have hφ_diff : B - A ≤ |φ b - φ a| := by
    dsimp only [a, b]
    rcases le_total t₀ t₁ with hle | hge
    · rw [min_eq_left hle, max_eq_right hle, hφt₀, hφt₁, abs_of_pos (sub_pos.mpr hA_lt_B)]
    · rw [min_eq_right hge, max_eq_left hge, hφt₀, hφt₁,
        show A - B = -(B - A) by ring, abs_neg, abs_of_pos (sub_pos.mpr hA_lt_B)]
  let rhs : ℝ → ℝ := fun t ↦
    σ * (lam * ℓ t (u.val hp.nonneg t) (u.derivVal hp.nonneg t))
  have hrhs_cont : ContinuousOn rhs (Set.Icc a b) := by
    have hℓ_t : ContinuousOn (fun t ↦ ℓ t (u.val hp.nonneg t) (u.derivVal hp.nonneg t))
        (Set.Icc 0 T) :=
      hℓ_cont.comp (continuousOn_id.prodMk ((u.continuous_val hp.nonneg).continuousOn.prodMk
        (u.continuous_derivVal hp.nonneg).continuousOn)) fun _ ht ↦ ⟨ht, trivial⟩
    exact continuousOn_const.mul (continuousOn_const.mul (hℓ_t.mono hsub_0T))
  have hftc_Φ : ∫ t in a..b, rhs t = σ * Φ b - σ * Φ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab_le
      (continuousOn_const.mul hΦ_cont_ab)
      (fun t ht ↦ ((hderiv_phi t (hsub_0T (Set.Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds ((hsub_0T (Set.left_mem_Icc.mpr hab_le)).1.trans_lt ht.1)
          (ht.2.trans_le (hsub_0T (Set.right_mem_Icc.mpr hab_le)).2))).const_mul σ)
      (hrhs_cont.intervalIntegrable_of_Icc hab_le)
  let maj : ℝ → ℝ := fun t ↦ c₃ * (1 + σ * u.derivVal hp.nonneg t)
  have hmaj_cont : ContinuousOn maj (Set.Icc a b) :=
    continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.mul (u.continuous_derivVal hp.nonneg).continuousOn))
  have hint_le : |∫ t in a..b, rhs t| ≤ ∫ t in a..b, maj t := by
    calc |∫ t in a..b, rhs t|
        ≤ ∫ t in a..b, |rhs t| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := rhs) hab_le
      _ ≤ ∫ t in a..b, maj t :=
          intervalIntegral.integral_mono_on hab_le (hrhs_cont.norm.intervalIntegrable_of_Icc hab_le)
            (hmaj_cont.intervalIntegrable_of_Icc hab_le) fun t ht ↦ by
              dsimp only [rhs, maj]
              rw [abs_mul, hσ_abs, one_mul, abs_mul, abs_of_pos hlam.1, ← hσ_du t ht]
              exact (mul_le_of_le_one_left (abs_nonneg _) hlam.2).trans
                (hnagumo (hsub_0T ht) (hu_bound t (hsub_0T ht)).le _)
  have hftc_maj :
      ∫ t in a..b, maj t = c₃ * ((b - a) + σ * (u.val hp.nonneg b - u.val hp.nonneg a)) := by
    have h1 : ∫ t in a..b, ((1 : ℝ) + σ * u.derivVal hp.nonneg t) =
        (b - a) + (σ * u.val hp.nonneg b - σ * u.val hp.nonneg a) := by
      rw [intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ))
          (g := fun t ↦ σ * u.derivVal hp.nonneg t) intervalIntegrable_const
          ((continuousOn_const.mul (u.continuous_derivVal hp.nonneg).continuousOn
            ).intervalIntegrable_of_Icc hab_le),
        intervalIntegral.integral_const (1 : ℝ), smul_eq_mul, mul_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab_le
          (continuousOn_const.mul (u.continuous_val hp.nonneg).continuousOn)
          (fun t ht ↦ ((u.hasDerivAt_val hp.pos
            ⟨(hsub_0T (Set.left_mem_Icc.mpr hab_le)).1.trans_lt ht.1,
              ht.2.trans_le (hsub_0T (Set.right_mem_Icc.mpr hab_le)).2⟩).const_mul σ))
          ((continuousOn_const.mul (u.continuous_derivVal hp.nonneg).continuousOn
            ).intervalIntegrable_of_Icc hab_le)]
      dsimp only [Pi.mul_apply]
    calc ∫ t in a..b, maj t
        = c₃ * ∫ t in a..b, ((1 : ℝ) + σ * u.derivVal hp.nonneg t) :=
          intervalIntegral.integral_const_mul c₃ _
      _ = c₃ * ((b - a) + σ * (u.val hp.nonneg b - u.val hp.nonneg a)) := by rw [h1]; ring
  have hba_le_T : b - a ≤ T := by
    have ha0 : 0 ≤ a := (hsub_0T (Set.left_mem_Icc.mpr hab_le)).1
    have hbT : b ≤ T := (hsub_0T (Set.right_mem_Icc.mpr hab_le)).2
    linarith
  have hu_osc : σ * (u.val hp.nonneg b - u.val hp.nonneg a) ≤ 2 * M₁ := by
    have h1 : σ * (u.val hp.nonneg b - u.val hp.nonneg a) ≤
        |σ * (u.val hp.nonneg b - u.val hp.nonneg a)| := le_abs_self _
    rw [abs_mul, hσ_abs, one_mul] at h1
    have ha_bnd := (hu_bound a (hsub_0T (Set.left_mem_Icc.mpr hab_le))).le
    have hb_bnd := (hu_bound b (hsub_0T (Set.right_mem_Icc.mpr hab_le))).le
    linarith [abs_sub (u.val hp.nonneg b) (u.val hp.nonneg a)]
  have hfinal_le : B - A ≤ c₃ * (T + 2 * M₁) := by
    calc B - A ≤ |φ b - φ a| := hφ_diff
      _ = |σ * Φ b - σ * Φ a| := by
          rw [hσ_Φ b (Set.right_mem_Icc.mpr hab_le), hσ_Φ a (Set.left_mem_Icc.mpr hab_le)]
      _ = |∫ t in a..b, rhs t| := by rw [hftc_Φ]
      _ ≤ ∫ t in a..b, maj t := hint_le
      _ = c₃ * ((b - a) + σ * (u.val hp.nonneg b - u.val hp.nonneg a)) := hftc_maj
      _ ≤ c₃ * (T + 2 * M₁) := mul_le_mul_of_nonneg_left (by linarith) hc₃_pos.le
  linarith

private lemma stepD_lower_le_sol {T : ℝ} {p f g h α β α' dϕα : ℝ → ℝ}
    {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hp : IsPeriodicExponent T p)
    (hℓ_eq : ∀ t x y, ℓ t x y = modifiedRhs hp.nonneg f g h α β t x y)
    (hα_cont : ContinuousOn α (Set.Icc 0 T))
    (hα_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt α (α' t) (Set.Icc 0 T) t)
    (hdϕα_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (α' s)) (dϕα t) (Set.Icc 0 T) t)
    (hα_per : α 0 = α T) (hα'_per : α' T ≤ α' 0)
    (hα_ineq : ∀ t ∈ Set.Icc 0 T, h t ≤ dϕα t + f (α t) * α' t + g (α t))
    (hαβ : ∀ t ∈ Set.Icc 0 T, α t ≤ β t)
    {u : ODE.PeriodicC1 T}
    (hderiv_u : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (u.derivVal hp.nonneg s))
        (ℓ t (u.val hp.nonneg t) (u.derivVal hp.nonneg t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, α t ≤ u.val hp.nonneg t := by
  by_contra! hnot
  obtain ⟨t₁, ht₁, hlt_u⟩ := hnot
  obtain ⟨t₀, ht₀, hmax, hdw0⟩ := exists_Ico_isMaxOn_deriv_eq_zero hp.pos
    (hα_cont.sub (u.continuous_val hp.nonneg).continuousOn)
    (fun t ht ↦ (hα_deriv t ht).sub (u.hasDerivWithinAt_val hp.pos ht))
    (by simp only [Pi.sub_apply, hα_per, u.val_zero_eq_val_T hp.nonneg])
    (by simp only [u.derivVal_zero_eq_derivVal_T hp.nonneg]; linarith)
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self ht₀
  have hdu_eq : α' t₀ = u.derivVal hp.nonneg t₀ := sub_eq_zero.mp hdw0
  have hu_lt_α : u.val hp.nonneg t₀ < α t₀ := by
    have := hmax t₁ ht₁; dsimp only [Pi.sub_apply] at this; linarith
  have hd_le : dϕα t₀ ≤ ℓ t₀ (u.val hp.nonneg t₀) (u.derivVal hp.nonneg t₀) :=
    le_deriv_of_isMaxOn_Icc ht₀
      (hα_cont.sub (u.continuous_val hp.nonneg).continuousOn)
      (fun t ht ↦ (hα_deriv t ht).sub (u.hasDerivWithinAt_val hp.pos ht))
      hmax (by rw [hdu_eq]) (hdϕα_deriv t₀ ht₀_Icc) (hderiv_u t₀ ht₀_Icc)
      fun s hs hphi_lt ↦ sub_pos.mpr
        ((ODE.strictMono_phiPower (hp.one_lt ⟨ht₀.1.trans hs.1.le, hs.2.le⟩)).lt_iff_lt.mp hphi_lt)
  have hγ_eq : truncClamp hp.nonneg α β t₀ (u.val hp.nonneg t₀) = α t₀ :=
    truncClamp_eq_left_of_lt hp.nonneg α β ht₀_Icc (hαβ t₀ ht₀_Icc) hu_lt_α
  have hℓ_val : ℓ t₀ (u.val hp.nonneg t₀) (u.derivVal hp.nonneg t₀) =
      h t₀ - g (α t₀) - f (α t₀) * α' t₀ + (u.val hp.nonneg t₀ - α t₀) := by
    rw [hℓ_eq]; dsimp only [modifiedRhs]; rw [hγ_eq, ← hdu_eq]; ring
  linarith [hα_ineq t₀ ht₀_Icc]

private lemma stepD_sol_le_upper {T : ℝ} {p f g h α β β' dϕβ : ℝ → ℝ}
    {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hp : IsPeriodicExponent T p)
    (hℓ_eq : ∀ t x y, ℓ t x y = modifiedRhs hp.nonneg f g h α β t x y)
    (hβ_cont : ContinuousOn β (Set.Icc 0 T))
    (hβ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt β (β' t) (Set.Icc 0 T) t)
    (hdϕβ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (β' s)) (dϕβ t) (Set.Icc 0 T) t)
    (hβ_per : β 0 = β T) (hβ'_per : β' 0 ≤ β' T)
    (hβ_ineq : ∀ t ∈ Set.Icc 0 T, dϕβ t + f (β t) * β' t + g (β t) ≤ h t)
    (hαβ : ∀ t ∈ Set.Icc 0 T, α t ≤ β t)
    {u : ODE.PeriodicC1 T}
    (hderiv_u : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (u.derivVal hp.nonneg s))
        (ℓ t (u.val hp.nonneg t) (u.derivVal hp.nonneg t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, u.val hp.nonneg t ≤ β t := by
  by_contra! hnot
  obtain ⟨t₁, ht₁, hgt_u⟩ := hnot
  obtain ⟨t₀, ht₀, hmax, hdw0⟩ := exists_Ico_isMaxOn_deriv_eq_zero hp.pos
    ((u.continuous_val hp.nonneg).continuousOn.sub hβ_cont)
    (fun t ht ↦ (u.hasDerivWithinAt_val hp.pos ht).sub (hβ_deriv t ht))
    (by simp only [Pi.sub_apply, hβ_per, u.val_zero_eq_val_T hp.nonneg])
    (by simp only [u.derivVal_zero_eq_derivVal_T hp.nonneg]; linarith)
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self ht₀
  have hdu_eq : u.derivVal hp.nonneg t₀ = β' t₀ := sub_eq_zero.mp hdw0
  have hβ_lt_u : β t₀ < u.val hp.nonneg t₀ := by
    have := hmax t₁ ht₁; dsimp only [Pi.sub_apply] at this; linarith
  have hd_ge : ℓ t₀ (u.val hp.nonneg t₀) (u.derivVal hp.nonneg t₀) ≤ dϕβ t₀ :=
    le_deriv_of_isMaxOn_Icc ht₀
      ((u.continuous_val hp.nonneg).continuousOn.sub hβ_cont)
      (fun t ht ↦ (u.hasDerivWithinAt_val hp.pos ht).sub (hβ_deriv t ht))
      hmax (by rw [hdu_eq]) (hderiv_u t₀ ht₀_Icc) (hdϕβ_deriv t₀ ht₀_Icc)
      fun s hs hphi_lt ↦ sub_pos.mpr
        ((ODE.strictMono_phiPower (hp.one_lt ⟨ht₀.1.trans hs.1.le, hs.2.le⟩)).lt_iff_lt.mp hphi_lt)
  have hγ_eq : truncClamp hp.nonneg α β t₀ (u.val hp.nonneg t₀) = β t₀ :=
    truncClamp_eq_right_of_gt hp.nonneg α β ht₀_Icc (hαβ t₀ ht₀_Icc) hβ_lt_u
  have hℓ_val : ℓ t₀ (u.val hp.nonneg t₀) (u.derivVal hp.nonneg t₀) =
      h t₀ - g (β t₀) - f (β t₀) * β' t₀ + (u.val hp.nonneg t₀ - β t₀) := by
    rw [hℓ_eq]; dsimp only [modifiedRhs]; rw [hγ_eq, hdu_eq]; ring
  linarith [hβ_ineq t₀ ht₀_Icc]

private lemma exists_apriori_constants {T : ℝ} {p f g h α β : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Ioi 0)) (hh : ContinuousOn h (Set.Icc 0 T))
    (hα_pos : ∀ t ∈ Set.Icc 0 T, 0 < α t)
    (hα_cont : ContinuousOn α (Set.Icc 0 T)) (hβ_cont : ContinuousOn β (Set.Icc 0 T))
    (hαβ : ∀ t ∈ Set.Icc 0 T, α t ≤ β t) :
    ∃ M₁ c₃ M₂ : ℝ,
      0 < M₁ ∧
      (∀ t ∈ Set.Icc 0 T, β t < M₁) ∧
      (∀ t ∈ Set.Icc 0 T, -M₁ < α t) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < h t - g (β t) + M₁ - β t) ∧
      (∀ t ∈ Set.Icc 0 T, h t - g (α t) - M₁ - α t < 0) ∧
      0 < c₃ ∧
      (∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ {x : ℝ}, |x| ≤ M₁ → ∀ y : ℝ,
        |modifiedRhs hp.nonneg f g h α β t x y| ≤ c₃ * (1 + |y|)) ∧
      1 < M₂ ∧
      (2 * M₁ / T + 1) ^ (pMax T p - 1) + c₃ * (T + 2 * M₁) < M₂ ^ (pMin T p - 1) := by
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := nonempty_Icc.mpr hp.nonneg
  obtain ⟨t_αmin, ht_αmin, hα_min⟩ := isCompact_Icc.exists_isMinOn hne hα_cont
  obtain ⟨t_βmax, ht_βmax, hβ_max⟩ := isCompact_Icc.exists_isMaxOn hne hβ_cont
  set α_min : ℝ := α t_αmin
  set β_max : ℝ := β t_βmax
  have hα_min_pos : 0 < α_min := hα_pos t_αmin ht_αmin
  have hIcc_Ioi : Set.Icc α_min β_max ⊆ Set.Ioi 0 := fun _ hy ↦ hα_min_pos.trans_le hy.1
  have hIcc_Ici : Set.Icc α_min β_max ⊆ Set.Ici 0 := fun _ hy ↦ (hα_min_pos.trans_le hy.1).le
  obtain ⟨Cg_raw, hCg_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mono hIcc_Ioi)
  obtain ⟨Cf_raw, hCf_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.mono hIcc_Ici)
  set Cg : ℝ := max Cg_raw 0
  set Cf : ℝ := max Cf_raw 0
  have hCg_nonneg : 0 ≤ Cg := le_max_right _ _
  have hCf_nonneg : 0 ≤ Cf := le_max_right _ _
  have hg_bound : ∀ y ∈ Set.Icc α_min β_max, |g y| ≤ Cg := fun y hy ↦
    (Real.norm_eq_abs _ ▸ hCg_raw y hy).trans (le_max_left _ _)
  have hf_bound : ∀ y ∈ Set.Icc α_min β_max, |f y| ≤ Cf := fun y hy ↦
    (Real.norm_eq_abs _ ▸ hCf_raw y hy).trans (le_max_left _ _)
  set M₁ : ℝ := supNormIcc T β + supNormIcc T h + Cg + 1
  have hM₁_gt_supβ : supNormIcc T β < M₁ := by
    have := supNormIcc_nonneg T h; dsimp [M₁]; linarith
  have hM₁_pos : 0 < M₁ := (supNormIcc_nonneg T β).trans_lt hM₁_gt_supβ
  have hβ_lt_M₁ : ∀ t ∈ Set.Icc 0 T, β t < M₁ := fun t ht ↦
    ((le_abs_self (β t)).trans (abs_le_supNormIcc hβ_cont ht)).trans_lt hM₁_gt_supβ
  have hnegM₁_lt_α : ∀ t ∈ Set.Icc 0 T, -M₁ < α t := fun t ht ↦ by
    have h1 : α t ≤ supNormIcc T β :=
      (hαβ t ht).trans ((le_abs_self (β t)).trans (abs_le_supNormIcc hβ_cont ht))
    linarith [hα_pos t ht, hM₁_gt_supβ]
  have hM₁_rhs_pos : ∀ t ∈ Set.Icc 0 T, 0 < h t - g (β t) + M₁ - β t := fun t ht ↦ by
    have hh_bnd := abs_le.mp (abs_le_supNormIcc hh ht)
    have hg_bnd := abs_le.mp (hg_bound (β t) ⟨(hα_min ht).trans (hαβ t ht), hβ_max ht⟩)
    have hβ_bnd := (le_abs_self (β t)).trans (abs_le_supNormIcc hβ_cont ht)
    dsimp [M₁]; linarith
  have hM₁_rhs_neg : ∀ t ∈ Set.Icc 0 T, h t - g (α t) - M₁ - α t < 0 := fun t ht ↦ by
    have hh_bnd := abs_le.mp (abs_le_supNormIcc hh ht)
    have hg_bnd := abs_le.mp (hg_bound (α t) ⟨hα_min ht, (hαβ t ht).trans (hβ_max ht)⟩)
    have hα_pos_t := hα_pos t ht
    have hsupβ := supNormIcc_nonneg T β
    dsimp [M₁]; linarith
  set c₃ : ℝ := supNormIcc T h + Cg + Cf + 2 * M₁ + 1
  have hc₃_pos : 0 < c₃ := by
    have := supNormIcc_nonneg T h; dsimp [c₃]; linarith
  have hnagumo : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ {x : ℝ}, |x| ≤ M₁ → ∀ y : ℝ,
      |modifiedRhs hp.nonneg f g h α β t x y| ≤ c₃ * (1 + |y|) := by
    intro t ht x hx y
    have hmem := truncClamp_mem_Icc hp.nonneg α β ht (hαβ t ht) x
    have hγ_mem : truncClamp hp.nonneg α β t x ∈ Set.Icc α_min β_max :=
      ⟨(hα_min ht).trans hmem.1, hmem.2.trans (hβ_max ht)⟩
    have hγ_abs : |truncClamp hp.nonneg α β t x| ≤ M₁ := by
      have h2 : β_max ≤ supNormIcc T β :=
        (le_abs_self β_max).trans (abs_le_supNormIcc hβ_cont ht_βmax)
      exact abs_le.mpr ⟨by linarith [hγ_mem.1], by linarith [hγ_mem.2]⟩
    have hh_bnd := abs_le_supNormIcc hh ht
    have hg_bnd := hg_bound (truncClamp hp.nonneg α β t x) hγ_mem
    have hf_bnd := hf_bound (truncClamp hp.nonneg α β t x) hγ_mem
    set γx := truncClamp hp.nonneg α β t x
    have hfy : |f γx| * |y| ≤ Cf * |y| := mul_le_mul_of_nonneg_right hf_bnd (abs_nonneg y)
    have h1 : |modifiedRhs hp.nonneg f g h α β t x y| ≤
        |h t| + |g γx| + |f γx| * |y| + |x| + |γx| := by
      change |h t - g γx - f γx * y + x - γx| ≤ _
      have s1 : |h t - g γx - f γx * y + x - γx| ≤ |h t - g γx - f γx * y + x| + |γx| :=
        abs_sub _ _
      have s2 : |h t - g γx - f γx * y + x| ≤ |h t - g γx - f γx * y| + |x| := abs_add_le _ _
      have s3 : |h t - g γx - f γx * y| ≤ |h t - g γx| + |f γx * y| := abs_sub _ _
      have s4 : |h t - g γx| ≤ |h t| + |g γx| := abs_sub _ _
      rw [abs_mul] at s3
      linarith
    have h2 : supNormIcc T h + Cg + Cf * |y| + M₁ + M₁ ≤ c₃ * (1 + |y|) := by
      have hy0 := abs_nonneg y
      have hsuph := supNormIcc_nonneg T h
      dsimp [c₃]; nlinarith
    linarith
  set A : ℝ := (2 * M₁ / T + 1) ^ (pMax T p - 1)
  set R_pow : ℝ := max 1 (A + c₃ * (T + 2 * M₁) + 1)
  have hR_pow_ge1 : 1 ≤ R_pow := le_max_left _ _
  set M₂ : ℝ := R_pow ^ (pMin T p - 1)⁻¹ + 1
  have hM₂_gt1 : 1 < M₂ := by
    have : 0 < R_pow ^ (pMin T p - 1)⁻¹ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR_pow_ge1) _
    dsimp [M₂]; linarith
  have hM₂_large : A + c₃ * (T + 2 * M₁) < M₂ ^ (pMin T p - 1) := by
    have hp1 : 0 < pMin T p - 1 := sub_pos.mpr (one_lt_pMin hp)
    have hlt1 : R_pow ^ (pMin T p - 1)⁻¹ < M₂ := by dsimp [M₂]; linarith
    have hlt2 : R_pow < M₂ ^ (pMin T p - 1) := by
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (zero_lt_one.trans_le hR_pow_ge1).le _)
        hlt1 hp1
      rwa [← Real.rpow_mul (zero_lt_one.trans_le hR_pow_ge1).le,
        inv_mul_cancel₀ hp1.ne', Real.rpow_one] at hpow
    have hlt3 : A + c₃ * (T + 2 * M₁) < R_pow :=
      (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
    linarith
  exact ⟨M₁, c₃, M₂, hM₁_pos, hβ_lt_M₁, hnegM₁_lt_α, hM₁_rhs_pos, hM₁_rhs_neg,
    hc₃_pos, hnagumo, hM₂_gt1, hM₂_large⟩

end AprioriAndComparison

/-! ### 5. Existence Between Ordered Lower and Upper Solutions -/

section LowerUpperTheorem

/-- Lower and upper solution comparison theorem for the periodic $p(t)$-Liénard problem: if
$(\phi_{p(t)}(u'))' + f(u)u' + g(u) = h(t)$ admits a lower solution $\alpha$ and an upper
solution $\beta$ satisfying $\alpha(t) \le \beta(t)$ for all $t \in [0, T]$, then it admits a
positive classical $T$-periodic solution $u$ such that $\alpha(t) \le u(t) \le \beta(t)$ for all
$t \in [0, T]$. -/
theorem existence_between_lower_and_upper {T : ℝ} {p f g h : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Ioi 0)) (hh : ContinuousOn h (Set.Icc 0 T))
    {α β : ℝ → ℝ} (hα : IsLowerSol T p f g h α) (hβ : IsUpperSol T p f g h β)
    (hαβ : ∀ t ∈ Set.Icc 0 T, α t ≤ β t) :
    ∃ u : ODE.PeriodicC1 T,
      IsLienardSol T p f g h u ∧
      ∀ t ∈ Set.Icc 0 T, α t ≤ u.val hp.nonneg t ∧ u.val hp.nonneg t ≤ β t := by
  rcases hα with ⟨_, hα_pos, α', dϕα, hα_cont, _, _, hα_deriv, hdϕα_deriv, hα_per, hα'_per, hα_ineq⟩
  rcases hβ with ⟨_, hβ_pos, β', dϕβ, hβ_cont, _, _, hβ_deriv, hdϕβ_deriv, hβ_per, hβ'_per, hβ_ineq⟩
  obtain ⟨ℓ, hℓ_eq⟩ : ∃ ℓ : ℝ → ℝ → ℝ → ℝ,
      ∀ t x y, ℓ t x y = modifiedRhs hp.nonneg f g h α β t x y := ⟨_, fun _ _ _ ↦ rfl⟩
  have hℓ_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ℓ q.1 q.2.1 q.2.2) (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuousOn_modifiedRhs hp.pos hf hg hh hα_pos hα_cont hβ_cont hαβ).congr
      fun q _ ↦ hℓ_eq q.1 q.2.1 q.2.2
  have hℓ_car : ODE.IsCaratheodoryOn T ℓ := ODE.isCaratheodoryOn_of_continuousOn hℓ_cont
  obtain ⟨M₁, c₃, M₂, hM₁_pos, hβ_lt_M₁, hnegM₁_lt_α, hM₁_rhs_pos, hM₁_rhs_neg,
    hc₃_pos, hnagumo_raw, hM₂_gt1, hM₂_large⟩ :=
    exists_apriori_constants hp hf hg hh hα_pos hα_cont hβ_cont hαβ
  have hnagumo : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ {x : ℝ}, |x| ≤ M₁ → ∀ y : ℝ,
      |ℓ t x y| ≤ c₃ * (1 + |y|) := fun {_} ht {_} hx y ↦ by
    rw [hℓ_eq]; exact hnagumo_raw ht hx y
  have hM₀_pos : 0 < M₁ + M₂ := by linarith
  have hH₁ : ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      ∀ u ∈ frontier (Metric.ball (0 : ODE.PeriodicC1 T) (M₁ + M₂)),
        ¬ IsCaratheodoryBvpSol T p (fun t x y ↦ lam * ℓ t x y) u := by
    intro lam hlam u hu_fr hsol
    have hu_a := stepA_val_bound hp hℓ_eq hℓ_cont hαβ hβ_lt_M₁ hnegM₁_lt_α hM₁_rhs_pos hM₁_rhs_neg
      ⟨hlam.1, hlam.2.le⟩ hsol
    have hu_b := stepB_derivVal_bound hp hℓ_cont hc₃_pos hnagumo hM₂_gt1 hM₂_large
      ⟨hlam.1, hlam.2.le⟩ hu_a hsol
    obtain ⟨t₁, ht₁, hsup1⟩ := exists_eq_supNormIcc hp.nonneg
      (u.continuous_val hp.nonneg).continuousOn
    obtain ⟨t₂, ht₂, hsup2⟩ := exists_eq_supNormIcc hp.nonneg
      (u.continuous_derivVal hp.nonneg).continuousOn
    have hnorm_lt : ‖u‖ < M₁ + M₂ := by
      rw [norm_periodicC1_eq_supNormIcc hp.nonneg u, ← hsup1, ← hsup2]
      linarith [hu_a t₁ ht₁, hu_b t₂ ht₂]
    have hu_not_ball : u ∉ Metric.ball (0 : ODE.PeriodicC1 T) (M₁ + M₂) := by
      have hnot := hu_fr.2
      rwa [Metric.isOpen_ball.interior_eq] at hnot
    exact hu_not_ball (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hnorm_lt))
  have hmean_neg : ODE.intervalMean T (fun t ↦ ℓ t (-(M₁ + M₂)) 0) < 0 := by
    refine ODE.intervalMean_lt_of_lt hp.pos ?_ fun t ht ↦ ?_
    · exact hℓ_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (-(M₁ + M₂), (0 : ℝ)))))
        fun _ hs ↦ ⟨hs, trivial⟩
    · have hγ_neg : truncClamp hp.nonneg α β t (-(M₁ + M₂)) = α t :=
        truncClamp_eq_left_of_lt hp.nonneg α β ht (hαβ t ht)
          ((by linarith : -(M₁ + M₂) < -M₁).trans (hnegM₁_lt_α t ht))
      rw [hℓ_eq]; dsimp only [modifiedRhs]
      rw [hγ_neg, mul_zero, sub_zero]
      linarith [hM₁_rhs_neg t ht]
  have hmean_pos : 0 < ODE.intervalMean T (fun t ↦ ℓ t (M₁ + M₂) 0) := by
    refine ODE.lt_intervalMean_of_lt hp.pos ?_ fun t ht ↦ ?_
    · exact hℓ_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (M₁ + M₂, (0 : ℝ)))))
        fun _ hs ↦ ⟨hs, trivial⟩
    · have hγ_pos : truncClamp hp.nonneg α β t (M₁ + M₂) = β t :=
        truncClamp_eq_right_of_gt hp.nonneg α β ht (hαβ t ht)
          ((hβ_lt_M₁ t ht).trans (by linarith : M₁ < M₁ + M₂))
      rw [hℓ_eq]; dsimp only [modifiedRhs]
      rw [hγ_pos, mul_zero, sub_zero]
      linarith [hM₁_rhs_pos t ht]
  obtain ⟨u, _, hsol⟩ := ODE.exists_periodicPLaplacianSol_ball_of_sign_change hp.pos
    hp.continuousOn hp.2.2.1 hp.periodic hℓ_car hM₀_pos hH₁
    (mul_neg_of_neg_of_pos hmean_neg hmean_pos)
  have hderiv_u : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (u.derivVal hp.nonneg s))
        (ℓ t (u.val hp.nonneg t) (u.derivVal hp.nonneg t)) (Set.Icc 0 T) t :=
    fun _ ht ↦ ODE.hasDerivWithinAt_phiPower_of_continuousOn hp.pos hℓ_cont hsol ht
  have hα_le_u :=
    stepD_lower_le_sol hp hℓ_eq hα_cont hα_deriv hdϕα_deriv hα_per hα'_per hα_ineq hαβ hderiv_u
  have hu_le_β :=
    stepD_sol_le_upper hp hℓ_eq hβ_cont hβ_deriv hdϕβ_deriv hβ_per hβ'_per hβ_ineq hαβ hderiv_u
  refine ⟨u, isLienardSol_of_caratheodoryBvpSol hp hℓ_cont hsol ?_ ?_,
    fun t ht ↦ ⟨hα_le_u t ht, hu_le_β t ht⟩⟩
  · exact fun t ht ↦ (hα_pos t ht).trans_le (hα_le_u t ht)
  · intro t ht
    have hγ_eq : truncClamp hp.nonneg α β t (u.val hp.nonneg t) = u.val hp.nonneg t :=
      truncClamp_eq_self_of_mem hp.nonneg α β ht ⟨hα_le_u t ht, hu_le_β t ht⟩
    rw [hℓ_eq]; dsimp only [modifiedRhs]
    rw [hγ_eq, lienardRhs_apply]
    ring

end LowerUpperTheorem

end Papers.arxiv_2506_04927
