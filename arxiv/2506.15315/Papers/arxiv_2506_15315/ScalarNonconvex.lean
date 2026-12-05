module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Scalar Proximal Operators of Nonconvex Penalties

Variation analysis of $F(z) = \frac{1}{2}(z - y)^2 + \lambda \psi_0(z)$ on $[0, +\infty)$,
inflection point $m(\lambda)$, local and global thresholds $\tau(\lambda)$ and $T(\lambda)$,
and positive local minimizer $\rho^+(y; \lambda)$. Concrete $\ell_q$ and log-sum examples are
formalized in `Papers.arxiv-2506.15315.ScalarExamples`.

## Main declarations

- `Papers.arxiv_2506_15315.IsNonconvexScalarPenalty` and
  `Papers.arxiv_2506_15315.derivZeroLim`
- `Papers.arxiv_2506_15315.scalarProxObj`, `Papers.arxiv_2506_15315.scalarProxDeriv`,
  `Papers.arxiv_2506_15315.inflectionPoint`,
  `Papers.arxiv_2506_15315.strictConcaveOn_scalarProxObj`,
  `Papers.arxiv_2506_15315.strictConvexOn_scalarProxObj`
- `Papers.arxiv_2506_15315.localThreshold`, `Papers.arxiv_2506_15315.posLocalMin`,
  `Papers.arxiv_2506_15315.continuousAt_inflectionPoint`,
  `Papers.arxiv_2506_15315.continuousOn_posLocalMin`,
  `Papers.arxiv_2506_15315.continuousOn_posLocalMin_lam`,
  `Papers.arxiv_2506_15315.isLocalMinOn_scalarProxObj_iff`,
  `Papers.arxiv_2506_15315.scalarProxObj_at_most_two_localMin`
- `Papers.arxiv_2506_15315.globalThreshold`,
  `Papers.arxiv_2506_15315.isMinOn_scalarProxObj_zero_of_lt_globalThreshold`,
  `Papers.arxiv_2506_15315.isMinOn_scalarProxObj_of_eq_globalThreshold`,
  `Papers.arxiv_2506_15315.isMinOn_scalarProxObj_posLocalMin_of_gt_globalThreshold`

## Source correspondence

Section IV-A and Appendix of arXiv:2506.15315v1. The concrete $\ell_q$ and log-sum
examples from Section IV-A live in `Papers/arxiv_2506_15315/ScalarExamples.lean`.

## Formalization Notes

- In `\label{prop:variation_scalar}` (ii), boundary cases $y = \tau(\lambda)$ ($m(\lambda)$ is a
  horizontal inflection point, so $0$ is the unique local minimizer), $y = \lambda \psi_0'(0) >
  \tau(\lambda)$ ($0$ is not a local minimizer), and $m(\lambda) = 0$ (e.g., log-sum with
  $\lambda \le \varepsilon^2$, where $\tau(\lambda) = \lambda / \varepsilon$ and $0 < \rho^+$ for
  $y > \tau(\lambda)$) are sharpened to $y \le \tau(\lambda)$,
  $\tau(\lambda) < y < \lambda \psi_0'(0)$, and $\lambda \psi_0'(0) \le y$ ($y > \tau(\lambda)$).
- In `\label{proof:min_local_scalar}` (iii), $-\frac{1}{2} y_+^2 + \lambda \psi_0'(y_+)$ is a typo
  for $-\frac{1}{2} y_+^2 + \lambda \psi_0(y_+)$.
-/

@[expose] public section

namespace Papers.arxiv_2506_15315

open Filter Set
open scoped Topology

/-- Hypothesis on a scalar nonconvex penalty kernel $\psi_0 : \mathbb{R} \to \mathbb{R}$
on $[0, +\infty)$. -/
structure IsNonconvexScalarPenalty (ψ₀ : ℝ → ℝ) : Prop where
  /-- Continuity of $\psi_0$ on $[0, +\infty)$. -/
  continuousOn : ContinuousOn ψ₀ (Set.Ici 0)
  /-- Monotonicity of $\psi_0$ on $[0, +\infty)$. -/
  monotoneOn : MonotoneOn ψ₀ (Set.Ici 0)
  /-- Concavity of $\psi_0$ on $[0, +\infty)$. -/
  concaveOn : ConcaveOn ℝ (Set.Ici 0) ψ₀
  /-- Normalization $\psi_0(0) = 0$. -/
  map_zero : ψ₀ 0 = 0
  /-- Continuous differentiability of $\psi_0$ on $(0, +\infty)$. -/
  contDiffOn_Ioi : ContDiffOn ℝ 1 ψ₀ (Set.Ioi 0)
  /-- Existence of a nonnegative right-hand limit of $\psi_0'$ at $0$ in $\overline{\mathbb{R}}$. -/
  exists_deriv_limit_zero : ∃ L : EReal, 0 ≤ L ∧
    Filter.Tendsto (fun z ↦ ((deriv ψ₀ z : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)
  /-- Twice differentiability on $(0, +\infty) \setminus Z$ for a finite set $Z$, with strictly
  increasing second derivative tending to $0$ at $+\infty$. -/
  exists_secondDeriv : ∃ Z : Set ℝ, Z.Finite ∧
    (∀ z ∈ Set.Ioi 0 \ Z, DifferentiableAt ℝ (deriv ψ₀) z) ∧
    StrictMonoOn (deriv (deriv ψ₀)) (Set.Ioi 0 \ Z) ∧
    Filter.Tendsto (deriv (deriv ψ₀)) (Filter.atTop ⊓ Filter.principal (Set.Ioi 0 \ Z)) (nhds 0)

/-- Canonical right-hand limit $\psi_0'(0^+) \in \overline{\mathbb{R}}$ of `deriv ψ₀` as
$z \to 0^+$. -/
noncomputable def derivZeroLim (ψ₀ : ℝ → ℝ) : EReal :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun z ↦ ((deriv ψ₀ z : ℝ) : EReal))

private lemma strictMonoOn_Icc_finite_aux {f : ℝ → ℝ} {Z : Set ℝ} (hZ : Z.Finite) :
    ∀ n : ℕ, ∀ a b : ℝ, ∀ hfin : (Z ∩ Ioo a b).Finite, hfin.toFinset.card ≤ n →
      ContinuousOn f (Icc a b) → (∀ z ∈ Ioo a b \ Z, 0 < deriv f z) → StrictMonoOn f (Icc a b)
  | 0, a, b, hfin, hcard, hf_cont, hf_pos => by
    classical
    have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hf_cont ?_; rw [interior_Icc]
    exact fun z hz ↦ hf_pos z
      ⟨hz, fun hzZ ↦ Finset.notMem_empty z (h0 ▸ hfin.mem_toFinset.mpr ⟨hzZ, hz⟩)⟩
  | n + 1, a, b, hfin, hcard, hf_cont, hf_pos => by
    classical
    by_cases hne : hfin.toFinset.Nonempty
    · let c := hfin.toFinset.min' hne
      have hc : c ∈ Z ∩ Ioo a b := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
      have hleft : StrictMonoOn f (Icc a c) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc a c)
          (hf_cont.mono (Icc_subset_Icc_right hc.2.2.le)) ?_; rw [interior_Icc]
        exact fun z hz ↦ hf_pos z ⟨⟨hz.1, hz.2.trans hc.2.2⟩, fun hzZ ↦ not_lt_of_ge
          (Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨hzZ, hz.1, hz.2.trans hc.2.2⟩)) hz.2⟩
      have hr_fin : (Z ∩ Ioo c b).Finite := hZ.subset inter_subset_left
      have hr_ssub : hr_fin.toFinset ⊂ hfin.toFinset := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx ↦ let ⟨h1, h2, h3⟩ := hr_fin.mem_toFinset.mp hx
          hfin.mem_toFinset.mpr ⟨h1, hc.2.1.trans h2, h3⟩,
         fun heq ↦ lt_irrefl c (hr_fin.mem_toFinset.mp (heq ▸ hfin.mem_toFinset.mpr hc)).2.1⟩
      have hright := strictMonoOn_Icc_finite_aux hZ n c b hr_fin
        (Nat.lt_succ_iff.mp ((Finset.card_lt_card hr_ssub).trans_le hcard))
        (hf_cont.mono (Icc_subset_Icc_left hc.2.1.le))
        (fun z hz ↦ hf_pos z ⟨⟨hc.2.1.trans hz.1.1, hz.1.2⟩, hz.2⟩)
      intro x hx y hy hxy
      by_cases hyc : y ≤ c
      · exact hleft ⟨hx.1, hxy.le.trans hyc⟩ ⟨hx.1.trans hxy.le, hyc⟩ hxy
      · push Not at hyc
        by_cases hcx : c ≤ x
        · exact hright ⟨hcx, hxy.le.trans hy.2⟩ ⟨hcx.trans hxy.le, hy.2⟩ hxy
        · push Not at hcx
          exact (hleft ⟨hx.1, hcx.le⟩ ⟨hc.2.1.le, le_rfl⟩ hcx).trans
            (hright ⟨le_rfl, hc.2.2.le⟩ ⟨hyc.le, hy.2⟩ hyc)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact strictMonoOn_Icc_finite_aux hZ n a b hfin (by simp [hne]) hf_cont hf_pos

private lemma strictMonoOn_Icc_of_deriv_pos_finite {f : ℝ → ℝ} {a b : ℝ} {Z : Set ℝ}
    (hZ : Z.Finite) (hf_cont : ContinuousOn f (Icc a b))
    (hf_pos : ∀ z ∈ Ioo a b \ Z, 0 < deriv f z) : StrictMonoOn f (Icc a b) :=
  let hfin : (Z ∩ Ioo a b).Finite := hZ.subset inter_subset_left
  strictMonoOn_Icc_finite_aux hZ hfin.toFinset.card a b hfin le_rfl hf_cont hf_pos

private lemma strictAntiOn_Icc_of_deriv_neg_finite {f : ℝ → ℝ} {a b : ℝ} {Z : Set ℝ}
    (hZ : Z.Finite) (hf_cont : ContinuousOn f (Icc a b))
    (hf_neg : ∀ z ∈ Ioo a b \ Z, deriv f z < 0) : StrictAntiOn f (Icc a b) := by
  have hmono := strictMonoOn_Icc_of_deriv_pos_finite hZ hf_cont.neg fun z hz ↦ by
    rw [deriv.neg]
    linarith [hf_neg z hz]
  exact fun x hx y hy hxy ↦ neg_lt_neg_iff.mp (hmono hx hy hxy)

private lemma exists_Ioo_disjoint_finite {a b : ℝ} {Z : Set ℝ} (hab : a < b) (hZ : Z.Finite) :
    (∃ c ∈ Ioo a b, Disjoint Z (Ioo c b)) ∧ (∃ c ∈ Ioo a b, Disjoint Z (Ioo a c)) := by
  classical
  have hfin : (Z ∩ Ioo a b).Finite := hZ.subset inter_subset_left
  by_cases hne : hfin.toFinset.Nonempty
  · have hmax := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
    have hmin := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
    exact ⟨⟨_, hmax.2, disjoint_left.mpr fun x hxZ ⟨hmx, hxb⟩ ↦ not_lt_of_ge
        (Finset.le_max' _ _ (hfin.mem_toFinset.mpr ⟨hxZ, hmax.2.1.trans hmx, hxb⟩)) hmx⟩,
      ⟨_, hmin.2, disjoint_left.mpr fun x hxZ ⟨hax, hxm⟩ ↦ not_lt_of_ge
        (Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨hxZ, hax, hxm.trans hmin.2.2⟩)) hxm⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨⟨(a + b) / 2, ⟨by linarith, by linarith⟩, disjoint_left.mpr fun x hxZ ⟨_, hxb⟩ ↦
        Finset.notMem_empty x (hne ▸ hfin.mem_toFinset.mpr ⟨hxZ, by linarith, hxb⟩)⟩,
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, disjoint_left.mpr fun x hxZ ⟨hax, _⟩ ↦
        Finset.notMem_empty x (hne ▸ hfin.mem_toFinset.mpr ⟨hxZ, hax, by linarith⟩)⟩⟩

private lemma neBot_atTop_inf_Ioi_diff_finite {Z : Set ℝ} (hZ : Z.Finite) :
    (atTop ⊓ 𝓟 (Ioi (0 : ℝ) \ Z)).NeBot := by
  rw [Filter.inf_principal_neBot_iff]; intro s hs
  obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hs; obtain ⟨M, hM⟩ := hZ.bddAbove
  exact ⟨max (max R M) 0 + 1,
    hR _ ((le_max_left R M).trans ((le_max_left _ 0).trans (by linarith))),
    ⟨lt_of_le_of_lt (le_max_right _ 0) (by linarith), fun hxZ ↦ not_lt_of_ge (hM hxZ)
      (lt_of_le_of_lt ((le_max_right R M).trans (le_max_left _ 0)) (by linarith))⟩⟩

namespace IsNonconvexScalarPenalty

variable {ψ₀ : ℝ → ℝ}

/-- On $(0, +\infty)$, a nonconvex scalar penalty is differentiable at every point. -/
theorem differentiableAt_of_pos (hψ : IsNonconvexScalarPenalty ψ₀) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ ψ₀ z :=
  (hψ.contDiffOn_Ioi.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hz)

/-- On $(0, +\infty)$, a nonconvex scalar penalty has derivative `deriv ψ₀ z` at every point. -/
theorem hasDerivAt_of_pos (hψ : IsNonconvexScalarPenalty ψ₀) {z : ℝ} (hz : 0 < z) :
    HasDerivAt ψ₀ (deriv ψ₀ z) z := (hψ.differentiableAt_of_pos hz).hasDerivAt

/-- The derivative `deriv ψ₀` is continuous on $(0, +\infty)$. -/
theorem continuousOn_deriv_Ioi (hψ : IsNonconvexScalarPenalty ψ₀) :
    ContinuousOn (deriv ψ₀) (Ioi 0) :=
  hψ.contDiffOn_Ioi.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl

/-- The second derivative `deriv (deriv ψ₀)` is strictly increasing on the set of positive points
where `deriv ψ₀` is differentiable. -/
theorem secondDeriv_strictMonoOn_diff (hψ : IsNonconvexScalarPenalty ψ₀) :
    StrictMonoOn (deriv (deriv ψ₀)) {z : ℝ | 0 < z ∧ DifferentiableAt ℝ (deriv ψ₀) z} := by
  obtain ⟨Z, hZ_fin, hZ_diff, hZ_mono, _⟩ := hψ.exists_secondDeriv
  have hlt_r : ∀ z₀, 0 < z₀ → DifferentiableAt ℝ (deriv ψ₀) z₀ →
      ∀ v ∈ Ioi 0 \ Z, v < z₀ → deriv (deriv ψ₀) v < deriv (deriv ψ₀) z₀ := by
    intro z₀ _ hdiff₀ v hv hvz
    obtain ⟨a, ⟨hva, haz⟩, hdisj⟩ := (exists_Ioo_disjoint_finite hvz hZ_fin).1
    have ha' : (a + z₀) / 2 ∈ Ioo a z₀ := ⟨by linarith, by linarith⟩
    have ha'_mem : (a + z₀) / 2 ∈ Ioi 0 \ Z :=
      ⟨hv.1.trans (hva.trans ha'.1), fun h ↦ hdisj.ne_of_mem h ha' rfl⟩
    refine (hZ_mono hv ha'_mem (hva.trans ha'.1)).trans_le (ge_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.mp hdiff₀.hasDerivAt).mono_left (nhdsLT_le_nhdsNE z₀)) ?_)
    filter_upwards [Ioo_mem_nhdsLT ha'.2] with x hx
    have hIcc : Icc x z₀ ⊆ Ioi 0 :=
      fun u hu ↦ (hv.1.trans (hva.trans (ha'.1.trans hx.1))).trans_le hu.1
    have hsub : Ioo x z₀ ⊆ Ioi 0 \ Z := fun u hu ↦ ⟨hIcc (Ioo_subset_Icc_self hu),
      fun huZ ↦ hdisj.ne_of_mem huZ ⟨ha'.1.trans (hx.1.trans hu.1), hu.2⟩ rfl⟩
    obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope (deriv ψ₀) hx.2
      (hψ.continuousOn_deriv_Ioi.mono hIcc) fun u hu ↦ (hZ_diff u (hsub hu)).differentiableWithinAt
    rw [slope_comm, slope_def_field, ← hceq]; exact (hZ_mono ha'_mem (hsub hc) (hx.1.trans hc.1)).le
  have hlt_l : ∀ z₀, 0 < z₀ → DifferentiableAt ℝ (deriv ψ₀) z₀ →
      ∀ v ∈ Ioi 0 \ Z, z₀ < v → deriv (deriv ψ₀) z₀ < deriv (deriv ψ₀) v := by
    intro z₀ hz₀ hdiff₀ v hv hzv
    obtain ⟨b, ⟨hzb, hbv⟩, hdisj⟩ := (exists_Ioo_disjoint_finite hzv hZ_fin).2
    have hb' : (z₀ + b) / 2 ∈ Ioo z₀ b := ⟨by linarith, by linarith⟩
    have hb'_mem : (z₀ + b) / 2 ∈ Ioi 0 \ Z :=
      ⟨hz₀.trans hb'.1, fun h ↦ hdisj.ne_of_mem h hb' rfl⟩
    refine (le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hdiff₀.hasDerivAt).mono_left
      (nhdsGT_le_nhdsNE z₀)) ?_).trans_lt (hZ_mono hb'_mem hv (hb'.2.trans hbv))
    filter_upwards [Ioo_mem_nhdsGT hb'.1] with x hx
    have hIcc : Icc z₀ x ⊆ Ioi 0 := fun u hu ↦ hz₀.trans_le hu.1
    have hsub : Ioo z₀ x ⊆ Ioi 0 \ Z := fun u hu ↦ ⟨hIcc (Ioo_subset_Icc_self hu),
      fun huZ ↦ hdisj.ne_of_mem huZ ⟨hu.1, hu.2.trans (hx.2.trans hb'.2)⟩ rfl⟩
    obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope (deriv ψ₀) hx.1
      (hψ.continuousOn_deriv_Ioi.mono hIcc) fun u hu ↦ (hZ_diff u (hsub hu)).differentiableWithinAt
    rw [slope_def_field, ← hceq]; exact (hZ_mono (hsub hc) hb'_mem (hc.2.trans hx.2)).le
  intro z₁ hz₁ z₂ hz₂ h12
  obtain ⟨w, hw⟩ := ((Ioo_infinite h12).sdiff hZ_fin).nonempty
  exact (hlt_l z₁ hz₁.1 hz₁.2 w ⟨hz₁.1.trans hw.1.1, hw.2⟩ hw.1.1).trans
    (hlt_r z₂ hz₂.1 hz₂.2 w ⟨hz₁.1.trans hw.1.1, hw.2⟩ hw.1.2)

/-- At every positive point where `deriv ψ₀` is differentiable, `deriv (deriv ψ₀) z < 0`. -/
theorem secondDeriv_neg_of_diff (hψ : IsNonconvexScalarPenalty ψ₀) {z : ℝ} (hz : 0 < z)
    (hdiff : DifferentiableAt ℝ (deriv ψ₀) z) : deriv (deriv ψ₀) z < 0 := by
  obtain ⟨Z, hZ_fin, hZ_diff, _, hZ_tendsto⟩ := hψ.exists_secondDeriv
  obtain ⟨M, hM⟩ := hZ_fin.bddAbove
  let w := max (max z M) 0 + 1
  have hzw : z < w := lt_of_le_of_lt ((le_max_left z M).trans (le_max_left _ 0)) (by linarith)
  have hw_pos : 0 < w := lt_of_le_of_lt (le_max_right _ 0) (by linarith)
  have hw_diff : DifferentiableAt ℝ (deriv ψ₀) w := hZ_diff w ⟨hw_pos, fun hwZ ↦ not_lt_of_ge
    (hM hwZ) (lt_of_le_of_lt ((le_max_right z M).trans (le_max_left _ 0)) (by linarith))⟩
  have : (atTop ⊓ 𝓟 (Ioi (0 : ℝ) \ Z)).NeBot := neBot_atTop_inf_Ioi_diff_finite hZ_fin
  refine (hψ.secondDeriv_strictMonoOn_diff ⟨hz, hdiff⟩ ⟨hw_pos, hw_diff⟩ hzw).trans_le
    (ge_of_tendsto hZ_tendsto (Filter.eventually_inf_principal.mpr ?_))
  filter_upwards [Filter.eventually_ge_atTop w] with u hu hu_mem
  exact hψ.secondDeriv_strictMonoOn_diff.monotoneOn ⟨hw_pos, hw_diff⟩
    ⟨hu_mem.1, hZ_diff u hu_mem⟩ hu

/-- The derivative `deriv ψ₀` is strictly decreasing on $(0, +\infty)$. -/
theorem deriv_strictAntiOn_Ioi (hψ : IsNonconvexScalarPenalty ψ₀) :
    StrictAntiOn (deriv ψ₀) (Ioi 0) := by
  obtain ⟨Z, hZ_fin, hZ_diff, _, _⟩ := hψ.exists_secondDeriv
  intro a ha b _ hab
  have hIcc : Icc a b ⊆ Ioi 0 := fun u hu ↦ ha.trans_le hu.1
  exact strictAntiOn_Icc_of_deriv_neg_finite hZ_fin (hψ.continuousOn_deriv_Ioi.mono hIcc)
    (fun u hu ↦ hψ.secondDeriv_neg_of_diff (hIcc (Ioo_subset_Icc_self hu.1))
      (hZ_diff u ⟨hIcc (Ioo_subset_Icc_self hu.1), hu.2⟩)) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- The derivative `deriv ψ₀` is strictly positive on $(0, +\infty)$. -/
theorem deriv_pos_of_pos (hψ : IsNonconvexScalarPenalty ψ₀) {z : ℝ} (hz : 0 < z) :
    0 < deriv ψ₀ z := by
  have hz1 : 0 < z + 1 := by linarith
  have htend := (hasDerivAt_iff_tendsto_slope.mp (hψ.hasDerivAt_of_pos hz1)).mono_left
    (nhdsGT_le_nhdsNE (z + 1))
  have hnonneg : 0 ≤ deriv ψ₀ (z + 1) := ge_of_tendsto htend <| by
    filter_upwards [self_mem_nhdsWithin] with x hx; rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hψ.monotoneOn hz1.le (hz1.trans hx).le hx.le))
      (sub_pos.mpr hx).le
  exact hnonneg.trans_lt
    (hψ.deriv_strictAntiOn_Ioi (mem_Ioi.mpr hz) (mem_Ioi.mpr hz1) (by linarith))

/-- A nonconvex scalar penalty is strictly increasing on $[0, +\infty)$. -/
theorem strictMonoOn_Ici (hψ : IsNonconvexScalarPenalty ψ₀) : StrictMonoOn ψ₀ (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hψ.continuousOn ?_
  rw [interior_Ici]; exact fun _ hz ↦ hψ.deriv_pos_of_pos hz

/-- A nonconvex scalar penalty is nonnegative on $[0, +\infty)$. -/
theorem nonneg_of_nonneg (hψ : IsNonconvexScalarPenalty ψ₀) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ ψ₀ z := by
  simpa only [hψ.map_zero] using hψ.monotoneOn self_mem_Ici hz hz

end IsNonconvexScalarPenalty

/-- If `deriv ψ₀` tends to `L` in $\overline{\mathbb{R}}$ as $z \to 0^+$, then
`derivZeroLim ψ₀ = L`. -/
theorem derivZeroLim_eq_of_tendsto {ψ₀ : ℝ → ℝ} {L : EReal}
    (hL : Tendsto (fun z ↦ ((deriv ψ₀ z : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L)) :
    derivZeroLim ψ₀ = L :=
  hL.limUnder_eq

/-- The right-hand limit `derivZeroLim ψ₀` is attained by `deriv ψ₀` as $z \to 0^+$. -/
theorem tendsto_derivZeroLim {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) :
    Tendsto (fun z ↦ ((deriv ψ₀ z : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (derivZeroLim ψ₀)) := by
  obtain ⟨L, _, hL⟩ := hψ.exists_deriv_limit_zero
  rwa [derivZeroLim_eq_of_tendsto hL]

/-- The right-hand derivative limit `derivZeroLim ψ₀` is nonnegative. -/
theorem derivZeroLim_nonneg {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) :
    0 ≤ derivZeroLim ψ₀ := by
  obtain ⟨L, hL0, hL⟩ := hψ.exists_deriv_limit_zero
  rwa [show derivZeroLim ψ₀ = L from hL.limUnder_eq]

private lemma derivZeroLim_ne_bot {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) :
    derivZeroLim ψ₀ ≠ ⊥ :=
  fun hbot ↦ not_le_of_gt EReal.bot_lt_zero (hbot ▸ derivZeroLim_nonneg hψ)

/-- For every $z > 0$, `deriv ψ₀ z` is strictly less than `derivZeroLim ψ₀`. -/
theorem lt_derivZeroLim_of_pos {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) {z : ℝ}
    (hz : 0 < z) : ((deriv ψ₀ z : ℝ) : EReal) < derivZeroLim ψ₀ := by
  have hz2 : 0 < z / 2 := by linarith
  refine (EReal.coe_lt_coe_iff.mpr
    (hψ.deriv_strictAntiOn_Ioi (mem_Ioi.mpr hz2) (mem_Ioi.mpr hz) (by linarith))).trans_le
    (ge_of_tendsto (tendsto_derivZeroLim hψ) ?_)
  filter_upwards [Ioo_mem_nhdsGT hz2] with x hx
  exact EReal.coe_le_coe_iff.mpr
    (hψ.deriv_strictAntiOn_Ioi (mem_Ioi.mpr hx.1) (mem_Ioi.mpr hz2) hx.2).le

/-- For every $z > 0$, `deriv ψ₀ z` is bounded above by `derivZeroLim ψ₀`. -/
theorem le_derivZeroLim_of_pos {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) {z : ℝ}
    (hz : 0 < z) : ((deriv ψ₀ z : ℝ) : EReal) ≤ derivZeroLim ψ₀ :=
  (lt_derivZeroLim_of_pos hψ hz).le

/-- The scalar proximal objective $F(z) = \frac{1}{2}(z - y)^2 + \lambda \psi_0(z)$. -/
noncomputable def scalarProxObj (ψ₀ : ℝ → ℝ) (lam y z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z - y) ^ 2 + lam * ψ₀ z

/-- Formula for `scalarProxObj`. -/
theorem scalarProxObj_eq (ψ₀ : ℝ → ℝ) (lam y z : ℝ) :
    scalarProxObj ψ₀ lam y z = (1 / 2 : ℝ) * (z - y) ^ 2 + lam * ψ₀ z := rfl

/-- The derivative of `scalarProxObj ψ₀ lam y` on $(0, +\infty)$:
$F'(z) = z - y + \lambda \psi_0'(z)$. -/
noncomputable def scalarProxDeriv (ψ₀ : ℝ → ℝ) (lam y z : ℝ) : ℝ := z - y + lam * deriv ψ₀ z

/-- Formula for `scalarProxDeriv`. -/
theorem scalarProxDeriv_eq (ψ₀ : ℝ → ℝ) (lam y z : ℝ) :
    scalarProxDeriv ψ₀ lam y z = z - y + lam * deriv ψ₀ z := rfl

/-- The concavity-convexity inflection point
$m(\lambda) = \inf \{ z > 0 \mid \psi_0''(z) \text{ exists and } \psi_0''(z) \ge -1/\lambda \}$
for $\lambda > 0$, and $0$ for $\lambda \le 0$. -/
noncomputable def inflectionPoint (ψ₀ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  if 0 < lam then
    sInf {z : ℝ | 0 < z ∧ DifferentiableAt ℝ (deriv ψ₀) z ∧ -(1 / lam) ≤ deriv (deriv ψ₀) z}
  else 0

/-- The derivative of `scalarProxObj ψ₀ lam y` at $z > 0$ equals `scalarProxDeriv ψ₀ lam y z`. -/
theorem hasDerivAt_scalarProxObj {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    (lam y : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (scalarProxObj ψ₀ lam y) (scalarProxDeriv ψ₀ lam y z) z := by
  have hsq : HasDerivAt (fun x : ℝ ↦ (x - y) ^ 2) (2 * (z - y) ^ 1 * 1) z :=
    HasDerivAt.pow ((hasDerivAt_id z).sub_const y) 2
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - y) ^ 2) (z - y) z := by
    simpa only [pow_one, mul_one,
      show (1 / 2 : ℝ) * (2 * (z - y)) = z - y by ring] using hsq.const_mul (1 / 2 : ℝ)
  exact h1.add ((hψ.hasDerivAt_of_pos hz).const_mul lam)

/-- `deriv (scalarProxObj ψ₀ lam y) z = scalarProxDeriv ψ₀ lam y z` for all $z > 0$. -/
theorem deriv_scalarProxObj_eq {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    (lam y : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (scalarProxObj ψ₀ lam y) z = scalarProxDeriv ψ₀ lam y z :=
  (hasDerivAt_scalarProxObj hψ lam y hz).deriv

/-- `scalarProxObj ψ₀ lam y` is continuous on $[0, +\infty)$. -/
theorem continuousOn_scalarProxObj {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) (lam y : ℝ) :
    ContinuousOn (scalarProxObj ψ₀ lam y) (Ici 0) :=
  ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn).add
    (continuousOn_const.mul hψ.continuousOn)

/-- `scalarProxDeriv ψ₀ lam y` is continuous on $(0, +\infty)$. -/
theorem continuousOn_scalarProxDeriv {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) (lam y : ℝ) :
    ContinuousOn (scalarProxDeriv ψ₀ lam y) (Ioi 0) :=
  ((continuous_id.sub continuous_const).continuousOn).add
    (continuousOn_const.mul hψ.continuousOn_deriv_Ioi)

/-- The convexity-threshold set $\{z > 0 \mid \psi_0''(z) \text{ exists and }
\psi_0''(z) \ge -1/\lambda\}$ is nonempty for $\lambda > 0$. -/
theorem inflectionSet_nonempty {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) :
    {z : ℝ | 0 < z ∧ DifferentiableAt ℝ (deriv ψ₀) z ∧
      -(1 / lam) ≤ deriv (deriv ψ₀) z}.Nonempty := by
  obtain ⟨Z, hZ_fin, hZ_diff, _, hZ_tendsto⟩ := hψ.exists_secondDeriv
  have : (atTop ⊓ 𝓟 (Ioi (0 : ℝ) \ Z)).NeBot := neBot_atTop_inf_Ioi_diff_finite hZ_fin
  have hneg : -(1 / lam) < 0 := by linarith [div_pos one_pos hlam]
  obtain ⟨z, hz_mem, hz_gt⟩ := ((Filter.eventually_inf_principal.mpr
    (Filter.Eventually.of_forall fun _ h ↦ h)).and
    (hZ_tendsto.eventually (Ioi_mem_nhds hneg))).exists
  exact ⟨z, hz_mem.1, hZ_diff z hz_mem, hz_gt.le⟩

/-- The convexity-threshold set defining `inflectionPoint` is bounded below by $0$. -/
theorem inflectionSet_bddBelow (ψ₀ : ℝ → ℝ) (lam : ℝ) :
    BddBelow {z : ℝ | 0 < z ∧ DifferentiableAt ℝ (deriv ψ₀) z ∧
      -(1 / lam) ≤ deriv (deriv ψ₀) z} := ⟨0, fun _ hz ↦ hz.1.le⟩

/-- For $\lambda > 0$, `inflectionPoint ψ₀ lam` equals the infimum of the convexity-threshold
set. -/
theorem inflectionPoint_eq_sInf {ψ₀ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam) :
    inflectionPoint ψ₀ lam =
      sInf {z : ℝ | 0 < z ∧ DifferentiableAt ℝ (deriv ψ₀) z ∧ -(1 / lam) ≤ deriv (deriv ψ₀) z} :=
  ite_eq_left hlam

/-- For $\lambda \le 0$, `inflectionPoint ψ₀ lam = 0`. -/
theorem inflectionPoint_of_nonpos {ψ₀ : ℝ → ℝ} {lam : ℝ} (hlam : lam ≤ 0) :
    inflectionPoint ψ₀ lam = 0 :=
  ite_eq_right (not_lt.mpr hlam)

@[simp]
theorem inflectionPoint_zero (ψ₀ : ℝ → ℝ) : inflectionPoint ψ₀ 0 = 0 :=
  inflectionPoint_of_nonpos le_rfl

/-- The inflection point $m(\lambda)$ is nonnegative. -/
theorem inflectionPoint_nonneg (ψ₀ : ℝ → ℝ) (lam : ℝ) : 0 ≤ inflectionPoint ψ₀ lam := by
  unfold inflectionPoint; split_ifs; exacts [Real.sInf_nonneg fun _ hz ↦ hz.1.le, le_rfl]

/-- The inflection point $m(\lambda)$ is monotone in $\lambda$ on $(0, +\infty)$. -/
theorem inflectionPoint_mono {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) :
    MonotoneOn (inflectionPoint ψ₀) (Ioi 0) := fun _ h1 _ h2 h12 ↦ by
  rw [inflectionPoint_eq_sInf h1, inflectionPoint_eq_sInf h2]
  exact csInf_le_csInf (inflectionSet_bddBelow _ _) (inflectionSet_nonempty hψ h2)
    fun _ ⟨hz0, hzd, _⟩ ↦ ⟨hz0, hzd, by linarith [one_div_le_one_div_of_le h1 h12]⟩

/-- On $(0, m(\lambda)]$, `scalarProxDeriv ψ₀ lam y` is strictly decreasing. -/
theorem scalarProxDeriv_strictAntiOn_Ioc {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    StrictAntiOn (scalarProxDeriv ψ₀ lam y) (Ioc 0 (inflectionPoint ψ₀ lam)) := by
  obtain ⟨Z, hZ_fin, hZ_diff, _, _⟩ := hψ.exists_secondDeriv
  intro a ha b hb hab
  have hIcc : Icc a b ⊆ Ioi 0 := fun u hu ↦ ha.1.trans_le hu.1
  refine strictAntiOn_Icc_of_deriv_neg_finite hZ_fin
    ((continuousOn_scalarProxDeriv hψ lam y).mono hIcc) (fun u hu ↦ ?_)
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hu_pos : 0 < u := hIcc (Ioo_subset_Icc_self hu.1)
  have hu_diff := hZ_diff u ⟨hu_pos, hu.2⟩
  have hd : HasDerivAt (scalarProxDeriv ψ₀ lam y) (1 + lam * deriv (deriv ψ₀) u) u :=
    ((hasDerivAt_id u).sub_const y).add (hu_diff.hasDerivAt.const_mul lam)
  rw [hd.deriv]
  have hlt : deriv (deriv ψ₀) u < -(1 / lam) := by
    by_contra hge; push Not at hge; have hu_lt : u < inflectionPoint ψ₀ lam := hu.1.2.trans_le hb.2
    linarith [inflectionPoint_eq_sInf (ψ₀ := ψ₀) hlam ▸
      csInf_le (inflectionSet_bddBelow ψ₀ lam) ⟨hu_pos, hu_diff, hge⟩]
  have hsimp : lam * (-(1 / lam)) = -1 := by field_simp
  linarith [mul_lt_mul_of_pos_left hlt hlam]

/-- On $[m(\lambda), +\infty) \cap (0, +\infty)$, `scalarProxDeriv ψ₀ lam y` is strictly
increasing. -/
theorem scalarProxDeriv_strictMonoOn_Ici {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    StrictMonoOn (scalarProxDeriv ψ₀ lam y) (Ici (inflectionPoint ψ₀ lam) ∩ Ioi 0) := by
  obtain ⟨Z, hZ_fin, hZ_diff, _, _⟩ := hψ.exists_secondDeriv
  intro a ha b _ hab
  have hIcc : Icc a b ⊆ Ioi 0 := fun u hu ↦ ha.2.trans_le hu.1
  refine strictMonoOn_Icc_of_deriv_pos_finite hZ_fin
    ((continuousOn_scalarProxDeriv hψ lam y).mono hIcc) (fun u hu ↦ ?_)
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hu_pos : 0 < u := hIcc (Ioo_subset_Icc_self hu.1)
  have hu_diff := hZ_diff u ⟨hu_pos, hu.2⟩
  have hd : HasDerivAt (scalarProxDeriv ψ₀ lam y) (1 + lam * deriv (deriv ψ₀) u) u :=
    ((hasDerivAt_id u).sub_const y).add (hu_diff.hasDerivAt.const_mul lam)
  rw [hd.deriv]
  have hmu : inflectionPoint ψ₀ lam < u := lt_of_le_of_lt ha.1 hu.1.1
  rw [inflectionPoint_eq_sInf hlam] at hmu
  obtain ⟨v, ⟨hv_pos, hv_diff, hv_ge⟩, hvu⟩ :=
    (csInf_lt_iff (inflectionSet_bddBelow ψ₀ lam) (inflectionSet_nonempty hψ hlam)).mp hmu
  have hlt := hv_ge.trans_lt
    (hψ.secondDeriv_strictMonoOn_diff ⟨hv_pos, hv_diff⟩ ⟨hu_pos, hu_diff⟩ hvu)
  have hsimp : lam * (-(1 / lam)) = -1 := by field_simp
  linarith [mul_lt_mul_of_pos_left hlt hlam]

/-- On $[0, m(\lambda)]$, `scalarProxObj ψ₀ lam y` is strictly concave. -/
theorem strictConcaveOn_scalarProxObj {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    StrictConcaveOn ℝ (Icc 0 (inflectionPoint ψ₀ lam)) (scalarProxObj ψ₀ lam y) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 (inflectionPoint ψ₀ lam))
    ((continuousOn_scalarProxObj hψ lam y).mono Icc_subset_Ici_self) ?_
  rw [interior_Icc]; intro a ha b hb hab
  rw [deriv_scalarProxObj_eq hψ lam y ha.1, deriv_scalarProxObj_eq hψ lam y hb.1]
  exact scalarProxDeriv_strictAntiOn_Ioc hψ hlam y ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ hab

/-- On $[m(\lambda), +\infty)$, `scalarProxObj ψ₀ lam y` is strictly convex. -/
theorem strictConvexOn_scalarProxObj {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    StrictConvexOn ℝ (Ici (inflectionPoint ψ₀ lam)) (scalarProxObj ψ₀ lam y) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici (inflectionPoint ψ₀ lam))
    ((continuousOn_scalarProxObj hψ lam y).mono
      (Ici_subset_Ici.mpr (inflectionPoint_nonneg ψ₀ lam))) ?_
  rw [interior_Ici]; intro a ha b hb hab
  have ha0 := (inflectionPoint_nonneg ψ₀ lam).trans_lt ha
  have hb0 := (inflectionPoint_nonneg ψ₀ lam).trans_lt hb
  rw [deriv_scalarProxObj_eq hψ lam y ha0, deriv_scalarProxObj_eq hψ lam y hb0]
  exact scalarProxDeriv_strictMonoOn_Ici hψ hlam y ⟨ha.le, ha0⟩ ⟨hb.le, hb0⟩ hab

/-- On $[m(\lambda), +\infty)$, `scalarProxObj ψ₀ lam y` is convex. -/
theorem convexOn_scalarProxObj {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    ConvexOn ℝ (Ici (inflectionPoint ψ₀ lam)) (scalarProxObj ψ₀ lam y) :=
  (strictConvexOn_scalarProxObj hψ hlam y).convexOn

/-- The local minimizer threshold $\tau(\lambda)$: equal to
$m(\lambda) + \lambda \psi_0'(m(\lambda))$ when $m(\lambda) > 0$, to $\lambda \psi_0'(0^+)$
when $m(\lambda) = 0$ and $\lambda > 0$, and to $0$ when $\lambda \le 0$. -/
noncomputable def localThreshold (ψ₀ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  if 0 < lam then
    if 0 < inflectionPoint ψ₀ lam then
      inflectionPoint ψ₀ lam + lam * deriv ψ₀ (inflectionPoint ψ₀ lam)
    else lam * (derivZeroLim ψ₀).toReal
  else 0

/-- When $0 < \lambda$ and $0 < m(\lambda)$,
$\tau(\lambda) = m(\lambda) + \lambda \psi_0'(m(\lambda))$. -/
theorem localThreshold_eq_of_pos {ψ₀ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hm : 0 < inflectionPoint ψ₀ lam) :
    localThreshold ψ₀ lam = inflectionPoint ψ₀ lam + lam * deriv ψ₀ (inflectionPoint ψ₀ lam) := by
  simp only [localThreshold, ite_eq_left hlam, ite_eq_left hm]

/-- When $0 < \lambda$ and $m(\lambda) = 0$, $\tau(\lambda) = \lambda \psi_0'(0^+)$. -/
theorem localThreshold_eq_of_inflectionPoint_eq_zero {ψ₀ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hm : inflectionPoint ψ₀ lam = 0) :
    localThreshold ψ₀ lam = lam * (derivZeroLim ψ₀).toReal := by
  simp only [localThreshold, ite_eq_left hlam, hm, lt_irrefl, ↓reduceIte]

/-- When $0 < \lambda$ and $m(\lambda) = 0$, $\psi_0'(0^+)$ is finite (`≠ ⊤`). -/
theorem derivZeroLim_ne_top_of_inflectionPoint_eq_zero {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : ℝ} (hlam : 0 < lam)
    (hm : inflectionPoint ψ₀ lam = 0) : derivZeroLim ψ₀ ≠ ⊤ := by
  have hle : derivZeroLim ψ₀ ≤ (((1 + lam * deriv ψ₀ 1) / lam : ℝ) : EReal) := by
    refine le_of_tendsto (tendsto_derivZeroLim hψ) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with z hz
    have h := scalarProxDeriv_strictMonoOn_Ici hψ hlam 0 ⟨hm ▸ hz.1.le, hz.1⟩
      ⟨hm ▸ zero_le_one, one_pos⟩ hz.2
    simp only [scalarProxDeriv, sub_zero] at h
    exact EReal.coe_le_coe_iff.mpr (by rw [le_div_iff₀ hlam, mul_comm]; linarith [hz.1])
  exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))

/-- When $0 < \lambda$ and $m(\lambda) = 0$, $\tau(\lambda)$ is the right-hand limit of
$z + \lambda \psi_0'(z)$ as $z \to 0^+$. -/
theorem tendsto_localThreshold_of_inflectionPoint_eq_zero {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : ℝ} (hlam : 0 < lam)
    (hm : inflectionPoint ψ₀ lam = 0) :
    Tendsto (fun z ↦ z + lam * deriv ψ₀ z) (𝓝[>] 0) (𝓝 (localThreshold ψ₀ lam)) := by
  have hne_top := derivZeroLim_ne_top_of_inflectionPoint_eq_zero hψ hlam hm
  have htend_d : Tendsto (deriv ψ₀) (𝓝[>] 0) (𝓝 (derivZeroLim ψ₀).toReal) := by
    rw [← EReal.tendsto_coe, EReal.coe_toReal hne_top (derivZeroLim_ne_bot hψ)]
    exact tendsto_derivZeroLim hψ
  have htend : Tendsto (fun z ↦ z + lam * deriv ψ₀ z) (𝓝[>] 0)
      (𝓝 (0 + lam * (derivZeroLim ψ₀).toReal)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).add (htend_d.const_mul lam)
  simpa only [zero_add, localThreshold, ite_eq_left hlam, hm, lt_irrefl, ↓reduceIte] using htend

/-- The local threshold $\tau(\lambda)$ is strictly positive for $\lambda > 0$. -/
theorem localThreshold_pos {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) {lam : ℝ}
    (hlam : 0 < lam) : 0 < localThreshold ψ₀ lam := by
  rcases (inflectionPoint_nonneg ψ₀ lam).eq_or_lt with hm0 | hm_pos
  · have hm : inflectionPoint ψ₀ lam = 0 := hm0.symm
    have hpos1 : (0 : EReal) < derivZeroLim ψ₀ :=
      (EReal.coe_pos.mpr (hψ.deriv_pos_of_pos one_pos)).trans (lt_derivZeroLim_of_pos hψ one_pos)
    rw [← EReal.coe_toReal (derivZeroLim_ne_top_of_inflectionPoint_eq_zero hψ hlam hm)
      (derivZeroLim_ne_bot hψ), EReal.coe_pos] at hpos1
    simp only [localThreshold, ite_eq_left hlam, hm, lt_irrefl, ↓reduceIte]
    exact mul_pos hlam hpos1
  · rw [localThreshold_eq_of_pos hlam hm_pos]
    exact add_pos hm_pos (mul_pos hlam (hψ.deriv_pos_of_pos hm_pos))

/-- When $0 < \lambda$ and $0 < m(\lambda)$, $\tau(\lambda) < \lambda \psi_0'(0^+)$ in
$\overline{\mathbb{R}}$. -/
theorem localThreshold_lt_mul_derivZeroLim_of_pos {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : ℝ} (hlam : 0 < lam)
    (hm : 0 < inflectionPoint ψ₀ lam) :
    ((localThreshold ψ₀ lam : ℝ) : EReal) < (lam : EReal) * derivZeroLim ψ₀ := by
  rcases eq_or_ne (derivZeroLim ψ₀) ⊤ with htop | hne_top
  · rw [htop, EReal.coe_mul_top_of_pos hlam]; exact EReal.coe_lt_top _
  · have hm2 : 0 < inflectionPoint ψ₀ lam / 2 := by linarith
    have htend_d : Tendsto (deriv ψ₀) (𝓝[>] 0) (𝓝 (derivZeroLim ψ₀).toReal) := by
      rw [← EReal.tendsto_coe, EReal.coe_toReal hne_top (derivZeroLim_ne_bot hψ)]
      exact tendsto_derivZeroLim hψ
    have htend : Tendsto (fun u ↦ u + lam * deriv ψ₀ u) (𝓝[>] 0)
        (𝓝 (0 + lam * (derivZeroLim ψ₀).toReal)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).add (htend_d.const_mul lam)
    have hle : inflectionPoint ψ₀ lam / 2 + lam * deriv ψ₀ (inflectionPoint ψ₀ lam / 2) ≤
        0 + lam * (derivZeroLim ψ₀).toReal := ge_of_tendsto htend <| by
      filter_upwards [Ioo_mem_nhdsGT hm2] with u hu
      have h := (scalarProxDeriv_strictAntiOn_Ioc hψ hlam 0
        ⟨hu.1, (hu.2.trans (by linarith)).le⟩ ⟨hm2, by linarith⟩ hu.2).le
      simpa only [scalarProxDeriv, sub_zero] using h
    have hlt := scalarProxDeriv_strictAntiOn_Ioc hψ hlam 0 ⟨hm2, by linarith⟩ ⟨hm, le_rfl⟩
      (by linarith)
    simp only [scalarProxDeriv, sub_zero] at hlt
    rw [← EReal.coe_toReal hne_top (derivZeroLim_ne_bot hψ), ← EReal.coe_mul, EReal.coe_lt_coe_iff,
      localThreshold_eq_of_pos hlam hm]
    linarith

/-- For every $\lambda > 0$, $\tau(\lambda) \le \lambda \psi_0'(0^+)$ in
$\overline{\mathbb{R}}$. -/
theorem localThreshold_le_mul_derivZeroLim {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) :
    ((localThreshold ψ₀ lam : ℝ) : EReal) ≤ (lam : EReal) * derivZeroLim ψ₀ := by
  rcases (inflectionPoint_nonneg ψ₀ lam).eq_or_lt with hm0 | hm_pos
  · have hm : inflectionPoint ψ₀ lam = 0 := hm0.symm
    simp only [localThreshold, ite_eq_left hlam, hm, lt_irrefl, ↓reduceIte, EReal.coe_mul,
      EReal.coe_toReal (derivZeroLim_ne_top_of_inflectionPoint_eq_zero hψ hlam hm)
        (derivZeroLim_ne_bot hψ), le_rfl]
  · exact (localThreshold_lt_mul_derivZeroLim_of_pos hψ hlam hm_pos).le

/-- As $z \to +\infty$, `scalarProxDeriv ψ₀ lam y z` tends to $+\infty$ when $\lambda > 0$. -/
theorem tendsto_scalarProxDeriv_atTop {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : Tendsto (scalarProxDeriv ψ₀ lam y) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_add tendsto_const_nhds :
    Tendsto (fun z : ℝ ↦ z + (-y)) atTop atTop)
  filter_upwards [Filter.eventually_gt_atTop 0] with z hz
  simp only [scalarProxDeriv, id_eq]; linarith [mul_pos hlam (hψ.deriv_pos_of_pos hz)]

/-- For $\lambda > 0$ and $z > m(\lambda)$, $\tau(\lambda) < z + \lambda \psi_0'(z)$. -/
theorem gt_localThreshold_of_gt_inflectionPoint {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam z : ℝ} (hlam : 0 < lam)
    (hz : inflectionPoint ψ₀ lam < z) : localThreshold ψ₀ lam < z + lam * deriv ψ₀ z := by
  have hm_nn := inflectionPoint_nonneg ψ₀ lam
  have hz_pos : 0 < z := hm_nn.trans_lt hz
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hm : inflectionPoint ψ₀ lam = 0 := hm0.symm
    have hmono : StrictMonoOn (fun x ↦ x + lam * deriv ψ₀ x) (Ioi 0) := fun a ha b hb hab ↦ by
      simpa only [scalarProxDeriv, sub_zero] using
        scalarProxDeriv_strictMonoOn_Ici hψ hlam 0 ⟨hm ▸ ha.le, ha⟩ ⟨hm ▸ hb.le, hb⟩ hab
    have hz2 : 0 < z / 2 := by linarith
    refine (le_of_tendsto
      (tendsto_localThreshold_of_inflectionPoint_eq_zero hψ hlam hm) ?_).trans_lt
      (hmono (mem_Ioi.mpr hz2) (mem_Ioi.mpr hz_pos) (by linarith))
    filter_upwards [Ioo_mem_nhdsGT hz2] with x hx
    exact (hmono (mem_Ioi.mpr hx.1) (mem_Ioi.mpr hz2) hx.2).le
  · rw [localThreshold_eq_of_pos hlam hm_pos]
    simpa only [scalarProxDeriv, sub_zero] using
      scalarProxDeriv_strictMonoOn_Ici hψ hlam 0 ⟨le_rfl, hm_pos⟩ ⟨hz.le, hz_pos⟩ hz

private lemma exists_posLocalMin {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : ℝ} (hlam : 0 < lam) (hy : localThreshold ψ₀ lam < y) :
    ∃ z > inflectionPoint ψ₀ lam, scalarProxDeriv ψ₀ lam y z = 0 := by
  let m := inflectionPoint ψ₀ lam
  have hm_nn : 0 ≤ m := inflectionPoint_nonneg ψ₀ lam
  obtain ⟨a, ha_gt_m, ha_neg⟩ : ∃ a > m, scalarProxDeriv ψ₀ lam y a < 0 := by
    rcases hm_nn.eq_or_lt with hm0 | hm_pos
    · have hm : m = 0 := hm0.symm
      have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z ∧ z + lam * deriv ψ₀ z < y :=
        Filter.Eventually.and self_mem_nhdsWithin
          ((tendsto_localThreshold_of_inflectionPoint_eq_zero hψ hlam hm).eventually
            (Iio_mem_nhds hy))
      obtain ⟨a, ha_pos, ha_lt⟩ := hev.exists
      exact ⟨a, hm ▸ ha_pos, by simp only [scalarProxDeriv]; linarith⟩
    · have hcont : ContinuousWithinAt (scalarProxDeriv ψ₀ lam y) (Ioi m) m :=
        ((continuousOn_scalarProxDeriv hψ lam y).continuousAt
          (Ioi_mem_nhds hm_pos)).continuousWithinAt
      have hm_val : scalarProxDeriv ψ₀ lam y m < 0 := by
        simp only [scalarProxDeriv]; linarith [localThreshold_eq_of_pos hlam hm_pos]
      have hev : ∀ᶠ z in 𝓝[>] m, m < z ∧ scalarProxDeriv ψ₀ lam y z < 0 :=
        Filter.Eventually.and self_mem_nhdsWithin (hcont.eventually (Iio_mem_nhds hm_val))
      exact hev.exists
  have ha_pos : 0 < a := hm_nn.trans_lt ha_gt_m
  obtain ⟨b, hb_gt_a, hb_pos_val⟩ := ((Filter.eventually_gt_atTop a).and
    ((tendsto_scalarProxDeriv_atTop hψ hlam y).eventually_gt_atTop 0)).exists
  obtain ⟨z, hz_ab, hz_eq⟩ := intermediate_value_Icc hb_gt_a.le
    ((continuousOn_scalarProxDeriv hψ lam y).mono fun u hu ↦ ha_pos.trans_le hu.1)
    ⟨ha_neg.le, hb_pos_val.le⟩
  exact ⟨z, ha_gt_m.trans_le hz_ab.1, hz_eq⟩

/-- The positive local minimizer branch $\rho^+(y; \lambda)$: for $\lambda > 0$ and
$y > \tau(\lambda)$, the unique point $z > m(\lambda)$ with $F'(z) = 0$; for
$y = \tau(\lambda)$, $m(\lambda)$; and $0$ otherwise. -/
noncomputable def posLocalMin (ψ₀ : ℝ → ℝ) (lam y : ℝ) : ℝ :=
  if 0 < lam then
    if localThreshold ψ₀ lam < y then
      sInf {z : ℝ | inflectionPoint ψ₀ lam < z ∧ scalarProxDeriv ψ₀ lam y z = 0}
    else if y = localThreshold ψ₀ lam then inflectionPoint ψ₀ lam else 0
  else 0

private lemma posLocalMin_mem_of_gt {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : ℝ} (hlam : 0 < lam) (hy : localThreshold ψ₀ lam < y) :
    inflectionPoint ψ₀ lam < posLocalMin ψ₀ lam y ∧
      scalarProxDeriv ψ₀ lam y (posLocalMin ψ₀ lam y) = 0 := by
  obtain ⟨z₀, hz₀_gt, hz₀_eq⟩ := exists_posLocalMin hψ hlam hy
  have hz₀_pos : 0 < z₀ := (inflectionPoint_nonneg ψ₀ lam).trans_lt hz₀_gt
  have hsub : {z : ℝ | inflectionPoint ψ₀ lam < z ∧ scalarProxDeriv ψ₀ lam y z = 0} = {z₀} := by
    ext z; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hz_gt, hz_eq⟩ ↦ (scalarProxDeriv_strictMonoOn_Ici hψ hlam y).injOn
      ⟨hz_gt.le, (inflectionPoint_nonneg ψ₀ lam).trans_lt hz_gt⟩ ⟨hz₀_gt.le, hz₀_pos⟩
      (hz_eq.trans hz₀_eq.symm), fun h ↦ h ▸ ⟨hz₀_gt, hz₀_eq⟩⟩
  have heq : posLocalMin ψ₀ lam y = z₀ := by
    simp only [posLocalMin, ite_eq_left hlam, ite_eq_left hy, hsub, csInf_singleton]
  exact heq ▸ ⟨hz₀_gt, hz₀_eq⟩

/-- For $0 < \lambda$ and $y > \tau(\lambda)$, $m(\lambda) < \rho^+(y; \lambda)$. -/
theorem inflectionPoint_lt_posLocalMin {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : ℝ} (hlam : 0 < lam) (hy : localThreshold ψ₀ lam < y) :
    inflectionPoint ψ₀ lam < posLocalMin ψ₀ lam y := (posLocalMin_mem_of_gt hψ hlam hy).1

/-- For $0 < \lambda$ and $y > \tau(\lambda)$, $0 < \rho^+(y; \lambda)$. -/
theorem posLocalMin_pos {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : ℝ} (hlam : 0 < lam) (hy : localThreshold ψ₀ lam < y) : 0 < posLocalMin ψ₀ lam y :=
  (inflectionPoint_nonneg ψ₀ lam).trans_lt (inflectionPoint_lt_posLocalMin hψ hlam hy)

/-- At $y = \tau(\lambda)$ with $\lambda > 0$, $\rho^+(\tau(\lambda); \lambda) = m(\lambda)$. -/
theorem posLocalMin_at_localThreshold {ψ₀ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam) :
    posLocalMin ψ₀ lam (localThreshold ψ₀ lam) = inflectionPoint ψ₀ lam := by
  simp only [posLocalMin, ite_eq_left hlam, lt_irrefl, ↓reduceIte]

/-- For $0 < \lambda$ and $y \ge \tau(\lambda)$, $m(\lambda) \le \rho^+(y; \lambda)$. -/
theorem inflectionPoint_le_posLocalMin {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : ℝ} (hlam : 0 < lam) (hy : localThreshold ψ₀ lam ≤ y) :
    inflectionPoint ψ₀ lam ≤ posLocalMin ψ₀ lam y :=
  hy.eq_or_lt.elim (fun h ↦ h ▸ (posLocalMin_at_localThreshold hlam).ge)
    (fun h ↦ (inflectionPoint_lt_posLocalMin hψ hlam h).le)

/-- For $0 < \lambda$ and $y > \tau(\lambda)$,
`scalarProxDeriv ψ₀ lam y (posLocalMin ψ₀ lam y) = 0`. -/
theorem scalarProxDeriv_posLocalMin_eq_zero {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : ℝ} (hlam : 0 < lam) (hy : localThreshold ψ₀ lam < y) :
    scalarProxDeriv ψ₀ lam y (posLocalMin ψ₀ lam y) = 0 := (posLocalMin_mem_of_gt hψ hlam hy).2

/-- Uniqueness of the root of `scalarProxDeriv ψ₀ lam y` on
$[m(\lambda), +\infty) \cap (0, +\infty)$. -/
theorem eq_posLocalMin_of_scalarProxDeriv_eq_zero {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y z : ℝ} (hlam : 0 < lam) (hzm : inflectionPoint ψ₀ lam ≤ z) (hz0 : 0 < z)
    (hderiv : scalarProxDeriv ψ₀ lam y z = 0) : z = posLocalMin ψ₀ lam y := by
  have hy_eq : y = z + lam * deriv ψ₀ z := by simp only [scalarProxDeriv] at hderiv; linarith
  rcases hzm.eq_or_lt with rfl | hgt
  · rw [hy_eq, ← localThreshold_eq_of_pos hlam hz0, posLocalMin_at_localThreshold hlam]
  · have hy_gt := hy_eq ▸ gt_localThreshold_of_gt_inflectionPoint hψ hlam hgt
    exact (scalarProxDeriv_strictMonoOn_Ici hψ hlam y).injOn ⟨hgt.le, hz0⟩
      ⟨(inflectionPoint_lt_posLocalMin hψ hlam hy_gt).le, posLocalMin_pos hψ hlam hy_gt⟩
      (hderiv.trans (scalarProxDeriv_posLocalMin_eq_zero hψ hlam hy_gt).symm)

/-- `posLocalMin ψ₀ lam` is strictly increasing in $y$ on $[\tau(\lambda), +\infty)$. -/
theorem posLocalMin_strictMonoOn_y {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (posLocalMin ψ₀ lam) (Ici (localThreshold ψ₀ lam)) := by
  intro y₁ hy₁ y₂ _ hy12
  have hy₂_gt : localThreshold ψ₀ lam < y₂ := lt_of_le_of_lt hy₁ hy12
  rcases (mem_Ici.mp hy₁).eq_or_lt with h1_eq | h1_gt
  · exact h1_eq ▸ posLocalMin_at_localThreshold (ψ₀ := ψ₀) hlam ▸
      inflectionPoint_lt_posLocalMin hψ hlam hy₂_gt
  · by_contra hle; push Not at hle
    have hmono := (scalarProxDeriv_strictMonoOn_Ici hψ hlam y₂).monotoneOn
      ⟨(inflectionPoint_lt_posLocalMin hψ hlam hy₂_gt).le, posLocalMin_pos hψ hlam hy₂_gt⟩
      ⟨(inflectionPoint_lt_posLocalMin hψ hlam h1_gt).le, posLocalMin_pos hψ hlam h1_gt⟩ hle
    have heq1 := scalarProxDeriv_posLocalMin_eq_zero hψ hlam h1_gt
    have heq2 := scalarProxDeriv_posLocalMin_eq_zero hψ hlam hy₂_gt
    simp only [scalarProxDeriv] at hmono heq1 heq2; linarith

/-- `posLocalMin ψ₀ lam` is continuous in $y$ on $[\tau(\lambda), +\infty)$. -/
theorem continuousOn_posLocalMin_y {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (posLocalMin ψ₀ lam) (Ici (localThreshold ψ₀ lam)) := by
  intro y₀ hy₀; rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let b := posLocalMin ψ₀ lam y₀ + ε / 2
  have hb_def : b = posLocalMin ψ₀ lam y₀ + ε / 2 := rfl
  have hb_gt : posLocalMin ψ₀ lam y₀ < b := by linarith
  have hb_gt_m := (inflectionPoint_le_posLocalMin hψ hlam hy₀).trans_lt hb_gt
  have hb_pos := (inflectionPoint_nonneg ψ₀ lam).trans_lt hb_gt_m
  let yb := b + lam * deriv ψ₀ b
  have hyb_gt := gt_localThreshold_of_gt_inflectionPoint hψ hlam hb_gt_m
  have hb_eq : posLocalMin ψ₀ lam yb = b := (eq_posLocalMin_of_scalarProxDeriv_eq_zero hψ hlam
    hb_gt_m.le hb_pos (by simp only [scalarProxDeriv, yb]; ring)).symm
  have hy₀_lt_yb : y₀ < yb := by
    by_contra hge; push Not at hge
    linarith [(posLocalMin_strictMonoOn_y hψ hlam).monotoneOn hyb_gt.le hy₀ hge]
  rcases (mem_Ici.mp hy₀).eq_or_lt with hy₀_eq | hy₀_gt
  · refine ⟨yb - y₀, by linarith, fun y hy_mem hy_dist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hy_dist ⊢
    have hr_ge := (posLocalMin_strictMonoOn_y hψ hlam).monotoneOn hy₀ hy_mem (hy₀_eq ▸ hy_mem)
    have hr_lt : posLocalMin ψ₀ lam y < b :=
      hb_eq ▸ posLocalMin_strictMonoOn_y hψ hlam hy_mem hyb_gt.le (by linarith)
    exact ⟨by linarith, by linarith⟩
  · have hr₀_gt_m := inflectionPoint_lt_posLocalMin hψ hlam hy₀_gt
    let a := max ((inflectionPoint ψ₀ lam + posLocalMin ψ₀ lam y₀) / 2)
      (posLocalMin ψ₀ lam y₀ - ε / 2)
    have ha_ge_sub : posLocalMin ψ₀ lam y₀ - ε / 2 ≤ a := le_max_right _ _
    have ha_lt : a < posLocalMin ψ₀ lam y₀ := max_lt (by linarith) (by linarith)
    have ha_gt_m : inflectionPoint ψ₀ lam < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ha_pos := (inflectionPoint_nonneg ψ₀ lam).trans_lt ha_gt_m
    let ya := a + lam * deriv ψ₀ a
    have hya_gt := gt_localThreshold_of_gt_inflectionPoint hψ hlam ha_gt_m
    have ha_eq : posLocalMin ψ₀ lam ya = a := (eq_posLocalMin_of_scalarProxDeriv_eq_zero hψ hlam
      ha_gt_m.le ha_pos (by simp only [scalarProxDeriv, ya]; ring)).symm
    have hya_lt_y₀ : ya < y₀ := by
      by_contra hge; push Not at hge
      linarith [(posLocalMin_strictMonoOn_y hψ hlam).monotoneOn hy₀_gt.le hya_gt.le hge]
    refine ⟨min (y₀ - ya) (yb - y₀), lt_min (by linarith) (by linarith),
      fun y hy_mem hy_dist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hy_dist ⊢
    have ha_lt_ry : a < posLocalMin ψ₀ lam y := ha_eq ▸ posLocalMin_strictMonoOn_y hψ hlam
      hya_gt.le hy_mem (by linarith [min_le_left (y₀ - ya) (yb - y₀)])
    have hry_lt_b : posLocalMin ψ₀ lam y < b := hb_eq ▸ posLocalMin_strictMonoOn_y hψ hlam
      hy_mem hyb_gt.le (by linarith [min_le_right (y₀ - ya) (yb - y₀)])
    exact ⟨by linarith, by linarith⟩

/-- `posLocalMin` is non-increasing in $\lambda$ for $0 < \lambda_2 \le \lambda_1$ and
$y > \tau(\lambda_1)$. -/
theorem posLocalMin_anti_lam {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam₁ lam₂ y : ℝ} (hlam₂ : 0 < lam₂) (hlam : lam₂ ≤ lam₁)
    (hy₁ : localThreshold ψ₀ lam₁ < y) : posLocalMin ψ₀ lam₁ y ≤ posLocalMin ψ₀ lam₂ y := by
  have hlam₁ : 0 < lam₁ := hlam₂.trans_le hlam
  let r₁ := posLocalMin ψ₀ lam₁ y
  have hr₁_gt_m₂ := (inflectionPoint_mono hψ hlam₂ hlam₁ hlam).trans_lt
    (inflectionPoint_lt_posLocalMin hψ hlam₁ hy₁)
  have hr₁_pos := posLocalMin_pos hψ hlam₁ hy₁
  have hderiv₁ := scalarProxDeriv_posLocalMin_eq_zero hψ hlam₁ hy₁
  have hderiv₂_le : scalarProxDeriv ψ₀ lam₂ y r₁ ≤ 0 := by
    simp only [scalarProxDeriv] at hderiv₁ ⊢
    linarith [mul_le_mul_of_nonneg_right hlam (hψ.deriv_pos_of_pos hr₁_pos).le]
  have hy₂ : localThreshold ψ₀ lam₂ < y := by
    have htau₂ := gt_localThreshold_of_gt_inflectionPoint hψ hlam₂ hr₁_gt_m₂
    simp only [scalarProxDeriv] at hderiv₂_le; linarith
  by_contra hgt; push Not at hgt
  have hlt := scalarProxDeriv_strictMonoOn_Ici hψ hlam₂ y
    ⟨(inflectionPoint_lt_posLocalMin hψ hlam₂ hy₂).le, posLocalMin_pos hψ hlam₂ hy₂⟩
    ⟨hr₁_gt_m₂.le, hr₁_pos⟩ hgt
  linarith [scalarProxDeriv_posLocalMin_eq_zero hψ hlam₂ hy₂]

/-- The inflection point $m(\lambda)$ is continuous at every $\lambda > 0$. -/
theorem continuousAt_inflectionPoint {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) : ContinuousAt (inflectionPoint ψ₀) lam₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Z, hZ_fin, hZ_diff, _, _⟩ := hψ.exists_secondDeriv
  let m₀ := inflectionPoint ψ₀ lam₀
  have hm₀_nn : 0 ≤ m₀ := inflectionPoint_nonneg ψ₀ lam₀
  have hm₀_lt_add : m₀ < m₀ + ε / 2 := by linarith
  rw [show m₀ = inflectionPoint ψ₀ lam₀ from rfl, inflectionPoint_eq_sInf hlam₀] at hm₀_lt_add
  obtain ⟨v, ⟨hv_pos, hv_diff, hv_ge⟩, hv_lt⟩ :=
    (csInf_lt_iff (inflectionSet_bddBelow ψ₀ lam₀) (inflectionSet_nonempty hψ hlam₀)).mp
      hm₀_lt_add
  obtain ⟨w, hw_mem, hwZ⟩ := ((Ioo_infinite hv_lt).sdiff hZ_fin).nonempty
  have hw_pos : 0 < w := hv_pos.trans hw_mem.1
  have hw_diff : DifferentiableAt ℝ (deriv ψ₀) w := hZ_diff w ⟨hw_pos, hwZ⟩
  have hw_gt : -(1 / lam₀) < deriv (deriv ψ₀) w := hv_ge.trans_lt
    (hψ.secondDeriv_strictMonoOn_diff ⟨hv_pos, hv_diff⟩ ⟨hw_pos, hw_diff⟩ hw_mem.1)
  have hcont_inv : ContinuousAt (fun x : ℝ ↦ -(1 / x)) lam₀ :=
    (continuousAt_const.div continuousAt_id hlam₀.ne').neg
  have hev_upper : ∀ᶠ lam in 𝓝 lam₀, 0 < lam ∧ inflectionPoint ψ₀ lam < m₀ + ε / 2 := by
    filter_upwards [Ioi_mem_nhds hlam₀, hcont_inv.eventually (Iio_mem_nhds hw_gt)]
      with lam hlam hlt
    refine ⟨hlam, ?_⟩
    have hm_le_w : inflectionPoint ψ₀ lam ≤ w := by
      rw [inflectionPoint_eq_sInf hlam]
      exact csInf_le (inflectionSet_bddBelow ψ₀ lam) ⟨hw_pos, hw_diff, hlt.le⟩
    exact hm_le_w.trans_lt (by simpa only [← inflectionPoint_eq_sInf hlam₀] using hw_mem.2)
  have hev_lower : ∀ᶠ lam in 𝓝 lam₀, m₀ - ε / 2 < inflectionPoint ψ₀ lam := by
    rcases hm₀_nn.eq_or_lt with hm0 | hm0_pos
    · filter_upwards with lam
      linarith [inflectionPoint_nonneg ψ₀ lam]
    · let a := max (m₀ / 2) (m₀ - ε / 2)
      have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ha_lt_m₀ : a < m₀ := max_lt (by linarith) (by linarith)
      obtain ⟨u, hu_mem, huZ⟩ := ((Ioo_infinite ha_lt_m₀).sdiff hZ_fin).nonempty
      have hu_pos : 0 < u := ha_pos.trans hu_mem.1
      have hu_diff : DifferentiableAt ℝ (deriv ψ₀) u := hZ_diff u ⟨hu_pos, huZ⟩
      have hu_lt : deriv (deriv ψ₀) u < -(1 / lam₀) := by
        by_contra hge; push Not at hge
        have hm_le_u : m₀ ≤ u := by
          dsimp [m₀]; rw [inflectionPoint_eq_sInf hlam₀]
          exact csInf_le (inflectionSet_bddBelow ψ₀ lam₀) ⟨hu_pos, hu_diff, hge⟩
        linarith [hu_mem.2]
      filter_upwards [Ioi_mem_nhds hlam₀, hcont_inv.eventually (Ioi_mem_nhds hu_lt)]
        with lam hlam hgt
      have hu_le_m : u ≤ inflectionPoint ψ₀ lam := by
        rw [inflectionPoint_eq_sInf hlam]
        refine le_csInf (inflectionSet_nonempty hψ hlam) fun z ⟨hz_pos, hz_diff, hz_ge⟩ ↦ ?_
        by_contra hzu; push Not at hzu
        have hz_lt := hψ.secondDeriv_strictMonoOn_diff ⟨hz_pos, hz_diff⟩ ⟨hu_pos, hu_diff⟩ hzu
        linarith
      exact lt_of_lt_of_le ((le_max_right _ _).trans_lt hu_mem.1) hu_le_m
  filter_upwards [hev_upper, hev_lower] with lam ⟨_, hup⟩ hlo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- The positive local minimizer $\rho^+(y; \lambda)$ is jointly continuous in $(\lambda, y)$
on $\{ (\lambda, y) \mid \lambda > 0 \land \tau(\lambda) \le y \}$. -/
theorem continuousOn_posLocalMin {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) :
    ContinuousOn (fun q : ℝ × ℝ ↦ posLocalMin ψ₀ q.1 q.2)
      {q : ℝ × ℝ | 0 < q.1 ∧ localThreshold ψ₀ q.1 ≤ q.2} := by
  rintro ⟨lam₀, y₀⟩ ⟨hlam₀, hy₀⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let m₀ := inflectionPoint ψ₀ lam₀
  let r₀ := posLocalMin ψ₀ lam₀ y₀
  have hm₀_nn : 0 ≤ m₀ := inflectionPoint_nonneg ψ₀ lam₀
  have hm₀_le_r₀ : m₀ ≤ r₀ := inflectionPoint_le_posLocalMin hψ hlam₀ hy₀
  let b := r₀ + ε / 2
  have hb_gt_r₀ : r₀ < b := by dsimp [b]; linarith
  have hb_gt_m₀ : m₀ < b := hm₀_le_r₀.trans_lt hb_gt_r₀
  have hb_pos : 0 < b := hm₀_nn.trans_lt hb_gt_m₀
  have hderiv_b_pos : 0 < scalarProxDeriv ψ₀ lam₀ y₀ b := by
    rcases hy₀.eq_or_lt with hy₀_eq | hy₀_gt
    · rw [scalarProxDeriv_eq]
      have hgt := gt_localThreshold_of_gt_inflectionPoint hψ hlam₀ hb_gt_m₀
      linarith
    · rw [← scalarProxDeriv_posLocalMin_eq_zero hψ hlam₀ hy₀_gt]
      exact scalarProxDeriv_strictMonoOn_Ici hψ hlam₀ y₀
        ⟨(inflectionPoint_lt_posLocalMin hψ hlam₀ hy₀_gt).le, posLocalMin_pos hψ hlam₀ hy₀_gt⟩
        ⟨hb_gt_m₀.le, hb_pos⟩ hb_gt_r₀
  have hm_cont : Tendsto (fun q : ℝ × ℝ ↦ inflectionPoint ψ₀ q.1) (𝓝 (lam₀, y₀)) (𝓝 m₀) :=
    (continuousAt_inflectionPoint hψ hlam₀).comp continuousAt_fst
  have hdb_cont : Tendsto (fun q : ℝ × ℝ ↦ scalarProxDeriv ψ₀ q.1 q.2 b) (𝓝 (lam₀, y₀))
      (𝓝 (scalarProxDeriv ψ₀ lam₀ y₀ b)) :=
    ((continuous_const.sub continuous_snd).add (continuous_fst.mul continuous_const)).continuousAt
  have hev_upper : ∀ᶠ q : ℝ × ℝ in 𝓝 (lam₀, y₀),
      0 < q.1 → localThreshold ψ₀ q.1 ≤ q.2 → posLocalMin ψ₀ q.1 q.2 < b := by
    filter_upwards [hm_cont.eventually (Iio_mem_nhds hb_gt_m₀),
      hdb_cont.eventually (Ioi_mem_nhds hderiv_b_pos)] with q hm_lt hdb_pos hq1 hq2
    rcases hq2.eq_or_lt with htau_eq | htau_gt
    · rwa [← htau_eq, posLocalMin_at_localThreshold hq1]
    · by_contra hge; push Not at hge
      have hmono := (scalarProxDeriv_strictMonoOn_Ici hψ hq1 q.2).monotoneOn
        ⟨hm_lt.le, hb_pos⟩
        ⟨(inflectionPoint_lt_posLocalMin hψ hq1 htau_gt).le, posLocalMin_pos hψ hq1 htau_gt⟩ hge
      linarith [scalarProxDeriv_posLocalMin_eq_zero hψ hq1 htau_gt]
  have hev_lower : ∀ᶠ q : ℝ × ℝ in 𝓝 (lam₀, y₀),
      0 < q.1 → localThreshold ψ₀ q.1 ≤ q.2 → r₀ - ε / 2 < posLocalMin ψ₀ q.1 q.2 := by
    rcases hm₀_le_r₀.eq_or_lt with hm_eq_r | hm_lt_r
    · filter_upwards [hm_cont.eventually (Ioi_mem_nhds (show r₀ - ε / 2 < m₀ by linarith))]
        with q hm_gt hq1 hq2
      exact hm_gt.trans_le (inflectionPoint_le_posLocalMin hψ hq1 hq2)
    · let a := max ((m₀ + r₀) / 2) (r₀ - ε / 2)
      have ha_gt_m₀ : m₀ < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ha_lt_r₀ : a < r₀ := max_lt (by linarith) (by linarith)
      have ha_pos : 0 < a := hm₀_nn.trans_lt ha_gt_m₀
      have hda_neg : scalarProxDeriv ψ₀ lam₀ y₀ a < 0 := by
        have hy₀_gt : localThreshold ψ₀ lam₀ < y₀ := by
          by_contra hle; push Not at hle
          have hy₀_eq : y₀ = localThreshold ψ₀ lam₀ := le_antisymm hle hy₀
          have hr₀_eq : r₀ = m₀ := by dsimp [r₀]; rw [hy₀_eq, posLocalMin_at_localThreshold hlam₀]
          linarith
        rw [← scalarProxDeriv_posLocalMin_eq_zero hψ hlam₀ hy₀_gt]
        exact scalarProxDeriv_strictMonoOn_Ici hψ hlam₀ y₀ ⟨ha_gt_m₀.le, ha_pos⟩
          ⟨hm₀_le_r₀, hm₀_nn.trans_lt hm_lt_r⟩ ha_lt_r₀
      have hda_cont : Tendsto (fun q : ℝ × ℝ ↦ scalarProxDeriv ψ₀ q.1 q.2 a) (𝓝 (lam₀, y₀))
          (𝓝 (scalarProxDeriv ψ₀ lam₀ y₀ a)) :=
        ((continuous_const.sub continuous_snd).add
          (continuous_fst.mul continuous_const)).continuousAt
      filter_upwards [hm_cont.eventually (Iio_mem_nhds ha_gt_m₀),
        hda_cont.eventually (Iio_mem_nhds hda_neg)] with q hm_lt hda_lt hq1 _
      have htau_lt : localThreshold ψ₀ q.1 < q.2 := by
        have hgt := gt_localThreshold_of_gt_inflectionPoint hψ hq1 hm_lt
        rw [scalarProxDeriv_eq] at hda_lt; linarith
      have hr_gt_a : a < posLocalMin ψ₀ q.1 q.2 := by
        by_contra hle; push Not at hle
        have hmono := (scalarProxDeriv_strictMonoOn_Ici hψ hq1 q.2).monotoneOn
          ⟨(inflectionPoint_lt_posLocalMin hψ hq1 htau_lt).le, posLocalMin_pos hψ hq1 htau_lt⟩
          ⟨hm_lt.le, ha_pos⟩ hle
        linarith [scalarProxDeriv_posLocalMin_eq_zero hψ hq1 htau_lt]
      exact (le_max_right _ _).trans_lt hr_gt_a
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hev_upper, hev_lower] with q hup hlo hq_mem
  have hlo' := hlo hq_mem.1 hq_mem.2
  have hup' := hup hq_mem.1 hq_mem.2
  dsimp [r₀, b] at hlo' hup'
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- For fixed $y \in \mathbb{R}$, `fun lam ↦ posLocalMin ψ₀ lam y` is continuous on
$\{ \lambda > 0 \mid \tau(\lambda) \le y \}$. -/
theorem continuousOn_posLocalMin_lam {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) (y : ℝ) :
    ContinuousOn (fun lam ↦ posLocalMin ψ₀ lam y)
      {lam : ℝ | 0 < lam ∧ localThreshold ψ₀ lam ≤ y} :=
  (continuousOn_posLocalMin hψ).comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ h

private lemma not_isLocalMinOn_of_pos_le_inflectionPoint {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y z : ℝ} (hlam : 0 < lam)
    (hz : 0 < z) (hzm : z ≤ inflectionPoint ψ₀ lam) :
    ¬ IsLocalMinOn (scalarProxObj ψ₀ lam y) (Ici 0) z := by
  intro hmin
  have hloc := hmin.isLocalMin (Ici_mem_nhds hz)
  have hderiv0 := hloc.hasDerivAt_eq_zero (hasDerivAt_scalarProxObj hψ lam y hz)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hloc
  let x := max (z / 2) (z - δ / 2)
  have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx_lt_z : x < z := max_lt (by linarith) (by linarith)
  have hge := hδ (by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right (z / 2) (z - δ / 2)])
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (scalarProxObj ψ₀ lam y) hx_lt_z
    ((continuousOn_scalarProxObj hψ lam y).mono fun u hu ↦ (hx_pos.trans_le hu.1).le)
    fun u hu ↦ (hasDerivAt_scalarProxObj hψ lam y (hx_pos.trans hu.1)).differentiableAt
      |>.differentiableWithinAt
  have hc_pos : 0 < c := hx_pos.trans hc_mem.1
  rw [deriv_scalarProxObj_eq hψ lam y hc_pos] at hc_eq
  have hc_gt : 0 < scalarProxDeriv ψ₀ lam y c := hderiv0 ▸ scalarProxDeriv_strictAntiOn_Ioc hψ
    hlam y ⟨hc_pos, hc_mem.2.le.trans hzm⟩ ⟨hz, hzm⟩ hc_mem.2
  linarith [div_nonpos_of_nonpos_of_nonneg (show scalarProxObj ψ₀ lam y z -
    scalarProxObj ψ₀ lam y x ≤ 0 by linarith) (show 0 ≤ z - x by linarith)]

/-- If $y \le \tau(\lambda)$, `scalarProxObj ψ₀ lam y` is strictly increasing on $[0, +\infty)$. -/
theorem strictMonoOn_scalarProxObj_of_le_localThreshold {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : ℝ} (hlam : 0 < lam)
    (hy : y ≤ localThreshold ψ₀ lam) : StrictMonoOn (scalarProxObj ψ₀ lam y) (Ici 0) := by
  have hright_pos : ∀ z, inflectionPoint ψ₀ lam < z → 0 < scalarProxDeriv ψ₀ lam y z :=
    fun z hz ↦ by
      simp only [scalarProxDeriv]; linarith [gt_localThreshold_of_gt_inflectionPoint hψ hlam hz]
  rcases (inflectionPoint_nonneg ψ₀ lam).eq_or_lt with hm0 | hm_pos
  · refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_scalarProxObj hψ lam y) ?_
    rw [interior_Ici]
    exact fun z hz ↦ (deriv_scalarProxObj_eq hψ lam y hz).symm ▸ hright_pos z (hm0.symm ▸ hz)
  · have hleft : StrictMonoOn (scalarProxObj ψ₀ lam y) (Icc 0 (inflectionPoint ψ₀ lam)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (inflectionPoint ψ₀ lam))
        ((continuousOn_scalarProxObj hψ lam y).mono Icc_subset_Ici_self) ?_
      rw [interior_Icc]; intro z hz; rw [deriv_scalarProxObj_eq hψ lam y hz.1]
      have hgt := scalarProxDeriv_strictAntiOn_Ioc hψ hlam y ⟨hz.1, hz.2.le⟩ ⟨hm_pos, le_rfl⟩ hz.2
      simp only [scalarProxDeriv] at hgt ⊢; linarith [localThreshold_eq_of_pos hlam hm_pos]
    have hright : StrictMonoOn (scalarProxObj ψ₀ lam y) (Ici (inflectionPoint ψ₀ lam)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici (inflectionPoint ψ₀ lam))
        ((continuousOn_scalarProxObj hψ lam y).mono (Ici_subset_Ici.mpr hm_pos.le)) ?_
      rw [interior_Ici]
      exact fun z hz ↦ (deriv_scalarProxObj_eq hψ lam y (hm_pos.trans hz)).symm ▸ hright_pos z hz
    intro a ha b _ hab
    by_cases hbm : b ≤ inflectionPoint ψ₀ lam
    · exact hleft ⟨ha, hab.le.trans hbm⟩ ⟨ha.trans hab.le, hbm⟩ hab
    · push Not at hbm
      by_cases ham : inflectionPoint ψ₀ lam ≤ a
      · exact hright ham hbm.le hab
      · push Not at ham
        exact (hleft ⟨ha, ham.le⟩ ⟨hm_pos.le, le_rfl⟩ ham).trans (hright le_rfl hbm.le hbm)

/-- For $0 < \lambda$ and $y > \tau(\lambda)$, $\rho^+(y; \lambda)$ is the unique strict
minimizer of `scalarProxObj ψ₀ lam y` on $[m(\lambda), +\infty)$. -/
theorem isMinOn_Ici_inflectionPoint_posLocalMin {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : ℝ} (hlam : 0 < lam)
    (hy : localThreshold ψ₀ lam < y) :
    ∀ z ∈ Ici (inflectionPoint ψ₀ lam), z ≠ posLocalMin ψ₀ lam y →
      scalarProxObj ψ₀ lam y (posLocalMin ψ₀ lam y) < scalarProxObj ψ₀ lam y z := by
  let r := posLocalMin ψ₀ lam y
  have hr_gt_m := inflectionPoint_lt_posLocalMin hψ hlam hy
  have hr_pos := posLocalMin_pos hψ hlam hy
  have hr_eq := scalarProxDeriv_posLocalMin_eq_zero hψ hlam hy
  have hleft : StrictAntiOn (scalarProxObj ψ₀ lam y) (Icc (inflectionPoint ψ₀ lam) r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (inflectionPoint ψ₀ lam) r)
      ((continuousOn_scalarProxObj hψ lam y).mono
        fun u hu ↦ (inflectionPoint_nonneg ψ₀ lam).trans hu.1) ?_
    rw [interior_Icc]; intro u hu
    have hu_pos := (inflectionPoint_nonneg ψ₀ lam).trans_lt hu.1
    rw [deriv_scalarProxObj_eq hψ lam y hu_pos, ← hr_eq]
    exact scalarProxDeriv_strictMonoOn_Ici hψ hlam y ⟨hu.1.le, hu_pos⟩ ⟨hr_gt_m.le, hr_pos⟩ hu.2
  have hright : StrictMonoOn (scalarProxObj ψ₀ lam y) (Ici r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici r)
      ((continuousOn_scalarProxObj hψ lam y).mono fun u hu ↦ hr_pos.le.trans hu) ?_
    rw [interior_Ici]; intro u hu
    have hu_pos := hr_pos.trans hu
    rw [deriv_scalarProxObj_eq hψ lam y hu_pos, ← hr_eq]
    exact scalarProxDeriv_strictMonoOn_Ici hψ hlam y ⟨hr_gt_m.le, hr_pos⟩
      ⟨(hr_gt_m.trans hu).le, hu_pos⟩ hu
  exact fun z hz hne ↦ (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ hleft ⟨hz, hlt.le⟩ ⟨hr_gt_m.le, le_rfl⟩ hlt)
    (fun hgt ↦ hright le_rfl hgt.le hgt)

/-- For $0 < \lambda$ and $y > \tau(\lambda)$, $\rho^+(y; \lambda)$ is a local minimizer of
`scalarProxObj ψ₀ lam y` on $[0, +\infty)$. -/
theorem isLocalMinOn_posLocalMin {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : ℝ} (hlam : 0 < lam) (hy : localThreshold ψ₀ lam < y) :
    IsLocalMinOn (scalarProxObj ψ₀ lam y) (Ici 0) (posLocalMin ψ₀ lam y) := by
  have hmin_on : IsMinOn (scalarProxObj ψ₀ lam y) (Ici (inflectionPoint ψ₀ lam))
      (posLocalMin ψ₀ lam y) := fun z hz ↦
    if hne : z = posLocalMin ψ₀ lam y then hne ▸ le_rfl
    else (isMinOn_Ici_inflectionPoint_posLocalMin hψ hlam hy z hz hne).le
  exact (hmin_on.isLocalMin (Ici_mem_nhds (inflectionPoint_lt_posLocalMin hψ hlam hy))).isLocalMinOn
    (Ici 0)

private lemma scalarProxDeriv_neg_of_ge_mul_derivZeroLim {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y z : ℝ} (hlam : 0 < lam)
    (hy_tau : localThreshold ψ₀ lam < y) (hy_lim : (lam : EReal) * derivZeroLim ψ₀ ≤ (y : EReal))
    (hz_pos : 0 < z) (hz_lt_r : z < posLocalMin ψ₀ lam y) : scalarProxDeriv ψ₀ lam y z < 0 := by
  have hne_top : derivZeroLim ψ₀ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_mul_top_of_pos hlam] at hy_lim
    exact not_lt_of_ge hy_lim (EReal.coe_lt_top y)
  have hy_ge : lam * (derivZeroLim ψ₀).toReal ≤ y := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_mul, EReal.coe_toReal hne_top (derivZeroLim_ne_bot hψ)]
  by_cases hzm : z ≤ inflectionPoint ψ₀ lam
  · have hz2 : 0 < z / 2 := by linarith
    have htend_d : Tendsto (deriv ψ₀) (𝓝[>] 0) (𝓝 (derivZeroLim ψ₀).toReal) := by
      rw [← EReal.tendsto_coe, EReal.coe_toReal hne_top (derivZeroLim_ne_bot hψ)]
      exact tendsto_derivZeroLim hψ
    have htend : Tendsto (scalarProxDeriv ψ₀ lam y) (𝓝[>] 0)
        (𝓝 (0 - y + lam * (derivZeroLim ψ₀).toReal)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).add
        (htend_d.const_mul lam)
    have hle_lim : scalarProxDeriv ψ₀ lam y (z / 2) ≤
        0 - y + lam * (derivZeroLim ψ₀).toReal := ge_of_tendsto htend <| by
      filter_upwards [Ioo_mem_nhdsGT hz2] with u hu
      exact (scalarProxDeriv_strictAntiOn_Ioc hψ hlam y
        ⟨hu.1, (hu.2.trans (by linarith)).le.trans hzm⟩
        ⟨hz2, (by linarith : z / 2 ≤ z).trans hzm⟩ hu.2).le
    linarith [scalarProxDeriv_strictAntiOn_Ioc hψ hlam y
      ⟨hz2, (by linarith : z / 2 ≤ z).trans hzm⟩ ⟨hz_pos, hzm⟩ (by linarith)]
  · push Not at hzm
    rw [← scalarProxDeriv_posLocalMin_eq_zero hψ hlam hy_tau]
    exact scalarProxDeriv_strictMonoOn_Ici hψ hlam y ⟨hzm.le, hz_pos⟩
      ⟨(inflectionPoint_lt_posLocalMin hψ hlam hy_tau).le, posLocalMin_pos hψ hlam hy_tau⟩ hz_lt_r

/-- Characterization of when $0$ is a local minimizer of `scalarProxObj ψ₀ lam y` on $[0, +\infty)$
for $\lambda > 0$: this holds if and only if $y \le \tau(\lambda)$ or
$y < \lambda \psi_0'(0^+)$. -/
theorem isLocalMinOn_zero_iff {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : ℝ} (hlam : 0 < lam) :
    IsLocalMinOn (scalarProxObj ψ₀ lam y) (Ici 0) 0 ↔
      y ≤ localThreshold ψ₀ lam ∨ ((y : EReal) < (lam : EReal) * derivZeroLim ψ₀) := by
  constructor
  · intro hmin
    by_cases hle : y ≤ localThreshold ψ₀ lam
    · exact Or.inl hle
    · push Not at hle; right; by_contra hge; push Not at hge
      let r := posLocalMin ψ₀ lam y
      have hr_pos := posLocalMin_pos hψ hlam hle
      have hanti_F : StrictAntiOn (scalarProxObj ψ₀ lam y) (Icc 0 r) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 r)
          ((continuousOn_scalarProxObj hψ lam y).mono Icc_subset_Ici_self) ?_
        rw [interior_Icc]; intro z hz; rw [deriv_scalarProxObj_eq hψ lam y hz.1]
        exact scalarProxDeriv_neg_of_ge_mul_derivZeroLim hψ hlam hle hge hz.1 hz.2
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmin)
      let x := min (r / 2) (δ / 2)
      have hx_pos : 0 < x := lt_min (by linarith) (by linarith)
      have hge_x := hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
        exact (min_le_right _ _).trans_lt (by linarith)) hx_pos.le
      have hlt_x := hanti_F ⟨le_rfl, hr_pos.le⟩
        ⟨hx_pos.le, (min_le_left _ _).trans (by linarith)⟩ hx_pos
      linarith
  · rintro (hle | hlt)
    · exact (show IsMinOn (scalarProxObj ψ₀ lam y) (Ici 0) 0 from fun z hz ↦
        (strictMonoOn_scalarProxObj_of_le_localThreshold hψ hlam hle).monotoneOn
          self_mem_Ici hz hz).isLocalMinOn
    · have hdiv : ((y / lam : ℝ) : EReal) < derivZeroLim ψ₀ := by
        rcases eq_or_ne (derivZeroLim ψ₀) ⊤ with htop | hntop
        · exact htop ▸ EReal.coe_lt_top _
        · rw [← EReal.coe_toReal hntop (derivZeroLim_ne_bot hψ)] at hlt ⊢
          rw [← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt
          rwa [EReal.coe_lt_coe_iff, div_lt_iff₀ hlam, mul_comm]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp ((tendsto_derivZeroLim hψ).eventually (Ioi_mem_nhds hdiv)))
      have hmono_δ : StrictMonoOn (scalarProxObj ψ₀ lam y) (Icc 0 (δ / 2)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2))
          ((continuousOn_scalarProxObj hψ lam y).mono Icc_subset_Ici_self) ?_
        rw [interior_Icc]; intro z hz; rw [deriv_scalarProxObj_eq hψ lam y hz.1]
        have hd := EReal.coe_lt_coe_iff.mp
          (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]; linarith [hz.2]) hz.1)
        rw [div_lt_iff₀ hlam, mul_comm] at hd
        simp only [scalarProxDeriv]; linarith [hz.1]
      change ∀ᶠ z in 𝓝[≥] (0 : ℝ), scalarProxObj ψ₀ lam y 0 ≤ scalarProxObj ψ₀ lam y z
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < δ / 2 by linarith)] with z hz_lt hz_nn
      exact hmono_δ.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hz_nn, hz_lt.le⟩ hz_nn

/-- Sharp local minimizer classification for `scalarProxObj ψ₀ lam y` on $[0, +\infty)$
for $\lambda > 0$ and $y \in \mathbb{R}$:
- if $y \le \tau(\lambda)$, $z = 0$ is the unique local (hence global) minimizer;
- if $\tau(\lambda) < y$ and $y < \lambda \psi_0'(0^+)$, the local minimizers on $[0, +\infty)$
  are precisely $0$ and $\rho^+(y; \lambda)$ (two distinct local minimizers);
- if $\tau(\lambda) < y$ and $\lambda \psi_0'(0^+) \le y$, $\rho^+(y; \lambda)$ is the unique
  local (hence global) minimizer on $[0, +\infty)$. -/
theorem isLocalMinOn_scalarProxObj_iff {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y z : ℝ} (hlam : 0 < lam) :
    (z ∈ Ici (0 : ℝ) ∧ IsLocalMinOn (scalarProxObj ψ₀ lam y) (Ici 0) z) ↔
      (y ≤ localThreshold ψ₀ lam ∧ z = 0) ∨
      (localThreshold ψ₀ lam < y ∧ (y : EReal) < (lam : EReal) * derivZeroLim ψ₀ ∧
        (z = 0 ∨ z = posLocalMin ψ₀ lam y)) ∨
      (localThreshold ψ₀ lam < y ∧ (lam : EReal) * derivZeroLim ψ₀ ≤ (y : EReal) ∧
        z = posLocalMin ψ₀ lam y) := by
  constructor
  · rintro ⟨hz_nn, hmin⟩
    rcases (mem_Ici.mp hz_nn).eq_or_lt with hz0 | hz_pos
    · subst hz0
      by_cases hle : y ≤ localThreshold ψ₀ lam
      · exact Or.inl ⟨hle, rfl⟩
      · push Not at hle
        exact ((isLocalMinOn_zero_iff hψ hlam).mp hmin).elim
          (fun hle' ↦ absurd hle' (not_le_of_gt hle))
          (fun hlt ↦ Or.inr (Or.inl ⟨hle, hlt, Or.inl rfl⟩))
    · have hzm : inflectionPoint ψ₀ lam < z := by
        by_contra hle_m; push Not at hle_m
        exact not_isLocalMinOn_of_pos_le_inflectionPoint hψ hlam hz_pos hle_m hmin
      have hderiv0 := (hmin.isLocalMin (Ici_mem_nhds hz_pos)).hasDerivAt_eq_zero
        (hasDerivAt_scalarProxObj hψ lam y hz_pos)
      have hy_eq : y = z + lam * deriv ψ₀ z := by simp only [scalarProxDeriv] at hderiv0; linarith
      have hy_gt := hy_eq ▸ gt_localThreshold_of_gt_inflectionPoint hψ hlam hzm
      have hz_eq := eq_posLocalMin_of_scalarProxDeriv_eq_zero hψ hlam hzm.le hz_pos hderiv0
      by_cases hlt_lim : (y : EReal) < (lam : EReal) * derivZeroLim ψ₀
      · exact Or.inr (Or.inl ⟨hy_gt, hlt_lim, Or.inr hz_eq⟩)
      · push Not at hlt_lim; exact Or.inr (Or.inr ⟨hy_gt, hlt_lim, hz_eq⟩)
  · rintro (⟨hle, rfl⟩ | ⟨hgt, hlt_lim, rfl | rfl⟩ | ⟨hgt, _, rfl⟩)
    · exact ⟨self_mem_Ici, (isLocalMinOn_zero_iff hψ hlam).mpr (Or.inl hle)⟩
    · exact ⟨self_mem_Ici, (isLocalMinOn_zero_iff hψ hlam).mpr (Or.inr hlt_lim)⟩
    · exact ⟨(posLocalMin_pos hψ hlam hgt).le, isLocalMinOn_posLocalMin hψ hlam hgt⟩
    · exact ⟨(posLocalMin_pos hψ hlam hgt).le, isLocalMinOn_posLocalMin hψ hlam hgt⟩

/-- For $\lambda > 0$ and $y \in \mathbb{R}$, `scalarProxObj ψ₀ lam y` admits at most two local
minimizers on $[0, +\infty)$, and any local minimizer belongs to $\{0, \rho^+(y; \lambda)\}$. -/
theorem scalarProxObj_at_most_two_localMin {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : ℝ} (hlam : 0 < lam) :
    {z ∈ Ici (0 : ℝ) | IsLocalMinOn (scalarProxObj ψ₀ lam y) (Ici 0) z} ⊆
      ({0, posLocalMin ψ₀ lam y} : Set ℝ) := by
  intro z hz
  rw [mem_ofPred_eq, isLocalMinOn_scalarProxObj_iff hψ hlam] at hz
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases hz with ⟨_, h0⟩ | ⟨_, _, h⟩ | ⟨_, _, hr⟩; exacts [Or.inl h0, h, Or.inr hr]

private noncomputable def globalDiff (ψ₀ : ℝ → ℝ) (lam y : ℝ) : ℝ :=
  scalarProxObj ψ₀ lam y (posLocalMin ψ₀ lam y) - scalarProxObj ψ₀ lam y 0

private lemma continuousOn_globalDiff {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (globalDiff ψ₀ lam) (Ici (localThreshold ψ₀ lam)) := by
  have hr_cont := continuousOn_posLocalMin_y hψ hlam
  have hr_maps : MapsTo (posLocalMin ψ₀ lam) (Ici (localThreshold ψ₀ lam)) (Ici 0) :=
    fun y hy ↦ (inflectionPoint_nonneg ψ₀ lam).trans (inflectionPoint_le_posLocalMin hψ hlam hy)
  exact ((continuousOn_const.mul ((hr_cont.sub continuousOn_id).pow 2)).add
    (continuousOn_const.mul (hψ.continuousOn.comp hr_cont hr_maps))).sub
    ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).add
      continuousOn_const)

private lemma strictAntiOn_globalDiff {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (globalDiff ψ₀ lam) (Ici (localThreshold ψ₀ lam)) := by
  intro y₁ hy₁ y₂ hy₂ hy12
  have hy₂_gt : localThreshold ψ₀ lam < y₂ := lt_of_le_of_lt hy₁ hy12
  let r₁ := posLocalMin ψ₀ lam y₁
  have hr₁_ge_m := inflectionPoint_le_posLocalMin hψ hlam hy₁
  have hstrict_min := isMinOn_Ici_inflectionPoint_posLocalMin hψ hlam hy₂_gt r₁ hr₁_ge_m
    (posLocalMin_strictMonoOn_y hψ hlam hy₁ hy₂ hy12).ne
  have hsub : (scalarProxObj ψ₀ lam y₂ r₁ - scalarProxObj ψ₀ lam y₂ 0) -
      (scalarProxObj ψ₀ lam y₁ r₁ - scalarProxObj ψ₀ lam y₁ 0) = -(y₂ - y₁) * r₁ := by
    simp only [scalarProxObj, hψ.map_zero, mul_zero, add_zero]; ring
  simp only [globalDiff]
  linarith [mul_nonpos_of_nonpos_of_nonneg (show -(y₂ - y₁) ≤ 0 by linarith)
    ((inflectionPoint_nonneg ψ₀ lam).trans hr₁_ge_m)]

private lemma exists_globalThreshold {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) : ∃ T ≥ localThreshold ψ₀ lam, globalDiff ψ₀ lam T = 0 := by
  let y := max (localThreshold ψ₀ lam + 1) (max 1 (2 * lam * ψ₀ 1 + 1))
  have hy_gt : localThreshold ψ₀ lam < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy_ge_one : 1 ≤ y := (le_max_left _ _).trans (le_max_right _ _)
  have hy_gt_lin : 2 * lam * ψ₀ 1 < y :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
  have hy_pos : 0 < y := zero_lt_one.trans_le hy_ge_one
  have hy_ge_m : inflectionPoint ψ₀ lam ≤ y := by
    rcases (inflectionPoint_nonneg ψ₀ lam).eq_or_lt with hm0 | hm_pos
    · linarith
    · linarith [localThreshold_eq_of_pos hlam hm_pos, mul_pos hlam (hψ.deriv_pos_of_pos hm_pos)]
  have hr_le_Fy : scalarProxObj ψ₀ lam y (posLocalMin ψ₀ lam y) ≤ scalarProxObj ψ₀ lam y y :=
    if hne : y = posLocalMin ψ₀ lam y then hne ▸ le_rfl
    else (isMinOn_Ici_inflectionPoint_posLocalMin hψ hlam hy_gt y hy_ge_m hne).le
  have hlin : ψ₀ y ≤ ψ₀ 1 * y := by
    have hconc := hψ.concaveOn.2 self_mem_Ici hy_pos.le
      (sub_nonneg.mpr (div_le_one_of_le₀ hy_ge_one hy_pos.le)) (div_nonneg zero_le_one hy_pos.le)
      (by ring)
    have hcomb : (1 - 1 / y) • (0 : ℝ) + (1 / y) • y = 1 := by
      simp only [smul_eq_mul, mul_zero, zero_add, one_div_mul_cancel hy_pos.ne']
    rw [hcomb, hψ.map_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul,
      one_div_mul_eq_div, div_le_iff₀ hy_pos] at hconc; linarith
  have hFy_lt_F0 : scalarProxObj ψ₀ lam y y < scalarProxObj ψ₀ lam y 0 := by
    simp only [scalarProxObj, sub_self, sq, mul_zero, zero_add, hψ.map_zero, add_zero]
    linarith [mul_le_mul_of_nonneg_left hlin hlam.le, mul_lt_mul_of_pos_right hy_gt_lin hy_pos]
  have h0_ge : 0 ≤ globalDiff ψ₀ lam (localThreshold ψ₀ lam) := by
    simp only [globalDiff, posLocalMin_at_localThreshold hlam, sub_nonneg]
    exact (strictMonoOn_scalarProxObj_of_le_localThreshold hψ hlam le_rfl).monotoneOn
      self_mem_Ici (inflectionPoint_nonneg ψ₀ lam) (inflectionPoint_nonneg ψ₀ lam)
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc' hy_gt.le
    ((continuousOn_globalDiff hψ hlam).mono Icc_subset_Ici_self)
    ⟨(sub_neg.mpr (hr_le_Fy.trans_lt hFy_lt_F0)).le, h0_ge⟩
  exact ⟨T, hT_mem.1, hT_eq⟩

/-- The global minimizer threshold $T(\lambda) \in [\tau(\lambda), \lambda \psi_0'(0^+)]$:
for $\lambda > 0$, the unique $T \ge \tau(\lambda)$ at which $0$ and $\rho^+(T; \lambda)$
achieve equal objective values $F_T(0) = F_T(\rho^+(T; \lambda))$; and $0$ for $\lambda \le 0$. -/
noncomputable def globalThreshold (ψ₀ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  if 0 < lam then sInf {T : ℝ | localThreshold ψ₀ lam ≤ T ∧
    scalarProxObj ψ₀ lam T (posLocalMin ψ₀ lam T) = scalarProxObj ψ₀ lam T 0}
  else 0

private lemma globalThreshold_mem {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) :
    localThreshold ψ₀ lam ≤ globalThreshold ψ₀ lam ∧
      scalarProxObj ψ₀ lam (globalThreshold ψ₀ lam)
        (posLocalMin ψ₀ lam (globalThreshold ψ₀ lam)) =
        scalarProxObj ψ₀ lam (globalThreshold ψ₀ lam) 0 := by
  obtain ⟨T₀, hT₀_ge, hT₀_diff⟩ := exists_globalThreshold hψ hlam
  have hT₀_eq := sub_eq_zero.mp hT₀_diff
  have hsub : {T : ℝ | localThreshold ψ₀ lam ≤ T ∧
      scalarProxObj ψ₀ lam T (posLocalMin ψ₀ lam T) = scalarProxObj ψ₀ lam T 0} = {T₀} := by
    ext T; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hT_ge, hT_eq⟩ ↦ (strictAntiOn_globalDiff hψ hlam).injOn hT_ge hT₀_ge
      ((sub_eq_zero.mpr hT_eq).trans hT₀_diff.symm), fun h ↦ h ▸ ⟨hT₀_ge, hT₀_eq⟩⟩
  have heq : globalThreshold ψ₀ lam = T₀ := by
    simp only [globalThreshold, ite_eq_left hlam, hsub, csInf_singleton]
  exact heq ▸ ⟨hT₀_ge, hT₀_eq⟩

/-- At $y = T(\lambda)$ with $\lambda > 0$,
`scalarProxObj ψ₀ lam T (posLocalMin ψ₀ lam T) = scalarProxObj ψ₀ lam T 0`. -/
theorem scalarProxObj_posLocalMin_eq_zero_at_globalThreshold {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : ℝ} (hlam : 0 < lam) :
    scalarProxObj ψ₀ lam (globalThreshold ψ₀ lam)
      (posLocalMin ψ₀ lam (globalThreshold ψ₀ lam)) =
      scalarProxObj ψ₀ lam (globalThreshold ψ₀ lam) 0 := (globalThreshold_mem hψ hlam).2

/-- For $\lambda > 0$, $\tau(\lambda) \le T(\lambda)$. -/
theorem localThreshold_le_globalThreshold {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) : localThreshold ψ₀ lam ≤ globalThreshold ψ₀ lam :=
  (globalThreshold_mem hψ hlam).1

/-- When $\lambda > 0$ and $0 < m(\lambda)$, $\tau(\lambda) < T(\lambda)$ strictly. -/
theorem localThreshold_lt_globalThreshold_of_pos {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) (hm : 0 < inflectionPoint ψ₀ lam) :
    localThreshold ψ₀ lam < globalThreshold ψ₀ lam := by
  refine lt_of_le_of_ne (localThreshold_le_globalThreshold hψ hlam) fun heq ↦ ?_
  have hzero := scalarProxObj_posLocalMin_eq_zero_at_globalThreshold hψ hlam
  rw [← heq, posLocalMin_at_localThreshold hlam] at hzero
  linarith [strictMonoOn_scalarProxObj_of_le_localThreshold hψ hlam le_rfl self_mem_Ici hm.le hm]

/-- Uniqueness characterization of $T(\lambda)$. -/
theorem eq_globalThreshold_of_scalarProxObj_eq {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam T : ℝ} (hlam : 0 < lam) (hT : localThreshold ψ₀ lam ≤ T)
    (heq : scalarProxObj ψ₀ lam T (posLocalMin ψ₀ lam T) = scalarProxObj ψ₀ lam T 0) :
    T = globalThreshold ψ₀ lam :=
  (strictAntiOn_globalDiff hψ hlam).injOn hT (localThreshold_le_globalThreshold hψ hlam)
    ((sub_eq_zero.mpr heq).trans
      (sub_eq_zero.mpr (scalarProxObj_posLocalMin_eq_zero_at_globalThreshold hψ hlam)).symm)

/-- When $\lambda > 0$ and $0 < m(\lambda)$, $T(\lambda) < \lambda \psi_0'(0^+)$ in
$\overline{\mathbb{R}}$. -/
theorem globalThreshold_lt_mul_derivZeroLim_of_pos {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : ℝ} (hlam : 0 < lam)
    (hm : 0 < inflectionPoint ψ₀ lam) :
    ((globalThreshold ψ₀ lam : ℝ) : EReal) < (lam : EReal) * derivZeroLim ψ₀ := by
  let T := globalThreshold ψ₀ lam
  have htau_lt_T := localThreshold_lt_globalThreshold_of_pos hψ hlam hm
  let r := posLocalMin ψ₀ lam T
  have hr_pos := posLocalMin_pos hψ hlam htau_lt_T
  by_contra hge; push Not at hge
  have hanti : StrictAntiOn (scalarProxObj ψ₀ lam T) (Icc 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 r)
      ((continuousOn_scalarProxObj hψ lam T).mono Icc_subset_Ici_self) ?_
    rw [interior_Icc]; intro z hz; rw [deriv_scalarProxObj_eq hψ lam T hz.1]
    exact scalarProxDeriv_neg_of_ge_mul_derivZeroLim hψ hlam htau_lt_T hge hz.1 hz.2
  exact lt_irrefl _ (scalarProxObj_posLocalMin_eq_zero_at_globalThreshold hψ hlam ▸
    hanti ⟨le_rfl, hr_pos.le⟩ ⟨hr_pos.le, le_rfl⟩ hr_pos)

/-- For every $\lambda > 0$, $T(\lambda) \le \lambda \psi_0'(0^+)$ in $\overline{\mathbb{R}}$. -/
theorem globalThreshold_le_mul_derivZeroLim {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : ℝ} (hlam : 0 < lam) :
    ((globalThreshold ψ₀ lam : ℝ) : EReal) ≤ (lam : EReal) * derivZeroLim ψ₀ := by
  rcases (inflectionPoint_nonneg ψ₀ lam).eq_or_lt with hm0 | hm_pos
  · have hm : inflectionPoint ψ₀ lam = 0 := hm0.symm
    exact (eq_globalThreshold_of_scalarProxObj_eq hψ hlam le_rfl
      (by rw [posLocalMin_at_localThreshold hlam, hm])).symm ▸
      localThreshold_le_mul_derivZeroLim hψ hlam
  · exact (globalThreshold_lt_mul_derivZeroLim_of_pos hψ hlam hm_pos).le

private lemma gt_min_zero_posLocalMin_of_ne {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y z : ℝ} (hlam : 0 < lam) (hy : localThreshold ψ₀ lam < y)
    (hz_pos : 0 < z) (hne : z ≠ posLocalMin ψ₀ lam y) :
    min (scalarProxObj ψ₀ lam y 0) (scalarProxObj ψ₀ lam y (posLocalMin ψ₀ lam y)) <
      scalarProxObj ψ₀ lam y z := by
  by_cases hzm : inflectionPoint ψ₀ lam ≤ z
  · exact (min_le_right _ _).trans_lt
      (isMinOn_Ici_inflectionPoint_posLocalMin hψ hlam hy z hzm hne)
  · push Not at hzm
    let m := inflectionPoint ψ₀ lam
    have hm_pos : 0 < m := hz_pos.trans hzm
    have ha : 0 < 1 - z / m := sub_pos.mpr ((div_lt_one hm_pos).mpr hzm)
    have hb : 0 < z / m := div_pos hz_pos hm_pos
    have hab : (1 - z / m) + z / m = 1 := by ring
    have hconc := (strictConcaveOn_scalarProxObj hψ hlam y).2
      ⟨le_rfl, hm_pos.le⟩ ⟨hm_pos.le, le_rfl⟩ hm_pos.ne ha hb hab
    have hcomb : (1 - z / m) • (0 : ℝ) + (z / m) • m = z := by
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ z hm_pos.ne']
    rw [hcomb] at hconc; simp only [smul_eq_mul] at hconc
    have hr_lt_m := isMinOn_Ici_inflectionPoint_posLocalMin hψ hlam hy m le_rfl
      (inflectionPoint_lt_posLocalMin hψ hlam hy).ne
    let μ := min (scalarProxObj ψ₀ lam y 0) (scalarProxObj ψ₀ lam y (posLocalMin ψ₀ lam y))
    have hsum : (1 - z / m) * μ + (z / m) * μ = μ := by linear_combination μ * hab
    linarith [mul_le_mul_of_nonneg_left (min_le_left _ _ : μ ≤ _) ha.le,
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hr_lt_m.le : μ ≤ _) hb.le]

/-- For $y < T(\lambda)$ and $\lambda > 0$, $0$ is the unique global minimizer of
`scalarProxObj ψ₀ lam y` on $[0, +\infty)$. -/
theorem isMinOn_scalarProxObj_zero_of_lt_globalThreshold {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : ℝ} (hlam : 0 < lam)
    (hy : y < globalThreshold ψ₀ lam) :
    IsMinOn (scalarProxObj ψ₀ lam y) (Ici 0) 0 ∧
      ∀ z ∈ Ici (0 : ℝ), IsMinOn (scalarProxObj ψ₀ lam y) (Ici 0) z → z = 0 := by
  have hstrict : ∀ z ∈ Ici (0 : ℝ), z ≠ 0 →
      scalarProxObj ψ₀ lam y 0 < scalarProxObj ψ₀ lam y z := fun z hz hne ↦ by
    have hz_pos := lt_of_le_of_ne hz hne.symm
    by_cases htau : y ≤ localThreshold ψ₀ lam
    · exact strictMonoOn_scalarProxObj_of_le_localThreshold hψ hlam htau self_mem_Ici hz hz_pos
    · push Not at htau
      have hdiff_G : globalDiff ψ₀ lam (globalThreshold ψ₀ lam) = 0 :=
        sub_eq_zero.mpr (scalarProxObj_posLocalMin_eq_zero_at_globalThreshold hψ hlam)
      have hlt_diff := strictAntiOn_globalDiff hψ hlam htau.le
        (localThreshold_le_globalThreshold hψ hlam) hy
      rw [hdiff_G] at hlt_diff
      have h0_lt_r := sub_pos.mp hlt_diff
      exact if hzr : z = posLocalMin ψ₀ lam y then hzr ▸ h0_lt_r else by
        simpa only [min_eq_left h0_lt_r.le] using
          gt_min_zero_posLocalMin_of_ne hψ hlam htau hz_pos hzr
  exact ⟨fun z hz ↦ if hne : z = 0 then hne ▸ le_rfl else (hstrict z hz hne).le,
    fun z hz hmin_z ↦ by_contra fun hne ↦ not_lt_of_ge (hmin_z self_mem_Ici) (hstrict z hz hne)⟩

/-- At $y = T(\lambda)$ with $\lambda > 0$, both $0$ and $\rho^+(T(\lambda); \lambda)$ are
global minimizers of `scalarProxObj ψ₀ lam y` on $[0, +\infty)$, and there are no other
global minimizers. -/
theorem isMinOn_scalarProxObj_of_eq_globalThreshold {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : ℝ} (hlam : 0 < lam)
    (hy : y = globalThreshold ψ₀ lam) :
    IsMinOn (scalarProxObj ψ₀ lam y) (Ici 0) 0 ∧
      IsMinOn (scalarProxObj ψ₀ lam y) (Ici 0) (posLocalMin ψ₀ lam y) ∧
      ∀ z ∈ Ici (0 : ℝ), IsMinOn (scalarProxObj ψ₀ lam y) (Ici 0) z →
        z = 0 ∨ z = posLocalMin ψ₀ lam y := by
  subst hy
  let T := globalThreshold ψ₀ lam
  have heq := scalarProxObj_posLocalMin_eq_zero_at_globalThreshold hψ hlam
  have hstrict : ∀ z ∈ Ici (0 : ℝ), z ≠ 0 → z ≠ posLocalMin ψ₀ lam T →
      scalarProxObj ψ₀ lam T 0 < scalarProxObj ψ₀ lam T z := fun z hz hne0 hner ↦ by
    have hz_pos := lt_of_le_of_ne hz hne0.symm
    exact (localThreshold_le_globalThreshold hψ hlam).eq_or_lt.elim
      (fun htau_eq ↦ strictMonoOn_scalarProxObj_of_le_localThreshold hψ hlam htau_eq.symm.le
        self_mem_Ici hz hz_pos)
      (fun htau_lt ↦ by simpa only [heq, min_self] using
        gt_min_zero_posLocalMin_of_ne hψ hlam htau_lt hz_pos hner)
  have hmin0 : IsMinOn (scalarProxObj ψ₀ lam T) (Ici 0) 0 := fun z hz ↦
    if h0 : z = 0 then h0 ▸ le_rfl else if hr : z = posLocalMin ψ₀ lam T then hr ▸ heq.symm.le
    else (hstrict z hz h0 hr).le
  refine ⟨hmin0, fun z hz ↦ heq.trans_le (hmin0 hz), fun z hz hminz ↦ ?_⟩
  by_contra hnor; push Not at hnor
  exact not_lt_of_ge (hminz self_mem_Ici) (hstrict z hz hnor.1 hnor.2)

/-- For $y > T(\lambda)$ and $\lambda > 0$, $\rho^+(y; \lambda)$ is the unique global minimizer
of `scalarProxObj ψ₀ lam y` on $[0, +\infty)$. -/
theorem isMinOn_scalarProxObj_posLocalMin_of_gt_globalThreshold {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : ℝ} (hlam : 0 < lam)
    (hy : globalThreshold ψ₀ lam < y) :
    IsMinOn (scalarProxObj ψ₀ lam y) (Ici 0) (posLocalMin ψ₀ lam y) ∧
      ∀ z ∈ Ici (0 : ℝ), IsMinOn (scalarProxObj ψ₀ lam y) (Ici 0) z →
        z = posLocalMin ψ₀ lam y := by
  have htau_lt := (localThreshold_le_globalThreshold hψ hlam).trans_lt hy
  have hdiff_G : globalDiff ψ₀ lam (globalThreshold ψ₀ lam) = 0 :=
    sub_eq_zero.mpr (scalarProxObj_posLocalMin_eq_zero_at_globalThreshold hψ hlam)
  have hlt_diff := strictAntiOn_globalDiff hψ hlam
    (localThreshold_le_globalThreshold hψ hlam) htau_lt.le hy
  rw [hdiff_G] at hlt_diff
  have hr_lt_0 := sub_neg.mp hlt_diff
  have hstrict : ∀ z ∈ Ici (0 : ℝ), z ≠ posLocalMin ψ₀ lam y →
      scalarProxObj ψ₀ lam y (posLocalMin ψ₀ lam y) < scalarProxObj ψ₀ lam y z :=
    fun z hz hner ↦ (mem_Ici.mp hz).eq_or_lt.elim (fun hz0 ↦ hz0 ▸ hr_lt_0) fun hz_pos ↦ by
      simpa only [min_eq_right hr_lt_0.le] using
        gt_min_zero_posLocalMin_of_ne hψ hlam htau_lt hz_pos hner
  exact ⟨fun z hz ↦ if hner : z = posLocalMin ψ₀ lam y then hner ▸ le_rfl
      else (hstrict z hz hner).le,
    fun z hz hminz ↦ by_contra fun hner ↦
      not_lt_of_ge (hminz (posLocalMin_pos hψ hlam htau_lt).le) (hstrict z hz hner)⟩

end Papers.arxiv_2506_15315
