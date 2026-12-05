module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Horseshoe.Basic
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Extraction

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Orbits, Asymptotic Distance Functionals, Densities, and Chaos Predicates

This module formalizes the base dynamical definitions of Section 1 and Section 2.1 of
*Li-Yorke chaos on fuzzy dynamical systems* by Illych Álvarez and Antoni López-Martínez
(`arXiv:2510.20240v2`): forward orbits, extended-real asymptotic and Cesàro distance functionals on
general (possibly unbounded) metric spaces, lower and upper natural densities and distributional
functions, and the seven Li-Yorke / mean Li-Yorke / distributional chaos predicate families (types
$\mathrm{LY}$, $\mathrm{MLY}$, $\mathrm{DC1}$, $\mathrm{DC1\frac{1}{2}}$, $\mathrm{DC2}$,
$\mathrm{DC2\frac{1}{2}}$, and $\mathrm{DC3}$ together with their uniform variants).

## Main declarations

- **Orbits and extended-real asymptotic functionals**: `orbit`, `proximalLimInf`,
  `asymptoticLimSup`, `meanCesaroEdist`, `meanLimInf`, `meanLimSup`, `proximalLimInf_eq_zero_iff`,
  `ofReal_le_asymptoticLimSup_iff`, `pos_asymptoticLimSup_iff`, `meanCesaroEdist_eq_ofReal`,
  `meanLimInf_eq_zero_iff`, `ofReal_le_meanLimSup_iff`, `pos_meanLimSup_iff`,
  `proximalLimInf_le_meanLimInf`, `meanLimSup_le_asymptoticLimSup`.
- **Lower natural density and distributional functions**: `lowerNaturalDensity`,
  `upperNaturalDensity_Ici_one_diff`, `lowerNaturalDensity_Ici_one_diff`, `lowerDistFun`,
  `upperDistFun`, `upperNaturalDensity_ge_dist_eq_one_sub_lowerDistFun`,
  `lowerNaturalDensity_ge_dist_eq_one_sub_upperDistFun`.
- **Chaos predicates and upstream bridges**: `IsLiYorkeModulusPair`, `IsLiYorkePair`,
  `IsLiYorkeScrambledSet`, `IsUniformLiYorkeScrambledSet`, `IsLiYorkeChaotic`,
  `IsUniformLiYorkeChaotic`, `isLiYorkePair_iff_isMetricLiYorkePair`,
  `isLiYorkeScrambledSet_iff_isScrambledSet`, `isLiYorkeChaotic_iff_isLiYorkeChaoticOn_univ`, and
  the corresponding predicates for `MeanLiYorke`, `DC1`, `DC1Half`, `DC2`, `DC2Half`, and `DC3`,
  together with `isUniformDC1HalfScrambledSet_iff_tendsto_sSup` and
  `isDC2Pair_iff_lt_one_and_eq_one`.

## Source correspondence

Corresponds to `arXiv:2510.20240v2`
(`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`):
- Section 1 (line 191): `orbit`.
- Section 2.1 (`\label{SubSec_2.1:LY.MLY.DC}`, lines 236–324): asymptotic distance functionals,
  natural densities, distributional functions $\Phi_{(x,y)}$ and $\Phi^*_{(x,y)}$, and all seven
  pair, scrambled-set, and chaoticity notions (and uniform variants).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2510_20240

section Orbit

variable {X : Type*}

/-- Forward orbit $\mathcal{O}_f(x) = \{f^n(x) \mid n \ge 0\}$ of $x \in X$ under $f : X \to X$. -/
def orbit (f : X → X) (x : X) : Set X := Set.range fun n : ℕ ↦ f^[n] x
lemma orbit_def (f : X → X) (x : X) : orbit f x = Set.range fun n : ℕ ↦ f^[n] x := rfl
@[simp, grind =]
lemma mem_orbit_iff {f : X → X} {x y : X} : y ∈ orbit f x ↔ ∃ n : ℕ, f^[n] x = y := Set.mem_range
lemma self_mem_orbit (f : X → X) (x : X) : x ∈ orbit f x := ⟨0, rfl⟩
lemma iterate_mem_orbit (f : X → X) (x : X) (n : ℕ) : f^[n] x ∈ orbit f x := ⟨n, rfl⟩

end Orbit

section AsymptoticFunctionals

variable {X : Type*} [MetricSpace X]

/-- Extended-real lower asymptotic iterate distance $\liminf_n \mathrm{edist}(f^n x, f^n y)$. -/
noncomputable def proximalLimInf (f : X → X) (x y : X) : ℝ≥0∞ :=
  Filter.liminf (fun n : ℕ ↦ edist (f^[n] x) (f^[n] y)) Filter.atTop
lemma proximalLimInf_def (f : X → X) (x y : X) :
    proximalLimInf f x y = Filter.liminf (fun n : ℕ ↦ edist (f^[n] x) (f^[n] y)) Filter.atTop := rfl
@[simp] lemma proximalLimInf_self (f : X → X) (x : X) : proximalLimInf f x x = 0 := by
  simp [proximalLimInf_def]
lemma proximalLimInf_comm (f : X → X) (x y : X) : proximalLimInf f x y = proximalLimInf f y x := by
  simp only [proximalLimInf_def, edist_comm]

/-- Extended-real upper asymptotic iterate distance $\limsup_n \mathrm{edist}(f^n x, f^n y)$. -/
noncomputable def asymptoticLimSup (f : X → X) (x y : X) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦ edist (f^[n] x) (f^[n] y)) Filter.atTop
lemma asymptoticLimSup_def (f : X → X) (x y : X) :
    asymptoticLimSup f x y =
      Filter.limsup (fun n : ℕ ↦ edist (f^[n] x) (f^[n] y)) Filter.atTop := rfl
@[simp] lemma asymptoticLimSup_self (f : X → X) (x : X) : asymptoticLimSup f x x = 0 := by
  simp [asymptoticLimSup_def]
lemma asymptoticLimSup_comm (f : X → X) (x y : X) :
    asymptoticLimSup f x y = asymptoticLimSup f y x := by
  simp only [asymptoticLimSup_def, edist_comm]
/-- On `ℝ≥0∞`, `proximalLimInf` never exceeds `asymptoticLimSup`. -/
theorem proximalLimInf_le_asymptoticLimSup (f : X → X) (x y : X) :
    proximalLimInf f x y ≤ asymptoticLimSup f x y := Filter.liminf_le_limsup

/-- Extended-real Cesàro average $\frac{1}{n}\sum_{j=1}^n \mathrm{edist}(f^j x, f^j y)$. -/
noncomputable def meanCesaroEdist (f : X → X) (x y : X) (n : ℕ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.Icc 1 n, edist (f^[j] x) (f^[j] y)) / (n : ℝ≥0∞)
lemma meanCesaroEdist_def (f : X → X) (x y : X) (n : ℕ) :
    meanCesaroEdist f x y n =
      (∑ j ∈ Finset.Icc 1 n, edist (f^[j] x) (f^[j] y)) / (n : ℝ≥0∞) := rfl
@[simp, grind =] lemma meanCesaroEdist_zero (f : X → X) (x y : X) :
    meanCesaroEdist f x y 0 = 0 := by simp [meanCesaroEdist_def]
@[simp] lemma meanCesaroEdist_self (f : X → X) (x : X) (n : ℕ) :
    meanCesaroEdist f x x n = 0 := by simp [meanCesaroEdist_def]
lemma meanCesaroEdist_comm (f : X → X) (x y : X) (n : ℕ) :
    meanCesaroEdist f x y n = meanCesaroEdist f y x n := by
  simp only [meanCesaroEdist_def, edist_comm]

/-- Extended-real lower Cesàro iterate distance. -/
noncomputable def meanLimInf (f : X → X) (x y : X) : ℝ≥0∞ :=
  Filter.liminf (meanCesaroEdist f x y) Filter.atTop
lemma meanLimInf_def (f : X → X) (x y : X) :
    meanLimInf f x y = Filter.liminf (meanCesaroEdist f x y) Filter.atTop := rfl
@[simp] lemma meanLimInf_self (f : X → X) (x : X) : meanLimInf f x x = 0 := by
  rw [meanLimInf_def, show meanCesaroEdist f x x = fun _ ↦ 0 from funext (meanCesaroEdist_self f x)]
  simp
lemma meanLimInf_comm (f : X → X) (x y : X) : meanLimInf f x y = meanLimInf f y x := by
  rw [meanLimInf_def, meanLimInf_def, funext (meanCesaroEdist_comm f x y)]

/-- Extended-real upper Cesàro iterate distance. -/
noncomputable def meanLimSup (f : X → X) (x y : X) : ℝ≥0∞ :=
  Filter.limsup (meanCesaroEdist f x y) Filter.atTop
lemma meanLimSup_def (f : X → X) (x y : X) :
    meanLimSup f x y = Filter.limsup (meanCesaroEdist f x y) Filter.atTop := rfl
@[simp] lemma meanLimSup_self (f : X → X) (x : X) : meanLimSup f x x = 0 := by
  rw [meanLimSup_def, show meanCesaroEdist f x x = fun _ ↦ 0 from funext (meanCesaroEdist_self f x)]
  simp
lemma meanLimSup_comm (f : X → X) (x y : X) : meanLimSup f x y = meanLimSup f y x := by
  rw [meanLimSup_def, meanLimSup_def, funext (meanCesaroEdist_comm f x y)]
/-- On `ℝ≥0∞`, `meanLimInf` never exceeds `meanLimSup`. -/
theorem meanLimInf_le_meanLimSup (f : X → X) (x y : X) :
    meanLimInf f x y ≤ meanLimSup f x y := Filter.liminf_le_limsup

private lemma liminf_ennreal_ofReal_eq_zero_iff {u : ℕ → ℝ≥0∞} {v : ℕ → ℝ}
    (hv : ∀ᶠ n in Filter.atTop, 0 ≤ v n ∧ u n = ENNReal.ofReal (v n)) :
    Filter.liminf u Filter.atTop = 0 ↔ ∀ δ > 0, ∃ᶠ n : ℕ in Filter.atTop, v n < δ := by
  constructor
  · intro h0 δ hδ
    have hlt : Filter.liminf u Filter.atTop < ENNReal.ofReal δ := h0 ▸ ENNReal.ofReal_pos.mpr hδ
    refine ((Filter.frequently_lt_of_liminf_lt (h := hlt)).and_eventually hv).mono ?_
    rintro n ⟨hn, _, hun⟩; rw [hun] at hn; exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hn
  · intro hfreq; by_contra hne
    have hbound : ∀ δ > 0, Filter.liminf u Filter.atTop ≤ ENNReal.ofReal δ := fun δ hδ ↦
      Filter.liminf_le_of_frequently_le (((hfreq δ hδ).and_eventually hv).mono
        fun n ⟨hvn, _, hun⟩ ↦ hun ▸ ENNReal.ofReal_le_ofReal hvn.le)
    have hne_top : Filter.liminf u Filter.atTop ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 zero_lt_one)
    have hc_pos : 0 < (Filter.liminf u Filter.atTop).toReal := ENNReal.toReal_pos hne hne_top
    have hle := hbound ((Filter.liminf u Filter.atTop).toReal / 2) (half_pos hc_pos)
    conv_lhs at hle => rw [← ENNReal.ofReal_toReal hne_top]
    have hc_le := (ENNReal.ofReal_le_ofReal_iff (half_pos hc_pos).le).mp hle
    linarith

private lemma ofReal_le_limsup_ennreal_ofReal_iff {u : ℕ → ℝ≥0∞} {v : ℕ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hv : ∀ᶠ n in Filter.atTop, 0 ≤ v n ∧ u n = ENNReal.ofReal (v n)) :
    ENNReal.ofReal ε ≤ Filter.limsup u Filter.atTop ↔
      ∀ δ < ε, ∃ᶠ n : ℕ in Filter.atTop, δ < v n := by
  constructor
  · intro hle δ hδε
    rcases lt_or_ge δ 0 with hδ0 | hδ0
    · exact (hv.mono fun _ hn ↦ lt_of_lt_of_le hδ0 hn.1).frequently
    · have hlt : ENNReal.ofReal δ < Filter.limsup u Filter.atTop :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ0).mpr hδε) hle
      refine ((Filter.frequently_lt_of_lt_limsup (h := hlt)).and_eventually hv).mono ?_
      rintro n ⟨hn, _, hun⟩; rw [hun] at hn
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ0).mp hn
  · intro hfreq
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp
    · by_contra! hlt
      have hne_top : Filter.limsup u Filter.atTop ≠ ⊤ := ne_top_of_lt hlt
      set c : ℝ := (Filter.limsup u Filter.atTop).toReal
      have hc_lt : c < ε := by
        have hlt' := hlt; rw [← ENNReal.ofReal_toReal hne_top] at hlt'
        exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp hlt'
      have hδ_pos : 0 < (c + ε) / 2 := by
        linarith [ENNReal.toReal_nonneg (a := Filter.limsup u Filter.atTop)]
      have hc_δ : Filter.limsup u Filter.atTop < ENNReal.ofReal ((c + ε) / 2) := by
        rw [← ENNReal.ofReal_toReal hne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (by linarith)
      obtain ⟨n, hgt, hlt_n, _, hun⟩ := ((hfreq ((c + ε) / 2) (by linarith)).and_eventually
        ((Filter.eventually_lt_of_limsup_lt hc_δ).and hv)).exists
      rw [hun] at hlt_n
      have hle_n := (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hlt_n; linarith

/-- Metric characterization of `proximalLimInf f x y = 0`. -/
theorem proximalLimInf_eq_zero_iff {f : X → X} {x y : X} :
    proximalLimInf f x y = 0 ↔
      ∀ δ > 0, ∃ᶠ n : ℕ in Filter.atTop, dist (f^[n] x) (f^[n] y) < δ :=
  liminf_ennreal_ofReal_eq_zero_iff
    (Filter.Eventually.of_forall fun n ↦ ⟨dist_nonneg, edist_dist (f^[n] x) (f^[n] y)⟩)

/-- Metric characterization of `ENNReal.ofReal ε ≤ asymptoticLimSup f x y` for
$\varepsilon \ge 0$. -/
theorem ofReal_le_asymptoticLimSup_iff {f : X → X} {x y : X} {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal ε ≤ asymptoticLimSup f x y ↔
      ∀ δ < ε, ∃ᶠ n : ℕ in Filter.atTop, δ < dist (f^[n] x) (f^[n] y) :=
  ofReal_le_limsup_ennreal_ofReal_iff hε
    (Filter.Eventually.of_forall fun n ↦ ⟨dist_nonneg, edist_dist (f^[n] x) (f^[n] y)⟩)

/-- Metric characterization of positive `asymptoticLimSup`. -/
theorem pos_asymptoticLimSup_iff {f : X → X} {x y : X} :
    0 < asymptoticLimSup f x y ↔
      ∃ δ > 0, ∃ᶠ n : ℕ in Filter.atTop, δ ≤ dist (f^[n] x) (f^[n] y) := by
  constructor
  · intro hpos
    let m : ℝ≥0∞ := min (asymptoticLimSup f x y) 1
    have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have htr_pos : 0 < m.toReal := ENNReal.toReal_pos (lt_min hpos zero_lt_one).ne' hm_ne_top
    have hle : ENNReal.ofReal m.toReal ≤ asymptoticLimSup f x y :=
      (ENNReal.ofReal_toReal hm_ne_top).symm ▸ min_le_left _ _
    have hfreq := (ofReal_le_asymptoticLimSup_iff htr_pos.le).mp hle (m.toReal / 2)
      (half_lt_self htr_pos)
    exact ⟨m.toReal / 2, half_pos htr_pos, hfreq.mono fun _ hn ↦ hn.le⟩
  · rintro ⟨δ, hδ, hfreq⟩
    have hle : ENNReal.ofReal δ ≤ asymptoticLimSup f x y :=
      Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn ↦
        edist_dist (f^[n] x) (f^[n] y) ▸ ENNReal.ofReal_le_ofReal hn)
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) hle

/-- For $n \ge 1$, `meanCesaroEdist f x y n` equals `ENNReal.ofReal` of the real Cesàro average. -/
theorem meanCesaroEdist_eq_ofReal {f : X → X} {x y : X} {n : ℕ} (hn : 1 ≤ n) :
    meanCesaroEdist f x y n =
      ENNReal.ofReal ((∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)) / (n : ℝ)) := by
  rw [meanCesaroEdist_def, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
  simp only [edist_dist]

private lemma eventually_meanCesaroEdist_eq_ofReal (f : X → X) (x y : X) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ (∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)) / (n : ℝ) ∧
        meanCesaroEdist f x y n =
          ENNReal.ofReal ((∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)) / (n : ℝ)) :=
  (Filter.eventually_ge_atTop 1).mono fun _ hn ↦
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg _),
      meanCesaroEdist_eq_ofReal hn⟩

/-- Metric characterization of `meanLimInf f x y = 0`. -/
theorem meanLimInf_eq_zero_iff {f : X → X} {x y : X} :
    meanLimInf f x y = 0 ↔
      ∀ δ > 0, ∃ᶠ n : ℕ in Filter.atTop,
        1 ≤ n ∧ (∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)) / (n : ℝ) < δ := by
  rw [meanLimInf_def,
    liminf_ennreal_ofReal_eq_zero_iff (eventually_meanCesaroEdist_eq_ofReal f x y)]
  exact ⟨fun h δ hδ ↦ ((h δ hδ).and_eventually (Filter.eventually_ge_atTop 1)).mono
    fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun h δ hδ ↦ (h δ hδ).mono fun _ hn ↦ hn.2⟩

/-- Metric characterization of `ENNReal.ofReal ε ≤ meanLimSup f x y` for $\varepsilon \ge 0$. -/
theorem ofReal_le_meanLimSup_iff {f : X → X} {x y : X} {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal ε ≤ meanLimSup f x y ↔
      ∀ δ < ε, ∃ᶠ n : ℕ in Filter.atTop,
        1 ≤ n ∧ δ < (∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)) / (n : ℝ) := by
  rw [meanLimSup_def,
    ofReal_le_limsup_ennreal_ofReal_iff hε (eventually_meanCesaroEdist_eq_ofReal f x y)]
  exact ⟨fun h δ hδ ↦ ((h δ hδ).and_eventually (Filter.eventually_ge_atTop 1)).mono
    fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun h δ hδ ↦ (h δ hδ).mono fun _ hn ↦ hn.2⟩

/-- Metric characterization of positive `meanLimSup`. -/
theorem pos_meanLimSup_iff {f : X → X} {x y : X} :
    0 < meanLimSup f x y ↔
      ∃ δ > 0, ∃ᶠ n : ℕ in Filter.atTop,
        1 ≤ n ∧ δ ≤ (∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y)) / (n : ℝ) := by
  constructor
  · intro hpos
    let m : ℝ≥0∞ := min (meanLimSup f x y) 1
    have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have htr_pos : 0 < m.toReal := ENNReal.toReal_pos (lt_min hpos zero_lt_one).ne' hm_ne_top
    have hle : ENNReal.ofReal m.toReal ≤ meanLimSup f x y :=
      (ENNReal.ofReal_toReal hm_ne_top).symm ▸ min_le_left _ _
    have hfreq := (ofReal_le_meanLimSup_iff htr_pos.le).mp hle (m.toReal / 2)
      (half_lt_self htr_pos)
    exact ⟨m.toReal / 2, half_pos htr_pos, hfreq.mono fun _ hn ↦ ⟨hn.1, hn.2.le⟩⟩
  · rintro ⟨δ, hδ, hfreq⟩
    have hle : ENNReal.ofReal δ ≤ meanLimSup f x y := by
      refine Filter.le_limsup_of_frequently_le (hfreq.mono fun n ⟨hn1, hn⟩ ↦ ?_)
      rw [meanCesaroEdist_eq_ofReal hn1]
      exact ENNReal.ofReal_le_ofReal hn
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) hle

/-- Super-multiplicativity of lower limits under Cesàro averaging. -/
theorem proximalLimInf_le_meanLimInf (f : X → X) (x y : X) :
    proximalLimInf f x y ≤ meanLimInf f x y := by
  by_contra! hlt
  have hne_top : meanLimInf f x y ≠ ⊤ := ne_top_of_lt hlt
  set b : ℝ := (meanLimInf f x y).toReal
  have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
  obtain ⟨r, hr_gt, hr_lt⟩ :
      ∃ r : ℝ, b < r ∧ ENNReal.ofReal r < proximalLimInf f x y := by
    by_cases htop : proximalLimInf f x y = ⊤
    · exact ⟨b + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    · set a : ℝ := (proximalLimInf f x y).toReal
      have ha_pos : 0 < a := ENNReal.toReal_pos (pos_of_gt hlt).ne' htop
      have hlt' := hlt
      rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_toReal htop] at hlt'
      have ha_gt := (ENNReal.ofReal_lt_ofReal_iff ha_pos).mp hlt'
      exact ⟨(b + a) / 2, by linarith,
        (ENNReal.ofReal_toReal htop).symm ▸ (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr (by linarith)⟩
  have hr_pos : 0 < r := by linarith
  have hev_gt : ∀ᶠ j : ℕ in Filter.atTop, ENNReal.ofReal r < edist (f^[j] x) (f^[j] y) := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    exact not_le_of_gt hr_lt
      (Filter.liminf_le_of_frequently_le (hnot.mono fun _ hj ↦ le_of_not_gt hj))
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hev_gt
  let J : ℕ := max J₀ 1
  have hJ1 : 1 ≤ J := le_max_right _ _
  have herr : Filter.Tendsto (fun n : ℕ ↦ ((J : ℝ) * r) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat ((J : ℝ) * r)
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop,
      ENNReal.ofReal ((b + r) / 2) ≤ meanCesaroEdist f x y n := by
    filter_upwards [Filter.eventually_ge_atTop J,
      herr.eventually (gt_mem_nhds (by linarith : 0 < r - (b + r) / 2))] with n hn hsmall
    have hn1 : 1 ≤ n := le_trans hJ1 hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [meanCesaroEdist_eq_ofReal hn1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum : ((n + 1 - J : ℕ) : ℝ) * r ≤ ∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y) := by
      calc ((n + 1 - J : ℕ) : ℝ) * r
          = ∑ _j ∈ Finset.Icc J n, r := by simp [Nat.card_Icc]
        _ ≤ ∑ j ∈ Finset.Icc J n, dist (f^[j] x) (f^[j] y) := Finset.sum_le_sum fun j hj ↦ by
            have hed := hJ₀ j (le_trans (le_max_left _ _) (Finset.mem_Icc.mp hj).1)
            exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr_pos.le).mp
              (edist_dist (f^[j] x) (f^[j] y) ▸ hed)).le
        _ ≤ ∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hJ1 le_rfl)
              fun _ _ _ ↦ dist_nonneg
    have hcast : (n : ℝ) - (J : ℝ) ≤ ((n + 1 - J : ℕ) : ℝ) := by
      have h1 : J ≤ n + 1 := by omega
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]; linarith
    have hsum' := le_trans (mul_le_mul_of_nonneg_right hcast hr_pos.le) hsum
    rw [le_div_iff₀ hn_pos]
    have hmul_lt := (div_lt_iff₀ hn_pos).mp hsmall
    linarith
  have hle_liminf : ENNReal.ofReal ((b + r) / 2) ≤ meanLimInf f x y :=
    Filter.le_liminf_of_le (h := hev_le)
  conv_rhs at hle_liminf => rw [← ENNReal.ofReal_toReal hne_top]
  have hb_ge := (ENNReal.ofReal_le_ofReal_iff hb_nonneg).mp hle_liminf
  linarith

/-- Sub-multiplicativity of upper limits under Cesàro averaging. -/
theorem meanLimSup_le_asymptoticLimSup (f : X → X) (x y : X) :
    meanLimSup f x y ≤ asymptoticLimSup f x y := by
  by_cases htop : asymptoticLimSup f x y = ⊤
  · exact htop ▸ le_top
  · set c : ℝ := (asymptoticLimSup f x y).toReal
    have hc_eq : asymptoticLimSup f x y = ENNReal.ofReal c := (ENNReal.ofReal_toReal htop).symm
    have hbound : ∀ ε > 0, meanLimSup f x y ≤ ENNReal.ofReal (c + ε) := fun ε hε_pos ↦ by
      have hlt_sup : asymptoticLimSup f x y < ENNReal.ofReal (c + ε / 2) :=
        hc_eq ▸ (ENNReal.ofReal_lt_ofReal_iff
          (by linarith [ENNReal.toReal_nonneg (a := asymptoticLimSup f x y)])).mpr (by linarith)
      obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt_sup)
      let J : ℕ := max J₀ 1
      let M : ℝ := ∑ j ∈ Finset.Icc 1 J, dist (f^[j] x) (f^[j] y)
      have herr : Filter.Tendsto (fun n : ℕ ↦ M / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat M
      refine Filter.limsup_le_of_le (h := ?_)
      filter_upwards [Filter.eventually_ge_atTop J,
        herr.eventually (gt_mem_nhds (half_pos hε_pos))] with n hn hsmall
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      rw [meanCesaroEdist_eq_ofReal hn1]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun j ↦ j ≤ J)
        (fun j ↦ dist (f^[j] x) (f^[j] y))).symm
      have hfilt1 : (Finset.Icc 1 n).filter (fun j ↦ j ≤ J) = Finset.Icc 1 J := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hsum2 : ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ ¬ j ≤ J), dist (f^[j] x) (f^[j] y) ≤
          (n : ℝ) * (c + ε / 2) := by
        calc ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ ¬ j ≤ J), dist (f^[j] x) (f^[j] y)
            ≤ ∑ _j ∈ (Finset.Icc 1 n).filter (fun j ↦ ¬ j ≤ J), (c + ε / 2) :=
              Finset.sum_le_sum fun j hj ↦ by
                have hgtJ : ¬ j ≤ J := (Finset.mem_filter.mp hj).2
                have hj' : J₀ ≤ j := le_trans (le_max_left J₀ 1) (by omega)
                have hed := edist_dist (f^[j] x) (f^[j] y) ▸ hJ₀ j hj'
                exact ((ENNReal.ofReal_lt_ofReal_iff
                  (by linarith [ENNReal.toReal_nonneg (a := asymptoticLimSup f x y)])).mp hed).le
          _ = (((Finset.Icc 1 n).filter (fun j ↦ ¬ j ≤ J)).card : ℝ) * (c + ε / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (c + ε / 2) := by
              refine mul_le_mul_of_nonneg_right ?_
                (by linarith [ENNReal.toReal_nonneg (a := asymptoticLimSup f x y)])
              exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc]))
      have htot : ∑ j ∈ Finset.Icc 1 n, dist (f^[j] x) (f^[j] y) ≤
          M + (n : ℝ) * (c + ε / 2) := by rw [hsplit, hfilt1]; linarith
      have hdiv := div_le_div_of_nonneg_right htot hn_pos.le
      rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
      linarith
    have hm_ne_top : meanLimSup f x y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 zero_lt_one)
    rw [hc_eq, ← ENNReal.ofReal_toReal hm_ne_top]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    have hle := hbound (ε / 2) (half_pos hε)
    conv_lhs at hle => rw [← ENNReal.ofReal_toReal hm_ne_top]
    have htr := (ENNReal.ofReal_le_ofReal_iff
      (by linarith [ENNReal.toReal_nonneg (a := asymptoticLimSup f x y)])).mp hle
    linarith

end AsymptoticFunctionals

section NaturalDensityAndDistFun

/-- Lower natural density $\underline{d}(A) = \liminf_n |A \cap \{1, \dots, n\}| / n$. -/
noncomputable def lowerNaturalDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ (Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) Filter.atTop
lemma lowerNaturalDensity_def (A : Set ℕ) : lowerNaturalDensity A =
    Filter.liminf (fun n : ℕ ↦ (Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) Filter.atTop := rfl
/-- Explicit lower-boundedness guard for `Filter.liminf` defining `lowerNaturalDensity`. -/
theorem isBoundedUnder_ge_prefixCardIcc_div (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) :=
  Dynamics.isBoundedUnder_ge_prefixCardIcc_div_comp A id
/-- Explicit coboundedness guard for `Filter.liminf` defining `lowerNaturalDensity`. -/
theorem isCoboundedUnder_ge_prefixCardIcc_div (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) :=
  Dynamics.isCoboundedUnder_ge_prefixCardIcc_div_comp A id
/-- Lower natural density is nonnegative. -/
theorem lowerNaturalDensity_nonneg (A : Set ℕ) : 0 ≤ lowerNaturalDensity A :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_prefixCardIcc_div A)
    (Filter.Eventually.of_forall (Dynamics.prefixCardIcc_div_nonneg A))
/-- Lower natural density never exceeds upper natural density. -/
theorem lowerNaturalDensity_le_upperNaturalDensity (A : Set ℕ) :
    lowerNaturalDensity A ≤ Dynamics.upperNaturalDensity A :=
  Filter.liminf_le_limsup (Dynamics.isBoundedUnder_prefixCardIcc_div A)
    (isBoundedUnder_ge_prefixCardIcc_div A)
/-- Lower natural density is at most $1$. -/
theorem lowerNaturalDensity_le_one (A : Set ℕ) : lowerNaturalDensity A ≤ 1 :=
  (lowerNaturalDensity_le_upperNaturalDensity A).trans (Dynamics.upperNaturalDensity_le_one A)
@[simp] theorem lowerNaturalDensity_empty : lowerNaturalDensity ∅ = 0 := by
  simp [lowerNaturalDensity_def]
@[simp] theorem lowerNaturalDensity_univ : lowerNaturalDensity Set.univ = 1 := by
  rw [lowerNaturalDensity_def, Filter.liminf_congr ((Filter.eventually_ge_atTop 1).mono fun n hn ↦
    by rw [Dynamics.prefixCardIcc_univ, div_self (Nat.cast_pos.mpr hn).ne']), Filter.liminf_const]
/-- Monotonicity of lower natural density under set inclusion. -/
theorem lowerNaturalDensity_mono {A B : Set ℕ} (h : A ⊆ B) :
    lowerNaturalDensity A ≤ lowerNaturalDensity B :=
  Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Dynamics.prefixCardIcc_mono h n)) (Nat.cast_nonneg n))
    (isBoundedUnder_ge_prefixCardIcc_div A) (isCoboundedUnder_ge_prefixCardIcc_div B)
@[scoped simp] lemma prefixCardIcc_inter_Ici_one (A : Set ℕ) (n : ℕ) :
    Dynamics.prefixCardIcc (A ∩ Set.Ici 1) n = Dynamics.prefixCardIcc A n := by
  rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
  congr 1; ext k; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]; tauto
@[simp] theorem lowerNaturalDensity_inter_Ici_one (A : Set ℕ) :
    lowerNaturalDensity (A ∩ Set.Ici 1) = lowerNaturalDensity A := by
  simp only [lowerNaturalDensity_def, prefixCardIcc_inter_Ici_one]
@[scoped simp] theorem upperNaturalDensity_inter_Ici_one (A : Set ℕ) :
    Dynamics.upperNaturalDensity (A ∩ Set.Ici 1) = Dynamics.upperNaturalDensity A := by
  simp only [Dynamics.upperNaturalDensity_def, prefixCardIcc_inter_Ici_one]
@[simp] theorem lowerNaturalDensity_Ici_one : lowerNaturalDensity (Set.Ici 1) = 1 := by
  rw [← Set.univ_inter (Set.Ici 1), lowerNaturalDensity_inter_Ici_one, lowerNaturalDensity_univ]
@[scoped simp] theorem upperNaturalDensity_Ici_one :
    Dynamics.upperNaturalDensity (Set.Ici 1) = 1 := by
  rw [← Set.univ_inter (Set.Ici 1), upperNaturalDensity_inter_Ici_one,
    Dynamics.upperNaturalDensity_univ]

/-- Complementary subsets on $\{j \ge 1\}$ partition $\{1, \dots, n\}$. -/
theorem prefixCardIcc_add_prefixCardIcc_Ici_one_diff (A : Set ℕ) (n : ℕ) :
    Dynamics.prefixCardIcc A n + Dynamics.prefixCardIcc (Set.Ici 1 \ A) n = n := by
  have hdisj : Disjoint (A ∩ Set.Icc 1 n) ((Set.Ici 1 \ A) ∩ Set.Icc 1 n) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_sdiff_self_right
  have hunion : (A ∩ Set.Icc 1 n) ∪ ((Set.Ici 1 \ A) ∩ Set.Icc 1 n) = Set.Icc 1 n := by
    ext k; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Icc, Set.mem_sdiff, Set.mem_Ici]
    tauto
  rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def,
    ← Set.ncard_union_eq hdisj ((Set.finite_Icc 1 n).subset Set.inter_subset_right)
      ((Set.finite_Icc 1 n).subset Set.inter_subset_right),
    hunion, ← Set.univ_inter (Set.Icc 1 n), ← Dynamics.prefixCardIcc_def,
    Dynamics.prefixCardIcc_univ]

private lemma limsup_one_sub_eq_one_sub_liminf {u : ℕ → ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (hu1 : ∀ n, u n ≤ 1) :
    Filter.limsup (fun n ↦ 1 - u n) Filter.atTop = 1 - Filter.liminf u Filter.atTop := by
  have hbu : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u := Filter.isBoundedUnder_of ⟨0, hu0⟩
  have hcu : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_ge_of_le Filter.atTop hu1
  have hb1 : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ 1 - u n) :=
    Filter.isBoundedUnder_of ⟨1, fun n ↦ by linarith [hu0 n]⟩
  have hc1 : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ 1 - u n) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun n ↦ sub_nonneg.mpr (hu1 n)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in Filter.atTop, Filter.liminf u Filter.atTop - ε / 2 ≤ u n := by
      by_contra hnot; rw [Filter.not_eventually] at hnot
      have hle := Filter.liminf_le_of_frequently_le (hnot.mono fun _ hn ↦ le_of_not_ge hn) hbu
      linarith
    have hle : Filter.limsup (fun n ↦ 1 - u n) Filter.atTop ≤
        1 - Filter.liminf u Filter.atTop + ε / 2 :=
      Filter.limsup_le_of_le hc1 (hev.mono fun _ hn ↦ by linarith)
    linarith
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hfreq := Filter.frequently_lt_of_liminf_lt (h := lt_add_of_pos_right _ (half_pos hε)) hcu
    have hle : 1 - Filter.liminf u Filter.atTop - ε / 2 ≤
        Filter.limsup (fun n ↦ 1 - u n) Filter.atTop :=
      Filter.le_limsup_of_frequently_le (hfreq.mono fun _ hn ↦ by linarith) hb1
    linarith

/-- Complement duality $\overline{d}(\mathbb{N}_{\ge 1} \setminus A) = 1 - \underline{d}(A)$. -/
theorem upperNaturalDensity_Ici_one_diff (A : Set ℕ) :
    Dynamics.upperNaturalDensity (Set.Ici 1 \ A) = 1 - lowerNaturalDensity A := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (Dynamics.prefixCardIcc (Set.Ici 1 \ A) n : ℝ) / (n : ℝ) =
        1 - (Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ) :=
    (Filter.eventually_ge_atTop 1).mono fun n hn ↦ by
      have hsum : (Dynamics.prefixCardIcc A n : ℝ) +
          (Dynamics.prefixCardIcc (Set.Ici 1 \ A) n : ℝ) = n := by
        exact_mod_cast prefixCardIcc_add_prefixCardIcc_Ici_one_diff A n
      rw [eq_sub_iff_add_eq, ← add_div, add_comm, hsum, div_self (Nat.cast_pos.mpr hn).ne']
  rw [Dynamics.upperNaturalDensity_def, Filter.limsup_congr hev, lowerNaturalDensity_def,
    limsup_one_sub_eq_one_sub_liminf (Dynamics.prefixCardIcc_div_nonneg A)
      (Dynamics.prefixCardIcc_div_le_one A)]

/-- Complement duality $\underline{d}(\mathbb{N}_{\ge 1} \setminus A) = 1 - \overline{d}(A)$. -/
theorem lowerNaturalDensity_Ici_one_diff (A : Set ℕ) :
    lowerNaturalDensity (Set.Ici 1 \ A) = 1 - Dynamics.upperNaturalDensity A := by
  have hdiff : Set.Ici 1 \ (Set.Ici 1 \ A) = A ∩ Set.Ici 1 := by
    ext k; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_inter_iff]; tauto
  have h := upperNaturalDensity_Ici_one_diff (Set.Ici 1 \ A)
  rw [hdiff, upperNaturalDensity_inter_Ici_one] at h; linarith

variable {X : Type*} [MetricSpace X]

/-- Lower distributional function $\Phi_{(x,y)}(\delta)$. -/
noncomputable def lowerDistFun (f : X → X) (x y : X) (δ : ℝ) : ℝ :=
  lowerNaturalDensity {j : ℕ | 1 ≤ j ∧ dist (f^[j] x) (f^[j] y) < δ}
lemma lowerDistFun_def (f : X → X) (x y : X) (δ : ℝ) : lowerDistFun f x y δ =
    lowerNaturalDensity {j : ℕ | 1 ≤ j ∧ dist (f^[j] x) (f^[j] y) < δ} := rfl
/-- Upper distributional function $\Phi^*_{(x,y)}(\delta)$. -/
noncomputable def upperDistFun (f : X → X) (x y : X) (δ : ℝ) : ℝ :=
  Dynamics.upperNaturalDensity {j : ℕ | 1 ≤ j ∧ dist (f^[j] x) (f^[j] y) < δ}
lemma upperDistFun_def (f : X → X) (x y : X) (δ : ℝ) : upperDistFun f x y δ =
    Dynamics.upperNaturalDensity {j : ℕ | 1 ≤ j ∧ dist (f^[j] x) (f^[j] y) < δ} := rfl
lemma lowerDistFun_comm (f : X → X) (x y : X) (δ : ℝ) :
    lowerDistFun f x y δ = lowerDistFun f y x δ := by simp only [lowerDistFun_def, dist_comm]
lemma upperDistFun_comm (f : X → X) (x y : X) (δ : ℝ) :
    upperDistFun f x y δ = upperDistFun f y x δ := by simp only [upperDistFun_def, dist_comm]
lemma lowerDistFun_self_of_pos (f : X → X) (x : X) {δ : ℝ} (hδ : 0 < δ) :
    lowerDistFun f x x δ = 1 := by
  rw [lowerDistFun_def, show {j : ℕ | 1 ≤ j ∧ dist (f^[j] x) (f^[j] x) < δ} = Set.Ici 1 from by
    ext j; simp [hδ], lowerNaturalDensity_Ici_one]
lemma upperDistFun_self_of_pos (f : X → X) (x : X) {δ : ℝ} (hδ : 0 < δ) :
    upperDistFun f x x δ = 1 := by
  rw [upperDistFun_def, show {j : ℕ | 1 ≤ j ∧ dist (f^[j] x) (f^[j] x) < δ} = Set.Ici 1 from by
    ext j; simp [hδ], upperNaturalDensity_Ici_one]
/-- Nonnegativity of $\Phi_{(x,y)}(\delta)$. -/
theorem lowerDistFun_nonneg (f : X → X) (x y : X) (δ : ℝ) : 0 ≤ lowerDistFun f x y δ :=
  lowerNaturalDensity_nonneg _
/-- Pointwise dominance $\Phi_{(x,y)}(\delta) \le \Phi^*_{(x,y)}(\delta)$. -/
theorem lowerDistFun_le_upperDistFun (f : X → X) (x y : X) (δ : ℝ) :
    lowerDistFun f x y δ ≤ upperDistFun f x y δ := lowerNaturalDensity_le_upperNaturalDensity _
/-- Nonnegativity of $\Phi^*_{(x,y)}(\delta)$. -/
theorem upperDistFun_nonneg (f : X → X) (x y : X) (δ : ℝ) : 0 ≤ upperDistFun f x y δ :=
  Dynamics.upperNaturalDensity_nonneg _
/-- Unit upper bound $\Phi^*_{(x,y)}(\delta) \le 1$. -/
theorem upperDistFun_le_one (f : X → X) (x y : X) (δ : ℝ) : upperDistFun f x y δ ≤ 1 :=
  Dynamics.upperNaturalDensity_le_one _
/-- Unit upper bound $\Phi_{(x,y)}(\delta) \le 1$. -/
theorem lowerDistFun_le_one (f : X → X) (x y : X) (δ : ℝ) : lowerDistFun f x y δ ≤ 1 :=
  lowerNaturalDensity_le_one _
/-- Monotonicity of $\Phi_{(x,y)}$ in $\delta$. -/
theorem lowerDistFun_mono (f : X → X) (x y : X) : Monotone (lowerDistFun f x y) :=
  fun _ _ hle ↦ lowerNaturalDensity_mono fun _ ⟨hj1, hlt⟩ ↦ ⟨hj1, hlt.trans_le hle⟩
/-- Monotonicity of $\Phi^*_{(x,y)}$ in $\delta$. -/
theorem upperDistFun_mono (f : X → X) (x y : X) : Monotone (upperDistFun f x y) :=
  fun _ _ hle ↦ Dynamics.upperNaturalDensity_mono fun _ ⟨hj1, hlt⟩ ↦ ⟨hj1, hlt.trans_le hle⟩

private lemma ge_dist_eq_Ici_sdiff_lt_dist (f : X → X) (x y : X) (δ : ℝ) :
    {j : ℕ | 1 ≤ j ∧ δ ≤ dist (f^[j] x) (f^[j] y)} =
      Set.Ici 1 \ {j : ℕ | 1 ≤ j ∧ dist (f^[j] x) (f^[j] y) < δ} := by
  ext j; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Ici, not_and, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩⟩

/-- Complement identity relating upper density of $\delta$-separated iterates to $1 - \Phi$. -/
theorem upperNaturalDensity_ge_dist_eq_one_sub_lowerDistFun (f : X → X) (x y : X) (δ : ℝ) :
    Dynamics.upperNaturalDensity {j : ℕ | 1 ≤ j ∧ δ ≤ dist (f^[j] x) (f^[j] y)} =
      1 - lowerDistFun f x y δ := by
  rw [ge_dist_eq_Ici_sdiff_lt_dist, upperNaturalDensity_Ici_one_diff, lowerDistFun_def]
/-- Complement identity relating lower density of $\delta$-separated iterates to $1 - \Phi^*$. -/
theorem lowerNaturalDensity_ge_dist_eq_one_sub_upperDistFun (f : X → X) (x y : X) (δ : ℝ) :
    lowerNaturalDensity {j : ℕ | 1 ≤ j ∧ δ ≤ dist (f^[j] x) (f^[j] y)} =
      1 - upperDistFun f x y δ := by
  rw [ge_dist_eq_Ici_sdiff_lt_dist, lowerNaturalDensity_Ici_one_diff, upperDistFun_def]

end NaturalDensityAndDistFun

section ChaosPredicates

variable {X : Type*} [MetricSpace X]

/-- Li-Yorke $\varepsilon$-pair. -/
def IsLiYorkeModulusPair (f : X → X) (ε : ℝ) (x y : X) : Prop :=
  0 < ε ∧ proximalLimInf f x y = 0 ∧ ENNReal.ofReal ε ≤ asymptoticLimSup f x y
@[simp, grind =]
lemma isLiYorkeModulusPair_iff {f : X → X} {ε : ℝ} {x y : X} : IsLiYorkeModulusPair f ε x y ↔
    0 < ε ∧ proximalLimInf f x y = 0 ∧ ENNReal.ofReal ε ≤ asymptoticLimSup f x y := Iff.rfl
/-- Li-Yorke pair. -/
def IsLiYorkePair (f : X → X) (x y : X) : Prop :=
  proximalLimInf f x y = 0 ∧ 0 < asymptoticLimSup f x y
@[simp, grind =]
lemma isLiYorkePair_iff {f : X → X} {x y : X} :
    IsLiYorkePair f x y ↔ proximalLimInf f x y = 0 ∧ 0 < asymptoticLimSup f x y := Iff.rfl
/-- Equivalence between `IsLiYorkePair` and existence of an explicit modulus $\varepsilon > 0$. -/
theorem isLiYorkePair_iff_exists_modulus {f : X → X} {x y : X} :
    IsLiYorkePair f x y ↔ ∃ ε, IsLiYorkeModulusPair f ε x y := by
  constructor
  · rintro ⟨h0, hpos⟩
    let m : ℝ≥0∞ := min (asymptoticLimSup f x y) 1
    have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨m.toReal, ENNReal.toReal_pos (lt_min hpos zero_lt_one).ne' hm_ne_top, h0, ?_⟩
    rw [ENNReal.ofReal_toReal hm_ne_top]; exact min_le_left _ _
  · rintro ⟨ε, hε, h0, hle⟩; exact ⟨h0, lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε) hle⟩
/-- Li-Yorke scrambled set. -/
def IsLiYorkeScrambledSet (f : X → X) (S : Set X) : Prop := S.Pairwise (IsLiYorkePair f)
@[simp, grind =]
lemma isLiYorkeScrambledSet_iff {f : X → X} {S : Set X} :
    IsLiYorkeScrambledSet f S ↔ S.Pairwise (IsLiYorkePair f) := Iff.rfl
/-- Uniform Li-Yorke $\varepsilon$-scrambled set. -/
def IsUniformLiYorkeScrambledSet (f : X → X) (ε : ℝ) (S : Set X) : Prop :=
  0 < ε ∧ S.Pairwise (IsLiYorkeModulusPair f ε)
/-- Li-Yorke chaotic system. -/
def IsLiYorkeChaotic (f : X → X) : Prop := ∃ S : Set X, ¬ S.Countable ∧ IsLiYorkeScrambledSet f S
@[simp, grind =]
lemma isLiYorkeChaotic_iff {f : X → X} :
    IsLiYorkeChaotic f ↔ ∃ S : Set X, ¬ S.Countable ∧ IsLiYorkeScrambledSet f S := Iff.rfl
/-- Uniformly Li-Yorke chaotic system. -/
def IsUniformLiYorkeChaotic (f : X → X) : Prop :=
  ∃ ε : ℝ, ∃ S : Set X, ¬ S.Countable ∧ IsUniformLiYorkeScrambledSet f ε S

/-- Equivalence between `IsLiYorkePair` and `Dynamics.IsMetricLiYorkePair`. -/
theorem isLiYorkePair_iff_isMetricLiYorkePair {f : X → X} {x y : X} :
    IsLiYorkePair f x y ↔ Dynamics.IsMetricLiYorkePair f x y := by
  rw [isLiYorkePair_iff, proximalLimInf_eq_zero_iff, pos_asymptoticLimSup_iff,
    Dynamics.isMetricLiYorkePair_iff]
  simp only [Filter.frequently_atTop]

/-- Equivalence between `IsLiYorkeScrambledSet` and `Dynamics.IsScrambledSet`. -/
theorem isLiYorkeScrambledSet_iff_isScrambledSet {f : X → X} {S : Set X} :
    IsLiYorkeScrambledSet f S ↔ Dynamics.IsScrambledSet f S := by
  rw [isLiYorkeScrambledSet_iff, Dynamics.isScrambledSet_iff]
  exact ⟨fun h _ hx _ hy hne ↦ isLiYorkePair_iff_isMetricLiYorkePair.mp (h hx hy hne),
    fun h _ hx _ hy hne ↦ isLiYorkePair_iff_isMetricLiYorkePair.mpr (h hx hy hne)⟩

/-- Equivalence between `IsLiYorkeChaotic` and `Dynamics.IsLiYorkeChaoticOn f Set.univ`. -/
theorem isLiYorkeChaotic_iff_isLiYorkeChaoticOn_univ {f : X → X} :
    IsLiYorkeChaotic f ↔ Dynamics.IsLiYorkeChaoticOn f Set.univ := by
  rw [isLiYorkeChaotic_iff, Dynamics.isLiYorkeChaoticOn_iff]
  exact ⟨fun ⟨S, hcnt, hscr⟩ ↦
      ⟨S, Set.subset_univ S, hcnt, isLiYorkeScrambledSet_iff_isScrambledSet.mp hscr⟩,
    fun ⟨S, _, hcnt, hscr⟩ ↦
      ⟨S, hcnt, isLiYorkeScrambledSet_iff_isScrambledSet.mpr hscr⟩⟩

/-- Mean Li-Yorke $\varepsilon$-pair. -/
def IsMeanLiYorkeModulusPair (f : X → X) (ε : ℝ) (x y : X) : Prop :=
  0 < ε ∧ meanLimInf f x y = 0 ∧ ENNReal.ofReal ε ≤ meanLimSup f x y
@[simp, grind =]
lemma isMeanLiYorkeModulusPair_iff {f : X → X} {ε : ℝ} {x y : X} :
    IsMeanLiYorkeModulusPair f ε x y ↔
      0 < ε ∧ meanLimInf f x y = 0 ∧ ENNReal.ofReal ε ≤ meanLimSup f x y := Iff.rfl
/-- Mean Li-Yorke pair. -/
def IsMeanLiYorkePair (f : X → X) (x y : X) : Prop := meanLimInf f x y = 0 ∧ 0 < meanLimSup f x y
@[simp, grind =]
lemma isMeanLiYorkePair_iff {f : X → X} {x y : X} :
    IsMeanLiYorkePair f x y ↔ meanLimInf f x y = 0 ∧ 0 < meanLimSup f x y := Iff.rfl
/-- Equivalence between `IsMeanLiYorkePair` and existence of an explicit modulus
$\varepsilon > 0$. -/
theorem isMeanLiYorkePair_iff_exists_modulus {f : X → X} {x y : X} :
    IsMeanLiYorkePair f x y ↔ ∃ ε, IsMeanLiYorkeModulusPair f ε x y := by
  constructor
  · rintro ⟨h0, hpos⟩
    let m : ℝ≥0∞ := min (meanLimSup f x y) 1
    have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨m.toReal, ENNReal.toReal_pos (lt_min hpos zero_lt_one).ne' hm_ne_top, h0, ?_⟩
    rw [ENNReal.ofReal_toReal hm_ne_top]; exact min_le_left _ _
  · rintro ⟨ε, hε, h0, hle⟩; exact ⟨h0, lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε) hle⟩
/-- Mean Li-Yorke scrambled set. -/
def IsMeanLiYorkeScrambledSet (f : X → X) (S : Set X) : Prop := S.Pairwise (IsMeanLiYorkePair f)
/-- Uniform mean Li-Yorke $\varepsilon$-scrambled set. -/
def IsUniformMeanLiYorkeScrambledSet (f : X → X) (ε : ℝ) (S : Set X) : Prop :=
  0 < ε ∧ S.Pairwise (IsMeanLiYorkeModulusPair f ε)
/-- Mean Li-Yorke chaotic system. -/
def IsMeanLiYorkeChaotic (f : X → X) : Prop :=
  ∃ S : Set X, ¬ S.Countable ∧ IsMeanLiYorkeScrambledSet f S
/-- Uniformly mean Li-Yorke chaotic system. -/
def IsUniformMeanLiYorkeChaotic (f : X → X) : Prop :=
  ∃ ε : ℝ, ∃ S : Set X, ¬ S.Countable ∧ IsUniformMeanLiYorkeScrambledSet f ε S

/-- Distributional $\varepsilon$-pair of type 1. -/
def IsDC1ModulusPair (f : X → X) (ε : ℝ) (x y : X) : Prop :=
  0 < ε ∧ lowerDistFun f x y ε = 0 ∧ ∀ δ > 0, upperDistFun f x y δ = 1
@[simp, grind =]
lemma isDC1ModulusPair_iff {f : X → X} {ε : ℝ} {x y : X} : IsDC1ModulusPair f ε x y ↔
    0 < ε ∧ lowerDistFun f x y ε = 0 ∧ ∀ δ > 0, upperDistFun f x y δ = 1 := Iff.rfl
/-- Distributional pair of type 1. -/
def IsDC1Pair (f : X → X) (x y : X) : Prop := ∃ ε, IsDC1ModulusPair f ε x y
@[simp, grind =]
lemma isDC1Pair_iff {f : X → X} {x y : X} :
    IsDC1Pair f x y ↔ ∃ ε, IsDC1ModulusPair f ε x y := Iff.rfl
/-- D1 scrambled set. -/
def IsDC1ScrambledSet (f : X → X) (S : Set X) : Prop := S.Pairwise (IsDC1Pair f)
/-- D1 $\varepsilon$-scrambled set. -/
def IsUniformDC1ScrambledSet (f : X → X) (ε : ℝ) (S : Set X) : Prop :=
  0 < ε ∧ S.Pairwise (IsDC1ModulusPair f ε)
/-- Distributionally chaotic system of type 1. -/
def IsDC1Chaotic (f : X → X) : Prop := ∃ S : Set X, ¬ S.Countable ∧ IsDC1ScrambledSet f S
/-- Uniformly distributionally chaotic system of type 1. -/
def IsUniformDC1Chaotic (f : X → X) : Prop :=
  ∃ ε : ℝ, ∃ S : Set X, ¬ S.Countable ∧ IsUniformDC1ScrambledSet f ε S

/-- Distributional pair of type $1\frac{1}{2}$. -/
def IsDC1HalfPair (f : X → X) (x y : X) : Prop :=
  Filter.Tendsto (lowerDistFun f x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ δ > 0, upperDistFun f x y δ = 1
@[simp, grind =]
lemma isDC1HalfPair_iff {f : X → X} {x y : X} : IsDC1HalfPair f x y ↔
    Filter.Tendsto (lowerDistFun f x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ δ > 0, upperDistFun f x y δ = 1 := Iff.rfl
/-- D1½ scrambled set. -/
def IsDC1HalfScrambledSet (f : X → X) (S : Set X) : Prop := S.Pairwise (IsDC1HalfPair f)
/-- Uniform D1½ scrambled set. -/
def IsUniformDC1HalfScrambledSet (f : X → X) (S : Set X) : Prop :=
  IsDC1HalfScrambledSet f S ∧
    ∀ η > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → lowerDistFun f x y δ < η
/-- Equivalence between `IsUniformDC1HalfScrambledSet` and the $\sup$ limit characterization when
$S$ is nontrivial. -/
theorem isUniformDC1HalfScrambledSet_iff_tendsto_sSup {f : X → X} {S : Set X}
    (hS : S.Nontrivial) :
    IsUniformDC1HalfScrambledSet f S ↔
      IsDC1HalfScrambledSet f S ∧
        Filter.Tendsto
          (fun δ : ℝ ↦ sSup {lowerDistFun f x y δ | (x ∈ S) (y ∈ S) (_ : x ≠ y)})
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let g : ℝ → ℝ := fun δ ↦ sSup {lowerDistFun f x y δ | (x ∈ S) (y ∈ S) (_ : x ≠ y)}
  have hg_ne : ∀ δ : ℝ, {lowerDistFun f x y δ | (x ∈ S) (y ∈ S) (_ : x ≠ y)}.Nonempty :=
    fun δ ↦ let ⟨x, hx, y, hy, hne⟩ := hS; ⟨lowerDistFun f x y δ, x, hx, y, hy, hne, rfl⟩
  have hg_bdd : ∀ δ : ℝ, BddAbove {lowerDistFun f x y δ | (x ∈ S) (y ∈ S) (_ : x ≠ y)} :=
    fun δ ↦ ⟨1, by rintro _ ⟨_, _, _, _, _, rfl⟩; exact lowerDistFun_le_one f _ _ δ⟩
  have hg_nonneg : ∀ δ : ℝ, 0 ≤ g δ := fun δ ↦
    let ⟨x, hx, y, hy, hne⟩ := hS
    (lowerDistFun_nonneg f x y δ).trans (le_csSup (hg_bdd δ) ⟨x, hx, y, hy, hne, rfl⟩)
  constructor
  · rintro ⟨hscr, hunif⟩
    refine ⟨hscr, Metric.tendsto_nhdsWithin_nhds.mpr fun η hη ↦ ?_⟩
    obtain ⟨δ₀, hδ₀, hlt⟩ := hunif (η / 2) (half_pos hη)
    refine ⟨δ₀, hδ₀, fun {δ} hmem hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hmem] at hdist
    have hsSup_le : g δ ≤ η / 2 := csSup_le (hg_ne δ)
      (by rintro _ ⟨x, hx, y, hy, hne, rfl⟩; exact (hlt δ hmem hdist hx hy hne).le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg δ)]
    exact lt_of_le_of_lt hsSup_le (half_lt_self hη)
  · rintro ⟨hscr, htend⟩
    refine ⟨hscr, fun η hη ↦ ?_⟩
    obtain ⟨δ₀, hδ₀, hdist⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend η hη
    refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_lt x hx y hy hne ↦ ?_⟩
    have hd := hdist hδ_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg δ)] at hd
    exact lt_of_le_of_lt (le_csSup (hg_bdd δ) ⟨x, hx, y, hy, hne, rfl⟩) hd
/-- Distributionally chaotic system of type $1\frac{1}{2}$. -/
def IsDC1HalfChaotic (f : X → X) : Prop :=
  ∃ S : Set X, ¬ S.Countable ∧ IsDC1HalfScrambledSet f S
/-- Uniformly distributionally chaotic system of type $1\frac{1}{2}$. -/
def IsUniformDC1HalfChaotic (f : X → X) : Prop :=
  ∃ S : Set X, ¬ S.Countable ∧ IsUniformDC1HalfScrambledSet f S

/-- Distributional $\varepsilon$-pair of type 2. -/
def IsDC2ModulusPair (f : X → X) (ε : ℝ) (x y : X) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ lowerDistFun f x y ε ≤ 1 - ε ∧ ∀ δ > 0, upperDistFun f x y δ = 1
@[simp, grind =]
lemma isDC2ModulusPair_iff {f : X → X} {ε : ℝ} {x y : X} : IsDC2ModulusPair f ε x y ↔
    0 < ε ∧ ε ≤ 1 ∧ lowerDistFun f x y ε ≤ 1 - ε ∧ ∀ δ > 0, upperDistFun f x y δ = 1 := Iff.rfl
/-- Distributional pair of type 2. -/
def IsDC2Pair (f : X → X) (x y : X) : Prop := ∃ ε, IsDC2ModulusPair f ε x y
@[simp, grind =]
lemma isDC2Pair_iff {f : X → X} {x y : X} :
    IsDC2Pair f x y ↔ ∃ ε, IsDC2ModulusPair f ε x y := Iff.rfl
/-- Characterization of `IsDC2Pair` via `lowerDistFun f x y ε < 1` for some $\varepsilon > 0$. -/
theorem isDC2Pair_iff_lt_one_and_eq_one {f : X → X} {x y : X} :
    IsDC2Pair f x y ↔
      (∃ ε > 0, lowerDistFun f x y ε < 1) ∧ ∀ δ > 0, upperDistFun f x y δ = 1 := by
  constructor
  · rintro ⟨ε, hε, _, hle, hall⟩; exact ⟨⟨ε, hε, by linarith⟩, hall⟩
  · rintro ⟨⟨ε, hε, hlt⟩, hall⟩
    let ε' : ℝ := min ε ((1 - lowerDistFun f x y ε) / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by linarith)
    have hε'_le1 : ε' ≤ 1 :=
      le_trans (min_le_right _ _) (by linarith [lowerDistFun_nonneg f x y ε])
    have hmono := lowerDistFun_mono f x y (min_le_left ε ((1 - lowerDistFun f x y ε) / 2))
    have hε'_le2 : ε' ≤ (1 - lowerDistFun f x y ε) / 2 := min_le_right _ _
    exact ⟨ε', hε'_pos, hε'_le1, by linarith, hall⟩
/-- D2 scrambled set. -/
def IsDC2ScrambledSet (f : X → X) (S : Set X) : Prop := S.Pairwise (IsDC2Pair f)
/-- D2 $\varepsilon$-scrambled set. -/
def IsUniformDC2ScrambledSet (f : X → X) (ε : ℝ) (S : Set X) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ S.Pairwise (IsDC2ModulusPair f ε)
/-- Distributionally chaotic system of type 2. -/
def IsDC2Chaotic (f : X → X) : Prop := ∃ S : Set X, ¬ S.Countable ∧ IsDC2ScrambledSet f S
/-- Uniformly distributionally chaotic system of type 2. -/
def IsUniformDC2Chaotic (f : X → X) : Prop :=
  ∃ ε : ℝ, ∃ S : Set X, ¬ S.Countable ∧ IsUniformDC2ScrambledSet f ε S

/-- Distributional $(\varepsilon, c)$-pair of type $2\frac{1}{2}$. -/
def IsDC2HalfModulusPair (f : X → X) (ε c : ℝ) (x y : X) : Prop :=
  0 < ε ∧ 0 < c ∧ ∀ δ, 0 < δ → δ ≤ ε →
    lowerDistFun f x y δ < c ∧ c < upperDistFun f x y δ
@[simp, grind =]
lemma isDC2HalfModulusPair_iff {f : X → X} {ε c : ℝ} {x y : X} :
    IsDC2HalfModulusPair f ε c x y ↔ 0 < ε ∧ 0 < c ∧ ∀ δ, 0 < δ → δ ≤ ε →
      lowerDistFun f x y δ < c ∧ c < upperDistFun f x y δ := Iff.rfl
/-- Distributional pair of type $2\frac{1}{2}$. -/
def IsDC2HalfPair (f : X → X) (x y : X) : Prop := ∃ ε c, IsDC2HalfModulusPair f ε c x y
@[simp, grind =]
lemma isDC2HalfPair_iff {f : X → X} {x y : X} :
    IsDC2HalfPair f x y ↔ ∃ ε c, IsDC2HalfModulusPair f ε c x y := Iff.rfl
/-- D2½ scrambled set. -/
def IsDC2HalfScrambledSet (f : X → X) (S : Set X) : Prop := S.Pairwise (IsDC2HalfPair f)
/-- D2½ $(\varepsilon, c)$-scrambled set. -/
def IsUniformDC2HalfScrambledSet (f : X → X) (ε c : ℝ) (S : Set X) : Prop :=
  0 < ε ∧ 0 < c ∧ S.Pairwise (IsDC2HalfModulusPair f ε c)
/-- Distributionally chaotic system of type $2\frac{1}{2}$. -/
def IsDC2HalfChaotic (f : X → X) : Prop :=
  ∃ S : Set X, ¬ S.Countable ∧ IsDC2HalfScrambledSet f S
/-- Uniformly distributionally chaotic system of type $2\frac{1}{2}$. -/
def IsUniformDC2HalfChaotic (f : X → X) : Prop :=
  ∃ ε c : ℝ, ∃ S : Set X, ¬ S.Countable ∧ IsUniformDC2HalfScrambledSet f ε c S

/-- Distributional $(a, b)$-pair of type 3. -/
def IsDC3ModulusPair (f : X → X) (a b : ℝ) (x y : X) : Prop :=
  0 ≤ a ∧ a < b ∧ ∀ δ, a < δ → δ < b → lowerDistFun f x y δ < upperDistFun f x y δ
@[simp, grind =]
lemma isDC3ModulusPair_iff {f : X → X} {a b : ℝ} {x y : X} : IsDC3ModulusPair f a b x y ↔
    0 ≤ a ∧ a < b ∧ ∀ δ, a < δ → δ < b → lowerDistFun f x y δ < upperDistFun f x y δ := Iff.rfl
/-- Distributional pair of type 3. -/
def IsDC3Pair (f : X → X) (x y : X) : Prop := ∃ a b, IsDC3ModulusPair f a b x y
@[simp, grind =]
lemma isDC3Pair_iff {f : X → X} {x y : X} :
    IsDC3Pair f x y ↔ ∃ a b, IsDC3ModulusPair f a b x y := Iff.rfl
/-- D3 scrambled set. -/
def IsDC3ScrambledSet (f : X → X) (S : Set X) : Prop := S.Pairwise (IsDC3Pair f)
/-- D3 $(a, b)$-scrambled set. -/
def IsUniformDC3ScrambledSet (f : X → X) (a b : ℝ) (S : Set X) : Prop :=
  0 ≤ a ∧ a < b ∧ S.Pairwise (IsDC3ModulusPair f a b)
/-- Distributionally chaotic system of type 3. -/
def IsDC3Chaotic (f : X → X) : Prop := ∃ S : Set X, ¬ S.Countable ∧ IsDC3ScrambledSet f S
/-- Uniformly distributionally chaotic system of type 3. -/
def IsUniformDC3Chaotic (f : X → X) : Prop :=
  ∃ a b : ℝ, ∃ S : Set X, ¬ S.Countable ∧ IsUniformDC3ScrambledSet f a b S

end ChaosPredicates

end Papers.arxiv_2510_20240
