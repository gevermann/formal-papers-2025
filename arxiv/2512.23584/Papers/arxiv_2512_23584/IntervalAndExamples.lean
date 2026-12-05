module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, Syed Abbas, "Set-Valued
   Riemann-Liouville integral and some Regular Selections", arXiv:2512.23584 (v2),
   https://arxiv.org/abs/2512.23584. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoxIntegral.Hierarchy
public import Papers.arxiv_2512_23584.MeasurableSelections

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interval-Valued Riemann–Liouville Integrals and Illustrative Examples

Formalizes the newly added Section 2 material (`New_Arxiv_Version.tex:274-342`) of Subhash Chandra
and Syed Abbas, *Set-valued Riemann-Liouville integral and some regular selections*
(`arXiv:2512.23584v2`), under standard Lean axioms:

- **Definition 2.17 (`New_Arxiv_Version.tex:274-292`, citing V. Lupulescu, *Fractional calculus
  for interval-valued functions*, Fuzzy Sets and Systems 265 (2015), 63–85)**: Interval-valued
  maps (`IsIntervalValuedOn`), 1D Riemann integrability via `BoxIntegral.Integrable` on
  `TauCeti.BoxIntegral.intervalBox` (`IsBoxRiemannIntegrableOn`), interval Riemann integrability
  (`IsIntervalRiemannIntegrableOn`), the left-sided interval-valued Riemann–Liouville fractional
  integral (`intervalRLIntegral`), boundedness and integrable boundedness of interval Riemann
  integrable maps (`IsIntervalRiemannIntegrableOn.isBoundedSetValuedOn`,
  `IsIntervalRiemannIntegrableOn.isIntegrablyBoundedOn`), Borel measurability when the endpoint
  envelopes are Borel measurable
  (`IsIntervalRiemannIntegrableOn.isBorelSetValuedOn_of_measurable`), and the exact embedding
  theorem showing that the set-valued Riemann–Liouville integral coincides with the interval-valued
  Riemann–Liouville integral without any Borel-graph hypothesis
  (`setValuedRLIntegral_eq_intervalRLIntegral`).
- **Example 2.19 (`New_Arxiv_Version.tex:300-317`)**: The linear interval multifunction
  `linearIntervalMap` ($F(t) = [0, t]$ on $[0, 1]$), its geometric, Borel, boundedness, and
  integrable-boundedness properties, explicit fractional integral evaluation
  ${}_0 J^\rho (\lambda t)(u) = \lambda u^{\rho + 1} / \Gamma(\rho + 2)$
  (`riemannLiouvilleIntegral_mul_id`), and exact evaluation
  ${}_0\mathfrak{J}^\rho F(u) = [0, u^{\rho + 1} / \Gamma(\rho + 2)]$
  (`setValuedRLIntegral_linearIntervalMap`).
- **Example 2.20 (`New_Arxiv_Version.tex:318-333`) and Remark 2.21 (`334-342`)**: The reciprocal
  singleton multifunction `invZeroMap` ($F(0) = \{0\}$, $F(t) = \{1/t\}$ on $(0, 1]$) has nonempty
  compact values and is Borel-measurable, yet every measurable selection agrees a.e. with $1/t$
  and fails to be integrable on $[0, 1]$ (`not_integrableOn_inv_Icc`,
  `not_exists_isIntegrableAESelectionOn_invZeroMap`), so ${}_0\mathfrak{J}^\rho F(u) = \emptyset$
  for every $u \in [0, 1]$ (`setValuedRLIntegral_invZeroMap`), contrasting with Example 2.19.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23584

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Definition 2.17: Interval-valued maps and interval Riemann–Liouville integrals -/

/-- Definition 2.17 (`New_Arxiv_Version.tex:274-277`, citing Lupulescu 2015): a set-valued map
$G : [a, b] \to \mathbb{R}_I$ is interval-valued on $[a, b]$ if each $G(t)$ for $t \in [a, b]$ is
a nonempty compact real interval $[l, u]$ ($l \le u$). -/
def IsIntervalValuedOn (G : ℝ → Set ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∃ l u : ℝ, l ≤ u ∧ G t = Icc l u

lemma isIntervalValuedOn_def (G : ℝ → Set ℝ) (a b : ℝ) :
    IsIntervalValuedOn G a b = ∀ t ∈ Icc a b, ∃ l u : ℝ, l ≤ u ∧ G t = Icc l u := by rfl

@[simp]
theorem isIntervalValuedOn_iff {G : ℝ → Set ℝ} {a b : ℝ} :
    IsIntervalValuedOn G a b ↔ ∀ t ∈ Icc a b, ∃ l u : ℝ, l ≤ u ∧ G t = Icc l u := by rfl

/-- Every interval-valued map on $[a, b]$ has nonempty values on $[a, b]$. -/
theorem IsIntervalValuedOn.nonempty {G : ℝ → Set ℝ} {a b : ℝ}
    (hG : IsIntervalValuedOn G a b) : ∀ t ∈ Icc a b, (G t).Nonempty := by
  intro t ht
  obtain ⟨l, u, hlu, hGt⟩ := hG t ht
  rw [hGt]
  exact nonempty_Icc.mpr hlu

/-- Every interval-valued map on $[a, b]$ has compact values on $[a, b]$. -/
theorem IsIntervalValuedOn.isCompact {G : ℝ → Set ℝ} {a b : ℝ}
    (hG : IsIntervalValuedOn G a b) : ∀ t ∈ Icc a b, IsCompact (G t) := by
  intro t ht
  obtain ⟨l, u, _, hGt⟩ := hG t ht
  rw [hGt]
  exact isCompact_Icc

/-- Every interval-valued map on $[a, b]$ has convex values on $[a, b]$. -/
theorem IsIntervalValuedOn.convex {G : ℝ → Set ℝ} {a b : ℝ}
    (hG : IsIntervalValuedOn G a b) : ∀ t ∈ Icc a b, Convex ℝ (G t) := by
  intro t ht
  obtain ⟨l, u, _, hGt⟩ := hG t ht
  rw [hGt]
  exact convex_Icc l u

/-- Characterization of `IsIntervalValuedOn` in terms of the lower and upper envelopes:
$G$ is interval-valued on $[a, b]$ if and only if
$G(t) = [\underline{G}(t), \overline{G}(t)]$ for every $t \in [a, b]$. -/
theorem isIntervalValuedOn_iff_eq_Icc_envelopes {G : ℝ → Set ℝ} {a b : ℝ} :
    IsIntervalValuedOn G a b ↔
      ∀ t ∈ Icc a b, G t = Icc (lowerEnvelope G t) (upperEnvelope G t) := by
  constructor
  · intro hG t ht
    exact set_eq_Icc_lowerEnvelope_upperEnvelope
      (hG.nonempty t ht) (hG.isCompact t ht) (hG.convex t ht)
  · intro hG t ht
    refine ⟨lowerEnvelope G t, upperEnvelope G t, ?_, hG t ht⟩
    by_contra hlt
    rw [not_le] at hlt
    have hempty : G t = ∅ := by
      rw [hG t ht, Icc_eq_empty (not_le.mpr hlt)]
    have hl : lowerEnvelope G t = 0 := by rw [lowerEnvelope_def, hempty, Real.sInf_empty]
    have hu : upperEnvelope G t = 0 := by rw [upperEnvelope_def, hempty, Real.sSup_empty]
    rw [hl, hu] at hlt
    exact lt_irrefl (0 : ℝ) hlt

/-- For an interval-valued map $G$ on $[a, b]$ and $t \in [a, b]$,
$G(t) = [\underline{G}(t), \overline{G}(t)]$. -/
theorem IsIntervalValuedOn.eq_Icc_envelopes {G : ℝ → Set ℝ} {a b t : ℝ}
    (hG : IsIntervalValuedOn G a b) (ht : t ∈ Icc a b) :
    G t = Icc (lowerEnvelope G t) (upperEnvelope G t) :=
  isIntervalValuedOn_iff_eq_Icc_envelopes.mp hG t ht

/-- One-dimensional Riemann integrability of $f : \mathbb{R} \to \mathbb{R}$ on $[a, b]$ via
`BoxIntegral.Integrable` with `BoxIntegral.IntegrationParams.Riemann` on
`TauCeti.BoxIntegral.intervalBox a b hab`. -/
def IsBoxRiemannIntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ hab : a < b,
    BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox a b hab)
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ f (x 0))
      BoxIntegral.BoxAdditiveMap.volume

lemma isBoxRiemannIntegrableOn_def (f : ℝ → ℝ) (a b : ℝ) :
    IsBoxRiemannIntegrableOn f a b =
      ∀ hab : a < b,
        BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox a b hab)
          BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ f (x 0))
          BoxIntegral.BoxAdditiveMap.volume := by rfl

@[simp]
theorem isBoxRiemannIntegrableOn_iff {f : ℝ → ℝ} {a b : ℝ} :
    IsBoxRiemannIntegrableOn f a b ↔
      ∀ hab : a < b,
        BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox a b hab)
          BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ f (x 0))
          BoxIntegral.BoxAdditiveMap.volume := by rfl

/-- Definition 2.17 (`New_Arxiv_Version.tex:276-278`, citing Lupulescu 2015): an interval-valued
map $G : [a, b] \to \mathbb{R}_I$ belongs to $\mathrm{IR}([a, b])$ (interval Riemann integrable on
$[a, b]$) if its endpoint functions $\underline{G}$ and $\overline{G}$ are Riemann integrable on
$[a, b]$. -/
def IsIntervalRiemannIntegrableOn (G : ℝ → Set ℝ) (a b : ℝ) : Prop :=
  IsIntervalValuedOn G a b ∧
    IsBoxRiemannIntegrableOn (lowerEnvelope G) a b ∧
    IsBoxRiemannIntegrableOn (upperEnvelope G) a b

lemma isIntervalRiemannIntegrableOn_def (G : ℝ → Set ℝ) (a b : ℝ) :
    IsIntervalRiemannIntegrableOn G a b =
      (IsIntervalValuedOn G a b ∧
        IsBoxRiemannIntegrableOn (lowerEnvelope G) a b ∧
        IsBoxRiemannIntegrableOn (upperEnvelope G) a b) := by rfl

@[simp]
theorem isIntervalRiemannIntegrableOn_iff {G : ℝ → Set ℝ} {a b : ℝ} :
    IsIntervalRiemannIntegrableOn G a b ↔
      IsIntervalValuedOn G a b ∧
        IsBoxRiemannIntegrableOn (lowerEnvelope G) a b ∧
        IsBoxRiemannIntegrableOn (upperEnvelope G) a b := by rfl

/-- Definition 2.17 (`New_Arxiv_Version.tex:278-287`, citing Lupulescu 2015): the left-sided
interval-valued Riemann–Liouville fractional integral of order $\rho > 0$ of
$G(t) = [\underline{G}(t), \overline{G}(t)]$, defined endpoint-wise by
$$J_{a+}^\rho G(u) = \left[({}_a J^\rho \underline{G})(u),\,
  ({}_a J^\rho \overline{G})(u)\right].$$ -/
def intervalRLIntegral (ρ a : ℝ) (G : ℝ → Set ℝ) (u : ℝ) : Set ℝ :=
  Icc (riemannLiouvilleIntegral ρ a (lowerEnvelope G) u)
    (riemannLiouvilleIntegral ρ a (upperEnvelope G) u)

lemma intervalRLIntegral_def (ρ a : ℝ) (G : ℝ → Set ℝ) (u : ℝ) :
    intervalRLIntegral ρ a G u =
      Icc (riemannLiouvilleIntegral ρ a (lowerEnvelope G) u)
        (riemannLiouvilleIntegral ρ a (upperEnvelope G) u) := by rfl

@[simp]
theorem mem_intervalRLIntegral_iff {ρ a : ℝ} {G : ℝ → Set ℝ} {u y : ℝ} :
    y ∈ intervalRLIntegral ρ a G u ↔
      riemannLiouvilleIntegral ρ a (lowerEnvelope G) u ≤ y ∧
        y ≤ riemannLiouvilleIntegral ρ a (upperEnvelope G) u := by rfl

private lemma exists_bound_Icc_of_boxRiemann {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsBoxRiemannIntegrableOn f a b) : ∃ C ≥ 0, ∀ x ∈ Icc a b, |f x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := (hf hab).bddAbove_norm_Icc_of_riemann
  exact ⟨C, hC0, fun x hx ↦ by
    simpa only [Real.norm_eq_abs] using
      hC (fun _ ↦ x) (TauCeti.BoxIntegral.mem_Icc_intervalBox.mpr hx)⟩

private def retagPartition {ι : Type*} {I : BoxIntegral.Box ι}
    (π₀ : BoxIntegral.TaggedPrepartition I)
    (u : BoxIntegral.Box ι → (ι → ℝ)) (hu : ∀ J ∈ π₀, u J ∈ BoxIntegral.Box.Icc J) :
    BoxIntegral.TaggedPrepartition I := by
  classical
  exact ⟨π₀.toPrepartition, fun J ↦ if J ∈ π₀ then u J else I.upper, fun J ↦ by
    split_ifs with hJ
    · exact BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hu J hJ)
    · exact I.upper_mem_Icc⟩

private lemma retagPartition_memBaseSet {ι : Type*} [Fintype ι] {I : BoxIntegral.Box ι}
    {δ : ℝ} (hδ : 0 < δ) {r₀ : (ι → ℝ) → Ioi (0 : ℝ)} (hr₀ : ∀ x, (r₀ x : ℝ) = δ)
    {π₀ : BoxIntegral.TaggedPrepartition I}
    (hπ₀ : π₀.IsSubordinate (fun _ ↦ ⟨δ / 2, half_pos hδ⟩))
    {u : BoxIntegral.Box ι → (ι → ℝ)} (hu : ∀ J ∈ π₀, u J ∈ BoxIntegral.Box.Icc J) :
    BoxIntegral.IntegrationParams.Riemann.MemBaseSet I 0 r₀ (retagPartition π₀ u hu) := by
  classical
  refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h,
    fun h ↦ Bool.noConfusion h⟩
  · have hmem : J ∈ π₀ := hJ
    simp only [retagPartition, ite_eq_left hmem, Metric.mem_closedBall, hr₀]
    have hz0 : dist z (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ hz)
    have ht0 : dist (u J) (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ (hu J hJ))
    linarith [dist_triangle_right z (u J) (π₀.tag J)]
  · have hmem : J ∈ π₀ := hJ
    simp only [retagPartition, ite_eq_left hmem]
    exact hu J hJ

private lemma exists_darboux_step_sandwich {f : ℝ → ℝ} {a b C ε : ℝ} (hab : a < b)
    (hf : IsBoxRiemannIntegrableOn f a b) (hC : ∀ x ∈ Icc a b, |f x| ≤ C) (hε : 0 < ε) :
    ∃ sLo sHi : ℝ → ℝ, Measurable sLo ∧ Measurable sHi ∧
      IntegrableOn sLo (Ioc a b) volume ∧ IntegrableOn sHi (Ioc a b) volume ∧
      (∀ x ∈ Ioc a b, -C ≤ sLo x ∧ sLo x ≤ f x ∧ f x ≤ sHi x ∧ sHi x ≤ C) ∧
      ∫ x in Ioc a b, (sHi x - sLo x) ≤ ε := by
  classical
  obtain ⟨Y, hY⟩ := hf hab
  let I := TauCeti.BoxIntegral.intervalBox a b hab
  obtain ⟨r, hr_cond, hr⟩ := BoxIntegral.hasIntegral_iff.mp hY (ε / 4) (by linarith)
  set δ : ℝ := (r 0 0 : ℝ)
  have hδ : 0 < δ := (r 0 0).2
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    BoxIntegral.IntegrationParams.Riemann.exists_memBaseSet_isPartition I (le_refl I.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  have hba : 0 < b - a := sub_pos.mpr hab
  set η : ℝ := ε / (4 * (b - a))
  have hη : 0 < η := div_pos hε (by positivity)
  let m (J : BoxIntegral.Box (Fin 1)) : ℝ := sInf (f '' Icc (J.lower 0) (J.upper 0))
  let M (J : BoxIntegral.Box (Fin 1)) : ℝ := sSup (f '' Icc (J.lower 0) (J.upper 0))
  have hJ_ne (J : BoxIntegral.Box (Fin 1)) : (f '' Icc (J.lower 0) (J.upper 0)).Nonempty :=
    ⟨f (J.upper 0), J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩
  have h_pick_hi (J : BoxIntegral.Box (Fin 1)) :
      ∃ u ∈ BoxIntegral.Box.Icc J, J ∈ π₀ → M J - η < f (u 0) := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hJ_ne J) (sub_lt_self (M J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩, fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  have h_pick_lo (J : BoxIntegral.Box (Fin 1)) :
      ∃ v ∈ BoxIntegral.Box.Icc J, J ∈ π₀ → f (v 0) < m J + η := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (hJ_ne J) (lt_add_of_pos_right (m J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩, fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  choose u hu_Icc hu_lt using h_pick_hi
  choose v hv_Icc hv_lt using h_pick_lo
  let πHi := retagPartition π₀ u fun J _ ↦ hu_Icc J
  let πLo := retagPartition π₀ v fun J _ ↦ hv_Icc J
  have hVolJ (J : BoxIntegral.Box (Fin 1)) :
      (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) = J.upper 0 - J.lower 0 := by
    rw [measureReal_def, J.volume_apply', Fin.prod_univ_one]
  have hSumVol : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) = b - a := by
    calc ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)
        = ∑ J ∈ π₀.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) :=
          Finset.sum_congr rfl fun J _ ↦ (hVolJ J).symm
      _ = (volume : Measure (Fin 1 → ℝ)).real (I : Set (Fin 1 → ℝ)) := by
          rw [← π₀.toPrepartition.measure_iUnion_toReal volume, hπ₀p.iUnion_eq]
      _ = b - a := by rw [hVolJ I]; simp [I]
  have hDist : BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
      BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo ≤ ε / 2 := by
    have h1 := hr 0 πHi (retagPartition_memBaseSet hδ hr₀_eq hπ₀_base.isSubordinate _) hπ₀p
    have h2 := hr 0 πLo (retagPartition_memBaseSet hδ hr₀_eq hπ₀_base.isSubordinate _) hπ₀p
    have htri := dist_triangle_right
      (BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi)
      (BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo) Y
    rw [Real.dist_eq] at htri
    linarith [le_abs_self
      (BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
       BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo)]
  have hDiffEq : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0)) =
      BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
        BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo := by
    simp only [BoxIntegral.integralSum, πHi, πLo, retagPartition,
      BoxIntegral.BoxAdditiveMap.volume, BoxIntegral.BoxAdditiveMap.toSMul_apply,
      Measure.toBoxAdditive_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_congr rfl fun J hJ ↦ by
      have hmem : J ∈ π₀ := hJ; simp only [hVolJ J, ite_eq_left hmem]
  have hSumOsc : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J) ≤ ε := by
    calc ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J)
        ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0) + 2 * η) :=
          Finset.sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left
            (by linarith [hu_lt J hJ, hv_lt J hJ]) (sub_nonneg.mpr (J.lower_lt_upper 0).le)
      _ = ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0)) +
            (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)) * (2 * η) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ ε / 2 + (b - a) * (2 * η) := by rw [hDiffEq, hSumVol]; linarith
      _ = ε := by dsimp only [η]; field_simp [hba.ne']; ring
  let sLo : ℝ → ℝ :=
    fun x ↦ ∑ J ∈ π₀.boxes, (Ioc (J.lower 0) (J.upper 0)).indicator (fun _ ↦ m J) x
  let sHi : ℝ → ℝ :=
    fun x ↦ ∑ J ∈ π₀.boxes, (Ioc (J.lower 0) (J.upper 0)).indicator (fun _ ↦ M J) x
  have hIntInd (J : BoxIntegral.Box (Fin 1)) (c : ℝ) :
      Integrable ((Ioc (J.lower 0) (J.upper 0)).indicator (fun _ ↦ c)) volume := by
    have hfin : volume (Ioc (J.lower 0) (J.upper 0)) < ∞ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const (C := c) (hs := hfin.ne)).integrable_indicator measurableSet_Ioc
  have hJ_memIcc (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀) {x : ℝ}
      (hx : x ∈ Icc (J.lower 0) (J.upper 0)) : x ∈ Icc a b :=
    TauCeti.BoxIntegral.mem_Icc_intervalBox.mp (BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ)
      ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩)
  have hDisjVal {x : ℝ} (hx : x ∈ Ioc a b) :
      ∃ J₀ ∈ π₀.boxes, x ∈ Ioc (J₀.lower 0) (J₀.upper 0) ∧ sLo x = m J₀ ∧ sHi x = M J₀ := by
    have hxI : (fun _ : Fin 1 ↦ x) ∈ (I : Set (Fin 1 → ℝ)) :=
      TauCeti.BoxIntegral.mem_intervalBox.mpr hx
    rw [← hπ₀p.iUnion_eq, BoxIntegral.Prepartition.mem_iUnion] at hxI
    obtain ⟨J₀, hJ₀, hxJ₀⟩ := hxI
    have hdisj (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀.boxes) (hne : J ≠ J₀) :
        x ∉ Ioc (J.lower 0) (J.upper 0) := fun hxJ ↦
      disjoint_left.mp (π₀.pairwiseDisjoint hJ hJ₀ hne) (fun i ↦ Fin.eq_zero i ▸ hxJ) hxJ₀
    refine ⟨J₀, hJ₀, hxJ₀ 0, ?_, ?_⟩
    · dsimp only [sLo]
      rw [Finset.sum_eq_single J₀ (fun J hJ hne ↦ indicator_of_notMem (hdisj J hJ hne) _)
        (fun h ↦ absurd hJ₀ h)]
      exact indicator_of_mem (hxJ₀ 0) _
    · dsimp only [sHi]
      rw [Finset.sum_eq_single J₀ (fun J hJ hne ↦ indicator_of_notMem (hdisj J hJ hne) _)
        (fun h ↦ absurd hJ₀ h)]
      exact indicator_of_mem (hxJ₀ 0) _
  refine ⟨sLo, sHi,
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc,
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc,
    (integrable_finsetSum π₀.boxes fun J _ ↦ hIntInd J (m J)).integrableOn,
    (integrable_finsetSum π₀.boxes fun J _ ↦ hIntInd J (M J)).integrableOn,
    fun x hx ↦ ?_, ?_⟩
  · obtain ⟨J₀, hJ₀, hxJ₀, hLo, hHi⟩ := hDisjVal hx
    have hmem : J₀ ∈ π₀ := hJ₀
    have hBddA : BddAbove (f '' Icc (J₀.lower 0) (J₀.upper 0)) :=
      ⟨C, by rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hC y (hJ_memIcc J₀ hmem hy))⟩
    have hBddB : BddBelow (f '' Icc (J₀.lower 0) (J₀.upper 0)) :=
      ⟨-C, by rintro _ ⟨y, hy, rfl⟩; linarith [neg_abs_le (f y), hC y (hJ_memIcc J₀ hmem hy)]⟩
    rw [hLo, hHi]
    exact ⟨le_csInf (hJ_ne J₀) (by
        rintro _ ⟨y, hy, rfl⟩; linarith [neg_abs_le (f y), hC y (hJ_memIcc J₀ hmem hy)]),
      csInf_le hBddB ⟨x, Ioc_subset_Icc_self hxJ₀, rfl⟩,
      le_csSup hBddA ⟨x, Ioc_subset_Icc_self hxJ₀, rfl⟩,
      csSup_le (hJ_ne J₀) (by
        rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hC y (hJ_memIcc J₀ hmem hy)))⟩
  · have hSubEq : (fun x ↦ sHi x - sLo x) = fun x ↦ ∑ J ∈ π₀.boxes,
        (Ioc (J.lower 0) (J.upper 0)).indicator (fun _ ↦ M J - m J) x := by
      ext x; simp only [sHi, sLo, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun J _ ↦ by
        by_cases hxJ : x ∈ Ioc (J.lower 0) (J.upper 0) <;> simp [hxJ]
    rw [hSubEq, integral_finsetSum π₀.boxes fun J _ ↦ (hIntInd J (M J - m J)).integrableOn]
    have hTerm (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀.boxes) :
        ∫ x in Ioc a b, (Ioc (J.lower 0) (J.upper 0)).indicator (fun _ ↦ M J - m J) x =
          (J.upper 0 - J.lower 0) * (M J - m J) := by
      have hsub : Ioc (J.lower 0) (J.upper 0) ⊆ Ioc a b := fun x hx ↦
        TauCeti.BoxIntegral.mem_intervalBox.mp (π₀.le_of_mem' J hJ (fun i ↦ Fin.eq_zero i ▸ hx))
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (J.lower_lt_upper 0).le)]
    rw [Finset.sum_congr rfl hTerm]; exact hSumOsc

private lemma aestronglyMeasurable_Ioc_of_boxRiemann {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsBoxRiemannIntegrableOn f a b) :
    AEStronglyMeasurable f (volume.restrict (Ioc a b)) := by
  obtain ⟨C, _, hC⟩ := exists_bound_Icc_of_boxRiemann hab hf
  choose sLo sHi hMeasLo hMeasHi hIntLo hIntHi hBracket hDiff using
    fun n : ℕ ↦ exists_darboux_step_sandwich hab hf hC (ε := (1 : ℝ) / ((n : ℝ) + 1))
      (by positivity)
  let U : ℝ → ℝ := fun x ↦ ⨅ n : ℕ, sHi n x
  let L : ℝ → ℝ := fun x ↦ ⨆ n : ℕ, sLo n x
  have hBddLo (x : ℝ) (hx : x ∈ Ioc a b) : BddBelow (range fun n : ℕ ↦ sHi n x) :=
    ⟨f x, by rintro _ ⟨n, rfl⟩; exact (hBracket n x hx).2.2.1⟩
  have hBddHi (x : ℝ) (hx : x ∈ Ioc a b) : BddAbove (range fun n : ℕ ↦ sLo n x) :=
    ⟨f x, by rintro _ ⟨n, rfl⟩; exact (hBracket n x hx).2.1⟩
  have hLU (x : ℝ) (hx : x ∈ Ioc a b) : L x ≤ f x ∧ f x ≤ U x :=
    ⟨ciSup_le fun n ↦ (hBracket n x hx).2.1, le_ciInf fun n ↦ (hBracket n x hx).2.2.1⟩
  have hfin : volume (Ioc a b) < ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hIntUL : IntegrableOn (fun x ↦ U x - L x) (Ioc a b) volume := by
    refine Integrable.of_bound ((Measurable.iInf hMeasHi).sub
      (Measurable.iSup hMeasLo)).aestronglyMeasurable (2 * C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hUle : U x ≤ C := (ciInf_le (hBddLo x hx) 0).trans (hBracket 0 x hx).2.2.2
    have hLge : -C ≤ L x := (hBracket 0 x hx).1.trans (le_ciSup (hBddHi x hx) 0)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ((hLU x hx).1.trans (hLU x hx).2))]; linarith
  have hIntZero : ∫ x in Ioc a b, (U x - L x) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (setIntegral_nonneg measurableSet_Ioc fun x hx ↦
        sub_nonneg.mpr ((hLU x hx).1.trans (hLU x hx).2))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h_le_n : ∫ x in Ioc a b, (U x - L x) ≤ ∫ x in Ioc a b, (sHi n x - sLo n x) :=
      setIntegral_mono_on hIntUL ((hIntHi n).sub (hIntLo n)) measurableSet_Ioc fun x hx ↦
        sub_le_sub (ciInf_le (hBddLo x hx) n) (le_ciSup (hBddHi x hx) n)
    linarith [h_le_n.trans (hDiff n), hn]
  have hae_sub : (fun x ↦ U x - L x) =ᵐ[volume.restrict (Ioc a b)] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hIntUL).mp hIntZero
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mpr ((hLU x hx).1.trans (hLU x hx).2)
  have hae_eq : L =ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioc] with x hx0 hx
    linarith [sub_eq_zero.mp hx0, (hLU x hx).1, (hLU x hx).2]
  exact (Measurable.iSup hMeasLo).aestronglyMeasurable.congr hae_eq

private lemma exists_bound_envelopes_of_isIntervalRiemannIntegrableOn {G : ℝ → Set ℝ} {a b : ℝ}
    (hG : IsIntervalRiemannIntegrableOn G a b) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ∈ Icc a b, |lowerEnvelope G t| ≤ C ∧ |upperEnvelope G t| ≤ C) ∧
      (∀ t ∈ Icc a b, ∀ x ∈ G t, |x| ≤ C) := by
  rcases lt_trichotomy a b with hab | hab | hba
  · obtain ⟨C₁, hC₁, hlow⟩ := exists_bound_Icc_of_boxRiemann hab hG.2.1
    obtain ⟨C₂, hC₂, hupp⟩ := exists_bound_Icc_of_boxRiemann hab hG.2.2
    refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun t ht ↦ ?_, fun t ht x hx ↦ ?_⟩
    · exact ⟨(hlow t ht).trans (le_max_left _ _), (hupp t ht).trans (le_max_right _ _)⟩
    · rw [hG.1.eq_Icc_envelopes ht] at hx
      have hl : -(max C₁ C₂) ≤ lowerEnvelope G t := by
        linarith [(abs_le.mp (hlow t ht)).1, le_max_left C₁ C₂]
      have hu : upperEnvelope G t ≤ max C₁ C₂ :=
        (abs_le.mp (hupp t ht)).2.trans (le_max_right C₁ C₂)
      exact abs_le.mpr ⟨hl.trans hx.1, hx.2.trans hu⟩
  · refine ⟨max |lowerEnvelope G a| |upperEnvelope G a|, le_max_of_le_left (abs_nonneg _),
      fun t ht ↦ ?_, fun t ht x hx ↦ ?_⟩
    · rw [hab] at ht
      have htb : t = b := le_antisymm ht.2 ht.1
      rw [htb, ← hab]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    · have htb : t = a := le_antisymm (ht.2.trans hab.ge) ht.1
      rw [hG.1.eq_Icc_envelopes ht, htb] at hx
      have hl : -(max |lowerEnvelope G a| |upperEnvelope G a|) ≤ lowerEnvelope G a := by
        linarith [neg_abs_le (lowerEnvelope G a),
          le_max_left |lowerEnvelope G a| |upperEnvelope G a|]
      have hu : upperEnvelope G a ≤ max |lowerEnvelope G a| |upperEnvelope G a| :=
        (le_abs_self _).trans (le_max_right _ _)
      exact abs_le.mpr ⟨hl.trans hx.1, hx.2.trans hu⟩
  · refine ⟨0, le_rfl, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact absurd (ht.1.trans ht.2) (not_le.mpr hba)
    · exact absurd (ht.1.trans ht.2) (not_le.mpr hba)

/-- Every interval Riemann integrable map $G$ on $[a, b]$ is bounded on $[a, b]$
(`IsBoundedSetValuedOn G a b`). -/
theorem IsIntervalRiemannIntegrableOn.isBoundedSetValuedOn {G : ℝ → Set ℝ} {a b : ℝ}
    (hG : IsIntervalRiemannIntegrableOn G a b) : IsBoundedSetValuedOn G a b := by
  obtain ⟨C, hC0, _, hC⟩ := exists_bound_envelopes_of_isIntervalRiemannIntegrableOn hG
  exact (isBoundedSetValuedOn_iff_exists_abs_le hG.1.nonempty).mpr ⟨C, hC0, hC⟩

private lemma aestronglyMeasurable_of_isBoxRiemannIntegrableOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsBoxRiemannIntegrableOn f a b) :
    AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
  by_cases hab : a < b
  · rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact aestronglyMeasurable_Ioc_of_boxRiemann hab hf
  · have hvol : volume (Icc a b) = 0 := by
      rcases eq_or_lt_of_le (not_lt.mp hab) with rfl | hba
      · simp
      · simp [Icc_eq_empty (not_le.mpr hba)]
    rw [Measure.restrict_eq_zero.mpr hvol]
    exact aestronglyMeasurable_zero_measure f

/-- For an interval Riemann integrable map $G$ on $[a, b]$, `lowerEnvelope G` is Lebesgue measurable
(`AEStronglyMeasurable`) on $[a, b]$. -/
theorem IsIntervalRiemannIntegrableOn.aestronglyMeasurable_lowerEnvelope
    {G : ℝ → Set ℝ} {a b : ℝ} (hG : IsIntervalRiemannIntegrableOn G a b) :
    AEStronglyMeasurable (lowerEnvelope G) (volume.restrict (Icc a b)) :=
  aestronglyMeasurable_of_isBoxRiemannIntegrableOn hG.2.1

/-- For an interval Riemann integrable map $G$ on $[a, b]$, `upperEnvelope G` is Lebesgue measurable
(`AEStronglyMeasurable`) on $[a, b]$. -/
theorem IsIntervalRiemannIntegrableOn.aestronglyMeasurable_upperEnvelope
    {G : ℝ → Set ℝ} {a b : ℝ} (hG : IsIntervalRiemannIntegrableOn G a b) :
    AEStronglyMeasurable (upperEnvelope G) (volume.restrict (Icc a b)) :=
  aestronglyMeasurable_of_isBoxRiemannIntegrableOn hG.2.2

/-- For an interval Riemann integrable map $G$ on $[a, b]$, `lowerEnvelope G` is Lebesgue integrable
on $[a, b]$. -/
theorem IsIntervalRiemannIntegrableOn.integrableOn_lowerEnvelope
    {G : ℝ → Set ℝ} {a b : ℝ} (hG : IsIntervalRiemannIntegrableOn G a b) :
    IntegrableOn (lowerEnvelope G) (Icc a b) volume := by
  obtain ⟨C, _, hC_env, _⟩ := exists_bound_envelopes_of_isIntervalRiemannIntegrableOn hG
  refine (integrableOn_const (C := C) isCompact_Icc.measure_lt_top.ne).mono'
    hG.aestronglyMeasurable_lowerEnvelope ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact (hC_env t ht).1

/-- For an interval Riemann integrable map $G$ on $[a, b]$, `upperEnvelope G` is Lebesgue integrable
on $[a, b]$. -/
theorem IsIntervalRiemannIntegrableOn.integrableOn_upperEnvelope
    {G : ℝ → Set ℝ} {a b : ℝ} (hG : IsIntervalRiemannIntegrableOn G a b) :
    IntegrableOn (upperEnvelope G) (Icc a b) volume := by
  obtain ⟨C, _, hC_env, _⟩ := exists_bound_envelopes_of_isIntervalRiemannIntegrableOn hG
  refine (integrableOn_const (C := C) isCompact_Icc.measure_lt_top.ne).mono'
    hG.aestronglyMeasurable_upperEnvelope ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact (hC_env t ht).2

/-- Every interval Riemann integrable map $G$ on $[a, b]$ is integrably bounded on $[a, b]$
(`IsIntegrablyBoundedOn G a b`). -/
theorem IsIntervalRiemannIntegrableOn.isIntegrablyBoundedOn {G : ℝ → Set ℝ} {a b : ℝ}
    (hG : IsIntervalRiemannIntegrableOn G a b) : IsIntegrablyBoundedOn G a b :=
  hG.isBoundedSetValuedOn.isIntegrablyBoundedOn hG.1.nonempty

/-- When the endpoint envelopes `lowerEnvelope G` and `upperEnvelope G` are Borel measurable,
an interval Riemann integrable map $G$ on $[a, b]$ is Borel-measurable (`IsBorelSetValuedOn`). -/
theorem IsIntervalRiemannIntegrableOn.isBorelSetValuedOn_of_measurable
    {G : ℝ → Set ℝ} {a b : ℝ} (hG : IsIntervalRiemannIntegrableOn G a b)
    (hlow : Measurable (lowerEnvelope G)) (hupp : Measurable (upperEnvelope G)) :
    IsBorelSetValuedOn G a b := by
  rw [isBorelSetValuedOn_iff]
  have hgr : setValuedGraphOn G a b =
      (Icc a b ×ˢ univ) ∩
        ((fun p : ℝ × ℝ ↦ p.2 - lowerEnvelope G p.1) ⁻¹' Ici 0) ∩
        ((fun p : ℝ × ℝ ↦ p.2 - upperEnvelope G p.1) ⁻¹' Iic 0) := by
    ext ⟨t, x⟩
    simp only [mem_setValuedGraphOn_iff, mem_inter_iff, mem_prod, mem_univ, and_true,
      mem_preimage, mem_Ici, mem_Iic, sub_nonneg, sub_nonpos, and_assoc]
    constructor
    · rintro ⟨ht, hx⟩
      rw [hG.1.eq_Icc_envelopes ht] at hx
      exact ⟨ht, hx.1, hx.2⟩
    · rintro ⟨ht, hl, hu⟩
      rw [hG.1.eq_Icc_envelopes ht]
      exact ⟨ht, hl, hu⟩
  rw [hgr]
  refine ((measurableSet_Icc.prod MeasurableSet.univ).inter ?_).inter ?_
  · exact (measurable_snd.sub (hlow.comp measurable_fst)) measurableSet_Ici
  · exact (measurable_snd.sub (hupp.comp measurable_fst)) measurableSet_Iic

/-- Embedding of Lupulescu's interval-valued Riemann–Liouville fractional integral into the
set-valued Riemann–Liouville fractional integral (`New_Arxiv_Version.tex:289-291`): for every
$\rho > 0$, $u \in [a, b]$, and $G \in \mathrm{IR}([a, b])$,
$${}_a\mathfrak{J}^\rho G(u) = J_{a+}^\rho G(u)
  = \left[({}_a J^\rho \underline{G})(u),\, ({}_a J^\rho \overline{G})(u)\right],$$
without requiring $G$ to be Borel-measurable. -/
theorem setValuedRLIntegral_eq_intervalRLIntegral {ρ a b u : ℝ} {G : ℝ → Set ℝ}
    (hρ : 0 < ρ) (hu : u ∈ Icc a b) (hG : IsIntervalRiemannIntegrableOn G a b) :
    setValuedRLIntegral ρ a b G u = intervalRLIntegral ρ a G u := by
  obtain ⟨C, hC0, hC_env, hC_mem⟩ := exists_bound_envelopes_of_isIntervalRiemannIntegrableOn hG
  have hsub : Ioo a u ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
  have hlow_meas : AEStronglyMeasurable (lowerEnvelope G) (volume.restrict (Icc a b)) :=
    hG.aestronglyMeasurable_lowerEnvelope
  have hupp_meas : AEStronglyMeasurable (upperEnvelope G) (volume.restrict (Icc a b)) :=
    hG.aestronglyMeasurable_upperEnvelope
  have hlow_rl : RiemannLiouvilleIntegrable ρ a (lowerEnvelope G) u :=
    riemannLiouvilleIntegrable_of_abs_le hρ hu.1 (hlow_meas.mono_set hsub)
      (fun t ht ↦ (hC_env t (hsub ht)).1)
  have hupp_rl : RiemannLiouvilleIntegrable ρ a (upperEnvelope G) u :=
    riemannLiouvilleIntegrable_of_abs_le hρ hu.1 (hupp_meas.mono_set hsub)
      (fun t ht ↦ (hC_env t (hsub ht)).2)
  refine Subset.antisymm ?_ ?_
  · rintro y hy
    rcases mem_setValuedRLIntegral_iff.mp hy with ⟨f, hf, hfrl, rfl⟩
    have hf_ioo : ∀ᵐ t ∂(volume.restrict (Ioo a u)), f t ∈ G t :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hf.ae_mem
    refine mem_intervalRLIntegral_iff.mpr
      ⟨riemannLiouvilleIntegral_mono_ae hρ hlow_rl hfrl ?_,
       riemannLiouvilleIntegral_mono_ae hρ hfrl hupp_rl ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_ioo] with t ht hft
      exact lowerEnvelope_le (hG.1.isCompact t (hsub ht)) hft
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_ioo] with t ht hft
      exact le_upperEnvelope (hG.1.isCompact t (hsub ht)) hft
  · have hcut_sel : ∀ s : ℝ, IsSelectionOn G (cutoffSelection G s) a b := by
      intro s
      rw [isSelectionOn_iff]
      intro t ht
      rw [cutoffSelection_apply]
      split_ifs
      · exact upperEnvelope_mem (hG.1.nonempty t ht) (hG.1.isCompact t ht)
      · exact lowerEnvelope_mem (hG.1.nonempty t ht) (hG.1.isCompact t ht)
    have hcut_meas : ∀ s : ℝ,
        AEStronglyMeasurable (cutoffSelection G s) (volume.restrict (Icc a b)) := by
      intro s
      have hpiece : cutoffSelection G s =
          (Iic s).indicator (upperEnvelope G) + (Ioi s).indicator (lowerEnvelope G) := by
        ext t
        by_cases ht : t ≤ s
        · simp [cutoffSelection_apply, ht, not_lt.mpr ht]
        · simp [cutoffSelection_apply, ht, lt_of_not_ge ht]
      rw [hpiece]
      exact (hupp_meas.indicator measurableSet_Iic).add (hlow_meas.indicator measurableSet_Ioi)
    have hcut_int : ∀ s : ℝ, IsIntegrableAESelectionOn G (cutoffSelection G s) a b := by
      intro s
      refine isIntegrableAESelectionOn_iff.mpr ⟨?_, ae_restrict_of_forall_mem measurableSet_Icc
        (isSelectionOn_iff.mp (hcut_sel s))⟩
      refine (integrableOn_const (C := C) isCompact_Icc.measure_lt_top.ne).mono'
        (hcut_meas s) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      exact hC_mem t ht _ (isSelectionOn_iff.mp (hcut_sel s) t ht)
    have hcut_rl : ∀ s : ℝ, RiemannLiouvilleIntegrable ρ a (cutoffSelection G s) u := by
      intro s
      exact riemannLiouvilleIntegrable_of_abs_le hρ hu.1 ((hcut_meas s).mono_set hsub)
        (fun t ht ↦ hC_mem t (hsub ht) _ (isSelectionOn_iff.mp (hcut_sel s) t (hsub ht)))
    have h_at_a : riemannLiouvilleIntegral ρ a (cutoffSelection G a) u =
        riemannLiouvilleIntegral ρ a (lowerEnvelope G) u := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      simp [cutoffSelection_apply, not_le.mpr ht.1]
    have h_at_u : riemannLiouvilleIntegral ρ a (cutoffSelection G u) u =
        riemannLiouvilleIntegral ρ a (upperEnvelope G) u := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      simp [cutoffSelection_apply, ht.2.le]
    have hcont : Continuous (fun s ↦ riemannLiouvilleIntegral ρ a (cutoffSelection G s) u) := by
      rw [continuous_iff_continuousAt]
      intro s₀
      simp only [riemannLiouvilleIntegral_def]
      have hC_rl : RiemannLiouvilleIntegrable ρ a (fun _ : ℝ ↦ C) u :=
        riemannLiouvilleIntegrable_of_abs_le hρ hu.1 aestronglyMeasurable_const
          (fun _ _ ↦ by rw [abs_of_nonneg hC0])
      have hh_dom : IntegrableOn
          (fun t ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) * C) (Ioo a u) volume := by
        simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul] using hC_rl
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) * C) ?_ ?_ hh_dom ?_
      · refine Filter.Eventually.of_forall fun s ↦ ?_
        exact ((riemannLiouvilleIntegrable_iff.mp (hcut_rl s))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun s ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hG_pos : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
        have hut : 0 < u - t := sub_pos.mpr ht.2
        have hkern : 0 < (u - t) ^ (ρ - 1) / Real.Gamma ρ :=
          div_pos (Real.rpow_pos_of_pos hut _) hG_pos
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hkern]
        exact mul_le_mul_of_nonneg_left
          (hC_mem t (hsub ht) _ (isSelectionOn_iff.mp (hcut_sel s) t (hsub ht))) hkern.le
      · have hne_s₀ : ∀ᵐ t ∂volume.restrict (Ioo a u), t ≠ s₀ :=
          ae_restrict_of_ae (by simp [ae_iff])
        filter_upwards [hne_s₀] with t ht
        apply Filter.Tendsto.const_smul
        rcases lt_or_gt_of_ne ht with hlt | hgt
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_nhds hlt] with s hs
          simp [cutoffSelection_apply, hlt.le, hs.le]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_lt_nhds hgt] with s hs
          simp [cutoffSelection_apply, not_le.mpr hgt, not_le.mpr hs]
    intro y hy
    rw [intervalRLIntegral_def, ← h_at_a, ← h_at_u] at hy
    obtain ⟨s, _, rfl⟩ := intermediate_value_Icc hu.1 hcont.continuousOn hy
    exact riemannLiouvilleIntegral_mem_setValuedRLIntegral_ae (hcut_int s) (hcut_rl s)

/-! ### Example 2.19: The linear interval multifunction $F(t) = [0, t]$ on $[0, 1]$ -/

/-- Example 2.19 (`New_Arxiv_Version.tex:300-317`): the set-valued map $F(t) = [0, t]$. -/
def linearIntervalMap (t : ℝ) : Set ℝ :=
  Icc 0 t

lemma linearIntervalMap_def : linearIntervalMap = fun t : ℝ ↦ Icc 0 t := by rfl

@[simp]
theorem linearIntervalMap_apply (t : ℝ) : linearIntervalMap t = Icc 0 t := by rfl

/-- On $[0, 1]$, `linearIntervalMap` has nonempty values. -/
theorem linearIntervalMap_nonempty : ∀ t ∈ Icc (0 : ℝ) 1, (linearIntervalMap t).Nonempty :=
  fun _ ht ↦ nonempty_Icc.mpr ht.1

/-- `linearIntervalMap` has compact values. -/
theorem isCompact_linearIntervalMap (t : ℝ) : IsCompact (linearIntervalMap t) :=
  isCompact_Icc

/-- `linearIntervalMap` has convex values. -/
theorem convex_linearIntervalMap (t : ℝ) : Convex ℝ (linearIntervalMap t) :=
  convex_Icc 0 t

/-- `linearIntervalMap` is interval-valued on $[0, 1]$. -/
theorem isIntervalValuedOn_linearIntervalMap : IsIntervalValuedOn linearIntervalMap 0 1 :=
  fun t ht ↦ ⟨0, t, ht.1, rfl⟩

/-- `linearIntervalMap` is Borel-measurable on $[0, 1]$. -/
theorem isBorelSetValuedOn_linearIntervalMap : IsBorelSetValuedOn linearIntervalMap 0 1 := by
  rw [isBorelSetValuedOn_iff]
  have hgr : setValuedGraphOn linearIntervalMap 0 1 =
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∩ (fun p : ℝ × ℝ ↦ p.2 - p.1) ⁻¹' Iic 0 := by
    ext ⟨t, x⟩
    simp [linearIntervalMap_apply, and_assoc]
  rw [hgr]
  exact (measurableSet_Icc.prod measurableSet_Ici).inter
    ((measurable_snd.sub measurable_fst) measurableSet_Iic)

/-- Example 2.19 (`New_Arxiv_Version.tex:303-304`): `linearIntervalMap` is integrably bounded on
$[0, 1]$ by $h(t) = t$. -/
theorem isIntegrablyBoundedOn_linearIntervalMap : IsIntegrablyBoundedOn linearIntervalMap 0 1 := by
  refine isIntegrablyBoundedOn_iff.mpr ⟨id, continuous_id.integrableOn_Icc, fun t _ x hx ↦ ?_⟩
  rw [linearIntervalMap_apply] at hx
  rw [abs_of_nonneg hx.1]
  exact hx.2

/-- `linearIntervalMap` is bounded on $[0, 1]$. -/
theorem isBoundedSetValuedOn_linearIntervalMap : IsBoundedSetValuedOn linearIntervalMap 0 1 := by
  refine (isBoundedSetValuedOn_iff_exists_abs_le linearIntervalMap_nonempty).mpr
    ⟨1, zero_le_one, fun t ht x hx ↦ ?_⟩
  rw [linearIntervalMap_apply] at hx
  rw [abs_of_nonneg hx.1]
  exact hx.2.trans ht.2

/-- Example 2.19 (`New_Arxiv_Version.tex:304-306`): for every $\lambda \in [0, 1]$, the function
$f_\lambda(t) = \lambda t$ is an integrable selection of `linearIntervalMap` on $[0, 1]$. -/
theorem isIntegrableAESelectionOn_mul_id {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsIntegrableAESelectionOn linearIntervalMap (fun t ↦ c * t) 0 1 := by
  refine isIntegrableAESelectionOn_iff.mpr
    ⟨(continuous_const.mul continuous_id).integrableOn_Icc,
     ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_⟩
  rw [linearIntervalMap_apply]
  exact ⟨mul_nonneg hc.1 ht.1, by nlinarith [hc.2, ht.1]⟩

/-- Example 2.19 (`New_Arxiv_Version.tex:304-309`): for every $\rho > 0$, $\lambda \in \mathbb{R}$,
and $u \in [0, 1]$,
$$\frac{1}{\Gamma(\rho)} \int_0^u (u - t)^{\rho - 1} (\lambda t)\,\mathrm{d}t
  = \lambda\,\frac{u^{\rho + 1}}{\Gamma(\rho + 2)}.$$ -/
theorem riemannLiouvilleIntegral_mul_id {ρ u : ℝ} (hρ : 0 < ρ) (c : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    riemannLiouvilleIntegral ρ 0 (fun t ↦ c * t) u =
      c * (u ^ (ρ + 1) / Real.Gamma (ρ + 2)) := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · have hne : ρ + 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hne]
  · have hsmul : riemannLiouvilleIntegral ρ 0 (fun t ↦ c * t) u =
        c * riemannLiouvilleIntegral ρ 0 (fun t ↦ t) u :=
      riemannLiouvilleIntegral_const_smul ρ 0 c (fun t ↦ t) u
    have hpow : riemannLiouvilleIntegral ρ 0 (fun t ↦ t) u =
        riemannLiouvilleIntegral ρ 0 (fun t : ℝ ↦ (t - 0) ^ (1 : ℝ)) u :=
      riemannLiouvilleIntegral_congr fun t _ ↦ by simp
    rw [hsmul, hpow, riemannLiouvilleIntegral_sub_rpow hρ (by norm_num : (-1 : ℝ) < 1) hu_pos]
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, sub_zero,
      show ρ + 1 + 1 = ρ + 2 by ring, one_div]
    ring

/-- Example 2.19 (`New_Arxiv_Version.tex:310-316`): for every $\rho > 0$ and $u \in [0, 1]$,
$${}_0\mathfrak{J}^\rho F(u) = \left[0,\, \frac{u^{\rho + 1}}{\Gamma(\rho + 2)}\right].$$ -/
theorem setValuedRLIntegral_linearIntervalMap {ρ u : ℝ} (hρ : 0 < ρ)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    setValuedRLIntegral ρ 0 1 linearIntervalMap u =
      Icc 0 (u ^ (ρ + 1) / Real.Gamma (ρ + 2)) := by
  apply Subset.antisymm
  · rintro y hy
    rcases mem_setValuedRLIntegral_iff.mp hy with ⟨f, hf, hfrl, rfl⟩
    have hsub : Ioo 0 u ⊆ Icc 0 1 := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
    have hf_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 u)), f t ∈ Icc 0 t :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hf.ae_mem
    have h0_rl : RiemannLiouvilleIntegrable ρ 0 (0 : ℝ → ℝ) u :=
      riemannLiouvilleIntegrable_zero ρ 0 u
    have hid_rl : RiemannLiouvilleIntegrable ρ 0 (fun t : ℝ ↦ t) u :=
      ContinuousOn.riemannLiouvilleIntegrable hρ continuous_id.continuousOn
    have hlo := riemannLiouvilleIntegral_mono_ae hρ h0_rl hfrl (hf_ae.mono fun _ ht ↦ ht.1)
    have hhi := riemannLiouvilleIntegral_mono_ae hρ hfrl hid_rl (hf_ae.mono fun _ ht ↦ ht.2)
    rw [riemannLiouvilleIntegral_zero] at hlo
    have hid_val : riemannLiouvilleIntegral ρ 0 (fun t : ℝ ↦ t) u =
        u ^ (ρ + 1) / Real.Gamma (ρ + 2) := by
      simpa using riemannLiouvilleIntegral_mul_id hρ 1 hu
    exact ⟨hlo, hhi.trans_eq hid_val⟩
  · rintro y hy
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · have hpow : (0 : ℝ) ^ (ρ + 1) / Real.Gamma (ρ + 2) = 0 := by
        rw [Real.zero_rpow (by linarith), zero_div]
      rw [hpow, Icc_self, mem_singleton_iff] at hy
      subst hy
      refine mem_setValuedRLIntegral_iff.mpr
        ⟨0, isIntegrableAESelectionOn_iff.mpr ⟨integrableOn_zero,
          ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ⟨le_rfl, ht.1⟩⟩,
          riemannLiouvilleIntegrable_zero ρ 0 0, riemannLiouvilleIntegral_zero ρ 0 0⟩
    · set M := u ^ (ρ + 1) / Real.Gamma (ρ + 2)
      have hG : 0 < Real.Gamma (ρ + 2) := Real.Gamma_pos_of_pos (by linarith)
      have hM : 0 < M := div_pos (Real.rpow_pos_of_pos hu_pos _) hG
      set c := y / M
      have hc0 : 0 ≤ c := div_nonneg hy.1 hM.le
      have hc1 : c ≤ 1 := (div_le_one hM).mpr hy.2
      have hf_sel : IsIntegrableAESelectionOn linearIntervalMap (fun t ↦ c * t) 0 1 :=
        isIntegrableAESelectionOn_mul_id ⟨hc0, hc1⟩
      have hf_rl : RiemannLiouvilleIntegrable ρ 0 (fun t : ℝ ↦ c * t) u :=
        ContinuousOn.riemannLiouvilleIntegrable hρ
          (continuous_const.mul continuous_id).continuousOn
      refine mem_setValuedRLIntegral_iff.mpr ⟨fun t ↦ c * t, hf_sel, hf_rl, ?_⟩
      rw [riemannLiouvilleIntegral_mul_id hρ c hu]
      exact div_mul_cancel₀ y hM.ne'

/-- Example 2.19 (`New_Arxiv_Version.tex:315-316`): ${}_0\mathfrak{J}^\rho F(u)$ is nonempty for
every $\rho > 0$ and $u \in [0, 1]$. -/
theorem nonempty_setValuedRLIntegral_linearIntervalMap {ρ u : ℝ} (hρ : 0 < ρ)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (setValuedRLIntegral ρ 0 1 linearIntervalMap u).Nonempty := by
  rw [setValuedRLIntegral_linearIntervalMap hρ hu]
  exact nonempty_Icc.mpr
    (div_nonneg (Real.rpow_nonneg hu.1 _) (Real.Gamma_pos_of_pos (by linarith)).le)

/-! ### Example 2.20 and Remark 2.21: Nonempty compact Borel map with no integrable selection -/

/-- Example 2.20 (`New_Arxiv_Version.tex:318-320`): the set-valued map
$F(0) = \{0\}$, $F(t) = \{1/t\}$ for $t \in (0, 1]$. -/
def invZeroMap (t : ℝ) : Set ℝ :=
  if t = 0 then {0} else {t⁻¹}

lemma invZeroMap_def : invZeroMap = fun t : ℝ ↦ if t = 0 then {0} else {t⁻¹} := by rfl

@[simp]
theorem invZeroMap_apply (t : ℝ) : invZeroMap t = if t = 0 then {0} else {t⁻¹} := by rfl

/-- Because $0^{-1} = 0$ in `ℝ`, `invZeroMap t` agrees everywhere with `{t⁻¹}`. -/
theorem invZeroMap_eq_singleton_inv (t : ℝ) : invZeroMap t = {t⁻¹} := by
  by_cases ht : t = 0 <;> simp [invZeroMap_apply, ht]

/-- `invZeroMap` has nonempty values on $[0, 1]$. -/
theorem invZeroMap_nonempty (t : ℝ) : (invZeroMap t).Nonempty := by
  rw [invZeroMap_eq_singleton_inv]
  exact singleton_nonempty _

/-- `invZeroMap` has compact values on $[0, 1]$. -/
theorem isCompact_invZeroMap (t : ℝ) : IsCompact (invZeroMap t) := by
  rw [invZeroMap_eq_singleton_inv]
  exact isCompact_singleton

/-- Example 2.20 (`New_Arxiv_Version.tex:321`): `invZeroMap` is Borel-measurable on $[0, 1]$. -/
theorem isBorelSetValuedOn_invZeroMap : IsBorelSetValuedOn invZeroMap 0 1 := by
  rw [isBorelSetValuedOn_iff]
  have hgr : setValuedGraphOn invZeroMap 0 1 =
      (Icc (0 : ℝ) 1 ×ˢ univ) ∩ (fun p : ℝ × ℝ ↦ p.2 - p.1⁻¹) ⁻¹' {0} := by
    ext ⟨t, x⟩
    simp only [mem_setValuedGraphOn_iff, invZeroMap_eq_singleton_inv, mem_singleton_iff,
      mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage, sub_eq_zero]
  rw [hgr]
  exact (measurableSet_Icc.prod MeasurableSet.univ).inter
    ((measurable_snd.sub (measurable_inv.comp measurable_fst)) (measurableSet_singleton 0))

/-- Example 2.20 (`New_Arxiv_Version.tex:326`): $t \mapsto t^{-1}$ is not Lebesgue integrable on
$[0, 1]$. -/
theorem not_integrableOn_inv_Icc : ¬ IntegrableOn (fun t : ℝ ↦ t⁻¹) (Icc (0 : ℝ) 1) volume := by
  intro hint
  have hI : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hint
  rw [intervalIntegrable_inv_iff] at hI
  rcases hI with h01 | hnot
  · norm_num at h01
  · exact hnot left_mem_uIcc

/-- Example 2.20 (`New_Arxiv_Version.tex:321-325`): every measurable selection $f$ of `invZeroMap`
on $[0, 1]$ satisfies $f(t) = t^{-1}$ almost everywhere on $[0, 1]$. -/
theorem measurableSelection_invZeroMap_ae_eq_inv {f : ℝ → ℝ}
    (hf : IsMeasurableSelectionOn invZeroMap f 0 1) :
    f =ᵐ[volume.restrict (Icc 0 1)] (fun t : ℝ ↦ t⁻¹) := by
  filter_upwards [(isMeasurableSelectionOn_iff.mp hf).2] with t ht
  rw [invZeroMap_eq_singleton_inv, mem_singleton_iff] at ht
  exact ht

/-- Example 2.20 (`New_Arxiv_Version.tex:321-325`): every measurable selection $f$ of `invZeroMap`
on $[0, 1]$ satisfies $f(t) = t^{-1}$ almost everywhere on $(0, 1]$. -/
theorem measurableSelection_invZeroMap_ae_eq_inv_Ioc {f : ℝ → ℝ}
    (hf : IsMeasurableSelectionOn invZeroMap f 0 1) :
    f =ᵐ[volume.restrict (Ioc 0 1)] (fun t : ℝ ↦ t⁻¹) :=
  ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    (measurableSelection_invZeroMap_ae_eq_inv hf)

/-- Example 2.20 (`New_Arxiv_Version.tex:325-327`): no measurable selection of `invZeroMap` on
$[0, 1]$ is Lebesgue integrable on $[0, 1]$. -/
theorem not_integrableOn_of_isMeasurableSelectionOn_invZeroMap {f : ℝ → ℝ}
    (hf : IsMeasurableSelectionOn invZeroMap f 0 1) :
    ¬ IntegrableOn f (Icc (0 : ℝ) 1) volume := by
  intro hint
  exact not_integrableOn_inv_Icc (hint.congr_fun_ae (measurableSelection_invZeroMap_ae_eq_inv hf))

/-- Example 2.20 (`New_Arxiv_Version.tex:327-328`): `invZeroMap` admits no integrable selection on
$[0, 1]$. -/
theorem not_exists_isIntegrableAESelectionOn_invZeroMap :
    ¬ ∃ f : ℝ → ℝ, IsIntegrableAESelectionOn invZeroMap f 0 1 := by
  rintro ⟨f, hf⟩
  exact not_integrableOn_of_isMeasurableSelectionOn_invZeroMap hf.isMeasurableSelectionOn
    hf.integrableOn

/-- Example 2.20 (`New_Arxiv_Version.tex:328-332`): for every $\rho \in \mathbb{R}$ and
$u \in [0, 1]$, ${}_0\mathfrak{J}^\rho F(u) = \emptyset$. -/
theorem setValuedRLIntegral_invZeroMap (ρ u : ℝ) :
    setValuedRLIntegral ρ 0 1 invZeroMap u = ∅ := by
  ext y
  simp only [mem_setValuedRLIntegral_iff, mem_empty_iff_false, iff_false]
  rintro ⟨f, hf, -, -⟩
  exact not_exists_isIntegrableAESelectionOn_invZeroMap ⟨f, hf⟩

/-- Remark 2.21 (`New_Arxiv_Version.tex:334-342`): nonempty compact values and Borel
measurability alone do not guarantee the existence of an integrable selection or nonemptiness of
the set-valued Riemann–Liouville fractional integral: `invZeroMap` has nonempty compact values on
$[0, 1]$ and is Borel-measurable, yet admits no integrable selection and has empty fractional
integral ${}_0\mathfrak{J}^\rho F(u) = \emptyset$ for all $\rho > 0$ and $u \in [0, 1]$. -/
theorem remark_nonempty_compact_without_integrable_selection :
    (∀ t ∈ Icc (0 : ℝ) 1, (invZeroMap t).Nonempty ∧ IsCompact (invZeroMap t)) ∧
    IsBorelSetValuedOn invZeroMap 0 1 ∧
    (¬ ∃ f : ℝ → ℝ, IsIntegrableAESelectionOn invZeroMap f 0 1) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ u ∈ Icc (0 : ℝ) 1, setValuedRLIntegral ρ 0 1 invZeroMap u = ∅) :=
  ⟨fun t _ ↦ ⟨invZeroMap_nonempty t, isCompact_invZeroMap t⟩,
   isBorelSetValuedOn_invZeroMap,
   not_exists_isIntegrableAESelectionOn_invZeroMap,
   fun ρ _ u _ ↦ setValuedRLIntegral_invZeroMap ρ u⟩

end Papers.arxiv_2512_23584

end
