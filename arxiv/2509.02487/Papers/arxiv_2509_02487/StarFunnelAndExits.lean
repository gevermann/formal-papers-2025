module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayur Sawant, Abdelhamid Tayebi,
   "Constrained Stabilization on the n-Sphere with Conic and Star-shaped Constraints",
   arXiv:2509.02487v1, https://arxiv.org/abs/2509.02487v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02487.StarAngleLyapunov

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Geodesic Funnel Regions, Sufficient Separation, Exit Characterization, and Fact 4

Geodesic funnel regions `R_i` (`\label{definition:Ri}`, `\label{definition:Ri_forspecialindex}`),
active obstacle indices `I_a` (`\label{definition:Ia}`), Assumption 2 (`SufficientSeparation`,
`\label{assumption:sufficient_separation}`), exit characterization Fact 3
(`\label{fact:only_one_exit}`), and radial-separation descent on `V_i ∩ R_i` Fact 4
(`\label{fact:for_vi}`) for `arXiv:2509.02487`.

## Main declarations

* `Papers.«arxiv-2509.02487».StarControlParams.withKappa`: parameter update replacing `κ`.
* `Papers.«arxiv-2509.02487».starActiveIndexSet`,
  `Papers.«arxiv-2509.02487».starGeodesicUnion`,
  `Papers.«arxiv-2509.02487».starFunnelR`,
  `Papers.«arxiv-2509.02487».starFunnelUnion`: active index set `I_a` (Eq. (27)), geodesic
  shadow union `S_i` (Eq. (28)), funnel regions `R_i` (Eqs. (29)–(30)), and `R` (Eq. (31)).
* `Papers.«arxiv-2509.02487».SufficientSeparation`: Assumption 2
  (`\label{assumption:sufficient_separation}`).
* `Papers.«arxiv-2509.02487».star_tangentCone_funnel_iff`: Fact 3 (`\label{fact:only_one_exit}`).
* `Papers.«arxiv-2509.02487».star_radialSep_deriv_le_neg_on_VSet`: Fact 4
  (`\label{fact:for_vi}`).

## Source correspondence

`main.tex` (`arXiv:2509.02487`), Section 5.2 and
Appendices A.10–A.11: `\label{definition:Ia}` (`starActiveIndexSet`), `\label{definition:Si}`
(`starGeodesicUnion`), `\label{definition:Ri}` and `\label{definition:Ri_forspecialindex}`
(`starFunnelR`), `\label{collection_of_all_Ri}` (`starFunnelUnion`),
`\label{assumption:sufficient_separation}` (`SufficientSeparation`),
`\label{fact:only_one_exit}` (`star_tangentCone_funnel_iff`), and
`\label{fact:for_vi}` (`star_radialSep_deriv_le_neg_on_VSet`).
-/

public section

open Filter Metric Set
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2509_02487

/-! ### Active Obstacle Indices, Geodesic Shadows, Funnel Regions, and Assumption 2 -/

section FunnelDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- Update the repulsive gain `κ` in `StarControlParams` while preserving geometry and `k₁`. -/
@[expose] def StarControlParams.withKappa (P : StarControlParams E ι) (κ' : ℝ)
    (hκ' : 0 < κ') : StarControlParams E ι :=
  { P with κ := κ', hκ := hκ' }

theorem StarControlParams.withKappa_def (P : StarControlParams E ι) (κ' : ℝ) (hκ' : 0 < κ') :
    P.withKappa κ' hκ' = { P with κ := κ', hκ := hκ' } := (rfl)

@[simp]
theorem StarControlParams.withKappa_xd (P : StarControlParams E ι) (κ' : ℝ) (hκ' : 0 < κ') :
    (P.withKappa κ' hκ').xd = P.xd := (rfl)

@[simp]
theorem StarControlParams.withKappa_U (P : StarControlParams E ι) (κ' : ℝ) (hκ' : 0 < κ') :
    (P.withKappa κ' hκ').U = P.U := (rfl)

@[simp]
theorem StarControlParams.withKappa_g (P : StarControlParams E ι) (κ' : ℝ) (hκ' : 0 < κ') :
    (P.withKappa κ' hκ').g = P.g := (rfl)

@[simp]
theorem StarControlParams.withKappa_ε (P : StarControlParams E ι) (κ' : ℝ) (hκ' : 0 < κ') :
    (P.withKappa κ' hκ').ε = P.ε := (rfl)

@[simp]
theorem StarControlParams.withKappa_k₁ (P : StarControlParams E ι) (κ' : ℝ) (hκ' : 0 < κ') :
    (P.withKappa κ' hκ').k₁ = P.k₁ := (rfl)

@[simp]
theorem StarControlParams.withKappa_κ (P : StarControlParams E ι) (κ' : ℝ) (hκ' : 0 < κ') :
    (P.withKappa κ' hκ').κ = κ' := (rfl)

/-- Active obstacle index set `I_a = {i ∈ I | -x_d ∉ D_ε(U_i)}` (Eq. (27) /
`\label{definition:Ia}`). -/
@[expose] def starActiveIndexSet (P : StarControlParams E ι) : Set ι :=
  {i : ι | -P.xd ∉ dilation P.ε (P.U i)}

theorem starActiveIndexSet_def (P : StarControlParams E ι) :
    starActiveIndexSet P = {i : ι | -P.xd ∉ dilation P.ε (P.U i)} := (rfl)

@[simp, grind =]
theorem mem_starActiveIndexSet {P : StarControlParams E ι} {i : ι} :
    i ∈ starActiveIndexSet P ↔ -P.xd ∉ dilation P.ε (P.U i) := Iff.rfl

/-- Under Assumption 1 and `ε < 1 - cos δ`, at most one obstacle dilation contains `-x_d`, so
`I \ I_a` is a subsingleton. -/
theorem starActiveIndexSet_compl_subsingleton (P : StarControlParams E ι) :
    (starActiveIndexSet P)ᶜ.Subsingleton := by
  intro i hi j hj
  rw [Set.mem_compl_iff, mem_starActiveIndexSet, not_not] at hi hj
  by_contra hne
  exact Set.disjoint_left.1
    (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hne) hi hj

/-- Geodesic shadow union `S_i(y) = ⋃_{x ∈ D_ε(U_i)} G(x, y)` (Eq. (28) /
`\label{definition:Si}`). -/
@[expose] noncomputable def starGeodesicUnion (P : StarControlParams E ι) (i : ι)
    (y : sphere (0 : E) 1) : Set (sphere (0 : E) 1) :=
  ⋃ x ∈ dilation P.ε (P.U i), geodesicSet x y

theorem starGeodesicUnion_def (P : StarControlParams E ι) (i : ι) (y : sphere (0 : E) 1) :
    starGeodesicUnion P i y = ⋃ x ∈ dilation P.ε (P.U i), geodesicSet x y := (rfl)

@[simp, grind =]
theorem mem_starGeodesicUnion {P : StarControlParams E ι} {i : ι}
    {y x : sphere (0 : E) 1} :
    x ∈ starGeodesicUnion P i y ↔ ∃ z ∈ dilation P.ε (P.U i), x ∈ geodesicSet z y := by
  simp [starGeodesicUnion]

theorem dilation_subset_starGeodesicUnion (P : StarControlParams E ι) (i : ι)
    (y : sphere (0 : E) 1) :
    dilation P.ε (P.U i) ⊆ starGeodesicUnion P i y := fun z hz ↦
  mem_starGeodesicUnion.2 ⟨z, hz, left_mem_geodesicSet z y⟩

/-- Funnel region `R_i` (Eq. (29) / `\label{definition:Ri}` for `i ∈ I_a`, and Eq. (30) /
`\label{definition:Ri_forspecialindex}` for `i ∉ I_a`). -/
@[expose] noncomputable def starFunnelR (P : StarControlParams E ι) (i : ι) :
    Set (sphere (0 : E) 1) := by
  classical
  exact if i ∈ starActiveIndexSet P then
    {x ∈ starGeodesicUnion P i P.xd \ interior (P.U i) |
      sphericalSetSep P.xd (dilation P.ε (P.U i)) ≤ sphericalSep (x : E) (P.xd : E)}
  else
    starGeodesicUnion P i (-P.xd) \ interior (P.U i)

theorem starFunnelR_eq_of_mem_active {P : StarControlParams E ι} {i : ι}
    (hi : i ∈ starActiveIndexSet P) :
    starFunnelR P i =
      {x ∈ starGeodesicUnion P i P.xd \ interior (P.U i) |
        sphericalSetSep P.xd (dilation P.ε (P.U i)) ≤ sphericalSep (x : E) (P.xd : E)} := by
  classical simp [starFunnelR, hi]

theorem starFunnelR_eq_of_notMem_active {P : StarControlParams E ι} {i : ι}
    (hi : i ∉ starActiveIndexSet P) :
    starFunnelR P i = starGeodesicUnion P i (-P.xd) \ interior (P.U i) := by
  classical simp [starFunnelR, hi]

theorem starFunnelR_subset_compl_interior (P : StarControlParams E ι) (i : ι) :
    starFunnelR P i ⊆ (interior (P.U i))ᶜ := by
  intro x hx
  by_cases hi : i ∈ starActiveIndexSet P
  · rw [starFunnelR_eq_of_mem_active hi] at hx; exact hx.1.2
  · rw [starFunnelR_eq_of_notMem_active hi] at hx; exact hx.2

/-- Every `ε`-neighborhood `N_ε(U_i)` is contained in `R_i`. -/
theorem pNeighborhood_subset_starFunnelR (P : StarControlParams E ι) (i : ι) :
    pNeighborhood P.ε (P.U i) ⊆ starFunnelR P i := by
  intro x hx
  by_cases hi : i ∈ starActiveIndexSet P
  · rw [starFunnelR_eq_of_mem_active hi]
    refine ⟨⟨dilation_subset_starGeodesicUnion P i P.xd hx.1, hx.2⟩, ?_⟩
    rw [sphericalSep_comm (x : E) (P.xd : E)]
    exact sphericalSetSep_le_of_mem hx.1
  · rw [starFunnelR_eq_of_notMem_active hi]
    exact ⟨dilation_subset_starGeodesicUnion P i (-P.xd) hx.1, hx.2⟩

/-- Union `R = ⋃_{i ∈ I} R_i` of all funnel regions (Eq. (31) / `\label{collection_of_all_Ri}`).
-/
@[expose] noncomputable def starFunnelUnion (P : StarControlParams E ι) :
    Set (sphere (0 : E) 1) :=
  ⋃ i, starFunnelR P i

theorem starFunnelUnion_def (P : StarControlParams E ι) :
    starFunnelUnion P = ⋃ i, starFunnelR P i := (rfl)

@[simp, grind =]
theorem mem_starFunnelUnion {P : StarControlParams E ι} {x : sphere (0 : E) 1} :
    x ∈ starFunnelUnion P ↔ ∃ i, x ∈ starFunnelR P i := Set.mem_iUnion

/-- **Assumption 2** (`\label{assumption:sufficient_separation}`): the funnel sets `R_i` and
`R_j` are pairwise disjoint for all `i ≠ j`. -/
def SufficientSeparation (P : StarControlParams E ι) : Prop :=
  ∀ i j : ι, i ≠ j → Disjoint (starFunnelR P i) (starFunnelR P j)

theorem sufficientSeparation_def (P : StarControlParams E ι) :
    SufficientSeparation P ↔
      ∀ i j : ι, i ≠ j → Disjoint (starFunnelR P i) (starFunnelR P j) := Iff.rfl

private lemma dilation_mono {r : ℝ} {A B : Set (sphere (0 : E) 1)} (hAB : A ⊆ B) :
    dilation r A ⊆ dilation r B := by
  rintro x ⟨⟨a, ha⟩, hle⟩
  refine ⟨⟨a, hAB ha⟩, le_trans ?_ hle⟩
  exact le_csInf ⟨sphericalSep (x : E) (a : E), a, ha, rfl⟩
    fun _ ⟨b, hb, heq⟩ ↦ heq ▸ sphericalSetSep_le_of_mem (hAB hb)

private lemma notMem_geodesicSet_neg_of_ne {z y x : sphere (0 : E) 1}
    (hzny : z ≠ -y) : x ∈ geodesicSet z y → x ≠ -y := by
  intro hx hxy
  obtain ⟨c₁, c₂, hc1, hc2, hxc⟩ := (mem_geodesicSet_iff_mem_convexCone hzny).1 hx
  rw [hxy, coe_neg_sphere] at hxc
  have h1 : (1 + c₂) • (y : E) = (-c₁) • (z : E) := by
    calc (1 + c₂) • (y : E) = (y : E) + c₂ • (y : E) := by module
      _ = (- (c₁ • (z : E) + c₂ • (y : E))) + c₂ • (y : E) := by rw [← hxc, neg_neg]
      _ = (-c₁) • (z : E) := by module
  have hn : ‖(1 + c₂) • (y : E)‖ = ‖(-c₁) • (z : E)‖ := congrArg norm h1
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hc1, norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere z, mul_one, mul_one] at hn
  subst hn
  have hz_eq : (z : E) = -(y : E) := by
    have h2 : (1 + c₂) • ((z : E) + (y : E)) = 0 := by
      rw [smul_add, add_comm ((1 + c₂) • (z : E)), h1]; module
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h2).resolve_left (by linarith))
  exact hzny (Subtype.ext (hz_eq.trans (coe_neg_sphere y).symm))

private lemma geodesicSet_subset_of_mem_geodesicSet {z y x : sphere (0 : E) 1}
    (hzny : z ≠ -y) (hx : x ∈ geodesicSet z y) :
    geodesicSet x y ⊆ geodesicSet z y := by
  have hxny : x ≠ -y := notMem_geodesicSet_neg_of_ne hzny hx
  intro w hw
  obtain ⟨a₁, a₂, ha1, ha2, hwc⟩ := (mem_geodesicSet_iff_mem_convexCone hxny).1 hw
  obtain ⟨c₁, c₂, hc1, hc2, hxc⟩ := (mem_geodesicSet_iff_mem_convexCone hzny).1 hx
  refine (mem_geodesicSet_iff_mem_convexCone hzny).2
    ⟨a₁ * c₁, a₁ * c₂ + a₂, mul_nonneg ha1 hc1, by positivity, ?_⟩
  rw [hwc, hxc]; module

/-- The target `P.xd` never lies in any funnel region `R_i`. -/
theorem xd_notMem_starFunnelR (P : StarControlParams E ι) (i : ι) :
    P.xd ∉ starFunnelR P i := by
  intro hx
  by_cases hi : i ∈ starActiveIndexSet P
  · rw [starFunnelR_eq_of_mem_active hi] at hx
    obtain ⟨z₀, hz₀, _⟩ := mem_starGeodesicUnion.1 hx.1.1
    have hsep_le : sphericalSetSep P.xd (dilation P.ε (P.U i)) ≤ 0 := by
      simpa [sphericalSep_self P.xd.2] using hx.2
    have hb : BddBelow ((fun w : sphere (0 : E) 1 ↦ sphericalSep (P.xd : E) (w : E)) ''
        dilation P.ε (P.U i)) :=
      ⟨0, by rintro _ ⟨w, _, rfl⟩; exact sphericalSep_nonneg P.xd.2 w.2⟩
    have hex_seq : ∀ n : ℕ, ∃ z ∈ dilation P.ε (P.U i),
        sphericalSep (P.xd : E) (z : E) < 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hne_im : ((fun w : sphere (0 : E) 1 ↦ sphericalSep (P.xd : E) (w : E)) ''
          dilation P.ε (P.U i)).Nonempty := ⟨_, z₀, hz₀, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := (csInf_lt_iff hb hne_im).1 (lt_of_le_of_lt hsep_le hpos)
      exact ⟨z, hz, hlt⟩
    choose z hzD hz_sep using hex_seq
    have htend : Tendsto z atTop (𝓝 P.xd) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (2 : ℝ)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).sqrt.trans_eq
            (by simp))
        (Eventually.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall fun n ↦ ?_)
      have hdsq : dist (z n) P.xd ^ 2 ≤ 2 / ((n : ℝ) + 1) := by
        rw [dist_sq_unitSphere_eq, ← sphericalSep_apply, sphericalSep_comm]
        have h2 := mul_le_mul_of_nonneg_left (hz_sep n).le zero_le_two
        rwa [mul_one_div] at h2
      rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1))] at hdsq
      exact (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 hdsq
    have hxdD : P.xd ∈ dilation P.ε (P.U i) :=
      (isClosed_dilation P.ε (P.U i)).mem_of_tendsto htend (Eventually.of_forall hzD)
    exact P.hxd_safe (dilation_mono (fun y hy ↦ mem_combinedUnsafeSet.2 ⟨i, hy⟩) hxdD)
  · rw [starFunnelR_eq_of_notMem_active hi] at hx
    obtain ⟨z, hz, hxz⟩ := mem_starGeodesicUnion.1 hx.1
    refine notMem_geodesicSet_neg_of_ne (fun h ↦ ?_) hxz (neg_neg P.xd).symm
    rw [neg_neg] at h
    exact P.hxd_safe (dilation_mono (fun y hy ↦ mem_combinedUnsafeSet.2 ⟨i, hy⟩) (h ▸ hz))

/-- For `i ∈ I_a`, `-P.xd` does not lie in `R_i`. -/
theorem neg_xd_notMem_starFunnelR_of_mem_active (P : StarControlParams E ι) {i : ι}
    (hi : i ∈ starActiveIndexSet P) :
    -P.xd ∉ starFunnelR P i := by
  rw [starFunnelR_eq_of_mem_active hi]; rintro ⟨⟨hxS, _⟩, _⟩
  obtain ⟨z, hz, hxz⟩ := mem_starGeodesicUnion.1 hxS
  exact notMem_geodesicSet_neg_of_ne (fun h ↦ hi (h ▸ hz)) hxz rfl

/-- Under Assumption 2, `(R_i ∩ M_0) \ Z_i ⊆ F_i`. -/
theorem starFunnelR_diff_starZSet_subset_starDomainF (P : StarControlParams E ι)
    (hsep : SufficientSeparation P) (i : ι) :
    (starFunnelR P i ∩ erodedFreeSpace 0 (combinedUnsafeSet P.U)) \ starZSet P i ⊆
      starDomainF P i := by
  rintro x ⟨⟨hxR, hxM₀⟩, hxZ⟩
  refine ⟨?_, fun hneg ↦ hxZ (Or.inr (hneg ▸ left_mem_geodesicSet (-P.g i) (-P.xd)))⟩
  by_cases hMε : x ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U)
  · exact Or.inr hMε
  · left; rw [mem_erodedFreeSpace, not_and_or] at hMε
    rcases hMε with hxi | hall
    · exact False.elim ((erodedFreeSpace_zero_eq (combinedUnsafeSet P.U) ▸ hxM₀) (not_not.1 hxi))
    · push Not at hall; obtain ⟨a, haU, hlt⟩ := hall
      obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 haU
      have hxNj : x ∈ pNeighborhood P.ε (P.U j) :=
        ⟨⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans hlt.le⟩,
          fun hti ↦ (erodedFreeSpace_zero_eq (combinedUnsafeSet P.U) ▸ hxM₀)
            (interior_mono (fun y hy ↦ mem_combinedUnsafeSet.2 ⟨j, hy⟩) hti)⟩
      by_cases hji : j = i
      · rwa [← hji]
      · exact False.elim (Set.disjoint_left.1 (hsep j i hji)
          (pNeighborhood_subset_starFunnelR P j hxNj) hxR)

private lemma continuousOn_geodesicParam_left_of_ne_neg {y : sphere (0 : E) 1}
    {K : Set (sphere (0 : E) 1)} (hK : -y ∉ K) :
    ContinuousOn (fun p : sphere (0 : E) 1 × ℝ ↦ geodesicParam p.1 y p.2) (K ×ˢ Icc 0 1) := by
  intro ⟨z, t⟩ ⟨hzK, _⟩
  have hzny : z ≠ -y := fun h ↦ hK (h ▸ hzK)
  by_cases hzy : z = y
  · subst hzy
    rw [Metric.continuousWithinAt_iff]; intro r hr
    refine ⟨min (r / 2) 1, lt_min (half_pos hr) zero_lt_one, fun ⟨w, s⟩ ⟨hwK, hs⟩ hdist ↦ ?_⟩
    rw [geodesicParam_self]
    have hwny : w ≠ -z := fun h ↦ hK (h ▸ hwK)
    have hdw : dist w z < min (r / 2) 1 := (le_max_left _ _).trans_lt hdist
    have hdw_r : dist w z < r / 2 := lt_of_lt_of_le hdw (min_le_left _ _)
    by_cases hwz : w = z
    · subst hwz; simpa using hr
    · have hgt1 : -1 < ⟪(w : E), (z : E)⟫ :=
        lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere w)
          (norm_eq_of_mem_sphere z)) fun h ↦ hwny (Subtype.ext
            ((inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere w)
              (norm_eq_of_mem_sphere z)).1 h.symm))
      have hlt1 : ⟪(w : E), (z : E)⟫ < 1 :=
        (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere w)
          (norm_eq_of_mem_sphere z)).2 (Subtype.coe_ne_coe.2 hwz)
      set θ := Real.arccos ⟪(w : E), (z : E)⟫
      have hθ0 : 0 < θ := Real.arccos_pos.2 hlt1
      have hθpi : θ < Real.pi := Real.arccos_lt_pi.2 hgt1
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      have hcos_ge : ⟪(w : E), (z : E)⟫ ≤ ⟪(geodesicParam w z s : E), (z : E)⟫ := by
        rw [coe_geodesicParam_of_ne hwz hwny, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow,
          mul_one]
        have hcosθ : Real.cos θ = ⟪(w : E), (z : E)⟫ := Real.cos_arccos hgt1.le hlt1.le
        have htrig : Real.sin ((1 - s) * θ) * Real.cos θ + Real.sin (s * θ) =
            Real.sin θ * Real.cos ((1 - s) * θ) := by
          have : s * θ = θ - (1 - s) * θ := by ring
          rw [this, Real.sin_sub]; ring
        have hval : (Real.sin ((1 - s) * θ) / Real.sin θ) * ⟪(w : E), (z : E)⟫ +
            Real.sin (s * θ) / Real.sin θ = Real.cos ((1 - s) * θ) := by
          rw [← hcosθ, div_mul_eq_mul_div, ← add_div, htrig, mul_div_cancel_left₀ _ hsin_pos.ne']
        rw [hval, ← hcosθ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.2 hs.2) hθ0.le) hθpi.le
          (mul_le_of_le_one_left hθ0.le (sub_le_self _ hs.1))
      have hdsq_g : dist (geodesicParam w z s) z ^ 2 ≤ dist w z ^ 2 := by
        rw [dist_sq_unitSphere_eq, dist_sq_unitSphere_eq]; linarith
      have hd_g : dist (geodesicParam w z s) z ≤ dist w z :=
        (sq_le_sq₀ dist_nonneg dist_nonneg).1 hdsq_g
      linarith
  · have hopen : IsOpen {w : sphere (0 : E) 1 | w ≠ y ∧ w ≠ -y} := isOpen_ne.inter isOpen_ne
    have hcont_on : ContinuousOn (fun p : sphere (0 : E) 1 × ℝ ↦ geodesicParam p.1 y p.2)
        ({w : sphere (0 : E) 1 | w ≠ y ∧ w ≠ -y} ×ˢ univ) := by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      have heq : ∀ p ∈ ({w : sphere (0 : E) 1 | w ≠ y ∧ w ≠ -y} ×ˢ (univ : Set ℝ)),
          (geodesicParam p.1 y p.2 : E) =
            (Real.sin ((1 - p.2) * Real.arccos ⟪(p.1 : E), (y : E)⟫) /
                Real.sin (Real.arccos ⟪(p.1 : E), (y : E)⟫)) • (p.1 : E) +
              (Real.sin (p.2 * Real.arccos ⟪(p.1 : E), (y : E)⟫) /
                Real.sin (Real.arccos ⟪(p.1 : E), (y : E)⟫)) • (y : E) :=
        fun p hp ↦ coe_geodesicParam_of_ne hp.1.1 hp.1.2 p.2
      refine ContinuousOn.congr ?_ heq
      intro p hp
      have hsin_ne : Real.sin (Real.arccos ⟪(p.1 : E), (y : E)⟫) ≠ 0 := by
        have hgt1 : -1 < ⟪(p.1 : E), (y : E)⟫ :=
          lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere p.1)
            (norm_eq_of_mem_sphere y)) fun h ↦ hp.1.2 (Subtype.ext
              ((inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere p.1)
                (norm_eq_of_mem_sphere y)).1 h.symm))
        have hlt1 : ⟪(p.1 : E), (y : E)⟫ < 1 :=
          (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere p.1)
            (norm_eq_of_mem_sphere y)).2 (Subtype.coe_ne_coe.2 hp.1.1)
        exact (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 hlt1)
          (Real.arccos_lt_pi.2 hgt1)).ne'
      have harc : Continuous fun q : sphere (0 : E) 1 × ℝ ↦
          Real.arccos ⟪(q.1 : E), (y : E)⟫ := by fun_prop
      exact (((Real.continuous_sin.comp
          ((continuous_const.sub continuous_snd).mul harc)).continuousWithinAt.div
        (Real.continuous_sin.comp harc).continuousWithinAt hsin_ne).smul
        (continuous_subtype_val.comp continuous_fst).continuousWithinAt).add
        (((Real.continuous_sin.comp (continuous_snd.mul harc)).continuousWithinAt.div
        (Real.continuous_sin.comp harc).continuousWithinAt hsin_ne).smul
          continuousWithinAt_const)
    exact (hcont_on.continuousAt
      ((hopen.prod isOpen_univ).mem_nhds ⟨⟨hzy, hzny⟩, trivial⟩)).continuousWithinAt

private lemma continuousOn_geodesicParam_Icc_of_ne_neg {z y : sphere (0 : E) 1}
    (hzny : z ≠ -y) : ContinuousOn (fun t : ℝ ↦ geodesicParam z y t) (Icc 0 1) := by
  have h1 := continuousOn_geodesicParam_left_of_ne_neg
    (show -y ∉ ({z} : Set (sphere (0 : E) 1)) by simp [Ne.symm hzny])
  exact h1.comp (continuous_const.prodMk continuous_id).continuousOn
    fun t ht ↦ ⟨mem_singleton z, ht⟩

/-- In finite dimensions, every funnel region `R_i` is closed and compact. -/
theorem isClosed_starFunnelR [FiniteDimensional ℝ E] (P : StarControlParams E ι) (i : ι) :
    IsClosed (starFunnelR P i) := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hS_closed : ∀ {y : sphere (0 : E) 1}, -y ∉ dilation P.ε (P.U i) →
      IsClosed (starGeodesicUnion P i y) := fun {y} hny ↦ by
    have hcomp : IsCompact ((dilation P.ε (P.U i)) ×ˢ Icc (0 : ℝ) 1) :=
      (isClosed_dilation P.ε (P.U i)).isCompact.prod isCompact_Icc
    have himg : starGeodesicUnion P i y =
        (fun p : sphere (0 : E) 1 × ℝ ↦ geodesicParam p.1 y p.2) ''
          ((dilation P.ε (P.U i)) ×ˢ Icc 0 1) := by
      ext x; simp only [mem_starGeodesicUnion, mem_geodesicSet, Set.mem_image, Set.mem_prod,
        Set.mem_Icc]
      exact ⟨fun ⟨z, hz, t, ht0, ht1, ht⟩ ↦ ⟨⟨z, t⟩, ⟨hz, ht0, ht1⟩, ht⟩,
        fun ⟨⟨z, t⟩, ⟨hz, ht0, ht1⟩, ht⟩ ↦ ⟨z, hz, t, ht0, ht1, ht⟩⟩
    rw [himg]
    exact (hcomp.image_of_continuousOn (continuousOn_geodesicParam_left_of_ne_neg hny)).isClosed
  have hsep_cont : Continuous fun x : sphere (0 : E) 1 ↦ sphericalSep (x : E) (P.xd : E) := by
    simp only [sphericalSep_apply]; fun_prop
  by_cases hi : i ∈ starActiveIndexSet P
  · rw [starFunnelR_eq_of_mem_active hi]
    exact ((hS_closed hi).inter isOpen_interior.isClosed_compl).inter
      (isClosed_le continuous_const hsep_cont)
  · rw [starFunnelR_eq_of_notMem_active hi]
    have hxd_not : -(-P.xd) ∉ dilation P.ε (P.U i) := by
      rw [neg_neg]; exact fun h ↦ P.hxd_safe (dilation_mono
        (fun y hy ↦ mem_combinedUnsafeSet.2 ⟨i, hy⟩) h)
    exact (hS_closed hxd_not).inter isOpen_interior.isClosed_compl

theorem isCompact_starFunnelR [FiniteDimensional ℝ E] (P : StarControlParams E ι) (i : ι) :
    IsCompact (starFunnelR P i) :=
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  (isClosed_starFunnelR P i).isCompact

private lemma exists_geodesic_step_in_dilation_of_mem_unsafe (P : StarControlParams E ι) {i : ι}
    {z : sphere (0 : E) 1} (hz : z ∈ P.U i) (_hz_ne_xd : z ≠ P.xd) (hz_ne_neg_xd : z ≠ -P.xd) :
    ∃ t ∈ Ioo (0 : ℝ) 1, geodesicParam z P.xd t ∈ dilation P.ε (P.U i) := by
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ geodesicParam z P.xd t) (Icc 0 1) 0 :=
    (continuousOn_geodesicParam_Icc_of_ne_neg hz_ne_neg_xd) 0 ⟨le_rfl, zero_le_one⟩
  have hmem : (fun t : ℝ ↦ geodesicParam z P.xd t) ⁻¹' openSphericalCap (z : E) (1 - P.ε) ∈
      nhdsWithin (0 : ℝ) (Icc 0 1) :=
    hcont.preimage_mem_nhdsWithin ((isOpen_openSphericalCap (z : E) (1 - P.ε)).mem_nhds
      (by simp [mem_openSphericalCap, norm_eq_of_mem_sphere z, P.hε_pos]))
  rw [Metric.nhdsWithin_basis_ball.mem_iff] at hmem
  obtain ⟨δ, hδ0, hδ_sub⟩ := hmem
  refine ⟨min (δ / 2) (1 / 2), ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, ?_⟩
  set t := min (δ / 2) (1 / 2)
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have ht_cap : geodesicParam z P.xd t ∈ openSphericalCap (z : E) (1 - P.ε) :=
    hδ_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_ioo.1]
      linarith [min_le_left (δ / 2) (1 / 2)], ⟨ht_ioo.1.le, ht_ioo.2.le⟩⟩
  refine ⟨P.unsafe_nonempty i, (sphericalSetSep_le_of_mem hz).trans ?_⟩
  rw [sphericalSep_apply]
  linarith [mem_openSphericalCap.1 ht_cap]

/-- For `i ∈ I_a` in finite dimensions, `d_s(x_d, R_i) = d_s(x_d, D_ε(U_i))`, and
`P(x_d, R_i) = {x ∈ R_i | d_s(x, x_d) = d_s(x_d, D_ε(U_i))}`. -/
theorem sphericalSetSep_xd_starFunnelR_eq [FiniteDimensional ℝ E]
    (P : StarControlParams E ι) {i : ι} (hi : i ∈ starActiveIndexSet P) :
    sphericalSetSep P.xd (starFunnelR P i) = sphericalSetSep P.xd (dilation P.ε (P.U i)) := by
  have hD_ne : (dilation P.ε (P.U i)).Nonempty :=
    ⟨P.g i, P.unsafe_nonempty i, (sphericalSetSep_le_of_mem (P.hg_star i).1.1).trans
      (by rw [sphericalSep_self (P.g i).2]; exact P.hε_pos.le)⟩
  obtain ⟨z₀, hz₀D, hz₀_min⟩ := exists_mem_sphericalSetSep_eq P.xd
    (isClosed_dilation P.ε (P.U i)) hD_ne
  have hz₀_not_int : z₀ ∉ interior (P.U i) := by
    intro hz₀_int
    have hz₀U : z₀ ∈ P.U i := interior_subset hz₀_int
    have hz₀_ne_xd : z₀ ≠ P.xd := fun h ↦ P.xd_notMem_unsafe i (h ▸ hz₀U)
    have hz₀_ne_nxd : z₀ ≠ -P.xd := fun h ↦ hi (h ▸ hz₀D)
    obtain ⟨t, ht_ioo, htD⟩ :=
      exists_geodesic_step_in_dilation_of_mem_unsafe P hz₀U hz₀_ne_xd hz₀_ne_nxd
    have hgt1 : -1 < ⟪(z₀ : E), (P.xd : E)⟫ :=
      lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere z₀)
        (norm_eq_of_mem_sphere P.xd)) fun h ↦ hz₀_ne_nxd (Subtype.ext
          ((inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere z₀)
            (norm_eq_of_mem_sphere P.xd)).1 h.symm))
    have hlt1 : ⟪(z₀ : E), (P.xd : E)⟫ < 1 :=
      (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere z₀)
        (norm_eq_of_mem_sphere P.xd)).2 (Subtype.coe_ne_coe.2 hz₀_ne_xd)
    let θ := Real.arccos ⟪(z₀ : E), (P.xd : E)⟫
    have hθ0 : 0 < θ := Real.arccos_pos.2 hlt1
    have hθpi : θ < Real.pi := Real.arccos_lt_pi.2 hgt1
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hcosθ : Real.cos θ = ⟪(z₀ : E), (P.xd : E)⟫ := Real.cos_arccos hgt1.le hlt1.le
    have htrig : Real.sin ((1 - t) * θ) * Real.cos θ + Real.sin (t * θ) =
        Real.sin θ * Real.cos ((1 - t) * θ) := by
      have : t * θ = θ - (1 - t) * θ := by ring
      rw [this, Real.sin_sub]; ring
    have hinner_gt : ⟪(z₀ : E), (P.xd : E)⟫ < ⟪(geodesicParam z₀ P.xd t : E), (P.xd : E)⟫ := by
      rw [coe_geodesicParam_of_ne hz₀_ne_xd hz₀_ne_nxd, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere P.xd, one_pow,
        mul_one, show (Real.sin ((1 - t) * θ) / Real.sin θ) * ⟪(z₀ : E), (P.xd : E)⟫ +
          Real.sin (t * θ) / Real.sin θ = Real.cos ((1 - t) * θ) from by
            rw [← hcosθ, div_mul_eq_mul_div, ← add_div, htrig,
              mul_div_cancel_left₀ _ hsin_pos.ne'], ← hcosθ]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.2 ht_ioo.2.le) hθ0.le)
        hθpi.le (mul_lt_of_lt_one_left hθ0 (sub_lt_self _ ht_ioo.1))
    have hlt_sep : sphericalSep (P.xd : E) (geodesicParam z₀ P.xd t : E) <
        sphericalSep (P.xd : E) (z₀ : E) := by
      rw [sphericalSep_apply, sphericalSep_apply, real_inner_comm (geodesicParam z₀ P.xd t : E),
        real_inner_comm (z₀ : E)]; linarith
    linarith [sphericalSetSep_le_of_mem (x := P.xd) htD, hz₀_min]
  have hz₀R : z₀ ∈ starFunnelR P i := pNeighborhood_subset_starFunnelR P i ⟨hz₀D, hz₀_not_int⟩
  refine le_antisymm ((sphericalSetSep_le_of_mem hz₀R).trans hz₀_min.le) ?_
  refine le_csInf ⟨_, ⟨z₀, hz₀R, rfl⟩⟩ (Set.forall_mem_image.2 fun x hxR ↦ ?_)
  rw [starFunnelR_eq_of_mem_active hi] at hxR
  rw [sphericalSep_comm]
  exact hxR.2

theorem mem_projSet_xd_starFunnelR_iff [FiniteDimensional ℝ E]
    (P : StarControlParams E ι) {i : ι} (hi : i ∈ starActiveIndexSet P)
    {x : sphere (0 : E) 1} :
    x ∈ projSet P.xd (starFunnelR P i) ↔
      x ∈ starFunnelR P i ∧
        sphericalSep (x : E) (P.xd : E) = sphericalSetSep P.xd (dilation P.ε (P.U i)) := by
  rw [mem_projSet, sphericalSetSep_xd_starFunnelR_eq P hi, sphericalSep_comm (P.xd : E)]

end FunnelDefinitions

/-! ### Exit Characterization of `R_i` (Fact 3 & Appendix A.10) -/

section FunnelExitFact3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- Aubin–Frankowska Bouligand contingent tangent cone `T_x(S)`
(`\cite[Def. 4.1.1]{aubin2009setvalued}`). -/
@[expose] def bouligandTangentCone (S : Set E) (x : E) : Set E :=
  {v : E | ∃ (c : ℕ → ℝ) (d : ℕ → E), Tendsto c atTop atTop ∧ Tendsto d atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, x + d n ∈ S) ∧ Tendsto (fun n ↦ c n • d n) atTop (𝓝 v)}

private lemma bouligandTangentCone_mono {S T : Set E} (hST : S ⊆ T) (x : E) :
    bouligandTangentCone S x ⊆ bouligandTangentCone T x := by
  rintro v ⟨c, d, hc, hd, hmem, hlim⟩
  exact ⟨c, d, hc, hd, hmem.mono fun _ h ↦ hST h, hlim⟩

private lemma bouligandTangentCone_inter_nhds {S U : Set E} {x : E} (hU : U ∈ 𝓝 x) :
    bouligandTangentCone (S ∩ U) x = bouligandTangentCone S x := by
  refine Set.Subset.antisymm (bouligandTangentCone_mono Set.inter_subset_left x) ?_
  rintro v ⟨c, d, hc, hd, hmem, hlim⟩
  have hU' : ∀ᶠ n in atTop, x + d n ∈ U :=
    ((continuousAt_const.add continuousAt_id).tendsto.comp hd).eventually
      (by simpa using hU)
  exact ⟨c, d, hc, hd, hmem.and hU', hlim⟩

theorem mem_erodedFreeSpace_eps_of_mem_projSet_xd_starFunnelR [FiniteDimensional ℝ E]
    (P : StarControlParams E ι) (hsep : SufficientSeparation P) {i : ι}
    (hi : i ∈ starActiveIndexSet P) {x : sphere (0 : E) 1}
    (hx : x ∈ projSet P.xd (starFunnelR P i))
    (hxM₀ : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    x ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := by
  obtain ⟨hxR, hx_sep⟩ := (mem_projSet_xd_starFunnelR_iff P hi).1 hx
  have hxd : x ≠ P.xd := xd_notMem_starFunnelR P i ∘ (· ▸ hxR)
  have hxnxd : x ≠ -P.xd := neg_xd_notMem_starFunnelR_of_mem_active P hi ∘ (· ▸ hxR)
  have hx_not_U : x ∉ P.U i := by
    intro hxU
    obtain ⟨t, ht_ioo, htD⟩ := exists_geodesic_step_in_dilation_of_mem_unsafe P hxU hxd hxnxd
    have hgt1 : -1 < ⟪(x : E), (P.xd : E)⟫ :=
      lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere x)
        (norm_eq_of_mem_sphere P.xd)) fun h ↦ hxnxd (Subtype.ext
          ((inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
            (norm_eq_of_mem_sphere P.xd)).1 h.symm))
    have hlt1 : ⟪(x : E), (P.xd : E)⟫ < 1 :=
      (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere x)
        (norm_eq_of_mem_sphere P.xd)).2 (Subtype.coe_ne_coe.2 hxd)
    let θ := Real.arccos ⟪(x : E), (P.xd : E)⟫
    have hθ0 : 0 < θ := Real.arccos_pos.2 hlt1
    have hθpi : θ < Real.pi := Real.arccos_lt_pi.2 hgt1
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hcosθ : Real.cos θ = ⟪(x : E), (P.xd : E)⟫ := Real.cos_arccos hgt1.le hlt1.le
    have htrig : Real.sin ((1 - t) * θ) * Real.cos θ + Real.sin (t * θ) =
        Real.sin θ * Real.cos ((1 - t) * θ) := by
      have : t * θ = θ - (1 - t) * θ := by ring
      rw [this, Real.sin_sub]; ring
    have hinner_gt : ⟪(x : E), (P.xd : E)⟫ < ⟪(geodesicParam x P.xd t : E), (P.xd : E)⟫ := by
      rw [coe_geodesicParam_of_ne hxd hxnxd, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere P.xd, one_pow,
        mul_one, show (Real.sin ((1 - t) * θ) / Real.sin θ) * ⟪(x : E), (P.xd : E)⟫ +
          Real.sin (t * θ) / Real.sin θ = Real.cos ((1 - t) * θ) from by
            rw [← hcosθ, div_mul_eq_mul_div, ← add_div, htrig,
              mul_div_cancel_left₀ _ hsin_pos.ne'], ← hcosθ]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.2 ht_ioo.2.le) hθ0.le)
        hθpi.le (mul_lt_of_lt_one_left hθ0 (sub_lt_self _ ht_ioo.1))
    have hlt_sep : sphericalSep (P.xd : E) (geodesicParam x P.xd t : E) <
        sphericalSep (x : E) (P.xd : E) := by
      rw [sphericalSep_apply, sphericalSep_apply, real_inner_comm (geodesicParam x P.xd t : E)]
      linarith
    linarith [sphericalSetSep_le_of_mem (x := P.xd) htD, hx_sep]
  have hsep_ge : P.ε ≤ sphericalSetSep x (P.U i) := by
    by_contra! hlt_eps
    have hcont : ContinuousWithinAt (fun t : ℝ ↦ geodesicParam x P.xd t) (Icc 0 1) 0 :=
      (continuousOn_geodesicParam_Icc_of_ne_neg hxnxd) 0 ⟨le_rfl, zero_le_one⟩
    have hmem : (fun t : ℝ ↦ geodesicParam x P.xd t) ⁻¹'
        Metric.ball x (P.ε - sphericalSetSep x (P.U i)) ∈ nhdsWithin (0 : ℝ) (Icc 0 1) :=
      hcont.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (by simp [sub_pos.2 hlt_eps]))
    rw [Metric.nhdsWithin_basis_ball.mem_iff] at hmem
    obtain ⟨δ, hδ0, hδ_sub⟩ := hmem
    set t := min (δ / 2) (1 / 2)
    have ht_ioo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have ht_dist : dist (geodesicParam x P.xd t) x < P.ε - sphericalSetSep x (P.U i) :=
      hδ_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_ioo.1]
        linarith [min_le_left (δ / 2) (1 / 2)], ⟨ht_ioo.1.le, ht_ioo.2.le⟩⟩
    have htD : geodesicParam x P.xd t ∈ dilation P.ε (P.U i) := by
      refine ⟨P.unsafe_nonempty i, ?_⟩
      have hlip := (lipschitzWith_sphericalSetSep (P.unsafe_nonempty i)).dist_le_mul
        (geodesicParam x P.xd t) x
      simp only [NNReal.coe_one, one_mul] at hlip
      linarith [(abs_le.1 (Real.dist_eq _ _ ▸ hlip)).2]
    have hgt1 : -1 < ⟪(x : E), (P.xd : E)⟫ :=
      lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere x)
        (norm_eq_of_mem_sphere P.xd)) fun h ↦ hxnxd (Subtype.ext
          ((inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
            (norm_eq_of_mem_sphere P.xd)).1 h.symm))
    have hlt1 : ⟪(x : E), (P.xd : E)⟫ < 1 :=
      (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere x)
        (norm_eq_of_mem_sphere P.xd)).2 (Subtype.coe_ne_coe.2 hxd)
    let θ := Real.arccos ⟪(x : E), (P.xd : E)⟫
    have hθ0 : 0 < θ := Real.arccos_pos.2 hlt1
    have hθpi : θ < Real.pi := Real.arccos_lt_pi.2 hgt1
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hcosθ : Real.cos θ = ⟪(x : E), (P.xd : E)⟫ := Real.cos_arccos hgt1.le hlt1.le
    have htrig : Real.sin ((1 - t) * θ) * Real.cos θ + Real.sin (t * θ) =
        Real.sin θ * Real.cos ((1 - t) * θ) := by
      have : t * θ = θ - (1 - t) * θ := by ring
      rw [this, Real.sin_sub]; ring
    have hinner_gt : ⟪(x : E), (P.xd : E)⟫ < ⟪(geodesicParam x P.xd t : E), (P.xd : E)⟫ := by
      rw [coe_geodesicParam_of_ne hxd hxnxd, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere P.xd, one_pow,
        mul_one, show (Real.sin ((1 - t) * θ) / Real.sin θ) * ⟪(x : E), (P.xd : E)⟫ +
          Real.sin (t * θ) / Real.sin θ = Real.cos ((1 - t) * θ) from by
            rw [← hcosθ, div_mul_eq_mul_div, ← add_div, htrig,
              mul_div_cancel_left₀ _ hsin_pos.ne'], ← hcosθ]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.2 ht_ioo.2.le) hθ0.le)
        hθpi.le (mul_lt_of_lt_one_left hθ0 (sub_lt_self _ ht_ioo.1))
    have hlt_sep : sphericalSep (P.xd : E) (geodesicParam x P.xd t : E) <
        sphericalSep (x : E) (P.xd : E) := by
      rw [sphericalSep_apply, sphericalSep_apply, real_inner_comm (geodesicParam x P.xd t : E)]
      linarith
    linarith [sphericalSetSep_le_of_mem (x := P.xd) htD, hx_sep]
  refine ⟨hxM₀.1, fun a haU ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 haU
  by_cases hji : j = i
  · exact hsep_ge.trans (sphericalSetSep_le_of_mem (hji ▸ hj))
  · by_contra! hlt
    have hxNj : x ∈ pNeighborhood P.ε (P.U j) :=
      ⟨⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans hlt.le⟩, fun hti ↦
        (erodedFreeSpace_zero_eq (combinedUnsafeSet P.U) ▸ hxM₀)
          (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨j, hw⟩) hti)⟩
    exact Set.disjoint_left.1 (hsep j i hji) (pNeighborhood_subset_starFunnelR P j hxNj) hxR

private lemma mem_bouligandTangentCone_of_geodesic_curve {x y : sphere (0 : E) 1}
    {S : Set (sphere (0 : E) 1)} (hxy : x ≠ y) (hxny : x ≠ -y) {δ : ℝ} (hδ0 : 0 < δ)
    (hγ : ∀ t ∈ Icc (0 : ℝ) δ, geodesicParam x y t ∈ S) {c : ℝ} (hc0 : 0 < c) :
    (c • sphereProj (x : E) (y : E)) ∈ bouligandTangentCone (Subtype.val '' S) (x : E) := by
  have hgt1 : -1 < ⟪(x : E), (y : E)⟫ :=
    lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere x)
      (norm_eq_of_mem_sphere y)) fun h ↦ hxny (Subtype.ext
        ((inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
          (norm_eq_of_mem_sphere y)).1 h.symm))
  have hlt1 : ⟪(x : E), (y : E)⟫ < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere x)
      (norm_eq_of_mem_sphere y)).2 (Subtype.coe_ne_coe.2 hxy)
  let θ := Real.arccos ⟪(x : E), (y : E)⟫
  have hθ0 : 0 < θ := Real.arccos_pos.2 hlt1
  have hθpi : θ < Real.pi := Real.arccos_lt_pi.2 hgt1
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcosθ : Real.cos θ = ⟪(x : E), (y : E)⟫ := Real.cos_arccos hgt1.le hlt1.le
  have hd0 : HasDerivAt (fun s ↦ (geodesicParam x y s : E))
      ((θ / Real.sin θ) • sphereProj (x : E) (y : E)) 0 := by
    convert hasDerivAt_geodesicParam hxy hxny 0 using 1
    simp only [sub_zero, one_mul, zero_mul, Real.cos_zero, mul_one]
    change (θ / Real.sin θ) • sphereProj (x : E) (y : E) =
      (-θ * Real.cos θ / Real.sin θ) • (x : E) + (θ / Real.sin θ) • (y : E)
    rw [sphereProj_apply, hcosθ]; module
  let α : ℝ := c * (Real.sin θ / θ)
  have hα0 : 0 < α := mul_pos hc0 (div_pos hsin_pos hθ0)
  have hnhdsNe : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ div_ne_zero one_ne_zero (by positivity))
  have htend0 : Tendsto (fun n : ℕ ↦ (geodesicParam x y (1 / ((n : ℝ) + 1)) : E) - (x : E))
      atTop (𝓝 0) := by
    have h1 := hd0.continuousAt.tendsto.comp (hnhdsNe.mono_right nhdsWithin_le_nhds)
    rw [tendsto_sub_nhds_zero_iff]
    simpa [Function.comp_def, geodesicParam_zero] using h1
  refine ⟨fun n : ℕ ↦ ((n : ℝ) + 1) * α,
    fun n : ℕ ↦ (geodesicParam x y (1 / ((n : ℝ) + 1)) : E) - (x : E),
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hα0,
    htend0, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ⟨geodesicParam x y (1 / ((n : ℝ) + 1)),
      hγ _ ⟨by positivity, ?_⟩, (add_sub_cancel (x : E) _).symm⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (1 : ℝ) ≤ (N : ℝ) * δ := by
      have := (div_lt_iff₀ hδ0).1 hN
      linarith
    have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast le_add_of_le_of_nonneg hn zero_le_one
    rw [div_le_iff₀ hn_pos]; nlinarith
  · have hslope := (hasDerivAt_iff_tendsto_slope.1 hd0).comp hnhdsNe
    have hsl_eq : ((slope (fun s ↦ (geodesicParam x y s : E)) 0) ∘
        fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) =
        fun n : ℕ ↦ ((n : ℝ) + 1) • ((geodesicParam x y (1 / ((n : ℝ) + 1)) : E) - (x : E)) := by
      ext n; simp [slope_def_module, geodesicParam_zero]
    rw [hsl_eq] at hslope
    convert hslope.const_smul α using 1
    · ext n; rw [smul_smul, mul_comm α]
    · rw [smul_smul]; dsimp only [α]; field_simp [hsin_pos.ne', hθ0.ne']

private lemma mem_bouligandTangentCone_sphere_of_inner_eq_zero {x : sphere (0 : E) 1} {v : E}
    (hv : ⟪v, (x : E)⟫ = 0) :
    v ∈ bouligandTangentCone (Metric.sphere (0 : E) 1) (x : E) := by
  by_cases hv0 : v = 0
  · refine ⟨fun n : ℕ ↦ (n : ℝ) + 1, fun _ ↦ 0,
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds, tendsto_const_nhds,
      Eventually.of_forall fun _ ↦ by
        rw [add_zero]; exact mem_sphere_zero_iff_norm.2 (norm_eq_of_mem_sphere x),
      by simp [hv0]⟩
  · have hnorm_ge : ∀ t : ℝ, 1 ≤ ‖(x : E) + t • v‖ := fun t ↦ by
      have hsq : 1 ≤ ‖(x : E) + t • v‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm v (x : E), hv, mul_zero,
          norm_eq_of_mem_sphere x, one_pow, norm_smul, mul_pow]
        nlinarith [sq_nonneg (‖t‖ * ‖v‖)]
      nlinarith [norm_nonneg ((x : E) + t • v)]
    have hne : ∀ t : ℝ, (x : E) + t • v ≠ 0 := fun t h ↦ by
      have := hnorm_ge t; rw [h, norm_zero] at this; linarith
    have hderiv : HasDerivAt (fun t : ℝ ↦ radialProj ((x : E) + t • v)) v 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (x : E) + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x : E)
      have hsq_deriv : HasDerivAt (fun t : ℝ ↦ ⟪(x : E) + t • v, (x : E) + t • v⟫) 0 0 := by
        refine ((hlin.hasFDerivAt.inner ℝ hlin.hasFDerivAt).hasDerivAt).congr_deriv ?_
        simp [real_inner_comm v (x : E), hv]
      have hnorm_d : HasDerivAt (fun t : ℝ ↦ ‖(x : E) + t • v‖) 0 0 := by
        rw [show (fun t : ℝ ↦ ‖(x : E) + t • v‖) = fun t : ℝ ↦
            Real.sqrt ⟪(x : E) + t • v, (x : E) + t • v⟫ from funext fun t ↦ by
          rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]]
        convert hsq_deriv.sqrt (by simp [norm_eq_of_mem_sphere x]) using 1; simp
      have hinv_d : HasDerivAt (fun t : ℝ ↦ ‖(x : E) + t • v‖⁻¹) 0 0 := by
        refine ((hasDerivAt_inv (by simp [norm_eq_of_mem_sphere x])).comp 0 hnorm_d).congr_deriv ?_
        simp
      convert hinv_d.smul hlin using 1
      · ext t; simp [radialProj_apply]
      · simp [norm_eq_of_mem_sphere x]
    have hnhdsNe : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ div_ne_zero one_ne_zero (by positivity))
    have htend0 : Tendsto
        (fun n : ℕ ↦ radialProj ((x : E) + (1 / ((n : ℝ) + 1)) • v) - (x : E)) atTop (𝓝 0) := by
      have h1 := hderiv.continuousAt.tendsto.comp (hnhdsNe.mono_right nhdsWithin_le_nhds)
      rw [tendsto_sub_nhds_zero_iff]
      simpa [Function.comp_def, radialProj_eq_self_of_mem_sphere x.2] using h1
    refine ⟨fun n : ℕ ↦ (n : ℝ) + 1,
      fun n : ℕ ↦ radialProj ((x : E) + (1 / ((n : ℝ) + 1)) • v) - (x : E),
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds, htend0,
      Eventually.of_forall fun n ↦ by
        rw [add_sub_cancel]; exact mem_sphere_zero_iff_norm.2 (norm_radialProj (hne _)), ?_⟩
    have hslope := (hasDerivAt_iff_tendsto_slope.1 hderiv).comp hnhdsNe
    convert hslope using 1
    ext n; simp [slope_def_module]

private lemma mem_bouligandTangentCone_erodedFreeSpace (P : StarControlParams E ι)
    {x : sphere (0 : E) 1} (hx : x ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    sphereProj (x : E) (starControl P x) ∈
      bouligandTangentCone (Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U)) (x : E) := by
  by_cases hfr : ∃ i : ι, x ∈ frontier (P.U i)
  · obtain ⟨i, hxfr⟩ := hfr
    have hxUi : x ∈ P.U i := (P.hU_closed i).closure_eq ▸ hxfr.1
    have hv : sphereProj (x : E) (starControl P x) =
        -(P.k₁ / P.κ) • sphereProj (x : E) (P.g i : E) := by
      rw [starControl_eq_of_mem_frontier P hxfr, map_smul]
    have hxng : x ≠ -P.g i := fun h ↦ (P.hg_star i).1.2.1 (h ▸ hxUi)
    have hxn_ng : x ≠ -(-P.g i) := by
      simpa using fun h : x = P.g i ↦ hxfr.2 (h ▸ (P.hg_star i).2)
    have hcap_open : IsOpen (openSphericalCap (x : E) (1 - P.ε)) :=
      isOpen_openSphericalCap (x : E) (1 - P.ε)
    have hcont : ContinuousWithinAt (fun t : ℝ ↦ geodesicParam x (-P.g i) t) (Icc 0 1) 0 :=
      (continuousOn_geodesicParam_Icc_of_ne_neg hxn_ng) 0 ⟨le_rfl, zero_le_one⟩
    have hmem : (fun t : ℝ ↦ geodesicParam x (-P.g i) t) ⁻¹' openSphericalCap (x : E) (1 - P.ε) ∈
        nhdsWithin (0 : ℝ) (Icc 0 1) :=
      hcont.preimage_mem_nhdsWithin (hcap_open.mem_nhds (by
        rw [geodesicParam_zero]
        simp [mem_openSphericalCap, norm_eq_of_mem_sphere x, P.hε_pos]))
    rw [Metric.nhdsWithin_basis_ball.mem_iff] at hmem
    obtain ⟨δ, hδ0, hδ_sub⟩ := hmem
    have hcurve := mem_bouligandTangentCone_of_geodesic_curve
      (S := erodedFreeSpace 0 (combinedUnsafeSet P.U)) hxng hxn_ng
      (lt_min (half_pos hδ0) zero_lt_one) (fun t ht ↦ ?_) (div_pos P.hk₁ P.hκ)
    · convert hcurve using 1
      rw [hv, coe_neg_sphere, map_neg, smul_neg, neg_smul]
    · have ht1 : t ≤ 1 := ht.2.trans (min_le_right _ _)
      have ht_cap : geodesicParam x (-P.g i) t ∈ openSphericalCap (x : E) (1 - P.ε) :=
        hδ_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          linarith [ht.2, min_le_left (δ / 2) 1], ⟨ht.1, ht1⟩⟩
      rw [erodedFreeSpace_zero_eq, Set.mem_compl_iff]; intro hgi
      obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 (interior_subset hgi)
      by_cases hji : j = i
      · subst hji
        refine Set.disjoint_left.1 (reverse_geodesic_disjoint_interior (P.hg_star j) hxfr)
          ⟨t, ⟨ht.1, ht1⟩, rfl⟩ (mem_interior_iff_mem_nhds.2 ?_)
        filter_upwards [isOpen_interior.mem_nhds hgi, hcap_open.mem_nhds ht_cap] with z hz hzc
        obtain ⟨k, hk⟩ := mem_combinedUnsafeSet.1 (interior_subset hz)
        have hkj : k = j := by
          by_contra hne
          exact Set.disjoint_left.1
            (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hne)
            ⟨P.unsafe_nonempty k, (sphericalSetSep_le_of_mem hk).trans
              (by rw [sphericalSep_self z.2]; exact P.hε_pos.le)⟩
            ⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hxUi).trans (by
              rw [sphericalSep_apply]
              linarith [(mem_openSphericalCap (x := z)).1 hzc])⟩
        exact hkj ▸ hk
      · exact Set.disjoint_left.1
          (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hji)
          ⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans
            (by rw [sphericalSep_self (geodesicParam x (-P.g i) t).2]; exact P.hε_pos.le)⟩
          ⟨P.unsafe_nonempty i, (sphericalSetSep_le_of_mem hxUi).trans (by
            rw [sphericalSep_apply]
            linarith [(mem_openSphericalCap (x := geodesicParam x (-P.g i) t)).1 ht_cap])⟩
  · push Not at hfr
    have hnot_cl : x ∉ closure (combinedUnsafeSet P.U) := by
      intro hcl
      obtain ⟨y, hyU, hxy_dist⟩ := Metric.mem_closure_iff.1 hcl (P.ε / 2) (half_pos P.hε_pos)
      obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 hyU
      have hxy_sep : sphericalSep (x : E) (y : E) < P.ε := by
        have hlip := (lipschitzWith_sphericalSep y.2).dist_le_mul (x : E) (y : E)
        rw [sphericalSep_self y.2, Real.dist_eq, sub_zero,
          abs_of_nonneg (sphericalSep_nonneg x.2 y.2), NNReal.coe_one, one_mul] at hlip
        exact hlip.trans_lt (hxy_dist.trans (half_lt_self P.hε_pos))
      have hxDj : x ∈ dilation P.ε (P.U j) :=
        ⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans hxy_sep.le⟩
      have hclj : x ∈ closure (P.U j) := by
        rw [Metric.mem_closure_iff]
        intro r hr
        obtain ⟨z, hzU, hxz_dist⟩ :=
          Metric.mem_closure_iff.1 hcl (min r (P.ε / 2)) (lt_min hr (half_pos P.hε_pos))
        obtain ⟨k, hk⟩ := mem_combinedUnsafeSet.1 hzU
        have hkj : k = j := by
          by_contra hne
          have hxz_sep : sphericalSep (x : E) (z : E) ≤ P.ε := by
            have hlip := (lipschitzWith_sphericalSep z.2).dist_le_mul (x : E) (z : E)
            rw [sphericalSep_self z.2, Real.dist_eq, sub_zero,
              abs_of_nonneg (sphericalSep_nonneg x.2 z.2), NNReal.coe_one, one_mul] at hlip
            have hlt_half : dist x z < P.ε / 2 :=
              lt_of_lt_of_le hxz_dist (min_le_right r (P.ε / 2))
            exact (hlip.trans_lt (hlt_half.trans (half_lt_self P.hε_pos))).le
          exact Set.disjoint_left.1
            (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hne)
            ⟨P.unsafe_nonempty k, (sphericalSetSep_le_of_mem hk).trans hxz_sep⟩ hxDj
        exact ⟨z, hkj ▸ hk, hxz_dist.trans_le (min_le_left _ _)⟩
      have hx_nint : x ∉ interior (P.U j) := fun hint ↦
        (erodedFreeSpace_zero_eq (combinedUnsafeSet P.U) ▸ hx)
          (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨j, hw⟩) hint)
      exact hfr j ⟨hclj, hx_nint⟩
    obtain ⟨V, hV_open, hV_pre⟩ :=
      isOpen_induced_iff.1 (isClosed_closure (s := combinedUnsafeSet P.U)).isOpen_compl
    have hxV : (x : E) ∈ V := by
      change x ∈ (↑) ⁻¹' V
      rw [hV_pre]
      exact hnot_cl
    have hsub : Metric.sphere (0 : E) 1 ∩ V ⊆
        Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U) := by
      rintro y ⟨hyS, hyV⟩
      refine ⟨⟨y, hyS⟩, ?_, rfl⟩
      rw [erodedFreeSpace_zero_eq]
      have hy_cl : (⟨y, hyS⟩ : sphere (0 : E) 1) ∈ (closure (combinedUnsafeSet P.U))ᶜ := by
        rw [← hV_pre]; exact hyV
      exact fun hy_int ↦ hy_cl (interior_subset_closure hy_int)
    have hcone := bouligandTangentCone_mono hsub (x : E)
    rw [bouligandTangentCone_inter_nhds (hV_open.mem_nhds hxV)] at hcone
    exact hcone (mem_bouligandTangentCone_sphere_of_inner_eq_zero
      (inner_sphereProj_self_of_mem x.2 (starControl P x)))

private lemma starControl_eq_k1_xd_of_mem_funnel_not_lt_eps (P : StarControlParams E ι)
    (hsep : SufficientSeparation P) {i : ι} {x : sphere (0 : E) 1} (hxR : x ∈ starFunnelR P i)
    (hnot_lt : ¬ (x ∈ dilation P.ε (P.U i) ∧ sphericalSetSep x (P.U i) < P.ε)) :
    starControl P x = P.k₁ • (P.xd : E) := by
  classical simp only [starControl_def]; split_ifs with hex
  · set j := Classical.choose hex
    have hj_mem : x ∈ pNeighborhood P.ε (P.U j) := Classical.choose_spec hex
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hsep j i hne) (pNeighborhood_subset_starFunnelR P j hj_mem) hxR
    subst hji
    have hsep_eq : sphericalSetSep x (P.U j) = P.ε :=
      le_antisymm hj_mem.1.2 (not_lt.1 fun hlt ↦ hnot_lt ⟨hj_mem.1, hlt⟩)
    simp [starIndividualControl_def, hsep_eq, div_self P.hε_pos.ne']
  · rfl

private lemma inner_proj_self_eq_inner_proj (x u : E) (hx : x ∈ sphere (0 : E) 1) :
    ⟪sphereProj x u, sphereProj x u⟫ = ⟪u, sphereProj x u⟫ := by
  have h1 : ⟪sphereProj x u, sphereProj x u⟫ = ⟪u, sphereProj x (sphereProj x u)⟫ :=
    isSymmetric_sphereProj x u (sphereProj x u)
  rw [sphereProj_sphereProj hx] at h1
  exact h1

/-- **Fact 3** (`\label{fact:only_one_exit}`, Appendix A.10): under Assumptions 1 and 2, for
`i ∈ I_a` and `x ∈ R_i ∩ M_0`, the closed-loop tangent vector `P(x) u(x)` leaves the Bouligand
contingent tangent cone `T_x(R_i)` if and only if `x ∈ P(x_d, R_i)`. -/
theorem star_tangentCone_funnel_iff [FiniteDimensional ℝ E] (P : StarControlParams E ι)
    (hsep : SufficientSeparation P) {i : ι} (hi : i ∈ starActiveIndexSet P)
    {x : sphere (0 : E) 1}
    (hx : x ∈ starFunnelR P i ∩ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    sphereProj (x : E) (starControl P x) ∉
        bouligandTangentCone (Subtype.val '' starFunnelR P i) (x : E) ↔
      x ∈ projSet P.xd (starFunnelR P i) := by
  obtain ⟨hxR, hxM₀⟩ := hx
  have hxd : x ≠ P.xd := fun h ↦ xd_notMem_starFunnelR P i (h ▸ hxR)
  have hxnxd : x ≠ -P.xd := fun h ↦ neg_xd_notMem_starFunnelR_of_mem_active P hi (h ▸ hxR)
  constructor
  · intro hnot_tc; by_contra hnot_proj; apply hnot_tc
    have hx_gt_d : sphericalSetSep P.xd (dilation P.ε (P.U i)) <
        sphericalSep (x : E) (P.xd : E) := by
      have hxR' := hxR; rw [starFunnelR_eq_of_mem_active hi] at hxR'
      exact lt_of_le_of_ne hxR'.2 fun h ↦
        hnot_proj ((mem_projSet_xd_starFunnelR_iff P hi).2 ⟨hxR, h.symm⟩)
    by_cases hxU : x ∈ P.U i
    · have hcap_open : IsOpen (openSphericalCap (x : E) (1 - P.ε) ∩
          {y : sphere (0 : E) 1 |
            sphericalSetSep P.xd (dilation P.ε (P.U i)) < sphericalSep (y : E) (P.xd : E)}) :=
        (isOpen_openSphericalCap (x : E) (1 - P.ε)).inter
          (isOpen_lt continuous_const (by simp only [sphericalSep_apply]; fun_prop))
      obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.1 hcap_open x
        ⟨by simp [mem_openSphericalCap, norm_eq_of_mem_sphere x, P.hε_pos], hx_gt_d⟩
      have hsub_R : (Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U)) ∩
          Metric.ball (x : E) r ⊆ Subtype.val '' starFunnelR P i := by
        rintro _ ⟨⟨y, hyM₀, rfl⟩, hy_ball⟩
        obtain ⟨hy_cap, _⟩ := hr_sub (Metric.mem_ball.1 hy_ball)
        have hcap_ineq : 1 - P.ε < ⟪(y : E), (x : E)⟫ := (mem_openSphericalCap (x := y)).1 hy_cap
        have hyD : y ∈ dilation P.ε (P.U i) := ⟨P.unsafe_nonempty i,
          (sphericalSetSep_le_of_mem hxU).trans (by rw [sphericalSep_apply]; linarith)⟩
        have hy_nint : y ∉ interior (P.U i) := fun hti ↦
          (erodedFreeSpace_zero_eq (combinedUnsafeSet P.U) ▸ hyM₀)
            (interior_mono (fun z hz ↦ mem_combinedUnsafeSet.2 ⟨i, hz⟩) hti)
        exact ⟨y, pNeighborhood_subset_starFunnelR P i ⟨hyD, hy_nint⟩, rfl⟩
      have htc_sub :
          bouligandTangentCone (Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U)) (x : E) ⊆
            bouligandTangentCone (Subtype.val '' starFunnelR P i) (x : E) := by
        rw [← bouligandTangentCone_inter_nhds (Metric.ball_mem_nhds (x : E) hr0)]
        exact bouligandTangentCone_mono hsub_R (x : E)
      exact htc_sub (mem_bouligandTangentCone_erodedFreeSpace P hxM₀)
    · by_cases h_in_intN : x ∈ dilation P.ε (P.U i) ∧ sphericalSetSep x (P.U i) < P.ε
      · have hopen_N : IsOpen ({y : sphere (0 : E) 1 | y ∉ P.U i} ∩
            {y : sphere (0 : E) 1 | sphericalSetSep y (P.U i) < P.ε}) :=
          (P.hU_closed i).isOpen_compl.inter
            (isOpen_lt (lipschitzWith_sphericalSetSep (P.unsafe_nonempty i)).continuous
              continuous_const)
        obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.1 hopen_N x ⟨hxU, h_in_intN.2⟩
        have hsub_R : Metric.sphere (0 : E) 1 ∩ Metric.ball (x : E) r ⊆
            Subtype.val '' starFunnelR P i := by
          rintro y ⟨hy_sph, hy_ball⟩
          obtain ⟨hy_nU, hy_lt⟩ := hr_sub
            (show (⟨y, hy_sph⟩ : sphere (0 : E) 1) ∈ Metric.ball x r from hy_ball)
          exact ⟨⟨y, hy_sph⟩, pNeighborhood_subset_starFunnelR P i
            ⟨⟨P.unsafe_nonempty i, hy_lt.le⟩, fun hti ↦ hy_nU (interior_subset hti)⟩, rfl⟩
        have htc_sub : bouligandTangentCone (Metric.sphere (0 : E) 1) (x : E) ⊆
            bouligandTangentCone (Subtype.val '' starFunnelR P i) (x : E) := by
          rw [← bouligandTangentCone_inter_nhds (Metric.ball_mem_nhds (x : E) hr0)]
          exact bouligandTangentCone_mono hsub_R (x : E)
        exact htc_sub (mem_bouligandTangentCone_sphere_of_inner_eq_zero
          (inner_sphereProj_self_of_mem x.2 (starControl P x)))
      · rw [starControl_eq_k1_xd_of_mem_funnel_not_lt_eps P hsep hxR h_in_intN, map_smul]
        have hopen_G : IsOpen ({y : sphere (0 : E) 1 | y ∉ P.U i} ∩
            {y : sphere (0 : E) 1 |
              sphericalSetSep P.xd (dilation P.ε (P.U i)) < sphericalSep (y : E) (P.xd : E)}) :=
          (P.hU_closed i).isOpen_compl.inter
            (isOpen_lt continuous_const (by simp only [sphericalSep_apply]; fun_prop))
        have hcont : ContinuousWithinAt (fun t : ℝ ↦ geodesicParam x P.xd t) (Icc 0 1) 0 :=
          (continuousOn_geodesicParam_Icc_of_ne_neg hxnxd) 0 ⟨le_rfl, zero_le_one⟩
        have hmem : (fun t : ℝ ↦ geodesicParam x P.xd t) ⁻¹'
            ({y : sphere (0 : E) 1 | y ∉ P.U i} ∩
              {y : sphere (0 : E) 1 |
                sphericalSetSep P.xd (dilation P.ε (P.U i)) < sphericalSep (y : E) (P.xd : E)}) ∈
            nhdsWithin (0 : ℝ) (Icc 0 1) :=
          hcont.preimage_mem_nhdsWithin (by
            rw [geodesicParam_zero]
            exact hopen_G.mem_nhds ⟨hxU, by simpa [sphericalSep_apply] using hx_gt_d⟩)
        rw [Metric.nhdsWithin_basis_ball.mem_iff] at hmem
        obtain ⟨δ, hδ0, hδ_sub⟩ := hmem
        have hxR' := hxR; rw [starFunnelR_eq_of_mem_active hi] at hxR'
        obtain ⟨z, hzD, hxz⟩ := mem_starGeodesicUnion.1 hxR'.1.1
        have hznxd : z ≠ -P.xd := fun h ↦ hi (h ▸ hzD)
        refine mem_bouligandTangentCone_of_geodesic_curve hxd hxnxd
          (lt_min (half_pos hδ0) zero_lt_one) (fun t ht ↦ ?_) P.hk₁
        have ht1 : t ≤ 1 := ht.2.trans (min_le_right _ _)
        obtain ⟨ht_nU, ht_sep⟩ := hδ_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          linarith [ht.2, min_le_left (δ / 2) 1], ⟨ht.1, ht1⟩⟩
        rw [starFunnelR_eq_of_mem_active hi]
        exact ⟨⟨mem_starGeodesicUnion.2 ⟨z, hzD,
          geodesicSet_subset_of_mem_geodesicSet hznxd hxz ⟨t, ⟨ht.1, ht1⟩, rfl⟩⟩,
          fun hti ↦ ht_nU (interior_subset hti)⟩, ht_sep.le⟩
  · intro hx_proj htc
    have hxMε := mem_erodedFreeSpace_eps_of_mem_projSet_xd_starFunnelR P hsep hi hx_proj hxM₀
    have hctrl : starControl P x = P.k₁ • (P.xd : E) := by
      classical simp only [starControl_def]; split_ifs with hex
      · set j := Classical.choose hex
        have hj_mem : x ∈ pNeighborhood P.ε (P.U j) := Classical.choose_spec hex
        have hsep_eq : sphericalSetSep x (P.U j) = P.ε :=
          le_antisymm hj_mem.1.2
            (le_csInf ((P.unsafe_nonempty j).image _) fun _ ⟨a, ha, heq_a⟩ ↦
              heq_a ▸ hxMε.2 a (mem_combinedUnsafeSet.2 ⟨j, ha⟩))
        simp [starIndividualControl_def, hsep_eq, div_self P.hε_pos.ne']
      · rfl
    rw [hctrl, map_smul] at htc
    obtain ⟨c, d, hc_top, _, hd_mem, hcd_lim⟩ := htc
    have hinner_le : ∀ᶠ n in atTop, ⟪c n • d n, (P.xd : E)⟫ ≤ 0 := by
      filter_upwards [hd_mem, hc_top.eventually (Filter.eventually_gt_atTop 1)]
        with n ⟨y, hyR, hyn⟩ hc1
      have hcn_pos : 0 < c n := lt_trans zero_lt_one hc1
      have hd_eq : d n = (y : E) - (x : E) := eq_sub_of_add_eq' hyn.symm
      rw [hd_eq, real_inner_smul_left, inner_sub_left]
      have hsep_le : sphericalSep (x : E) (P.xd : E) ≤ sphericalSep (y : E) (P.xd : E) := by
        rw [(mem_projSet_xd_starFunnelR_iff P hi).1 hx_proj |>.2,
          ← sphericalSetSep_xd_starFunnelR_eq P hi, sphericalSep_comm (y : E) (P.xd : E)]
        exact sphericalSetSep_le_of_mem hyR
      rw [sphericalSep_apply, sphericalSep_apply] at hsep_le
      exact mul_nonpos_of_nonneg_of_nonpos hcn_pos.le (by linarith)
    have hlim_le : ⟪P.k₁ • sphereProj (x : E) (P.xd : E), (P.xd : E)⟫ ≤ 0 :=
      le_of_tendsto (hcd_lim.inner tendsto_const_nhds) hinner_le
    have hcomm : ⟪(sphereProj (x : E) (P.xd : E) : E), (P.xd : E)⟫ =
        ⟪(P.xd : E), (sphereProj (x : E) (P.xd : E) : E)⟫ := real_inner_comm _ _
    rw [real_inner_smul_left, hcomm,
      ← inner_proj_self_eq_inner_proj (x : E) (P.xd : E) x.2] at hlim_le
    have hp_ne : sphereProj (x : E) (P.xd : E) ≠ 0 := by
      intro hp0
      obtain ⟨r, hr⟩ := (sphereProj_apply_eq_zero_iff x.2 (P.xd : E)).1 hp0
      have hn := norm_eq_of_mem_sphere P.xd
      rw [hr, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs] at hn
      rcases abs_eq zero_le_one |>.1 hn with rfl | rfl
      · exact hxd (Subtype.ext (by simpa using hr.symm))
      · exact hxnxd (Subtype.ext (by simp [hr]))
    rw [real_inner_self_eq_norm_sq] at hlim_le
    nlinarith [P.hk₁, sq_pos_of_ne_zero (norm_ne_zero_iff.2 hp_ne)]

end FunnelExitFact3

/-! ### Descent on `V_i ∩ R_i` (Fact 4) -/

section Fact4AndLemma8

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

private lemma isClosed_geodesicSet_of_ne_neg {a b : sphere (0 : E) 1} (hab : a ≠ -b) :
    IsClosed (geodesicSet a b) := by
  have hsub : ContinuousOn (fun p : sphere (0 : E) 1 × ℝ ↦ geodesicParam p.1 b p.2)
      (({a} : Set (sphere (0 : E) 1)) ×ˢ Icc 0 1) :=
    continuousOn_geodesicParam_left_of_ne_neg (by simp [Ne.symm hab])
  have himg : geodesicSet a b =
      (fun p : sphere (0 : E) 1 × ℝ ↦ geodesicParam p.1 b p.2) ''
        (({a} : Set (sphere (0 : E) 1)) ×ˢ Icc 0 1) := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨a, t⟩, ⟨rfl, ht⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨rfl, ht⟩, rfl⟩; exact ⟨t, ht, rfl⟩
  rw [himg]
  exact ((isCompact_singleton.prod isCompact_Icc).image_of_continuousOn hsub).isClosed

theorem isClosed_starVSet (P : StarControlParams E ι) (i : ι) :
    IsClosed (starVSet P i) :=
  (isClosed_geodesicSet_of_ne_neg (P.hg_ne_neg_xd i)).union
    (isClosed_geodesicSet_of_ne_neg (fun h ↦ P.g_ne_xd i (neg_injective h)))

theorem isClosed_starZSet (P : StarControlParams E ι) (i : ι) :
    IsClosed (starZSet P i) :=
  (isClosed_geodesicSet_of_ne_neg (by simpa using P.g_ne_xd i)).union
    (isClosed_geodesicSet_of_ne_neg (fun h ↦ P.hg_ne_neg_xd i (neg_injective h)))

private lemma neg_xd_notMem_starVSet (P : StarControlParams E ι) (i : ι) :
    -P.xd ∉ starVSet P i := by
  rintro (h1 | h2)
  · exact notMem_geodesicSet_neg_of_ne (P.hg_ne_neg_xd i) h1 rfl
  · exact notMem_geodesicSet_neg_of_ne
      (fun h ↦ P.g_ne_xd i (neg_injective (by simpa only [neg_neg] using h)))
      (by simpa only [neg_neg] using h2) rfl

private lemma disjoint_geodesic_neg_g_xd_unsafe (P : StarControlParams E ι) (i : ι) :
    Disjoint (geodesicSet (-P.g i) P.xd) (P.U i) := by
  rw [Set.disjoint_left]
  intro y hyG hyU
  have hyd : y ≠ P.xd := fun h ↦ P.xd_notMem_unsafe i (h ▸ hyU)
  have hyng : y ≠ -P.g i := fun h ↦ (P.hg_star i).1.2.1 (h ▸ hyU)
  obtain ⟨c₁, c₂, hc1, hc2, hyc⟩ := (mem_geodesicSet_iff_mem_convexCone
    (fun h ↦ P.g_ne_xd i (neg_injective h))).1 hyG
  have hc2_pos : 0 < c₂ := lt_of_le_of_ne hc2 fun h0 ↦ hyng (Subtype.ext (by
    rw [hyc, ← h0, zero_smul, add_zero]
    have hn := norm_eq_of_mem_sphere y
    rw [hyc, ← h0, zero_smul, add_zero, norm_smul, Real.norm_of_nonneg hc1,
      norm_eq_of_mem_sphere (-P.g i), mul_one] at hn
    rw [hn, one_smul]))
  have hxd_cone : (P.xd : E) ∈ convexCone (y : E) (P.g i : E) := by
    refine ⟨c₂⁻¹, c₁ / c₂, inv_nonneg.2 hc2, div_nonneg hc1 hc2, ?_⟩
    rw [hyc, coe_neg_sphere]; simp only [smul_add, smul_neg, smul_smul, div_eq_inv_mul]
    rw [inv_mul_cancel₀ hc2_pos.ne', one_smul]; module
  have hy_neg_g : y ≠ -P.g i := hyng
  have hxd_geo : P.xd ∈ geodesicSet y (P.g i) :=
    (mem_geodesicSet_iff_mem_convexCone hy_neg_g).2 hxd_cone
  exact P.xd_notMem_unsafe i ((P.hg_star i).1.2.2 y hyU (geodesicSet_comm y (P.g i) ▸ hxd_geo))

/-- **Fact 4** (`\label{fact:for_vi}`, Appendix A.11, Eq. (42)): under Assumptions 1 and 2, for
each `i ∈ I`, there exists `κ_i > 0` such that for any `κ' > κ_i`, there exists `ζ_i > 0`
satisfying `-⟪x_d, P(x) u(x)⟫ ≤ -ζ_i < 0` for all `x ∈ V_i ∩ R_i ∩ M_0`. -/
theorem star_radialSep_deriv_le_neg_on_VSet [FiniteDimensional ℝ E] (P : StarControlParams E ι)
    (hsep : SufficientSeparation P) (i : ι) :
    ∃ κ_i > 0, ∀ {κ' : ℝ} (hκ' : 0 < κ'), κ_i < κ' → ∃ ζ_i > 0,
      ∀ x ∈ starVSet P i ∩ starFunnelR P i ∩ erodedFreeSpace 0 (combinedUnsafeSet P.U),
        -⟪(P.xd : E), sphereProj (x : E) (starControl (P.withKappa κ' hκ') x)⟫ ≤ -ζ_i := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let K : Set (sphere (0 : E) 1) :=
    starVSet P i ∩ starFunnelR P i ∩ erodedFreeSpace 0 (combinedUnsafeSet P.U)
  have hK_closed : IsClosed K :=
    ((isClosed_starVSet P i).inter (isClosed_starFunnelR P i)).inter
      (isClosed_erodedFreeSpace 0 (combinedUnsafeSet P.U))
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun {_} _ _ ↦ ⟨1, zero_lt_one, fun x hx ↦ ?_⟩⟩
    exfalso; change x ∈ K at hx; rw [hK_emp] at hx; exact hx
  · have hproj_pos : ∀ x ∈ K, 0 < ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 := fun x hx ↦ by
      have hxd : x ≠ P.xd := fun h ↦ xd_notMem_starFunnelR P i (h ▸ hx.1.2)
      have hxnxd : x ≠ -P.xd := fun h ↦ neg_xd_notMem_starVSet P i (h ▸ hx.1.1)
      refine sq_pos_of_ne_zero fun hp0 ↦ ?_
      obtain ⟨c, hc⟩ := (sphereProj_apply_eq_zero_iff x.2 (P.xd : E)).1 (norm_eq_zero.1 hp0)
      have hn := norm_eq_of_mem_sphere P.xd
      rw [hc, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs] at hn
      rcases abs_eq zero_le_one |>.1 hn with rfl | rfl
      · exact hxd (Subtype.ext (by simpa using hc.symm))
      · exact hxnxd (Subtype.ext (by simp [hc]))
    have hproj_cont : Continuous fun x : sphere (0 : E) 1 ↦
        ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 := by
      simp only [sphereProj_apply]; fun_prop
    obtain ⟨xm, hxmK, hxm_min⟩ := hK_closed.isCompact.exists_isMinOn hK_ne hproj_cont.continuousOn
    set c_i : ℝ := ‖sphereProj (xm : E) (P.xd : E)‖ ^ 2
    have hci_pos : 0 < c_i := hproj_pos xm hxmK
    let K_plus : Set (sphere (0 : E) 1) :=
      K ∩ pNeighborhood P.ε (P.U i) ∩ geodesicSet (P.g i) P.xd
    let K_minus : Set (sphere (0 : E) 1) :=
      K ∩ pNeighborhood P.ε (P.U i) ∩ geodesicSet (-P.g i) P.xd
    have hKp_closed : IsClosed K_plus :=
      (hK_closed.inter ((isClosed_dilation P.ε (P.U i)).inter
        isOpen_interior.isClosed_compl)).inter (isClosed_geodesicSet_of_ne_neg (P.hg_ne_neg_xd i))
    have hKm_closed : IsClosed K_minus :=
      (hK_closed.inter ((isClosed_dilation P.ε (P.U i)).inter
        isOpen_interior.isClosed_compl)).inter
        (isClosed_geodesicSet_of_ne_neg (fun h ↦ P.g_ne_xd i (neg_injective h)))
    let qPlus : sphere (0 : E) 1 → ℝ := fun x ↦
      -⟪(P.xd : E), sphereProj (x : E) (P.g i : E)⟫ / ‖sphereProj (x : E) (P.xd : E)‖ ^ 2
    let qMinus : sphere (0 : E) 1 → ℝ := fun x ↦
      ⟪(P.xd : E), sphereProj (x : E) (P.g i : E)⟫ / ‖sphereProj (x : E) (P.xd : E)‖ ^ 2
    have hinner_cont : Continuous fun x : sphere (0 : E) 1 ↦
        ⟪(P.xd : E), sphereProj (x : E) (P.g i : E)⟫ := by
      simp only [sphereProj_apply]; fun_prop
    have hqp_contOn : ContinuousOn qPlus K_plus :=
      hinner_cont.neg.continuousOn.div hproj_cont.continuousOn fun x hx ↦ (hproj_pos x hx.1.1).ne'
    have hqm_contOn : ContinuousOn qMinus K_minus :=
      hinner_cont.continuousOn.div hproj_cont.continuousOn fun x hx ↦ (hproj_pos x hx.1.1).ne'
    have hqp_spec : ∀ x ∈ K_plus,
        0 < qPlus x ∧
          -⟪(P.xd : E), sphereProj (x : E) (P.g i : E)⟫ =
            qPlus x * ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 := fun x hx ↦ by
      have hxd : x ≠ P.xd := fun h ↦ xd_notMem_starFunnelR P i (h ▸ hx.1.1.1.2)
      have hxgi : x ≠ P.g i := fun h ↦
        (erodedFreeSpace_zero_eq (combinedUnsafeSet P.U) ▸ hx.1.1.2)
          (interior_mono (fun y hy ↦ mem_combinedUnsafeSet.2 ⟨i, hy⟩) (h ▸ (P.hg_star i).2))
      obtain ⟨c₁, c₂, hc1, hc2, hxc⟩ :=
        (mem_geodesicSet_iff_mem_convexCone (P.hg_ne_neg_xd i)).1 hx.2
      have hc1_pos : 0 < c₁ := lt_of_le_of_ne hc1 fun h0 ↦ hxd (Subtype.ext (by
        rw [hxc, ← h0, zero_smul, zero_add]
        have hn := norm_eq_of_mem_sphere x
        rw [hxc, ← h0, zero_smul, zero_add, norm_smul, Real.norm_of_nonneg hc2,
          norm_eq_of_mem_sphere P.xd, mul_one] at hn
        rw [hn, one_smul]))
      have hc2_pos : 0 < c₂ := lt_of_le_of_ne hc2 fun h0 ↦ hxgi (Subtype.ext (by
        rw [hxc, ← h0, zero_smul, add_zero]
        have hn := norm_eq_of_mem_sphere x
        rw [hxc, ← h0, zero_smul, add_zero, norm_smul, Real.norm_of_nonneg hc1,
          norm_eq_of_mem_sphere (P.g i), mul_one] at hn
        rw [hn, one_smul]))
      have hp0 : sphereProj (x : E) (x : E) =
          c₁ • sphereProj (x : E) (P.g i : E) + c₂ • sphereProj (x : E) (P.xd : E) := by
        simpa only [map_add, map_smul] using congrArg (sphereProj (x : E)) hxc
      rw [sphereProj_self_of_mem x.2] at hp0
      have hpg : sphereProj (x : E) (P.g i : E) =
          (-(c₂ / c₁)) • sphereProj (x : E) (P.xd : E) := by
        have h1 : c₁ • sphereProj (x : E) (P.g i : E) =
            (-c₂) • sphereProj (x : E) (P.xd : E) := by
          calc c₁ • sphereProj (x : E) (P.g i : E)
              = (c₁ • sphereProj (x : E) (P.g i : E) +
                  c₂ • sphereProj (x : E) (P.xd : E)) -
                  c₂ • sphereProj (x : E) (P.xd : E) := by module
            _ = (-c₂) • sphereProj (x : E) (P.xd : E) := by rw [← hp0]; module
        calc sphereProj (x : E) (P.g i : E)
            = c₁⁻¹ • (c₁ • sphereProj (x : E) (P.g i : E)) := by
              rw [smul_smul, inv_mul_cancel₀ hc1_pos.ne', one_smul]
          _ = (-(c₂ / c₁)) • sphereProj (x : E) (P.xd : E) := by
              rw [h1, smul_smul]; congr 1; field_simp [hc1_pos.ne']
      have hinner_eq : -⟪(P.xd : E), sphereProj (x : E) (P.g i : E)⟫ =
          (c₂ / c₁) * ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 := by
        rw [hpg, real_inner_smul_right, ← inner_proj_self_eq_inner_proj (x : E) (P.xd : E) x.2,
          real_inner_self_eq_norm_sq]; ring
      have hqp_val : qPlus x = c₂ / c₁ := by
        dsimp only [qPlus]; rw [hinner_eq]
        exact mul_div_cancel_right₀ _ (hproj_pos x hx.1.1).ne'
      exact ⟨hqp_val ▸ div_pos hc2_pos hc1_pos, hqp_val ▸ hinner_eq⟩
    have hqm_spec : ∀ x ∈ K_minus,
        0 ≤ qMinus x ∧
          ⟪(P.xd : E), sphereProj (x : E) (P.g i : E)⟫ =
            qMinus x * ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 := fun x hx ↦ by
      have hxd : x ≠ P.xd := fun h ↦ xd_notMem_starFunnelR P i (h ▸ hx.1.1.1.2)
      obtain ⟨c₁, c₂, hc1, hc2, hxc⟩ :=
        (mem_geodesicSet_iff_mem_convexCone (fun h ↦ P.g_ne_xd i (neg_injective h))).1 hx.2
      have hc1_pos : 0 < c₁ := lt_of_le_of_ne hc1 fun h0 ↦ hxd (Subtype.ext (by
        rw [hxc, ← h0, zero_smul, zero_add]
        have hn := norm_eq_of_mem_sphere x
        rw [hxc, ← h0, zero_smul, zero_add, norm_smul, Real.norm_of_nonneg hc2,
          norm_eq_of_mem_sphere P.xd, mul_one] at hn
        rw [hn, one_smul]))
      have hp0 : sphereProj (x : E) (x : E) =
          c₁ • sphereProj (x : E) (-(P.g i : E)) + c₂ • sphereProj (x : E) (P.xd : E) := by
        simpa only [map_add, map_smul, coe_neg_sphere] using congrArg (sphereProj (x : E)) hxc
      rw [sphereProj_self_of_mem x.2, map_neg] at hp0
      have hpg : sphereProj (x : E) (P.g i : E) =
          (c₂ / c₁) • sphereProj (x : E) (P.xd : E) := by
        have h1 : c₁ • sphereProj (x : E) (P.g i : E) =
            c₂ • sphereProj (x : E) (P.xd : E) := by
          calc c₁ • sphereProj (x : E) (P.g i : E)
              = -(c₁ • (-sphereProj (x : E) (P.g i : E)) +
                  c₂ • sphereProj (x : E) (P.xd : E)) +
                  c₂ • sphereProj (x : E) (P.xd : E) := by module
            _ = c₂ • sphereProj (x : E) (P.xd : E) := by rw [← hp0]; module
        calc sphereProj (x : E) (P.g i : E)
            = c₁⁻¹ • (c₁ • sphereProj (x : E) (P.g i : E)) := by
              rw [smul_smul, inv_mul_cancel₀ hc1_pos.ne', one_smul]
          _ = (c₂ / c₁) • sphereProj (x : E) (P.xd : E) := by
              rw [h1, smul_smul]; congr 1; field_simp [hc1_pos.ne']
      have hinner_eq : ⟪(P.xd : E), sphereProj (x : E) (P.g i : E)⟫ =
          (c₂ / c₁) * ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 := by
        rw [hpg, real_inner_smul_right, ← inner_proj_self_eq_inner_proj (x : E) (P.xd : E) x.2,
          real_inner_self_eq_norm_sq]
      have hqm_val : qMinus x = c₂ / c₁ := by
        dsimp only [qMinus]; rw [hinner_eq]
        exact mul_div_cancel_right₀ _ (hproj_pos x hx.1.1).ne'
      exact ⟨hqm_val ▸ div_nonneg hc2 hc1_pos.le, hqm_val ▸ hinner_eq⟩
    obtain ⟨q_lo, hqlo_pos, hqlo_le⟩ : ∃ q_lo > 0, ∀ x ∈ K_plus, q_lo ≤ qPlus x := by
      rcases K_plus.eq_empty_or_nonempty with emp | hne
      · exact ⟨1, zero_lt_one, fun x hx ↦ by rw [emp] at hx; exact False.elim hx⟩
      · obtain ⟨xp, hxp, hxp_min⟩ := hKp_closed.isCompact.exists_isMinOn hne hqp_contOn
        exact ⟨qPlus xp, (hqp_spec xp hxp).1, fun x hx ↦ hxp_min hx⟩
    obtain ⟨q_hi, hqhi_nn, hqhi_ge⟩ : ∃ q_hi ≥ 0, ∀ x ∈ K_minus, qMinus x ≤ q_hi := by
      rcases K_minus.eq_empty_or_nonempty with emp | hne
      · exact ⟨0, le_rfl, fun x hx ↦ by rw [emp] at hx; exact False.elim hx⟩
      · obtain ⟨xM, hxM, hxM_max⟩ := hKm_closed.isCompact.exists_isMaxOn hne hqm_contOn
        exact ⟨qMinus xM, (hqm_spec xM hxM).1, fun x hx ↦ hxM_max hx⟩
    obtain ⟨μ_i, hμ_pos, hμ_le⟩ : ∃ μ_i > 0, ∀ x ∈ K_minus, μ_i ≤ sphericalSetSep x (P.U i) := by
      rcases K_minus.eq_empty_or_nonempty with emp | hne
      · exact ⟨1, zero_lt_one, fun x hx ↦ by rw [emp] at hx; exact False.elim hx⟩
      · obtain ⟨xμ, hxμ, hxμ_min⟩ := hKm_closed.isCompact.exists_isMinOn hne
          (lipschitzWith_sphericalSetSep (P.unsafe_nonempty i)).continuous.continuousOn
        have hpos : 0 < sphericalSetSep xμ (P.U i) :=
          (sphericalSetSep_nonneg xμ (P.unsafe_nonempty i)).lt_of_ne' fun h0 ↦ by
            obtain ⟨a, haU, ha_eq⟩ := exists_mem_sphericalSetSep_eq xμ (P.hU_closed i)
              (P.unsafe_nonempty i)
            have hxa : (xμ : E) = (a : E) :=
              (sphericalSep_eq_zero_iff xμ.2 a.2).1 (ha_eq.trans h0)
            exact Set.disjoint_left.1 (disjoint_geodesic_neg_g_xd_unsafe P i)
              hxμ.2 (Subtype.ext hxa ▸ haU)
        exact ⟨sphericalSetSep xμ (P.U i), hpos, fun x hx ↦ hxμ_min hx⟩
    let κ_i : ℝ := max 1 (q_hi * P.ε / μ_i + 1)
    have hκi_pos : 0 < κ_i := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨κ_i, hκi_pos, fun {κ'} hκ' hκ_gt ↦ ?_⟩
    let P' := P.withKappa κ' hκ'
    have hdiff_pos : 0 < μ_i / P.ε - q_hi / κ' := by
      have h1 : q_hi * P.ε / μ_i < κ' :=
        lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one) ((le_max_right _ _).trans hκ_gt.le)
      rw [div_lt_iff₀ hμ_pos] at h1
      rw [sub_pos, div_lt_div_iff₀ hκ' P.hε_pos]; linarith
    let lamBar : ℝ := min P.k₁ (min (P.k₁ * q_lo / κ') (P.k₁ * (μ_i / P.ε - q_hi / κ')))
    have hlam_pos : 0 < lamBar :=
      lt_min P.hk₁ (lt_min (div_pos (mul_pos P.hk₁ hqlo_pos) hκ') (mul_pos P.hk₁ hdiff_pos))
    refine ⟨lamBar * c_i, mul_pos hlam_pos hci_pos, fun x hxK ↦ ?_⟩
    have hci_le : c_i ≤ ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 := hxm_min hxK
    suffices hrate : lamBar * ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 ≤
        ⟪(P.xd : E), sphereProj (x : E) (starControl P' x)⟫ by
      nlinarith [mul_le_mul_of_nonneg_left hci_le hlam_pos.le]
    by_cases hNi : x ∈ pNeighborhood P.ε (P.U i)
    · have hctrl : starControl P' x = P.k₁ • starIndividualControl P' i x :=
        starControl_eq_of_mem_pNeighborhood P' hNi
      set b : ℝ := sphericalSetSep x (P.U i) / P.ε
      have hb0 : 0 ≤ b := div_nonneg (sphericalSetSep_nonneg x (P.unsafe_nonempty i)) P.hε_pos.le
      have hb1 : b ≤ 1 := (div_le_one P.hε_pos).2 hNi.1.2
      have hinner_exp : ⟪(P.xd : E), sphereProj (x : E) (starControl P' x)⟫ =
          P.k₁ * (b * ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 -
            ((1 / κ') * (1 - b)) * ⟪(P.xd : E), sphereProj (x : E) (P.g i : E)⟫) := by
        rw [hctrl, starIndividualControl_def, map_smul, map_sub, map_smul, map_smul,
          real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
        simp only [P', StarControlParams.withKappa]
        rw [← inner_proj_self_eq_inner_proj (x : E) (P.xd : E) x.2, real_inner_self_eq_norm_sq]
      rw [hinner_exp]
      rcases hxK.1.1 with hg1 | hg2
      · have hxKp : x ∈ K_plus := ⟨⟨hxK, hNi⟩, hg1⟩
        obtain ⟨hqp_pos, hqp_eq⟩ := hqp_spec x hxKp
        have hqp_ge := hqlo_le x hxKp
        have hsub_eq : b * ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 -
            ((1 / κ') * (1 - b)) * ⟪(P.xd : E), sphereProj (x : E) (P.g i : E)⟫ =
            (b + (1 - b) * (qPlus x / κ')) * ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 := by
          have h1 : ⟪(P.xd : E), sphereProj (x : E) (P.g i : E)⟫ =
              -(qPlus x * ‖sphereProj (x : E) (P.xd : E)‖ ^ 2) := by linarith
          rw [h1]; ring
        rw [hsub_eq, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hconv : min 1 (q_lo / κ') ≤ b + (1 - b) * (qPlus x / κ') := by
          have hq_bound : q_lo / κ' ≤ qPlus x / κ' := div_le_div_of_nonneg_right hqp_ge hκ'.le
          have h1 : b * min 1 (q_lo / κ') ≤ b * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hb0
          have h2 : (1 - b) * min 1 (q_lo / κ') ≤ (1 - b) * (qPlus x / κ') :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hq_bound) (sub_nonneg.2 hb1)
          linarith
        calc lamBar ≤ min P.k₁ (P.k₁ * q_lo / κ') :=
              min_le_min le_rfl (min_le_left _ _)
          _ = P.k₁ * min 1 (q_lo / κ') := by
              rw [mul_min_of_nonneg _ _ P.hk₁.le, mul_one, mul_div_assoc]
          _ ≤ P.k₁ * (b + (1 - b) * (qPlus x / κ')) :=
              mul_le_mul_of_nonneg_left hconv P.hk₁.le
      · have hxKm : x ∈ K_minus := ⟨⟨hxK, hNi⟩, hg2⟩
        obtain ⟨_, hqm_eq⟩ := hqm_spec x hxKm
        have hqm_le := hqhi_ge x hxKm
        have hμ_bound : μ_i / P.ε ≤ b := div_le_div_of_nonneg_right (hμ_le x hxKm) P.hε_pos.le
        rw [hqm_eq, show P.k₁ * (b * ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 -
            ((1 / κ') * (1 - b)) * (qMinus x * ‖sphereProj (x : E) (P.xd : E)‖ ^ 2)) =
            (P.k₁ * (b - (1 - b) * (qMinus x / κ'))) *
              ‖sphereProj (x : E) (P.xd : E)‖ ^ 2 by ring]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : (1 - b) * (qMinus x / κ') ≤ 1 * (q_hi / κ') :=
          mul_le_mul (by linarith) (div_le_div_of_nonneg_right hqm_le hκ'.le)
            (div_nonneg (hqm_spec x hxKm).1 hκ'.le) zero_le_one
        calc lamBar ≤ P.k₁ * (μ_i / P.ε - q_hi / κ') :=
              (min_le_right _ _).trans (min_le_right _ _)
          _ ≤ P.k₁ * (b - (1 - b) * (qMinus x / κ')) :=
              mul_le_mul_of_nonneg_left (by linarith) P.hk₁.le
    · have hctrl : starControl P' x = P.k₁ • (P.xd : E) := by
        classical simp only [starControl_def]; split_ifs with hex
        · set j := Classical.choose hex
          have hj_mem : x ∈ pNeighborhood P.ε (P.U j) := Classical.choose_spec hex
          have hji : j = i := by
            by_contra hne
            exact Set.disjoint_left.1 (hsep j i hne)
              (pNeighborhood_subset_starFunnelR P j hj_mem) hxK.1.2
          exact False.elim (hNi (hji ▸ hj_mem))
        · rfl
      rw [hctrl, map_smul, real_inner_smul_right,
        ← inner_proj_self_eq_inner_proj (x : E) (P.xd : E) x.2, real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)

end Fact4AndLemma8

end Papers.arxiv_2509_02487
