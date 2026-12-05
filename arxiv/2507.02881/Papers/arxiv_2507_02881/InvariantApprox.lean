module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu Negash, Meaza
   Bogale, "Common Fixed Points of Cq-Commuting Maps via Generalized Gregus-Type Inequalities",
   arXiv:2507.02881 (v1), https://arxiv.org/abs/2507.02881v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02881.MainTheorems
public import Mathlib.Topology.Basic

/-!
# Invariant Approximation Results for $C_q$-Commuting Maps

This module formalizes Section 3 of Babu, Negash, and Bogale (`arXiv:2507.02881v1`), establishing
that best approximants from a subset $E$ to a point $u \notin \mathrm{int}(E)$ lie on the
frontier $\partial E$ (Hicks and Humphries, 1989), and applying the generalized Gregús-type
common fixed point theorems to obtain common best-approximant fixed points under compactness and
weak compactness hypotheses.

## Main declarations

- `Papers.arxiv_2507_02881.hicks_humphries_bestApproximants_subset_frontier`: best approximants
  from $E$ to $u \notin \mathrm{int}(E)$ lie in $\partial E$.
- `Papers.arxiv_2507_02881.bestApproximants_subset_frontier_of_notMem`: corollary for
  $u \notin E$.
- `Papers.arxiv_2507_02881.invariantApprox_commonFixedPt_of_compact`: common fixed point in
  $P_E(u)$ for $C_q$-commuting and reciprocally continuous maps when $P_E(u)$ is compact.
- `Papers.arxiv_2507_02881.invariantApprox_commonFixedPt_of_weakCompact`: common fixed point in
  $P_E(u)$ for $C_q$-commuting and demiclosed maps when $P_E(u)$ is weakly compact.

## Source correspondence

- `Common_Fixed_Points_of_Cq-Commuting_Maps.tex`
  (`arXiv:2507.02881v1`), Section 3 (Lemma 3.1, Theorem 3.2, Theorem 3.3).

## Formalization Notes

- Lemma 3.1 omits the hypothesis $u \notin \mathrm{int}(E)$ (when $u \in \mathrm{int}(E)$,
  $P_E(u) = \{u\} \subseteq \mathrm{int}(E)$ is disjoint from $\partial E$);
  `hicks_humphries_bestApproximants_subset_frontier` includes $u \notin \mathrm{int}(E)$ and
  `invariantApprox_commonFixedPt_of_compact` / `invariantApprox_commonFixedPt_of_weakCompact`
  handle $u \in \mathrm{int}(E)$ directly.
- Theorems 3.2 and 3.3 state $S(\partial E) \subset E$ and $T(\partial E) \subset E$ in their
  statements while their proofs use $A(\partial E) \subset E$ and $B(\partial E) \subset E$; the
  formalized theorems assume `MapsTo A (frontier E) E` and `MapsTo B (frontier E) E`.
-/

public section

namespace Papers.arxiv_2507_02881

open Set Topology

section FrontierLemma

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If $u$ does not lie in the interior of $E$, then every best approximant to $u$ from $E$
belongs to the frontier $\partial E$. -/
theorem hicks_humphries_bestApproximants_subset_frontier
    {E : Set X} {u : X} (hu : u ∉ interior E) :
    bestApproximants E u ⊆ frontier E := by
  intro y hy
  obtain ⟨hyE, hdist⟩ := mem_bestApproximants_iff.mp hy
  refine ⟨subset_closure hyE, fun hy_int ↦ ?_⟩
  have huy : u ≠ y := fun h ↦ hu (h ▸ hy_int)
  have hnorm_pos : 0 < ‖u - y‖ := norm_sub_pos_iff.mpr huy
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
  set t : ℝ := min (1 / 2 : ℝ) (r / (2 * ‖u - y‖))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht1 : t < 1 := by linarith
  have ht_r : t ≤ r / (2 * ‖u - y‖) := min_le_right _ _
  set z : X := (1 - t) • y + t • u
  have hzy : z - y = t • (u - y) := by
    dsimp [z]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hz_ball : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, hzy, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖u - y‖ ≤ (r / (2 * ‖u - y‖)) * ‖u - y‖ :=
          mul_le_mul_of_nonneg_right ht_r hnorm_pos.le
      _ = r / 2 := by
          have h2 : 2 * ‖u - y‖ ≠ 0 := by positivity
          field_simp [h2]
      _ < r := by linarith
  have hzE : z ∈ E := hr_ball hz_ball
  have huz : u - z = (1 - t) • (u - y) := by
    dsimp [z]
    module
  have hnorm_uz : ‖u - z‖ = (1 - t) * ‖u - y‖ := by
    rw [huz, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hlt : ‖u - z‖ < Metric.infDist u E := by
    rw [hnorm_uz, ← hdist]
    nlinarith
  have hle : Metric.infDist u E ≤ ‖u - z‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hzE
  linarith

/-- If $u \notin E$, then every best approximant to $u$ from $E$ belongs to the frontier
$\partial E$. -/
theorem bestApproximants_subset_frontier_of_notMem
    {E : Set X} {u : X} (hu : u ∉ E) :
    bestApproximants E u ⊆ frontier E :=
  hicks_humphries_bestApproximants_subset_frontier fun h ↦ hu (interior_subset h)

end FrontierLemma

section InvariantApproxHelpers

private lemma range_restrict_eq_univ_of_image_eq {X : Type*} {P : Set X} {S : X → X}
    (hSP : MapsTo S P P) (hS_image : S '' P = P) :
    range (hSP.restrict S P P) = Set.univ := by
  ext z
  simp only [mem_range, mem_univ, iff_true]
  have hz : z.1 ∈ S '' P := hS_image.symm ▸ z.2
  obtain ⟨w, hwP, hSw⟩ := hz
  exact ⟨⟨w, hwP⟩, Subtype.ext hSw⟩

private lemma range_restrict_subset_range_of_image_eq {X : Type*} {P : Set X} {A T : X → X}
    (hAP : MapsTo A P P) (hTP : MapsTo T P P) (hT_image : T '' P = P) :
    range (hAP.restrict A P P) ⊆ range (hTP.restrict T P P) := by
  intro z _
  rw [range_restrict_eq_univ_of_image_eq hTP hT_image]
  exact mem_univ z

variable {X : Type*} [NormedAddCommGroup X]

private lemma mem_bestApproximants_of_mem_interior {E : Set X} {u : X} (hu : u ∈ interior E) :
    u ∈ bestApproximants E u := by
  have huE : u ∈ E := interior_subset hu
  refine mem_bestApproximants_iff.mpr ⟨huE, le_antisymm ?_ ?_⟩
  · simpa using Metric.infDist_nonneg
  · have hle : Metric.infDist u E ≤ dist u u := Metric.infDist_le_dist_of_mem huE
    simpa [dist_self] using hle

variable [NormedSpace ℝ X]

private lemma mapsTo_bestApproximants_left {E : Set X} {A B S T : X → X} {u : X}
    (hu_int : u ∉ interior E) (hBu : B u = u) (hTu : T u = u)
    (hAfront : MapsTo A (frontier E) E)
    (hSP : MapsTo S (bestApproximants E u) (bestApproximants E u))
    (hineq_uR : ∀ x ∈ bestApproximants E u, ‖A x - B u‖ ^ 2 ≤ ‖S x - T u‖ ^ 2) :
    MapsTo A (bestApproximants E u) (bestApproximants E u) := by
  intro x hx
  have hAxE : A x ∈ E :=
    hAfront (hicks_humphries_bestApproximants_subset_frontier hu_int hx)
  have hsq : ‖A x - u‖ ^ 2 ≤ ‖S x - u‖ ^ 2 := by
    simpa [hBu, hTu] using hineq_uR x hx
  have hnorm_le : ‖u - A x‖ ≤ ‖u - S x‖ := by
    rw [norm_sub_rev u (A x), norm_sub_rev u (S x)]
    nlinarith [norm_nonneg (A x - u), norm_nonneg (S x - u)]
  have hSx_dist : ‖u - S x‖ = Metric.infDist u E := (mem_bestApproximants_iff.mp (hSP hx)).2
  have hle_inf : Metric.infDist u E ≤ ‖u - A x‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hAxE
  exact mem_bestApproximants_iff.mpr ⟨hAxE, le_antisymm (hnorm_le.trans_eq hSx_dist) hle_inf⟩

private lemma mapsTo_bestApproximants_right {E : Set X} {A B S T : X → X} {u : X}
    (hu_int : u ∉ interior E) (hAu : A u = u) (hSu : S u = u)
    (hBfront : MapsTo B (frontier E) E)
    (hTP : MapsTo T (bestApproximants E u) (bestApproximants E u))
    (hineq_uL : ∀ y ∈ bestApproximants E u, ‖A u - B y‖ ^ 2 ≤ ‖S u - T y‖ ^ 2) :
    MapsTo B (bestApproximants E u) (bestApproximants E u) := by
  intro y hy
  have hByE : B y ∈ E :=
    hBfront (hicks_humphries_bestApproximants_subset_frontier hu_int hy)
  have hsq : ‖u - B y‖ ^ 2 ≤ ‖u - T y‖ ^ 2 := by
    simpa [hAu, hSu] using hineq_uL y hy
  have hnorm_le : ‖u - B y‖ ≤ ‖u - T y‖ := by
    nlinarith [norm_nonneg (u - B y), norm_nonneg (u - T y)]
  have hTy_dist : ‖u - T y‖ = Metric.infDist u E := (mem_bestApproximants_iff.mp (hTP hy)).2
  have hle_inf : Metric.infDist u E ≤ ‖u - B y‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hByE
  exact mem_bestApproximants_iff.mpr ⟨hByE, le_antisymm (hnorm_le.trans_eq hTy_dist) hle_inf⟩

end InvariantApproxHelpers

section InvariantApproxTheorems

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If $P_E(u)$ is $q$-starshaped and compact, $S$ and $T$ are affine surjections on $P_E(u)$
fixing $q$, $A(\partial E) \subseteq E$ and $B(\partial E) \subseteq E$, $u$ is a common fixed
point of $A, B, S, T$ satisfying the piecewise generalized Gregús-type quadratic inequality on
$P_E(u) \cup \{u\}$, either $(A, S)$ and $(B, T)$ or $(A, T)$ and $(B, S)$ are reciprocally
continuous on $P_E(u)$, and $(S, A)$ and $(T, B)$ are $C_q$-commuting on $P_E(u)$, then
$P_E(u)$ contains a common fixed point of $A, B, S, T$. -/
theorem invariantApprox_commonFixedPt_of_compact
    {E : Set X} {A B S T : X → X} {u : X} {c₁ c₂ c₃ : ℝ}
    (hu_fix : A u = u ∧ B u = u ∧ S u = u ∧ T u = u)
    (hAfront : MapsTo A (frontier E) E) (hBfront : MapsTo B (frontier E) E)
    {q : bestApproximants E u} (hq : StarConvex ℝ q.1 (bestApproximants E u))
    (hqST : S q.1 = q.1 ∧ T q.1 = q.1)
    (hS_image : S '' bestApproximants E u = bestApproximants E u)
    (hT_image : T '' bestApproximants E u = bestApproximants E u)
    (hSP : MapsTo S (bestApproximants E u) (bestApproximants E u))
    (hTP : MapsTo T (bestApproximants E u) (bestApproximants E u))
    (hS_aff : IsAffineOn (bestApproximants E u) (hSP.restrict S _ _))
    (hT_aff : IsAffineOn (bestApproximants E u) (hTP.restrict T _ _))
    (hcomp : IsCompact (bestApproximants E u))
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (h12 : c₁ + 2 * c₂ = 1) (h13 : c₁ + c₃ = 1)
    (hineq_uR : ∀ x ∈ bestApproximants E u, ‖A x - B u‖ ^ 2 ≤ ‖S x - T u‖ ^ 2)
    (hineq_uL : ∀ y ∈ bestApproximants E u, ‖A u - B y‖ ^ 2 ≤ ‖S u - T y‖ ^ 2)
    (hineq_P : ∀ x ∈ bestApproximants E u, ∀ y ∈ bestApproximants E u,
      ‖A x - B y‖ ^ 2 ≤
        c₁ * max (max (Metric.infDist (S x) (segment ℝ q.1 (A x)) ^ 2)
              (Metric.infDist (T y) (segment ℝ q.1 (B y)) ^ 2))
            (‖S x - T y‖ ^ 2) +
          c₂ * max (Metric.infDist (S x) (segment ℝ q.1 (A x)) *
                Metric.infDist (S x) (segment ℝ q.1 (B y)))
              (Metric.infDist (T y) (segment ℝ q.1 (B y)) *
                Metric.infDist (T y) (segment ℝ q.1 (A x))) +
          c₃ * Metric.infDist (S x) (segment ℝ q.1 (B y)) *
            Metric.infDist (T y) (segment ℝ q.1 (A x)))
    (hrc : ∀ (hAP : MapsTo A (bestApproximants E u) (bestApproximants E u))
        (hBP : MapsTo B (bestApproximants E u) (bestApproximants E u)),
      (ReciprocallyContinuousOn (bestApproximants E u)
          (hAP.restrict A _ _) (hSP.restrict S _ _) ∧
        ReciprocallyContinuousOn (bestApproximants E u)
          (hBP.restrict B _ _) (hTP.restrict T _ _)) ∨
      (ReciprocallyContinuousOn (bestApproximants E u)
          (hAP.restrict A _ _) (hTP.restrict T _ _) ∧
        ReciprocallyContinuousOn (bestApproximants E u)
          (hBP.restrict B _ _) (hSP.restrict S _ _)))
    (hcqSA : ∀ (hAP : MapsTo A (bestApproximants E u) (bestApproximants E u)),
      IsCqCommutingOn (bestApproximants E u) q hq
        (hSP.restrict S _ _) (hAP.restrict A _ _))
    (hcqTB : ∀ (hBP : MapsTo B (bestApproximants E u) (bestApproximants E u)),
      IsCqCommutingOn (bestApproximants E u) q hq
        (hTP.restrict T _ _) (hBP.restrict B _ _)) :
    ∃ z ∈ bestApproximants E u, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  by_cases hu_int : u ∈ interior E
  · exact ⟨u, mem_bestApproximants_of_mem_interior hu_int, hu_fix⟩
  · have hAP : MapsTo A (bestApproximants E u) (bestApproximants E u) :=
      mapsTo_bestApproximants_left hu_int hu_fix.2.1 hu_fix.2.2.2 hAfront hSP hineq_uR
    have hBP : MapsTo B (bestApproximants E u) (bestApproximants E u) :=
      mapsTo_bestApproximants_right hu_int hu_fix.1 hu_fix.2.2.1 hBfront hTP hineq_uL
    have hcomp_S : IsCompact (range (hSP.restrict S _ _)) := by
      have : CompactSpace (bestApproximants E u) := isCompact_iff_compactSpace.mp hcomp
      rw [range_restrict_eq_univ_of_image_eq hSP hS_image]
      exact isCompact_univ
    obtain ⟨z, hAz, hBz, hSz, hTz⟩ :=
      gregusQuad_commonFixedPt_of_reciprocallyContinuous hq
        (range_restrict_subset_range_of_image_eq hAP hTP hT_image)
        (range_restrict_subset_range_of_image_eq hBP hSP hS_image)
        ⟨hc₁, hc₂, hc₃, h12, h13, fun x y ↦ hineq_P x.1 x.2 y.1 y.2⟩
        (hrc hAP hBP) (hcqSA hAP) (hcqTB hBP)
        (hS_aff.isQAffineOn hq (Subtype.ext hqST.1))
        (hT_aff.isQAffineOn hq (Subtype.ext hqST.2))
        (Or.inl hcomp_S)
    exact ⟨z.1, z.2, congr_arg Subtype.val hAz, congr_arg Subtype.val hBz,
      congr_arg Subtype.val hSz, congr_arg Subtype.val hTz⟩

/-- If $X$ is a Banach space, $P_E(u)$ is $q$-starshaped and weakly compact, $S$ and $T$ are
weakly continuous affine surjections on $P_E(u)$ fixing $q$, $A(\partial E) \subseteq E$ and
$B(\partial E) \subseteq E$, $u$ is a common fixed point of $A, B, S, T$ satisfying the
piecewise generalized Gregús-type quadratic inequality on $P_E(u) \cup \{u\}$, $S - A$ and
$T - B$ are demiclosed at $0$, and $(S, A)$ and $(T, B)$ are $C_q$-commuting on $P_E(u)$,
then $P_E(u)$ contains a common fixed point of $A, B, S, T$. -/
theorem invariantApprox_commonFixedPt_of_weakCompact
    [CompleteSpace X]
    {E : Set X} {A B S T : X → X} {u : X} {c₁ c₂ c₃ : ℝ}
    (hu_fix : A u = u ∧ B u = u ∧ S u = u ∧ T u = u)
    (hAfront : MapsTo A (frontier E) E) (hBfront : MapsTo B (frontier E) E)
    {q : bestApproximants E u} (hq : StarConvex ℝ q.1 (bestApproximants E u))
    (hqST : S q.1 = q.1 ∧ T q.1 = q.1)
    (hS_image : S '' bestApproximants E u = bestApproximants E u)
    (hT_image : T '' bestApproximants E u = bestApproximants E u)
    (hSP : MapsTo S (bestApproximants E u) (bestApproximants E u))
    (hTP : MapsTo T (bestApproximants E u) (bestApproximants E u))
    (hS_aff : IsAffineOn (bestApproximants E u) (hSP.restrict S _ _))
    (hT_aff : IsAffineOn (bestApproximants E u) (hTP.restrict T _ _))
    (hwcomp : IsCompact (toWeakSpace ℝ X '' bestApproximants E u))
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (h12 : c₁ + 2 * c₂ = 1) (h13 : c₁ + c₃ = 1)
    (hineq_uR : ∀ x ∈ bestApproximants E u, ‖A x - B u‖ ^ 2 ≤ ‖S x - T u‖ ^ 2)
    (hineq_uL : ∀ y ∈ bestApproximants E u, ‖A u - B y‖ ^ 2 ≤ ‖S u - T y‖ ^ 2)
    (hineq_P : ∀ x ∈ bestApproximants E u, ∀ y ∈ bestApproximants E u,
      ‖A x - B y‖ ^ 2 ≤
        c₁ * max (max (Metric.infDist (S x) (segment ℝ q.1 (A x)) ^ 2)
              (Metric.infDist (T y) (segment ℝ q.1 (B y)) ^ 2))
            (‖S x - T y‖ ^ 2) +
          c₂ * max (Metric.infDist (S x) (segment ℝ q.1 (A x)) *
                Metric.infDist (S x) (segment ℝ q.1 (B y)))
              (Metric.infDist (T y) (segment ℝ q.1 (B y)) *
                Metric.infDist (T y) (segment ℝ q.1 (A x))) +
          c₃ * Metric.infDist (S x) (segment ℝ q.1 (B y)) *
            Metric.infDist (T y) (segment ℝ q.1 (A x)))
    (hSw : IsSeqWeaklyContinuousOn (bestApproximants E u) (hSP.restrict S _ _))
    (hTw : IsSeqWeaklyContinuousOn (bestApproximants E u) (hTP.restrict T _ _))
    (hdSA : IsDemiclosedAtOn (bestApproximants E u) (fun x ↦ S x.1 - A x.1) 0)
    (hdTB : IsDemiclosedAtOn (bestApproximants E u) (fun x ↦ T x.1 - B x.1) 0)
    (hcqSA : ∀ (hAP : MapsTo A (bestApproximants E u) (bestApproximants E u)),
      IsCqCommutingOn (bestApproximants E u) q hq
        (hSP.restrict S _ _) (hAP.restrict A _ _))
    (hcqTB : ∀ (hBP : MapsTo B (bestApproximants E u) (bestApproximants E u)),
      IsCqCommutingOn (bestApproximants E u) q hq
        (hTP.restrict T _ _) (hBP.restrict B _ _)) :
    ∃ z ∈ bestApproximants E u, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  by_cases hu_int : u ∈ interior E
  · exact ⟨u, mem_bestApproximants_of_mem_interior hu_int, hu_fix⟩
  · have hAP : MapsTo A (bestApproximants E u) (bestApproximants E u) :=
      mapsTo_bestApproximants_left hu_int hu_fix.2.1 hu_fix.2.2.2 hAfront hSP hineq_uR
    have hBP : MapsTo B (bestApproximants E u) (bestApproximants E u) :=
      mapsTo_bestApproximants_right hu_int hu_fix.1 hu_fix.2.2.1 hBfront hTP hineq_uL
    have hwcomp_S : IsCompact (toWeakSpace ℝ X '' (Subtype.val '' range (hSP.restrict S _ _))) := by
      rw [range_restrict_eq_univ_of_image_eq hSP hS_image]
      have himg : toWeakSpace ℝ X '' (Subtype.val '' (Set.univ : Set (bestApproximants E u))) =
          toWeakSpace ℝ X '' bestApproximants E u := by
        ext w
        simp
      rwa [himg]
    obtain ⟨z, hAz, hBz, hSz, hTz⟩ :=
      gregusQuad_commonFixedPt_of_weakCompact hq
        (range_restrict_subset_range_of_image_eq hAP hTP hT_image)
        (range_restrict_subset_range_of_image_eq hBP hSP hS_image)
        ⟨hc₁, hc₂, hc₃, h12, h13, fun x y ↦ hineq_P x.1 x.2 y.1 y.2⟩
        (hcqSA hAP) (hcqTB hBP)
        (hS_aff.isQAffineOn hq (Subtype.ext hqST.1))
        (hT_aff.isQAffineOn hq (Subtype.ext hqST.2))
        hSw hTw hdSA hdTB (Or.inl hwcomp_S)
    exact ⟨z.1, z.2, congr_arg Subtype.val hAz, congr_arg Subtype.val hBz,
      congr_arg Subtype.val hSz, congr_arg Subtype.val hTz⟩

end InvariantApproxTheorems

end Papers.arxiv_2507_02881
