module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobus Conradi, Ivor van der Hoog, Thijs
   van der Horst, Tim Ophelders, "Computing the Fréchet Distance When Just One Curve is
   $c$-Packed: A Simple Almost-Tight Algorithm", arXiv:2508.10537,
   https://arxiv.org/abs/2508.10537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10537.Simplification
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Free-Space Complexity Bounds (Section 3: Lemmas 2–6 and Theorem 2)

This module formalizes Section 3 of Conradi, van der Hoog, van der Horst, and Ophelders
(`arXiv:2508.10537`, `main.tex` lines 289–435):

- **Lemma 4 (`lem:few_intersections_ball`)**: `card_segments_intersect_ball_le` — a $c$-packed
  family of segments of length `≥ ℓ > 0` has at most `c * (1 + r / ℓ)` segments intersecting
  `B(p, r)`.
- **Lemma 3 (`lem:long_edges_packed`)**: `longEdges_isPacked` — when `P` is $c$-packed, the
  edges of `Q` of length `> 4 * d_F(P, Q)` form a $6c$-packed set of segments.
- **Lemma 5 (`lem:free_short_cells`)**: `card_shortFreeCells_le` — at most
  `(12c + 24c/ε + 48cα/ε) * m` short cells contain a `(1 + ε/2)Δ`-free point.
- **Lemma 6 (`lem:free_long_cells`)**: `card_longFreeCells_le` and `card_longFreeCells_lt` —
  fewer than `(15c + 24c/ε) * (n + m)` long cells contain a `(1 + ε/2)Δ`-free point (for `c > 0`,
  and `≤` for all `c ≥ 0`).
- **Lemma 2 (`lem:symmetricFreespace`)**: `symmetric_cpacked_freeCells_le` — Driemel et al.
  Lemma 4.4 ($O(c(n+m)/\varepsilon)$ bound when both curves are $c$-packed and `Δ > 0`), plus
  `counterexample_symmetricFreespace_delta_zero` documenting the boundary case `Δ = 0`.
- **Theorem 2 (`thm:symmetric_complexity_free_space`)**: `symmetric_complexity_free_space` —
  at most `(27c + 48c * (1 + α) / ε) * (n + m)` cells of `(S_P, S_Q)` intersect the
  `(1 + ε/2)Δ`-free space when either `P` or `Q` is $c$-packed.
-/

public section

namespace Papers.arxiv_2508_10537

open scoped BigOperators

/-! ### Lemma 4 (`lem:few_intersections_ball`) -/

/-- **Lemma 4 (`lem:few_intersections_ball`)**: Let `E` be a `c`-packed finite family of line
segments each of length at least `ℓ > 0`. Any finite set `F` of indices whose segments intersect
`B(p, r)` (`r ≥ 0`) has cardinality at most `c * (1 + r / ℓ)`. -/
theorem card_segments_intersect_ball_le {d : ℕ} {ι : Type*} [Fintype ι]
    (E : ι → Segment d) {c ℓ r : ℝ}
    (hE : IsPackedSegments E c) (hℓ : 0 < ℓ) (hr : 0 ≤ r)
    (hlen : ∀ i : ι, ℓ ≤ (E i).length) (p : EuclideanSpace ℝ (Fin d))
    (F : Finset ι) (hF : ∀ i ∈ F, (E i).IntersectsBall p r) :
    (F.card : ℝ) ≤ c * (1 + r / ℓ) := by
  have hmul : (F.card : ℝ) * ℓ ≤ c * (r + ℓ) := by
    calc
      (F.card : ℝ) * ℓ = ∑ _i ∈ F, ℓ := by simp
      _ ≤ ∑ i ∈ F, (E i).lengthInBall p (r + ℓ) :=
        Finset.sum_le_sum fun i hi =>
          (E i).le_lengthInBall_of_intersectsBall hℓ.le (hlen i) (hF i hi)
      _ ≤ ∑ i : ι, (E i).lengthInBall p (r + ℓ) :=
        Finset.sum_le_univ_sum_of_nonneg fun i => (E i).lengthInBall_nonneg p (r + ℓ)
      _ ≤ c * (r + ℓ) := (isPackedSegments_iff E c).mp hE p (r + ℓ) (by linarith)
  have hEq : c * (1 + r / ℓ) * ℓ = c * (r + ℓ) := by
    have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
    field_simp [hℓ0]
    ring
  exact le_of_mul_le_mul_right (by linarith) hℓ

/-! ### Minimal Matched Subcurves and Lemma 3 (`lem:long_edges_packed`) -/

private noncomputable def matchedLo {d : ℕ} {Q : PolygonalCurve d}
    (g : Reparam Q.paramLen) (j : Fin Q.numEdges) : ℝ :=
  sSup {t ∈ Set.Icc (0 : ℝ) 1 | g.toFun t ≤ (j.1 : ℝ)}

private noncomputable def matchedHi {d : ℕ} {Q : PolygonalCurve d}
    (g : Reparam Q.paramLen) (j : Fin Q.numEdges) : ℝ :=
  sInf {t ∈ Set.Icc (0 : ℝ) 1 | (j.1 : ℝ) + 1 ≤ g.toFun t}

private theorem matchedLo_spec {d : ℕ} {Q : PolygonalCurve d}
    (g : Reparam Q.paramLen) (j : Fin Q.numEdges) :
    matchedLo g j ∈ Set.Icc (0 : ℝ) 1 ∧ g.toFun (matchedLo g j) = (j.1 : ℝ) := by
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | g.toFun t ≤ (j.1 : ℝ)}
  have hclosed : IsClosed S := by
    have hEq : S = Set.Icc (0 : ℝ) 1 ∩ g.toFun ⁻¹' Set.Iic (j.1 : ℝ) := rfl
    rw [hEq]
    exact (g.continuousOn Q.paramLen_nonneg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed fun _ ht => ht.1
  have hne : S.Nonempty := ⟨0, ⟨le_rfl, by norm_num⟩, by
    rw [g.apply_zero Q.paramLen_nonneg]; exact Nat.cast_nonneg _⟩
  have hmem : matchedLo g j ∈ S := hcomp.sSup_mem hne
  have hj_mem : (j.1 : ℝ) ∈ Set.Icc 0 Q.paramLen := by
    rw [PolygonalCurve.paramLen_eq]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast j.2.le⟩
  obtain ⟨t₀, ht₀, hgt₀⟩ := g.surj_on hj_mem
  have ht₀_in : t₀ ∈ S := ⟨ht₀, hgt₀.le⟩
  have hle : t₀ ≤ matchedLo g j := le_csSup hcomp.bddAbove ht₀_in
  have hge : (j.1 : ℝ) ≤ g.toFun (matchedLo g j) := by
    rw [← hgt₀]
    exact g.monotone_on ht₀ hmem.1 hle
  exact ⟨hmem.1, le_antisymm hmem.2 hge⟩

private theorem matchedHi_spec {d : ℕ} {Q : PolygonalCurve d}
    (g : Reparam Q.paramLen) (j : Fin Q.numEdges) :
    matchedHi g j ∈ Set.Icc (0 : ℝ) 1 ∧ g.toFun (matchedHi g j) = (j.1 : ℝ) + 1 := by
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | (j.1 : ℝ) + 1 ≤ g.toFun t}
  have hclosed : IsClosed S := by
    have hEq : S = Set.Icc (0 : ℝ) 1 ∩ g.toFun ⁻¹' Set.Ici ((j.1 : ℝ) + 1) := rfl
    rw [hEq]
    exact (g.continuousOn Q.paramLen_nonneg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed fun _ ht => ht.1
  have hj1_le : (j.1 : ℝ) + 1 ≤ Q.paramLen := by
    rw [PolygonalCurve.paramLen_eq]
    exact_mod_cast j.2
  have hne : S.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by
    rw [g.apply_one Q.paramLen_nonneg]; exact hj1_le⟩
  have hmem : matchedHi g j ∈ S := hcomp.sInf_mem hne
  have hj1_mem : (j.1 : ℝ) + 1 ∈ Set.Icc 0 Q.paramLen :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) j.1], hj1_le⟩
  obtain ⟨t₁, ht₁, hgt₁⟩ := g.surj_on hj1_mem
  have ht₁_in : t₁ ∈ S := ⟨ht₁, hgt₁.ge⟩
  have hle : matchedHi g j ≤ t₁ := csInf_le hcomp.bddBelow ht₁_in
  have hge : g.toFun (matchedHi g j) ≤ (j.1 : ℝ) + 1 := by
    rw [← hgt₁]
    exact g.monotone_on hmem.1 ht₁ hle
  exact ⟨hmem.1, le_antisymm hge hmem.2⟩

private theorem matchedLo_lt_matchedHi {d : ℕ} {Q : PolygonalCurve d}
    (g : Reparam Q.paramLen) (j : Fin Q.numEdges) :
    matchedLo g j < matchedHi g j := by
  have hlo := matchedLo_spec g j
  have hhi := matchedHi_spec g j
  by_contra hge
  push Not at hge
  have hmono := g.monotone_on hhi.1 hlo.1 hge
  linarith [hlo.2, hhi.2]

private theorem matchedHi_le_matchedLo {d : ℕ} {Q : PolygonalCurve d}
    (g : Reparam Q.paramLen) {j₁ j₂ : Fin Q.numEdges} (hlt : j₁.1 < j₂.1) :
    matchedHi g j₁ ≤ matchedLo g j₂ := by
  have hhi := matchedHi_spec g j₁
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | g.toFun t ≤ (j₂.1 : ℝ)}
  have hclosed : IsClosed S := by
    have hEq : S = Set.Icc (0 : ℝ) 1 ∩ g.toFun ⁻¹' Set.Iic (j₂.1 : ℝ) := rfl
    rw [hEq]
    exact (g.continuousOn Q.paramLen_nonneg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed fun _ ht => ht.1
  have hjle : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
  have hmem : matchedHi g j₁ ∈ S := ⟨hhi.1, by rw [hhi.2]; exact hjle⟩
  exact le_csSup hcomp.bddAbove hmem

private theorem exists_matched_param_on_edge {d : ℕ} {Q : PolygonalCurve d}
    (g : Reparam Q.paramLen) (j : Fin Q.numEdges) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ Set.Icc (matchedLo g j) (matchedHi g j), g.toFun t = (j.1 : ℝ) + s := by
  have hlo := matchedLo_spec g j
  have hhi := matchedHi_spec g j
  have hsub : Set.Icc (matchedLo g j) (matchedHi g j) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun t ht => ⟨le_trans hlo.1.1 ht.1, le_trans ht.2 hhi.1.2⟩
  have hcont : ContinuousOn g.toFun (Set.Icc (matchedLo g j) (matchedHi g j)) :=
    (g.continuousOn Q.paramLen_nonneg).mono hsub
  have hmem : (j.1 : ℝ) + s ∈ Set.Icc (g.toFun (matchedLo g j)) (g.toFun (matchedHi g j)) := by
    rw [hlo.2, hhi.2]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact intermediate_value_Icc (matchedLo_lt_matchedHi g j).le hcont hmem

/-- Generalized lower bound on the matched subcurve `P[u_j, v_j]` for an edge `j` of `Q` of
length at least `ℓ ≥ 4 * Δ*` intersecting `B(p, r)`. -/
private theorem longEdge_subcurve_length_ge {d : ℕ} {P Q : PolygonalCurve d}
    {f : Reparam P.paramLen} {g : Reparam Q.paramLen} {Δ : ℝ}
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (P.eval (f.toFun t)) (Q.eval (g.toFun t)) ≤ Δ)
    (j : Fin Q.numEdges) {ℓ r : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hℓ4 : 4 * Δ ≤ ℓ) (hlen : ℓ ≤ (Q.edge j).length) (hint : (Q.edge j).IntersectsBall p r) :
    ℓ / 2 ≤ P.subcurveLengthInBall (f.toFun (matchedLo g j)) (f.toFun (matchedHi g j)) p
      (r + ℓ - Δ) := by
  have hΔ : 0 ≤ Δ := le_trans dist_nonneg (hfg 0 ⟨le_rfl, by norm_num⟩)
  have hlo := matchedLo_spec g j
  have hhi := matchedHi_spec g j
  have hlt := matchedLo_lt_matchedHi g j
  set u := f.toFun (matchedLo g j)
  set v := f.toFun (matchedHi g j)
  have hu0 : 0 ≤ u := (f.maps_to hlo.1).1
  have hv_le : v ≤ P.paramLen := (f.maps_to hhi.1).2
  have huv : u ≤ v := f.monotone_on hlo.1 hhi.1 hlt.le
  obtain ⟨s, hs01, hsp⟩ := (Segment.intersectsBall_iff _ _ _).mp hint
  obtain ⟨t, htIcc, hgt⟩ := exists_matched_param_on_edge g j hs01
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hlo.1.1 htIcc.1, le_trans htIcc.2 hhi.1.2⟩
  set s₁ := f.toFun t
  have hs₁_in : s₁ ∈ Set.Icc u v :=
    ⟨f.monotone_on hlo.1 ht01 htIcc.1, f.monotone_on ht01 hhi.1 htIcc.2⟩
  have hQt : Q.eval (g.toFun t) = (Q.edge j).eval s := by
    rw [hgt, Q.eval_of_mem_edge j ⟨by linarith [hs01.1], by linarith [hs01.2]⟩]
    have : (j.1 : ℝ) + s - (j.1 : ℝ) = s := by ring
    rw [this]
  have hs₁_ball : dist (P.eval s₁) p ≤ r + Δ := by
    calc
      dist (P.eval s₁) p ≤ dist (P.eval s₁) (Q.eval (g.toFun t)) + dist (Q.eval (g.toFun t)) p :=
        dist_triangle _ _ _
      _ ≤ Δ + r := add_le_add (hfg t ht01) (by rw [hQt]; exact hsp)
      _ = r + Δ := by ring
  by_cases hsub : ∀ w ∈ Set.Icc u v, dist (P.eval w) p ≤ r + ℓ - Δ
  · have hdist := P.dist_le_subcurveLengthInBall_of_subset hu0 huv hv_le hsub
    have hQu : Q.eval (g.toFun (matchedLo g j)) = (Q.edge j).start := by
      rw [hlo.2, Q.eval_of_mem_edge j ⟨le_rfl, by linarith⟩, sub_self, Segment.eval_zero]
    have hQv : Q.eval (g.toFun (matchedHi g j)) = (Q.edge j).finish := by
      rw [hhi.2, Q.eval_of_mem_edge j ⟨by linarith, le_rfl⟩]
      have : (j.1 : ℝ) + 1 - (j.1 : ℝ) = 1 := by ring
      rw [this, Segment.eval_one]
    have hdu : dist (P.eval u) (Q.edge j).start ≤ Δ := by
      rw [← hQu]; exact hfg _ hlo.1
    have hdv : dist (P.eval v) (Q.edge j).finish ≤ Δ := by
      rw [← hQv]; exact hfg _ hhi.1
    have htri : (Q.edge j).length ≤ dist (P.eval u) (P.eval v) + 2 * Δ := by
      rw [Segment.length_eq_dist]
      have h1 := dist_triangle (Q.edge j).start (P.eval u) (Q.edge j).finish
      have h2 := dist_triangle (P.eval u) (P.eval v) (Q.edge j).finish
      rw [dist_comm (Q.edge j).start (P.eval u)] at h1
      linarith
    linarith
  · push Not at hsub
    obtain ⟨s₂, hs₂_in, hs₂_gt⟩ := hsub
    have hexit := P.sub_le_subcurveLengthInBall_of_exit hu0 hv_le hs₁_in hs₂_in
      (by linarith : r + Δ ≤ r + ℓ - Δ) hs₁_ball hs₂_gt.le
    linarith

/-- Length-in-ball comparison for a long edge `j` of `Q` relative to its matched subcurve `P_j`. -/
private theorem longEdge_lengthInBall_le_two_mul {d : ℕ} {P Q : PolygonalCurve d}
    {f : Reparam P.paramLen} {g : Reparam Q.paramLen} {Δ : ℝ}
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (P.eval (f.toFun t)) (Q.eval (g.toFun t)) ≤ Δ)
    (j : Fin Q.numEdges) (hlong : 4 * Δ ≤ (Q.edge j).length)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (Q.edge j).lengthInBall p r ≤
      2 * P.subcurveLengthInBall (f.toFun (matchedLo g j)) (f.toFun (matchedHi g j)) p
        (r + 4 * Δ) := by
  have hΔ : 0 ≤ Δ := le_trans dist_nonneg (hfg 0 ⟨le_rfl, by norm_num⟩)
  have hlo := matchedLo_spec g j
  have hhi := matchedHi_spec g j
  set u := f.toFun (matchedLo g j)
  set v := f.toFun (matchedHi g j)
  by_cases hint : (Q.edge j).IntersectsBall p r
  · rcases le_or_gt ((Q.edge j).lengthInBall p r) (4 * Δ) with hsmall | hbig
    · have hA := longEdge_subcurve_length_ge hfg j (le_refl (4 * Δ)) hlong hint
      have hrad : P.subcurveLengthInBall u v p (r + 4 * Δ - Δ) ≤
          P.subcurveLengthInBall u v p (r + 4 * Δ) := by
        rw [PolygonalCurve.subcurveLengthInBall_eq_sum,
          PolygonalCurve.subcurveLengthInBall_eq_sum]
        exact Finset.sum_le_sum fun i _ =>
          (P.edge i).subLengthInBall_mono_radius _ _ p (by linarith)
      linarith
    · have hne : ((Q.edge j).subBallParam 0 1 p r).Nonempty :=
        (Segment.intersectsBall_iff_subBallParam _ _ _).mp hint
      have hcomp := (Q.edge j).isCompact_subBallParam 0 1 p r
      set s₁ := sInf ((Q.edge j).subBallParam 0 1 p r)
      set s₂ := sSup ((Q.edge j).subBallParam 0 1 p r)
      have hs₁_mem := ((Q.edge j).mem_subBallParam_iff 0 1 p r s₁).mp (hcomp.sInf_mem hne)
      have hs₂_mem := ((Q.edge j).mem_subBallParam_iff 0 1 p r s₂).mp (hcomp.sSup_mem hne)
      have hs₁₂ : s₁ ≤ s₂ := csInf_le_csSup hne hcomp.bddBelow hcomp.bddAbove
      have hIcc := (Q.edge j).subBallParam_eq_Icc hne
      have hlenBall : (Q.edge j).lengthInBall p r =
          dist ((Q.edge j).eval s₁) ((Q.edge j).eval s₂) := by
        rw [Segment.lengthInBall_eq_subLengthInBall,
          (Q.edge j).subLengthInBall_eq_dist_sInf_sSup hne]
      obtain ⟨τ₁, hτ₁_in, hgτ₁⟩ := exists_matched_param_on_edge g j hs₁_mem.1
      obtain ⟨τ₂, hτ₂_in, hgτ₂⟩ := exists_matched_param_on_edge g j hs₂_mem.1
      have hτ₁_01 : τ₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hlo.1.1 hτ₁_in.1, le_trans hτ₁_in.2 hhi.1.2⟩
      have hτ₂_01 : τ₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hlo.1.1 hτ₂_in.1, le_trans hτ₂_in.2 hhi.1.2⟩
      have hτ₁₂ : τ₁ ≤ τ₂ := by
        rcases eq_or_lt_of_le hs₁₂ with hEq | hlt
        · exfalso
          rw [hEq, dist_self] at hlenBall
          linarith
        · by_contra hgt
          push Not at hgt
          have hmono := g.monotone_on hτ₂_01 hτ₁_01 hgt.le
          linarith [hgτ₁, hgτ₂]
      set u₁ := f.toFun τ₁
      set v₁ := f.toFun τ₂
      have hu₁v₁ : u₁ ≤ v₁ := f.monotone_on hτ₁_01 hτ₂_01 hτ₁₂
      have hsub : ∀ w ∈ Set.Icc u₁ v₁, dist (P.eval w) p ≤ r + 4 * Δ := by
        intro w hw
        have hIcc_sub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) 1 :=
          fun t ht => ⟨le_trans hτ₁_01.1 ht.1, le_trans ht.2 hτ₂_01.2⟩
        have hfcont : ContinuousOn f.toFun (Set.Icc τ₁ τ₂) :=
          (f.continuousOn P.paramLen_nonneg).mono hIcc_sub
        obtain ⟨t, htIcc, hft⟩ := intermediate_value_Icc hτ₁₂ hfcont hw
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := hIcc_sub htIcc
        have hgt_lo : (j.1 : ℝ) + s₁ ≤ g.toFun t := by
          rw [← hgτ₁]; exact g.monotone_on hτ₁_01 ht01 htIcc.1
        have hgt_hi : g.toFun t ≤ (j.1 : ℝ) + s₂ := by
          rw [← hgτ₂]; exact g.monotone_on ht01 hτ₂_01 htIcc.2
        set s' := g.toFun t - (j.1 : ℝ)
        have hs'_in : s' ∈ Set.Icc s₁ s₂ := ⟨by dsimp [s']; linarith, by dsimp [s']; linarith⟩
        have hs'_ball : s' ∈ Set.Icc (0 : ℝ) 1 ∧ dist ((Q.edge j).eval s') p ≤ r := by
          rw [← (Q.edge j).mem_subBallParam_iff 0 1 p r s', hIcc]
          exact hs'_in
        have hQt : Q.eval (g.toFun t) = (Q.edge j).eval s' := by
          rw [Q.eval_of_mem_edge j ⟨by linarith [hs'_ball.1.1], by linarith [hs'_ball.1.2]⟩]
        calc
          dist (P.eval w) p = dist (P.eval (f.toFun t)) p := by rw [hft]
          _ ≤ dist (P.eval (f.toFun t)) (Q.eval (g.toFun t)) + dist (Q.eval (g.toFun t)) p :=
            dist_triangle _ _ _
          _ ≤ Δ + r := add_le_add (hfg t ht01) (by rw [hQt]; exact hs'_ball.2)
          _ ≤ r + 4 * Δ := by linarith
      have hdist := P.dist_le_subcurveLengthInBall_of_subset (f.maps_to hτ₁_01).1 hu₁v₁
        (f.maps_to hτ₂_01).2 hsub
      have hmono := P.subcurveLengthInBall_mono
        (f.monotone_on hlo.1 hτ₁_01 hτ₁_in.1) (f.monotone_on hτ₂_01 hhi.1 hτ₂_in.2)
        p (r + 4 * Δ)
      have hQ1 : Q.eval (g.toFun τ₁) = (Q.edge j).eval s₁ := by
        rw [hgτ₁, Q.eval_of_mem_edge j ⟨by linarith [hs₁_mem.1.1], by linarith [hs₁_mem.1.2]⟩]
        have : (j.1 : ℝ) + s₁ - (j.1 : ℝ) = s₁ := by ring
        rw [this]
      have hQ2 : Q.eval (g.toFun τ₂) = (Q.edge j).eval s₂ := by
        rw [hgτ₂, Q.eval_of_mem_edge j ⟨by linarith [hs₂_mem.1.1], by linarith [hs₂_mem.1.2]⟩]
        have : (j.1 : ℝ) + s₂ - (j.1 : ℝ) = s₂ := by ring
        rw [this]
      have hd1 : dist (P.eval u₁) ((Q.edge j).eval s₁) ≤ Δ := by
        rw [← hQ1]; exact hfg τ₁ hτ₁_01
      have hd2 : dist (P.eval v₁) ((Q.edge j).eval s₂) ≤ Δ := by
        rw [← hQ2]; exact hfg τ₂ hτ₂_01
      have htri : dist ((Q.edge j).eval s₁) ((Q.edge j).eval s₂) ≤
          dist (P.eval u₁) (P.eval v₁) + 2 * Δ := by
        have h1 := dist_triangle ((Q.edge j).eval s₁) (P.eval u₁) ((Q.edge j).eval s₂)
        have h2 := dist_triangle (P.eval u₁) (P.eval v₁) ((Q.edge j).eval s₂)
        rw [dist_comm ((Q.edge j).eval s₁) (P.eval u₁)] at h1
        linarith
      linarith
  · rw [Segment.lengthInBall_eq_zero_of_not_intersectsBall _ hint]
    exact mul_nonneg (by norm_num) (P.subcurveLengthInBall_nonneg _ _ _ _)

/-- **Lemma 3 (`lem:long_edges_packed`)**: If `P` is `c`-packed, then the set of long edges of `Q`
(those of length strictly exceeding `4 * d_F(P, Q)`) is `6c`-packed. -/
theorem longEdges_isPacked {d : ℕ} {P Q : PolygonalCurve d} {c : ℝ}
    (hP : IsPacked P c) :
    IsPackedSegments (fun j : longEdges P Q => Q.edge j.1) (6 * c) := by
  classical
  obtain ⟨f, g, hfg⟩ := exists_optimal_matching P Q
  set Δ := frechetDist P Q
  have hΔ : 0 ≤ Δ := frechetDist_nonneg P Q
  let u : Fin Q.numEdges → ℝ := fun j => f.toFun (matchedLo g j)
  let v : Fin Q.numEdges → ℝ := fun j => f.toFun (matchedHi g j)
  have huv : ∀ j : Fin Q.numEdges, u j ≤ v j := fun j =>
    f.monotone_on (matchedLo_spec g j).1 (matchedHi_spec g j).1 (matchedLo_lt_matchedHi g j).le
  have hord : ∀ j₁ j₂ : Fin Q.numEdges, j₁.1 < j₂.1 → v j₁ ≤ u j₂ := fun j₁ j₂ hlt =>
    f.monotone_on (matchedHi_spec g j₁).1 (matchedLo_spec g j₂).1 (matchedHi_le_matchedLo g hlt)
  rw [isPackedSegments_iff]
  intro p r hr
  have hsum_sub : ∀ R : ℝ,
      ∑ j : longEdges P Q,
        P.subcurveLengthInBall (u j.1) (v j.1) p R ≤ P.lengthInBall p R := by
    intro R
    calc
      ∑ j : longEdges P Q,
          P.subcurveLengthInBall (u j.1) (v j.1) p R
          = ∑ j ∈ longEdges P Q,
              P.subcurveLengthInBall (u j) (v j) p R :=
            Finset.sum_coe_sort (longEdges P Q)
              (fun j => P.subcurveLengthInBall (u j) (v j) p R)
      _ ≤ ∑ j : Fin Q.numEdges, P.subcurveLengthInBall (u j) (v j) p R :=
            Finset.sum_le_univ_sum_of_nonneg fun j => P.subcurveLengthInBall_nonneg _ _ _ _
      _ ≤ P.lengthInBall p R := P.sum_subcurveLengthInBall_le_lengthInBall u v huv hord p R
  rcases le_or_gt (2 * Δ) r with hΔr | hrΔ
  · calc
      ∑ j : longEdges P Q, (Q.edge j.1).lengthInBall p r
          ≤ ∑ j : longEdges P Q,
              2 * P.subcurveLengthInBall (u j.1) (v j.1) p (r + 4 * Δ) :=
            Finset.sum_le_sum fun j _ =>
              longEdge_lengthInBall_le_two_mul hfg j.1
                (le_of_lt ((isLongEdge_iff P Q j.1).mp (mem_longEdges.mp j.2))) p r
      _ = 2 * ∑ j : longEdges P Q,
            P.subcurveLengthInBall (u j.1) (v j.1) p (r + 4 * Δ) := by
            rw [Finset.mul_sum]
      _ ≤ 2 * P.lengthInBall p (r + 4 * Δ) := by
            gcongr; exact hsum_sub (r + 4 * Δ)
      _ ≤ 2 * (c * (r + 4 * Δ)) := by
            gcongr; exact (isPacked_iff P c).mp hP p (r + 4 * Δ) (by linarith)
      _ ≤ 6 * c * r := by
            have hc := hP.nonneg
            nlinarith
  · have hΔpos : 0 < Δ := by linarith
    let F : Finset (longEdges P Q) :=
      Finset.univ.filter fun j => (Q.edge j.1).IntersectsBall p r
    have hcard_mul : (F.card : ℝ) * (2 * Δ) ≤ c * (r + 4 * Δ) := by
      calc
        (F.card : ℝ) * (2 * Δ) = ∑ _j ∈ F, (2 * Δ) := by simp
        _ ≤ ∑ j ∈ F, P.subcurveLengthInBall (u j.1) (v j.1) p (r + 4 * Δ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hint : (Q.edge j.1).IntersectsBall p r := (Finset.mem_filter.mp hj).2
          have hA := longEdge_subcurve_length_ge hfg j.1 (le_refl (4 * Δ))
            (le_of_lt ((isLongEdge_iff P Q j.1).mp (mem_longEdges.mp j.2))) hint
          have hrad : P.subcurveLengthInBall (u j.1) (v j.1) p (r + 4 * Δ - Δ) ≤
              P.subcurveLengthInBall (u j.1) (v j.1) p (r + 4 * Δ) := by
            rw [PolygonalCurve.subcurveLengthInBall_eq_sum,
              PolygonalCurve.subcurveLengthInBall_eq_sum]
            exact Finset.sum_le_sum fun i _ =>
              (P.edge i).subLengthInBall_mono_radius _ _ p (by linarith)
          linarith
        _ ≤ ∑ j : longEdges P Q,
              P.subcurveLengthInBall (u j.1) (v j.1) p (r + 4 * Δ) :=
          Finset.sum_le_univ_sum_of_nonneg fun j => P.subcurveLengthInBall_nonneg _ _ _ _
        _ ≤ P.lengthInBall p (r + 4 * Δ) := hsum_sub (r + 4 * Δ)
        _ ≤ c * (r + 4 * Δ) := (isPacked_iff P c).mp hP p (r + 4 * Δ) (by linarith)
    have hcard : (F.card : ℝ) ≤ 3 * c := by
      have hc := hP.nonneg
      have h1 : (F.card : ℝ) * (2 * Δ) ≤ 3 * c * (2 * Δ) := by nlinarith
      exact le_of_mul_le_mul_right h1 (by linarith)
    calc
      ∑ j : longEdges P Q, (Q.edge j.1).lengthInBall p r
          = ∑ j ∈ F, (Q.edge j.1).lengthInBall p r := by
            symm
            refine Finset.sum_subset (Finset.subset_univ F) fun j _ hj => ?_
            have hnot : ¬ (Q.edge j.1).IntersectsBall p r := by simpa [F] using hj
            exact Segment.lengthInBall_eq_zero_of_not_intersectsBall _ hnot
      _ ≤ ∑ _j ∈ F, (2 * r) :=
            Finset.sum_le_sum fun j _ => (Q.edge j.1).lengthInBall_le_two_mul p hr.le
      _ = (F.card : ℝ) * (2 * r) := by simp
      _ ≤ (3 * c) * (2 * r) := by nlinarith
      _ = 6 * c * r := by ring

/-- Direct ball-intersection count for long edges of `Q`: when `P` is `c`-packed, any finite set
`F` of long edges of `Q` of length at least `ℓ > 0` intersecting `B(p, r)` (`r ≥ 0`) has
cardinality at most `2 * c * (1 + r / ℓ)`. -/
theorem card_longEdges_intersect_ball_le {d : ℕ} {P Q : PolygonalCurve d} {c ℓ r : ℝ}
    (hP : IsPacked P c) (hℓ : 0 < ℓ) (hr : 0 ≤ r)
    (p : EuclideanSpace ℝ (Fin d)) (F : Finset (Fin Q.numEdges))
    (hF : ∀ j ∈ F, IsLongEdge P Q j ∧ ℓ ≤ (Q.edge j).length ∧ (Q.edge j).IntersectsBall p r) :
    (F.card : ℝ) ≤ 2 * c * (1 + r / ℓ) := by
  obtain ⟨f, g, hfg⟩ := exists_optimal_matching P Q
  set Δ := frechetDist P Q
  have hΔ : 0 ≤ Δ := frechetDist_nonneg P Q
  set ℓ' := max ℓ (4 * Δ)
  have hℓ'pos : 0 < ℓ' := lt_of_lt_of_le hℓ (le_max_left _ _)
  have hℓ'4 : 4 * Δ ≤ ℓ' := le_max_right _ _
  let u : Fin Q.numEdges → ℝ := fun j => f.toFun (matchedLo g j)
  let v : Fin Q.numEdges → ℝ := fun j => f.toFun (matchedHi g j)
  have huv : ∀ j : Fin Q.numEdges, u j ≤ v j := fun j =>
    f.monotone_on (matchedLo_spec g j).1 (matchedHi_spec g j).1 (matchedLo_lt_matchedHi g j).le
  have hord : ∀ j₁ j₂ : Fin Q.numEdges, j₁.1 < j₂.1 → v j₁ ≤ u j₂ := fun j₁ j₂ hlt =>
    f.monotone_on (matchedHi_spec g j₁).1 (matchedLo_spec g j₂).1 (matchedHi_le_matchedLo g hlt)
  have hmul : (F.card : ℝ) * (ℓ' / 2) ≤ c * (r + ℓ') := by
    calc
      (F.card : ℝ) * (ℓ' / 2) = ∑ _j ∈ F, (ℓ' / 2) := by simp
      _ ≤ ∑ j ∈ F, P.subcurveLengthInBall (u j) (v j) p (r + ℓ' - Δ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hmem := hF j hj
        have hlen' : ℓ' ≤ (Q.edge j).length :=
          max_le hmem.2.1 (le_of_lt ((isLongEdge_iff P Q j).mp hmem.1))
        exact longEdge_subcurve_length_ge hfg j hℓ'4 hlen' hmem.2.2
      _ ≤ ∑ j : Fin Q.numEdges, P.subcurveLengthInBall (u j) (v j) p (r + ℓ' - Δ) :=
        Finset.sum_le_univ_sum_of_nonneg fun j => P.subcurveLengthInBall_nonneg _ _ _ _
      _ ≤ P.lengthInBall p (r + ℓ' - Δ) :=
        P.sum_subcurveLengthInBall_le_lengthInBall u v huv hord p (r + ℓ' - Δ)
      _ ≤ c * (r + ℓ' - Δ) := (isPacked_iff P c).mp hP p (r + ℓ' - Δ) (by linarith)
      _ ≤ c * (r + ℓ') := by
        have hc := hP.nonneg
        nlinarith
  have hcard' : (F.card : ℝ) ≤ 2 * c * (1 + r / ℓ') := by
    have hEq : 2 * c * (1 + r / ℓ') * (ℓ' / 2) = c * (r + ℓ') := by
      have h0 : ℓ' ≠ 0 := ne_of_gt hℓ'pos
      field_simp [h0]
      ring
    exact le_of_mul_le_mul_right (by linarith) (half_pos hℓ'pos)
  have hdiv : r / ℓ' ≤ r / ℓ := div_le_div_of_nonneg_left hr hℓ (le_max_left _ _)
  have hc := hP.nonneg
  nlinarith

/-! ### Helper: Fiber Decomposition and Cell-to-Ball Geometry -/

/-- If cell `(i, j)` intersects `Δ`-free space, then `A.edge i` intersects the ball centered at
`(B.edge j).midpoint` of radius `(B.edge j).length / 2 + Δ`. -/
private theorem edge_intersectsBall_midpoint_of_cellFree {d : ℕ} {A B : PolygonalCurve d}
    {Δ : ℝ} {i : Fin A.numEdges} {j : Fin B.numEdges}
    (h : CellIntersectsFreeSpace A B Δ i j) :
    (A.edge i).IntersectsBall (B.edge j).midpoint ((B.edge j).length / 2 + Δ) := by
  obtain ⟨s, hs, t, ht, hdist⟩ := (cellIntersectsFreeSpace_iff_edges A B Δ i j).mp h
  rw [Segment.intersectsBall_iff]
  refine ⟨s, hs, ?_⟩
  calc
    dist ((A.edge i).eval s) (B.edge j).midpoint
        ≤ dist ((A.edge i).eval s) ((B.edge j).eval t) +
          dist ((B.edge j).eval t) (B.edge j).midpoint := dist_triangle _ _ _
    _ ≤ Δ + (B.edge j).length / 2 := add_le_add hdist ((B.edge j).dist_eval_midpoint_le ht)
    _ = (B.edge j).length / 2 + Δ := by ring

/-- Symmetry of `CellIntersectsFreeSpace` under swapping the two curves. -/
private theorem cellIntersectsFreeSpace_symm {d : ℕ} (A B : PolygonalCurve d) (Δ : ℝ)
    (i : Fin A.numEdges) (j : Fin B.numEdges) :
    CellIntersectsFreeSpace A B Δ i j ↔ CellIntersectsFreeSpace B A Δ j i := by
  rw [cellIntersectsFreeSpace_iff_edges, cellIntersectsFreeSpace_iff_edges]
  constructor
  · rintro ⟨s, hs, t, ht, hdist⟩
    exact ⟨t, ht, s, hs, by rwa [dist_comm]⟩
  · rintro ⟨t, ht, s, hs, hdist⟩
    exact ⟨s, hs, t, ht, by rwa [dist_comm]⟩

/-- Symmetry of free-cell cardinality under swapping the two curves. -/
theorem card_freeCells_symm {d : ℕ} (A B : PolygonalCurve d) (Δ : ℝ) :
    (freeCells A B Δ).card = (freeCells B A Δ).card := by
  refine Finset.card_bij (fun c _ => (c.2, c.1)) ?_ ?_ ?_
  · intro c hc
    rw [mem_freeCells] at hc ⊢
    exact (cellIntersectsFreeSpace_symm A B Δ c.1 c.2).mp hc
  · intro c₁ _ c₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro c hc
    refine ⟨(c.2, c.1), ?_, rfl⟩
    rw [mem_freeCells] at hc ⊢
    exact (cellIntersectsFreeSpace_symm B A Δ c.1 c.2).mp hc

/-- Counting a finset of pairs by bounding each right-projection fiber. -/
private theorem card_pairs_le_sum_right {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (B : ℝ)
    (hfib : ∀ b : β, ((S.filter fun p => p.2 = b).image Prod.fst).card ≤ B) :
    (S.card : ℝ) ≤ B * (Fintype.card β : ℝ) := by
  have hcard : S.card = ∑ b : β, (S.filter fun p => p.2 = b).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hcast : (S.card : ℝ) = ∑ b : β, ((S.filter fun p => p.2 = b).card : ℝ) := by
    rw [hcard, Nat.cast_sum]
  rw [hcast]
  calc
    ∑ b : β, ((S.filter fun p => p.2 = b).card : ℝ)
        = ∑ b : β, (((S.filter fun p => p.2 = b).image Prod.fst).card : ℝ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          symm
          refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq => ?_
          exact Prod.ext hEq
            ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    _ ≤ ∑ _b : β, B := Finset.sum_le_sum fun b _ => hfib b
    _ = B * (Fintype.card β : ℝ) := by simp [mul_comm]

/-- Counting a finset of pairs by bounding each left-projection fiber. -/
private theorem card_pairs_le_sum_left {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (B : ℝ)
    (hfib : ∀ a : α, ((S.filter fun p => p.1 = a).image Prod.snd).card ≤ B) :
    (S.card : ℝ) ≤ B * (Fintype.card α : ℝ) := by
  have hcard : S.card = ∑ a : α, (S.filter fun p => p.1 = a).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hcast : (S.card : ℝ) = ∑ a : α, ((S.filter fun p => p.1 = a).card : ℝ) := by
    rw [hcard, Nat.cast_sum]
  rw [hcast]
  calc
    ∑ a : α, ((S.filter fun p => p.1 = a).card : ℝ)
        = ∑ a : α, (((S.filter fun p => p.1 = a).image Prod.snd).card : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          symm
          refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq => ?_
          exact Prod.ext
            ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) hEq
    _ ≤ ∑ _a : α, B := Finset.sum_le_sum fun a _ => hfib a
    _ = B * (Fintype.card α : ℝ) := by simp [mul_comm]

/-! ### Lemma 5 (`lem:free_short_cells`) and Lemma 6 (`lem:free_long_cells`) -/

/-- Tight short free-cell bound via direct `P`-packedness, yielding the exact constants of
Lemma 5 and Theorem 2 simultaneously. -/
private theorem card_shortFreeCells_le_tight {d : ℕ} {P Q : PolygonalCurve d} {c Δ ε : ℝ}
    (hP : IsPacked P c) (hΔ : 0 < Δ) (hε0 : 0 < ε) :
    let S := greedySimplification P ((ε / 4) * Δ)
    let Δ_S := (1 + ε / 2) * Δ
    let α := frechetDist P Q / Δ
    ((shortFreeCells P Q S Δ_S).card : ℝ) ≤
      (4 * c + 4 * c / ε + 8 * c * α / ε) * (Q.numEdges : ℝ) := by
  intro S Δ_S α
  set μ := (ε / 4) * Δ
  have hμ : 0 < μ := by positivity
  have hΔ_S_nn : 0 ≤ Δ_S := by positivity
  have hΔstar_nn : 0 ≤ frechetDist P Q := frechetDist_nonneg P Q
  have hbound := card_pairs_le_sum_right (shortFreeCells P Q S Δ_S)
    (4 * c + 4 * c / ε + 8 * c * α / ε) fun j => by
      set F := ((shortFreeCells P Q S Δ_S).filter fun p => p.2 = j).image Prod.fst
      set r := 2 * frechetDist P Q + Δ_S
      have hr : 0 ≤ r := by linarith
      have hF : ∀ i ∈ F, μ ≤ (S.edge i).length ∧
          (S.edge i).IntersectsBall (Q.edge j).midpoint r := by
        intro i hi
        obtain ⟨cell, hcell, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨hshort, hcell2⟩ := Finset.mem_filter.mp hcell
        obtain ⟨hfree, hshortEdge⟩ := mem_shortFreeCells.mp hshort
        have hcellFree : CellIntersectsFreeSpace S Q Δ_S cell.1 cell.2 := mem_freeCells.mp hfree
        rw [hcell2] at hcellFree hshortEdge
        refine ⟨greedySimplification_edge_length_ge P hμ cell.1, ?_⟩
        have hint := edge_intersectsBall_midpoint_of_cellFree hcellFree
        rw [Segment.intersectsBall_iff] at hint ⊢
        obtain ⟨s, hs, hdist⟩ := hint
        have hlen : (Q.edge j).length ≤ 4 * frechetDist P Q := (isShortEdge_iff P Q j).mp hshortEdge
        exact ⟨s, hs, by dsimp [r]; linarith⟩
      have hcard := card_greedySimplification_edges_intersect_ball_le hP hμ hμ hr
        (Q.edge j).midpoint F hF
      have hEq : c * (1 + (r + μ) / μ) = 4 * c + 4 * c / ε + 8 * c * α / ε := by
        dsimp [r, Δ_S, μ, α]
        have hεne : ε ≠ 0 := ne_of_gt hε0
        have hΔne : Δ ≠ 0 := ne_of_gt hΔ
        field_simp [hεne, hΔne]
        ring
      rwa [hEq] at hcard
  simpa only [Fintype.card_fin] using hbound

/-- **Lemma 5 (`lem:free_short_cells`)**: At most `(12c + 24c / ε + 48cα / ε) * m` short cells of
`(S, Q)` contain a `(1 + ε / 2) * Δ`-free point, where `S` is the greedy
`(ε / 4) * Δ`-simplification of `c`-packed `P` and `α = d_F(P, Q) / Δ`. -/
theorem card_shortFreeCells_le {d : ℕ} {P Q : PolygonalCurve d} {c Δ ε : ℝ}
    (hP : IsPacked P c) (hΔ : 0 < Δ) (hε0 : 0 < ε) :
    let S := greedySimplification P ((ε / 4) * Δ)
    let Δ_S := (1 + ε / 2) * Δ
    let α := frechetDist P Q / Δ
    ((shortFreeCells P Q S Δ_S).card : ℝ) ≤
      (12 * c + 24 * c / ε + 48 * c * α / ε) * (Q.numVertices : ℝ) := by
  intro S Δ_S α
  have htight := card_shortFreeCells_le_tight (Q := Q) hP hΔ hε0
  have hc : 0 ≤ c := hP.nonneg
  have hα : 0 ≤ α := div_nonneg (frechetDist_nonneg P Q) hΔ.le
  have hcoef : 4 * c + 4 * c / ε + 8 * c * α / ε ≤ 12 * c + 24 * c / ε + 48 * c * α / ε := by
    have h1 : 0 ≤ c / ε := div_nonneg hc hε0.le
    have h2 : 0 ≤ c * (α / ε) := mul_nonneg hc (div_nonneg hα hε0.le)
    simp only [mul_div_assoc]
    linarith
  have hm : (Q.numEdges : ℝ) ≤ (Q.numVertices : ℝ) := by
    rw [PolygonalCurve.numEdges_eq]
    exact_mod_cast Nat.sub_le Q.numVertices 1
  have hnn : 0 ≤ 12 * c + 24 * c / ε + 48 * c * α / ε := by
    positivity
  calc
    ((shortFreeCells P Q S Δ_S).card : ℝ)
        ≤ (4 * c + 4 * c / ε + 8 * c * α / ε) * (Q.numEdges : ℝ) := htight
    _ ≤ (12 * c + 24 * c / ε + 48 * c * α / ε) * (Q.numEdges : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ ≤ (12 * c + 24 * c / ε + 48 * c * α / ε) * (Q.numVertices : ℝ) :=
      mul_le_mul_of_nonneg_left hm hnn

/-- Tight long free-cell bound via charging each long cell to its shorter edge. -/
private theorem card_longFreeCells_le_tight {d : ℕ} {P Q : PolygonalCurve d} {c Δ ε : ℝ}
    (hP : IsPacked P c) (hΔ : 0 < Δ) (hε0 : 0 < ε) :
    let S := greedySimplification P ((ε / 4) * Δ)
    let Δ_S := (1 + ε / 2) * Δ
    ((longFreeCells P Q S Δ_S).card : ℝ) ≤
      (7 * c + 8 * c / ε) * (P.numEdges : ℝ) +
        (9 / 2 * c + 4 * c / ε) * (Q.numEdges : ℝ) := by
  classical
  intro S Δ_S
  set μ := (ε / 4) * Δ
  have hμ : 0 < μ := by positivity
  have hc : 0 ≤ c := hP.nonneg
  have hΔ_S_nn : 0 ≤ Δ_S := by positivity
  set L := longFreeCells P Q S Δ_S
  set A := L.filter fun cell => (S.edge cell.1).length ≤ (Q.edge cell.2).length
  set B := L.filter fun cell => (Q.edge cell.2).length < (S.edge cell.1).length
  have hcard_split : L.card = A.card + B.card := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro cell h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hunion : A ∪ B = L := by
      ext cell
      simp only [Finset.mem_union, A, B, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases le_or_gt (S.edge cell.1).length (Q.edge cell.2).length with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hA : (A.card : ℝ) ≤ (7 * c + 8 * c / ε) * (P.numEdges : ℝ) := by
    have hA' := card_pairs_le_sum_left A (7 * c + 8 * c / ε) fun i => by
      set F := (A.filter fun p => p.1 = i).image Prod.snd
      set ℓ := (S.edge i).length
      have hμ_le : μ ≤ ℓ := greedySimplification_edge_length_ge P hμ i
      have hℓ : 0 < ℓ := lt_of_lt_of_le hμ hμ_le
      set r := ℓ / 2 + Δ_S
      have hr : 0 ≤ r := by dsimp [r]; linarith
      have hF : ∀ j ∈ F, IsLongEdge P Q j ∧ ℓ ≤ (Q.edge j).length ∧
          (Q.edge j).IntersectsBall (S.edge i).midpoint r := by
        intro j hj
        obtain ⟨cell, hcell, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hA_mem, hcell1⟩ := Finset.mem_filter.mp hcell
        obtain ⟨hL_mem, hlen_le⟩ := Finset.mem_filter.mp hA_mem
        obtain ⟨hfree, hlong⟩ := mem_longFreeCells.mp hL_mem
        have hcellFree : CellIntersectsFreeSpace S Q Δ_S cell.1 cell.2 := mem_freeCells.mp hfree
        rw [hcell1] at hlen_le hcellFree
        refine ⟨hlong, hlen_le, ?_⟩
        exact edge_intersectsBall_midpoint_of_cellFree
          ((cellIntersectsFreeSpace_symm S Q Δ_S i cell.2).mp hcellFree)
      have hcard := card_longEdges_intersect_ball_le hP hℓ hr (S.edge i).midpoint F hF
      have hdiv : Δ_S / ℓ ≤ Δ_S / μ := div_le_div_of_nonneg_left hΔ_S_nn hμ hμ_le
      have hEq1 : 1 + r / ℓ = 3 / 2 + Δ_S / ℓ := by
        dsimp [r]
        have h0 : ℓ ≠ 0 := ne_of_gt hℓ
        field_simp [h0]
        ring
      have hEq2 : 2 * c * (3 / 2 + Δ_S / μ) = 7 * c + 8 * c / ε := by
        dsimp [Δ_S, μ]
        have hεne : ε ≠ 0 := ne_of_gt hε0
        have hΔne : Δ ≠ 0 := ne_of_gt hΔ
        field_simp [hεne, hΔne]
        ring
      rw [hEq1] at hcard
      calc
        (F.card : ℝ) ≤ 2 * c * (3 / 2 + Δ_S / ℓ) := hcard
        _ ≤ 2 * c * (3 / 2 + Δ_S / μ) := by nlinarith
        _ = 7 * c + 8 * c / ε := hEq2
    simp only [Fintype.card_fin] at hA'
    have hS_le : (S.numEdges : ℝ) ≤ (P.numEdges : ℝ) := by
      exact_mod_cast greedySimplification_numEdges_le P μ
    have hnn : 0 ≤ 7 * c + 8 * c / ε := by positivity
    exact le_trans hA' (mul_le_mul_of_nonneg_left hS_le hnn)
  have hB : (B.card : ℝ) ≤ (9 / 2 * c + 4 * c / ε) * (Q.numEdges : ℝ) := by
    have hB' := card_pairs_le_sum_right B (9 / 2 * c + 4 * c / ε) fun j => by
      set F := (B.filter fun p => p.2 = j).image Prod.fst
      set ℓ := max (Q.edge j).length μ
      have hμ_le : μ ≤ ℓ := le_max_right _ _
      have hq_le : (Q.edge j).length ≤ ℓ := le_max_left _ _
      have hℓ : 0 < ℓ := lt_of_lt_of_le hμ hμ_le
      set r := (Q.edge j).length / 2 + Δ_S
      have hr : 0 ≤ r := by dsimp [r]; linarith [(Q.edge j).length_nonneg]
      have hF : ∀ i ∈ F, ℓ ≤ (S.edge i).length ∧
          (S.edge i).IntersectsBall (Q.edge j).midpoint r := by
        intro i hi
        obtain ⟨cell, hcell, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨hB_mem, hcell2⟩ := Finset.mem_filter.mp hcell
        obtain ⟨hL_mem, hlen_lt⟩ := Finset.mem_filter.mp hB_mem
        obtain ⟨hfree, _⟩ := mem_longFreeCells.mp hL_mem
        have hcellFree : CellIntersectsFreeSpace S Q Δ_S cell.1 cell.2 := mem_freeCells.mp hfree
        rw [hcell2] at hlen_lt hcellFree
        refine ⟨max_le hlen_lt.le (greedySimplification_edge_length_ge P hμ cell.1), ?_⟩
        exact edge_intersectsBall_midpoint_of_cellFree hcellFree
      have hcard := card_greedySimplification_edges_intersect_ball_le hP hμ hℓ hr
        (Q.edge j).midpoint F hF
      have h1 : (Q.edge j).length / 2 / ℓ ≤ 1 / 2 := by
        rw [div_le_iff₀ hℓ]
        linarith
      have h2 : (Δ_S + μ) / ℓ ≤ (Δ_S + μ) / μ :=
        div_le_div_of_nonneg_left (by linarith) hμ hμ_le
      have hEq1 : (r + μ) / ℓ = (Q.edge j).length / 2 / ℓ + (Δ_S + μ) / ℓ := by
        dsimp [r]; ring
      have hEq2 : c * (1 + 1 / 2 + (Δ_S + μ) / μ) = 9 / 2 * c + 4 * c / ε := by
        dsimp [Δ_S, μ]
        have hεne : ε ≠ 0 := ne_of_gt hε0
        have hΔne : Δ ≠ 0 := ne_of_gt hΔ
        field_simp [hεne, hΔne]
        ring
      rw [hEq1] at hcard
      calc
        (F.card : ℝ) ≤ c * (1 + ((Q.edge j).length / 2 / ℓ + (Δ_S + μ) / ℓ)) := hcard
        _ ≤ c * (1 + 1 / 2 + (Δ_S + μ) / μ) := by nlinarith
        _ = 9 / 2 * c + 4 * c / ε := hEq2
    simpa only [Fintype.card_fin] using hB'
  have hcast : (L.card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    rw [hcard_split, Nat.cast_add]
  linarith

/-- **Lemma 6 (`lem:free_long_cells`, non-strict form for all `c ≥ 0`)**: At most
`(15c + 24c / ε) * (n + m)` long cells of `(S, Q)` contain a `(1 + ε / 2) * Δ`-free point. -/
theorem card_longFreeCells_le {d : ℕ} {P Q : PolygonalCurve d} {c Δ ε : ℝ}
    (hP : IsPacked P c) (hΔ : 0 < Δ) (hε0 : 0 < ε) :
    let S := greedySimplification P ((ε / 4) * Δ)
    let Δ_S := (1 + ε / 2) * Δ
    ((longFreeCells P Q S Δ_S).card : ℝ) ≤
      (15 * c + 24 * c / ε) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
  intro S Δ_S
  have htight := card_longFreeCells_le_tight (Q := Q) hP hΔ hε0
  have hc : 0 ≤ c := hP.nonneg
  have hPn : (P.numEdges : ℝ) ≤ (P.numVertices : ℝ) := by
    rw [PolygonalCurve.numEdges_eq]; exact_mod_cast Nat.sub_le P.numVertices 1
  have hQm : (Q.numEdges : ℝ) ≤ (Q.numVertices : ℝ) := by
    rw [PolygonalCurve.numEdges_eq]; exact_mod_cast Nat.sub_le Q.numVertices 1
  have h1 : 0 ≤ c / ε := div_nonneg hc hε0.le
  dsimp only at htight
  simp only [mul_div_assoc] at htight ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) P.numEdges, Nat.cast_nonneg (α := ℝ) Q.numEdges]

/-- **Lemma 6 (`lem:free_long_cells`, strict inequality for `c > 0`)**: Strictly fewer than
`(15c + 24c / ε) * (n + m)` long cells of `(S, Q)` contain a `(1 + ε / 2) * Δ`-free point. -/
theorem card_longFreeCells_lt {d : ℕ} {P Q : PolygonalCurve d} {c Δ ε : ℝ}
    (hP : IsPacked P c) (hcpos : 0 < c) (hΔ : 0 < Δ) (hε0 : 0 < ε) :
    let S := greedySimplification P ((ε / 4) * Δ)
    let Δ_S := (1 + ε / 2) * Δ
    ((longFreeCells P Q S Δ_S).card : ℝ) <
      (15 * c + 24 * c / ε) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
  intro S Δ_S
  have htight := card_longFreeCells_le_tight (Q := Q) hP hΔ hε0
  have hPn : (P.numEdges : ℝ) ≤ (P.numVertices : ℝ) := by
    rw [PolygonalCurve.numEdges_eq]; exact_mod_cast Nat.sub_le P.numVertices 1
  have hQm : (Q.numEdges : ℝ) ≤ (Q.numVertices : ℝ) := by
    rw [PolygonalCurve.numEdges_eq]; exact_mod_cast Nat.sub_le Q.numVertices 1
  have hPpos : (1 : ℝ) ≤ (P.numVertices : ℝ) := by exact_mod_cast P.numVertices_pos
  have hQpos : (1 : ℝ) ≤ (Q.numVertices : ℝ) := by exact_mod_cast Q.numVertices_pos
  have h1 : 0 < c / ε := div_pos hcpos hε0
  dsimp only at htight
  simp only [mul_div_assoc] at htight ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) P.numEdges, Nat.cast_nonneg (α := ℝ) Q.numEdges]

/-! ### Theorem 2 (`thm:symmetric_complexity_free_space`) -/

/-- Asymmetric helper for Theorem 2 when `P` is `c`-packed. -/
private theorem symmetric_complexity_free_space_left {d : ℕ} {P Q : PolygonalCurve d}
    {c Δ ε : ℝ} (hP : IsPacked P c) (hΔ : 0 < Δ) (hε0 : 0 < ε) :
    let S_P := greedySimplification P ((ε / 4) * Δ)
    let S_Q := greedySimplification Q ((ε / 4) * Δ)
    let Δ_S := (1 + ε / 2) * Δ
    let α := frechetDist P Q / Δ
    ((freeCells S_P S_Q Δ_S).card : ℝ) ≤
      (27 * c + 48 * c * ((1 + α) / ε)) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
  intro S_P S_Q Δ_S α
  set μ := (ε / 4) * Δ
  have hμ : 0 < μ := by positivity
  have hc : 0 ≤ c := hP.nonneg
  have hα : 0 ≤ α := div_nonneg (frechetDist_nonneg P Q) hΔ.le
  have hpart : ((freeCells S_P S_Q Δ_S).card : ℝ) =
      ((shortFreeCells P S_Q S_P Δ_S).card : ℝ) + ((longFreeCells P S_Q S_P Δ_S).card : ℝ) := by
    rw [card_freeCells_eq_short_add_long P S_Q S_P Δ_S, Nat.cast_add]
  have hshort := card_shortFreeCells_le_tight (Q := S_Q) hP hΔ hε0
  have hlong := card_longFreeCells_le_tight (Q := S_Q) hP hΔ hε0
  have hα'_le : frechetDist P S_Q / Δ ≤ α + ε / 4 := by
    have htri : frechetDist P S_Q ≤ frechetDist P Q + μ :=
      le_trans (frechetDist_triangle P Q S_Q)
        (add_le_add le_rfl (greedySimplification_frechetDist_le Q hμ))
    have hdiv : frechetDist P S_Q / Δ ≤ (frechetDist P Q + μ) / Δ :=
      div_le_div_of_nonneg_right htri hΔ.le
    have hEq : (frechetDist P Q + μ) / Δ = α + ε / 4 := by
      dsimp [α, μ]
      have hΔne : Δ ≠ 0 := ne_of_gt hΔ
      field_simp [hΔne]
    rwa [hEq] at hdiv
  have hshift : 8 * c * (frechetDist P S_Q / Δ) / ε ≤ 8 * c * α / ε + 2 * c := by
    have hmul : 8 * c * (frechetDist P S_Q / Δ) ≤ 8 * c * (α + ε / 4) := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul hε0.le
    have hEq : 8 * c * (α + ε / 4) / ε = 8 * c * α / ε + 2 * c := by
      have hεne : ε ≠ 0 := ne_of_gt hε0
      field_simp [hεne]
      ring
    rwa [hEq] at hdiv
  have hPn : (P.numEdges : ℝ) ≤ (P.numVertices : ℝ) := by
    rw [PolygonalCurve.numEdges_eq]; exact_mod_cast Nat.sub_le P.numVertices 1
  have hSQm : (S_Q.numEdges : ℝ) ≤ (Q.numVertices : ℝ) := by
    have h1 := greedySimplification_numEdges_le Q μ
    have h2 : Q.numEdges ≤ Q.numVertices := by
      rw [PolygonalCurve.numEdges_eq]; exact Nat.sub_le _ _
    exact_mod_cast le_trans h1 h2
  have hcoef_P : 7 * c + 8 * c / ε ≤ 27 * c + 48 * c * ((1 + α) / ε) := by
    have h1 : 0 ≤ c / ε := div_nonneg hc hε0.le
    have h2 : 0 ≤ c * α / ε := div_nonneg (mul_nonneg hc hα) hε0.le
    have hEq : 48 * c * ((1 + α) / ε) = 48 * (c / ε) + 48 * (c * α / ε) := by ring
    have hEq2 : 8 * c / ε = 8 * (c / ε) := by ring
    rw [hEq, hEq2]; linarith
  have hcoef_Q : 4 * c + 4 * c / ε + (8 * c * α / ε + 2 * c) + (9 / 2 * c + 4 * c / ε) ≤
      27 * c + 48 * c * ((1 + α) / ε) := by
    have h1 : 0 ≤ c / ε := div_nonneg hc hε0.le
    have h2 : 0 ≤ c * α / ε := div_nonneg (mul_nonneg hc hα) hε0.le
    have hEq : 48 * c * ((1 + α) / ε) = 48 * (c / ε) + 48 * (c * α / ε) := by ring
    have hEq2 : 4 * c / ε = 4 * (c / ε) := by ring
    have hEq3 : 8 * c * α / ε = 8 * (c * α / ε) := by ring
    rw [hEq, hEq2, hEq3]; linarith
  have hnn : 0 ≤ 27 * c + 48 * c * ((1 + α) / ε) := by positivity
  calc
    ((freeCells S_P S_Q Δ_S).card : ℝ)
        ≤ (4 * c + 4 * c / ε + 8 * c * (frechetDist P S_Q / Δ) / ε) * (S_Q.numEdges : ℝ) +
          ((7 * c + 8 * c / ε) * (P.numEdges : ℝ) +
            (9 / 2 * c + 4 * c / ε) * (S_Q.numEdges : ℝ)) := by linarith
    _ ≤ (7 * c + 8 * c / ε) * (P.numEdges : ℝ) +
          (4 * c + 4 * c / ε + (8 * c * α / ε + 2 * c) + (9 / 2 * c + 4 * c / ε)) *
            (S_Q.numEdges : ℝ) := by
          have hnnQ : 0 ≤ (S_Q.numEdges : ℝ) := Nat.cast_nonneg _
          nlinarith
    _ ≤ (27 * c + 48 * c * ((1 + α) / ε)) * (P.numEdges : ℝ) +
          (27 * c + 48 * c * ((1 + α) / ε)) * (S_Q.numEdges : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hcoef_P (Nat.cast_nonneg (α := ℝ) P.numEdges)
          have h2 := mul_le_mul_of_nonneg_right hcoef_Q (Nat.cast_nonneg (α := ℝ) S_Q.numEdges)
          linarith
    _ ≤ (27 * c + 48 * c * ((1 + α) / ε)) * (P.numVertices : ℝ) +
          (27 * c + 48 * c * ((1 + α) / ε)) * (Q.numVertices : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hPn hnn
          have h2 := mul_le_mul_of_nonneg_left hSQm hnn
          linarith
    _ = (27 * c + 48 * c * ((1 + α) / ε)) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
          ring

/-- **Theorem 2 (`thm:symmetric_complexity_free_space`)**: Let `P` and `Q` be polygonal curves
with `n` and `m` vertices, let `Δ > 0` and `ε ∈ (0, 1]`, and let `S_P` and `S_Q` be their greedy
`(ε / 4) * Δ`-simplifications. If either `P` or `Q` is `c`-packed, then at most
`(27c + 48c * (1 + α) / ε) * (n + m)` parameter-space cells of `(S_P, S_Q)` intersect the
`(1 + ε / 2) * Δ`-free space, where `α = d_F(P, Q) / Δ`. -/
theorem symmetric_complexity_free_space {d : ℕ} {P Q : PolygonalCurve d} {c Δ ε : ℝ}
    (hPQ : IsPacked P c ∨ IsPacked Q c) (hΔ : 0 < Δ) (hε0 : 0 < ε) (_hε1 : ε ≤ 1) :
    let S_P := greedySimplification P ((ε / 4) * Δ)
    let S_Q := greedySimplification Q ((ε / 4) * Δ)
    let Δ_S := (1 + ε / 2) * Δ
    let α := frechetDist P Q / Δ
    ((freeCells S_P S_Q Δ_S).card : ℝ) ≤
      (27 * c + 48 * c * ((1 + α) / ε)) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
  intro S_P S_Q Δ_S α
  rcases hPQ with hP | hQ
  · exact symmetric_complexity_free_space_left hP hΔ hε0
  · have hsym := symmetric_complexity_free_space_left (P := Q) (Q := P) hQ hΔ hε0
    rw [card_freeCells_symm S_P S_Q Δ_S]
    have hαEq : frechetDist Q P / Δ = α := by rw [frechetDist_symm]
    rw [hαEq] at hsym
    linarith

/-! ### Lemma 2 (`lem:symmetricFreespace`) and Boundary Witness at `Δ = 0` -/

/-- **Lemma 2 (`lem:symmetricFreespace`, Driemel et al. Lemma 4.4)**: If both `P` and `Q` are
`c`-packed, `Δ > 0`, and `ε ∈ (0, 1)`, then at most `(9c / ε) * (n + m)` parameter-space cells of
their greedy `(ε / 4) * Δ`-simplifications intersect the `(1 + ε / 2) * Δ`-free space. -/
theorem symmetric_cpacked_freeCells_le {d : ℕ} {P Q : PolygonalCurve d} {c Δ ε : ℝ}
    (hP : IsPacked P c) (hQ : IsPacked Q c) (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let S_P := greedySimplification P ((ε / 4) * Δ)
    let S_Q := greedySimplification Q ((ε / 4) * Δ)
    let Δ_S := (1 + ε / 2) * Δ
    ((freeCells S_P S_Q Δ_S).card : ℝ) ≤
      (9 * c / ε) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
  classical
  intro S_P S_Q Δ_S
  set μ := (ε / 4) * Δ
  have hμ : 0 < μ := by positivity
  have hc : 0 ≤ c := hP.nonneg
  have hΔ_S_nn : 0 ≤ Δ_S := by positivity
  set L := freeCells S_P S_Q Δ_S
  set A := L.filter fun cell => (S_P.edge cell.1).length ≤ (S_Q.edge cell.2).length
  set B := L.filter fun cell => (S_Q.edge cell.2).length < (S_P.edge cell.1).length
  have hcard_split : L.card = A.card + B.card := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro cell h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hunion : A ∪ B = L := by
      ext cell
      simp only [Finset.mem_union, A, B, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases le_or_gt (S_P.edge cell.1).length (S_Q.edge cell.2).length with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hA : (A.card : ℝ) ≤ (9 / 2 * c + 4 * c / ε) * (P.numVertices : ℝ) := by
    have hA' := card_pairs_le_sum_left A (9 / 2 * c + 4 * c / ε) fun i => by
      set F := (A.filter fun p => p.1 = i).image Prod.snd
      set ℓ := (S_P.edge i).length
      have hμ_le : μ ≤ ℓ := greedySimplification_edge_length_ge P hμ i
      have hℓ : 0 < ℓ := lt_of_lt_of_le hμ hμ_le
      set r := ℓ / 2 + Δ_S
      have hr : 0 ≤ r := by dsimp [r]; linarith
      have hF : ∀ j ∈ F, ℓ ≤ (S_Q.edge j).length ∧
          (S_Q.edge j).IntersectsBall (S_P.edge i).midpoint r := by
        intro j hj
        obtain ⟨cell, hcell, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hA_mem, hcell1⟩ := Finset.mem_filter.mp hcell
        obtain ⟨hL_mem, hlen_le⟩ := Finset.mem_filter.mp hA_mem
        have hcellFree : CellIntersectsFreeSpace S_P S_Q Δ_S cell.1 cell.2 :=
          mem_freeCells.mp hL_mem
        rw [hcell1] at hlen_le hcellFree
        refine ⟨hlen_le, ?_⟩
        exact edge_intersectsBall_midpoint_of_cellFree
          ((cellIntersectsFreeSpace_symm S_P S_Q Δ_S i cell.2).mp hcellFree)
      have hcard := card_greedySimplification_edges_intersect_ball_le hQ hμ hℓ hr
        (S_P.edge i).midpoint F hF
      have hdiv : (Δ_S + μ) / ℓ ≤ (Δ_S + μ) / μ :=
        div_le_div_of_nonneg_left (by linarith) hμ hμ_le
      have hEq1 : (r + μ) / ℓ = 1 / 2 + (Δ_S + μ) / ℓ := by
        dsimp [r]
        have h0 : ℓ ≠ 0 := ne_of_gt hℓ
        field_simp [h0]
        ring
      have hEq2 : c * (1 + 1 / 2 + (Δ_S + μ) / μ) = 9 / 2 * c + 4 * c / ε := by
        dsimp [Δ_S, μ]
        have hεne : ε ≠ 0 := ne_of_gt hε0
        have hΔne : Δ ≠ 0 := ne_of_gt hΔ
        field_simp [hεne, hΔne]
        ring
      rw [hEq1] at hcard
      calc
        (F.card : ℝ) ≤ c * (1 + (1 / 2 + (Δ_S + μ) / ℓ)) := hcard
        _ ≤ c * (1 + 1 / 2 + (Δ_S + μ) / μ) := by nlinarith
        _ = 9 / 2 * c + 4 * c / ε := hEq2
    simp only [Fintype.card_fin] at hA'
    have hSn : (S_P.numEdges : ℝ) ≤ (P.numVertices : ℝ) := by
      have h1 := greedySimplification_numEdges_le P μ
      have h2 : P.numEdges ≤ P.numVertices := by
        rw [PolygonalCurve.numEdges_eq]; exact Nat.sub_le _ _
      exact_mod_cast le_trans h1 h2
    have hnn : 0 ≤ 9 / 2 * c + 4 * c / ε := by positivity
    exact le_trans hA' (mul_le_mul_of_nonneg_left hSn hnn)
  have hB : (B.card : ℝ) ≤ (9 / 2 * c + 4 * c / ε) * (Q.numVertices : ℝ) := by
    have hB' := card_pairs_le_sum_right B (9 / 2 * c + 4 * c / ε) fun j => by
      set F := (B.filter fun p => p.2 = j).image Prod.fst
      set ℓ := (S_Q.edge j).length
      have hμ_le : μ ≤ ℓ := greedySimplification_edge_length_ge Q hμ j
      have hℓ : 0 < ℓ := lt_of_lt_of_le hμ hμ_le
      set r := ℓ / 2 + Δ_S
      have hr : 0 ≤ r := by dsimp [r]; linarith
      have hF : ∀ i ∈ F, ℓ ≤ (S_P.edge i).length ∧
          (S_P.edge i).IntersectsBall (S_Q.edge j).midpoint r := by
        intro i hi
        obtain ⟨cell, hcell, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨hB_mem, hcell2⟩ := Finset.mem_filter.mp hcell
        obtain ⟨hL_mem, hlen_lt⟩ := Finset.mem_filter.mp hB_mem
        have hcellFree : CellIntersectsFreeSpace S_P S_Q Δ_S cell.1 cell.2 :=
          mem_freeCells.mp hL_mem
        rw [hcell2] at hlen_lt hcellFree
        refine ⟨hlen_lt.le, ?_⟩
        exact edge_intersectsBall_midpoint_of_cellFree hcellFree
      have hcard := card_greedySimplification_edges_intersect_ball_le hP hμ hℓ hr
        (S_Q.edge j).midpoint F hF
      have hdiv : (Δ_S + μ) / ℓ ≤ (Δ_S + μ) / μ :=
        div_le_div_of_nonneg_left (by linarith) hμ hμ_le
      have hEq1 : (r + μ) / ℓ = 1 / 2 + (Δ_S + μ) / ℓ := by
        dsimp [r]
        have h0 : ℓ ≠ 0 := ne_of_gt hℓ
        field_simp [h0]
        ring
      have hEq2 : c * (1 + 1 / 2 + (Δ_S + μ) / μ) = 9 / 2 * c + 4 * c / ε := by
        dsimp [Δ_S, μ]
        have hεne : ε ≠ 0 := ne_of_gt hε0
        have hΔne : Δ ≠ 0 := ne_of_gt hΔ
        field_simp [hεne, hΔne]
        ring
      rw [hEq1] at hcard
      calc
        (F.card : ℝ) ≤ c * (1 + (1 / 2 + (Δ_S + μ) / ℓ)) := hcard
        _ ≤ c * (1 + 1 / 2 + (Δ_S + μ) / μ) := by nlinarith
        _ = 9 / 2 * c + 4 * c / ε := hEq2
    simp only [Fintype.card_fin] at hB'
    have hSm : (S_Q.numEdges : ℝ) ≤ (Q.numVertices : ℝ) := by
      have h1 := greedySimplification_numEdges_le Q μ
      have h2 : Q.numEdges ≤ Q.numVertices := by
        rw [PolygonalCurve.numEdges_eq]; exact Nat.sub_le _ _
      exact_mod_cast le_trans h1 h2
    have hnn : 0 ≤ 9 / 2 * c + 4 * c / ε := by positivity
    exact le_trans hB' (mul_le_mul_of_nonneg_left hSm hnn)
  have hcoef : 9 / 2 * c + 4 * c / ε ≤ 9 * c / ε := by
    have h1 : 9 / 2 * c ≤ 9 / 2 * (c / ε) := by
      have : 9 / 2 * (c / ε) = (9 / 2 * c) / ε := by ring
      rw [this, le_div_iff₀ hε0]
      nlinarith
    have hnn : 0 ≤ c / ε := div_nonneg hc hε0.le
    have h2 : 4 * c / ε = 4 * (c / ε) := by ring
    have h3 : 9 * c / ε = 9 * (c / ε) := by ring
    rw [h2, h3]
    linarith
  have hcast : (L.card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    rw [hcard_split, Nat.cast_add]
  have hPnn : 0 ≤ (P.numVertices : ℝ) := Nat.cast_nonneg _
  have hQnn : 0 ≤ (Q.numVertices : ℝ) := Nat.cast_nonneg _
  calc
    (L.card : ℝ) ≤ (9 / 2 * c + 4 * c / ε) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
      linarith
    _ ≤ (9 * c / ε) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoef (by linarith)

/-- Boundary counterexample for Lemma 2 (`lem:symmetricFreespace`, `main.tex` L291) at `Δ = 0`:
for any constant `C : ℝ` and `ε = 1 / 2`, there exist `1`-packed curves `P, Q` (constant curves
with `N + 1` repeated vertices) whose greedy `0`-simplifications retain all `N` zero-length edges
and have `N^2 > C * (1 * (n + m) / ε)` cells intersecting the `0`-free space. -/
theorem counterexample_symmetricFreespace_delta_zero (C : ℝ) :
    ∃ (P Q : PolygonalCurve 1),
      IsPacked P 1 ∧ IsPacked Q 1 ∧
      let S_P := greedySimplification P ((1 / 2 / 4) * 0)
      let S_Q := greedySimplification Q ((1 / 2 / 4) * 0)
      C * (1 * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / (1 / 2)) <
        ((freeCells S_P S_Q ((1 + (1 / 2) / 2) * 0)).card : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (0 : ℝ) (4 * C + 8))
  set N' := max N 1
  have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  let P : PolygonalCurve 1 :=
    { numVertices := N' + 1
      numVertices_pos := Nat.succ_pos N'
      vertex := fun _ => 0 }
  have hP_packed : IsPacked P 1 := by
    rw [isPacked_iff]
    intro p r hr
    rw [PolygonalCurve.lengthInBall_eq_sum]
    have hzero : ∀ i : Fin P.numEdges, (P.edge i).lengthInBall p r = 0 := fun i => by
      have hlen : (P.edge i).length = 0 := by
        rw [Segment.length_eq_dist, PolygonalCurve.edge_start, PolygonalCurve.edge_finish]
        simp [P]
      exact le_antisymm (by linarith [(P.edge i).lengthInBall_le_length p r])
        ((P.edge i).lengthInBall_nonneg p r)
    simp [hzero, hr.le]
  have hscan_id : ∀ (last : Fin P.numVertices) (rest : List (Fin P.numVertices)),
      greedyScan P 0 last rest = rest := by
    intro last rest
    induction rest generalizing last with
    | nil => exact greedyScan_nil P 0 last
    | cons cur tl ih =>
      classical
      rw [greedyScan_cons, ite_eq_left dist_nonneg, ih cur]
  have hS_edges : (greedySimplification P 0).numEdges = N' := by
    rw [PolygonalCurve.numEdges_eq, greedySimplification_numVertices, greedySimplIndices_eq,
      hscan_id, List.length_cons]
    have htail : (List.finRange P.numVertices).tail.length = N' := by
      simp [P]
    omega
  refine ⟨P, P, hP_packed, hP_packed, ?_⟩
  dsimp only
  have hμ0 : (1 / 2 / 4 : ℝ) * 0 = 0 := by ring
  have hΔ0 : (1 + (1 / 2 : ℝ) / 2) * 0 = 0 := by ring
  rw [hμ0, hΔ0]
  have hall : freeCells (greedySimplification P 0) (greedySimplification P 0) 0 = Finset.univ := by
    ext cell
    simp only [mem_freeCells, Finset.mem_univ, iff_true]
    rw [cellIntersectsFreeSpace_iff_edges]
    refine ⟨0, ⟨le_rfl, by norm_num⟩, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [Segment.eval_zero, Segment.eval_zero, PolygonalCurve.edge_start, PolygonalCurve.edge_start,
      greedySimplification_vertex, greedySimplification_vertex]
    simp [P]
  rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hS_edges]
  have hN'_gt : 4 * C + 8 < (N' : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1))
  have hN'_ge1 : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'_pos
  have hPv : (P.numVertices : ℝ) = (N' : ℝ) + 1 := by simp [P]
  rw [hPv, Nat.cast_mul]
  nlinarith

end Papers.arxiv_2508_10537
