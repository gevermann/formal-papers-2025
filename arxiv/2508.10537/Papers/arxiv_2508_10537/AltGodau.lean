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

public import Papers.arxiv_2508_10537.FrechetMetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alt–Godau Cell Propagation: Soundness and Completeness

This module formalizes the Alt–Godau free-space characterization from Section 2 of
`arXiv:2508.10537` (`main.tex` L194–202):

- Exact quadratic closed-interval computation `segmentBallInterval` for the intersection of a
  directed segment with a closed Euclidean ball.
- Cell-boundary reachability propagation (`propEdge`, `cellReach`, `altGodauReachable`).
- Soundness and completeness of Alt–Godau reachability with respect to monotone paths in the
  $\Delta$-free space (`IsReachable`).
- Membership of every reachable cell in `freeCells` (`cellReach_isSome_mem_freeCells`).
-/

public section

namespace Papers.arxiv_2508_10537

open scoped BigOperators RealInnerProductSpace

/-! ### Exact Segment–Ball Intersection Interval -/

/-- Exact closed parameter interval `[lo, hi] ⊆ [0, 1]` where the directed segment from `a` to
`b` lies within Euclidean distance `δ` of `q`, computed via the quadratic formula. -/
noncomputable def segmentBallInterval {d : ℕ}
    (a b q : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Option (ℝ × ℝ) := by
  classical
  let u := b - a
  let w := a - q
  let A := ⟪u, u⟫
  let B := ⟪w, u⟫
  let C := ⟪w, w⟫ - δ ^ 2
  exact if A = 0 then
    if C ≤ 0 then some (0, 1) else none
  else
    let D := B ^ 2 - A * C
    if D < 0 then none
    else
      let lo := max 0 ((-B - Real.sqrt D) / A)
      let hi := min 1 ((-B + Real.sqrt D) / A)
      if lo ≤ hi then some (lo, hi) else none

private theorem dist_sq_segment_eval_sub {d : ℕ}
    (a b q : EuclideanSpace ℝ (Fin d)) (t δ : ℝ) :
    dist (Segment.eval ⟨a, b⟩ t) q ^ 2 - δ ^ 2 =
      ⟪b - a, b - a⟫ * t ^ 2 + 2 * ⟪a - q, b - a⟫ * t + (⟪a - q, a - q⟫ - δ ^ 2) := by
  have hsub : Segment.eval ⟨a, b⟩ t - q = (a - q) + t • (b - a) := by
    rw [Segment.eval_eq]
    module
  rw [dist_eq_norm, hsub, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_comm (b - a) (a - q)]
  simp only [conj_trivial]
  ring

/-- Characterization of `segmentBallInterval` when `0 ≤ δ` and it returns `some (lo, hi)`. -/
theorem segmentBallInterval_some_spec {d : ℕ} {a b q : EuclideanSpace ℝ (Fin d)} {δ lo hi : ℝ}
    (hδ : 0 ≤ δ) (h : segmentBallInterval a b q δ = some (lo, hi)) :
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧
      ∀ t : ℝ, t ∈ Set.Icc lo hi ↔
        t ∈ Set.Icc (0 : ℝ) 1 ∧ dist (Segment.eval ⟨a, b⟩ t) q ≤ δ := by
  classical
  have hquad : ∀ t : ℝ, dist (Segment.eval ⟨a, b⟩ t) q ≤ δ ↔
      ⟪b - a, b - a⟫ * t ^ 2 + 2 * ⟪a - q, b - a⟫ * t + (⟪a - q, a - q⟫ - δ ^ 2) ≤ 0 := by
    intro t
    have hsq : dist (Segment.eval ⟨a, b⟩ t) q ≤ δ ↔
        dist (Segment.eval ⟨a, b⟩ t) q ^ 2 ≤ δ ^ 2 := by
      constructor
      · intro hle; nlinarith [dist_nonneg (x := Segment.eval ⟨a, b⟩ t) (y := q)]
      · intro hle; nlinarith [dist_nonneg (x := Segment.eval ⟨a, b⟩ t) (y := q)]
    rw [hsq, ← sub_nonpos, dist_sq_segment_eval_sub]
  unfold segmentBallInterval at h
  dsimp only at h
  by_cases hA : ⟪b - a, b - a⟫ = 0
  · rw [ite_eq_left hA] at h
    by_cases hC : ⟪a - q, a - q⟫ - δ ^ 2 ≤ 0
    · rw [ite_eq_left hC] at h
      injection h with hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hu0 : b - a = 0 := inner_self_eq_zero.mp hA
      refine ⟨le_rfl, by norm_num, le_rfl, fun t => ?_⟩
      rw [hquad t, hu0, inner_zero_right, inner_zero_right]
      simp only [zero_mul, mul_zero, zero_add]
      exact ⟨fun ht => ⟨ht, hC⟩, fun ht => ht.1⟩
    · rw [ite_eq_right hC] at h
      simp at h
  · rw [ite_eq_right hA] at h
    have hApos : 0 < ⟪b - a, b - a⟫ :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hA)
    set A := ⟪b - a, b - a⟫
    set B := ⟪a - q, b - a⟫
    set C := ⟪a - q, a - q⟫ - δ ^ 2
    set D := B ^ 2 - A * C
    by_cases hD : D < 0
    · rw [ite_eq_left hD] at h
      simp at h
    · rw [ite_eq_right hD] at h
      have hDnn : 0 ≤ D := not_lt.mp hD
      by_cases hlohi : max 0 ((-B - Real.sqrt D) / A) ≤ min 1 ((-B + Real.sqrt D) / A)
      · rw [ite_eq_left hlohi] at h
        injection h with hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        refine ⟨le_max_left _ _, hlohi, min_le_left _ _, fun t => ?_⟩
        rw [hquad t]
        have hfact : A * t ^ 2 + 2 * B * t + C ≤ 0 ↔
            (-B - Real.sqrt D) / A ≤ t ∧ t ≤ (-B + Real.sqrt D) / A := by
          have hid : A * (A * t ^ 2 + 2 * B * t + C) = (A * t + B) ^ 2 - D := by
            dsimp [D]; ring
          have hmul : A * t ^ 2 + 2 * B * t + C ≤ 0 ↔ A * (A * t ^ 2 + 2 * B * t + C) ≤ 0 := by
            constructor
            · intro h1; exact mul_nonpos_of_nonneg_of_nonpos hApos.le h1
            · intro h1; exact nonpos_of_mul_nonpos_right h1 hApos
          have hsq : (A * t + B) ^ 2 ≤ D ↔ |A * t + B| ≤ Real.sqrt D := by
            conv_lhs => rw [← Real.sq_sqrt hDnn]
            rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg D)]
          rw [hmul, hid, sub_nonpos, hsq, abs_le]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨(div_le_iff₀ hApos).mpr (by linarith), (le_div_iff₀ hApos).mpr (by linarith)⟩
          · rintro ⟨h1, h2⟩
            have h1' := (div_le_iff₀ hApos).mp h1
            have h2' := (le_div_iff₀ hApos).mp h2
            exact ⟨by linarith, by linarith⟩
        rw [hfact]
        simp only [Set.mem_Icc, max_le_iff, le_min_iff]
        tauto
      · rw [ite_eq_right hlohi] at h
        simp at h

/-- Characterization of `segmentBallInterval` when `0 ≤ δ` and it returns `none`. -/
theorem segmentBallInterval_none_spec {d : ℕ} {a b q : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : segmentBallInterval a b q δ = none) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, δ < dist (Segment.eval ⟨a, b⟩ t) q := by
  classical
  have hquad : ∀ t : ℝ, δ < dist (Segment.eval ⟨a, b⟩ t) q ↔
      0 < ⟪b - a, b - a⟫ * t ^ 2 + 2 * ⟪a - q, b - a⟫ * t + (⟪a - q, a - q⟫ - δ ^ 2) := by
    intro t
    have hsq : δ < dist (Segment.eval ⟨a, b⟩ t) q ↔
        δ ^ 2 < dist (Segment.eval ⟨a, b⟩ t) q ^ 2 := by
      constructor
      · intro hlt; nlinarith [dist_nonneg (x := Segment.eval ⟨a, b⟩ t) (y := q)]
      · intro hlt; nlinarith [dist_nonneg (x := Segment.eval ⟨a, b⟩ t) (y := q)]
    rw [hsq, ← sub_pos, dist_sq_segment_eval_sub]
  unfold segmentBallInterval at h
  dsimp only at h
  by_cases hA : ⟪b - a, b - a⟫ = 0
  · rw [ite_eq_left hA] at h
    by_cases hC : ⟪a - q, a - q⟫ - δ ^ 2 ≤ 0
    · rw [ite_eq_left hC] at h; simp at h
    · intro t _
      have hu0 : b - a = 0 := inner_self_eq_zero.mp hA
      rw [hquad t, hu0, inner_zero_right, inner_zero_right]
      push Not at hC
      linarith
  · rw [ite_eq_right hA] at h
    have hApos : 0 < ⟪b - a, b - a⟫ :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hA)
    set A := ⟪b - a, b - a⟫
    set B := ⟪a - q, b - a⟫
    set C := ⟪a - q, a - q⟫ - δ ^ 2
    set D := B ^ 2 - A * C
    by_cases hD : D < 0
    · intro t _
      rw [hquad t]
      have hid : A * (A * t ^ 2 + 2 * B * t + C) = (A * t + B) ^ 2 - D := by dsimp [D]; ring
      have hpos : 0 < A * (A * t ^ 2 + 2 * B * t + C) := by
        rw [hid]
        nlinarith [sq_nonneg (A * t + B)]
      exact pos_of_mul_pos_right hpos hApos.le
    · rw [ite_eq_right hD] at h
      have hDnn : 0 ≤ D := not_lt.mp hD
      by_cases hlohi : max 0 ((-B - Real.sqrt D) / A) ≤ min 1 ((-B + Real.sqrt D) / A)
      · rw [ite_eq_left hlohi] at h; simp at h
      · intro t ht
        rw [hquad t]
        by_contra hle
        push Not at hle
        have hid : A * (A * t ^ 2 + 2 * B * t + C) = (A * t + B) ^ 2 - D := by dsimp [D]; ring
        have h1 : (A * t + B) ^ 2 ≤ Real.sqrt D ^ 2 := by
          rw [Real.sq_sqrt hDnn]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hApos.le hle]
        have h2 : |A * t + B| ≤ Real.sqrt D := by
          rw [← abs_of_nonneg (Real.sqrt_nonneg D)]
          exact sq_le_sq.mp h1
        have h3 := abs_le.mp h2
        have hlo : (-B - Real.sqrt D) / A ≤ t := (div_le_iff₀ hApos).mpr (by linarith)
        have hhi : t ≤ (-B + Real.sqrt D) / A := (le_div_iff₀ hApos).mpr (by linarith)
        have : max 0 ((-B - Real.sqrt D) / A) ≤ min 1 ((-B + Real.sqrt D) / A) :=
          le_trans (max_le ht.1 hlo) (le_min ht.2 hhi)
        exact hlohi this

/-- Existence of a `δ`-free point on segment `⟨a, b⟩` yields `segmentBallInterval = some (lo, hi)`
containing that parameter. -/
theorem segmentBallInterval_of_dist_le {d : ℕ} {a b q : EuclideanSpace ℝ (Fin d)} {δ t : ℝ}
    (hδ : 0 ≤ δ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hd : dist (Segment.eval ⟨a, b⟩ t) q ≤ δ) :
    ∃ lo hi : ℝ, segmentBallInterval a b q δ = some (lo, hi) ∧
      0 ≤ lo ∧ lo ≤ t ∧ t ≤ hi ∧ hi ≤ 1 := by
  cases h : segmentBallInterval a b q δ with
  | none =>
    exact absurd hd (not_le_of_gt (segmentBallInterval_none_spec hδ h t ht))
  | some p =>
    obtain ⟨lo, hi⟩ := p
    have hspec := segmentBallInterval_some_spec hδ h
    have hmem : t ∈ Set.Icc lo hi := (hspec.2.2.2 t).mpr ⟨ht, hd⟩
    exact ⟨lo, hi, rfl, hspec.1, hmem.1, hmem.2, hspec.2.2.1⟩

/-- Monotonicity of `segmentBallInterval` in the radius `δ`. -/
theorem segmentBallInterval_mono {d : ℕ} {a b q : EuclideanSpace ℝ (Fin d)}
    {δ₁ δ₂ lo₁ hi₁ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂)
    (h₁ : segmentBallInterval a b q δ₁ = some (lo₁, hi₁)) :
    ∃ lo₂ hi₂ : ℝ, segmentBallInterval a b q δ₂ = some (lo₂, hi₂) ∧
      lo₂ ≤ lo₁ ∧ hi₁ ≤ hi₂ := by
  have hs₁ := segmentBallInterval_some_spec hδ₁ h₁
  have hlo₁ := (hs₁.2.2.2 lo₁).mp ⟨le_rfl, hs₁.2.1⟩
  have hhi₁ := (hs₁.2.2.2 hi₁).mp ⟨hs₁.2.1, le_rfl⟩
  obtain ⟨lo₂, hi₂, h₂, _, hle_lo, _, _⟩ :=
    segmentBallInterval_of_dist_le (le_trans hδ₁ hδ) hlo₁.1 (le_trans hlo₁.2 hδ)
  have hs₂ := segmentBallInterval_some_spec (le_trans hδ₁ hδ) h₂
  have hhi_mem := (hs₂.2.2.2 hi₁).mpr ⟨hhi₁.1, le_trans hhi₁.2 hδ⟩
  exact ⟨lo₂, hi₂, h₂, hle_lo, hhi_mem.2⟩

/-! ### Prefix Restriction of Monotone Reachable Paths -/

/-- Restricting a monotone `Δ`-free path to `[0, τ]` proves reachability of `(f τ, g τ)`. -/
theorem IsReachable.prefix {d : ℕ} {P Q : PolygonalCurve d} {Δ x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) {f : Reparam x} {g : Reparam y}
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (f.toFun t, g.toFun t) ∈ freeSpace P Q Δ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    IsReachable P Q Δ (f.toFun τ) (g.toFun τ) := by
  rw [isReachable_iff]
  by_cases hτ0 : τ = 0
  · subst hτ0
    rw [f.apply_zero hx, g.apply_zero hy]
    refine ⟨Reparam.linear le_rfl, Reparam.linear le_rfl, fun t ht => ?_⟩
    have hf0 : (Reparam.linear le_rfl).toFun t = 0 := by
      have hm := (Reparam.linear le_rfl).maps_to ht
      linarith [hm.1, hm.2]
    rw [hf0]
    have h0 := hfg 0 ⟨le_rfl, by norm_num⟩
    rwa [f.apply_zero hx, g.apply_zero hy] at h0
  · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
    have hmul : ∀ t ∈ Set.Icc (0 : ℝ) 1, τ * t ∈ Set.Icc (0 : ℝ) τ := fun t ht =>
      ⟨mul_nonneg hτ.1 ht.1, by nlinarith [ht.2]⟩
    have hsub : Set.Icc (0 : ℝ) τ ⊆ Set.Icc 0 1 := fun s hs => ⟨hs.1, le_trans hs.2 hτ.2⟩
    let f' : Reparam (f.toFun τ) :=
      { toFun := fun t => f.toFun (τ * t)
        monotone_on := fun t₁ ht₁ t₂ ht₂ hle =>
          f.monotone_on (hsub (hmul t₁ ht₁)) (hsub (hmul t₂ ht₂))
            (mul_le_mul_of_nonneg_left hle hτ.1)
        maps_to := fun t ht =>
          ⟨(f.maps_to (hsub (hmul t ht))).1,
            f.monotone_on (hsub (hmul t ht)) hτ (hmul t ht).2⟩
        surj_on := by
          intro u hu
          have hcont : ContinuousOn f.toFun (Set.Icc 0 τ) := (f.continuousOn hx).mono hsub
          have hmem : u ∈ Set.Icc (f.toFun 0) (f.toFun τ) := by
            rw [f.apply_zero hx]; exact hu
          obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hτ.1 hcont hmem
          refine ⟨s / τ, ⟨div_nonneg hs.1 hτ.1, (div_le_one hτpos).mpr hs.2⟩, ?_⟩
          dsimp only
          rw [mul_div_cancel₀ s hτ0, hfs] }
    let g' : Reparam (g.toFun τ) :=
      { toFun := fun t => g.toFun (τ * t)
        monotone_on := fun t₁ ht₁ t₂ ht₂ hle =>
          g.monotone_on (hsub (hmul t₁ ht₁)) (hsub (hmul t₂ ht₂))
            (mul_le_mul_of_nonneg_left hle hτ.1)
        maps_to := fun t ht =>
          ⟨(g.maps_to (hsub (hmul t ht))).1,
            g.monotone_on (hsub (hmul t ht)) hτ (hmul t ht).2⟩
        surj_on := by
          intro u hu
          have hcont : ContinuousOn g.toFun (Set.Icc 0 τ) := (g.continuousOn hy).mono hsub
          have hmem : u ∈ Set.Icc (g.toFun 0) (g.toFun τ) := by
            rw [g.apply_zero hy]; exact hu
          obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc hτ.1 hcont hmem
          refine ⟨s / τ, ⟨div_nonneg hs.1 hτ.1, (div_le_one hτpos).mpr hs.2⟩, ?_⟩
          dsimp only
          rw [mul_div_cancel₀ s hτ0, hgs] }
    exact ⟨f', g', fun t ht => hfg (τ * t) (hsub (hmul t ht))⟩

/-! ### Alt–Godau Cell Propagation Dynamic Program -/

/-- Propagating entry reachability across a single cell to an exit boundary edge.
If the perpendicular entry edge `perpEntry` is reachable, the entire free interval `[lo, hi]`
is reachable (minimum `lo`); otherwise, if the parallel entry edge `sameEntry` has minimum `r ≤ hi`,
the reachable exit starts at `max lo r`. -/
noncomputable def propEdge (sameEntry perpEntry : Option ℝ)
    (freeInt : Option (ℝ × ℝ)) : Option ℝ :=
  match freeInt with
  | none => none
  | some (lo, hi) =>
    match perpEntry with
    | some _ => some lo
    | none =>
      match sameEntry with
      | none => none
      | some r => by
        classical
        exact if r ≤ hi then some (max lo r) else none

/-- Equation lemma for `propEdge`. -/
theorem propEdge_eq (sameEntry perpEntry : Option ℝ) (freeInt : Option (ℝ × ℝ)) :
    propEdge sameEntry perpEntry freeInt =
      match freeInt with
      | none => none
      | some (lo, hi) =>
        match perpEntry with
        | some _ => some lo
        | none =>
          match sameEntry with
          | none => none
          | some r => by
            classical
            exact if r ≤ hi then some (max lo r) else none := by
  rfl

/-- Vertical free-space interval along `{i} × [j, j + 1]` (or `none` if out of bounds). -/
noncomputable def vFreeInt {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (i j : ℕ) : Option (ℝ × ℝ) :=
  if hi : i < P.numVertices then
    if hj : j < Q.numEdges then
      segmentBallInterval (Q.edge ⟨j, hj⟩).start (Q.edge ⟨j, hj⟩).finish (P.vertex ⟨i, hi⟩) δ
    else none
  else none

/-- Horizontal free-space interval along `[i, i + 1] × {j}` (or `none` if out of bounds). -/
noncomputable def hFreeInt {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (i j : ℕ) : Option (ℝ × ℝ) :=
  if hi : i < P.numEdges then
    if hj : j < Q.numVertices then
      segmentBallInterval (P.edge ⟨i, hi⟩).start (P.edge ⟨i, hi⟩).finish (Q.vertex ⟨j, hj⟩) δ
    else none
  else none

/-- Equation lemma for `vFreeInt` in bounds. -/
theorem vFreeInt_eq {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) {i j : ℕ}
    (hi : i < P.numVertices) (hj : j < Q.numEdges) :
    vFreeInt P Q δ i j =
      segmentBallInterval (Q.edge ⟨j, hj⟩).start (Q.edge ⟨j, hj⟩).finish (P.vertex ⟨i, hi⟩) δ := by
  unfold vFreeInt
  rw [dite_eq_left hi, dite_eq_left hj]

/-- Equation lemma for `hFreeInt` in bounds. -/
theorem hFreeInt_eq {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) {i j : ℕ}
    (hi : i < P.numEdges) (hj : j < Q.numVertices) :
    hFreeInt P Q δ i j =
      segmentBallInterval (P.edge ⟨i, hi⟩).start (P.edge ⟨i, hi⟩).finish (Q.vertex ⟨j, hj⟩) δ := by
  unfold hFreeInt
  rw [dite_eq_left hi, dite_eq_left hj]

/-- Exact Alt–Godau entry reachability `(vReach i j, hReach i j)` for grid cell `(i, j)`.
`vReach i j = some r` records the minimum reachable local `y`-offset `r ∈ [0, 1]` on the left
edge `{i} × [j, j + 1]`, and `hReach i j = some r` records the minimum reachable local `x`-offset
`r ∈ [0, 1]` on the bottom edge `[i, i + 1] × {j}`. -/
noncomputable def cellReach {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) :
    ℕ → ℕ → Option ℝ × Option ℝ
  | 0, 0 => by
    classical
    exact if dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤ δ
      then (some 0, some 0) else (none, none)
  | 0, j + 1 =>
    let prev := cellReach P Q δ 0 j
    let hR := propEdge prev.2 prev.1 (hFreeInt P Q δ 0 (j + 1))
    let vR := by classical exact if hR = some 0 then some 0 else none
    (vR, hR)
  | i + 1, 0 =>
    let prev := cellReach P Q δ i 0
    let vR := propEdge prev.1 prev.2 (vFreeInt P Q δ (i + 1) 0)
    let hR := by classical exact if vR = some 0 then some 0 else none
    (vR, hR)
  | i + 1, j + 1 =>
    let fromLeft := cellReach P Q δ i (j + 1)
    let fromBot := cellReach P Q δ (i + 1) j
    (propEdge fromLeft.1 fromLeft.2 (vFreeInt P Q δ (i + 1) (j + 1)),
     propEdge fromBot.2 fromBot.1 (hFreeInt P Q δ (i + 1) (j + 1)))

/-- Equation for `cellReach` at `(0, 0)`. -/
theorem cellReach_zero_zero {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) :
    cellReach P Q δ 0 0 =
      (by classical
        exact if dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤ δ
          then (some 0, some 0) else (none, none)) := by
  rw [cellReach]

/-- Equation for `cellReach` at `(0, j + 1)`. -/
theorem cellReach_zero_succ {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) (j : ℕ) :
    cellReach P Q δ 0 (j + 1) =
      let prev := cellReach P Q δ 0 j
      let hR := propEdge prev.2 prev.1 (hFreeInt P Q δ 0 (j + 1))
      (by classical exact if hR = some 0 then some 0 else none, hR) := by
  rw [cellReach]

/-- Equation for `cellReach` at `(i + 1, 0)`. -/
theorem cellReach_succ_zero {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) (i : ℕ) :
    cellReach P Q δ (i + 1) 0 =
      let prev := cellReach P Q δ i 0
      let vR := propEdge prev.1 prev.2 (vFreeInt P Q δ (i + 1) 0)
      (vR, by classical exact if vR = some 0 then some 0 else none) := by
  rw [cellReach]

/-- Equation for `cellReach` at `(i + 1, j + 1)`. -/
theorem cellReach_succ_succ {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) (i j : ℕ) :
    cellReach P Q δ (i + 1) (j + 1) =
      let fromLeft := cellReach P Q δ i (j + 1)
      let fromBot := cellReach P Q δ (i + 1) j
      (propEdge fromLeft.1 fromLeft.2 (vFreeInt P Q δ (i + 1) (j + 1)),
       propEdge fromBot.2 fromBot.1 (hFreeInt P Q δ (i + 1) (j + 1))) := by
  rw [cellReach]

/-- Exact Alt–Godau decision predicate for whether `(P.paramLen, Q.paramLen)` is `δ`-reachable. -/
def altGodauReachable {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) : Prop :=
  if P.numVertices = 1 then
    ∀ j : Fin Q.numVertices, dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex j) ≤ δ
  else if Q.numVertices = 1 then
    ∀ i : Fin P.numVertices, dist (P.vertex i) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤ δ
  else
    let entry := cellReach P Q δ (P.numEdges - 1) (Q.numEdges - 1)
    (entry.1.isSome ∨ entry.2.isSome) ∧
      dist (P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩)
        (Q.vertex ⟨Q.numVertices - 1, Nat.sub_lt Q.numVertices_pos Nat.zero_lt_one⟩) ≤ δ

/-- Characterization of `altGodauReachable` when `P` has a single vertex. -/
theorem altGodauReachable_iff_of_one_left {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (hP : P.numVertices = 1) :
    altGodauReachable P Q δ ↔
      ∀ j : Fin Q.numVertices, dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex j) ≤ δ := by
  unfold altGodauReachable
  rw [ite_eq_left hP]

/-- Characterization of `altGodauReachable` when `Q` has a single vertex and `P` has at least
two vertices. -/
theorem altGodauReachable_iff_of_one_right {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (hP : P.numVertices ≠ 1) (hQ : Q.numVertices = 1) :
    altGodauReachable P Q δ ↔
      ∀ i : Fin P.numVertices, dist (P.vertex i) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤ δ := by
  unfold altGodauReachable
  rw [ite_eq_right hP, ite_eq_left hQ]

/-- Characterization of `altGodauReachable` when both curves have at least 2 vertices. -/
theorem altGodauReachable_iff_of_two_le {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (hP : 2 ≤ P.numVertices) (hQ : 2 ≤ Q.numVertices) :
    altGodauReachable P Q δ ↔
      ((cellReach P Q δ (P.numEdges - 1) (Q.numEdges - 1)).1.isSome ∨
       (cellReach P Q δ (P.numEdges - 1) (Q.numEdges - 1)).2.isSome) ∧
      dist (P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩)
        (Q.vertex ⟨Q.numVertices - 1, Nat.sub_lt Q.numVertices_pos Nat.zero_lt_one⟩) ≤ δ := by
  unfold altGodauReachable
  have hP1 : P.numVertices ≠ 1 := by omega
  have hQ1 : Q.numVertices ≠ 1 := by omega
  simp [hP1, hQ1]

/-! ### Soundness of Alt–Godau Cell Propagation -/

/-- Soundness of single-cell edge propagation `propEdge`. -/
theorem propEdge_sound {sameEntry perpEntry : Option ℝ} {freeInt : Option (ℝ × ℝ)}
    {r : ℝ} (hvalid : ∀ lo hi, freeInt = some (lo, hi) → lo ≤ hi)
    (h : propEdge sameEntry perpEntry freeInt = some r) :
    ∃ lo hi : ℝ, freeInt = some (lo, hi) ∧ lo ≤ r ∧ r ≤ hi ∧
      ((∃ p : ℝ, perpEntry = some p) ∨ ∃ r₀ : ℝ, sameEntry = some r₀ ∧ r₀ ≤ r) := by
  classical
  rw [propEdge_eq] at h
  cases hfree : freeInt with
  | none => rw [hfree] at h; simp at h
  | some lh =>
    obtain ⟨lo, hi⟩ := lh
    rw [hfree] at h
    have hlohi := hvalid lo hi hfree
    cases hperp : perpEntry with
    | some p =>
      rw [hperp] at h
      injection h with hr
      subst hr
      exact ⟨lo, hi, rfl, le_rfl, hlohi, Or.inl ⟨p, rfl⟩⟩
    | none =>
      rw [hperp] at h
      cases hsame : sameEntry with
      | none => rw [hsame] at h; simp at h
      | some r₀ =>
        rw [hsame] at h
        dsimp only at h
        split_ifs at h with hle
        injection h with hr
        subst hr
        exact ⟨lo, hi, rfl, le_max_left _ _, max_le hlohi hle, Or.inr ⟨r₀, rfl, le_max_right _ _⟩⟩

/-- Completeness of single-cell edge propagation `propEdge`. -/
theorem propEdge_complete {sameEntry perpEntry : Option ℝ} {freeInt : Option (ℝ × ℝ)}
    {lo hi t : ℝ} (hfree : freeInt = some (lo, hi)) (hlo : lo ≤ t) (hhi : t ≤ hi)
    (hsrc : (∃ p : ℝ, perpEntry = some p) ∨ ∃ r₀ : ℝ, sameEntry = some r₀ ∧ r₀ ≤ t) :
    ∃ r : ℝ, propEdge sameEntry perpEntry freeInt = some r ∧ r ≤ t := by
  classical
  rw [propEdge_eq, hfree]
  cases hperp : perpEntry with
  | some p =>
    exact ⟨lo, rfl, hlo⟩
  | none =>
    rcases hsrc with ⟨p, hp⟩ | ⟨r₀, hr₀, hr₀t⟩
    · rw [hperp] at hp; simp at hp
    · rw [hr₀]
      dsimp only
      rw [ite_eq_left (le_trans hr₀t hhi)]
      exact ⟨max lo r₀, rfl, max_le hlo hr₀t⟩

/-- Soundness of `cellReach`: any `some r` entry in `cellReach P Q δ i j` represents a genuine
`δ`-reachable point on the left or bottom boundary edge of cell `(i, j)`. -/
theorem cellReach_sound {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ s i j : ℕ, i + j = s → i < P.numEdges → j < Q.numEdges →
      (∀ r : ℝ, (cellReach P Q δ i j).1 = some r →
        r ∈ Set.Icc (0 : ℝ) 1 ∧ IsReachable P Q δ (i : ℝ) ((j : ℝ) + r)) ∧
      (∀ r : ℝ, (cellReach P Q δ i j).2 = some r →
        r ∈ Set.Icc (0 : ℝ) 1 ∧ IsReachable P Q δ ((i : ℝ) + r) (j : ℝ)) := by
  intro s
  induction s with
  | zero =>
    intro i j hs hi hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    classical
    have h00 : cellReach P Q δ 0 0 =
        if dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤ δ
          then (some 0, some 0) else (none, none) := cellReach_zero_zero P Q δ
    have hreach00 :
        dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤ δ →
          IsReachable P Q δ 0 0 := by
      intro hd
      rw [isReachable_iff]
      refine ⟨Reparam.linear le_rfl, Reparam.linear le_rfl, fun t ht => ?_⟩
      have hf0 : (Reparam.linear le_rfl).toFun t = 0 := by
        have hm := (Reparam.linear le_rfl).maps_to ht
        linarith [hm.1, hm.2]
      rw [hf0, mem_freeSpace_iff, isFreePoint_iff]
      exact ⟨⟨le_rfl, P.paramLen_nonneg⟩, ⟨le_rfl, Q.paramLen_nonneg⟩, by simpa using hd⟩
    constructor
    · intro r hr
      rw [h00] at hr
      split_ifs at hr with hd
      injection hr with hr0
      subst hr0
      exact ⟨⟨le_rfl, by norm_num⟩, by simpa using hreach00 hd⟩
    · intro r hr
      rw [h00] at hr
      split_ifs at hr with hd
      injection hr with hr0
      subst hr0
      exact ⟨⟨le_rfl, by norm_num⟩, by simpa using hreach00 hd⟩
  | succ s ih =>
    intro i j hs hi hj
    have hstep_v : ∀ i' : ℕ, i' + 1 = i →
        ∀ r : ℝ, propEdge (cellReach P Q δ i' j).1 (cellReach P Q δ i' j).2
            (vFreeInt P Q δ (i' + 1) j) = some r →
          r ∈ Set.Icc (0 : ℝ) 1 ∧ IsReachable P Q δ ((i' + 1 : ℕ) : ℝ) ((j : ℝ) + r) := by
      intro i' hi' r hr
      have hi'_lt : i' < P.numEdges := by omega
      have hprev := ih i' j (by omega) hi'_lt hj
      have hi1_v : i' + 1 < P.numVertices := by
        have := hi; rw [PolygonalCurve.numEdges_eq] at this; omega
      have hfree_eq := vFreeInt_eq P Q δ hi1_v hj
      have hvalid : ∀ lo hi_, vFreeInt P Q δ (i' + 1) j = some (lo, hi_) → lo ≤ hi_ := by
        intro lo hi_ heq
        rw [hfree_eq] at heq
        exact (segmentBallInterval_some_spec hδ heq).2.1
      obtain ⟨lo, hi_, hfeq, hlo, hhi, hsrc⟩ := propEdge_sound hvalid hr
      rw [hfree_eq] at hfeq
      have hspec := segmentBallInterval_some_spec hδ hfeq
      have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hspec.1 hlo, le_trans hhi hspec.2.2.1⟩
      have hdist_r : dist (P.eval ((i' + 1 : ℕ) : ℝ)) (Q.eval ((j : ℝ) + r)) ≤ δ := by
        have hmem := (hspec.2.2.2 r).mp ⟨hlo, hhi⟩
        rw [P.eval_natCast ⟨i' + 1, hi1_v⟩,
          Q.eval_of_mem_edge ⟨j, hj⟩ ⟨by linarith [hr01.1], by linarith [hr01.2]⟩]
        have hsub : (j : ℝ) + r - (j : ℝ) = r := by ring
        rw [hsub, dist_comm]
        exact hmem.2
      have hx2_le : ((i' + 1 : ℕ) : ℝ) ≤ P.paramLen := by
        rw [PolygonalCurve.paramLen_eq]; exact_mod_cast (by omega : i' + 1 ≤ P.numEdges)
      have hy2_le : (j : ℝ) + r ≤ Q.paramLen := by
        rw [PolygonalCurve.paramLen_eq]
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (Q.numEdges : ℝ) := by
          exact_mod_cast (by omega : j + 1 ≤ Q.numEdges)
        push_cast at hj1
        linarith [hr01.2]
      refine ⟨hr01, ?_⟩
      rcases hsrc with ⟨p, hp⟩ | ⟨r₀, hr₀, hr₀_le⟩
      · obtain ⟨hp01, hreach_p⟩ := hprev.2 p hp
        refine hreach_p.extend_cell (by linarith [Nat.cast_nonneg (α := ℝ) i', hp01.1])
          (Nat.cast_nonneg j) (by push_cast; linarith [hp01.2]) (by linarith [hr01.1])
          hx2_le hy2_le
          (Or.inr ⟨⟨i', hi'_lt⟩, ⟨by linarith [hp01.1], by linarith [hp01.2]⟩,
            ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)
          (Or.inr ⟨⟨j, hj⟩, ⟨le_rfl, by linarith⟩,
            ⟨by linarith [hr01.1], by linarith [hr01.2]⟩⟩)
          hdist_r
      · obtain ⟨hr₀01, hreach_r₀⟩ := hprev.1 r₀ hr₀
        refine hreach_r₀.extend_cell (Nat.cast_nonneg i')
          (by linarith [Nat.cast_nonneg (α := ℝ) j, hr₀01.1])
          (by push_cast; linarith) (by linarith)
          hx2_le hy2_le
          (Or.inr ⟨⟨i', hi'_lt⟩, ⟨le_rfl, by linarith⟩,
            ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)
          (Or.inr ⟨⟨j, hj⟩, ⟨by linarith [hr₀01.1], by linarith [hr₀01.2]⟩,
            ⟨by linarith [hr01.1], by linarith [hr01.2]⟩⟩)
          hdist_r
    have hstep_h : ∀ j' : ℕ, j' + 1 = j →
        ∀ r : ℝ, propEdge (cellReach P Q δ i j').2 (cellReach P Q δ i j').1
            (hFreeInt P Q δ i (j' + 1)) = some r →
          r ∈ Set.Icc (0 : ℝ) 1 ∧ IsReachable P Q δ ((i : ℝ) + r) ((j' + 1 : ℕ) : ℝ) := by
      intro j' hj' r hr
      have hj'_lt : j' < Q.numEdges := by omega
      have hprev := ih i j' (by omega) hi hj'_lt
      have hj1_v : j' + 1 < Q.numVertices := by
        have := hj; rw [PolygonalCurve.numEdges_eq] at this; omega
      have hfree_eq := hFreeInt_eq P Q δ hi hj1_v
      have hvalid : ∀ lo hi_, hFreeInt P Q δ i (j' + 1) = some (lo, hi_) → lo ≤ hi_ := by
        intro lo hi_ heq
        rw [hfree_eq] at heq
        exact (segmentBallInterval_some_spec hδ heq).2.1
      obtain ⟨lo, hi_, hfeq, hlo, hhi, hsrc⟩ := propEdge_sound hvalid hr
      rw [hfree_eq] at hfeq
      have hspec := segmentBallInterval_some_spec hδ hfeq
      have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hspec.1 hlo, le_trans hhi hspec.2.2.1⟩
      have hdist_r : dist (P.eval ((i : ℝ) + r)) (Q.eval ((j' + 1 : ℕ) : ℝ)) ≤ δ := by
        have hmem := (hspec.2.2.2 r).mp ⟨hlo, hhi⟩
        rw [Q.eval_natCast ⟨j' + 1, hj1_v⟩,
          P.eval_of_mem_edge ⟨i, hi⟩ ⟨by linarith [hr01.1], by linarith [hr01.2]⟩]
        have hsub : (i : ℝ) + r - (i : ℝ) = r := by ring
        rw [hsub]
        exact hmem.2
      have hx2_le : (i : ℝ) + r ≤ P.paramLen := by
        rw [PolygonalCurve.paramLen_eq]
        have hi1 : ((i + 1 : ℕ) : ℝ) ≤ (P.numEdges : ℝ) := by
          exact_mod_cast (by omega : i + 1 ≤ P.numEdges)
        push_cast at hi1
        linarith [hr01.2]
      have hy2_le : ((j' + 1 : ℕ) : ℝ) ≤ Q.paramLen := by
        rw [PolygonalCurve.paramLen_eq]; exact_mod_cast (by omega : j' + 1 ≤ Q.numEdges)
      refine ⟨hr01, ?_⟩
      rcases hsrc with ⟨p, hp⟩ | ⟨r₀, hr₀, hr₀_le⟩
      · obtain ⟨hp01, hreach_p⟩ := hprev.1 p hp
        refine hreach_p.extend_cell (Nat.cast_nonneg i)
          (by linarith [Nat.cast_nonneg (α := ℝ) j', hp01.1])
          (by linarith [hr01.1]) (by push_cast; linarith [hp01.2])
          hx2_le hy2_le
          (Or.inr ⟨⟨i, hi⟩, ⟨le_rfl, by linarith⟩,
            ⟨by linarith [hr01.1], by linarith [hr01.2]⟩⟩)
          (Or.inr ⟨⟨j', hj'_lt⟩, ⟨by linarith [hp01.1], by linarith [hp01.2]⟩,
            ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)
          hdist_r
      · obtain ⟨hr₀01, hreach_r₀⟩ := hprev.2 r₀ hr₀
        refine hreach_r₀.extend_cell (by linarith [Nat.cast_nonneg (α := ℝ) i, hr₀01.1])
          (Nat.cast_nonneg j') (by linarith) (by push_cast; linarith)
          hx2_le hy2_le
          (Or.inr ⟨⟨i, hi⟩, ⟨by linarith [hr₀01.1], by linarith [hr₀01.2]⟩,
            ⟨by linarith [hr01.1], by linarith [hr01.2]⟩⟩)
          (Or.inr ⟨⟨j', hj'_lt⟩, ⟨le_rfl, by linarith⟩,
            ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)
          hdist_r
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [cellReach_zero_succ]
        dsimp only
        have hh := hstep_h j' rfl
        refine ⟨fun r hr => ?_, hh⟩
        classical
        split_ifs at hr with hzero
        injection hr with hr0
        subst hr0
        have h0 := hh 0 hzero
        exact ⟨⟨le_rfl, by norm_num⟩, by simpa using h0.2⟩
    | succ i' =>
      cases j with
      | zero =>
        rw [cellReach_succ_zero]
        dsimp only
        have hv := hstep_v i' rfl
        refine ⟨hv, fun r hr => ?_⟩
        classical
        split_ifs at hr with hzero
        injection hr with hr0
        subst hr0
        have h0 := hv 0 hzero
        exact ⟨⟨le_rfl, by norm_num⟩, by simpa using h0.2⟩
      | succ j' =>
        rw [cellReach_succ_succ]
        exact ⟨hstep_v i' rfl, hstep_h j' rfl⟩

/-- Any reachable cell `(i, j)` in `cellReach P Q δ` belongs to `freeCells P Q δ`. -/
theorem cellReach_isSome_mem_freeCells {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ)
    (i : Fin P.numEdges) (j : Fin Q.numEdges)
    (h : (cellReach P Q δ i.1 j.1).1.isSome ∨ (cellReach P Q δ i.1 j.1).2.isSome) :
    (i, j) ∈ freeCells P Q δ := by
  rw [mem_freeCells, cellIntersectsFreeSpace_iff_edges]
  have hs := cellReach_sound P Q hδ (i.1 + j.1) i.1 j.1 rfl i.2 j.2
  rcases h with hv | hh
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨hr01, hreach⟩ := hs.1 r hr
    rw [isReachable_iff] at hreach
    obtain ⟨f, g, hfg⟩ := hreach
    have h1 := hfg 1 ⟨by norm_num, le_rfl⟩
    rw [mem_freeSpace_iff, isFreePoint_iff, f.apply_one (Nat.cast_nonneg i.1),
      g.apply_one (by linarith [Nat.cast_nonneg (α := ℝ) j.1, hr01.1])] at h1
    refine ⟨0, ⟨le_rfl, by norm_num⟩, r, hr01, ?_⟩
    have hPe := P.eval_of_mem_edge i (t := (i.1 : ℝ)) ⟨le_rfl, by linarith⟩
    have hQe := Q.eval_of_mem_edge j (t := (j.1 : ℝ) + r)
      ⟨by linarith [hr01.1], by linarith [hr01.2]⟩
    have hsub1 : (i.1 : ℝ) - (i.1 : ℝ) = 0 := sub_self _
    have hsub2 : (j.1 : ℝ) + r - (j.1 : ℝ) = r := by ring
    rw [hsub1] at hPe; rw [hsub2] at hQe
    rw [← hPe, ← hQe]
    exact h1.2.2
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hh
    obtain ⟨hr01, hreach⟩ := hs.2 r hr
    rw [isReachable_iff] at hreach
    obtain ⟨f, g, hfg⟩ := hreach
    have h1 := hfg 1 ⟨by norm_num, le_rfl⟩
    rw [mem_freeSpace_iff, isFreePoint_iff,
      f.apply_one (by linarith [Nat.cast_nonneg (α := ℝ) i.1, hr01.1]),
      g.apply_one (Nat.cast_nonneg j.1)] at h1
    refine ⟨r, hr01, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
    have hPe := P.eval_of_mem_edge i (t := (i.1 : ℝ) + r)
      ⟨by linarith [hr01.1], by linarith [hr01.2]⟩
    have hQe := Q.eval_of_mem_edge j (t := (j.1 : ℝ)) ⟨le_rfl, by linarith⟩
    have hsub1 : (i.1 : ℝ) + r - (i.1 : ℝ) = r := by ring
    have hsub2 : (j.1 : ℝ) - (j.1 : ℝ) = 0 := sub_self _
    rw [hsub1] at hPe; rw [hsub2] at hQe
    rw [← hPe, ← hQe]
    exact h1.2.2

/-- Soundness of `altGodauReachable`: if `altGodauReachable P Q δ` holds (`0 ≤ δ`), then
`(P.paramLen, Q.paramLen)` is `δ`-reachable in `freeSpace P Q δ`. -/
theorem altGodauReachable_sound {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : altGodauReachable P Q δ) :
    IsReachable P Q δ P.paramLen Q.paramLen := by
  by_cases hP1 : P.numVertices = 1
  · unfold altGodauReachable at h
    rw [ite_eq_left hP1] at h
    have hle : frechetDist P Q ≤ δ :=
      (frechetDist_le_iff_of_numVertices_one_left P Q hP1).mpr h
    -- Construct the linear matching directly (exact attainment for 1-vertex curve)
    rw [isReachable_iff]
    refine ⟨Reparam.linear P.paramLen_nonneg, Reparam.linear Q.paramLen_nonneg, fun t ht => ?_⟩
    rw [mem_freeSpace_iff, isFreePoint_iff]
    refine ⟨(Reparam.linear P.paramLen_nonneg).maps_to ht,
      (Reparam.linear Q.paramLen_nonneg).maps_to ht, ?_⟩
    have hPlen : P.paramLen = 0 := by
      rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq, hP1]; norm_num
    have hf0 : (Reparam.linear P.paramLen_nonneg).toFun t = 0 := by
      have hm := (Reparam.linear P.paramLen_nonneg).maps_to ht
      linarith [hm.1, hm.2, hPlen]
    rw [hf0, PolygonalCurve.eval_zero]
    set y := (Reparam.linear Q.paramLen_nonneg).toFun t
    have hy : y ∈ Set.Icc 0 Q.paramLen := (Reparam.linear Q.paramLen_nonneg).maps_to ht
    by_cases hQ1 : Q.numEdges = 0
    · have hy0 : y = 0 := by
        rw [PolygonalCurve.paramLen_eq, hQ1, Nat.cast_zero] at hy
        exact le_antisymm hy.2 hy.1
      rw [hy0, PolygonalCurve.eval_zero]
      exact h ⟨0, Q.numVertices_pos⟩
    · have hQpos : 0 < Q.numEdges := Nat.pos_of_ne_zero hQ1
      have hEdge : ∃ j : Fin Q.numEdges, y ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1) := by
        by_cases htop : y = Q.paramLen
        · refine ⟨⟨Q.numEdges - 1, Nat.sub_lt hQpos Nat.zero_lt_one⟩, ?_⟩
          rw [htop, PolygonalCurve.paramLen_eq]
          have hcast : ((Q.numEdges - 1 : ℕ) : ℝ) + 1 = (Q.numEdges : ℝ) := by
            have : Q.numEdges - 1 + 1 = Q.numEdges := Nat.sub_add_cancel hQpos
            exact_mod_cast this
          exact ⟨by linarith, by linarith⟩
        · have hlt : y < (Q.numEdges : ℝ) := by
            rw [PolygonalCurve.paramLen_eq] at hy htop
            exact lt_of_le_of_ne hy.2 htop
          exact ⟨⟨Nat.floor y, (Nat.floor_lt hy.1).mpr hlt⟩,
            Nat.floor_le hy.1, (Nat.lt_floor_add_one y).le⟩
      obtain ⟨j, hjIcc⟩ := hEdge
      rw [Q.eval_of_mem_edge j hjIcc]
      have h01 : y - (j.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hjIcc.1], by linarith [hjIcc.2]⟩
      have hcomb : (1 - (y - (j.1 : ℝ))) * 0 + (y - (j.1 : ℝ)) * 1 = y - (j.1 : ℝ) := by ring
      rw [dist_comm, ← hcomb]
      refine (Q.edge j).dist_eval_convex_le (P.vertex ⟨0, P.numVertices_pos⟩) h01.1 h01.2 ?_ ?_
      · rw [Segment.eval_zero, Q.edge_start j, dist_comm]; exact h _
      · rw [Segment.eval_one, Q.edge_finish j, dist_comm]; exact h _
  · by_cases hQ1 : Q.numVertices = 1
    · unfold altGodauReachable at h
      rw [ite_eq_right hP1, ite_eq_left hQ1] at h
      rw [isReachable_iff]
      refine ⟨Reparam.linear P.paramLen_nonneg, Reparam.linear Q.paramLen_nonneg, fun t ht => ?_⟩
      rw [mem_freeSpace_iff, isFreePoint_iff]
      refine ⟨(Reparam.linear P.paramLen_nonneg).maps_to ht,
        (Reparam.linear Q.paramLen_nonneg).maps_to ht, ?_⟩
      have hQlen : Q.paramLen = 0 := by
        rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq, hQ1]; norm_num
      have hg0 : (Reparam.linear Q.paramLen_nonneg).toFun t = 0 := by
        have hm := (Reparam.linear Q.paramLen_nonneg).maps_to ht
        linarith [hm.1, hm.2, hQlen]
      rw [hg0, PolygonalCurve.eval_zero]
      set x := (Reparam.linear P.paramLen_nonneg).toFun t
      have hx : x ∈ Set.Icc 0 P.paramLen := (Reparam.linear P.paramLen_nonneg).maps_to ht
      have hPpos : 0 < P.numEdges := by
        rw [PolygonalCurve.numEdges_eq]; have := P.numVertices_pos; omega
      have hEdge : ∃ i : Fin P.numEdges, x ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1) := by
        by_cases htop : x = P.paramLen
        · refine ⟨⟨P.numEdges - 1, Nat.sub_lt hPpos Nat.zero_lt_one⟩, ?_⟩
          rw [htop, PolygonalCurve.paramLen_eq]
          have hcast : ((P.numEdges - 1 : ℕ) : ℝ) + 1 = (P.numEdges : ℝ) := by
            have : P.numEdges - 1 + 1 = P.numEdges := Nat.sub_add_cancel hPpos
            exact_mod_cast this
          exact ⟨by linarith, by linarith⟩
        · have hlt : x < (P.numEdges : ℝ) := by
            rw [PolygonalCurve.paramLen_eq] at hx htop
            exact lt_of_le_of_ne hx.2 htop
          exact ⟨⟨Nat.floor x, (Nat.floor_lt hx.1).mpr hlt⟩,
            Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩
      obtain ⟨i, hiIcc⟩ := hEdge
      rw [P.eval_of_mem_edge i hiIcc]
      have h01 : x - (i.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hiIcc.1], by linarith [hiIcc.2]⟩
      have hcomb : (1 - (x - (i.1 : ℝ))) * 0 + (x - (i.1 : ℝ)) * 1 = x - (i.1 : ℝ) := by ring
      rw [← hcomb]
      refine (P.edge i).dist_eval_convex_le (Q.vertex ⟨0, Q.numVertices_pos⟩) h01.1 h01.2 ?_ ?_
      · rw [Segment.eval_zero, P.edge_start i]; exact h _
      · rw [Segment.eval_one, P.edge_finish i]; exact h _
    · have hP2 : 2 ≤ P.numVertices := by have := P.numVertices_pos; omega
      have hQ2 : 2 ≤ Q.numVertices := by have := Q.numVertices_pos; omega
      rw [altGodauReachable_iff_of_two_le P Q δ hP2 hQ2] at h
      have hPpos : 0 < P.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
      have hQpos : 0 < Q.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
      have hi_lt : P.numEdges - 1 < P.numEdges := Nat.sub_lt hPpos Nat.zero_lt_one
      have hj_lt : Q.numEdges - 1 < Q.numEdges := Nat.sub_lt hQpos Nat.zero_lt_one
      have hPlast : ((P.numEdges - 1 : ℕ) : ℝ) + 1 = P.paramLen := by
        rw [PolygonalCurve.paramLen_eq]
        have : P.numEdges - 1 + 1 = P.numEdges := Nat.sub_add_cancel hPpos
        exact_mod_cast this
      have hQlast : ((Q.numEdges - 1 : ℕ) : ℝ) + 1 = Q.paramLen := by
        rw [PolygonalCurve.paramLen_eq]
        have : Q.numEdges - 1 + 1 = Q.numEdges := Nat.sub_add_cancel hQpos
        exact_mod_cast this
      have hdist_end : dist (P.eval P.paramLen) (Q.eval Q.paramLen) ≤ δ := by
        simpa [PolygonalCurve.eval_paramLen] using h.2
      have hs := cellReach_sound P Q hδ ((P.numEdges - 1) + (Q.numEdges - 1))
        (P.numEdges - 1) (Q.numEdges - 1) rfl hi_lt hj_lt
      rcases h.1 with hv | hh
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hv
        obtain ⟨hr01, hreach⟩ := hs.1 r hr
        refine hreach.extend_cell (Nat.cast_nonneg _)
          (by linarith [Nat.cast_nonneg (α := ℝ) (Q.numEdges - 1), hr01.1])
          (by linarith) (by linarith [hr01.2]) le_rfl le_rfl
          (Or.inr ⟨⟨P.numEdges - 1, hi_lt⟩, ⟨le_rfl, by linarith⟩,
            ⟨by linarith, by linarith⟩⟩)
          (Or.inr ⟨⟨Q.numEdges - 1, hj_lt⟩, ⟨by linarith [hr01.1], by linarith [hr01.2]⟩,
            ⟨by linarith, by linarith⟩⟩)
          hdist_end
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hh
        obtain ⟨hr01, hreach⟩ := hs.2 r hr
        refine hreach.extend_cell
          (by linarith [Nat.cast_nonneg (α := ℝ) (P.numEdges - 1), hr01.1])
          (Nat.cast_nonneg _) (by linarith [hr01.2]) (by linarith) le_rfl le_rfl
          (Or.inr ⟨⟨P.numEdges - 1, hi_lt⟩, ⟨by linarith [hr01.1], by linarith [hr01.2]⟩,
            ⟨by linarith, by linarith⟩⟩)
          (Or.inr ⟨⟨Q.numEdges - 1, hj_lt⟩, ⟨le_rfl, by linarith⟩,
            ⟨by linarith, by linarith⟩⟩)
          hdist_end

/-! ### Completeness of Alt–Godau Cell Propagation -/

/-- Entry-point extraction: any continuous monotone path from `(0, 0)` to `(x, y)` with
`a ≤ x` and `b ≤ y` (`0 ≤ a, 0 ≤ b`) first enters `[a, x] × [b, y]` along the left boundary
`{a} × [b, y]` or bottom boundary `[a, x] × {b}`. -/
private theorem exists_box_entry {x y a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hax : a ≤ x) (hby : b ≤ y) (f : Reparam x) (g : Reparam y) :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1,
      (f.toFun τ = a ∧ g.toFun τ ∈ Set.Icc b y) ∨
      (g.toFun τ = b ∧ f.toFun τ ∈ Set.Icc a x) := by
  have hx : 0 ≤ x := le_trans ha0 hax
  have hy : 0 ≤ y := le_trans hb0 hby
  let T : Set ℝ := {u ∈ Set.Icc (0 : ℝ) 1 | a ≤ f.toFun u ∧ b ≤ g.toFun u}
  have hT_comp : IsCompact T := by
    have hf_sub : Continuous (fun u : Set.Icc (0 : ℝ) 1 => f.toFun u.1) :=
      continuousOn_iff_continuous_domRestrict.mp (f.continuousOn hx)
    have hg_sub : Continuous (fun u : Set.Icc (0 : ℝ) 1 => g.toFun u.1) :=
      continuousOn_iff_continuous_domRestrict.mp (g.continuousOn hy)
    have hcl : IsClosed {u : Set.Icc (0 : ℝ) 1 | a ≤ f.toFun u.1 ∧ b ≤ g.toFun u.1} :=
      (isClosed_le continuous_const hf_sub).inter (isClosed_le continuous_const hg_sub)
    have hsub_comp : IsCompact {u : Set.Icc (0 : ℝ) 1 | a ≤ f.toFun u.1 ∧ b ≤ g.toFun u.1} :=
      IsCompact.of_isClosed_subset (isCompact_iff_isCompact_univ.mp isCompact_Icc)
        hcl (Set.subset_univ _)
    have himg : Subtype.val '' {u : Set.Icc (0 : ℝ) 1 | a ≤ f.toFun u.1 ∧ b ≤ g.toFun u.1} = T := by
      ext u
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_prop, and_assoc, T]
      exact ⟨fun ⟨_, ha', h1, h2, hEq⟩ => hEq ▸ ⟨ha', h1, h2⟩,
        fun ⟨hu, h1, h2⟩ => ⟨u, hu, h1, h2, rfl⟩⟩
    exact himg ▸ hsub_comp.image continuous_subtype_val
  have hT_ne : T.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by rw [f.apply_one hx]; exact hax,
    by rw [g.apply_one hy]; exact hby⟩
  set τ := sInf T
  have hτ_mem : τ ∈ T := hT_comp.sInf_mem hT_ne
  refine ⟨τ, hτ_mem.1, ?_⟩
  by_cases hfa : f.toFun τ = a
  · exact Or.inl ⟨hfa, hτ_mem.2.2, (g.maps_to hτ_mem.1).2⟩
  · by_cases hgb : g.toFun τ = b
    · exact Or.inr ⟨hgb, hτ_mem.2.1, (f.maps_to hτ_mem.1).2⟩
    · exfalso
      have hfa_gt : a < f.toFun τ := lt_of_le_of_ne hτ_mem.2.1 (Ne.symm hfa)
      have hgb_gt : b < g.toFun τ := lt_of_le_of_ne hτ_mem.2.2 (Ne.symm hgb)
      have hτ_pos : 0 < τ := by
        by_contra h0
        have hτ0 : τ = 0 := le_antisymm (not_lt.mp h0) hτ_mem.1.1
        rw [hτ0, f.apply_zero hx] at hfa_gt
        linarith
      have hfc := Metric.continuousOn_iff.mp (f.continuousOn hx) τ hτ_mem.1
        (f.toFun τ - a) (sub_pos.mpr hfa_gt)
      have hgc := Metric.continuousOn_iff.mp (g.continuousOn hy) τ hτ_mem.1
        (g.toFun τ - b) (sub_pos.mpr hgb_gt)
      obtain ⟨δ₁, hδ₁, hfδ⟩ := hfc
      obtain ⟨δ₂, hδ₂, hgδ⟩ := hgc
      set δ := min (min δ₁ δ₂) τ
      have hδpos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hτ_pos
      set u' := τ - δ / 2
      have hu'_lt : u' < τ := by dsimp [u']; linarith
      have hu'_mem : u' ∈ Set.Icc (0 : ℝ) 1 := by
        have hδτ : δ ≤ τ := min_le_right _ _
        exact ⟨by dsimp [u']; linarith, le_trans hu'_lt.le hτ_mem.1.2⟩
      have hdist1 : dist u' τ < δ₁ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu'_lt)]
        have : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
        dsimp [u']; linarith
      have hdist2 : dist u' τ < δ₂ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu'_lt)]
        have : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
        dsimp [u']; linarith
      have hf' := hfδ u' hu'_mem hdist1
      have hg' := hgδ u' hu'_mem hdist2
      rw [Real.dist_eq, abs_lt] at hf' hg'
      have hu'_in : u' ∈ T := ⟨hu'_mem, by linarith [hf'.1], by linarith [hg'.1]⟩
      exact not_le_of_gt hu'_lt (csInf_le hT_comp.bddBelow hu'_in)

/-- Completeness of `cellReach`: any `δ`-reachable point on the left or bottom edge of cell
`(i, j)` is captured by `cellReach P Q δ i j`. -/
theorem cellReach_complete {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ s i j : ℕ, i + j = s → i < P.numEdges → j < Q.numEdges →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsReachable P Q δ (i : ℝ) ((j : ℝ) + t) →
        ∃ r : ℝ, (cellReach P Q δ i j).1 = some r ∧ r ≤ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsReachable P Q δ ((i : ℝ) + t) (j : ℝ) →
        ∃ r : ℝ, (cellReach P Q δ i j).2 = some r ∧ r ≤ t) := by
  intro s
  induction s with
  | zero =>
    intro i j hs hi hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    classical
    have hstart : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → IsReachable P Q δ x y →
        dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤ δ := by
      intro x y hx hy hr
      rw [isReachable_iff] at hr
      obtain ⟨f, g, hfg⟩ := hr
      have h0 := hfg 0 ⟨le_rfl, by norm_num⟩
      rw [mem_freeSpace_iff, isFreePoint_iff, f.apply_zero hx, g.apply_zero hy,
        PolygonalCurve.eval_zero, PolygonalCurve.eval_zero] at h0
      exact h0.2.2
    constructor
    · intro t ht hr
      have hd := hstart (Nat.cast_nonneg 0) (by simp [ht.1]) hr
      rw [cellReach_zero_zero, ite_eq_left hd]
      exact ⟨0, rfl, ht.1⟩
    · intro t ht hr
      have hd := hstart (by simp [ht.1]) (Nat.cast_nonneg 0) hr
      rw [cellReach_zero_zero, ite_eq_left hd]
      exact ⟨0, rfl, ht.1⟩
  | succ s ih =>
    intro i j hs hi hj
    have hstep_v : ∀ i' : ℕ, i' + 1 = i →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, IsReachable P Q δ ((i' + 1 : ℕ) : ℝ) ((j : ℝ) + t) →
          ∃ r : ℝ, propEdge (cellReach P Q δ i' j).1 (cellReach P Q δ i' j).2
              (vFreeInt P Q δ (i' + 1) j) = some r ∧ r ≤ t := by
      intro i' hi' t ht hreach
      have hi'_lt : i' < P.numEdges := by omega
      have hprev := ih i' j (by omega) hi'_lt hj
      rw [isReachable_iff] at hreach
      obtain ⟨f, g, hfg⟩ := hreach
      have hx_nn : (0 : ℝ) ≤ ((i' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hy_nn : (0 : ℝ) ≤ (j : ℝ) + t := by linarith [Nat.cast_nonneg (α := ℝ) j, ht.1]
      have hdist_end : dist (P.eval ((i' + 1 : ℕ) : ℝ)) (Q.eval ((j : ℝ) + t)) ≤ δ := by
        have h1 := hfg 1 ⟨by norm_num, le_rfl⟩
        rw [mem_freeSpace_iff, isFreePoint_iff, f.apply_one hx_nn, g.apply_one hy_nn] at h1
        exact h1.2.2
      have hi1_v : i' + 1 < P.numVertices := by
        have := hi; rw [PolygonalCurve.numEdges_eq] at this; omega
      have hdist_seg : dist ((Q.edge ⟨j, hj⟩).eval t) (P.vertex ⟨i' + 1, hi1_v⟩) ≤ δ := by
        rw [dist_comm, ← P.eval_natCast ⟨i' + 1, hi1_v⟩]
        have hEv := Q.eval_of_mem_edge ⟨j, hj⟩ (t := (j : ℝ) + t)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hsub : (j : ℝ) + t - (j : ℝ) = t := by ring
        rw [hsub] at hEv
        rwa [← hEv]
      obtain ⟨lo, hi_, hseg, _, hlo_t, ht_hi, _⟩ := segmentBallInterval_of_dist_le hδ ht hdist_seg
      have hfree : vFreeInt P Q δ (i' + 1) j = some (lo, hi_) := by
        rw [vFreeInt_eq P Q δ hi1_v hj]; exact hseg
      obtain ⟨τ, hτ, hentry⟩ := exists_box_entry (Nat.cast_nonneg i') (Nat.cast_nonneg j)
        (by push_cast; linarith) (by linarith [ht.1]) f g
      have hreach_τ : IsReachable P Q δ (f.toFun τ) (g.toFun τ) :=
        IsReachable.prefix hx_nn hy_nn hfg hτ
      rcases hentry with ⟨hfτ, hgτ⟩ | ⟨hgτ, hfτ⟩
      · have hy01 : g.toFun τ - (j : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [hgτ.1], by linarith [hgτ.2, ht.2]⟩
        have hreach_l : IsReachable P Q δ (i' : ℝ) ((j : ℝ) + (g.toFun τ - (j : ℝ))) := by
          have : (j : ℝ) + (g.toFun τ - (j : ℝ)) = g.toFun τ := by ring
          rw [this, ← hfτ]; exact hreach_τ
        obtain ⟨r₀, hr₀, hr₀_le⟩ := hprev.1 _ hy01 hreach_l
        exact propEdge_complete hfree hlo_t ht_hi (Or.inr ⟨r₀, hr₀, by linarith [hgτ.2]⟩)
      · have hx01 : f.toFun τ - (i' : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          have hcast : ((i' + 1 : ℕ) : ℝ) = (i' : ℝ) + 1 := by push_cast; ring
          exact ⟨by linarith [hfτ.1], by linarith [hfτ.2, hcast]⟩
        have hreach_b : IsReachable P Q δ ((i' : ℝ) + (f.toFun τ - (i' : ℝ))) (j : ℝ) := by
          have : (i' : ℝ) + (f.toFun τ - (i' : ℝ)) = f.toFun τ := by ring
          rw [this, ← hgτ]; exact hreach_τ
        obtain ⟨p, hp, _⟩ := hprev.2 _ hx01 hreach_b
        exact propEdge_complete hfree hlo_t ht_hi (Or.inl ⟨p, hp⟩)
    have hstep_h : ∀ j' : ℕ, j' + 1 = j →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, IsReachable P Q δ ((i : ℝ) + t) ((j' + 1 : ℕ) : ℝ) →
          ∃ r : ℝ, propEdge (cellReach P Q δ i j').2 (cellReach P Q δ i j').1
              (hFreeInt P Q δ i (j' + 1)) = some r ∧ r ≤ t := by
      intro j' hj' t ht hreach
      have hj'_lt : j' < Q.numEdges := by omega
      have hprev := ih i j' (by omega) hi hj'_lt
      rw [isReachable_iff] at hreach
      obtain ⟨f, g, hfg⟩ := hreach
      have hx_nn : (0 : ℝ) ≤ (i : ℝ) + t := by linarith [Nat.cast_nonneg (α := ℝ) i, ht.1]
      have hy_nn : (0 : ℝ) ≤ ((j' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hdist_end : dist (P.eval ((i : ℝ) + t)) (Q.eval ((j' + 1 : ℕ) : ℝ)) ≤ δ := by
        have h1 := hfg 1 ⟨by norm_num, le_rfl⟩
        rw [mem_freeSpace_iff, isFreePoint_iff, f.apply_one hx_nn, g.apply_one hy_nn] at h1
        exact h1.2.2
      have hj1_v : j' + 1 < Q.numVertices := by
        have := hj; rw [PolygonalCurve.numEdges_eq] at this; omega
      have hdist_seg : dist ((P.edge ⟨i, hi⟩).eval t) (Q.vertex ⟨j' + 1, hj1_v⟩) ≤ δ := by
        rw [← Q.eval_natCast ⟨j' + 1, hj1_v⟩]
        have hEv := P.eval_of_mem_edge ⟨i, hi⟩ (t := (i : ℝ) + t)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hsub : (i : ℝ) + t - (i : ℝ) = t := by ring
        rw [hsub] at hEv
        rwa [← hEv]
      obtain ⟨lo, hi_, hseg, _, hlo_t, ht_hi, _⟩ := segmentBallInterval_of_dist_le hδ ht hdist_seg
      have hfree : hFreeInt P Q δ i (j' + 1) = some (lo, hi_) := by
        rw [hFreeInt_eq P Q δ hi hj1_v]; exact hseg
      obtain ⟨τ, hτ, hentry⟩ := exists_box_entry (Nat.cast_nonneg i) (Nat.cast_nonneg j')
        (by linarith [ht.1]) (by push_cast; linarith) f g
      have hreach_τ : IsReachable P Q δ (f.toFun τ) (g.toFun τ) :=
        IsReachable.prefix hx_nn hy_nn hfg hτ
      rcases hentry with ⟨hfτ, hgτ⟩ | ⟨hgτ, hfτ⟩
      · have hy01 : g.toFun τ - (j' : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          have hcast : ((j' + 1 : ℕ) : ℝ) = (j' : ℝ) + 1 := by push_cast; ring
          exact ⟨by linarith [hgτ.1], by linarith [hgτ.2, hcast]⟩
        have hreach_l : IsReachable P Q δ (i : ℝ) ((j' : ℝ) + (g.toFun τ - (j' : ℝ))) := by
          have : (j' : ℝ) + (g.toFun τ - (j' : ℝ)) = g.toFun τ := by ring
          rw [this, ← hfτ]; exact hreach_τ
        obtain ⟨p, hp, _⟩ := hprev.1 _ hy01 hreach_l
        exact propEdge_complete hfree hlo_t ht_hi (Or.inl ⟨p, hp⟩)
      · have hx01 : f.toFun τ - (i : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [hfτ.1], by linarith [hfτ.2, ht.2]⟩
        have hreach_b : IsReachable P Q δ ((i : ℝ) + (f.toFun τ - (i : ℝ))) (j' : ℝ) := by
          have : (i : ℝ) + (f.toFun τ - (i : ℝ)) = f.toFun τ := by ring
          rw [this, ← hgτ]; exact hreach_τ
        obtain ⟨r₀, hr₀, hr₀_le⟩ := hprev.2 _ hx01 hreach_b
        exact propEdge_complete hfree hlo_t ht_hi (Or.inr ⟨r₀, hr₀, by linarith [hfτ.2]⟩)
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [cellReach_zero_succ]
        dsimp only
        have hh := hstep_h j' rfl
        refine ⟨fun t ht hreach => ?_, hh⟩
        -- Any path to `(0, j' + 1 + t)` passes through `(0, j' + 1)`
        rw [isReachable_iff] at hreach
        obtain ⟨f, g, hfg⟩ := hreach
        have hy_nn : (0 : ℝ) ≤ ((j' + 1 : ℕ) : ℝ) + t :=
          by linarith [Nat.cast_nonneg (α := ℝ) (j' + 1), ht.1]
        obtain ⟨τ, hτ, hgτ⟩ := g.surj_on ⟨Nat.cast_nonneg (j' + 1), by linarith [ht.1]⟩
        have hfτ : f.toFun τ = 0 := by
          have hm := f.maps_to hτ; simp only [Nat.cast_zero] at hm; linarith [hm.1, hm.2]
        have hreach0 : IsReachable P Q δ ((0 : ℕ) : ℝ) ((j' + 1 : ℕ) : ℝ) := by
          have hpre := IsReachable.prefix (Nat.cast_nonneg 0) hy_nn hfg hτ
          simpa [hfτ, hgτ] using hpre
        have hreach0' : IsReachable P Q δ (((0 : ℕ) : ℝ) + 0) ((j' + 1 : ℕ) : ℝ) := by
          simpa using hreach0
        obtain ⟨r, hr, hr0⟩ := hh 0 ⟨le_rfl, by norm_num⟩ hreach0'
        have hr_nn : 0 ≤ r := by
          have hsound := (cellReach_sound P Q hδ (0 + (j' + 1)) 0 (j' + 1) rfl hi hj).2 r
          rw [cellReach_zero_succ] at hsound
          exact (hsound hr).1.1
        have hreq0 : r = 0 := le_antisymm hr0 hr_nn
        subst hreq0
        classical
        rw [ite_eq_left hr]
        exact ⟨0, rfl, ht.1⟩
    | succ i' =>
      cases j with
      | zero =>
        rw [cellReach_succ_zero]
        dsimp only
        have hv := hstep_v i' rfl
        refine ⟨hv, fun t ht hreach => ?_⟩
        rw [isReachable_iff] at hreach
        obtain ⟨f, g, hfg⟩ := hreach
        have hx_nn : (0 : ℝ) ≤ ((i' + 1 : ℕ) : ℝ) + t :=
          by linarith [Nat.cast_nonneg (α := ℝ) (i' + 1), ht.1]
        obtain ⟨τ, hτ, hfτ⟩ := f.surj_on ⟨Nat.cast_nonneg (i' + 1), by linarith [ht.1]⟩
        have hgτ : g.toFun τ = 0 := by
          have hm := g.maps_to hτ; simp only [Nat.cast_zero] at hm; linarith [hm.1, hm.2]
        have hreach0 : IsReachable P Q δ ((i' + 1 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 0) := by
          have hpre := IsReachable.prefix hx_nn (Nat.cast_nonneg 0) hfg hτ
          simpa [hfτ, hgτ] using hpre
        obtain ⟨r, hr, hr0⟩ := hv 0 ⟨le_rfl, by norm_num⟩ hreach0
        have hr_nn : 0 ≤ r := by
          have hsound := (cellReach_sound P Q hδ ((i' + 1) + 0) (i' + 1) 0 rfl hi hj).1 r
          rw [cellReach_succ_zero] at hsound
          exact (hsound hr).1.1
        have hreq0 : r = 0 := le_antisymm hr0 hr_nn
        subst hreq0
        classical
        rw [ite_eq_left hr]
        exact ⟨0, rfl, ht.1⟩
      | succ j' =>
        rw [cellReach_succ_succ]
        exact ⟨hstep_v i' rfl, hstep_h j' rfl⟩

/-- Completeness of `altGodauReachable`: if `(P.paramLen, Q.paramLen)` is `δ`-reachable, then
`altGodauReachable P Q δ` holds. -/
theorem altGodauReachable_complete {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : IsReachable P Q δ P.paramLen Q.paramLen) :
    altGodauReachable P Q δ := by
  have hle : frechetDist P Q ≤ δ := by
    rw [isReachable_iff] at h
    obtain ⟨f, g, hfg⟩ := h
    exact frechetDist_le_of_matching P Q f g fun t ht =>
      ((isFreePoint_iff P Q δ _ _).mp ((mem_freeSpace_iff P Q δ _).mp (hfg t ht))).2.2
  by_cases hP1 : P.numVertices = 1
  · unfold altGodauReachable
    rw [ite_eq_left hP1]
    exact (frechetDist_le_iff_of_numVertices_one_left P Q hP1).mp hle
  · by_cases hQ1 : Q.numVertices = 1
    · unfold altGodauReachable
      rw [ite_eq_right hP1, ite_eq_left hQ1]
      have hle' : frechetDist Q P ≤ δ := by rwa [frechetDist_symm]
      intro i
      rw [dist_comm]
      exact (frechetDist_le_iff_of_numVertices_one_left Q P hQ1).mp hle' i
    · have hP2 : 2 ≤ P.numVertices := by have := P.numVertices_pos; omega
      have hQ2 : 2 ≤ Q.numVertices := by have := Q.numVertices_pos; omega
      rw [altGodauReachable_iff_of_two_le P Q δ hP2 hQ2]
      have hPpos : 0 < P.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
      have hQpos : 0 < Q.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
      have hi_lt : P.numEdges - 1 < P.numEdges := Nat.sub_lt hPpos Nat.zero_lt_one
      have hj_lt : Q.numEdges - 1 < Q.numEdges := Nat.sub_lt hQpos Nat.zero_lt_one
      have hPlast : ((P.numEdges - 1 : ℕ) : ℝ) + 1 = P.paramLen := by
        rw [PolygonalCurve.paramLen_eq]
        have : P.numEdges - 1 + 1 = P.numEdges := Nat.sub_add_cancel hPpos
        exact_mod_cast this
      have hQlast : ((Q.numEdges - 1 : ℕ) : ℝ) + 1 = Q.paramLen := by
        rw [PolygonalCurve.paramLen_eq]
        have : Q.numEdges - 1 + 1 = Q.numEdges := Nat.sub_add_cancel hQpos
        exact_mod_cast this
      refine ⟨?_, le_trans (dist_end_le_frechetDist P Q) hle⟩
      rw [isReachable_iff] at h
      obtain ⟨f, g, hfg⟩ := h
      obtain ⟨τ, hτ, hentry⟩ := exists_box_entry (Nat.cast_nonneg (P.numEdges - 1))
        (Nat.cast_nonneg (Q.numEdges - 1)) (by linarith) (by linarith) f g
      have hreach_τ := IsReachable.prefix P.paramLen_nonneg Q.paramLen_nonneg hfg hτ
      have hc := cellReach_complete P Q hδ ((P.numEdges - 1) + (Q.numEdges - 1))
        (P.numEdges - 1) (Q.numEdges - 1) rfl hi_lt hj_lt
      rcases hentry with ⟨hfτ, hgτ⟩ | ⟨hgτ, hfτ⟩
      · have hy01 : g.toFun τ - ((Q.numEdges - 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [hgτ.1], by linarith [hgτ.2]⟩
        have hreach_l : IsReachable P Q δ ((P.numEdges - 1 : ℕ) : ℝ)
            (((Q.numEdges - 1 : ℕ) : ℝ) + (g.toFun τ - ((Q.numEdges - 1 : ℕ) : ℝ))) := by
          have : ((Q.numEdges - 1 : ℕ) : ℝ) + (g.toFun τ - ((Q.numEdges - 1 : ℕ) : ℝ)) =
              g.toFun τ := by ring
          rw [this, ← hfτ]; exact hreach_τ
        obtain ⟨r, hr, _⟩ := hc.1 _ hy01 hreach_l
        exact Or.inl (by rw [hr]; rfl)
      · have hx01 : f.toFun τ - ((P.numEdges - 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [hfτ.1], by linarith [hfτ.2]⟩
        have hreach_b : IsReachable P Q δ
            (((P.numEdges - 1 : ℕ) : ℝ) + (f.toFun τ - ((P.numEdges - 1 : ℕ) : ℝ)))
            ((Q.numEdges - 1 : ℕ) : ℝ) := by
          have : ((P.numEdges - 1 : ℕ) : ℝ) + (f.toFun τ - ((P.numEdges - 1 : ℕ) : ℝ)) =
              f.toFun τ := by ring
          rw [this, ← hgτ]; exact hreach_τ
        obtain ⟨r, hr, _⟩ := hc.2 _ hx01 hreach_b
        exact Or.inr (by rw [hr]; rfl)


end Papers.arxiv_2508_10537
