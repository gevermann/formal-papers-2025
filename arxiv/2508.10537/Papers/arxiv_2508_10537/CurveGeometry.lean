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

public import Papers.arxiv_2508_10537.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subcurve Length-in-Ball Geometry and Reparametrisation Continuity

This module establishes the geometric API for `PolygonalCurve.subcurveLengthInBall`,
`IsPacked`, and `Reparam`:

- Additivity and monotonicity of `subcurveLengthInBall`, plus the disjoint-subcurve sum bound.
- Endpoint lower bound when a subcurve lies inside a ball
  (`dist_le_subcurveLengthInBall_of_subset`) and exit-from-ball length lower bound
  (`sub_le_subcurveLengthInBall_of_exit`).
- Packedness basic facts (`IsPacked.nonneg`, `IsPacked.two_le_of_exists_ne`).
- Canonical linear reparametrisation (`Reparam.linear`), boundary values
  (`apply_zero`, `apply_one`), and continuity (`Reparam.continuousOn`).
-/

public section

namespace Papers.arxiv_2508_10537

open scoped BigOperators

namespace PolygonalCurve

variable {d : ℕ}

/-- Full subcurve length over `[0, P.paramLen]` equals `P.lengthInBall`. -/
theorem subcurveLengthInBall_zero_paramLen (P : PolygonalCurve d)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    P.subcurveLengthInBall 0 P.paramLen p r = P.lengthInBall p r := by
  rw [subcurveLengthInBall_eq_sum, lengthInBall_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Segment.lengthInBall_eq_subLengthInBall]
  have h0 : max 0 (min 1 (0 - (i.1 : ℝ))) = 0 := by
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have h1 : max 0 (min 1 (P.paramLen - (i.1 : ℝ))) = 1 := by
    have hi : i.1 + 1 ≤ P.numEdges := i.2
    have hcast : (i.1 : ℝ) + 1 ≤ (P.numEdges : ℝ) := by exact_mod_cast hi
    rw [paramLen_eq, min_eq_left (by linarith), max_eq_right (by norm_num)]
  rw [h0, h1]

/-- Subcurve length inside any ball is nonnegative. -/
theorem subcurveLengthInBall_nonneg (P : PolygonalCurve d) (u v : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    0 ≤ P.subcurveLengthInBall u v p r := by
  rw [subcurveLengthInBall_eq_sum]
  exact Finset.sum_nonneg fun i _ => (P.edge i).subLengthInBall_nonneg _ _ p r

/-- Total curve length inside any ball is nonnegative. -/
theorem lengthInBall_nonneg (P : PolygonalCurve d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    0 ≤ P.lengthInBall p r := by
  rw [lengthInBall_eq_sum]
  exact Finset.sum_nonneg fun i _ => (P.edge i).lengthInBall_nonneg p r

/-- Additivity of `subcurveLengthInBall` across an intermediate parameter `w ∈ [u, v]`. -/
theorem subcurveLengthInBall_add (P : PolygonalCurve d) {u w v : ℝ} (huw : u ≤ w) (hwv : w ≤ v)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    P.subcurveLengthInBall u w p r + P.subcurveLengthInBall w v p r =
      P.subcurveLengthInBall u v p r := by
  rw [subcurveLengthInBall_eq_sum, subcurveLengthInBall_eq_sum, subcurveLengthInBall_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : max 0 (min 1 (u - (i.1 : ℝ))) ≤ max 0 (min 1 (w - (i.1 : ℝ))) :=
    max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right huw _))
  have h2 : max 0 (min 1 (w - (i.1 : ℝ))) ≤ max 0 (min 1 (v - (i.1 : ℝ))) :=
    max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hwv _))
  exact (P.edge i).subLengthInBall_add h1 h2 p r

/-- Monotonicity of `subcurveLengthInBall` with respect to parameter interval inclusion. -/
theorem subcurveLengthInBall_mono (P : PolygonalCurve d) {u₁ v₁ u₂ v₂ : ℝ}
    (hu : u₂ ≤ u₁) (hv : v₁ ≤ v₂) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    P.subcurveLengthInBall u₁ v₁ p r ≤ P.subcurveLengthInBall u₂ v₂ p r := by
  rw [subcurveLengthInBall_eq_sum, subcurveLengthInBall_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (P.edge i).subLengthInBall_mono_interval
    (max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hu _)))
    (max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hv _))) p r

/-- Any subcurve has length inside `B(p, r)` at most the full curve's length inside `B(p, r)`. -/
theorem subcurveLengthInBall_le_lengthInBall (P : PolygonalCurve d) (u v : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    P.subcurveLengthInBall u v p r ≤ P.lengthInBall p r := by
  rw [← P.subcurveLengthInBall_zero_paramLen, subcurveLengthInBall_eq_sum,
    subcurveLengthInBall_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 : max 0 (min 1 (0 - (i.1 : ℝ))) = 0 := by
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have h1 : max 0 (min 1 (P.paramLen - (i.1 : ℝ))) = 1 := by
    have hi : i.1 + 1 ≤ P.numEdges := i.2
    have hcast : (i.1 : ℝ) + 1 ≤ (P.numEdges : ℝ) := by exact_mod_cast hi
    rw [paramLen_eq, min_eq_left (by linarith), max_eq_right (by norm_num)]
  rw [h0, h1]
  exact (P.edge i).subLengthInBall_mono_interval (le_max_left _ _)
    (max_le (by norm_num) (min_le_left _ _)) p r

/-- Disjointness-sum bound: a finite family of interior-disjoint subintervals `[u j, v j]` has
total length inside `B(p, r)` at most `P.lengthInBall p r`. -/
theorem sum_subcurveLengthInBall_le_lengthInBall (P : PolygonalCurve d) {k : ℕ}
    (u v : Fin k → ℝ) (huv : ∀ j : Fin k, u j ≤ v j)
    (hord : ∀ j₁ j₂ : Fin k, j₁.1 < j₂.1 → v j₁ ≤ u j₂)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∑ j : Fin k, P.subcurveLengthInBall (u j) (v j) p r ≤ P.lengthInBall p r := by
  have hsplit : ∀ m : ℕ, (hm : m ≤ k) → (hmpos : 0 < m) →
      ∑ j : Fin m, P.subcurveLengthInBall (u ⟨j.1, by omega⟩) (v ⟨j.1, by omega⟩) p r ≤
        P.subcurveLengthInBall (u ⟨0, by omega⟩) (v ⟨m - 1, by omega⟩) p r := by
    intro m
    induction m with
    | zero => intro _ h; exact absurd h (lt_irrefl 0)
    | succ m ihm =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        rw [Fin.sum_univ_castSucc]
        have hprev := ihm (Nat.le_of_succ_le hm) hmpos
        have hlt_m : (⟨m - 1, by omega⟩ : Fin k).1 < (⟨m, by omega⟩ : Fin k).1 := by
          dsimp only; omega
        have hgap : v ⟨m - 1, by omega⟩ ≤ u ⟨m, by omega⟩ :=
          hord ⟨m - 1, by omega⟩ ⟨m, by omega⟩ hlt_m
        have hu0 : u ⟨0, by omega⟩ ≤ v ⟨m - 1, by omega⟩ := by
          by_cases hm1 : m - 1 = 0
          · have hfin : (⟨m - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext hm1
            rw [hfin]
            exact huv ⟨0, by omega⟩
          · have hlt0 : (⟨0, by omega⟩ : Fin k).1 < (⟨m - 1, by omega⟩ : Fin k).1 := by
              dsimp only; omega
            exact le_trans (huv ⟨0, by omega⟩)
              (le_trans (hord ⟨0, by omega⟩ ⟨m - 1, by omega⟩ hlt0) (huv ⟨m - 1, by omega⟩))
        calc
          (∑ x : Fin m, P.subcurveLengthInBall (u ⟨x.1, by omega⟩)
              (v ⟨x.1, by omega⟩) p r) +
              P.subcurveLengthInBall (u ⟨m, by omega⟩) (v ⟨m, by omega⟩) p r
              ≤ P.subcurveLengthInBall (u ⟨0, by omega⟩) (v ⟨m - 1, by omega⟩) p r +
                  P.subcurveLengthInBall (u ⟨m, by omega⟩) (v ⟨m, by omega⟩) p r := by
                gcongr
          _ ≤ P.subcurveLengthInBall (u ⟨0, by omega⟩) (v ⟨m - 1, by omega⟩) p r +
                P.subcurveLengthInBall (v ⟨m - 1, by omega⟩) (v ⟨m, by omega⟩) p r := by
              gcongr
              exact P.subcurveLengthInBall_mono hgap le_rfl p r
          _ = P.subcurveLengthInBall (u ⟨0, by omega⟩) (v ⟨m, by omega⟩) p r :=
              P.subcurveLengthInBall_add hu0 (le_trans hgap (huv ⟨m, by omega⟩)) p r
  cases k with
  | zero => simp [P.lengthInBall_nonneg]
  | succ k =>
    exact le_trans (hsplit (k + 1) le_rfl (Nat.succ_pos k))
      (P.subcurveLengthInBall_le_lengthInBall _ _ p r)

/-- If the entire subcurve `P[u, v]` lies inside `B(p, r)`, then its length inside `B(p, r)` is at
least the Euclidean distance between its endpoints `P(u)` and `P(v)`. -/
theorem dist_le_subcurveLengthInBall_of_subset (P : PolygonalCurve d) {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ P.paramLen)
    {p : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hsub : ∀ t ∈ Set.Icc u v, dist (P.eval t) p ≤ r) :
    dist (P.eval u) (P.eval v) ≤ P.subcurveLengthInBall u v p r := by
  have hstep : ∀ m : ℕ, m ≤ P.numEdges →
      dist (P.eval (min u (m : ℝ))) (P.eval (min v (m : ℝ))) ≤
        ∑ i : Fin P.numEdges, if i.1 < m then
          (P.edge i).subLengthInBall (max 0 (min 1 (u - (i.1 : ℝ))))
            (max 0 (min 1 (v - (i.1 : ℝ)))) p r
        else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have h1 : min u ((0 : ℕ) : ℝ) = 0 := by
        simp [min_eq_right hu0]
      have h2 : min v ((0 : ℕ) : ℝ) = 0 := by
        simp [min_eq_right (le_trans hu0 huv)]
      rw [h1, h2, dist_self]
      simp
    | succ m ihm =>
      intro hm
      have hprev := ihm (Nat.le_of_succ_le hm)
      set idx : Fin P.numEdges := ⟨m, hm⟩
      have hsum :
          (∑ i : Fin P.numEdges, if i.1 < m + 1 then
              (P.edge i).subLengthInBall (max 0 (min 1 (u - (i.1 : ℝ))))
                (max 0 (min 1 (v - (i.1 : ℝ)))) p r else 0) =
            (∑ i : Fin P.numEdges, if i.1 < m then
              (P.edge i).subLengthInBall (max 0 (min 1 (u - (i.1 : ℝ))))
                (max 0 (min 1 (v - (i.1 : ℝ)))) p r else 0) +
            (P.edge idx).subLengthInBall (max 0 (min 1 (u - (m : ℝ))))
              (max 0 (min 1 (v - (m : ℝ)))) p r := by
        have hsing :
            (P.edge idx).subLengthInBall (max 0 (min 1 (u - (m : ℝ))))
              (max 0 (min 1 (v - (m : ℝ)))) p r =
              ∑ i : Fin P.numEdges, if i = idx then
                (P.edge i).subLengthInBall (max 0 (min 1 (u - (i.1 : ℝ))))
                  (max 0 (min 1 (v - (i.1 : ℝ)))) p r else 0 := by
          simp [idx]
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : i.1 < m
        · have hne : i ≠ idx := fun h => by subst h; exact Nat.lt_irrefl m hlt
          have hlt' : i.1 < m + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hne, hlt']
        · by_cases heq : i = idx
          · subst heq
            simp [idx]
          · have hgt : ¬ i.1 < m + 1 := by
              intro h; apply heq; ext; simp only [idx]; omega
            simp [hlt, heq, hgt]
      rw [hsum]
      set α : ℝ := max 0 (min 1 (u - (m : ℝ)))
      set β : ℝ := max 0 (min 1 (v - (m : ℝ)))
      have hαβ : α ≤ β := max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right huv _))
      have hα0 : 0 ≤ α := le_max_left _ _
      have hβ1 : β ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      have hnonneg : 0 ≤ (P.edge idx).subLengthInBall α β p r :=
        (P.edge idx).subLengthInBall_nonneg α β p r
      by_cases hv_le : v ≤ (m : ℝ)
      · have hu_le : u ≤ (m : ℝ) := le_trans huv hv_le
        have h1 : min u ((m + 1 : ℕ) : ℝ) = min u (m : ℝ) := by
          rw [min_eq_left (by push_cast; linarith), min_eq_left hu_le]
        have h2 : min v ((m + 1 : ℕ) : ℝ) = min v (m : ℝ) := by
          rw [min_eq_left (by push_cast; linarith), min_eq_left hv_le]
        rw [h1, h2]
        linarith
      · by_cases hm1_le : ((m + 1 : ℕ) : ℝ) ≤ u
        · have hm1_v : ((m + 1 : ℕ) : ℝ) ≤ v := le_trans hm1_le huv
          rw [min_eq_right hm1_le, min_eq_right hm1_v, dist_self]
          have hsum_nn : 0 ≤ ∑ i : Fin P.numEdges, if i.1 < m then
              (P.edge i).subLengthInBall (max 0 (min 1 (u - (i.1 : ℝ))))
                (max 0 (min 1 (v - (i.1 : ℝ)))) p r else 0 :=
            Finset.sum_nonneg fun i _ => by
              split_ifs
              · exact (P.edge i).subLengthInBall_nonneg _ _ p r
              · exact le_rfl
          linarith
        · push Not at hv_le hm1_le
          have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          have hu_lt : u - (m : ℝ) < 1 := by linarith
          have hv_pos : 0 < v - (m : ℝ) := by linarith
          have hα_ge : u - (m : ℝ) ≤ α := by
            simp only [α, min_eq_right hu_lt.le]
            exact le_max_right _ _
          have hβ_le : β ≤ v - (m : ℝ) := by
            have hmin_nn : 0 ≤ min 1 (v - (m : ℝ)) := le_min (by norm_num) hv_pos.le
            simp only [β, max_eq_right hmin_nn]
            exact min_le_right _ _
          have hpiece : ∀ t ∈ Set.Icc α β, dist ((P.edge idx).eval t) p ≤ r := by
            intro t ht
            have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hα0 ht.1, le_trans ht.2 hβ1⟩
            have htm : (m : ℝ) + t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
              ⟨by linarith [ht01.1], by linarith [ht01.2]⟩
            have hEv := P.eval_of_mem_edge idx htm
            have hsubt : (m : ℝ) + t - (m : ℝ) = t := by ring
            rw [hsubt] at hEv
            rw [← hEv]
            exact hsub _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hseg : dist (P.eval ((m : ℝ) + α)) (P.eval ((m : ℝ) + β)) =
              (P.edge idx).subLengthInBall α β p r := by
            have hαm : (m : ℝ) + α ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
              ⟨by linarith [hα0], by linarith [le_trans hαβ hβ1]⟩
            have hβm : (m : ℝ) + β ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
              ⟨by linarith [le_trans hα0 hαβ], by linarith [hβ1]⟩
            rw [P.eval_of_mem_edge idx hαm, P.eval_of_mem_edge idx hβm]
            have h1 : (m : ℝ) + α - (m : ℝ) = α := by ring
            have h2 : (m : ℝ) + β - (m : ℝ) = β := by ring
            rw [h1, h2, Segment.dist_eval_eval, abs_of_nonneg (sub_nonneg.mpr hαβ),
              (P.edge idx).subLengthInBall_eq_of_subset hαβ hpiece]
          have hβ_eq : min v ((m + 1 : ℕ) : ℝ) = (m : ℝ) + β := by
            have hmin_nn : 0 ≤ min 1 (v - (m : ℝ)) := le_min (by norm_num) hv_pos.le
            simp only [β, max_eq_right hmin_nn, hm1_cast]
            rcases le_total v ((m : ℝ) + 1) with hv1 | hv1
            · rw [min_eq_left hv1, min_eq_right (by linarith)]; ring
            · rw [min_eq_right hv1, min_eq_left (by linarith)]
          rcases le_total (m : ℝ) u with hmu | hum
          · have hα_eq : min u ((m + 1 : ℕ) : ℝ) = (m : ℝ) + α := by
              rw [min_eq_left hm1_le.le]
              simp only [α, min_eq_right hu_lt.le, max_eq_right (sub_nonneg.mpr hmu)]
              ring
            have hprev0 : min u (m : ℝ) = min v (m : ℝ) := by
              rw [min_eq_right hmu, min_eq_right hv_le.le]
            rw [hprev0, dist_self] at hprev
            rw [hα_eq, hβ_eq, hseg]
            linarith
          · have hα_zero : α = 0 := by
              simp only [α, min_eq_right hu_lt.le, max_eq_left (sub_nonpos.mpr hum)]
            have hu_eq : min u ((m + 1 : ℕ) : ℝ) = min u (m : ℝ) := by
              rw [min_eq_left hm1_le.le, min_eq_left hum]
            have hv_prev : min v (m : ℝ) = (m : ℝ) + α := by
              rw [min_eq_right hv_le.le, hα_zero, add_zero]
            have hseg' : dist (P.eval (min v (m : ℝ))) (P.eval ((m : ℝ) + β)) =
                (P.edge idx).subLengthInBall α β p r := by
              rw [hv_prev]; exact hseg
            calc
              dist (P.eval (min u ((m + 1 : ℕ) : ℝ))) (P.eval (min v ((m + 1 : ℕ) : ℝ)))
                  = dist (P.eval (min u (m : ℝ))) (P.eval ((m : ℝ) + β)) := by
                    rw [hu_eq, hβ_eq]
              _ ≤ dist (P.eval (min u (m : ℝ))) (P.eval (min v (m : ℝ))) +
                    dist (P.eval (min v (m : ℝ))) (P.eval ((m : ℝ) + β)) := dist_triangle _ _ _
              _ = dist (P.eval (min u (m : ℝ))) (P.eval (min v (m : ℝ))) +
                    (P.edge idx).subLengthInBall α β p r := by
                    rw [hseg']
              _ ≤ _ := by linarith
  have hfinal := hstep P.numEdges le_rfl
  rw [paramLen_eq] at hv
  have h1 : min u (P.numEdges : ℝ) = u := min_eq_left (le_trans huv hv)
  have h2 : min v (P.numEdges : ℝ) = v := min_eq_left hv
  rw [h1, h2] at hfinal
  rw [subcurveLengthInBall_eq_sum]
  simpa using hfinal

/-- Exit-from-ball length lower bound: if `P[u, v]` contains a point `P(s₁)` inside `B(p, r₁)`
and a point `P(s₂)` at distance at least `r₂` from `p` (with `r₁ ≤ r₂`), then the arc length of
`P[u, v]` inside `B(p, r₂)` is at least `r₂ - r₁`. -/
theorem sub_le_subcurveLengthInBall_of_exit (P : PolygonalCurve d) {u v s₁ s₂ r₁ r₂ : ℝ}
    {p : EuclideanSpace ℝ (Fin d)}
    (hu0 : 0 ≤ u) (hv : v ≤ P.paramLen)
    (hs₁ : s₁ ∈ Set.Icc u v) (hs₂ : s₂ ∈ Set.Icc u v) (hr : r₁ ≤ r₂)
    (h₁ : dist (P.eval s₁) p ≤ r₁) (h₂ : r₂ ≤ dist (P.eval s₂) p) :
    r₂ - r₁ ≤ P.subcurveLengthInBall u v p r₂ := by
  by_cases h12 : s₁ ≤ s₂
  · let S : Set ℝ := {t ∈ Set.Icc s₁ s₂ | r₂ ≤ dist (P.eval t) p}
    have hcomp : IsCompact S :=
      isCompact_Icc.inter_right
        (isClosed_le continuous_const (P.continuous_eval.dist continuous_const))
    have hne : S.Nonempty := ⟨s₂, ⟨h12, le_rfl⟩, h₂⟩
    set tstar := sInf S
    have htstar_mem : tstar ∈ S := hcomp.sInf_mem hne
    have hsub : ∀ t ∈ Set.Icc s₁ tstar, dist (P.eval t) p ≤ r₂ := by
      intro t ht
      by_cases ht_eq : t = tstar
      · rw [ht_eq]
        by_cases hst : s₁ = tstar
        · rw [← hst]; exact le_trans h₁ hr
        · have hlt : s₁ < tstar := lt_of_le_of_ne htstar_mem.1.1 hst
          by_contra hgt
          push Not at hgt
          have hopen : IsOpen {s : ℝ | r₂ < dist (P.eval s) p} :=
            isOpen_lt continuous_const (P.continuous_eval.dist continuous_const)
          obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hopen tstar hgt
          set s' := max s₁ (tstar - δ / 2)
          have hs'_lt : s' < tstar := max_lt hlt (by linarith)
          have hs'_dist : dist s' tstar < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
            have : tstar - δ / 2 ≤ s' := le_max_right _ _
            linarith
          have hs'_in : s' ∈ S :=
            ⟨⟨le_max_left _ _, le_trans hs'_lt.le htstar_mem.1.2⟩,
              le_of_lt (hδball (Metric.mem_ball.mpr hs'_dist))⟩
          exact not_le_of_gt hs'_lt (csInf_le hcomp.bddBelow hs'_in)
      · have hlt : t < tstar := lt_of_le_of_ne ht.2 ht_eq
        by_contra hgt
        push Not at hgt
        have htS : t ∈ S := ⟨⟨ht.1, le_trans ht.2 htstar_mem.1.2⟩, hgt.le⟩
        exact not_le_of_gt hlt (csInf_le hcomp.bddBelow htS)
    have hdist : dist (P.eval s₁) (P.eval tstar) ≤ P.subcurveLengthInBall s₁ tstar p r₂ :=
      P.dist_le_subcurveLengthInBall_of_subset (le_trans hu0 hs₁.1) htstar_mem.1.1
        (le_trans (le_trans htstar_mem.1.2 hs₂.2) hv) hsub
    have htri : r₂ - r₁ ≤ dist (P.eval s₁) (P.eval tstar) := by
      have := dist_triangle (P.eval tstar) (P.eval s₁) p
      rw [dist_comm (P.eval tstar) (P.eval s₁)] at this
      linarith [htstar_mem.2]
    exact le_trans (le_trans htri hdist)
      (P.subcurveLengthInBall_mono hs₁.1 (le_trans htstar_mem.1.2 hs₂.2) p r₂)
  · push Not at h12
    let S : Set ℝ := {t ∈ Set.Icc s₂ s₁ | r₂ ≤ dist (P.eval t) p}
    have hcomp : IsCompact S :=
      isCompact_Icc.inter_right
        (isClosed_le continuous_const (P.continuous_eval.dist continuous_const))
    have hne : S.Nonempty := ⟨s₂, ⟨le_rfl, h12.le⟩, h₂⟩
    set tstar := sSup S
    have htstar_mem : tstar ∈ S := hcomp.sSup_mem hne
    have hsub : ∀ t ∈ Set.Icc tstar s₁, dist (P.eval t) p ≤ r₂ := by
      intro t ht
      by_cases ht_eq : t = tstar
      · rw [ht_eq]
        by_cases hst : tstar = s₁
        · rw [hst]; exact le_trans h₁ hr
        · have hlt : tstar < s₁ := lt_of_le_of_ne htstar_mem.1.2 hst
          by_contra hgt
          push Not at hgt
          have hopen : IsOpen {s : ℝ | r₂ < dist (P.eval s) p} :=
            isOpen_lt continuous_const (P.continuous_eval.dist continuous_const)
          obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hopen tstar hgt
          set s' := min s₁ (tstar + δ / 2)
          have hs'_gt : tstar < s' := lt_min hlt (by linarith)
          have hs'_dist : dist s' tstar < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
            have : s' ≤ tstar + δ / 2 := min_le_right _ _
            linarith
          have hs'_in : s' ∈ S :=
            ⟨⟨le_trans htstar_mem.1.1 hs'_gt.le, min_le_left _ _⟩,
              le_of_lt (hδball (Metric.mem_ball.mpr hs'_dist))⟩
          exact not_le_of_gt hs'_gt (le_csSup hcomp.bddAbove hs'_in)
      · have hgt_t : tstar < t := lt_of_le_of_ne ht.1 (Ne.symm ht_eq)
        by_contra hgt
        push Not at hgt
        have htS : t ∈ S := ⟨⟨le_trans htstar_mem.1.1 ht.1, ht.2⟩, hgt.le⟩
        exact not_le_of_gt hgt_t (le_csSup hcomp.bddAbove htS)
    have hdist : dist (P.eval tstar) (P.eval s₁) ≤ P.subcurveLengthInBall tstar s₁ p r₂ :=
      P.dist_le_subcurveLengthInBall_of_subset
        (le_trans hu0 (le_trans hs₂.1 htstar_mem.1.1)) htstar_mem.1.2 (le_trans hs₁.2 hv) hsub
    have htri : r₂ - r₁ ≤ dist (P.eval tstar) (P.eval s₁) := by
      have := dist_triangle (P.eval tstar) (P.eval s₁) p
      linarith [htstar_mem.2]
    exact le_trans (le_trans htri hdist)
      (P.subcurveLengthInBall_mono (le_trans hs₂.1 htstar_mem.1.1) hs₁.2 p r₂)

end PolygonalCurve

/-! ### Packedness Basic Properties -/

/-- Any packedness constant `c` of a polygonal curve is nonnegative. -/
theorem IsPacked.nonneg {d : ℕ} {P : PolygonalCurve d} {c : ℝ} (hP : IsPacked P c) :
    0 ≤ c := by
  have h : P.lengthInBall 0 1 ≤ c * 1 := (isPacked_iff P c).mp hP 0 1 zero_lt_one
  have hnn := P.lengthInBall_nonneg 0 1
  linarith

/-- Every non-constant polygonal curve has packedness constant at least `2`. -/
theorem IsPacked.two_le_of_exists_ne {d : ℕ} {P : PolygonalCurve d} {c : ℝ}
    (hP : IsPacked P c) (hne : ∃ i : Fin P.numEdges, (P.edge i).length > 0) :
    2 ≤ c := by
  obtain ⟨i, hi⟩ := hne
  set r := (P.edge i).length / 2
  have hr : 0 < r := half_pos hi
  have hball : P.lengthInBall (P.edge i).midpoint r ≤ c * r :=
    (isPacked_iff P c).mp hP (P.edge i).midpoint r hr
  have hsub : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist ((P.edge i).eval t) (P.edge i).midpoint ≤ r :=
    fun t ht => (P.edge i).dist_eval_midpoint_le ht
  have hlen : (P.edge i).lengthInBall (P.edge i).midpoint r = (P.edge i).length := by
    rw [Segment.lengthInBall_eq_subLengthInBall,
      (P.edge i).subLengthInBall_eq_of_subset (by norm_num) hsub]
    ring
  have hle : (P.edge i).length ≤ P.lengthInBall (P.edge i).midpoint r := by
    rw [PolygonalCurve.lengthInBall_eq_sum, ← hlen]
    exact Finset.single_le_sum (fun j _ => (P.edge j).lengthInBall_nonneg _ _) (Finset.mem_univ i)
  have h2r : 2 * r ≤ c * r := by
    have : 2 * r = (P.edge i).length := by dsimp [r]; ring
    linarith
  exact le_of_mul_le_mul_right h2r hr

/-! ### Reparametrisation API -/

namespace Reparam

/-- Canonical linear reparametrisation `t ↦ L * t` of `[0, L]` for `0 ≤ L`. -/
def linear {L : ℝ} (hL : 0 ≤ L) : Reparam L where
  toFun t := L * t
  monotone_on := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hL
  maps_to := fun t ht => ⟨mul_nonneg hL ht.1, by nlinarith [ht.2]⟩
  surj_on := by
    intro y hy
    by_cases hL0 : L = 0
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
      subst hL0
      simp only [zero_mul]
      exact (le_antisymm hy.2 hy.1).symm
    · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      refine ⟨y / L, ⟨div_nonneg hy.1 hL, (div_le_one hLpos).mpr hy.2⟩, ?_⟩
      exact mul_div_cancel₀ y hL0

/-- Every reparametrisation of `[0, L]` (`0 ≤ L`) maps `0` to `0`. -/
theorem apply_zero {L : ℝ} (hL : 0 ≤ L) (f : Reparam L) : f.toFun 0 = 0 := by
  obtain ⟨t, ht, hft⟩ := f.surj_on ⟨le_rfl, hL⟩
  have h1 : f.toFun 0 ≤ f.toFun t := f.monotone_on ⟨le_rfl, by norm_num⟩ ht ht.1
  have h2 : 0 ≤ f.toFun 0 := (f.maps_to ⟨le_rfl, by norm_num⟩).1
  linarith

/-- Every reparametrisation of `[0, L]` (`0 ≤ L`) maps `1` to `L`. -/
theorem apply_one {L : ℝ} (hL : 0 ≤ L) (f : Reparam L) : f.toFun 1 = L := by
  obtain ⟨t, ht, hft⟩ := f.surj_on ⟨hL, le_rfl⟩
  have h1 : f.toFun t ≤ f.toFun 1 := f.monotone_on ht ⟨by norm_num, le_rfl⟩ ht.2
  have h2 : f.toFun 1 ≤ L := (f.maps_to ⟨by norm_num, le_rfl⟩).2
  linarith

/-- Every non-decreasing surjection `[0, 1] → [0, L]` is continuous on `[0, 1]`. -/
theorem continuousOn {L : ℝ} (hL : 0 ≤ L) (f : Reparam L) :
    ContinuousOn f.toFun (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hft : f.toFun t ∈ Set.Icc 0 L := f.maps_to ht
  have hleft : ∃ δ₁ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≤ t → t - s < δ₁ →
      f.toFun t - ε < f.toFun s := by
    by_cases hlt : 0 < f.toFun t
    · set y₁ := max 0 (f.toFun t - ε / 2)
      have hy₁_mem : y₁ ∈ Set.Icc 0 L :=
        ⟨le_max_left _ _, max_le hL (by linarith [hft.2])⟩
      obtain ⟨t₁, ht₁, hft₁⟩ := f.surj_on hy₁_mem
      have hft₁_lt : f.toFun t₁ < f.toFun t := by
        rw [hft₁]
        exact max_lt hlt (by linarith)
      have ht₁_lt : t₁ < t := by
        by_contra hge
        push Not at hge
        exact not_le_of_gt hft₁_lt (f.monotone_on ht ht₁ hge)
      refine ⟨t - t₁, sub_pos.mpr ht₁_lt, fun s hs hst hdist => ?_⟩
      have hs_ge : t₁ ≤ s := by linarith
      have hmono : f.toFun t₁ ≤ f.toFun s := f.monotone_on ht₁ hs hs_ge
      have : f.toFun t - ε / 2 ≤ f.toFun t₁ := by rw [hft₁]; exact le_max_right _ _
      linarith
    · refine ⟨1, zero_lt_one, fun s hs _ _ => ?_⟩
      have hfs0 : 0 ≤ f.toFun s := (f.maps_to hs).1
      linarith
  have hright : ∃ δ₂ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, t ≤ s → s - t < δ₂ →
      f.toFun s < f.toFun t + ε := by
    by_cases hlt : f.toFun t < L
    · set y₂ := min L (f.toFun t + ε / 2)
      have hy₂_mem : y₂ ∈ Set.Icc 0 L :=
        ⟨le_min hL (by linarith [hft.1]), min_le_left _ _⟩
      obtain ⟨t₂, ht₂, hft₂⟩ := f.surj_on hy₂_mem
      have hft₂_gt : f.toFun t < f.toFun t₂ := by
        rw [hft₂]
        exact lt_min hlt (by linarith)
      have ht₂_gt : t < t₂ := by
        by_contra hge
        push Not at hge
        exact not_le_of_gt hft₂_gt (f.monotone_on ht₂ ht hge)
      refine ⟨t₂ - t, sub_pos.mpr ht₂_gt, fun s hs hts hdist => ?_⟩
      have hs_le : s ≤ t₂ := by linarith
      have hmono : f.toFun s ≤ f.toFun t₂ := f.monotone_on hs ht₂ hs_le
      have : f.toFun t₂ ≤ f.toFun t + ε / 2 := by rw [hft₂]; exact min_le_right _ _
      linarith
    · refine ⟨1, zero_lt_one, fun s hs _ _ => ?_⟩
      have hfsL : f.toFun s ≤ L := (f.maps_to hs).2
      linarith
  obtain ⟨δ₁, hδ₁, hL'⟩ := hleft
  obtain ⟨δ₂, hδ₂, hR'⟩ := hright
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [abs_lt]
  rcases le_total s t with hst | hts
  · have h1 : t - s < δ₁ := by
      have : |s - t| < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
      rw [abs_of_nonpos (sub_nonpos.mpr hst)] at this
      linarith
    have h2 := hL' s hs hst h1
    have h3 : f.toFun s ≤ f.toFun t := f.monotone_on hs ht hst
    exact ⟨by linarith, by linarith⟩
  · have h1 : s - t < δ₂ := by
      have : |s - t| < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
      rw [abs_of_nonneg (sub_nonneg.mpr hts)] at this
      linarith
    have h2 := hR' s hs hts h1
    have h3 : f.toFun t ≤ f.toFun s := f.monotone_on ht hs hts
    exact ⟨by linarith, by linarith⟩

end Reparam

end Papers.arxiv_2508_10537
