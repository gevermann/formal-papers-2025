module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.WindScaling
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Section 1 Edge Lifting and `Remark 1.2`

This helper module proves unique arc/up-edge lifting (`liftEdgeFwd`, `liftEdgeBwd`, `liftUpEdge`)
along the covering map `coverHom : Hom_1(C, D^w) → Hom_w(C, D)`, `remark_1_2_wind_scaling`, and
`coverHom_monotone_lift` strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private lemma curl_triangle_eq_ws {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {u v w : ZMod n} (huv : (reflexiveCycle n y).Adj u v)
    (hvw : (reflexiveCycle n y).Adj v w) (huw : (reflexiveCycle n y).Adj u w) :
    cycleStepSign u w = cycleStepSign u v + cycleStepSign v w := by
  have step_of : ∀ {a b : ZMod n}, (reflexiveCycle n y).Adj a b →
      (cycleStepSign a b = 0 ∨ cycleStepSign a b = 1 ∨ cycleStepSign a b = -1) ∧
      b = a + (cycleStepSign a b : ZMod n) := by
    intro a b hab
    rcases reflexiveCycle_step_cases y (.inl hab) with h0 | h1 | h2
    · exact ⟨.inl (by rw [h0, cycleStepSign_self hn]), by rw [h0, cycleStepSign_self hn]; simp⟩
    · exact ⟨.inr (.inl (by rw [h1, cycleStepSign_succ])),
        by rw [h1, cycleStepSign_succ]; push_cast; rfl⟩
    · exact ⟨.inr (.inr (by rw [h2, cycleStepSign_pred hn])), by
        rw [h2, cycleStepSign_pred hn]; push_cast; ring⟩
  obtain ⟨huvm, huve⟩ := step_of huv
  obtain ⟨hvwm, hvwe⟩ := step_of hvw
  obtain ⟨huwm, huwe⟩ := step_of huw
  have hmod : ((cycleStepSign u w - (cycleStepSign u v + cycleStepSign v w) : ℤ) : ZMod n) =
      0 := by
    have h2 : w = u + ((cycleStepSign u v + cycleStepSign v w : ℤ) : ZMod n) := by
      calc w = v + (cycleStepSign v w : ZMod n) := hvwe
        _ = (u + (cycleStepSign u v : ZMod n)) + (cycleStepSign v w : ZMod n) :=
            congrArg (· + (cycleStepSign v w : ZMod n)) huve
        _ = u + ((cycleStepSign u v + cycleStepSign v w : ℤ) : ZMod n) := by push_cast; ring
    have h3 := add_left_cancel (huwe.symm.trans h2)
    rw [Int.cast_sub, sub_eq_zero]
    exact h3
  have hbd : -3 ≤ cycleStepSign u w - (cycleStepSign u v + cycleStepSign v w) ∧
      cycleStepSign u w - (cycleStepSign u v + cycleStepSign v w) ≤ 3 := by
    rcases huwm with h | h | h <;> rcases huvm with h1 | h1 | h1 <;>
      rcases hvwm with h2 | h2 | h2 <;> omega
  rcases hnc with hn4 | ⟨hn3, hdir⟩
  · obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hmod
    have hn4' : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn4
    have : q = 0 := by nlinarith
    nlinarith
  · subst hn3
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hmod
    have hq_cases : q = 0 ∨ q = 1 ∨ q = -1 := by omega
    rcases hq_cases with rfl | rfl | rfl
    · omega
    · exfalso
      have h1 : cycleStepSign u w = 1 := by
        rcases huwm with h | h | h <;> rcases huvm with h1 | h1 | h1 <;>
          rcases hvwm with h2 | h2 | h2 <;> omega
      have h2 : cycleStepSign u v = -1 := by
        rcases huwm with h | h | h <;> rcases huvm with h1 | h1 | h1 <;>
          rcases hvwm with h2 | h2 | h2 <;> omega
      have huw1 : (reflexiveCycle 3 y).Adj u (u + 1) := by
        have h := huwe; rw [h1, Int.cast_one] at h; rwa [← h]
      have huv2 : (reflexiveCycle 3 y).Adj u (u + 2) := by
        have h := huve; rw [h2, Int.cast_neg, Int.cast_one] at h
        have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
        have hadd : u + (-1 : ZMod 3) = u + 2 := by
          calc u + (-1 : ZMod 3) = u + (-1 : ZMod 3) + ((3 : ℕ) : ZMod 3) := by rw [h3, add_zero]
            _ = u + 2 := by push_cast; ring
        rw [hadd] at h; rwa [← h]
      exact not_both_adj_succ_pred_of_dir3 y hdir huw1 huv2
    · exfalso
      have h1 : cycleStepSign u v = 1 := by
        rcases huwm with h | h | h <;> rcases huvm with h1 | h1 | h1 <;>
          rcases hvwm with h2 | h2 | h2 <;> omega
      have h2 : cycleStepSign u w = -1 := by
        rcases huwm with h | h | h <;> rcases huvm with h1 | h1 | h1 <;>
          rcases hvwm with h2 | h2 | h2 <;> omega
      have huv1 : (reflexiveCycle 3 y).Adj u (u + 1) := by
        have h := huve; rw [h1, Int.cast_one] at h; rwa [← h]
      have huw2 : (reflexiveCycle 3 y).Adj u (u + 2) := by
        have h := huwe; rw [h2, Int.cast_neg, Int.cast_one] at h
        have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
        have hadd : u + (-1 : ZMod 3) = u + 2 := by
          calc u + (-1 : ZMod 3) = u + (-1 : ZMod 3) + ((3 : ℕ) : ZMod 3) := by rw [h3, add_zero]
            _ = u + 2 := by push_cast; ring
        rw [hadd] at h; rwa [← h]
      exact not_both_adj_succ_pred_of_dir3 y hdir huv1 huw2

private lemma coverHom_step_eq {m n : ℕ} [NeZero n] (hn : 3 ≤ n) {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y))) (u : ZMod m) :
    φw (u + 1) = φw u + (cycleStepSign (coverHom hw φw u) (coverHom hw φw (u +
      1)) : ZMod (w * n)) := by
  have hwn : 3 ≤ w * n := by nlinarith
  have : NeZero (w * n) := ⟨by nlinarith⟩
  have hadj : (reflexiveCycle (w * n) (yPow w y)).Adj (φw u) (φw (u + 1)) ∨
      (reflexiveCycle (w * n) (yPow w y)).Adj (φw (u + 1)) (φw u) :=
    (reflexiveCycle_adj_succ_or_pred m x u).elim (fun h ↦ .inl (φw.map_rel h))
      (fun h ↦ .inr (φw.map_rel h))
  rcases reflexiveCycle_step_cases (yPow w y) hadj with h0 | h1 | h2
  · rw [h0, coverHom_apply, coverHom_apply, h0, cycleStepSign_self hn, Int.cast_zero, add_zero]
  · rw [h1, coverHom_apply, coverHom_apply, h1, map_add (wrapProj w n), wrapProj_one,
      cycleStepSign_succ, Int.cast_one]
  · rw [coverHom_apply, coverHom_apply, h2, map_add (wrapProj w n), wrapProj_one,
      cycleStepSign_pred hn, Int.cast_neg, Int.cast_one]
    ring

private lemma cycleStepSign_neg_ws {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    {u v : ZMod n} (huv : (reflexiveCycle n y).Adj u v) :
    cycleStepSign v u = - cycleStepSign u v := by
  rcases reflexiveCycle_step_cases y (.inl huv) with h0 | h1 | h2
  · rw [h0, cycleStepSign_self hn, neg_zero]
  · rw [h1, cycleStepSign_pred hn, cycleStepSign_succ]
  · rw [h2, cycleStepSign_succ, cycleStepSign_pred hn]; norm_num

private lemma cycleStepSign_adj_eq {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    {u v : ZMod n} (huv : (reflexiveCycle n y).Adj u v) :
    v = u + (cycleStepSign u v : ZMod n) := by
  rcases reflexiveCycle_step_cases y (.inl huv) with h0 | h1 | h2
  · rw [h0, cycleStepSign_self hn]; simp
  · rw [h1, cycleStepSign_succ]; simp
  · rw [h2, cycleStepSign_pred hn]; push_cast; ring

/-- Lift an outgoing arc `coverHom hw φw → ψ` in `homGraph C D` to an arc `φw → ψw` in
`homGraph C D^w`. -/
theorem liftEdgeFwd {m n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {w : ℕ} (hw : 1 ≤ w)
    (φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)))
    {ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hadj : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj (coverHom hw φw) ψ) :
    ∃ ψw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)),
      coverHom hw ψw = ψ ∧
      (∀ u : ZMod m, ψw u = φw u + (cycleStepSign (coverHom hw φw u) (ψ u) : ZMod (w * n))) ∧
      (homGraph (reflexiveCycle m x) (reflexiveCycle (w * n) (yPow w y))).Adj φw ψw := by
  have : NeZero (w * n) := ⟨by nlinarith⟩
  let φ := coverHom hw φw
  let g : ZMod m → ZMod (w * n) := fun u ↦ φw u + (cycleStepSign (φ u) (ψ u) : ZMod (w * n))
  have hg_wrap : ∀ u : ZMod m, wrapProj w n (g u) = ψ u := fun u ↦ by
    simp only [g, map_add, wrapProj_apply_int]
    exact (cycleStepSign_adj_eq hn y (hadj (reflexiveCycle_isReflexive m x u))).symm
  have hg_step : ∀ u : ZMod m,
      g (u + 1) = g u + (cycleStepSign (ψ u) (ψ (u + 1)) : ZMod (w * n)) := by
    intro u
    have hdiff := cycleStepSign_edge_diff hn hnc hadj u
    change cycleStepSign (ψ u) (ψ (u + 1)) - cycleStepSign (φ u) (φ (u + 1)) =
      cycleStepSign (φ (u + 1)) (ψ (u + 1)) - cycleStepSign (φ u) (ψ u) at hdiff
    have hφs := coverHom_step_eq hn hw φw u
    change φw (u + 1) = φw u + (cycleStepSign (φ u) (φ (u + 1)) : ZMod (w * n)) at hφs
    have hZ : cycleStepSign (φ u) (φ (u + 1)) + cycleStepSign (φ (u + 1)) (ψ (u + 1)) =
        cycleStepSign (φ u) (ψ u) + cycleStepSign (ψ u) (ψ (u + 1)) := by omega
    simp only [g, hφs]
    calc φw u + (cycleStepSign (φ u) (φ (u + 1)) : ZMod (w * n)) +
          (cycleStepSign (φ (u + 1)) (ψ (u + 1)) : ZMod (w * n))
        = φw u + ((cycleStepSign (φ u) (φ (u + 1)) +
            cycleStepSign (φ (u + 1)) (ψ (u + 1)) : ℤ) : ZMod (w * n)) := by push_cast; ring
      _ = φw u + ((cycleStepSign (φ u) (ψ u) +
            cycleStepSign (ψ u) (ψ (u + 1)) : ℤ) : ZMod (w * n)) := by rw [hZ]
      _ = φw u + (cycleStepSign (φ u) (ψ u) : ZMod (w * n)) +
            (cycleStepSign (ψ u) (ψ (u + 1)) : ZMod (w * n)) := by push_cast; ring
  let ψw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)) :=
    ⟨g, fun {u v} huv ↦ by
      simp only [reflexiveCycle_adj] at huv
      rcases huv with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
      · exact reflexiveCycle_isReflexive _ _ _
      · exact lift_adj_of_step hn y w hw (cycleStepSign_hom_mem hn ψ u) (hg_step u)
          (by rw [hg_wrap u, hg_wrap (u + 1)]; exact ψ.map_rel (.inr (.inl ⟨rfl, h1⟩)))
      · have hg_bwd : g v = g (v + 1) + (cycleStepSign (ψ (v + 1)) (ψ v) : ZMod (w * n)) := by
          have hneg := cycleStepSign_neg_ws hn y
            (ψ.map_rel (.inr (.inr ⟨rfl, h2⟩) : (reflexiveCycle m x).Adj (v + 1) v))
          rw [hg_step v, hneg]; push_cast; ring
        have hmem_bwd : cycleStepSign (ψ (v + 1)) (ψ v) = 0 ∨
            cycleStepSign (ψ (v + 1)) (ψ v) = 1 ∨
            cycleStepSign (ψ (v + 1)) (ψ v) = -1 := by
          have hfv := ψ.map_rel (.inr (.inr ⟨rfl, h2⟩) : (reflexiveCycle m x).Adj (v + 1) v)
          rcases reflexiveCycle_step_cases y (.inl hfv) with h0 | h1' | h2'
          · left; rw [h0, cycleStepSign_self hn]
          · right; left; rw [h1', cycleStepSign_succ]
          · right; right; rw [h2', cycleStepSign_pred hn]
        exact lift_adj_of_step hn y w hw hmem_bwd hg_bwd
          (by rw [hg_wrap (v + 1), hg_wrap v]; exact ψ.map_rel (.inr (.inr ⟨rfl, h2⟩)))⟩
  have hwrap_ψ : coverHom hw ψw = ψ := by ext u; exact hg_wrap u
  refine ⟨ψw, hwrap_ψ, fun _ ↦ rfl, fun {u v} huv ↦ ?_⟩
  simp only [reflexiveCycle_adj] at huv
  rcases huv with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
  · have hadj_loop := hadj (reflexiveCycle_isReflexive m x u)
    have hm : cycleStepSign (φ u) (ψ u) = 0 ∨ cycleStepSign (φ u) (ψ u) = 1 ∨
        cycleStepSign (φ u) (ψ u) = -1 := by
      rcases reflexiveCycle_step_cases y (.inl hadj_loop) with h0 | h1' | h2'
      · left; rw [h0, cycleStepSign_self hn]
      · right; left; rw [h1', cycleStepSign_succ]
      · right; right; rw [h2', cycleStepSign_pred hn]
    exact lift_adj_of_step hn y w hw hm rfl (by
      rw [show wrapProj w n (ψw u) = ψ u from hg_wrap u]; exact hadj_loop)
  · have hc : (reflexiveCycle m x).Adj u (u + 1) := .inr (.inl ⟨rfl, h1⟩)
    have htri := curl_triangle_eq_ws hn y hnc (φ.map_rel hc)
      (hadj (reflexiveCycle_isReflexive m x (u + 1))) (hadj hc)
    have hφs := coverHom_step_eq hn hw φw u
    change φw (u + 1) = φw u + (cycleStepSign (φ u) (φ (u + 1)) : ZMod (w * n)) at hφs
    have hψ_step : ψw (u + 1) = φw u + (cycleStepSign (φ u) (ψ (u + 1)) : ZMod (w * n)) := by
      change g (u + 1) = _
      simp only [g, hφs, htri]; push_cast; ring
    have hm : cycleStepSign (φ u) (ψ (u + 1)) = 0 ∨ cycleStepSign (φ u) (ψ (u + 1)) = 1 ∨
        cycleStepSign (φ u) (ψ (u + 1)) = -1 := by
      rcases reflexiveCycle_step_cases y (.inl (hadj hc)) with h0 | h1' | h2'
      · left; rw [h0, cycleStepSign_self hn]
      · right; left; rw [h1', cycleStepSign_succ]
      · right; right; rw [h2', cycleStepSign_pred hn]
    exact lift_adj_of_step hn y w hw hm hψ_step (by
      rw [show wrapProj w n (ψw (u + 1)) = ψ (u + 1) from hg_wrap (u + 1)]
      exact hadj hc)
  · have hc : (reflexiveCycle m x).Adj (v + 1) v := .inr (.inr ⟨rfl, h2⟩)
    have htri := curl_triangle_eq_ws hn y hnc (φ.map_rel hc)
      (hadj (reflexiveCycle_isReflexive m x v)) (hadj hc)
    have hφs := coverHom_step_eq hn hw φw v
    change φw (v + 1) = φw v + (cycleStepSign (φ v) (φ (v + 1)) : ZMod (w * n)) at hφs
    have hneg := cycleStepSign_neg_ws hn y (φ.map_rel hc)
    have hψ_step : ψw v = φw (v + 1) + (cycleStepSign (φ (v + 1)) (ψ v) : ZMod (w * n)) := by
      change g v = _
      have hφv : φw v = φw (v + 1) + (cycleStepSign (φ (v + 1)) (φ v) : ZMod (w * n)) := by
        rw [hφs, hneg]; push_cast; ring
      simp only [g, hφv, htri]; push_cast; ring
    have hm : cycleStepSign (φ (v + 1)) (ψ v) = 0 ∨ cycleStepSign (φ (v + 1)) (ψ v) = 1 ∨
        cycleStepSign (φ (v + 1)) (ψ v) = -1 := by
      rcases reflexiveCycle_step_cases y (.inl (hadj hc)) with h0 | h1' | h2'
      · left; rw [h0, cycleStepSign_self hn]
      · right; left; rw [h1', cycleStepSign_succ]
      · right; right; rw [h2', cycleStepSign_pred hn]
    exact lift_adj_of_step hn y w hw hm hψ_step (by
      rw [show wrapProj w n (ψw v) = ψ v from hg_wrap v]
      exact hadj hc)

/-- Lift an incoming arc `ψ → coverHom hw φw` in `homGraph C D` to an arc `ψw → φw` in
`homGraph C D^w`. -/
theorem liftEdgeBwd {m n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {w : ℕ} (hw : 1 ≤ w)
    (φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)))
    {ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hadj : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj ψ (coverHom hw φw)) :
    ∃ ψw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)),
      coverHom hw ψw = ψ ∧
      (∀ u : ZMod m, ψw u = φw u - (cycleStepSign (ψ u) (coverHom hw φw u) : ZMod (w * n))) ∧
      (homGraph (reflexiveCycle m x) (reflexiveCycle (w * n) (yPow w y))).Adj ψw φw := by
  have : NeZero (w * n) := ⟨by nlinarith⟩
  let φ := coverHom hw φw
  let g : ZMod m → ZMod (w * n) := fun u ↦ φw u - (cycleStepSign (ψ u) (φ u) : ZMod (w * n))
  have hg_wrap : ∀ u : ZMod m, wrapProj w n (g u) = ψ u := fun u ↦ by
    simp only [g, map_sub, wrapProj_apply_int]
    have h : φ u = ψ u + (cycleStepSign (ψ u) (φ u) : ZMod n) :=
      cycleStepSign_adj_eq hn y (hadj (reflexiveCycle_isReflexive m x u))
    change φ u - (cycleStepSign (ψ u) (φ u) : ZMod n) = ψ u
    exact (eq_sub_of_add_eq h.symm).symm
  have hg_step : ∀ u : ZMod m,
      g (u + 1) = g u + (cycleStepSign (ψ u) (ψ (u + 1)) : ZMod (w * n)) := by
    intro u
    have hdiff := cycleStepSign_edge_diff hn hnc hadj u
    change cycleStepSign (φ u) (φ (u + 1)) - cycleStepSign (ψ u) (ψ (u + 1)) =
      cycleStepSign (ψ (u + 1)) (φ (u + 1)) - cycleStepSign (ψ u) (φ u) at hdiff
    have hφs := coverHom_step_eq hn hw φw u
    change φw (u + 1) = φw u + (cycleStepSign (φ u) (φ (u + 1)) : ZMod (w * n)) at hφs
    have hZ : cycleStepSign (φ u) (φ (u + 1)) - cycleStepSign (ψ (u + 1)) (φ (u + 1)) =
        cycleStepSign (ψ u) (ψ (u + 1)) - cycleStepSign (ψ u) (φ u) := by omega
    simp only [g, hφs]
    calc φw u + (cycleStepSign (φ u) (φ (u + 1)) : ZMod (w * n)) -
          (cycleStepSign (ψ (u + 1)) (φ (u + 1)) : ZMod (w * n))
        = φw u + ((cycleStepSign (φ u) (φ (u + 1)) -
            cycleStepSign (ψ (u + 1)) (φ (u + 1)) : ℤ) : ZMod (w * n)) := by push_cast; ring
      _ = φw u + ((cycleStepSign (ψ u) (ψ (u + 1)) -
            cycleStepSign (ψ u) (φ u) : ℤ) : ZMod (w * n)) := by rw [hZ]
      _ = φw u - (cycleStepSign (ψ u) (φ u) : ZMod (w * n)) +
            (cycleStepSign (ψ u) (ψ (u + 1)) : ZMod (w * n)) := by push_cast; ring
  let ψw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)) :=
    ⟨g, fun {u v} huv ↦ by
      simp only [reflexiveCycle_adj] at huv
      rcases huv with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
      · exact reflexiveCycle_isReflexive _ _ _
      · exact lift_adj_of_step hn y w hw (cycleStepSign_hom_mem hn ψ u) (hg_step u)
          (by rw [hg_wrap u, hg_wrap (u + 1)]; exact ψ.map_rel (.inr (.inl ⟨rfl, h1⟩)))
      · have hg_bwd : g v = g (v + 1) + (cycleStepSign (ψ (v + 1)) (ψ v) : ZMod (w * n)) := by
          have hneg := cycleStepSign_neg_ws hn y
            (ψ.map_rel (.inr (.inr ⟨rfl, h2⟩) : (reflexiveCycle m x).Adj (v + 1) v))
          rw [hg_step v, hneg]; push_cast; ring
        have hmem_bwd : cycleStepSign (ψ (v + 1)) (ψ v) = 0 ∨
            cycleStepSign (ψ (v + 1)) (ψ v) = 1 ∨
            cycleStepSign (ψ (v + 1)) (ψ v) = -1 := by
          have hfv := ψ.map_rel (.inr (.inr ⟨rfl, h2⟩) : (reflexiveCycle m x).Adj (v + 1) v)
          rcases reflexiveCycle_step_cases y (.inl hfv) with h0 | h1' | h2'
          · left; rw [h0, cycleStepSign_self hn]
          · right; left; rw [h1', cycleStepSign_succ]
          · right; right; rw [h2', cycleStepSign_pred hn]
        exact lift_adj_of_step hn y w hw hmem_bwd hg_bwd
          (by rw [hg_wrap (v + 1), hg_wrap v]; exact ψ.map_rel (.inr (.inr ⟨rfl, h2⟩)))⟩
  have hwrap_ψ : coverHom hw ψw = ψ := by ext u; exact hg_wrap u
  refine ⟨ψw, hwrap_ψ, fun _ ↦ rfl, fun {u v} huv ↦ ?_⟩
  simp only [reflexiveCycle_adj] at huv
  rcases huv with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
  · have hadj_loop := hadj (reflexiveCycle_isReflexive m x u)
    have hm : cycleStepSign (ψ u) (φ u) = 0 ∨ cycleStepSign (ψ u) (φ u) = 1 ∨
        cycleStepSign (ψ u) (φ u) = -1 := by
      rcases reflexiveCycle_step_cases y (.inl hadj_loop) with h0 | h1' | h2'
      · left; rw [h0, cycleStepSign_self hn]
      · right; left; rw [h1', cycleStepSign_succ]
      · right; right; rw [h2', cycleStepSign_pred hn]
    have hstep : φw u = ψw u + (cycleStepSign (ψ u) (φ u) : ZMod (w * n)) := by
      change _ = g u + _; simp only [g]; ring
    exact lift_adj_of_step hn y w hw hm hstep (by
      rw [show wrapProj w n (ψw u) = ψ u from hg_wrap u]; exact hadj_loop)
  · have hc : (reflexiveCycle m x).Adj u (u + 1) := .inr (.inl ⟨rfl, h1⟩)
    have htri := curl_triangle_eq_ws hn y hnc (hadj (reflexiveCycle_isReflexive m x u))
      (φ.map_rel hc) (hadj hc)
    have hφs := coverHom_step_eq hn hw φw u
    change φw (u + 1) = φw u + (cycleStepSign (φ u) (φ (u + 1)) : ZMod (w * n)) at hφs
    have hψ_step : φw (u + 1) = ψw u + (cycleStepSign (ψ u) (φ (u + 1)) : ZMod (w * n)) := by
      change _ = g u + _
      simp only [g, hφs, htri]; push_cast; ring
    have hm : cycleStepSign (ψ u) (φ (u + 1)) = 0 ∨ cycleStepSign (ψ u) (φ (u + 1)) = 1 ∨
        cycleStepSign (ψ u) (φ (u + 1)) = -1 := by
      rcases reflexiveCycle_step_cases y (.inl (hadj hc)) with h0 | h1' | h2'
      · left; rw [h0, cycleStepSign_self hn]
      · right; left; rw [h1', cycleStepSign_succ]
      · right; right; rw [h2', cycleStepSign_pred hn]
    exact lift_adj_of_step hn y w hw hm hψ_step (by
      rw [show wrapProj w n (ψw u) = ψ u from hg_wrap u]; exact hadj hc)
  · have hc : (reflexiveCycle m x).Adj (v + 1) v := .inr (.inr ⟨rfl, h2⟩)
    have htri := curl_triangle_eq_ws hn y hnc (hadj (reflexiveCycle_isReflexive m x (v + 1)))
      (φ.map_rel hc) (hadj hc)
    have hφs := coverHom_step_eq hn hw φw v
    change φw (v + 1) = φw v + (cycleStepSign (φ v) (φ (v + 1)) : ZMod (w * n)) at hφs
    have hneg := cycleStepSign_neg_ws hn y (φ.map_rel hc)
    have hφv : φw v = φw (v + 1) + (cycleStepSign (φ (v + 1)) (φ v) : ZMod (w * n)) := by
      rw [hφs, hneg]; push_cast; ring
    have hψ_step : φw v = ψw (v + 1) + (cycleStepSign (ψ (v + 1)) (φ v) : ZMod (w * n)) := by
      change _ = g (v + 1) + _
      simp only [g, hφv, htri]; push_cast; ring
    have hm : cycleStepSign (ψ (v + 1)) (φ v) = 0 ∨ cycleStepSign (ψ (v + 1)) (φ v) = 1 ∨
        cycleStepSign (ψ (v + 1)) (φ v) = -1 := by
      rcases reflexiveCycle_step_cases y (.inl (hadj hc)) with h0 | h1' | h2'
      · left; rw [h0, cycleStepSign_self hn]
      · right; left; rw [h1', cycleStepSign_succ]
      · right; right; rw [h2', cycleStepSign_pred hn]
    exact lift_adj_of_step hn y w hw hm hψ_step (by
      rw [show wrapProj w n (ψw (v + 1)) = ψ (v + 1) from hg_wrap (v + 1)]; exact hadj hc)

/-- Lift an up edge `IsUpEdge (coverHom hw φw) ψ` in `homGraph C D` to an up edge `IsUpEdge φw ψw`
in `homGraph C D^w`. -/
theorem liftUpEdge {m n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {w : ℕ} (hw : 1 ≤ w)
    (φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)))
    {ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hup : IsUpEdge (coverHom hw φw) ψ) :
    ∃ ψw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)),
      coverHom hw ψw = ψ ∧ IsUpEdge φw ψw := by
  have : NeZero (w * n) := ⟨by nlinarith⟩
  rcases hup.1.2 with hadj | hadj
  · obtain ⟨ψw, hcov, hstep, hadj'⟩ := liftEdgeFwd hn hnc hw φw hadj
    have hne : φw ≠ ψw := fun h ↦ hup.1.1 (by rw [← hcov, h])
    refine ⟨ψw, hcov, ⟨hne, .inl hadj'⟩, fun u ↦ ?_⟩
    rw [hstep u]
    rcases hup.2 u with h0 | h1
    · left; rw [h0, cycleStepSign_self hn, Int.cast_zero, add_zero]
    · right; rw [h1, cycleStepSign_succ, Int.cast_one]
  · obtain ⟨ψw, hcov, hstep, hadj'⟩ := liftEdgeBwd hn hnc hw φw hadj
    have hne : φw ≠ ψw := fun h ↦ hup.1.1 (by rw [← hcov, h])
    refine ⟨ψw, hcov, ⟨hne, .inr hadj'⟩, fun u ↦ ?_⟩
    rw [hstep u]
    rcases hup.2 u with h0 | h1
    · left; rw [h0, cycleStepSign_self hn, Int.cast_zero, sub_zero]
    · right; rw [h1, cycleStepSign_pred hn, Int.cast_neg, Int.cast_one]; ring

/-- **Remark 1.2 (`\label{1isenough}`, `main.tex:333-335`)**: For `w ≥ 1`, `coverHom hw` is a
surjective, up-edge-preserving covering projection from `Hom_1(C, D^w)` onto `Hom_w(C, D)` that
transfers nonemptiness and cyclicity (`IsCyclicSubgraph`) from `Hom_1(C, D^w)` to `Hom_w(C, D)`.
-/
theorem remark_1_2_wind_scaling {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (_hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {w : ℕ} (hw : 1 ≤ w) :
    (∀ φ : (reflexiveCycle m x).Hom (reflexiveCycle n y), homWind φ = (w : ℤ) →
      ∃ φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)),
        homWind φw = 1 ∧ coverHom hw φw = φ) ∧
    ((∃ φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)), homWind φw = 1) ↔
      (∃ φ : (reflexiveCycle m x).Hom (reflexiveCycle n y), homWind φ = (w : ℤ))) ∧
    (IsCyclicSubgraph
        {φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)) | homWind φw = 1} →
      IsCyclicSubgraph
        {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = (w : ℤ)}) := by
  have : NeZero (w * n) := ⟨by nlinarith⟩
  have hsurj : ∀ φ : (reflexiveCycle m x).Hom (reflexiveCycle n y), homWind φ = (w : ℤ) →
      ∃ φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)),
        homWind φw = 1 ∧ coverHom hw φw = φ := by
    intro φ hwind
    let i₀ : ZMod (w * n) := ((φ 0).val : ZMod (w * n))
    have hi₀ : wrapProj w n i₀ = φ 0 := by
      dsimp only [i₀]; rw [wrapProj_apply_nat, ZMod.natCast_zmod_val]
    exact ⟨liftHom hn φ hw hwind i₀ hi₀, homWind_liftHom hn φ hw hwind i₀ hi₀,
      coverHom_liftHom hn φ hw hwind i₀ hi₀⟩
  refine ⟨hsurj, ⟨fun ⟨φw, hφw⟩ ↦ ⟨coverHom hw φw, homWind_coverHom hn hw φw hφw⟩,
    fun ⟨φ, hφ⟩ ↦ let ⟨φw, hφw, _⟩ := hsurj φ hφ; ⟨φw, hφw⟩⟩, fun hcyc φ hφ ψ hψ ↦ ?_⟩
  obtain ⟨φw, hφw, rfl⟩ := hsurj φ hφ
  obtain ⟨ψw, hψw, rfl⟩ := hsurj ψ hψ
  have htr : Relation.TransGen (fun a b ↦
      a ∈ {φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)) | homWind φw = 1} ∧
      b ∈ {φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)) | homWind φw = 1} ∧
      IsUpEdge a b) φw ψw := hcyc φw hφw ψw hψw
  clear hφ hψ hφw hψw
  induction htr with
  | single hstep =>
    exact .single ⟨homWind_coverHom hn hw _ hstep.1, homWind_coverHom hn hw _ hstep.2.1,
      coverHom_isUpEdge hn hw hstep.2.2⟩
  | @tail b c _ hstep ih =>
    exact .tail ih ⟨homWind_coverHom hn hw _ hstep.1, homWind_coverHom hn hw _ hstep.2.1,
      coverHom_isUpEdge hn hw hstep.2.2⟩

end Papers.arxiv_2501_01599
