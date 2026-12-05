module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Wei Jiang, Themistoklis
   Charalambous, Karl H. Johansson, "Distributed Optimization with Efficient Communication,
   Event-Triggered Solution Enhancement, and Operation Stopping", arXiv:2504.16477 (v1),
   https://arxiv.org/abs/2504.16477. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16477.Algorithms
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases

/-!
# Disproofs and Non-Vacuity for Algorithm 4

Provides a standing-hypothesis non-vacuity witness and standard-Lean-axioms (`propext`,
`Classical.choice`, `Quot.sound`) disproofs of Proposition 1 (`zoom_out_locate_solution`)
and Theorem 3 (`converge_algor_4`) from `arXiv:2504.16477v1`, instantiated on the non-symmetric
strongly connected 3-node directed cycle `cycle3Digraph` (`0 → 1 → 2 → 0`, `D = 2`) with
heterogeneous smooth strongly convex scalar objectives and both quantizer interpretations
(`shiftedMidRiseQuant 3` and `finiteMidRiseQuant 3`).

## Main declarations

- `Papers.arxiv_2504_16477.cycle3Digraph`, `cycle3Digraph_stronglyConnected`,
  `cycle3Digraph_not_symmetric`, `cycle3Digraph_diam_le`
- `Papers.arxiv_2504_16477.alg4_standing_hypotheses_nonvacuity`
- `Papers.arxiv_2504_16477.prop1Cost`, `Papers.arxiv_2504_16477.prop1Grad`,
  `Papers.arxiv_2504_16477.zoom_out_locate_solution_disproof`
- `Papers.arxiv_2504_16477.thm3Cost`, `Papers.arxiv_2504_16477.thm3Grad`,
  `Papers.arxiv_2504_16477.converge_algor_4_disproof`,
  `Papers.arxiv_2504_16477.converge_algor_4_disproof_zoom_in_trap`

## Source correspondence

- `main.tex` (`arXiv:2504.16477v1`):
  - Standing assumptions (`main.tex:739-837`, `1195-1239`): `alg4_standing_hypotheses_nonvacuity`.
  - Proposition 1 (`zoom_out_locate_solution`, `main.tex:1279-1286`):
    `zoom_out_locate_solution_disproof`.
  - Theorem 3 (`converge_algor_4`, `main.tex:1306-1321`): `converge_algor_4_disproof`,
    `converge_algor_4_disproof_zoom_in_trap`.

## Discrepancy notes

- Proposition 1 (`zoom_out_locate_solution`, `main.tex:1279-1286`) does not hold as stated under
  all standing assumptions (`zoom_out_locate_solution_disproof`): for `c = (-20, 50, 0)`,
  `xStar = 10 ∉ (-3, 3)`, `x₀ = 0`, `α = 1`, `Δ₀ = 1`, `cin = 4/3`, `cout = 2`, the nodes stay
  stuck at `x = 0` and trigger zoom-in (`Δ_k = (3/4)^k`, `b_q = 0`, `ν_out = 0`) forever without
  ever enclosing `xStar`.
- Theorem 3 (`converge_algor_4`, `main.tex:1306-1321`) does not hold as stated under all standing
  assumptions (`converge_algor_4_disproof`, `converge_algor_4_disproof_zoom_in_trap`): both
  saturated-quantile zoom-out (`c = (99, 100, 101)`, `α = 1/2`, `cin = cout = 2`, failing at
  `k = 0` and `k = 1`) and zoom-in trapping (`c = (-20, 50, 0)`, `α = 1`, `cin = 4/3`, failing
  for all `k ≥ 3`) violate `\eqref{linear_convergence_algor_4}`.
-/

public section

namespace Papers.arxiv_2504_16477

open Finset

/-! ### 3-Node Directed Cycle Digraph -/

section Cycle3Digraph

/-- Non-symmetric strongly connected 3-node directed cycle `0 → 1 → 2 → 0`. -/
def cycle3Digraph : Digraph (Fin 3) :=
  ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)⟩

/-- Definitional unfolding of `cycle3Digraph`. -/
theorem cycle3Digraph_def :
    cycle3Digraph =
      ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)⟩ := by
  unfold cycle3Digraph; rfl

/-- Adjacency characterization for `cycle3Digraph`. -/
@[simp, grind =]
theorem cycle3Digraph_adj (i j : Fin 3) :
    cycle3Digraph.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  rw [cycle3Digraph_def]

/-- `cycle3Digraph` is strongly connected (satisfies Assumption 1). -/
theorem cycle3Digraph_stronglyConnected : cycle3Digraph.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro u v
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single (by simp)
  · exact .head (by simp : cycle3Digraph.Adj 0 1) (.single (by simp))
  · exact .head (by simp : cycle3Digraph.Adj 1 2) (.single (by simp))
  · exact .refl
  · exact .single (by simp)
  · exact .single (by simp)
  · exact .head (by simp : cycle3Digraph.Adj 2 0) (.single (by simp))
  · exact .refl

/-- `cycle3Digraph` is not symmetric (`¬ cycle3Digraph.Adj 1 0`). -/
theorem cycle3Digraph_not_symmetric : ¬ cycle3Digraph.Adj 1 0 := by
  simp

/-- `cycle3Digraph` has diameter at most `2`. -/
theorem cycle3Digraph_diam_le : cycle3Digraph.diam ≤ 2 := by
  have hsc := cycle3Digraph_stronglyConnected
  rw [hsc.diam_le_iff]
  have h01 : cycle3Digraph.dist 0 1 ≤ 1 := hsc.dist_le_of_adj (by simp)
  have h12 : cycle3Digraph.dist 1 2 ≤ 1 := hsc.dist_le_of_adj (by simp)
  have h20 : cycle3Digraph.dist 2 0 ≤ 1 := hsc.dist_le_of_adj (by simp)
  intro u v
  fin_cases u <;> fin_cases v
  · simp
  · exact h01.trans (by decide)
  · exact (hsc.dist_triangle 0 1 2).trans (by omega)
  · exact (hsc.dist_triangle 1 2 0).trans (by omega)
  · simp
  · exact h12.trans (by decide)
  · exact h20.trans (by decide)
  · exact (hsc.dist_triangle 2 0 1).trans (by omega)
  · simp

end Cycle3Digraph

/-! ### Quadratic Smoothness, Consensus Rounding, and `Alg4Exec` Helpers -/

section Helpers

private lemma quad_isLocalSmoothStronglyConvex {w c : ℝ} (hw : 0 < w)
    (f g : ℝ → ℝ) (hf : ∀ x : ℝ, f x = (w / 2) * (x - c) ^ 2)
    (hg : ∀ x : ℝ, g x = w * (x - c)) :
    IsLocalSmoothStronglyConvex w w f g := by
  have hfeq : f = fun x : ℝ ↦ (w / 2) * (x - c) ^ 2 := funext hf
  have hgeq : g = fun x : ℝ ↦ w * (x - c) := funext hg
  subst hfeq hgeq
  rw [isLocalSmoothStronglyConvex_real_iff]
  refine ⟨hw, hw, ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [strongConvexOn_iff_convex]
    have hsub : (fun x : ℝ ↦ (w / 2) * (x - c) ^ 2 - w / 2 * ‖x‖ ^ 2) =
        fun x : ℝ ↦ -(w * c) * x + (w / 2) * c ^ 2 := by
      ext x
      rw [Real.norm_eq_abs, sq_abs]
      ring
    rw [hsub]
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hl : -(w * c) * (a * x + b * y) + w / 2 * c ^ 2 =
        a * (-(w * c) * x + w / 2 * c ^ 2) + b * (-(w * c) * y + w / 2 * c ^ 2) := by
      calc
        -(w * c) * (a * x + b * y) + w / 2 * c ^ 2
            = -(w * c) * (a * x + b * y) + (a + b) * (w / 2 * c ^ 2) := by rw [hab, one_mul]
        _ = a * (-(w * c) * x + w / 2 * c ^ 2) + b * (-(w * c) * y + w / 2 * c ^ 2) := by ring
    exact le_of_eq hl
  · have h1 : HasDerivAt (fun x : ℝ ↦ x - c) 1 x := (hasDerivAt_id x).sub_const c
    have h2 : HasDerivAt (fun x : ℝ ↦ (x - c) ^ 2) (2 * (x - c) ^ 1 * 1) x := h1.pow 2
    refine (h2.const_mul (w / 2)).congr_deriv ?_
    ring
  · have heq : w * (x - c) - w * (y - c) = w * (x - y) := by ring
    rw [heq, abs_mul, abs_of_pos hw]

private lemma quantizedConsensusRun_m_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {Δ : ℝ} {ρ : V → ℝ} (r : QuantizedConsensusRun G D Δ ρ) (i : V) :
    ((r.traj r.steps).m i : ℝ) ≤ (1 / (Fintype.card V : ℝ)) * ∑ u : V, ρ u ∧
      (1 / (Fintype.card V : ℝ)) * ∑ u : V, ρ u ≤ ((r.traj r.steps).m i : ℝ) + 1 := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero r.steps_mod
  have hk_pos : 0 < k := by
    have := r.steps_pos; rw [hk] at this; exact Nat.pos_of_mul_pos_left this
  let k0 := k - 1
  have hr_eq : r.steps = (k0 + 1) * D := by
    rw [hk]; have : k = k0 + 1 := by omega
    rw [this, mul_comm]
  have hstep : ∀ t, t < D →
      QuantizedConsensusStep G D (k0 * D + t) (r.traj (k0 * D + t)) (r.traj (k0 * D + t + 1)) :=
    fun t ht ↦ r.step_valid (k0 * D + t) (by rw [hr_eq]; nlinarith)
  have hcons := epoch_end_consensus hG hD hDiam k0 hstep i
  have hstop := r.stop_cond i
  rw [hr_eq] at hstop
  set mVal := (r.traj ((k0 + 1) * D)).m i
  set MVal := (r.traj ((k0 + 1) * D)).M i
  have hM_le : MVal ≤ mVal + 1 := by omega
  obtain ⟨hz_pos, hy_sum, hz_sum⟩ := r.mass_invariants (k0 * D) (by rw [hr_eq]; nlinarith)
  have hbounds : ∀ u : V,
      (mVal : ℝ) * ((r.traj (k0 * D)).z u : ℝ) ≤ (r.traj (k0 * D)).y u ∧
      (r.traj (k0 * D)).y u ≤ ((mVal + 1 : ℤ) : ℝ) * ((r.traj (k0 * D)).z u : ℝ) := by
    intro u
    have hz_u : (0 : ℝ) < ((r.traj (k0 * D)).z u : ℝ) := Nat.cast_pos.mpr (hz_pos u)
    have hm_u : mVal ≤ ⌊(r.traj (k0 * D)).y u / ((r.traj (k0 * D)).z u : ℝ)⌋ := by
      rw [hcons.2]
      exact Finset.inf'_le (fun v ↦ ⌊(r.traj (k0 * D)).y v / ((r.traj (k0 * D)).z v : ℝ)⌋)
        (Finset.mem_univ u)
    have hM_u : ⌈(r.traj (k0 * D)).y u / ((r.traj (k0 * D)).z u : ℝ)⌉ ≤ MVal := by
      rw [hcons.1]
      exact Finset.le_sup' (fun v ↦ ⌈(r.traj (k0 * D)).y v / ((r.traj (k0 * D)).z v : ℝ)⌉)
        (Finset.mem_univ u)
    exact ⟨(le_div_iff₀ hz_u).mp ((Int.cast_le.mpr hm_u).trans (Int.floor_le _)),
      (div_le_iff₀ hz_u).mp (Int.ceil_le.mp (hM_u.trans hM_le))⟩
  have hsum_lo : (mVal : ℝ) * (∑ u : V, ((r.traj (k0 * D)).z u : ℝ)) ≤
      ∑ u : V, (r.traj (k0 * D)).y u := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ ↦ (hbounds u).1
  have hsum_hi : ∑ u : V, (r.traj (k0 * D)).y u ≤
      ((mVal + 1 : ℤ) : ℝ) * (∑ u : V, ((r.traj (k0 * D)).z u : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ ↦ (hbounds u).2
  have hz_sumR : (∑ u : V, ((r.traj (k0 * D)).z u : ℝ)) = 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast hz_sum
  rw [hz_sumR, hy_sum] at hsum_lo hsum_hi
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h2n_pos : (0 : ℝ) < 2 * (Fintype.card V : ℝ) := by positivity
  rw [show (r.traj r.steps).m i = mVal from by rw [hr_eq]]
  refine ⟨?_, ?_⟩
  · have hdiv := (le_div_iff₀ h2n_pos).mpr hsum_lo
    convert hdiv using 1; field_simp [hn_pos.ne']
  · have hsum_hi' : 2 * ∑ u : V, ρ u ≤ ((mVal : ℝ) + 1) * (2 * Fintype.card V) := by
      push_cast at hsum_hi; exact hsum_hi
    have hdiv := (div_le_iff₀ h2n_pos).mpr hsum_hi'
    convert hdiv using 1; field_simp [hn_pos.ne']

private lemma quantizedConsensusOutputs_eq_const_of_Ioo {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D)
    (hDiam : G.diam ≤ D) {Δ : ℝ} {ρ xNext : V → ℝ}
    (hout : QuantizedConsensusOutputs G D Δ ρ xNext) {m : ℤ}
    (hlo : (m : ℝ) < (1 / (Fintype.card V : ℝ)) * ∑ u : V, ρ u)
    (hhi : (1 / (Fintype.card V : ℝ)) * ∑ u : V, ρ u < (m : ℝ) + 1) :
    xNext = fun _ ↦ (m : ℝ) * Δ := by
  rw [QuantizedConsensusOutputs_def] at hout
  obtain ⟨r, rfl⟩ := hout
  let v₀ : V := Classical.arbitrary V
  obtain ⟨hm_lo, hm_hi⟩ := quantizedConsensusRun_m_bounds hG hD hDiam r v₀
  have h1 : (r.traj r.steps).m v₀ < m + 1 := by exact_mod_cast hm_lo.trans_lt hhi
  have h2 : m < (r.traj r.steps).m v₀ + 1 := by exact_mod_cast hlo.trans_le hm_hi
  have hm_eq : (r.traj r.steps).m v₀ = m := by omega
  ext i
  rw [r.out_eq hG hD hDiam i v₀, QuantizedConsensusRun.out_def, hm_eq]

private lemma two_mul_alg4Quant_div_int (useShifted : Bool) (N : ℕ) {b_q Δ : ℝ} (hΔ : Δ ≠ 0)
    (hm : ∃ m : ℤ, 2 * b_q = (m : ℝ) * Δ) (ξ : ℝ) :
    ∃ yi : ℤ, 2 * (alg4Quant useShifted N b_q ξ Δ / Δ) = (yi : ℝ) := by
  obtain ⟨m, hm⟩ := hm
  have hbq : 2 * (b_q / Δ) = (m : ℝ) := by
    calc
      2 * (b_q / Δ) = (2 * b_q) / Δ := by ring
      _ = ((m : ℝ) * Δ) / Δ := by rw [hm]
      _ = (m : ℝ) := mul_div_cancel_right₀ _ hΔ
  cases useShifted
  · refine ⟨m + 2 * max (-(N : ℤ)) (min (N : ℤ) ⌊ξ / Δ⌋) + 1, ?_⟩
    simp only [alg4Quant_false, finiteMidRiseQuant_apply]
    push_cast; field_simp [hΔ]; linarith [hbq]
  · refine ⟨m + 2 * max (-(N : ℤ) - 1) (min (N : ℤ) ⌊(ξ - b_q) / Δ⌋) + 1, ?_⟩
    simp only [alg4Quant_true, shiftedMidRiseQuant_apply]
    push_cast; field_simp [hΔ]; linarith [hbq]

private lemma exists_alg4Exec_two {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    (N : ℕ) (useShifted : Bool) (α : ℝ) {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (f g : V → ℝ → ℝ) (εs1 εs2 : ℝ) (x₀ : V → ℝ) :
    Nonempty (Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 2 2 x₀) := by
  let Inv (s : Alg4State V) : Prop := 0 < s.Δ ∧ ∃ m : ℤ, 2 * s.b_q = (m : ℝ) * s.Δ
  let stepPair : (p : { s : Alg4State V // Inv s }) →
      { s' : Alg4State V // Inv s' ∧ Alg4Step G D N useShifted α f g εs1 εs2 2 2 p.1 s' } := by
    intro ⟨s, hsΔ, hsb⟩
    classical
    by_cases hterm : s.terminated = true
    · exact ⟨s, ⟨hsΔ, hsb⟩, (Alg4Step_iff_of_terminated hterm).mpr rfl⟩
    · have hfalse : s.terminated = false := Bool.eq_false_iff.mpr hterm
      let r := Classical.choice (exists_quantizedConsensusRun hG hD hDiam s.Δ
        fun i ↦ two_mul_alg4Quant_div_int useShifted N hsΔ.ne' hsb (alg1GradStep α g s.x i))
      let xNext := r.out
      let v₀ : V := Classical.arbitrary V
      have hout : QuantizedConsensusOutputs G D s.Δ
          (fun i ↦ alg4Quant useShifted N s.b_q (alg1GradStep α g s.x i) s.Δ / s.Δ) xNext :=
        (QuantizedConsensusOutputs_def _ _ _ _ _).mpr ⟨r, rfl⟩
      have hx_v0 : xNext v₀ = ((r.traj r.steps).m v₀ : ℝ) * s.Δ := r.out_def v₀
      by_cases hconv : ∀ i : V, xNext i = s.x i
      · by_cases hstop : ∀ i : V,
            |f i (s.prevConv i) - f i (xNext i)| ≤ εs1 ∧ |g i (xNext i)| ≤ εs2
        · refine ⟨⟨xNext, s.b_q, s.Δ, s.nuIn, s.nuOut, s.nuTotal + 1, xNext, true⟩,
            ⟨hsΔ, hsb⟩, ?_⟩
          rw [Alg4Step_iff_of_not_terminated hfalse]
          refine ⟨xNext, hout, ?_⟩
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hconv hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd hstop hn]
        · by_cases hzoom : xNext v₀ ≥ s.b_q + (N : ℝ) * s.Δ ∨ xNext v₀ < s.b_q - (N : ℝ) * s.Δ
          · refine ⟨⟨xNext, xNext v₀, 2 * s.Δ, s.nuIn, s.nuOut + 1, s.nuTotal + 1, xNext, false⟩,
              ⟨by linarith, (r.traj r.steps).m v₀, by rw [hx_v0]; ring⟩, ?_⟩
            rw [Alg4Step_iff_of_not_terminated hfalse]
            refine ⟨xNext, hout, ?_⟩
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd hconv hn,
              ite_eq_right_iff.mpr fun hp ↦ absurd hp hstop,
              ite_eq_left_iff.mpr fun hn ↦ absurd hzoom hn]
          · refine ⟨⟨xNext, xNext v₀, s.Δ / 2, s.nuIn + 1, s.nuOut, s.nuTotal + 1, xNext, false⟩,
              ⟨by linarith, 4 * (r.traj r.steps).m v₀, by rw [hx_v0]; push_cast; ring⟩, ?_⟩
            rw [Alg4Step_iff_of_not_terminated hfalse]
            refine ⟨xNext, hout, ?_⟩
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd hconv hn,
              ite_eq_right_iff.mpr fun hp ↦ absurd hp hstop,
              ite_eq_right_iff.mpr fun hp ↦ absurd hp hzoom]
      · refine ⟨⟨xNext, s.b_q, s.Δ, s.nuIn, s.nuOut, s.nuTotal, s.prevConv, false⟩,
          ⟨hsΔ, hsb⟩, ?_⟩
        rw [Alg4Step_iff_of_not_terminated hfalse]
        refine ⟨xNext, hout, ?_⟩
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hconv]
  let seq : ℕ → { s : Alg4State V // Inv s } :=
    Nat.rec ⟨initAlg4State x₀ Δ₀, by rw [initAlg4State_def]; exact hΔ₀,
      0, by rw [initAlg4State_def]; simp⟩ fun _ p ↦ ⟨(stepPair p).1, (stepPair p).2.1⟩
  exact ⟨⟨fun k ↦ (seq k).1, rfl, fun k ↦ (stepPair (seq k)).2.2⟩⟩

private lemma alg4Quant_zero_sat_hi (useShifted : Bool) {ξ Δ : ℝ} (hΔ : 0 < Δ)
    (hξ : 3 * Δ ≤ ξ) : alg4Quant useShifted 3 0 ξ Δ = 7 * Δ / 2 := by
  cases useShifted
  · rw [alg4Quant_false, finiteMidRiseQuant_zero_eq_shifted hΔ (by linarith),
      shiftedMidRiseQuant_three_eq_piecewise hΔ]
    split_ifs <;> linarith
  · rw [alg4Quant_true, shiftedMidRiseQuant_three_eq_piecewise hΔ]
    split_ifs <;> linarith

end Helpers

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

/-- **Standing-hypothesis non-vacuity for Algorithm 4**: all assumptions of Problems `P1–P3`,
Assumptions 1–3, heterogeneous smooth strongly convex local costs, rational nonnegative initial
points `x₀ i ∈ ℚ_{≥ 0}`, `0 < Δ₀`, `1 < cin`, `1 < cout`, `0 < α ≤ 2n/(μ+L)`, and existence
of `Alg4Exec` traces (for both quantizer modes) are jointly inhabited on the non-symmetric
strongly connected digraph `cycle3Digraph`. -/
theorem alg4_standing_hypotheses_nonvacuity :
    ∃ (D N : ℕ) (f g : Fin 3 → ℝ → ℝ) (μ_i L_i : Fin 3 → ℝ)
      (xStar α Δ₀ εs1 εs2 cin cout : ℝ) (x₀_q : Fin 3 → ℚ),
      cycle3Digraph.IsStronglyConnected ∧
      ¬ cycle3Digraph.Adj 1 0 ∧
      0 < D ∧ cycle3Digraph.diam ≤ D ∧ 0 < N ∧
      (∀ i : Fin 3, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i)) ∧
      (f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 0 ≠ f 2) ∧
      (μ_i 0 ≠ μ_i 1 ∧ μ_i 1 ≠ μ_i 2 ∧ μ_i 0 ≠ μ_i 2) ∧
      IsMinOn (globalCost f) Set.univ xStar ∧ 0 < xStar ∧
      (∀ i : Fin 3, 0 ≤ x₀_q i) ∧
      0 < Δ₀ ∧ 1 < cin ∧ 1 < cout ∧
      0 < α ∧
      α ≤ 2 * (Fintype.card (Fin 3) : ℝ) /
        (Finset.univ.inf' Finset.univ_nonempty μ_i + ∑ i : Fin 3, L_i i) ∧
      0 < εs1 ∧ 0 < εs2 ∧
      ∀ useShifted : Bool,
        Nonempty (Alg4Exec cycle3Digraph D N useShifted α Δ₀ f g εs1 εs2 cin cout
          (fun i ↦ (x₀_q i : ℝ))) := by
  let w : Fin 3 → ℝ := ![(1 : ℝ), 2, 3]
  let c : Fin 3 → ℝ := ![(-10 : ℝ), 20, 0]
  let f : Fin 3 → ℝ → ℝ := fun i x ↦ (w i / 2) * (x - c i) ^ 2
  let g : Fin 3 → ℝ → ℝ := fun i x ↦ w i * (x - c i)
  let x₀_q : Fin 3 → ℚ := ![(0 : ℚ), 1, 2]
  refine ⟨2, 3, f, g, w, w, 5, 1 / 2, 1, 1 / 1000, 1 / 1000, 2, 2, x₀_q,
    cycle3Digraph_stronglyConnected, cycle3Digraph_not_symmetric, by norm_num,
    cycle3Digraph_diam_le, by norm_num, ?_, ?_, ?_, ?_, by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
  · intro i
    fin_cases i
    · exact quad_isLocalSmoothStronglyConvex (by dsimp [w]; norm_num)
        (f 0) (g 0) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · exact quad_isLocalSmoothStronglyConvex (by dsimp [w]; norm_num)
        (f 1) (g 1) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · exact quad_isLocalSmoothStronglyConvex (by dsimp [w]; norm_num)
        (f 2) (g 2) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have h0 := congrFun h 0 <;> norm_num [f, w, c] at h0
  · refine ⟨?_, ?_, ?_⟩ <;> norm_num [w]
  · intro x _
    change globalCost f 5 ≤ globalCost f x
    simp only [globalCost_apply, Fin.sum_univ_three, f, w, c]
    norm_num
    nlinarith [sq_nonneg (x - 5)]
  · intro i
    fin_cases i <;> norm_num [x₀_q]
  · have hμ : Finset.univ.inf' Finset.univ_nonempty w = 1 := by
      refine le_antisymm (Finset.inf'_le w (Finset.mem_univ 0)) ?_
      refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [w]
    have hL : ∑ i : Fin 3, w i = 6 := by rw [Fin.sum_univ_three]; norm_num [w]
    rw [hμ, hL, Fintype.card_fin]
    norm_num
  · intro useShifted
    exact exists_alg4Exec_two cycle3Digraph_stronglyConnected (by norm_num) cycle3Digraph_diam_le
      3 useShifted (1 / 2) (by norm_num) f g (1 / 1000) (1 / 1000) (fun i ↦ (x₀_q i : ℝ))

end NonVacuity

/-! ### Disproof of Proposition 1 (`zoom_out_locate_solution`) -/

section Prop1Disproof

/-- Heterogeneous local costs `f_i(x) = (1/2) (x - c_i)^2` with `c = (-20, 50, 0)` (`x^* = 10`)
used to refute Proposition 1 (`zoom_out_locate_solution`) and demonstrate zoom-in trapping. -/
noncomputable def prop1Cost (i : Fin 3) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x - ![-20, 50, 0] i) ^ 2

/-- Definitional unfolding of `prop1Cost`. -/
theorem prop1Cost_def (i : Fin 3) (x : ℝ) :
    prop1Cost i x = (1 / 2 : ℝ) * (x - ![-20, 50, 0] i) ^ 2 := by
  unfold prop1Cost; rfl

/-- Evaluation formula for `prop1Cost`. -/
@[simp, grind =]
theorem prop1Cost_apply (i : Fin 3) (x : ℝ) :
    prop1Cost i x = (1 / 2 : ℝ) * (x - ![-20, 50, 0] i) ^ 2 :=
  prop1Cost_def i x

/-- Local gradients `g_i(x) = x - c_i` for `prop1Cost`. -/
noncomputable def prop1Grad (i : Fin 3) (x : ℝ) : ℝ :=
  x - ![-20, 50, 0] i

/-- Definitional unfolding of `prop1Grad`. -/
theorem prop1Grad_def (i : Fin 3) (x : ℝ) :
    prop1Grad i x = x - ![-20, 50, 0] i := by
  unfold prop1Grad; rfl

/-- Evaluation formula for `prop1Grad`. -/
@[simp, grind =]
theorem prop1Grad_apply (i : Fin 3) (x : ℝ) :
    prop1Grad i x = x - ![-20, 50, 0] i :=
  prop1Grad_def i x

private lemma prop1_avg_rho_bounds (useShifted : Bool) {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    (0 : ℝ) < (1 / (Fintype.card (Fin 3) : ℝ)) * ∑ i : Fin 3,
      (alg4Quant useShifted 3 0 (alg1GradStep 1 prop1Grad (fun _ ↦ 0) i) Δ / Δ) ∧
      (1 / (Fintype.card (Fin 3) : ℝ)) * ∑ i : Fin 3,
        (alg4Quant useShifted 3 0 (alg1GradStep 1 prop1Grad (fun _ ↦ 0) i) Δ / Δ) < 1 := by
  have h1 : alg4Quant useShifted 3 0 (alg1GradStep 1 prop1Grad (fun _ ↦ 0) 1) Δ = 7 * Δ / 2 := by
    rw [show alg1GradStep 1 prop1Grad (fun _ ↦ 0) 1 = 50 by simp]
    exact alg4Quant_zero_sat_hi useShifted hΔ (by linarith)
  have h2 : alg4Quant useShifted 3 0 (alg1GradStep 1 prop1Grad (fun _ ↦ 0) 2) Δ = Δ / 2 := by
    have hval : alg1GradStep 1 prop1Grad (fun _ ↦ 0) 2 = 0 := by simp
    rw [hval]
    cases useShifted
    · rw [alg4Quant_false, finiteMidRiseQuant_zero_eq_shifted hΔ (by norm_num),
        shiftedMidRiseQuant_three_eq_piecewise hΔ]
      split_ifs <;> linarith
    · rw [alg4Quant_true, shiftedMidRiseQuant_three_eq_piecewise hΔ]
      split_ifs <;> linarith
  have h0val : alg1GradStep 1 prop1Grad (fun _ ↦ 0) 0 = -20 := by simp
  cases useShifted
  · have h0 : alg4Quant false 3 0 (-20) Δ = -(5 * Δ / 2) := by
      rw [alg4Quant_false, finiteMidRiseQuant_apply]
      have hdiv : (-20 : ℝ) / Δ < ((-3 : ℤ) : ℝ) := by
        rw [div_lt_iff₀ hΔ]; norm_num; linarith
      have hfl : ⌊(-20 : ℝ) / Δ⌋ < -3 := Int.floor_lt.mpr hdiv
      have hmax : max (-((3 : ℕ) : ℤ)) (min ((3 : ℕ) : ℤ) ⌊(-20 : ℝ) / Δ⌋) = -3 := by omega
      rw [hmax]; norm_num; ring
    rw [Fintype.card_fin, Fin.sum_univ_three, h0val, h0, h1, h2]
    field_simp [hΔ.ne']; norm_num
  · have h0 : alg4Quant true 3 0 (-20) Δ = -(7 * Δ / 2) := by
      rw [alg4Quant_true, shiftedMidRiseQuant_three_eq_piecewise hΔ]
      split_ifs <;> linarith
    rw [Fintype.card_fin, Fin.sum_univ_three, h0val, h0, h1, h2]
    field_simp [hΔ.ne']; norm_num

private lemma prop1_not_stop_not_zoom (k : ℕ) :
    (¬ ∀ i : Fin 3,
      |prop1Cost i 0 - prop1Cost i 0| ≤ (1 / 1000 : ℝ) ∧ |prop1Grad i 0| ≤ (1 / 1000 : ℝ)) ∧
    ¬ ((0 : ℝ) ≥ 0 + ((3 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k ∨
        (0 : ℝ) < 0 - ((3 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := (h 0).2
    simp only [prop1Grad_apply, Matrix.cons_val_zero, sub_neg_eq_add, zero_add] at h0
    norm_num at h0
  · push Not; exact ⟨by positivity, by norm_num⟩

private lemma prop1_state_invariant (useShifted : Bool)
    (e : Alg4Exec cycle3Digraph 2 3 useShifted 1 1 prop1Cost prop1Grad
      (1 / 1000) (1 / 1000) (4 / 3) 2 (fun _ ↦ 0)) (k : ℕ) :
    e.state k = ⟨fun _ ↦ 0, 0, (3 / 4 : ℝ) ^ k, k, 0, k, fun _ ↦ 0, false⟩ := by
  induction k with
  | zero => rw [e.init_eq, initAlg4State_def]; simp
  | succ k ih =>
    have hstep := e.step_valid k
    rw [ih, Alg4Step_iff_of_not_terminated rfl] at hstep
    rcases hstep with ⟨xNext, hout, hbr⟩
    have hΔpos : (0 : ℝ) < (3 / 4 : ℝ) ^ k := by positivity
    have hΔle1 : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨hlo, hhi⟩ := prop1_avg_rho_bounds useShifted hΔpos hΔle1
    have hxNext : xNext = fun _ ↦ 0 := by
      simpa using quantizedConsensusOutputs_eq_const_of_Ioo cycle3Digraph_stronglyConnected
        (by norm_num) cycle3Digraph_diam_le hout (m := 0) (by simpa using hlo) (by simpa using hhi)
    subst hxNext
    obtain ⟨hstop, hzoom⟩ := prop1_not_stop_not_zoom k
    have hconv : ∀ i : Fin 3, (0 : ℝ) = 0 := fun _ ↦ rfl
    dsimp only at hbr
    rw [ite_eq_left_of_eq_true _ _ (eq_true hconv), ite_eq_right_of_eq_false _ _ (eq_false hstop),
      ite_eq_right_of_eq_false _ _ (eq_false hzoom)] at hbr
    rw [hbr]; congr 1; rw [pow_succ]; ring

private lemma prop1_exists_exec (useShifted : Bool) :
    Nonempty (Alg4Exec cycle3Digraph 2 3 useShifted 1 1 prop1Cost prop1Grad
      (1 / 1000) (1 / 1000) (4 / 3) 2 (fun _ ↦ 0)) := by
  let st : ℕ → Alg4State (Fin 3) := fun k ↦
    ⟨fun _ ↦ 0, 0, (3 / 4 : ℝ) ^ k, k, 0, k, fun _ ↦ 0, false⟩
  refine ⟨⟨st, by rw [initAlg4State_def]; simp [st], fun k ↦ ?_⟩⟩
  rw [Alg4Step_iff_of_not_terminated rfl]
  have hΔpos : (0 : ℝ) < (3 / 4 : ℝ) ^ k := by positivity
  have hΔle1 : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨r⟩ := exists_quantizedConsensusRun cycle3Digraph_stronglyConnected (by norm_num)
    cycle3Digraph_diam_le ((3 / 4 : ℝ) ^ k) fun i ↦
      two_mul_alg4Quant_div_int useShifted 3 (b_q := 0) hΔpos.ne' ⟨0, by ring⟩
        (alg1GradStep 1 prop1Grad (fun _ ↦ 0) i)
  have hout : QuantizedConsensusOutputs cycle3Digraph 2 ((3 / 4 : ℝ) ^ k)
      (fun i ↦ alg4Quant useShifted 3 0 (alg1GradStep 1 prop1Grad (fun _ ↦ 0) i)
        ((3 / 4 : ℝ) ^ k) / (3 / 4 : ℝ) ^ k) r.out :=
    (QuantizedConsensusOutputs_def _ _ _ _ _).mpr ⟨r, rfl⟩
  obtain ⟨hlo, hhi⟩ := prop1_avg_rho_bounds useShifted hΔpos hΔle1
  have hr_eq : r.out = fun _ ↦ 0 := by
    simpa using quantizedConsensusOutputs_eq_const_of_Ioo cycle3Digraph_stronglyConnected
      (by norm_num) cycle3Digraph_diam_le hout (m := 0) (by simpa using hlo) (by simpa using hhi)
  refine ⟨fun _ ↦ 0, by rwa [← hr_eq], ?_⟩
  obtain ⟨hstop, hzoom⟩ := prop1_not_stop_not_zoom k
  have hconv : ∀ i : Fin 3, (0 : ℝ) = 0 := fun _ ↦ rfl
  dsimp only [st]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hconv), ite_eq_right_of_eq_false _ _ (eq_false hstop),
    ite_eq_right_of_eq_false _ _ (eq_false hzoom)]
  congr 1; rw [pow_succ]; ring

/-- **Disproof of Proposition 1 (`zoom_out_locate_solution`, `main.tex:1279-1286`)**:
on `cycle3Digraph` (`n = 3`, `D = 2`) with `c = (-20, 50, 0)` (`x^* = 10 ∉ (-3, 3)`),
`x₀ = 0`, `α = 1 ∈ (0, 3/2]`, `N = 3`, `Δ₀ = 1`, `cout = 2`, `cin = 4/3`, for both
`useShifted = true` (`shiftedMidRiseQuant 3`) and `useShifted = false` (`finiteMidRiseQuant 3`),
every standing assumption holds and an `Alg4Exec` trace exists, yet along **every** execution
`e` and at **every** step `k : ℕ`, `e.x k = 0`, `e.bq k = 0`, `e.Δ k = (3/4)^k`, `nuOut = 0`,
`terminated = false`, and `x^* ∉ (e.bq k - 3 * e.Δ k, e.bq k + 3 * e.Δ k)`. -/
theorem zoom_out_locate_solution_disproof (useShifted : Bool) :
    cycle3Digraph.IsStronglyConnected ∧
    ¬ cycle3Digraph.Adj 1 0 ∧
    cycle3Digraph.diam ≤ 2 ∧
    (∀ i : Fin 3, IsLocalSmoothStronglyConvex 1 1 (prop1Cost i) (prop1Grad i)) ∧
    IsMinOn (globalCost prop1Cost) Set.univ (10 : ℝ) ∧
    (0 : ℝ) < 10 ∧
    (10 : ℝ) ∉ Set.Ioo (0 - (3 : ℝ) * 1) (0 + (3 : ℝ) * 1) ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 2 * 3 / (1 + 3) ∧
    Nonempty (Alg4Exec cycle3Digraph 2 3 useShifted 1 1 prop1Cost prop1Grad
      (1 / 1000) (1 / 1000) (4 / 3) 2 (fun _ ↦ 0)) ∧
    (∀ (e : Alg4Exec cycle3Digraph 2 3 useShifted 1 1 prop1Cost prop1Grad
        (1 / 1000) (1 / 1000) (4 / 3) 2 (fun _ ↦ 0)) (k : ℕ),
      e.x k = (fun _ ↦ 0) ∧
      e.bq k = 0 ∧
      e.Δ k = (3 / 4 : ℝ) ^ k ∧
      (e.state k).nuOut = 0 ∧
      (e.state k).terminated = false ∧
      (10 : ℝ) ∉ Set.Ioo (e.bq k - 3 * e.Δ k) (e.bq k + 3 * e.Δ k)) ∧
    ¬ (∃ (e : Alg4Exec cycle3Digraph 2 3 useShifted 1 1 prop1Cost prop1Grad
          (1 / 1000) (1 / 1000) (4 / 3) 2 (fun _ ↦ 0)) (k : ℕ),
        (⌈(Real.log 10 - Real.log ((3 : ℝ) * 1)) / Real.log 2⌉ : ℝ) < (k : ℝ) ∧
        (10 : ℝ) ∈ Set.Ioo (e.bq k - 3 * e.Δ k) (e.bq k + 3 * e.Δ k)) := by
  have hloc : ∀ i : Fin 3, IsLocalSmoothStronglyConvex 1 1 (prop1Cost i) (prop1Grad i) := fun i ↦
    quad_isLocalSmoothStronglyConvex (c := ![-20, 50, 0] i) (by norm_num) (prop1Cost i)
      (prop1Grad i) (fun x ↦ by simp [prop1Cost_apply]) (fun x ↦ by simp [prop1Grad_apply])
  have hmin : IsMinOn (globalCost prop1Cost) Set.univ (10 : ℝ) := by
    intro x _
    change globalCost prop1Cost 10 ≤ globalCost prop1Cost x
    simp only [globalCost_apply, Fin.sum_univ_three, prop1Cost_apply]
    norm_num; nlinarith [sq_nonneg (x - 10)]
  have hforall : ∀ (e : Alg4Exec cycle3Digraph 2 3 useShifted 1 1 prop1Cost prop1Grad
      (1 / 1000) (1 / 1000) (4 / 3) 2 (fun _ ↦ 0)) (k : ℕ),
      e.x k = (fun _ ↦ 0) ∧ e.bq k = 0 ∧ e.Δ k = (3 / 4 : ℝ) ^ k ∧
      (e.state k).nuOut = 0 ∧ (e.state k).terminated = false ∧
      (10 : ℝ) ∉ Set.Ioo (e.bq k - 3 * e.Δ k) (e.bq k + 3 * e.Δ k) := by
    intro e k
    have hst := prop1_state_invariant useShifted e k
    have hΔle : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨by ext i; simp [Alg4Exec.x_apply, hst], by simp [Alg4Exec.bq_apply, hst],
      by simp [Alg4Exec.Δ_apply, hst], by simp [hst], by simp [hst], ?_⟩
    simp only [Alg4Exec.bq_apply, Alg4Exec.Δ_apply, hst, Set.mem_Ioo, not_and]
    intro _; linarith
  refine ⟨cycle3Digraph_stronglyConnected, cycle3Digraph_not_symmetric, cycle3Digraph_diam_le,
    hloc, hmin, by norm_num, by simp only [Set.mem_Ioo, not_and]; intro _; linarith,
    by norm_num, by norm_num, prop1_exists_exec useShifted, hforall, ?_⟩
  rintro ⟨e, k, _, hmem⟩
  exact (hforall e k).2.2.2.2.2 hmem

end Prop1Disproof

/-! ### Disproof of Theorem 3 (`converge_algor_4`) -/

section Thm3Disproof

/-- Heterogeneous local costs `f_i(x) = (1/2) (x - c_i)^2` with `c = (99, 100, 101)`
(`x^* = 100`) used to refute Theorem 3 (`converge_algor_4`). -/
noncomputable def thm3Cost (i : Fin 3) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x - ![99, 100, 101] i) ^ 2

/-- Definitional unfolding of `thm3Cost`. -/
theorem thm3Cost_def (i : Fin 3) (x : ℝ) :
    thm3Cost i x = (1 / 2 : ℝ) * (x - ![99, 100, 101] i) ^ 2 := by
  unfold thm3Cost; rfl

/-- Evaluation formula for `thm3Cost`. -/
@[simp, grind =]
theorem thm3Cost_apply (i : Fin 3) (x : ℝ) :
    thm3Cost i x = (1 / 2 : ℝ) * (x - ![99, 100, 101] i) ^ 2 :=
  thm3Cost_def i x

/-- Local gradients `g_i(x) = x - c_i` for `thm3Cost`. -/
noncomputable def thm3Grad (i : Fin 3) (x : ℝ) : ℝ :=
  x - ![99, 100, 101] i

/-- Definitional unfolding of `thm3Grad`. -/
theorem thm3Grad_def (i : Fin 3) (x : ℝ) :
    thm3Grad i x = x - ![99, 100, 101] i := by
  unfold thm3Grad; rfl

/-- Evaluation formula for `thm3Grad`. -/
@[simp, grind =]
theorem thm3Grad_apply (i : Fin 3) (x : ℝ) :
    thm3Grad i x = x - ![99, 100, 101] i :=
  thm3Grad_def i x

private lemma thm3_quant_sat_const (useShifted : Bool) {x0 : ℝ} {xNext : Fin 3 → ℝ}
    (hsat : ∀ i : Fin 3, 3 ≤ alg1GradStep (1 / 2) thm3Grad (fun _ ↦ x0) i)
    (hout : QuantizedConsensusOutputs cycle3Digraph 2 1
      (fun i ↦ alg4Quant useShifted 3 0 (alg1GradStep (1 / 2) thm3Grad (fun _ ↦ x0) i) 1 / 1)
      xNext) :
    xNext = fun _ ↦ 3 := by
  have hq : ∀ i : Fin 3,
      alg4Quant useShifted 3 0 (alg1GradStep (1 / 2) thm3Grad (fun _ ↦ x0) i) 1 / 1 = 7 / 2 := by
    intro i; rw [div_one]
    have hq1 := alg4Quant_zero_sat_hi useShifted
      (ξ := alg1GradStep (1 / 2) thm3Grad (fun _ ↦ x0) i) (Δ := 1)
      (by norm_num) (by linarith [hsat i])
    linarith
  have hsum : ∑ i : Fin 3,
      (alg4Quant useShifted 3 0 (alg1GradStep (1 / 2) thm3Grad (fun _ ↦ x0) i) 1 / 1) = 21 / 2 := by
    rw [Fin.sum_univ_three, hq 0, hq 1, hq 2]; norm_num
  simpa using quantizedConsensusOutputs_eq_const_of_Ioo cycle3Digraph_stronglyConnected
    (by norm_num) cycle3Digraph_diam_le hout (m := 3)
    (by rw [hsum, Fintype.card_fin]; norm_num)
    (by rw [hsum, Fintype.card_fin]; norm_num)

private lemma thm3_step0_and_step1 (useShifted : Bool)
    (e : Alg4Exec cycle3Digraph 2 3 useShifted (1 / 2) 1 thm3Cost thm3Grad
      (1 / 1000) (1 / 1000) 2 2 (fun _ ↦ 0)) :
    e.state 0 = ⟨fun _ ↦ 0, 0, 1, 0, 0, 0, fun _ ↦ 0, false⟩ ∧
    e.state 1 = ⟨fun _ ↦ 3, 0, 1, 0, 0, 0, fun _ ↦ 0, false⟩ ∧
    e.state 2 = ⟨fun _ ↦ 3, 3, 2, 0, 1, 1, fun _ ↦ 3, false⟩ := by
  have hs0 : e.state 0 = ⟨fun _ ↦ 0, 0, 1, 0, 0, 0, fun _ ↦ 0, false⟩ := by
    rw [e.init_eq, initAlg4State_def]
  have hs1 : e.state 1 = ⟨fun _ ↦ 3, 0, 1, 0, 0, 0, fun _ ↦ 0, false⟩ := by
    have hstep := e.step_valid 0
    rw [hs0, Alg4Step_iff_of_not_terminated rfl] at hstep
    rcases hstep with ⟨xNext, hout, hbr⟩
    have hxNext := thm3_quant_sat_const useShifted (x0 := 0)
      (fun i ↦ by fin_cases i <;> simp <;> norm_num) hout
    subst hxNext
    have hne : ¬ ∀ i : Fin 3, (3 : ℝ) = 0 := fun h ↦ by have := h 0; norm_num at this
    dsimp only at hbr
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hbr
    exact hbr
  have hs2 : e.state 2 = ⟨fun _ ↦ 3, 3, 2, 0, 1, 1, fun _ ↦ 3, false⟩ := by
    have hstep := e.step_valid 1
    rw [hs1, Alg4Step_iff_of_not_terminated rfl] at hstep
    rcases hstep with ⟨xNext, hout, hbr⟩
    have hxNext := thm3_quant_sat_const useShifted (x0 := 3)
      (fun i ↦ by fin_cases i <;> simp <;> norm_num) hout
    subst hxNext
    have hstop : ¬ ∀ i : Fin 3,
        |thm3Cost i 0 - thm3Cost i 3| ≤ (1 / 1000 : ℝ) ∧ |thm3Grad i 3| ≤ (1 / 1000 : ℝ) := by
      intro h; have h0 := (h 0).2
      simp only [thm3Grad_apply, Matrix.cons_val_zero] at h0; norm_num at h0
    have hzoom : (3 : ℝ) ≥ 0 + ((3 : ℕ) : ℝ) * 1 ∨ (3 : ℝ) < 0 - ((3 : ℕ) : ℝ) * 1 :=
      Or.inl (by norm_num)
    have hconv : ∀ i : Fin 3, (3 : ℝ) = 3 := fun _ ↦ rfl
    dsimp only at hbr
    rw [ite_eq_left_of_eq_true _ _ (eq_true hconv), ite_eq_right_of_eq_false _ _ (eq_false hstop),
      ite_eq_left_of_eq_true _ _ (eq_true hzoom)] at hbr
    rw [hbr]; norm_num
  exact ⟨hs0, hs1, hs2⟩

/-- **Disproof of Theorem 3 (`converge_algor_4`, `main.tex:1306-1321`)**:
on `cycle3Digraph` (`n = 3`, `D = 2`) with `c = (99, 100, 101)` (`x^* = 100`), `x₀ = 0`,
`α = 1/2 ∈ (0, 3/2]`, `N = 3`, `Δ₀ = 1`, `cout = 2`, `cin = 2`, `εs1 = εs2 = 1/1000`,
for both `useShifted = true` (`shiftedMidRiseQuant 3`) and `useShifted = false`
(`finiteMidRiseQuant 3`), all standing assumptions hold and `Nonempty (Alg4Exec ...)` holds, yet
along **every** execution `e`, the Theorem 3 bound fails at BOTH `k = 0` (`|e.xHat 1 - 100| = 97 >
262/3`) and `k = 1` (`|e.xHat 2 - 100| = 97 > 509/6` using `e.Δ 1 = 1` and `> 533/6` using
`e.Δ 2 = 2`). -/
theorem converge_algor_4_disproof (useShifted : Bool) :
    cycle3Digraph.IsStronglyConnected ∧
    ¬ cycle3Digraph.Adj 1 0 ∧
    cycle3Digraph.diam ≤ 2 ∧
    (∀ i : Fin 3, IsLocalSmoothStronglyConvex 1 1 (thm3Cost i) (thm3Grad i)) ∧
    IsMinOn (globalCost thm3Cost) Set.univ (100 : ℝ) ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 2 * 3 / (1 + 3) ∧
    Nonempty (Alg4Exec cycle3Digraph 2 3 useShifted (1 / 2) 1 thm3Cost thm3Grad
      (1 / 1000) (1 / 1000) 2 2 (fun _ ↦ 0)) ∧
    (∀ e : Alg4Exec cycle3Digraph 2 3 useShifted (1 / 2) 1 thm3Cost thm3Grad
        (1 / 1000) (1 / 1000) 2 2 (fun _ ↦ 0),
      (1 - (1 / 2 : ℝ) * 1 / 3) * |e.xHat 0 - 100| +
          (4 * (1 / 2 : ℝ) * 3 / 3 + 2) * e.Δ 0 < |e.xHat 1 - 100| ∧
      (1 - (1 / 2 : ℝ) * 1 / 3) * |e.xHat 1 - 100| +
          (4 * (1 / 2 : ℝ) * 3 / 3 + 2) * e.Δ 1 < |e.xHat 2 - 100| ∧
      (1 - (1 / 2 : ℝ) * 1 / 3) * |e.xHat 1 - 100| +
          (4 * (1 / 2 : ℝ) * 3 / 3 + 2) * e.Δ 2 < |e.xHat 2 - 100|) := by
  have hloc : ∀ i : Fin 3, IsLocalSmoothStronglyConvex 1 1 (thm3Cost i) (thm3Grad i) := fun i ↦
    quad_isLocalSmoothStronglyConvex (c := ![99, 100, 101] i) (by norm_num) (thm3Cost i)
      (thm3Grad i) (fun x ↦ by simp [thm3Cost_apply]) (fun x ↦ by simp [thm3Grad_apply])
  have hmin : IsMinOn (globalCost thm3Cost) Set.univ (100 : ℝ) := by
    intro x _
    change globalCost thm3Cost 100 ≤ globalCost thm3Cost x
    simp only [globalCost_apply, Fin.sum_univ_three, thm3Cost_apply]
    norm_num; nlinarith [sq_nonneg (x - 100)]
  refine ⟨cycle3Digraph_stronglyConnected, cycle3Digraph_not_symmetric, cycle3Digraph_diam_le,
    hloc, hmin, by norm_num, by norm_num, ?_, ?_⟩
  · exact exists_alg4Exec_two cycle3Digraph_stronglyConnected (by norm_num) cycle3Digraph_diam_le
      3 useShifted (1 / 2) (by norm_num) thm3Cost thm3Grad (1 / 1000) (1 / 1000) (fun _ ↦ 0)
  · intro e
    obtain ⟨hs0, hs1, hs2⟩ := thm3_step0_and_step1 useShifted e
    have hx0 : e.xHat 0 = 0 := by simp [Alg4Exec.xHat_apply, Alg4Exec.x_apply, hs0]
    have hx1 : e.xHat 1 = 3 := by simp [Alg4Exec.xHat_apply, Alg4Exec.x_apply, hs1]
    have hx2 : e.xHat 2 = 3 := by simp [Alg4Exec.xHat_apply, Alg4Exec.x_apply, hs2]
    have hΔ0 : e.Δ 0 = 1 := by simp [Alg4Exec.Δ_apply, hs0]
    have hΔ1 : e.Δ 1 = 1 := by simp [Alg4Exec.Δ_apply, hs1]
    have hΔ2 : e.Δ 2 = 2 := by simp [Alg4Exec.Δ_apply, hs2]
    rw [hx0, hx1, hx2, hΔ0, hΔ1, hΔ2]
    norm_num

/-- Additional counterexample witness for Theorem 3 (`main.tex:1306-1321`) with `cin = 4/3`: the
Proposition 1 zoom-in trap (`c = (-20, 50, 0)`, `α = 1`, `xStar = 10`) violates
`\eqref{linear_convergence_algor_4}` for **every** `k ≥ 3` (and in particular at `k = 8`). -/
theorem converge_algor_4_disproof_zoom_in_trap (useShifted : Bool)
    (e : Alg4Exec cycle3Digraph 2 3 useShifted 1 1 prop1Cost prop1Grad
      (1 / 1000) (1 / 1000) (4 / 3) 2 (fun _ ↦ 0))
    {k : ℕ} (hk : 3 ≤ k) :
    (1 - (1 : ℝ) * 1 / 3) * |e.xHat k - 10| +
      (4 * (1 : ℝ) * 3 / 3 + 2) * e.Δ k < |e.xHat (k + 1) - 10| := by
  have hstk := prop1_state_invariant useShifted e k
  have hstk1 := prop1_state_invariant useShifted e (k + 1)
  have hxk : e.xHat k = 0 := by simp [Alg4Exec.xHat_apply, Alg4Exec.x_apply, hstk]
  have hxk1 : e.xHat (k + 1) = 0 := by simp [Alg4Exec.xHat_apply, Alg4Exec.x_apply, hstk1]
  have hΔk : e.Δ k = (3 / 4 : ℝ) ^ k := by simp [Alg4Exec.Δ_apply, hstk]
  have hpow : (3 / 4 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  rw [hxk, hxk1, hΔk]
  norm_num at hpow ⊢
  linarith

end Thm3Disproof

end Papers.arxiv_2504_16477
