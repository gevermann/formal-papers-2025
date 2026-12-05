module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Göbel, Dario Dennstädt, Lukas Lanza,
   Karl Worthmann, Thomas Berger, Tobias Damm, "On Model Predictive Funnel Control with
   Equilibrium Endpoint Constraints", arXiv:2505.20090, https://arxiv.org/abs/2505.20090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20090.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Feasibility, Stage-Cost Bounds, and Telescoping Descent

Formalizes the quadratic stage-cost bounds (`stageCost_nonneg`, `stageCost_ge_mul_norm_sq`),
Theorem 5 Step 1 non-emptiness of `feasibleSet` (`feasibleSet_nonempty_of_lt`), horizon nestedness
(`feasibleSet_sub_of_le`), cost-neutral horizon extension (`mpfcCost_horizon_extend`), telescoping
stage-cost summability (`telescoping_stageCost_sum_le`, `summable_stageCost_of_descent`), and
boundedness of optimized slope parameters (`parameter_bounded_of_descent`).
-/

namespace Papers.arxiv_2505_20090

open scoped InnerProductSpace
open MeasureTheory Set

public section

/-- Non-negativity of the quadratic stage cost `ℓ(y, u) = ⟨y, Q y⟩ + ⟨u, R u⟩` when `Q` and `R`
are positive semi-definite (Section 3.2, eq. `(5)`, and Lemma 6, line 547). -/
theorem stageCost_nonneg {m : ℕ} {Q R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (y u : StateVec m) :
    0 ≤ stageCost Q R y u := by
  have hQuad : ∀ (M : Matrix (Fin m) (Fin m) ℝ), M.PosSemidef →
      ∀ v : StateVec m, 0 ≤ inner ℝ v (M.toEuclideanLin v) := by
    intro M hM v
    let x : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm v.ofLp
    have h := hM.2 x
    simpa [x, Finsupp.sum_fintype, Matrix.toEuclideanLin,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm] using h
  rw [stageCost_apply]
  exact add_nonneg (hQuad Q hQ y) (hQuad R hR u)

/-- Coercive lower bound `q ‖y‖² ≤ ℓ(y, u)` when `⟨y, Q y⟩ ≥ q ‖y‖²` and `R` is positive
semi-definite (Theorem 8, Step 1, lines 593–597, and Step 2, lines 632–634). -/
theorem stageCost_ge_mul_norm_sq {m : ℕ} {Q R : Matrix (Fin m) (Fin m) ℝ} {q : ℝ}
    (hq : ∀ y : StateVec m, q * ‖y‖ ^ 2 ≤ inner ℝ y (Q.toEuclideanLin y))
    (hR : R.PosSemidef) (y u : StateVec m) :
    q * ‖y‖ ^ 2 ≤ stageCost Q R y u := by
  have hRu : 0 ≤ inner ℝ u (R.toEuclideanLin u) := by
    let x : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm u.ofLp
    have h := hR.2 x
    simpa [x, Finsupp.sum_fintype, Matrix.toEuclideanLin,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm] using h
  rw [stageCost_apply]
  linarith [hq y]

/-- **Theorem 5 (`lemma:FMPCAlgRecFeasible`), Step 1** (lines 425–455):
For any valid outer performance funnel `ψ` (either `ψ ≡ ∞` or `ψ ∈ C¹(ℝ_{≥ 0}; ℝ_{> 0})`),
prediction horizon `H > 0`, time `t̂ ≥ 0`, and state `ŷ ∈ ℝ^m` satisfying `‖ŷ‖ < ψ(t̂)`, the
feasible funnel parameter set `ℱ_H(t̂, ŷ)` is non-empty. -/
theorem feasibleSet_nonempty_of_lt {m : ℕ} {ψ : OuterFunnel} (hψ : IsValidOuterFunnel ψ)
    {H t_hat : ℝ} (hH : 0 < H) (ht : 0 ≤ t_hat) {y_hat : StateVec m}
    (hy : ψ.Lt ‖y_hat‖ t_hat) :
    (feasibleSet ψ H t_hat y_hat).Nonempty := by
  cases ψ with
  | none =>
    refine ⟨((‖y_hat‖ + 1) / H, H), ?_⟩
    rw [mem_feasibleSet_iff]
    have hnum : 0 < ‖y_hat‖ + 1 := by linarith [norm_nonneg y_hat]
    refine ⟨div_pos hnum hH, hH, le_rfl, ?_, fun _ _ => OuterFunnel.le_none _ _⟩
    rw [funnelBoundary_zero, div_mul_cancel₀ _ (ne_of_gt hH)]
    linarith
  | some ψ₀ =>
    rw [isValidOuterFunnel_some_iff] at hψ
    rcases hψ with ⟨hdiff, hcont_deriv, hpos⟩
    rw [OuterFunnel.lt_some] at hy
    have hy₀ : ‖y_hat‖ < ψ₀ t_hat := hy
    have hψ_pos : 0 < ψ₀ t_hat := hpos t_hat ht
    have hsub_nonneg : Icc t_hat (t_hat + H) ⊆ Ici 0 := fun s hs => le_trans ht hs.1
    have hIcc_ne : (Icc t_hat (t_hat + H)).Nonempty :=
      ⟨t_hat, left_mem_Icc.mpr (le_add_of_nonneg_right (le_of_lt hH))⟩
    have hcont_abs :
        ContinuousOn (fun s => |derivWithin ψ₀ (Ici 0) s|) (Icc t_hat (t_hat + H)) :=
      (hcont_deriv.mono hsub_nonneg).abs
    rcases isCompact_Icc.exists_isMaxOn hIcc_ne hcont_abs with ⟨s_max, _, hs_max⟩
    set M₁ : ℝ := max |derivWithin ψ₀ (Ici 0) s_max| 0 + 1
    have hM₁_pos : 0 < M₁ := by
      have : 0 ≤ max |derivWithin ψ₀ (Ici 0) s_max| 0 := le_max_right _ _
      linarith
    have hderiv_bound : ∀ s ∈ Icc t_hat (t_hat + H), |derivWithin ψ₀ (Ici 0) s| ≤ M₁ := by
      intro s hs
      have h1 : |derivWithin ψ₀ (Ici 0) s| ≤ |derivWithin ψ₀ (Ici 0) s_max| := hs_max hs
      have h2 : |derivWithin ψ₀ (Ici 0) s_max| ≤ max |derivWithin ψ₀ (Ici 0) s_max| 0 :=
        le_max_left _ _
      linarith
    set avg : ℝ := (ψ₀ t_hat + ‖y_hat‖) / 2
    have havg_pos : 0 < avg := by
      dsimp [avg]
      linarith [norm_nonneg y_hat]
    have hy_lt_avg : ‖y_hat‖ < avg := by
      dsimp [avg]
      linarith
    have havg_lt_ψ : avg < ψ₀ t_hat := by
      dsimp [avg]
      linarith
    set T_hat : ℝ := min (avg / M₁) H
    have hT_pos : 0 < T_hat := lt_min (div_pos havg_pos hM₁_pos) hH
    have hT_le_H : T_hat ≤ H := min_le_right _ _
    set c_hat : ℝ := avg / T_hat
    have hc_pos : 0 < c_hat := div_pos havg_pos hT_pos
    have hcT_eq : c_hat * T_hat = avg := div_mul_cancel₀ _ (ne_of_gt hT_pos)
    have hM₁_le_c : M₁ ≤ c_hat := by
      have hT_le : T_hat ≤ avg / M₁ := min_le_left _ _
      have hmul : T_hat * M₁ ≤ avg := (le_div_iff₀ hM₁_pos).mp hT_le
      exact (le_div_iff₀ hT_pos).mpr (by linarith)
    refine ⟨(c_hat, T_hat), ?_⟩
    rw [mem_feasibleSet_iff]
    refine ⟨hc_pos, hT_pos, hT_le_H, ?_, ?_⟩
    · rw [funnelBoundary_zero, hcT_eq]
      exact hy_lt_avg
    · intro τ hτ
      rw [OuterFunnel.le_some, funnelBoundary_apply]
      have hτ0 : 0 ≤ τ := hτ.1
      have hτT : τ < T_hat := hτ.2
      have hsub_uIcc : uIcc t_hat (t_hat + τ) ⊆ Icc t_hat (t_hat + H) := by
        rw [uIcc_of_le (by linarith)]
        intro s hs
        exact ⟨hs.1, by linarith [hs.2]⟩
      have hderiv_int :
          IntervalIntegrable (derivWithin ψ₀ (Ici 0)) volume t_hat (t_hat + τ) :=
        ((hcont_deriv.mono hsub_nonneg).mono hsub_uIcc).intervalIntegrable
      have hcont_uIcc : ContinuousOn ψ₀ (uIcc t_hat (t_hat + τ)) :=
        fun s hs => (hdiff s (hsub_nonneg (hsub_uIcc hs))).continuousWithinAt.mono
          (hsub_uIcc.trans hsub_nonneg)
      have hhasDeriv :
          ∀ s ∈ Ioo (min t_hat (t_hat + τ)) (max t_hat (t_hat + τ)),
            HasDerivWithinAt ψ₀ (derivWithin ψ₀ (Ici 0) s) (Ioi s) s := by
        intro s hs
        have hs_lt : t_hat < s := by
          rw [min_eq_left (by linarith)] at hs
          exact hs.1
        have hs_pos : 0 < s := lt_of_le_of_lt ht hs_lt
        exact (hdiff s hs_pos.le).hasDerivWithinAt.mono fun _ hx => hs_pos.le.trans hx.le
      have hftc :
          ∫ s in t_hat..(t_hat + τ), derivWithin ψ₀ (Ici 0) s = ψ₀ (t_hat + τ) - ψ₀ t_hat :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_uIcc hhasDeriv hderiv_int
      have hconst_int : IntervalIntegrable (fun _ : ℝ => -M₁) volume t_hat (t_hat + τ) :=
        intervalIntegrable_const
      have hint_mono :
          (∫ _ in t_hat..(t_hat + τ), (-M₁ : ℝ)) ≤
            ∫ s in t_hat..(t_hat + τ), derivWithin ψ₀ (Ici 0) s := by
        refine intervalIntegral.integral_mono_on (by linarith) hconst_int hderiv_int ?_
        intro s hs
        have hs' : s ∈ Icc t_hat (t_hat + H) := ⟨hs.1, by linarith [hs.2]⟩
        linarith [(abs_le.mp (hderiv_bound s hs')).1]
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hint_mono
      have hψ_lower : ψ₀ t_hat - M₁ * τ ≤ ψ₀ (t_hat + τ) := by linarith
      have hφ_eq : c_hat * (T_hat - τ) = avg - c_hat * τ := by
        calc c_hat * (T_hat - τ) = c_hat * T_hat - c_hat * τ := by ring
          _ = avg - c_hat * τ := by rw [hcT_eq]
      have hcτ : M₁ * τ ≤ c_hat * τ := mul_le_mul_of_nonneg_right hM₁_le_c hτ0
      linarith

/-- **Lemma 6 (`thm:boundedCosts`) Horizon Nestedness** (lines 518–519):
For `H₁ ≤ H₂`, `ℱ_{H₁}(t̂, ŷ) ⊆ ℱ_{H₂}(t̂, ŷ)`. -/
theorem feasibleSet_sub_of_le {m : ℕ} (ψ : OuterFunnel) {H₁ H₂ : ℝ} (hH : H₁ ≤ H₂)
    (t_hat : ℝ) (y_hat : StateVec m) :
    feasibleSet ψ H₁ t_hat y_hat ⊆ feasibleSet ψ H₂ t_hat y_hat := by
  intro p hp
  rw [mem_feasibleSet_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, le_trans hp.2.2.1 hH, hp.2.2.2⟩

/-- **Lemma 6 (`thm:boundedCosts`) Cost-Neutral Horizon Extension** (lines 520–523):
If a trajectory `(y, u)` stays at the equilibrium `(0, 0)` on `[H₁, H₂]` (`0 < T`, `H₁ ≤ H₂`),
extending the prediction horizon from `H₁` to `H₂` leaves the MPFC cost unchanged:
`J_{H₁}(ŷ, c, T) = J_{H₂}(ŷ, c, T)`. -/
theorem mpfcCost_horizon_extend {m : ℕ} {Q R : Matrix (Fin m) (Fin m) ℝ}
    {y u : ℝ → StateVec m} {H₁ H₂ c T : ℝ}
    (hT : 0 < T) (hH : H₁ ≤ H₂)
    (hint : IntervalIntegrable (fun τ => stageCost Q R (y τ) (u τ)) volume 0 H₁)
    (hzero : ∀ τ ∈ Icc H₁ H₂, y τ = 0 ∧ u τ = 0) :
    mpfcCost Q R y u H₁ c T = mpfcCost Q R y u H₂ c T := by
  rw [mpfcCost_of_pos Q R y u H₁ c hT, mpfcCost_of_pos Q R y u H₂ c hT]
  congr 1
  have htail_eq :
      EqOn (fun τ => stageCost Q R (y τ) (u τ)) (fun _ => (0 : ℝ)) (uIcc H₁ H₂) := by
    intro τ hτ
    rw [uIcc_of_le hH] at hτ
    rcases hzero τ hτ with ⟨hy0, hu0⟩
    simp [hy0, hu0]
  have htail_int :
      IntervalIntegrable (fun τ => stageCost Q R (y τ) (u τ)) volume H₁ H₂ :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr (htail_eq.symm.mono uIoc_subset_uIcc)
  have htail_val : (∫ τ in H₁..H₂, stageCost Q R (y τ) (u τ)) = 0 := by
    rw [intervalIntegral.integral_congr htail_eq, intervalIntegral.integral_const,
      smul_eq_mul, mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint htail_int, htail_val, add_zero]

/-- **Lemma 6 (`thm:boundedCosts`) Finite-Horizon Telescoping Bound** (lines 538–546):
Along any closed-loop sequence with stage costs `L_i ≥ 0` and cost values `J_i ≥ 0` satisfying
`L_i ≤ J_i - J_{i+1}` and `J_0 ≤ V̂`, partial sums satisfy `∑_{i=0}^{K-1} L_i ≤ J_0 ≤ V̂`. -/
theorem telescoping_stageCost_sum_le {L J : ℕ → ℝ} {V_hat : ℝ}
    (hJ_nonneg : ∀ i : ℕ, 0 ≤ J i)
    (hdescent : ∀ i : ℕ, L i ≤ J i - J (i + 1))
    (hinit : J 0 ≤ V_hat) (K : ℕ) :
    (∑ i ∈ Finset.range K, L i) ≤ V_hat := by
  have htel : (∑ i ∈ Finset.range K, L i) ≤ J 0 - J K := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [hdescent k]
  linarith [hJ_nonneg K]

/-- **Lemma 6 (`thm:boundedCosts`) Closed-Loop Cost Convergence** (lines 547–549):
Any non-negative stage cost sequence `L_i` satisfying the telescoping descent `L_i ≤ J_i - J_{i+1}`
with `0 ≤ J_i` and `J_0 ≤ V̂` is summable and satisfies `∑' i, L_i ≤ V̂`. -/
theorem summable_stageCost_of_descent {L J : ℕ → ℝ} {V_hat : ℝ}
    (hL_nonneg : ∀ i : ℕ, 0 ≤ L i)
    (hJ_nonneg : ∀ i : ℕ, 0 ≤ J i)
    (hdescent : ∀ i : ℕ, L i ≤ J i - J (i + 1))
    (hinit : J 0 ≤ V_hat) :
    Summable L ∧ (∑' i : ℕ, L i) ≤ V_hat := by
  have hsum : Summable L :=
    summable_of_sum_range_le hL_nonneg
      (telescoping_stageCost_sum_le hJ_nonneg hdescent hinit)
  refine ⟨hsum, ?_⟩
  exact hsum.tsum_le_of_sum_range_le
    (telescoping_stageCost_sum_le hJ_nonneg hdescent hinit)

/-- **Corollary 7 (`cor:parametersBounded`)** (lines 551–563):
Since `0 < c_i^* ≤ J_H(y_i(t_i), c_i^*, T_i^*) ≤ J_H(y_0(0), c_0^*, T_0^*) ≤ V̂_H(0, y_0(0))`,
the sequence of optimized funnel slope parameters `{c_i^* | i ∈ ℕ_0}` is bounded in `ℝ`. -/
theorem parameter_bounded_of_descent {c J : ℕ → ℝ} {V_hat : ℝ}
    (hc_pos : ∀ i : ℕ, 0 < c i)
    (hc_le_J : ∀ i : ℕ, c i ≤ J i)
    (hJ_anti : Antitone J)
    (hinit : J 0 ≤ V_hat) :
    BddBelow (range c) ∧ BddAbove (range c) ∧ ∀ i : ℕ, 0 < c i ∧ c i ≤ V_hat := by
  have hbound : ∀ i : ℕ, 0 < c i ∧ c i ≤ V_hat := by
    intro i
    exact ⟨hc_pos i, le_trans (hc_le_J i) (le_trans (hJ_anti (Nat.zero_le i)) hinit)⟩
  refine ⟨⟨0, ?_⟩, ⟨V_hat, ?_⟩, hbound⟩
  · rintro _ ⟨i, rfl⟩
    exact le_of_lt (hbound i).1
  · rintro _ ⟨i, rfl⟩
    exact (hbound i).2

end

end Papers.arxiv_2505_20090
