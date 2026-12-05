module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runhua Wang, Qing Ling, Hoi-To Wai, Zhi
   Tian, "Byzantine-Resilient Decentralized Online Resource Allocation", arXiv:2508.08658,
   https://arxiv.org/abs/2508.08658. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_08658.ByzantineLemmas

/-!
# Byzantine-Resilient Decentralized Online Resource Allocation (`arXiv:2508.08658`)

Formalizes the finite-horizon saddle-point analysis and main asymptotic bounds of Theorem 2 and
Remark 2 (Section 5.2 and Appendix A-A of Wang et al., `arXiv:2508.08658`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `alg2Eps`, `alg2BetaC`, `alg2DriftC`, `alg2CoreRhs`, `alg2Rhs`: explicit contraction margin
  `\epsilon = 1 - \kappa - 8\sqrt{\rho H}` and finite-horizon bound coefficients for Algorithm 2.
- `alg2_saddle_bound`: finite-horizon saddle-point inequality (`\label{proof-t2-21}`).
- `alg2_regret_bound`: finite-horizon dynamic regret bound (`\label{proof-t2-22}`).
- `alg2_violation_bound`: repaired finite-horizon constraint violation bound with factor `(M / H)^2`
  replacing `M / (2 H - M)` (`\label{proof-t2-23}`).
- `theorem_two`: asymptotic dynamic regret and constraint violation for full
  `ρ ≤ (1 - κ)^2 / (64 H)` and `T ≥ 1` (`\label{t2}`).
- `remark_two_linear`, `remark_two_sublinear`: linear bounds for `θ = (2 H F)⁻¹` and sublinear
  recovery when `ρ = 0` and `χ = 0` (`\label{r2-t2}`).

## Source correspondence

- `main.tex`: Section 5.2 (`\label{t2}`, `\label{r2-t2}`) and
  Appendix A-A (`\label{proof-t2-1}`–`\label{proof-t2-23}`).

## Formalization notes

- Eq. `\eqref{proof-t2-23}` (`main.tex:740-748`) uses factor `M / (2 H - M)` and sums over
  `i ∈ M` in the initial-distance term instead of factor `(M / H)^2` and summing over `i ∈ H`.
  See `Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Algebraic Helpers and Bound Definitions -/

section Helpers

private lemma mul_le_quarter_inv_add {α a b : ℝ} (hα : 0 < α) :
    a * b ≤ (4 * α)⁻¹ * a ^ 2 + α * b ^ 2 := by
  have heq : ((2 * α)⁻¹ * a - b) ^ 2 * α = (4 * α)⁻¹ * a ^ 2 + α * b ^ 2 - a * b := by
    field_simp [hα.ne']; ring
  linarith [heq ▸ mul_nonneg (sq_nonneg _) hα.le]

private lemma le_add3_of_sq_le {x a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : x ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2) : x ≤ a + b + c :=
  (abs_le_of_sq_le_sq' (h.trans (by nlinarith)) (by linarith)).2

private lemma norm_sub_sq_sub_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v w : E) :
    ‖u - w‖ ^ 2 - ‖w - v‖ ^ 2 = ⟪u - v, (u - w) + (v - w)⟫_ℝ := by
  conv_lhs => rw [show u - w = (u - v) + (v - w) by abel, norm_add_sq_real, norm_sub_rev w v]
  rw [show (u - w) + (v - w) = (u - v) + (2 : ℝ) • (v - w) by module,
    inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Icc 1 T, (f (t + 1) - f t) = f (T + 1) - f 1 := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [sum_Icc_succ_top (by omega), ih]; ring

private lemma alg2Primal_mem_of_A1' {V : Type*} [Fintype V] {d : ℕ} {H : Finset V}
    {Ω : V → Set (EuclideanSpace ℝ (Fin d))} {C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : ℕ → EuclideanSpace ℝ (Fin d)} {F R φ ψTilde ψ : ℝ}
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) {t : ℕ} (ht : 1 ≤ t) (i : ↥H) :
    alg2Primal H Ω C D agg byzMsg α β θ t i ∈ Ω i.1 :=
  alg2Primal_mem hA1.omega_nonempty (fun j ↦ (hA1.omega_compact j).isClosed)
    hA1.omega_convex C D agg byzMsg α β θ ht i

/-- Consensus contraction margin `\epsilon = 1 - \kappa - 8\sqrt{\rho H}`. -/
noncomputable def alg2Eps {V : Type*} (H : Finset V) (κ ρ : ℝ) : ℝ :=
  1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))

/-- Definitional formula for `alg2Eps`. -/
theorem alg2Eps_def {V : Type*} (H : Finset V) (κ ρ : ℝ) :
    alg2Eps H κ ρ = 1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ)) := rfl

private lemma alg2Eps_pos {V : Type*} {H : Finset V} {κ ρ : ℝ}
    (hH : H.Nonempty) (hκ : κ < 1) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < (1 - κ) ^ 2 / (64 * (H.card : ℝ))) :
    0 < alg2Eps H κ ρ := by
  have hHpos : 0 < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ
  have hsq : (8 * Real.sqrt (ρ * (H.card : ℝ))) ^ 2 < (1 - κ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hρ0 hHpos.le)]
    calc 8 ^ 2 * (ρ * (H.card : ℝ)) = 64 * (H.card : ℝ) * ρ := by ring
      _ < 64 * (H.card : ℝ) * ((1 - κ) ^ 2 / (64 * (H.card : ℝ))) :=
          mul_lt_mul_of_pos_left hρ (by positivity)
      _ = (1 - κ) ^ 2 := by field_simp [hHpos.ne']
  have hlt := (sq_lt_sq₀ (by positivity) h1κ.le).mp hsq
  dsimp [alg2Eps]; linarith

/-- Coefficient multiplying `\beta T` in the Algorithm 2 regret bound (`\label{proof-t2-22}`). -/
noncomputable def alg2BetaC (V : Type*) [Fintype V] (H : Finset V) (ψ κ ρ : ℝ) : ℝ :=
  4 * (H.card : ℝ) ^ 3 * ψ ^ 2 /
      (alg2Eps H κ ρ * Real.sqrt (alg2Eps H κ ρ) * (Fintype.card V : ℝ) ^ 2) +
    (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 + ψ ^ 2 * (H.card : ℝ)

/-- Definitional formula for `alg2BetaC`. -/
theorem alg2BetaC_def (V : Type*) [Fintype V] (H : Finset V) (ψ κ ρ : ℝ) :
    alg2BetaC V H ψ κ ρ = 4 * (H.card : ℝ) ^ 3 * ψ ^ 2 /
        (alg2Eps H κ ρ * Real.sqrt (alg2Eps H κ ρ) * (Fintype.card V : ℝ) ^ 2) +
      (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 + ψ ^ 2 * (H.card : ℝ) := rfl

/-- Coefficient multiplying `T / \theta` in the Algorithm 2 drift bound (`\label{proof-t2-22}`). -/
noncomputable def alg2DriftC (V : Type*) [Fintype V] (H : Finset V) (E : Matrix ↥H ↥H ℝ)
    (ψ κ ρ : ℝ) : ℝ :=
  (1 + 1 / alg2Eps H κ ρ ^ 3) * (4 * ρ * (H.card : ℝ) + skewness H E) *
    (8 * (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2)

/-- Definitional formula for `alg2DriftC`. -/
theorem alg2DriftC_def (V : Type*) [Fintype V] (H : Finset V) (E : Matrix ↥H ↥H ℝ)
    (ψ κ ρ : ℝ) :
    alg2DriftC V H E ψ κ ρ =
      (1 + 1 / alg2Eps H κ ρ ^ 3) * (4 * ρ * (H.card : ℝ) + skewness H E) *
        (8 * (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2) := rfl

/-- Attack-free-like core terms of the finite-horizon Algorithm 2 regret bound
(`\label{proof-t2-22}`). -/
noncomputable def alg2CoreRhs (V : Type*) [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d))) (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d))
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (R φ ψ κ ρ α β θ : ℝ) (Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  (R / α) * ∑ t ∈ Icc 1 T, ∑ i : ↥H, ‖Pstar t i - Pstar (t - 1) i‖ +
    (1 / (2 * α)) * ∑ i : ↥H, ‖alg2Primal H Ω C D agg byzMsg α β θ 1 i - Pstar 0 i‖ ^ 2 +
    φ ^ 2 * (H.card : ℝ) * α * (T : ℝ) + alg2BetaC V H ψ κ ρ * β * (T : ℝ) +
    (H.card : ℝ) * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 * (α * (T : ℝ) / θ ^ 2)

/-- Complete right-hand side of the finite-horizon Algorithm 2 regret bound
(`\label{proof-t2-22}`). -/
noncomputable def alg2Rhs (V : Type*) [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d))) (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (E : Matrix ↥H ↥H ℝ)
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (R φ ψ κ ρ α β θ : ℝ) (Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  alg2CoreRhs V H Ω C D agg byzMsg R φ ψ κ ρ α β θ Pstar T +
    alg2DriftC V H E ψ κ ρ * ((T : ℝ) / θ)

/-- Definitional expansion of `alg2Rhs`. -/
theorem alg2Rhs_def (V : Type*) [Fintype V] {d : ℕ} (H : Finset V)
    (Ω : V → Set (EuclideanSpace ℝ (Fin d))) (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (E : Matrix ↥H ↥H ℝ)
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (R φ ψ κ ρ α β θ : ℝ) (Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    alg2Rhs V H Ω C D E agg byzMsg R φ ψ κ ρ α β θ Pstar T =
      (R / α) * ∑ t ∈ Icc 1 T, ∑ i : ↥H, ‖Pstar t i - Pstar (t - 1) i‖ +
        (1 / (2 * α)) * ∑ i : ↥H, ‖alg2Primal H Ω C D agg byzMsg α β θ 1 i - Pstar 0 i‖ ^ 2 +
        φ ^ 2 * (H.card : ℝ) * α * (T : ℝ) + alg2BetaC V H ψ κ ρ * β * (T : ℝ) +
        (H.card : ℝ) * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 * (α * (T : ℝ) / θ ^ 2) +
        alg2DriftC V H E ψ κ ρ * ((T : ℝ) / θ) := rfl

end Helpers

/-! ### 2. Finite-Horizon Saddle, Regret, and Violation Bounds -/

section FiniteHorizon

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {H : Finset V}
  {Ω : V → Set (EuclideanSpace ℝ (Fin d))} {C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
  {D : ℕ → EuclideanSpace ℝ (Fin d)} {Etilde : Matrix V V ℝ} {E : Matrix ↥H ↥H ℝ}
  {agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
  {byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d)}

/-- Saddle-point inequality for Algorithm 2 (`\label{proof-t2-21}`). -/
theorem alg2_saddle_bound {F R φ ψTilde ψ κtilde κ ρ α β θ : ℝ}
    (hP1 : PropertyOne G H agg ρ E) (hP2 : PropertyTwo G H agg)
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hA2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ < 1)
    (hρ : ρ < (1 - κ) ^ 2 / (64 * (H.card : ℝ))) {T : ℕ} (hT : 1 ≤ T)
    {Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin d)}
    (hPs : ∀ t ∈ Finset.Icc 1 T, IsInstOptimal H Ω C (Gbenign H D) t (Pstar t))
    (hPs0 : ∀ i : ↥H, Pstar 0 i ∈ Ω i.1) (lam : EuclideanSpace ℝ (Fin d)) :
    dynamicRegret H C (alg2Primal H Ω C D agg byzMsg α β θ) Pstar T +
      ((H.card : ℝ) / (Fintype.card V : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥H,
          ⟪lam, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ -
      ((H.card : ℝ) * θ * (T : ℝ) / 2 + (H.card : ℝ) / (2 * β)) * ‖lam‖ ^ 2 ≤
      alg2Rhs V H Ω C D E agg byzMsg R φ ψ κ ρ α β θ Pstar T := by
  have hH := hA2.H_nonempty; have hψ := hA1.ψ_pos
  have hHpos : 0 < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hMpos : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hH.card_pos (card_le_univ H))
  let p := alg2Primal H Ω C D agg byzMsg α β θ
  let lam_seq := alg2Dual H Ω C D agg byzMsg α β θ
  let lamBar := fun s ↦ avgVec (lam_seq s)
  have hp_mem : ∀ s ≥ 1, ∀ i : ↥H, p s i ∈ Ω i.1 :=
    fun s hs i ↦ alg2Primal_mem_of_A1' hA1 agg byzMsg α β θ hs i
  have hPs_mem : ∀ s ≤ T, ∀ i : ↥H, Pstar s i ∈ Ω i.1 := fun s hs i ↦ by
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · exact hPs0 i
    · exact (hPs s (mem_Icc.mpr ⟨hs0, hs⟩)).1 i
  have hG_diff : ∀ t (u P Q : EuclideanSpace ℝ (Fin d)),
      ⟪P - Q, (Fintype.card V : ℝ)⁻¹ • u⟫_ℝ =
        ((H.card : ℝ) / (Fintype.card V : ℝ)) * ⟪u, Gbenign H D t P - Gbenign H D t Q⟫_ℝ :=
    fun t u P Q ↦ by
      rw [Gbenign_sub_Gbenign, inner_smul_right, inner_smul_right, real_inner_comm (P - Q) u,
        show (Fintype.card V : ℝ)⁻¹ = (H.card : ℝ) / (Fintype.card V : ℝ) * (H.card : ℝ)⁻¹ by
          field_simp [hHpos.ne']]; ring
  have hstep : ∀ t ∈ Icc 1 T,
      (1 - β * θ) / (2 * β) * ((H.card : ℝ) * ‖lamBar (t + 1) - lam‖ ^ 2 -
          (H.card : ℝ) * ‖lamBar t - lam‖ ^ 2) +
        (∑ i : ↥H, C i.1 t (p t i) - ∑ i : ↥H, C i.1 t (Pstar t i)) ≤
        (R / α) * ∑ i : ↥H, ‖Pstar t i - Pstar (t - 1) i‖ +
          (1 / (2 * α)) * ∑ i : ↥H,
            (‖p t i - Pstar (t - 1) i‖ ^ 2 - ‖p (t + 1) i - Pstar t i‖ ^ 2) +
          φ ^ 2 * (H.card : ℝ) * α + alg2BetaC V H ψ κ ρ * β +
          (H.card : ℝ) * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 * (α / θ ^ 2) +
          alg2DriftC V H E ψ κ ρ / θ -
          ((H.card : ℝ) / (Fintype.card V : ℝ)) * ∑ i : ↥H, ⟪lam, Gbenign H D t (p t i)⟫_ℝ +
          θ * (H.card : ℝ) / 2 * ‖lam‖ ^ 2 := by
    intro t ht
    have ht1 : 1 ≤ t := (mem_Icc.mp ht).1; have htT : t ≤ T := (mem_Icc.mp ht).2
    have h_agent : ∀ i : ↥H, C i.1 t (p t i) - C i.1 t (Pstar t i) ≤
        ((H.card : ℝ) / (Fintype.card V : ℝ)) *
            (⟪lam_seq t i - lamBar t, Gbenign H D t (Pstar t i)⟫_ℝ +
              ⟪lamBar t - lam_seq t i, Gbenign H D t (p (t + 1) i)⟫_ℝ +
              ⟪lamBar t, Gbenign H D t (Pstar t i)⟫_ℝ -
              ⟪lamBar t, Gbenign H D t (p (t + 1) i)⟫_ℝ) +
          (R / α) * ‖Pstar t i - Pstar (t - 1) i‖ +
          (2 * α)⁻¹ * (‖p t i - Pstar (t - 1) i‖ ^ 2 - ‖p (t + 1) i - Pstar t i‖ ^ 2) +
          φ ^ 2 * α - (4 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 := fun i ↦ by
      have hsur := primalSurrogate_add_le (M := Fintype.card V) hα
        (hA1.omega_nonempty i.1) (hA1.omega_compact i.1).isClosed (hA1.omega_convex i.1)
        (C i.1 t) (p t i) (lam_seq t i) (hPs_mem t htT i)
      rw [← alg2Primal_succ H Ω C D agg byzMsg α β θ t i, primalSurrogate_def, primalSurrogate_def,
        inner_add_right, inner_add_right, norm_sub_rev (Pstar t i) _] at hsur
      have htan := hA1.cost_tangent i.1 t (hp_mem t ht1 i) (hPs_mem t htT i)
      rw [real_inner_comm] at htan
      have hA1_eq : ⟪Pstar t i - p t i, (Fintype.card V : ℝ)⁻¹ • lam_seq t i⟫_ℝ -
          ⟪p (t + 1) i - p t i, (Fintype.card V : ℝ)⁻¹ • lam_seq t i⟫_ℝ =
          ((H.card : ℝ) / (Fintype.card V : ℝ)) *
            (⟪lam_seq t i - lamBar t, Gbenign H D t (Pstar t i)⟫_ℝ +
              ⟪lamBar t - lam_seq t i, Gbenign H D t (p (t + 1) i)⟫_ℝ +
              ⟪lamBar t, Gbenign H D t (Pstar t i)⟫_ℝ -
              ⟪lamBar t, Gbenign H D t (p (t + 1) i)⟫_ℝ) := by
        rw [← inner_sub_left, show Pstar t i - p t i - (p (t + 1) i - p t i) =
          Pstar t i - p (t + 1) i by abel, hG_diff, inner_sub_right, inner_sub_left,
          inner_sub_left]; ring
      have hA2' : -⟪p (t + 1) i - p t i, gradient (C i.1 t) (p t i)⟫_ℝ ≤
          (4 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 + φ ^ 2 * α := by
        have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm (p (t + 1) i - p t i)
          (gradient (C i.1 t) (p t i)))
        have hy := mul_le_quarter_inv_add (a := ‖p (t + 1) i - p t i‖)
          (b := ‖gradient (C i.1 t) (p t i)‖) hα
        have hgrad := pow_le_pow_left₀ (norm_nonneg _)
          (hA1.grad_bound i.1 t (p t i) (hp_mem t ht1 i)) 2
        nlinarith
      have hA3 : (2 * α)⁻¹ * (‖Pstar t i - p t i‖ ^ 2 - ‖p (t + 1) i - Pstar t i‖ ^ 2) ≤
          (R / α) * ‖Pstar t i - Pstar (t - 1) i‖ +
            (2 * α)⁻¹ * (‖p t i - Pstar (t - 1) i‖ ^ 2 - ‖p (t + 1) i - Pstar t i‖ ^ 2) := by
        have hbd1 := hA1.diam_bound i.1 _ (hPs_mem t htT i) _ (hp_mem t ht1 i)
        have hbd2 := hA1.diam_bound i.1 _ (hPs_mem (t - 1) (by omega) i) _ (hp_mem t ht1 i)
        have hle : ‖Pstar t i - p t i‖ ^ 2 - ‖p t i - Pstar (t - 1) i‖ ^ 2 ≤
            2 * R * ‖Pstar t i - Pstar (t - 1) i‖ := by
          rw [norm_sub_sq_sub_norm_sub_sq]
          exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add hbd1 hbd2)) (norm_nonneg _)).trans_eq (by ring))
        have hdiv : (2 * α)⁻¹ * (‖Pstar t i - p t i‖ ^ 2 - ‖p t i - Pstar (t - 1) i‖ ^ 2) ≤
            (R / α) * ‖Pstar t i - Pstar (t - 1) i‖ :=
          (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [hα.ne'])
        rw [mul_sub, mul_sub]; linarith
      have hdiff24 : (2 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 - (4 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 =
          (4 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 := by rw [← sub_mul]; field_simp [hα.ne']; ring
      rw [mul_sub] at hA3
      linarith [hsur, htan, hA1_eq, hA2', hA3, hdiff24, show (2 * α)⁻¹ *
        (‖p t i - Pstar (t - 1) i‖ ^ 2 - ‖p (t + 1) i - Pstar t i‖ ^ 2) =
        (2 * α)⁻¹ * ‖p t i - Pstar (t - 1) i‖ ^ 2 -
        (2 * α)⁻¹ * ‖p (t + 1) i - Pstar t i‖ ^ 2 by ring]
    have hsum_opt : ∑ i : ↥H, ⟪lamBar t, Gbenign H D t (Pstar t i)⟫_ℝ = 0 := by
      rw [← inner_sum, (hPs t ht).2.1, inner_zero_right]
    have h3 := lemma_three (agg := agg) (byzMsg := byzMsg) (α := α)
      hP1 hA1 hA2 hD0 hβ hθ hβθ.le hρ t
    have heps : 0 < alg2Eps H κ ρ := h3.1
    have hdiff_sum : ∑ i : ↥H, ‖lam_seq t i - lamBar t‖ ≤
        2 * (H.card : ℝ) ^ 2 * β * ψ / (alg2Eps H κ ρ * Real.sqrt (alg2Eps H κ ρ) *
          (Fintype.card V : ℝ)) := by
      have hcs : (∑ i : ↥H, ‖lam_seq t i - lamBar t‖) ^ 2 ≤
          (H.card : ℝ) * ∑ i : ↥H, ‖lam_seq t i - lamBar t‖ ^ 2 := by
        simpa [card_univ, Fintype.card_coe] using sum_mul_sq_le_sq_mul_sq
          univ (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖lam_seq t i - lamBar t‖)
      have h3t : ∑ i : ↥H, ‖lam_seq t i - lamBar t‖ ^ 2 ≤
          4 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 /
            (alg2Eps H κ ρ ^ 3 * (Fintype.card V : ℝ) ^ 2) := by
        have h3t' := h3.2.2; rw [frobNorm_center_dualMat_sq] at h3t'
        exact h3t'
      have hden : (alg2Eps H κ ρ * Real.sqrt (alg2Eps H κ ρ)) ^ 2 = alg2Eps H κ ρ ^ 3 := by
        rw [mul_pow, Real.sq_sqrt heps.le]; ring
      have hsq : (∑ i : ↥H, ‖lam_seq t i - lamBar t‖) ^ 2 ≤
          (2 * (H.card : ℝ) ^ 2 * β * ψ /
            (alg2Eps H κ ρ * Real.sqrt (alg2Eps H κ ρ) * (Fintype.card V : ℝ))) ^ 2 := by
        refine hcs.trans ((mul_le_mul_of_nonneg_left h3t hHpos.le).trans_eq ?_)
        rw [div_pow, mul_pow (alg2Eps H κ ρ * Real.sqrt (alg2Eps H κ ρ)), hden]
        field_simp [heps.ne', hMpos.ne']; ring
      exact (abs_le_of_sq_le_sq' hsq (div_nonneg (by positivity)
        (mul_nonneg (mul_nonneg heps.le (Real.sqrt_nonneg _)) hMpos.le))).2
    have hA45 : ∀ (f x : ↥H → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖f i‖ = ‖lam_seq t i - lamBar t‖) → (∀ i, x i ∈ Ω i.1) →
        ((H.card : ℝ) / (Fintype.card V : ℝ)) * ∑ i : ↥H, ⟪f i, Gbenign H D t (x i)⟫_ℝ ≤
          2 * (H.card : ℝ) ^ 3 * ψ ^ 2 /
            (alg2Eps H κ ρ * Real.sqrt (alg2Eps H κ ρ) * (Fintype.card V : ℝ) ^ 2) * β := by
      intro f x hf hx
      have hle : ∑ i : ↥H, ⟪f i, Gbenign H D t (x i)⟫_ℝ ≤
          (∑ i : ↥H, ‖lam_seq t i - lamBar t‖) * ψ := by
        calc ∑ i : ↥H, ⟪f i, Gbenign H D t (x i)⟫_ℝ
            ≤ ∑ i : ↥H, ‖lam_seq t i - lamBar t‖ * ‖Gbenign H D t (x i)‖ :=
              sum_le_sum fun i _ ↦ (real_inner_le_norm _ _).trans_eq (by rw [hf i])
          _ ≤ ∑ i : ↥H, ‖lam_seq t i - lamBar t‖ * ψ := sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hA1.gbenign_bound i.1 t _ (hx i)) (norm_nonneg _)
          _ = (∑ i : ↥H, ‖lam_seq t i - lamBar t‖) * ψ := (sum_mul _ _ _).symm
      exact (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right hdiff_sum hψ.le))
        (by positivity)).trans_eq (by field_simp [heps.ne', hMpos.ne'])
    have hA4 := hA45 (fun i ↦ lam_seq t i - lamBar t) (Pstar t) (fun _ ↦ rfl) (hPs_mem t htT)
    have hA5 := hA45 (fun i ↦ lamBar t - lam_seq t i) (p (t + 1))
      (fun i ↦ norm_sub_rev _ _) (hp_mem (t + 1) (by omega))
    have hlamBar_norm : ‖lamBar t‖ ≤ ψ / θ := by
      let _ := hA2.nonempty_H_coe
      rw [show lamBar t = avgVec (lam_seq t) from rfl, avgVec_def, norm_smul,
        Fintype.card_coe, Real.norm_of_nonneg (inv_nonneg.mpr hHpos.le)]
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦
        lemma_one_dual hP2 hA1 hH hD0 hβ hθ hβθ.le t i)) (inv_nonneg.mpr hHpos.le)).trans_eq
        (by simp [hHpos.ne'])
    have hA6 : ((H.card : ℝ) / (Fintype.card V : ℝ)) *
          ∑ i : ↥H, ⟪lamBar t, Gbenign H D t (p t i)⟫_ℝ -
        ((H.card : ℝ) / (Fintype.card V : ℝ)) *
          ∑ i : ↥H, ⟪lamBar t, Gbenign H D t (p (t + 1) i)⟫_ℝ ≤
        (4 * α)⁻¹ * ∑ i : ↥H, ‖p (t + 1) i - p t i‖ ^ 2 +
          (H.card : ℝ) * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 * (α / θ ^ 2) := by
      rw [← mul_sub, ← sum_sub_distrib, mul_sum]
      calc ∑ i : ↥H, ((H.card : ℝ) / (Fintype.card V : ℝ)) *
            (⟪lamBar t, Gbenign H D t (p t i)⟫_ℝ - ⟪lamBar t, Gbenign H D t (p (t + 1) i)⟫_ℝ)
          ≤ ∑ i : ↥H, ((4 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 +
              ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 * (α / θ ^ 2)) := by
            refine sum_le_sum fun i _ ↦ ?_
            rw [← inner_sub_right, ← hG_diff t (lamBar t) (p t i) (p (t + 1) i), real_inner_comm]
            have hcs : ⟪(Fintype.card V : ℝ)⁻¹ • lamBar t, p t i - p (t + 1) i⟫_ℝ ≤
                ‖(Fintype.card V : ℝ)⁻¹ • lamBar t‖ * ‖p (t + 1) i - p t i‖ := by
              rw [norm_sub_rev (p (t + 1) i) (p t i)]; exact real_inner_le_norm _ _
            have hy := mul_le_quarter_inv_add (a := ‖p (t + 1) i - p t i‖)
              (b := ‖(Fintype.card V : ℝ)⁻¹ • lamBar t‖) hα
            have hlam_sq : α * ‖(Fintype.card V : ℝ)⁻¹ • lamBar t‖ ^ 2 ≤
                ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 * (α / θ ^ 2) := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
              exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left hlamBar_norm (inv_nonneg.mpr hMpos.le)) 2)
                hα.le).trans_eq (by ring)
            linarith
        _ = _ := by
            rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
            ring
    have hsum_ag := sum_le_sum (s := univ) fun (i : ↥H) _ ↦ h_agent i
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_coe,
      nsmul_eq_mul] at hsum_ag
    have h4 := lemma_four (α := α) (byzMsg := byzMsg) hP1 hP2 hA1 hA2 hD0 hβ hθ hβθ hρ t lam
    rw [one_div]; dsimp only [p, lam_seq, lamBar] at hsum_opt hA4 hA5 hA6 hsum_ag h4 ⊢
    dsimp only [alg2BetaC, alg2DriftC, alg2Eps]
    have hsplit : ((H.card : ℝ) / (Fintype.card V : ℝ)) *
        (∑ i : ↥H, ⟪alg2Dual H Ω C D agg byzMsg α β θ t i -
            avgVec (alg2Dual H Ω C D agg byzMsg α β θ t), Gbenign H D t (Pstar t i)⟫_ℝ +
          ∑ i : ↥H, ⟪avgVec (alg2Dual H Ω C D agg byzMsg α β θ t) -
            alg2Dual H Ω C D agg byzMsg α β θ t i,
            Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ (t + 1) i)⟫_ℝ +
          ∑ i : ↥H, ⟪avgVec (alg2Dual H Ω C D agg byzMsg α β θ t),
            Gbenign H D t (Pstar t i)⟫_ℝ -
          ∑ i : ↥H, ⟪avgVec (alg2Dual H Ω C D agg byzMsg α β θ t),
            Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ (t + 1) i)⟫_ℝ) ≤
        4 * (H.card : ℝ) ^ 3 * ψ ^ 2 / (alg2Eps H κ ρ * Real.sqrt (alg2Eps H κ ρ) *
          (Fintype.card V : ℝ) ^ 2) * β +
          ((H.card : ℝ) / (Fintype.card V : ℝ)) *
            (-∑ i : ↥H, ⟪avgVec (alg2Dual H Ω C D agg byzMsg α β θ t),
              Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ (t + 1) i)⟫_ℝ) := by
      rw [sub_eq_add_neg, mul_add, mul_add, mul_add, hsum_opt, mul_zero, add_zero]
      have h24 : 2 * (H.card : ℝ) ^ 3 * ψ ^ 2 /
            (alg2Eps H κ ρ * Real.sqrt (alg2Eps H κ ρ) * (Fintype.card V : ℝ) ^ 2) * β +
          2 * (H.card : ℝ) ^ 3 * ψ ^ 2 /
            (alg2Eps H κ ρ * Real.sqrt (alg2Eps H κ ρ) * (Fintype.card V : ℝ) ^ 2) * β =
          4 * (H.card : ℝ) ^ 3 * ψ ^ 2 /
            (alg2Eps H κ ρ * Real.sqrt (alg2Eps H κ ρ) * (Fintype.card V : ℝ) ^ 2) * β := by ring
      linarith [hA4, hA5, h24]
    have hsum_sq : (2 * α)⁻¹ * (∑ i : ↥H, ‖alg2Primal H Ω C D agg byzMsg α β θ t i -
          Pstar (t - 1) i‖ ^ 2 -
        ∑ i : ↥H, ‖alg2Primal H Ω C D agg byzMsg α β θ (t + 1) i - Pstar t i‖ ^ 2) =
        (2 * α)⁻¹ * ∑ i : ↥H, (‖alg2Primal H Ω C D agg byzMsg α β θ t i - Pstar (t - 1) i‖ ^ 2 -
          ‖alg2Primal H Ω C D agg byzMsg α β θ (t + 1) i - Pstar t i‖ ^ 2) := by
      rw [sum_sub_distrib]
    have hid4 : (1 + 1 / (1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) ^ 3) *
        (4 * ρ * (H.card : ℝ) + skewness H E) *
        (8 * (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2) / θ =
        (1 + 1 / (1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) ^ 3) *
        (4 * ρ * (H.card : ℝ) + skewness H E) *
        (8 * (H.card : ℝ) ^ 3 * ψ ^ 2 / ((Fintype.card V : ℝ) ^ 2 * θ)) := by ring
    dsimp only [alg2Eps] at hsplit ⊢
    linarith [hsum_ag, h4, hA6, hsplit, hsum_sq, hid4,
      show φ ^ 2 * ((H.card : ℝ) * α) = φ ^ 2 * (H.card : ℝ) * α by ring,
      show (H.card : ℝ) ^ 3 * ψ ^ 2 * β / (Fintype.card V : ℝ) ^ 2 =
        (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 * β by ring,
      show (4 * (H.card : ℝ) ^ 3 * ψ ^ 2 / ((1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) *
          Real.sqrt (1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) * (Fintype.card V : ℝ) ^ 2) +
        (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 + ψ ^ 2 * (H.card : ℝ)) * β =
        4 * (H.card : ℝ) ^ 3 * ψ ^ 2 / ((1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) *
          Real.sqrt (1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) * (Fintype.card V : ℝ) ^ 2) * β +
        (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 * β + ψ ^ 2 * (H.card : ℝ) * β by ring]
  have hsum := sum_le_sum hstep
  have hcard : (Icc 1 T : Finset ℕ).card = T := by simp [Nat.card_Icc]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul] at hsum
  simp_rw [← mul_sum] at hsum; simp_rw [sum_sub_distrib] at hsum
  have hA7 : (1 / (2 * α)) * (∑ t ∈ Icc 1 T, ∑ i : ↥H, ‖p t i - Pstar (t - 1) i‖ ^ 2 -
      ∑ t ∈ Icc 1 T, ∑ i : ↥H, ‖p (t + 1) i - Pstar t i‖ ^ 2) ≤
      (1 / (2 * α)) * ∑ i : ↥H, ‖p 1 i - Pstar 0 i‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_sub_distrib]; simp_rw [← sum_sub_distrib]; rw [sum_comm]
    refine sum_le_sum fun i _ ↦ ?_
    let f : ℕ → ℝ := fun s ↦ ‖p s i - Pstar (s - 1) i‖ ^ 2
    rw [show ∑ t ∈ Icc 1 T, (‖p t i - Pstar (t - 1) i‖ ^ 2 - ‖p (t + 1) i - Pstar t i‖ ^ 2) =
        -(∑ t ∈ Icc 1 T, (f (t + 1) - f t)) by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun t _ ↦ by dsimp [f]; simp]
    rw [sum_Icc_sub_succ f hT]
    have hf0 : 0 ≤ f (T + 1) := sq_nonneg _; dsimp only [f] at hf0 ⊢; linarith
  have hlam1 : lamBar 1 = 0 := by
    dsimp only [lamBar, lam_seq]
    rw [avgVec_def, sum_eq_zero (fun i _ ↦ alg2Dual_one Ω C hD0 hP2 byzMsg α β θ i), smul_zero]
  have hA8 : -((1 - β * θ) / (2 * β) * (∑ t ∈ Icc 1 T, (H.card : ℝ) * ‖lamBar (t + 1) - lam‖ ^ 2 -
      ∑ t ∈ Icc 1 T, (H.card : ℝ) * ‖lamBar t - lam‖ ^ 2)) ≤
      (H.card : ℝ) / (2 * β) * ‖lam‖ ^ 2 := by
    let g : ℕ → ℝ := fun s ↦ (H.card : ℝ) * ‖lamBar s - lam‖ ^ 2
    rw [← sum_sub_distrib]
    change -((1 - β * θ) / (2 * β) * ∑ t ∈ Icc 1 T, (g (t + 1) - g t)) ≤ _
    rw [sum_Icc_sub_succ g hT, show g 1 = (H.card : ℝ) * ‖lam‖ ^ 2 by
      dsimp [g]; rw [hlam1, zero_sub, norm_neg]]
    have hgT : 0 ≤ g (T + 1) := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hpos : 0 ≤ (1 - β * θ) / (2 * β) := div_nonneg (sub_nonneg.mpr hβθ.le) (by linarith)
    have h1 : -((1 - β * θ) / (2 * β) * (g (T + 1) - (H.card : ℝ) * ‖lam‖ ^ 2)) ≤
        (1 - β * θ) / (2 * β) * ((H.card : ℝ) * ‖lam‖ ^ 2) := by nlinarith
    have h2 : (1 - β * θ) / (2 * β) * ((H.card : ℝ) * ‖lam‖ ^ 2) ≤
        1 / (2 * β) * ((H.card : ℝ) * ‖lam‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [mul_pos hβ hθ])
        (by linarith)) (by positivity)
    linarith [show 1 / (2 * β) * ((H.card : ℝ) * ‖lam‖ ^ 2) =
      (H.card : ℝ) / (2 * β) * ‖lam‖ ^ 2 by ring]
  rw [dynamicRegret_def]; dsimp only [p, lamBar] at hsum hA7 hA8 ⊢
  dsimp only [alg2Rhs, alg2CoreRhs, alg2BetaC, alg2DriftC, alg2Eps] at hsum ⊢
  linarith [hsum, hA7, hA8,
    show (T : ℝ) * (θ * (H.card : ℝ) / 2 * ‖lam‖ ^ 2) =
      (H.card : ℝ) * θ * (T : ℝ) / 2 * ‖lam‖ ^ 2 by ring,
    show (T : ℝ) * (φ ^ 2 * (H.card : ℝ) * α) = φ ^ 2 * (H.card : ℝ) * α * (T : ℝ) by ring,
    show (T : ℝ) * ((4 * (H.card : ℝ) ^ 3 * ψ ^ 2 /
        ((1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) *
          Real.sqrt (1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) * (Fintype.card V : ℝ) ^ 2) +
        (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 + ψ ^ 2 * (H.card : ℝ)) * β) =
      (4 * (H.card : ℝ) ^ 3 * ψ ^ 2 /
        ((1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) *
          Real.sqrt (1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) * (Fintype.card V : ℝ) ^ 2) +
        (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 + ψ ^ 2 * (H.card : ℝ)) *
        β * (T : ℝ) by ring,
    show (T : ℝ) * ((H.card : ℝ) * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 * (α / θ ^ 2)) =
      (H.card : ℝ) * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 * (α * (T : ℝ) / θ ^ 2) by ring,
    show (T : ℝ) * ((1 + 1 / (1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) ^ 3) *
        (4 * ρ * (H.card : ℝ) + skewness H E) *
        (8 * (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2) / θ) =
      (1 + 1 / (1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) ^ 3) *
        (4 * ρ * (H.card : ℝ) + skewness H E) *
        (8 * (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2) * ((T : ℝ) / θ) by ring]

/-- Non-asymptotic dynamic regret bound for Algorithm 2 (`\label{proof-t2-22}`). -/
theorem alg2_regret_bound {F R φ ψTilde ψ κtilde κ ρ α β θ : ℝ}
    (hP1 : PropertyOne G H agg ρ E) (hP2 : PropertyTwo G H agg)
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hA2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ < 1)
    (hρ : ρ < (1 - κ) ^ 2 / (64 * (H.card : ℝ))) {T : ℕ} (hT : 1 ≤ T)
    {Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin d)}
    (hPs : ∀ t ∈ Finset.Icc 1 T, IsInstOptimal H Ω C (Gbenign H D) t (Pstar t))
    (hPs0 : ∀ i : ↥H, Pstar 0 i ∈ Ω i.1) :
    dynamicRegret H C (alg2Primal H Ω C D agg byzMsg α β θ) Pstar T ≤
      alg2Rhs V H Ω C D E agg byzMsg R φ ψ κ ρ α β θ Pstar T := by
  simpa using alg2_saddle_bound (byzMsg := byzMsg) hP1 hP2 hA1 hA2 hD0 hα hβ hθ hβθ hρ hT
    hPs hPs0 0

/-- Repaired accumulative constraint violation bound for Algorithm 2 (`\label{proof-t2-23}`,
replacing the `M / (2 H - M)` factor with `(M / H)^2`). -/
theorem alg2_violation_bound {F R φ ψTilde ψ κtilde κ ρ α β θ : ℝ}
    (hP1 : PropertyOne G H agg ρ E) (hP2 : PropertyTwo G H agg)
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hA2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ < 1)
    (hρ : ρ < (1 - κ) ^ 2 / (64 * (H.card : ℝ))) {T : ℕ} (hT : 1 ≤ T)
    {Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin d)}
    (hPs : ∀ t ∈ Finset.Icc 1 T, IsInstOptimal H Ω C (Gbenign H D) t (Pstar t))
    (hPs0 : ∀ i : ↥H, Pstar 0 i ∈ Ω i.1) :
    constraintViolation H (Gbenign H D) (alg2Primal H Ω C D agg byzMsg α β θ) T ^ 2 ≤
      ((Fintype.card V : ℝ) ^ 2 / (H.card : ℝ) ^ 2) *
        (2 * (H.card : ℝ) * θ * (T : ℝ) + 2 * (H.card : ℝ) / β) *
        (alg2Rhs V H Ω C D E agg byzMsg R φ ψ κ ρ α β θ Pstar T +
          2 * (H.card : ℝ) * F * (T : ℝ)) := by
  have hH := hA2.H_nonempty
  have hHpos : 0 < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hMpos : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hH.card_pos (card_le_univ H))
  let S : EuclideanSpace ℝ (Fin d) :=
    ∑ t ∈ Icc 1 T, ∑ i : ↥H, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)
  let c : ℝ := (H.card : ℝ) * θ * (T : ℝ) / 2 + (H.card : ℝ) / (2 * β)
  have hc : 0 < c := by have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  let lam : EuclideanSpace ℝ (Fin d) := (((H.card : ℝ) / (Fintype.card V : ℝ)) / (2 * c)) • S
  have hs := alg2_saddle_bound (byzMsg := byzMsg) hP1 hP2 hA1 hA2 hD0 hα hβ hθ hβθ hρ hT
    hPs hPs0 lam
  have hinner : ((H.card : ℝ) / (Fintype.card V : ℝ)) *
      ∑ t ∈ Icc 1 T, ∑ i : ↥H,
        ⟪lam, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ =
      ((H.card : ℝ) / (Fintype.card V : ℝ)) ^ 2 / (2 * c) * ‖S‖ ^ 2 := by
    simp_rw [← inner_sum]; change ((H.card : ℝ) / (Fintype.card V : ℝ)) * ⟪lam, S⟫_ℝ = _
    rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp; ring
  have hnorm_lam : c * ‖lam‖ ^ 2 =
      ((H.card : ℝ) / (Fintype.card V : ℝ)) ^ 2 / (4 * c) * ‖S‖ ^ 2 := by
    dsimp only [lam]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hc.ne', hMpos.ne']; ring
  have hreg_neg : -(2 * (H.card : ℝ) * F * (T : ℝ)) ≤
      dynamicRegret H C (alg2Primal H Ω C D agg byzMsg α β θ) Pstar T :=
    (abs_le.mp (abs_dynamicRegret_le (S := H) (F := F) hA1.cost_bound T
      (fun t ht i ↦ alg2Primal_mem_of_A1' hA1 agg byzMsg α β θ (mem_Icc.mp ht).1 i)
      (fun t ht i ↦ (hPs t ht).1 i))).1
  have hdiff_c : ((H.card : ℝ) / (Fintype.card V : ℝ)) ^ 2 / (2 * c) * ‖S‖ ^ 2 -
      ((H.card : ℝ) / (Fintype.card V : ℝ)) ^ 2 / (4 * c) * ‖S‖ ^ 2 =
      ((H.card : ℝ) / (Fintype.card V : ℝ)) ^ 2 / (4 * c) * ‖S‖ ^ 2 := by
    field_simp [hc.ne', hMpos.ne']; ring
  let rhs := alg2Rhs V H Ω C D E agg byzMsg R φ ψ κ ρ α β θ Pstar T +
    2 * (H.card : ℝ) * F * (T : ℝ)
  have hS_bd : ((H.card : ℝ) / (Fintype.card V : ℝ)) ^ 2 / (4 * c) * ‖S‖ ^ 2 ≤ rhs := by
    have hc_eq : ((H.card : ℝ) * θ * (T : ℝ) / 2 + (H.card : ℝ) / (2 * β)) * ‖lam‖ ^ 2 =
        c * ‖lam‖ ^ 2 := rfl
    linarith [hs, hinner, hnorm_lam, hreg_neg, hdiff_c, hc_eq]
  have hmul := mul_le_mul_of_nonneg_left hS_bd
    (show 0 ≤ ((Fintype.card V : ℝ) ^ 2 / (H.card : ℝ) ^ 2) * (4 * c) by positivity)
  have hcan : ((Fintype.card V : ℝ) ^ 2 / (H.card : ℝ) ^ 2) * (4 * c) *
      (((H.card : ℝ) / (Fintype.card V : ℝ)) ^ 2 / (4 * c) * ‖S‖ ^ 2) = ‖S‖ ^ 2 := by
    field_simp [hHpos.ne', hMpos.ne', hc.ne']
  rw [constraintViolation_def]; change ‖S‖ ^ 2 ≤ _
  rw [hcan, show 4 * c = 2 * (H.card : ℝ) * θ * (T : ℝ) + 2 * (H.card : ℝ) / β by
    dsimp [c]; ring] at hmul
  exact hmul

end FiniteHorizon

/-! ### 3. Main Asymptotic Bounds (`theorem_two`, `remark_two_linear`, `remark_two_sublinear`) -/

section MainTheorem

private lemma alg2_global_bounds {V : Type*} [Fintype V] {d : ℕ} {H : Finset V}
    {Ω : V → Set (EuclideanSpace ℝ (Fin d))} {C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : ℕ → EuclideanSpace ℝ (Fin d)}
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    {F R φ ψTilde ψ : ℝ} (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    {T : ℕ} {Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin d)}
    (hPs : ∀ t : ℕ, 1 ≤ t → IsInstOptimal H Ω C (Gbenign H D) t (Pstar t)) (α β θ : ℝ) :
    dynamicRegret H C (alg2Primal H Ω C D agg byzMsg α β θ) Pstar T ≤
        2 * (H.card : ℝ) * F * (T : ℝ) ∧
      constraintViolation H (Gbenign H D) (alg2Primal H Ω C D agg byzMsg α β θ) T ≤
        (H.card : ℝ) * ψ * (T : ℝ) := by
  refine ⟨(abs_le.mp (abs_dynamicRegret_le (S := H) (F := F) hA1.cost_bound T
    (fun t ht i ↦ alg2Primal_mem_of_A1' hA1 agg byzMsg α β θ (mem_Icc.mp ht).1 i)
    (fun t ht i ↦ (hPs t (mem_Icc.mp ht).1).1 i))).2, ?_⟩
  rw [constraintViolation_def]
  calc ‖∑ t ∈ Icc 1 T, ∑ i : ↥H, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)‖
      ≤ ∑ t ∈ Icc 1 T, ∑ i : ↥H,
          ‖Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun t _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _t ∈ Icc 1 T, ∑ _i : ↥H, ψ := sum_le_sum fun t ht ↦ sum_le_sum fun i _ ↦
        hA1.gbenign_bound i.1 t _
          (alg2Primal_mem_of_A1' hA1 agg byzMsg α β θ (mem_Icc.mp ht).1 i)
    _ = (H.card : ℝ) * ψ * (T : ℝ) := by simp [sum_const, Nat.card_Icc, nsmul_eq_mul]; ring

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {H : Finset V}
  {Ω : V → Set (EuclideanSpace ℝ (Fin d))} {C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
  {D : ℕ → EuclideanSpace ℝ (Fin d)} {Etilde : Matrix V V ℝ} {E : Matrix ↥H ↥H ℝ}
  {agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
  {byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d)}

private lemma alg2_rpow_step {F R φ ψTilde ψ κtilde κ ρ γ C_v θ : ℝ}
    {Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin d)}
    (hP1 : PropertyOne G H agg ρ E) (hP2 : PropertyTwo G H agg)
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hA2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hθ : 0 < θ) (hγ0 : 0 ≤ γ)
    (hρ : ρ < (1 - κ) ^ 2 / (64 * (H.card : ℝ))) {T : ℕ} (hT : 1 ≤ T)
    (hPs : ∀ t : ℕ, 1 ≤ t → IsInstOptimal H Ω C (Gbenign H D) t (Pstar t))
    (hPs0 : ∀ i : ↥H, Pstar 0 i ∈ Ω i.1)
    (hCv : ∑ t ∈ Icc 1 T, ∑ i : ↥H, ‖Pstar t i - Pstar (t - 1) i‖ ≤ C_v * (T : ℝ) ^ γ)
    (hβθ : (T : ℝ) ^ (-(1 / 2 : ℝ)) * θ < 1) :
    let tR : ℝ := (T : ℝ)
    let α : ℝ := tR ^ ((γ - 1) / 2); let β : ℝ := tR ^ (-(1 / 2 : ℝ))
    let A : ℝ := R * C_v + (H.card : ℝ) * R ^ 2 / 2 + φ ^ 2 * (H.card : ℝ) + alg2BetaC V H ψ κ ρ
    let B : ℝ := (H.card : ℝ) * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2
    let core : ℝ := A * tR ^ ((1 + γ) / 2) + B * (tR ^ ((1 + γ) / 2) / θ ^ 2)
    dynamicRegret H C (alg2Primal H Ω C D agg byzMsg α β θ) Pstar T ≤
        core + alg2DriftC V H E ψ κ ρ * (tR / θ) ∧
      constraintViolation H (Gbenign H D) (alg2Primal H Ω C D agg byzMsg α β θ) T ^ 2 ≤
        ((Fintype.card V : ℝ) ^ 2 / (H.card : ℝ) ^ 2) *
          (2 * (H.card : ℝ) * θ * tR + 2 * (H.card : ℝ) / β) *
          (core + alg2DriftC V H E ψ κ ρ * (tR / θ) + 2 * (H.card : ℝ) * F * tR) := by
  let _ := hA2.nonempty_V
  let tR : ℝ := (T : ℝ); have ht1 : (1 : ℝ) ≤ tR := Nat.one_le_cast.mpr hT
  have ht0 : 0 < tR := lt_of_lt_of_le zero_lt_one ht1
  let α : ℝ := tR ^ ((γ - 1) / 2); let β : ℝ := tR ^ (-(1 / 2 : ℝ))
  have hα : 0 < α := Real.rpow_pos_of_pos ht0 _; have hβ : 0 < β := Real.rpow_pos_of_pos ht0 _
  have heps : 0 < alg2Eps H κ ρ := alg2Eps_pos hA2.H_nonempty hA2.κ_lt_one hP1.ρ_nonneg hρ
  have h_inv_α : α⁻¹ = tR ^ ((1 - γ) / 2) := by
    dsimp [α]; rw [← Real.rpow_neg ht0.le]; congr 1; ring
  have hαT : α * tR = tR ^ ((1 + γ) / 2) := by
    dsimp [α]; conv_lhs => rhs; rw [← Real.rpow_one tR]
    rw [← Real.rpow_add ht0]; congr 1; ring
  have hβT : β * tR = tR ^ (1 / 2 : ℝ) := by
    dsimp [β]; conv_lhs => rhs; rw [← Real.rpow_one tR]
    rw [← Real.rpow_add ht0]; congr 1; ring
  have hinit : ∑ i : ↥H, ‖alg2Primal H Ω C D agg byzMsg α β θ 1 i - Pstar 0 i‖ ^ 2 ≤
      (H.card : ℝ) * R ^ 2 :=
    (sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hA1.diam_bound i.1 _
      (alg2Primal_mem_of_A1' hA1 agg byzMsg α β θ le_rfl i) _ (hPs0 i)) 2).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul])
  have ht1' : (R / α) * ∑ t ∈ Icc 1 T, ∑ i : ↥H, ‖Pstar t i - Pstar (t - 1) i‖ ≤
      (R * C_v) * tR ^ ((1 + γ) / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hCv (div_nonneg hA1.R_pos.le hα.le)
    rw [show R / α * (C_v * tR ^ γ) = (R * C_v) * (α⁻¹ * tR ^ γ) by ring, h_inv_α,
      ← Real.rpow_add ht0, show (1 - γ) / 2 + γ = (1 + γ) / 2 by ring] at hmul; exact hmul
  have ht2' : (1 / (2 * α)) * ∑ i : ↥H,
      ‖alg2Primal H Ω C D agg byzMsg α β θ 1 i - Pstar 0 i‖ ^ 2 ≤
      ((H.card : ℝ) * R ^ 2 / 2) * tR ^ ((1 + γ) / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hinit (by positivity : 0 ≤ 1 / (2 * α))
    rw [show 1 / (2 * α) * ((H.card : ℝ) * R ^ 2) = ((H.card : ℝ) * R ^ 2 / 2) * α⁻¹ by ring,
      h_inv_α] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1
      (by linarith)) (by positivity))
  have ht4' : alg2BetaC V H ψ κ ρ * β * tR ≤ alg2BetaC V H ψ κ ρ * tR ^ ((1 + γ) / 2) := by
    have hBnn : 0 ≤ alg2BetaC V H ψ κ ρ := by dsimp [alg2BetaC]; positivity [hA1.ψ_pos.le]
    rw [mul_assoc _ β tR, hβT]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) hBnn
  have hcore : alg2CoreRhs V H Ω C D agg byzMsg R φ ψ κ ρ α β θ Pstar T ≤
      (R * C_v + (H.card : ℝ) * R ^ 2 / 2 + φ ^ 2 * (H.card : ℝ) + alg2BetaC V H ψ κ ρ) *
        tR ^ ((1 + γ) / 2) +
        ((H.card : ℝ) * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2) * (tR ^ ((1 + γ) / 2) / θ ^ 2) := by
    dsimp only [alg2CoreRhs]
    rw [show φ ^ 2 * (H.card : ℝ) * α * tR = (φ ^ 2 * (H.card : ℝ)) * tR ^ ((1 + γ) / 2) by
      rw [mul_assoc _ α tR, hαT], hαT]; linarith
  have hreg := alg2_regret_bound (byzMsg := byzMsg) hP1 hP2 hA1 hA2 hD0 hα hβ hθ hβθ hρ hT
    (fun t ht ↦ hPs t (mem_Icc.mp ht).1) hPs0
  have hviol := alg2_violation_bound (byzMsg := byzMsg) hP1 hP2 hA1 hA2 hD0 hα hβ hθ hβθ hρ hT
    (fun t ht ↦ hPs t (mem_Icc.mp ht).1) hPs0
  have hrhs : alg2Rhs V H Ω C D E agg byzMsg R φ ψ κ ρ α β θ Pstar T ≤
      (R * C_v + (H.card : ℝ) * R ^ 2 / 2 + φ ^ 2 * (H.card : ℝ) + alg2BetaC V H ψ κ ρ) *
        tR ^ ((1 + γ) / 2) +
        ((H.card : ℝ) * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2) * (tR ^ ((1 + γ) / 2) / θ ^ 2) +
        alg2DriftC V H E ψ κ ρ * (tR / θ) := by
    dsimp only [alg2Rhs]; exact add_le_add_left hcore _
  refine ⟨hreg.trans hrhs, hviol.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩

/-- Theorem 2 (`\label{t2}`): asymptotic dynamic regret and accumulative constraint violation
bounds for Algorithm 2, covering full `ρ ≤ (1 - κ)^2 / (64 H)`, all `γ ≥ 0` (in particular
`γ ∈ [0, 1)`), and all `T ≥ 1`. -/
theorem theorem_two {F R φ ψTilde ψ κtilde κ ρ γ θ : ℝ}
    {Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin d)}
    (hP1 : PropertyOne G H agg ρ E) (hP2 : PropertyTwo G H agg)
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hA2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hθ : 0 < θ) (hγ0 : 0 ≤ γ)
    (hρ : ρ ≤ (1 - κ) ^ 2 / (64 * (H.card : ℝ)))
    (hPs : ∀ t : ℕ, 1 ≤ t → IsInstOptimal H Ω C (Gbenign H D) t (Pstar t))
    (hPs0 : ∀ i : ↥H, Pstar 0 i ∈ Ω i.1)
    (hVar : ∃ C_v ≥ 0, ∀ T : ℕ, 1 ≤ T →
      ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥H, ‖Pstar t i - Pstar (t - 1) i‖ ≤ C_v * (T : ℝ) ^ γ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ T : ℕ, 1 ≤ T →
      let α : ℝ := (T : ℝ) ^ ((γ - 1) / 2)
      let β : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
      dynamicRegret H C (alg2Primal H Ω C D agg byzMsg α β θ) Pstar T ≤
          C₁ * ((ρ + skewness H E) * ((T : ℝ) / θ) + (T : ℝ) ^ ((1 + γ) / 2) / θ ^ 2) ∧
        constraintViolation H (Gbenign H D) (alg2Primal H Ω C D agg byzMsg α β θ) T ≤
          C₂ * ((ρ + skewness H E) * (T : ℝ) + Real.sqrt θ * (T : ℝ) +
            (T : ℝ) ^ ((3 + γ) / 4) / Real.sqrt θ) := by
  have hH := hA2.H_nonempty; have hF := hA1.F_pos; have hψ := hA1.ψ_pos
  have hHpos : 0 < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hMpos : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hH.card_pos (card_le_univ H))
  let rc : ℝ := ρ + skewness H E
  have hrc_nn : 0 ≤ rc := add_nonneg hP1.ρ_nonneg (skewness_nonneg H E)
  by_cases hρ_lt : ρ < (1 - κ) ^ 2 / (64 * (H.card : ℝ))
  · obtain ⟨C_v, hCv0, hCv⟩ := hVar
    have heps : 0 < alg2Eps H κ ρ := alg2Eps_pos hH hA2.κ_lt_one hP1.ρ_nonneg hρ_lt
    let A : ℝ := R * C_v + (H.card : ℝ) * R ^ 2 / 2 + φ ^ 2 * (H.card : ℝ) + alg2BetaC V H ψ κ ρ
    let B : ℝ := (H.card : ℝ) * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2
    let K_ρ : ℝ := (1 + 1 / alg2Eps H κ ρ ^ 3) *
      (32 * (H.card : ℝ) ^ 4 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2)
    let C₁ : ℝ := max (2 * (H.card : ℝ) * F * θ ^ 4) (max (A * θ ^ 2 + B) K_ρ)
    have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let D_fac : ℝ := ((Fintype.card V : ℝ) ^ 2 / (H.card : ℝ) ^ 2) *
      (2 * (H.card : ℝ) * (1 + θ⁻¹))
    let invSqrtRC : ℝ := if rc = 0 then 0 else (Real.sqrt rc)⁻¹
    let c₁ : ℝ := Real.sqrt (D_fac * K_ρ) * invSqrtRC
    let c₂ : ℝ := Real.sqrt (D_fac * (2 * (H.card : ℝ) * F))
    let c₃ : ℝ := Real.sqrt (D_fac * (A * θ ^ 2 + B))
    let C₂ : ℝ := max ((H.card : ℝ) * ψ / Real.sqrt θ) (max c₁ (max c₂ c₃))
    have hc₂ : 0 < c₂ := Real.sqrt_pos.mpr (by positivity)
    have hC₂ : 0 < C₂ := lt_of_lt_of_le hc₂ (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
    refine ⟨C₁, hC₁, C₂, hC₂, fun T hT ↦ ?_⟩
    let tR : ℝ := (T : ℝ); have ht1 : (1 : ℝ) ≤ tR := Nat.one_le_cast.mpr hT
    have ht0 : 0 < tR := lt_of_lt_of_le zero_lt_one ht1
    let α : ℝ := tR ^ ((γ - 1) / 2); let β : ℝ := tR ^ (-(1 / 2 : ℝ))
    have hglob := alg2_global_bounds agg byzMsg hA1 hPs (T := T) α β θ
    by_cases ht_le : tR ≤ θ ^ 2
    · refine ⟨?_, ?_⟩
      · have hpow1 : 1 ≤ tR ^ ((1 + γ) / 2) := Real.one_le_rpow ht1 (by linarith)
        have h1 : 2 * (H.card : ℝ) * F * tR ≤
            (2 * (H.card : ℝ) * F * θ ^ 4) * (tR ^ ((1 + γ) / 2) / θ ^ 2) := calc
          2 * (H.card : ℝ) * F * tR ≤ 2 * (H.card : ℝ) * F * θ ^ 2 := by gcongr
          _ = (2 * (H.card : ℝ) * F * θ ^ 4) * (1 / θ ^ 2) := by field_simp [hθ.ne']
          _ ≤ _ := by gcongr
        exact hglob.1.trans (h1.trans (mul_le_mul (le_max_left _ _)
          (le_add_of_nonneg_left (by positivity)) (by positivity) hC₁.le))
      · have h2 : (H.card : ℝ) * ψ * tR =
            ((H.card : ℝ) * ψ / Real.sqrt θ) * (Real.sqrt θ * tR) := by
          field_simp [(Real.sqrt_pos.mpr hθ).ne']
        exact hglob.2.trans (h2 ▸ mul_le_mul (le_max_left _ _) (by
          linarith [mul_nonneg hrc_nn ht0.le,
            div_nonneg (Real.rpow_nonneg ht0.le ((3 + γ) / 4)) (Real.sqrt_nonneg θ)])
          (by positivity) hC₂.le)
    · have ht_gt : θ ^ 2 < tR := lt_of_not_ge ht_le
      have hβθ : β * θ < 1 := by
        rw [show β = (Real.sqrt tR)⁻¹ by dsimp [β]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le],
          inv_mul_lt_iff₀ (Real.sqrt_pos.mpr ht0), mul_one]; exact Real.lt_sqrt_of_sq_lt ht_gt
      obtain ⟨hreg, hviol⟩ := alg2_rpow_step (agg := agg) (byzMsg := byzMsg)
        hP1 hP2 hA1 hA2 hD0 hθ hγ0 hρ_lt hT hPs hPs0 (hCv T hT) hβθ
      change dynamicRegret H C (alg2Primal H Ω C D agg byzMsg α β θ) Pstar T ≤
          A * tR ^ ((1 + γ) / 2) + B * (tR ^ ((1 + γ) / 2) / θ ^ 2) +
            alg2DriftC V H E ψ κ ρ * (tR / θ) at hreg
      change constraintViolation H (Gbenign H D) (alg2Primal H Ω C D agg byzMsg α β θ) T ^ 2 ≤
          ((Fintype.card V : ℝ) ^ 2 / (H.card : ℝ) ^ 2) *
            (2 * (H.card : ℝ) * θ * tR + 2 * (H.card : ℝ) / β) *
            (A * tR ^ ((1 + γ) / 2) + B * (tR ^ ((1 + γ) / 2) / θ ^ 2) +
              alg2DriftC V H E ψ κ ρ * (tR / θ) + 2 * (H.card : ℝ) * F * tR) at hviol
      have hskew_bd : 4 * ρ * (H.card : ℝ) + skewness H E ≤ 4 * (H.card : ℝ) * rc := by
        have h1H : 1 ≤ 4 * (H.card : ℝ) := by
          linarith [show (1 : ℝ) ≤ H.card by exact_mod_cast hH.card_pos]
        have hsk := le_mul_of_one_le_left (skewness_nonneg H E) h1H
        dsimp [rc]; linarith
      have hrho_bd : alg2DriftC V H E ψ κ ρ * (tR / θ) ≤ K_ρ * (rc * (tR / θ)) := by
        have h1 : alg2DriftC V H E ψ κ ρ * (tR / θ) =
            (1 + 1 / alg2Eps H κ ρ ^ 3) *
              (8 * (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2) *
              (tR / θ) * (4 * ρ * (H.card : ℝ) + skewness H E) := by dsimp [alg2DriftC]; ring
        rw [h1]; exact (mul_le_mul_of_nonneg_left hskew_bd (by positivity)).trans_eq
          (by dsimp [K_ρ]; ring)
      have hAB_eq : A * tR ^ ((1 + γ) / 2) + B * (tR ^ ((1 + γ) / 2) / θ ^ 2) =
          (A * θ ^ 2 + B) * (tR ^ ((1 + γ) / 2) / θ ^ 2) := by field_simp [hθ.ne']
      refine ⟨?_, ?_⟩
      · have h1 : A * θ ^ 2 + B ≤ C₁ := le_trans (le_max_left _ _) (le_max_right _ _)
        have h2 : K_ρ ≤ C₁ := le_trans (le_max_right _ _) (le_max_right _ _)
        have hs1 := mul_le_mul_of_nonneg_right h1
          (div_nonneg (Real.rpow_nonneg ht0.le ((1 + γ) / 2)) (sq_nonneg θ))
        have hs2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hrc_nn (div_nonneg ht0.le hθ.le))
        have hsum : A * tR ^ ((1 + γ) / 2) + B * (tR ^ ((1 + γ) / 2) / θ ^ 2) +
            alg2DriftC V H E ψ κ ρ * (tR / θ) ≤
            C₁ * (rc * (tR / θ) + tR ^ ((1 + γ) / 2) / θ ^ 2) := by
          rw [hAB_eq]; linarith
        exact hreg.trans hsum
      · have hfac1 : 2 * (H.card : ℝ) * θ * tR + 2 * (H.card : ℝ) / β ≤
            2 * (H.card : ℝ) * (1 + θ⁻¹) * (θ * tR) := by
          have hβ_inv : β⁻¹ = tR ^ (1 / 2 : ℝ) := by
            dsimp [β]; rw [← Real.rpow_neg ht0.le]; norm_num
          have hle_t : tR ^ (1 / 2 : ℝ) ≤ tR :=
            (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)).trans_eq (Real.rpow_one tR)
          rw [div_eq_mul_inv, hβ_inv]
          have h0 : 2 * (H.card : ℝ) * tR ^ (1 / 2 : ℝ) ≤ 2 * (H.card : ℝ) * tR := by gcongr
          have h1 : 2 * (H.card : ℝ) * tR = 2 * (H.card : ℝ) * θ⁻¹ * (θ * tR) := by
            field_simp [hθ.ne']
          linarith
        have hrc_eq : rc = (invSqrtRC * rc) ^ 2 := by
          dsimp [invSqrtRC]; split_ifs with h0
          · simp [h0]
          · rw [mul_pow, inv_pow, Real.sq_sqrt hrc_nn]; field_simp [h0]
        have hpow : tR * tR ^ ((1 + γ) / 2) = (tR ^ ((3 + γ) / 4)) ^ 2 := by
          conv_lhs => lhs; rw [← Real.rpow_one tR]
          rw [← Real.rpow_add ht0, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]
          congr 1; norm_num; ring
        have hD_le : ((Fintype.card V : ℝ) ^ 2 / (H.card : ℝ) ^ 2) *
            (2 * (H.card : ℝ) * θ * tR + 2 * (H.card : ℝ) / β) ≤ D_fac * (θ * tR) := by
          rw [show D_fac * (θ * tR) = ((Fintype.card V : ℝ) ^ 2 / (H.card : ℝ) ^ 2) *
            (2 * (H.card : ℝ) * (1 + θ⁻¹) * (θ * tR)) by dsimp [D_fac]; ring]
          exact mul_le_mul_of_nonneg_left hfac1 (by positivity)
        have hR_le : A * tR ^ ((1 + γ) / 2) + B * (tR ^ ((1 + γ) / 2) / θ ^ 2) +
            alg2DriftC V H E ψ κ ρ * (tR / θ) + 2 * (H.card : ℝ) * F * tR ≤
            K_ρ * (rc * (tR / θ)) + (A * θ ^ 2 + B) * (tR ^ ((1 + γ) / 2) / θ ^ 2) +
              2 * (H.card : ℝ) * F * tR := by
          rw [hAB_eq]; linarith [hrho_bd]
        have hc_nn : 0 ≤ A * tR ^ ((1 + γ) / 2) + B * (tR ^ ((1 + γ) / 2) / θ ^ 2) +
            alg2DriftC V H E ψ κ ρ * (tR / θ) + 2 * (H.card : ℝ) * F * tR := by
          dsimp only [A, B, alg2BetaC, alg2DriftC]
          positivity [hA1.R_pos.le, hCv0, hP1.ρ_nonneg, skewness_nonneg H E]
        have hprod : constraintViolation H (Gbenign H D)
              (alg2Primal H Ω C D agg byzMsg α β θ) T ^ 2 ≤
            (c₁ * (rc * tR)) ^ 2 + (c₂ * (Real.sqrt θ * tR)) ^ 2 +
              (c₃ * (tR ^ ((3 + γ) / 4) / Real.sqrt θ)) ^ 2 := by
          have hp := hviol.trans (mul_le_mul hD_le hR_le hc_nn (by dsimp [D_fac]; positivity))
          have ht1_sq : D_fac * (θ * tR) * (K_ρ * (rc * (tR / θ))) = (c₁ * (rc * tR)) ^ 2 := calc
            D_fac * (θ * tR) * (K_ρ * (rc * (tR / θ)))
                = (D_fac * K_ρ) * rc * tR ^ 2 := by field_simp [hθ.ne']
              _ = (Real.sqrt (D_fac * K_ρ)) ^ 2 * (invSqrtRC * rc) ^ 2 * tR ^ 2 := by
                  rw [Real.sq_sqrt (by positivity), ← hrc_eq]
              _ = _ := by dsimp [c₁]; ring
          have hAB_nn : 0 ≤ D_fac * (A * θ ^ 2 + B) := by
            dsimp [D_fac, A, B, alg2BetaC]; positivity [hA1.R_pos.le, hCv0]
          have ht2_sq : D_fac * (θ * tR) * ((A * θ ^ 2 + B) * (tR ^ ((1 + γ) / 2) / θ ^ 2)) =
              (c₃ * (tR ^ ((3 + γ) / 4) / Real.sqrt θ)) ^ 2 := by
            dsimp [c₃]
            rw [mul_pow, div_pow, Real.sq_sqrt hAB_nn, Real.sq_sqrt hθ.le, ← hpow]
            field_simp [hθ.ne']
          have ht3_sq : D_fac * (θ * tR) * (2 * (H.card : ℝ) * F * tR) =
              (c₂ * (Real.sqrt θ * tR)) ^ 2 := by
            dsimp [c₂]
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hθ.le]; ring
          linarith
        have hle := le_add3_of_sq_le (show 0 ≤ c₁ * (rc * tR) by positivity)
          (show 0 ≤ c₂ * (Real.sqrt θ * tR) by positivity)
          (show 0 ≤ c₃ * (tR ^ ((3 + γ) / 4) / Real.sqrt θ) by positivity) hprod
        have h1 : c₁ ≤ C₂ := le_trans (le_max_left _ _) (le_max_right _ _)
        have h2 : c₂ ≤ C₂ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _))
        have h3 : c₃ ≤ C₂ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _))
        have hs1 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hrc_nn ht0.le)
        have hs2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.sqrt_nonneg θ) ht0.le)
        have hs3 := mul_le_mul_of_nonneg_right h3
          (div_nonneg (Real.rpow_nonneg ht0.le ((3 + γ) / 4)) (Real.sqrt_nonneg θ))
        linarith
  · have hρ_eq : ρ = (1 - κ) ^ 2 / (64 * (H.card : ℝ)) := le_antisymm hρ (not_lt.mp hρ_lt)
    have hρ_pos : 0 < ρ := by
      rw [hρ_eq]; exact div_pos (sq_pos_of_pos (sub_pos.mpr hA2.κ_lt_one)) (by positivity)
    refine ⟨2 * (H.card : ℝ) * F * θ / ρ, by positivity, (H.card : ℝ) * ψ / ρ, by positivity,
      fun T hT ↦ ?_⟩
    have hglob := alg2_global_bounds agg byzMsg hA1 hPs (T := T)
      ((T : ℝ) ^ ((γ - 1) / 2)) ((T : ℝ) ^ (-(1 / 2 : ℝ))) θ
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    refine ⟨hglob.1.trans ?_, hglob.2.trans ?_⟩
    · rw [show 2 * (H.card : ℝ) * F * (T : ℝ) =
        (2 * (H.card : ℝ) * F * θ / ρ) * (ρ * ((T : ℝ) / θ)) by field_simp [hρ_pos.ne', hθ.ne']]
      exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (skewness_nonneg H E)) (by positivity)) (by positivity))
        (by positivity)
    · rw [show (H.card : ℝ) * ψ * (T : ℝ) = ((H.card : ℝ) * ψ / ρ) * (ρ * (T : ℝ)) by
        field_simp [hρ_pos.ne']]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnn := add_nonneg (mul_nonneg (skewness_nonneg H E) hT0)
        (add_nonneg (mul_nonneg (Real.sqrt_nonneg θ) hT0)
          (div_nonneg (Real.rpow_nonneg hT0 ((3 + γ) / 4)) (Real.sqrt_nonneg θ)))
      linarith

/-- First part of Remark 2 (`\label{r2-t2}`): choosing `θ = (2 H F)⁻¹` yields linear dynamic
regret and linear accumulative constraint violation. -/
theorem remark_two_linear {F R φ ψTilde ψ κtilde κ ρ γ : ℝ}
    {Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin d)}
    (hP1 : PropertyOne G H agg ρ E) (hP2 : PropertyTwo G H agg)
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hA2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hρ : ρ ≤ (1 - κ) ^ 2 / (64 * (H.card : ℝ)))
    (hPs : ∀ t : ℕ, 1 ≤ t → IsInstOptimal H Ω C (Gbenign H D) t (Pstar t))
    (hPs0 : ∀ i : ↥H, Pstar 0 i ∈ Ω i.1)
    (hVar : ∃ C_v ≥ 0, ∀ T : ℕ, 1 ≤ T →
      ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥H, ‖Pstar t i - Pstar (t - 1) i‖ ≤ C_v * (T : ℝ) ^ γ) :
    let θ : ℝ := (2 * (H.card : ℝ) * F)⁻¹
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ T : ℕ, 1 ≤ T →
      let α : ℝ := (T : ℝ) ^ ((γ - 1) / 2)
      let β : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
      dynamicRegret H C (alg2Primal H Ω C D agg byzMsg α β θ) Pstar T ≤ C₁ * (T : ℝ) ∧
        constraintViolation H (Gbenign H D)
          (alg2Primal H Ω C D agg byzMsg α β θ) T ≤ C₂ * (T : ℝ) := by
  have hHpos : 0 < (H.card : ℝ) := Nat.cast_pos.mpr hA2.H_nonempty.card_pos
  let θ : ℝ := (2 * (H.card : ℝ) * F)⁻¹
  have hθ : 0 < θ := inv_pos.mpr (mul_pos (mul_pos (by norm_num) hHpos) hA1.F_pos)
  obtain ⟨C₁', hC₁', C₂', hC₂', hthm⟩ := theorem_two (agg := agg) (byzMsg := byzMsg)
    hP1 hP2 hA1 hA2 hD0 hθ hγ0 hρ hPs hPs0 hVar
  let K₁ : ℝ := C₁' * ((ρ + skewness H E) / θ + 1 / θ ^ 2)
  let K₂ : ℝ := C₂' * ((ρ + skewness H E) + Real.sqrt θ + 1 / Real.sqrt θ)
  have hK₁ : 0 < K₁ := mul_pos hC₁' (add_pos_of_nonneg_of_pos
    (div_nonneg (add_nonneg hP1.ρ_nonneg (skewness_nonneg H E)) hθ.le) (by positivity))
  have hK₂ : 0 < K₂ := mul_pos hC₂' (by positivity [hP1.ρ_nonneg, skewness_nonneg H E])
  refine ⟨K₁, hK₁, K₂, hK₂, fun T hT ↦ ?_⟩
  obtain ⟨hreg, hviol⟩ := hthm T hT
  have ht1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hT_reg : (T : ℝ) ^ ((1 + γ) / 2) ≤ (T : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans_eq (Real.rpow_one _)
  have hT_viol : (T : ℝ) ^ ((3 + γ) / 4) ≤ (T : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans_eq (Real.rpow_one _)
  refine ⟨hreg.trans ?_, hviol.trans ?_⟩
  · have h1 : (ρ + skewness H E) * ((T : ℝ) / θ) + (T : ℝ) ^ ((1 + γ) / 2) / θ ^ 2 ≤
        ((ρ + skewness H E) / θ + 1 / θ ^ 2) * (T : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hT_reg (sq_nonneg θ)
      linarith [show (ρ + skewness H E) * ((T : ℝ) / θ) =
        ((ρ + skewness H E) / θ) * (T : ℝ) by ring,
        show (T : ℝ) / θ ^ 2 = (1 / θ ^ 2) * (T : ℝ) by ring]
    exact (mul_le_mul_of_nonneg_left h1 hC₁'.le).trans_eq (by dsimp [K₁]; ring)
  · have h2 : (ρ + skewness H E) * (T : ℝ) + Real.sqrt θ * (T : ℝ) +
        (T : ℝ) ^ ((3 + γ) / 4) / Real.sqrt θ ≤
        ((ρ + skewness H E) + Real.sqrt θ + 1 / Real.sqrt θ) * (T : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hT_viol (Real.sqrt_nonneg θ)
      linarith [show (T : ℝ) / Real.sqrt θ = (1 / Real.sqrt θ) * (T : ℝ) by ring]
    exact (mul_le_mul_of_nonneg_left h2 hC₂'.le).trans_eq (by dsimp [K₂]; ring)

/-- Second part of Remark 2 (`\label{r2-t2}`): when `ρ = 0` and `χ = 0` (so `E` is doubly
stochastic), choosing `θ = T^{-c}` with `c ∈ (0, (1 - γ) / 4)` (which implies `γ < 1`) yields
sublinear dynamic regret and sublinear accumulative constraint violation matching Theorem 1. -/
theorem remark_two_sublinear {F R φ ψTilde ψ κtilde κ ρ γ c : ℝ}
    {Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin d)}
    (hP1 : PropertyOne G H agg ρ E) (hP2 : PropertyTwo G H agg)
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hA2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hρ0 : ρ = 0) (hχ0 : skewness H E = 0)
    (hγ0 : 0 ≤ γ) (hc0 : 0 < c) (hc1 : c < (1 - γ) / 4)
    (hPs : ∀ t : ℕ, 1 ≤ t → IsInstOptimal H Ω C (Gbenign H D) t (Pstar t))
    (hPs0 : ∀ i : ↥H, Pstar 0 i ∈ Ω i.1)
    (hVar : ∃ C_v ≥ 0, ∀ T : ℕ, 1 ≤ T →
      ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥H, ‖Pstar t i - Pstar (t - 1) i‖ ≤ C_v * (T : ℝ) ^ γ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ T : ℕ, 1 ≤ T →
      let α : ℝ := (T : ℝ) ^ ((γ - 1) / 2)
      let β : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
      let θ : ℝ := (T : ℝ) ^ (-c)
      dynamicRegret H C (alg2Primal H Ω C D agg byzMsg α β θ) Pstar T ≤
          C₁ * (T : ℝ) ^ ((1 + γ) / 2 + 2 * c) ∧
        constraintViolation H (Gbenign H D) (alg2Primal H Ω C D agg byzMsg α β θ) T ≤
          C₂ * (T : ℝ) ^ max (1 - c / 2) ((3 + γ) / 4 + c / 2) := by
  have hH := hA2.H_nonempty; have hF := hA1.F_pos; have hψ := hA1.ψ_pos
  have hHpos : 0 < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hMpos : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hH.card_pos (card_le_univ H))
  obtain ⟨C_v, hCv0, hCv⟩ := hVar
  have heps : 0 < alg2Eps H κ ρ := by
    dsimp [alg2Eps]; rw [hρ0, zero_mul, Real.sqrt_zero]; linarith [hA2.κ_lt_one]
  let A : ℝ := R * C_v + (H.card : ℝ) * R ^ 2 / 2 + φ ^ 2 * (H.card : ℝ) + alg2BetaC V H ψ κ ρ
  let B : ℝ := (H.card : ℝ) * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2
  let C₁ : ℝ := max (2 * (H.card : ℝ) * F) (A + B)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C₂ : ℝ := max ((H.card : ℝ) * ψ)
    (Real.sqrt (((Fintype.card V : ℝ) ^ 2 / (H.card : ℝ) ^ 2) * (4 * (H.card : ℝ)) *
      (C₁ + 2 * (H.card : ℝ) * F)))
  have hC₂ : 0 < C₂ := lt_of_lt_of_le (mul_pos hHpos hψ) (le_max_left _ _)
  refine ⟨C₁, hC₁, C₂, hC₂, fun T hT ↦ ?_⟩
  let tR : ℝ := (T : ℝ); have ht1 : (1 : ℝ) ≤ tR := Nat.one_le_cast.mpr hT
  have ht0 : 0 < tR := lt_of_lt_of_le zero_lt_one ht1
  let α : ℝ := tR ^ ((γ - 1) / 2); let β : ℝ := tR ^ (-(1 / 2 : ℝ)); let θ : ℝ := tR ^ (-c)
  rcases Nat.eq_or_lt_of_le hT with rfl | hT2
  · have hglob := alg2_global_bounds agg byzMsg hA1 hPs (T := 1) α β θ
    have h1_reg : 2 * (H.card : ℝ) * F * ((1 : ℕ) : ℝ) ≤
        C₁ * ((1 : ℕ) : ℝ) ^ ((1 + γ) / 2 + 2 * c) := by
      rw [Nat.cast_one, Real.one_rpow, mul_one, mul_one]; exact le_max_left _ _
    have h1_viol : (H.card : ℝ) * ψ * ((1 : ℕ) : ℝ) ≤
        C₂ * ((1 : ℕ) : ℝ) ^ max (1 - c / 2) ((3 + γ) / 4 + c / 2) := by
      rw [Nat.cast_one, Real.one_rpow, mul_one, mul_one]; exact le_max_left _ _
    exact ⟨hglob.1.trans h1_reg, hglob.2.trans h1_viol⟩
  · have ht_gt1 : (1 : ℝ) < tR := Nat.one_lt_cast.mpr hT2
    have hθ : 0 < θ := Real.rpow_pos_of_pos ht0 _
    have hβθ : β * θ < 1 := by
      dsimp [β, θ]; rw [← Real.rpow_add ht0]
      exact Real.rpow_lt_one_of_one_lt_of_neg ht_gt1 (by linarith)
    have hρ_lt : ρ < (1 - κ) ^ 2 / (64 * (H.card : ℝ)) := by
      rw [hρ0]; exact div_pos (sq_pos_of_pos (sub_pos.mpr hA2.κ_lt_one)) (by positivity)
    obtain ⟨hreg, hviol⟩ := alg2_rpow_step (agg := agg) (byzMsg := byzMsg)
      hP1 hP2 hA1 hA2 hD0 hθ hγ0 hρ_lt hT hPs hPs0 (hCv T hT) hβθ
    have hrho_zero : alg2DriftC V H E ψ κ ρ * (tR / θ) = 0 := by
      dsimp [alg2DriftC]; rw [hρ0, hχ0]; ring
    let e_reg : ℝ := (1 + γ) / 2 + 2 * c
    have hθ2 : tR ^ ((1 + γ) / 2) / θ ^ 2 = tR ^ e_reg := by
      dsimp [θ, e_reg]
      rw [← Real.rpow_natCast (tR ^ (-c)) 2, ← Real.rpow_mul ht0.le, ← Real.rpow_sub ht0]
      congr 1; norm_num; ring
    have hAnn : 0 ≤ A := by dsimp [A, alg2BetaC]; positivity [hA1.R_pos.le, hCv0]
    have hcore : A * tR ^ ((1 + γ) / 2) + B * (tR ^ ((1 + γ) / 2) / θ ^ 2) ≤ C₁ * tR ^ e_reg := by
      have hpow_reg : tR ^ ((1 + γ) / 2) ≤ tR ^ e_reg :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by dsimp [e_reg]; linarith)
      have hAB : A * tR ^ ((1 + γ) / 2) + B * (tR ^ ((1 + γ) / 2) / θ ^ 2) ≤
          (A + B) * tR ^ e_reg := by rw [hθ2]; linarith [mul_le_mul_of_nonneg_left hpow_reg hAnn]
      exact hAB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht0.le _))
    rw [hrho_zero, add_zero] at hreg hviol
    refine ⟨hreg.trans hcore, ?_⟩
    have hfac1 : 2 * (H.card : ℝ) * θ * tR + 2 * (H.card : ℝ) / β ≤
        4 * (H.card : ℝ) * tR ^ (1 - c) := by
      have hθT : θ * tR = tR ^ (1 - c) := by
        dsimp [θ]; conv_lhs => rhs; rw [← Real.rpow_one tR]
        rw [← Real.rpow_add ht0]; congr 1; ring
      have hβ_inv : β⁻¹ = tR ^ (1 / 2 : ℝ) := by
        dsimp [β]; rw [← Real.rpow_neg ht0.le]; norm_num
      have hle_exp : tR ^ (1 / 2 : ℝ) ≤ tR ^ (1 - c) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      rw [mul_assoc _ θ tR, hθT, div_eq_mul_inv, hβ_inv]
      linarith [mul_le_mul_of_nonneg_left hle_exp (by positivity : 0 ≤ 2 * (H.card : ℝ))]
    let e_max : ℝ := max 1 e_reg
    have hfac2 : A * tR ^ ((1 + γ) / 2) + B * (tR ^ ((1 + γ) / 2) / θ ^ 2) +
        2 * (H.card : ℝ) * F * tR ≤ (C₁ + 2 * (H.card : ℝ) * F) * tR ^ e_max := by
      have h1 := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right (1 : ℝ) e_reg)
      have h2 : tR ≤ tR ^ e_max :=
        (Real.rpow_one tR).symm.trans_le (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _))
      linarith [hcore, mul_le_mul_of_nonneg_left h1 hC₁.le,
        mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (H.card : ℝ) * F by positivity)]
    let e_viol : ℝ := max (1 - c / 2) ((3 + γ) / 4 + c / 2)
    have hexp_eq : 2 * e_viol = 1 - c + e_max := by
      dsimp [e_viol, e_max, e_reg]
      rw [mul_max_of_nonneg _ _ (by norm_num), add_max]; congr 1 <;> ring
    have hc_nn : 0 ≤ A * tR ^ ((1 + γ) / 2) + B * (tR ^ ((1 + γ) / 2) / θ ^ 2) +
        2 * (H.card : ℝ) * F * tR := by
      dsimp only [A, B, alg2BetaC]; positivity [hA1.R_pos.le, hCv0]
    have hbound := hviol.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfac1 (by positivity))
      hfac2 hc_nn (by positivity))
    have hrhs_sq : ((Fintype.card V : ℝ) ^ 2 / (H.card : ℝ) ^ 2) *
        (4 * (H.card : ℝ) * tR ^ (1 - c)) * ((C₁ + 2 * (H.card : ℝ) * F) * tR ^ e_max) =
        ((Real.sqrt (((Fintype.card V : ℝ) ^ 2 / (H.card : ℝ) ^ 2) * (4 * (H.card : ℝ)) *
          (C₁ + 2 * (H.card : ℝ) * F))) * tR ^ e_viol) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (tR ^ e_viol) 2,
        ← Real.rpow_mul ht0.le, show e_viol * ((2 : ℕ) : ℝ) = 2 * e_viol by norm_num; ring,
        hexp_eq, Real.rpow_add ht0]; ring
    rw [hrhs_sq] at hbound
    exact (abs_le_of_sq_le_sq' (hbound.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht0.le _)) 2))
      (by positivity)).2

end MainTheorem

end Papers.arxiv_2508_08658
