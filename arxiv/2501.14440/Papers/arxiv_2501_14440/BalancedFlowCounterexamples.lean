module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhiraj Patel, Anton Savostianov, Michael T.
   Schaub, "Convergence of gradient based training for linear Graph Neural Networks",
   arXiv:2501.14440 (v1), https://arxiv.org/abs/2501.14440. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14440.BalancedFlow

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Optimization.FirstOrder.LocalPLBall
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Unrepaired Eq. (4.4) / Line 680 and Non-Vacuity Witness for Theorem 4.4

Formal verification of three typographical discrepancies in Section 4 (`A07_paper1.tex`, lines
619–621 and line 680) together with an intended-domain non-vacuity witness for repaired Theorem 4.4
(`balanced_gradientFlow_convergence`):

1. **`printed_eq_bal_init_cond_exponent_counterexample`**:
   Refutes the literal printed Eq. (4.4) (`\label{eqn:bal_init_cond}`, line 619) with exponent
   `2H` on `σ_{kBar}(W_1(0))`. Constructs an explicit `H = 1` linear GNN on a connected 2-node
   graph with `S = selfLoopAdjMatrix G` where all hypotheses of Theorem 4.4 hold with the printed
   exponent `2H = 2`, yet the unique global gradient flow converges to the saddle point `0` with
   strictly positive excess loss `relativeLoss X S ι Y 0 = 1 > 0` and
   `weightProduct 0 ≠ Y * matrixMoorePenrose R`.
2. **`printed_eq_bal_init_cond_dim_counterexample`**:
   Refutes the literal printed `m = \bar{n} d_x` on line 621 (`A07_paper1.tex:621`). Constructs an
   explicit `H = 1` linear GNN (`d_x = 1`, `d_1 = d_y = 64`, `n̄ = 1`) where all hypotheses of
   Theorem 4.4 hold with the repaired exponent `2H + 2 = 4` and the printed `m_printed = n̄ d_x`,
   yet the unique gradient flow converges to the saddle point `0` with strictly positive excess
   loss and wrong limit product.
3. **`printed_line680_pseudoinverse_counterexample`**:
   Refutes the literal inequality on line 680 (`A07_paper1.tex:680`) where the Moore–Penrose
   pseudoinverse `†` on `(X S^H)_{*ℐ}` is omitted in `Y (X S^H)_{*ℐ}`.
4. **`balanced_gradientFlow_convergence_witness`**:
   Jointly satisfies all hypotheses of repaired Theorem 4.4 (`balanced_gradientFlow_convergence`)
   on a connected 3-node path graph with self-loop shift operator `S = selfLoopAdjMatrix G`,
   `H = 2`, rank-deficient projected feature matrix `R` (`rank = 1 < 2`), non-zero labels `Y`, and
   strictly positive initial relative loss `relativeLoss X S ι Y W₀ > 0`.

## Main declarations

- `Papers.arxiv_2501_14440.printed_eq_bal_init_cond_exponent_counterexample`
- `Papers.arxiv_2501_14440.printed_eq_bal_init_cond_dim_counterexample`
- `Papers.arxiv_2501_14440.printed_line680_pseudoinverse_counterexample`
- `Papers.arxiv_2501_14440.balanced_gradientFlow_convergence_witness`

## Source correspondence

Corresponds to `A07_paper1.tex` (`arXiv:2501.14440v1`), Section 4,
Theorem 4.4 (`\label{eqn:bal_init_cond}`, lines 610–623) and line 680. See
`Papers/arxiv_2501_14440/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2501_14440

open Filter Matrix Metric SimpleGraph Set Topology
open scoped ContDiff Gradient InnerProductSpace Topology

/-! ### 1. Spectral, Pseudoinverse, and Scalar ODE Helpers -/

section CounterexampleHelpers

private lemma norm_toLp_single_fin {n : ℕ} (i₀ : Fin n) (c : ℝ) :
    ‖(WithLp.toLp 2 (Pi.single i₀ c) : EuclideanSpace ℝ (Fin n))‖ = |c| := by
  have hsq : ‖(WithLp.toLp 2 (Pi.single i₀ c) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = |c| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (abs_nonneg c))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma singleEntry_rank_and_sv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {c : ℝ} (hc : 0 < c) :
    let M : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c else 0
    M.rank = 1 ∧ M.singularValue 0 = c ∧ smallestPosSingularValue M = c := by
  intro M
  have hrank_le : M.rank ≤ 1 := by
    have hrange_le : LinearMap.range M.mulVecLin ≤
        Submodule.span ℝ {Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ)} := by
      rintro y ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨c * x ⟨0, hn⟩, ?_⟩
      ext i
      change (c * x ⟨0, hn⟩) • (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) i =
        (M *ᵥ x) i
      change ((c * x ⟨0, hn⟩) • (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ))) i = (M *ᵥ x) i
      rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      by_cases hi : i = ⟨0, hm⟩
      · subst hi
        rw [Pi.single_eq_same, mul_one, Finset.sum_eq_single ⟨0, hn⟩]
        · simp [M]
        · intro b _ hb
          have hbn : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
          simp [M, hbn]
        · simp
      · have hin : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        rw [Pi.single_eq_of_ne hi, mul_zero]
        exact (Finset.sum_eq_zero fun b _ ↦ by simp [M, hin]).symm
    have hne : (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) ≠ 0 := fun h0 ↦ by
      have hv := congrFun h0 ⟨0, hm⟩
      simp at hv
    exact (Submodule.finrank_mono hrange_le).trans (finrank_span_singleton hne).le
  have hrank_pos : 0 < M.rank := by
    by_contra h0
    have hr0 : M.rank = 0 := Nat.eq_zero_of_not_pos h0
    have hlin0 : M.mulVecLin = 0 := by
      have hfin0 : Module.finrank ℝ (LinearMap.range M.mulVecLin) = 0 := by
        simpa [Matrix.rank] using hr0
      rwa [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hfin0
    have h00 : M ⟨0, hm⟩ ⟨0, hn⟩ = 0 := by
      have h1 := congrFun (LinearMap.congr_fun hlin0 (Pi.single ⟨0, hn⟩ 1)) ⟨0, hm⟩
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using h1
    simp only [M, Matrix.of_apply, and_self, ↓reduceIte] at h00
    exact hc.ne' h00
  have hrank : M.rank = 1 := le_antisymm hrank_le hrank_pos
  have hsv0 : M.singularValue 0 = c := by
    rw [Matrix.singularValue_zero_eq_spectralNorm]
    refine le_antisymm ?_ ?_
    · rw [Matrix.spectralNorm_le_iff hc.le]
      intro x
      have hMx : M.toEuclideanLin x =
          WithLp.toLp 2 (Pi.single ⟨0, hm⟩ (c * x.ofLp ⟨0, hn⟩)) := by
        ext i
        change (M *ᵥ x.ofLp) i =
          (Pi.single (⟨0, hm⟩ : Fin m) (c * x.ofLp ⟨0, hn⟩) : Fin m → ℝ) i
        rw [Matrix.mulVec, dotProduct]
        by_cases hi : i = ⟨0, hm⟩
        · subst hi
          rw [Pi.single_eq_same, Finset.sum_eq_single ⟨0, hn⟩]
          · simp [M]
          · intro b _ hb
            have hbn : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
            simp [M, hbn]
          · simp
        · have hin : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
          rw [Pi.single_eq_of_ne hi]
          exact Finset.sum_eq_zero fun b _ ↦ by simp [M, hin]
      rw [hMx, norm_toLp_single_fin, abs_mul, abs_of_pos hc]
      have hx0 : |x.ofLp ⟨0, hn⟩| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x ⟨0, hn⟩
      exact mul_le_mul_of_nonneg_left hx0 hc.le
    · let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))
      have he₀_norm : ‖e₀‖ = 1 := by rw [norm_toLp_single_fin, abs_one]
      have hMe₀ : M.toEuclideanLin e₀ = WithLp.toLp 2 (Pi.single ⟨0, hm⟩ c) := by
        ext i
        change (M *ᵥ Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) i =
          (Pi.single (⟨0, hm⟩ : Fin m) c : Fin m → ℝ) i
        rw [Matrix.mulVec_single]
        by_cases hi : i = ⟨0, hm⟩
        · subst hi; simp [M]
        · have hin : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [M, hi, hin]
      have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm M e₀
      rwa [hMe₀, he₀_norm, mul_one, norm_toLp_single_fin, abs_of_pos hc] at hbd
  have hsgs : smallestPosSingularValue M = c := by
    rw [smallestPosSingularValue_def, hrank]
    simp [hsv0]
  exact ⟨hrank, hsv0, hsgs⟩

private lemma singleEntry_moorePenrose {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {c : ℝ} (hc : c ≠ 0) :
    matrixMoorePenrose
        (Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c else 0) =
      Matrix.of fun (i : Fin n) (j : Fin m) ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c⁻¹ else 0 := by
  let R : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c else 0
  let Rinv : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c⁻¹ else 0
  change matrixMoorePenrose R = Rinv
  have hRRinv : R * Rinv =
      Matrix.of fun (i j : Fin m) ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hn⟩]
    · by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;>
        simp [R, Rinv, hi, hj, mul_inv_cancel₀ hc]
    · intro b _ hb
      have hbn : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [R, hbn]
    · simp
  have hRinvR : Rinv * R =
      Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hm⟩]
    · by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;>
        simp [R, Rinv, hi, hj, inv_mul_cancel₀ hc]
    · intro b _ hb
      have hbn : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [Rinv, hbn]
    · simp
  have h1 : R * Rinv * R = R := by
    rw [hRRinv]
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hm⟩]
    · by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0 <;> simp [R, ha, hb]
    · intro k _ hk
      have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hkn]
    · simp
  have h2 : Rinv * R * Rinv = Rinv := by
    rw [hRinvR]
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hn⟩]
    · by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0 <;> simp [Rinv, ha, hb]
    · intro k _ hk
      have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hkn]
    · simp
  have h3 : (R * Rinv)ᴴ = R * Rinv := by
    ext a b
    rw [Matrix.conjTranspose_apply, hRRinv, Matrix.of_apply, Matrix.of_apply, star_trivial]
    by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0 <;> simp [ha, hb]
  have h4 : (Rinv * R)ᴴ = Rinv * R := by
    ext a b
    rw [Matrix.conjTranspose_apply, hRinvR, Matrix.of_apply, Matrix.of_apply, star_trivial]
    by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0 <;> simp [ha, hb]
  have hmp : LinearMap.IsMoorePenroseInverse R.toEuclideanLin Rinv.toEuclideanLin :=
    Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h1 h2 h3 h4
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_matrixMoorePenrose]
  exact ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse R.toEuclideanLin).mp hmp).symm

private lemma singleEntry_rank_of_ne_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {c : ℝ}
    (hc : c ≠ 0) :
    (Matrix.of fun (i : Fin m) (j : Fin n) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c else 0).rank = 1 := by
  let M : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c else 0
  have hrange_le : LinearMap.range M.mulVecLin ≤
      Submodule.span ℝ {Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ)} := by
    rintro y ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨c * x ⟨0, hn⟩, ?_⟩
    ext i
    change ((c * x ⟨0, hn⟩) • (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ))) i = (M *ᵥ x) i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    by_cases hi : i = ⟨0, hm⟩
    · subst hi
      rw [Pi.single_eq_same, mul_one, Finset.sum_eq_single ⟨0, hn⟩]
      · simp [M]
      · intro b _ hb; have hbn : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h); simp [M, hbn]
      · simp
    · have hin : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      rw [Pi.single_eq_of_ne hi, mul_zero]
      exact (Finset.sum_eq_zero fun b _ ↦ by simp [M, hin]).symm
  have hne_basis : (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) ≠ 0 := fun h0 ↦ by
    have hv := congrFun h0 ⟨0, hm⟩
    simp at hv
  have hrank_le : M.rank ≤ 1 :=
    (Submodule.finrank_mono hrange_le).trans (finrank_span_singleton hne_basis).le
  have hrank_pos : 0 < M.rank := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, LinearMap.ext_iff] at h0
    have hv := congrFun (h0 (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ))) ⟨0, hm⟩
    change (M *ᵥ Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ⟨0, hm⟩ = 0 at hv
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hn⟩] at hv
    · simp [M, hc] at hv
    · intro b _ hb; have hbn : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h); simp [M, hbn]
    · simp
  exact le_antisymm hrank_le hrank_pos

private lemma isBalanced_singleEntry {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hd_pos : ∀ i : Fin (H + 2), 0 < d i) (c : ℝ) :
    IsBalanced (fun (ℓ : Fin (H + 1)) ↦
      Matrix.of fun (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c else 0) := by
  rw [isBalanced_iff]
  intro ℓ
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd_pos ℓ.castSucc.castSucc⟩,
    Finset.sum_eq_single ⟨0, hd_pos ℓ.succ.succ⟩]
  · simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj]
  · intro k _ hk; have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hkn]
  · simp
  · intro k _ hk; have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hkn]
  · simp

private lemma closed_form_saddle_ode {a b c : ℝ} (ha : 0 < a) (hab : b < a) (hc : 0 < c) :
    let u : ℝ → ℝ := fun t ↦ (a * Real.exp (c * t) - b) ^ (-(1 / 2 : ℝ))
    u 0 = (a - b) ^ (-(1 / 2 : ℝ)) ∧
    Tendsto u atTop (𝓝 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      HasDerivAt u (-(a * c / 2) * Real.exp (c * t) * u t ^ 3) t := by
  intro u
  refine ⟨by simp [u], ?_, fun t ht ↦ ?_⟩
  · have hexp : Tendsto (fun t : ℝ ↦ a * Real.exp (c * t) - b) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop (-b)
        (Filter.Tendsto.const_mul_atTop ha
          (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)))
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hexp
  · have hpos_base : 0 < a * Real.exp (c * t) - b := by
      have h1 : 1 ≤ Real.exp (c * t) := Real.one_le_exp (mul_nonneg hc.le ht)
      nlinarith
    have hinner : HasDerivAt (fun s : ℝ ↦ a * Real.exp (c * s) - b)
        (a * (Real.exp (c * t) * c)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      exact ((h1.exp).const_mul a).sub_const b
    have hpow := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos_base.ne')).comp
      t hinner
    refine hpow.congr_deriv ?_
    have hstep :
        -(1 / 2 : ℝ) * (a * Real.exp (c * t) - b) ^ (-(1 / 2 : ℝ) - 1) =
          -(1 / 2 : ℝ) * (u t) ^ 3 := by
      have h1 : (a * Real.exp (c * t) - b) ^ (-(1 / 2 : ℝ) - 1) =
          ((a * Real.exp (c * t) - b) ^ (-(1 / 2 : ℝ))) ^ (3 : ℕ) := by
        have h3 : -(1 / 2 : ℝ) - 1 = (-(1 / 2 : ℝ)) * ((3 : ℕ) : ℝ) := by norm_num
        rw [h3, Real.rpow_mul hpos_base.le, Real.rpow_natCast]
      rw [h1]
    calc -(1 / 2 : ℝ) * (a * Real.exp (c * t) - b) ^ (-(1 / 2 : ℝ) - 1) *
            (a * (Real.exp (c * t) * c))
        = (-(1 / 2 : ℝ) * (u t) ^ 3) * (a * (Real.exp (c * t) * c)) := by rw [hstep]
      _ = -(a * c / 2) * Real.exp (c * t) * u t ^ 3 := by ring

private lemma unique_gradientFlow_of_explicit {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    {W₀ : Weights H d} {W : ℝ → Weights H d} (hW : IsGradientFlow X S ι Y W₀ W)
    {W' : ℝ → Weights H d} (hW' : IsGradientFlow X S ι Y W₀ W') {t : ℝ} (ht : 0 ≤ t) :
    W' t = W t := by
  have hv : ContDiffOn ℝ 1 (fun w ↦ -∇ (lossOnWeightVec X S ι Y) w) Set.univ :=
    (Optimization.contDiffOn_gradient isOpen_univ
      ((contDiff_lossOnWeightVec X S ι Y).of_le (le_top : (1 + 1 : ℕ∞ω) ≤ ⊤)).contDiffOn
      (by decide)).neg
  have hW'_ode := (isGradientFlow_iff_hasDerivAt_weightsVecEquiv X S ι Y W₀ W').mp hW'
  have hW_ode := (isGradientFlow_iff_hasDerivAt_weightsVecEquiv X S ι Y W₀ W).mp hW
  have heq_vec : Set.EqOn (fun s ↦ weightsVecEquiv H d (W' s))
      (fun s ↦ weightsVecEquiv H d (W s)) (Set.Ici 0) :=
    ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv
      (fun s hs ↦ ⟨Set.mem_univ _, (hW'_ode.2 s hs).hasDerivWithinAt⟩)
      (fun s hs ↦ ⟨Set.mem_univ _, (hW_ode.2 s hs).hasDerivWithinAt⟩)
      (by rw [hW'_ode.1, hW_ode.1])
  exact (weightsVecEquiv H d).injective (heq_vec ht)

private lemma hasDerivAt_matrix_of {m n : Type*} [Finite m] [Finite n] (f : m → n → ℝ → ℝ)
    (f' : m → n → ℝ) (t : ℝ) (hf : ∀ i j, HasDerivAt (f i j) (f' i j) t) :
    HasDerivAt (fun s ↦ Matrix.of fun i j ↦ f i j s) (Matrix.of f') t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have h1 : ∀ i, HasFDerivAt (fun s j ↦ f i j s)
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i j)) t :=
    fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hf i j).hasFDerivAt
  have h2 : HasFDerivAt (fun s i j ↦ f i j s)
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i j)) t :=
    hasFDerivAt_pi.mpr h1
  refine h2.hasDerivAt.congr_deriv ?_
  ext i j
  simp

private def twoNodeGraph : SimpleGraph (Fin 2) where
  Adj i j := i ≠ j
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance : DecidableRel twoNodeGraph.Adj := fun i j ↦ inferInstanceAs (Decidable (i ≠ j))

private lemma twoNodeGraph_submatrix_R (c : ℝ) :
    let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) = 0 then c else 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := selfLoopAdjMatrix twoNodeGraph
    let ι : Fin 1 → Fin 2 := ![0]
    (X * S ^ 1).submatrix id ι =
      Matrix.of fun (i : Fin 1) (j : Fin 1) ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c else 0 := by
  intro X S ι
  ext i j; fin_cases i; fin_cases j
  rw [Matrix.submatrix_apply, id_eq, pow_one, Matrix.mul_apply, Fin.sum_univ_two]
  have hS00 : S 0 0 = 1 := by
    change selfLoopAdjMatrix twoNodeGraph 0 0 = 1
    rw [selfLoopAdjMatrix_apply]; simp
  have hS10 : S 1 0 = 1 := by
    change selfLoopAdjMatrix twoNodeGraph 1 0 = 1
    have hadj : twoNodeGraph.Adj 1 0 := by decide
    rw [selfLoopAdjMatrix_apply]; simp [hadj]
  simp [X, ι, hS00, hS10]

private lemma singleEntry_firstWeight_colSpaceProj_eq_zero {d1 : ℕ}
    {cR : ℝ} (hcR : cR ≠ 0) (W₁ : Matrix (Fin d1) (Fin 1) ℝ) :
    let R : Matrix (Fin 1) (Fin 1) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cR else 0
    W₁ * (1 - colSpaceProj R) = 0 := by
  intro R
  have hR_mp : matrixMoorePenrose R = Matrix.of fun (i : Fin 1) (j : Fin 1) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cR⁻¹ else 0 :=
    singleEntry_moorePenrose (m := 1) (n := 1) Nat.zero_lt_one Nat.zero_lt_one hcR
  ext i j; fin_cases j
  rw [colSpaceProj_def, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 1)]
  · have hsub : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - R * matrixMoorePenrose R) 0 0 = 0 := by
      rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 1)]
      · have hR00 : R 0 0 = cR := rfl
        rw [hR00, hR_mp]
        simp [hcR]
      · intro k _ hk; fin_cases k; exact absurd rfl hk
      · simp
    change W₁ i 0 * ((1 : Matrix (Fin 1) (Fin 1) ℝ) - R * matrixMoorePenrose R) 0 0 = 0
    rw [hsub, mul_zero]
  · intro k _ hk; fin_cases k; exact absurd rfl hk
  · simp

private lemma singleEntry_weightProduct_h1 {d : Fin 3 → ℕ} (hd1 : 0 < d 1)
    (W : Weights 1 d) (c₀ c₁ : ℝ)
    (hW0 : ∀ (i : Fin (d 1)) (j : Fin (d 0)), W 0 i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c₀ else 0)
    (hW1 : ∀ (i : Fin (d (Fin.last 2))) (j : Fin (d 1)), W 1 i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c₁ else 0)
    (i : Fin (d (Fin.last 2))) (j : Fin (d 0)) :
    weightProduct W i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c₁ * c₀ else 0 := by
  rw [weightProduct_def]
  change prefixWeightProduct W (1 : Fin 2).succ i j = _
  rw [prefixWeightProduct_succ, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd1⟩]
  · have h0j : prefixWeightProduct W (0 : Fin 2).succ ⟨0, hd1⟩ j =
        if (j : ℕ) = 0 then c₀ else 0 := by
      rw [prefixWeightProduct_succ]
      have hp0_eq : prefixWeightProduct W (0 : Fin 2).castSucc =
          (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) :=
        prefixWeightProduct_zero W
      change (W 0 * prefixWeightProduct W (0 : Fin 2).castSucc) ⟨0, hd1⟩ j = _
      rw [hp0_eq, Matrix.mul_one]
      rw [hW0]; simp
    change W 1 i ⟨0, hd1⟩ * prefixWeightProduct W (0 : Fin 2).succ ⟨0, hd1⟩ j = _
    rw [h0j, hW1]
    by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj]
  · intro k _ hk
    have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
    have h1w : W 1 i k = 0 := by simpa [hkn] using hW1 i k
    rw [h1w, zero_mul]
  · simp

private lemma singleEntry_trainingLoss_h1 {V : Type*} [Fintype V] [DecidableEq V]
    {d : Fin 3 → ℕ} {nBar : ℕ}
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2) (hnBar : 0 < nBar)
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : Fin nBar → V)
    (Y : Matrix (Fin (d (Fin.last 2))) (Fin nBar) ℝ) (W : Weights 1 d)
    (c₀ c₁ cR cY : ℝ)
    (hR : ∀ (i : Fin (d 0)) (j : Fin nBar), (X * S ^ 1).submatrix id ι i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cR else 0)
    (hY : ∀ (i : Fin (d (Fin.last 2))) (j : Fin nBar), Y i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cY else 0)
    (hW0 : ∀ (i : Fin (d 1)) (j : Fin (d 0)), W 0 i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c₀ else 0)
    (hW1 : ∀ (i : Fin (d (Fin.last 2))) (j : Fin (d 1)), W 1 i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c₁ else 0) :
    trainingLoss X S ι Y W =
      (c₁ * c₀ * cR - cY) ^ 2 / ((nBar * d (Fin.last 2) : ℕ) : ℝ) := by
  have hentry : ∀ (i : Fin (d (Fin.last 2))) (j : Fin nBar),
      ((linearGNN S W X).submatrix id ι - Y) i j =
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c₁ * c₀ * cR - cY else 0 := fun i j ↦ by
    rw [Matrix.sub_apply, submatrix_linearGNN, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd0⟩]
    · rw [singleEntry_weightProduct_h1 hd1 W c₀ c₁ hW0 hW1, hR, hY]
      by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj]
    · intro k _ hk
      have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hrk : (X * S ^ 1).submatrix id ι k j = 0 := by simpa [hkn] using hR k j
      rw [hrk, mul_zero]
    · simp
  have hfrob : Matrix.matrixFrobNorm ((linearGNN S W X).submatrix id ι - Y) ^ 2 =
      (c₁ * c₀ * cR - cY) ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq, Finset.sum_eq_single ⟨0, hd2⟩]
    · rw [Finset.sum_eq_single ⟨0, hnBar⟩]
      · simp [hentry]
      · intro j _ hj; have hjn : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h); simp [hentry, hjn]
      · simp
    · intro i _ hi
      have hin : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hentry, hin]
    · simp
  rw [trainingLoss_def, hfrob, Fintype.card_fin]

private lemma singleEntry_partialGradLoss_h1 {V : Type*} [Fintype V] [DecidableEq V]
    {d : Fin 3 → ℕ} {nBar : ℕ}
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2) (hnBar : 0 < nBar)
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : Fin nBar → V)
    (Y : Matrix (Fin (d (Fin.last 2))) (Fin nBar) ℝ) (W : Weights 1 d)
    (u cR cY : ℝ)
    (hR : ∀ (i : Fin (d 0)) (j : Fin nBar), (X * S ^ 1).submatrix id ι i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cR else 0)
    (hY : ∀ (i : Fin (d (Fin.last 2))) (j : Fin nBar), Y i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cY else 0)
    (hW0 : ∀ (i : Fin (d 1)) (j : Fin (d 0)), W 0 i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then u else 0)
    (hW1 : ∀ (i : Fin (d (Fin.last 2))) (j : Fin (d 1)), W 1 i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then u else 0)
    (ℓ : Fin 2) :
    partialGradLoss X S ι Y W ℓ =
      Matrix.of fun (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then
          (2 / ((nBar * d (Fin.last 2) : ℕ) : ℝ)) * cR * u * (cR * u ^ 2 - cY)
        else 0 := by
  have hres : ∀ (i : Fin (d (Fin.last 2))) (j : Fin nBar),
      ((linearGNN S W X).submatrix id ι - Y) i j =
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cR * u ^ 2 - cY else 0 := fun i j ↦ by
    rw [Matrix.sub_apply, submatrix_linearGNN, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd0⟩]
    · rw [singleEntry_weightProduct_h1 hd1 W u u hW0 hW1, hR, hY]
      by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj]; ring
    · intro k _ hk
      have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hrk : (X * S ^ 1).submatrix id ι k j = 0 := by simpa [hkn] using hR k j
      rw [hrk, mul_zero]
    · simp
  rcases ℓ with ⟨ℓv, hℓv⟩
  have hℓ_cases : ℓv = 0 ∨ ℓv = 1 := by omega
  rcases hℓ_cases with rfl | rfl
  · have hℓ0 : (⟨0, hℓv⟩ : Fin 2) = (0 : Fin 2) := rfl
    rw [hℓ0]
    ext i j
    rw [partialGradLoss_eq, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]
    change (2 / ((nBar * d (Fin.last 2) : ℕ) : ℝ)) *
        ((suffixWeightProduct W (0 : Fin 2).succ)ᵀ * ((linearGNN S W X).submatrix id ι - Y) *
          (prefixWeightProduct W (0 : Fin 2).castSucc * (X * S ^ 1).submatrix id ι)ᵀ) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hnBar⟩]
    · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd2⟩]
      · have hsuf : (suffixWeightProduct W (0 : Fin 2).succ)ᵀ i ⟨0, hd2⟩ =
            if (i : ℕ) = 0 then u else 0 := by
          rw [Matrix.transpose_apply]
          change suffixWeightProduct W (1 : Fin 2).castSucc ⟨0, hd2⟩ i = _
          rw [suffixWeightProduct_castSucc, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd2⟩]
          · have hlast : suffixWeightProduct W (1 : Fin 2).succ ⟨0, hd2⟩ ⟨0, hd2⟩ = 1 := by
              change suffixWeightProduct W (Fin.last 2) ⟨0, hd2⟩ ⟨0, hd2⟩ = 1
              rw [suffixWeightProduct_last, Matrix.one_apply_eq]
            rw [hlast, one_mul]
            change W 1 ⟨0, hd2⟩ i = _
            rw [hW1]; simp
          · intro k _ hk
            have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
            change suffixWeightProduct W (Fin.last 2) ⟨0, hd2⟩ k * _ = 0
            rw [suffixWeightProduct_last,
              Matrix.one_apply_ne (fun h ↦ hkn (congrArg Fin.val h).symm), zero_mul]
          · simp
        have hpre : (prefixWeightProduct W (0 : Fin 2).castSucc *
              (X * S ^ 1).submatrix id ι)ᵀ ⟨0, hnBar⟩ j =
            if (j : ℕ) = 0 then cR else 0 := by
          rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd0⟩]
          · have hp0 : prefixWeightProduct W (0 : Fin 2).castSucc j ⟨0, hd0⟩ =
                if (j : ℕ) = 0 then 1 else 0 := by
              change prefixWeightProduct W 0 j ⟨0, hd0⟩ = _
              rw [prefixWeightProduct_zero, Matrix.one_apply]
              by_cases hj : (j : ℕ) = 0
              · have hj0 : j = ⟨0, hd0⟩ := Fin.ext hj; simp [hj0]
              · have hj0 : j ≠ ⟨0, hd0⟩ := fun h ↦ hj (congrArg Fin.val h); simp [hj, hj0]
            rw [hp0, hR]
            by_cases hj : (j : ℕ) = 0 <;> simp [hj]
          · intro k _ hk
            have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
            have hrk : (X * S ^ 1).submatrix id ι k ⟨0, hnBar⟩ = 0 := by
              simpa [hkn] using hR k ⟨0, hnBar⟩
            rw [hrk, mul_zero]
          · simp
        rw [hsuf, hres, hpre]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj]; ring
      · intro k _ hk; have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h); rw [hres]; simp [hkn]
      · simp
    · intro k _ hk
      have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hzero : ((suffixWeightProduct W (0 : Fin 2).succ)ᵀ *
          ((linearGNN S W X).submatrix id ι - Y)) i k = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [hres]; simp [hkn]
      rw [hzero, zero_mul]
    · simp
  · have hℓ1 : (⟨1, hℓv⟩ : Fin 2) = (1 : Fin 2) := rfl
    rw [hℓ1]
    ext i j
    rw [partialGradLoss_eq, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]
    change (2 / ((nBar * d (Fin.last 2) : ℕ) : ℝ)) *
        ((suffixWeightProduct W (1 : Fin 2).succ)ᵀ * ((linearGNN S W X).submatrix id ι - Y) *
          (prefixWeightProduct W (1 : Fin 2).castSucc * (X * S ^ 1).submatrix id ι)ᵀ) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hnBar⟩]
    · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd2⟩]
      · have hsuf : (suffixWeightProduct W (1 : Fin 2).succ)ᵀ i ⟨0, hd2⟩ =
            if (i : ℕ) = 0 then 1 else 0 := by
          rw [Matrix.transpose_apply]
          change suffixWeightProduct W (Fin.last 2) ⟨0, hd2⟩ i = _
          rw [suffixWeightProduct_last, Matrix.one_apply]
          by_cases hi : (i : ℕ) = 0
          · have hi0 : (⟨0, hd2⟩ : Fin (d (Fin.last 2))) = i := Fin.ext hi.symm
            rw [hi0]; simp [← hi0]
          · have hi0 : (⟨0, hd2⟩ : Fin (d (Fin.last 2))) ≠ i :=
              fun h ↦ hi (congrArg Fin.val h).symm
            simp [hi, hi0]
        have hpre : (prefixWeightProduct W (1 : Fin 2).castSucc *
              (X * S ^ 1).submatrix id ι)ᵀ ⟨0, hnBar⟩ j =
            if (j : ℕ) = 0 then cR * u else 0 := by
          rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd0⟩]
          · have hp1 : prefixWeightProduct W (1 : Fin 2).castSucc j ⟨0, hd0⟩ =
                if (j : ℕ) = 0 then u else 0 := by
              change prefixWeightProduct W (0 : Fin 2).succ j ⟨0, hd0⟩ = _
              rw [prefixWeightProduct_succ]
              have hp0_eq : prefixWeightProduct W (0 : Fin 2).castSucc =
                  (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) :=
                prefixWeightProduct_zero W
              change (W 0 * prefixWeightProduct W (0 : Fin 2).castSucc) j ⟨0, hd0⟩ = _
              rw [hp0_eq, Matrix.mul_one]
              change W 0 j ⟨0, hd0⟩ = _
              rw [hW0]; simp
            rw [hp1, hR]
            by_cases hj : (j : ℕ) = 0
            · simp [hj, mul_comm]
            · simp [hj]
          · intro k _ hk
            have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
            have hrk : (X * S ^ 1).submatrix id ι k ⟨0, hnBar⟩ = 0 := by
              simpa [hkn] using hR k ⟨0, hnBar⟩
            rw [hrk, mul_zero]
          · simp
        rw [hsuf, hres, hpre]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj]; ring
      · intro k _ hk; have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h); rw [hres]; simp [hkn]
      · simp
    · intro k _ hk
      have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hzero : ((suffixWeightProduct W (1 : Fin 2).succ)ᵀ *
          ((linearGNN S W X).submatrix id ι - Y)) i k = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [hres]; simp [hkn]
      rw [hzero, zero_mul]
    · simp

private lemma singleEntry_h1_saddle_witness
    {d1 : ℕ} (hd1 : 0 < d1) (u0 cR cY : ℝ)
    (hcR : 0 < cR) (hcY : cY < 0) (hu0 : 0 < u0) :
    let d : Fin 3 → ℕ := ![1, d1, d1]
    let X : Matrix (Fin (d 0)) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ if (j : ℕ) = 0 then cR else 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := selfLoopAdjMatrix twoNodeGraph
    let ι : Fin 1 → Fin 2 := ![0]
    let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cY else 0
    let W₀ : Weights 1 d :=
      fun _ ↦ Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then u0 else 0
    IsBalanced W₀ ∧
    (let R : Matrix (Fin (d 0)) (Fin 1) ℝ := (X * S ^ 1).submatrix id ι
     let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
     W₁ * (1 - colSpaceProj R) = 0) ∧
    (let R : Matrix (Fin (d 0)) (Fin 1) ℝ := (X * S ^ 1).submatrix id ι
     (Y * Rᵀ).rank = 1) ∧
    optimalTrainingLoss X S ι Y = 0 ∧
    trainingLoss X S ι Y W₀ = (u0 ^ 2 * cR - cY) ^ 2 / (d1 : ℝ) ∧
    ∃ W : ℝ → Weights 1 d,
      IsGradientFlow X S ι Y W₀ W ∧
      (∀ W' : ℝ → Weights 1 d, IsGradientFlow X S ι Y W₀ W' → ∀ t ≥ (0 : ℝ), W' t = W t) ∧
      Tendsto W atTop (𝓝 0) ∧
      0 < relativeLoss X S ι Y 0 ∧
      weightProduct (0 : Weights 1 d) ≠ Y * matrixMoorePenrose ((X * S ^ 1).submatrix id ι) := by
  intro d X S ι Y W₀
  have hd_pos : ∀ i : Fin 3, 0 < d i := fun i ↦ by fin_cases i <;> simp [d, hd1]
  let R : Matrix (Fin (d 0)) (Fin 1) ℝ := (X * S ^ 1).submatrix id ι
  have hR_entry : R = Matrix.of fun (i : Fin (d 0)) (j : Fin 1) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cR else 0 := twoNodeGraph_submatrix_R cR
  have hR_pt : ∀ (i : Fin (d 0)) (j : Fin 1),
      R i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cR else 0 :=
    fun i j ↦ by rw [hR_entry, Matrix.of_apply]
  have hY_pt : ∀ (i : Fin (d (Fin.last 2))) (j : Fin 1),
      Y i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cY else 0 := fun i j ↦ rfl
  have hW₀_bal : IsBalanced W₀ := isBalanced_singleEntry hd_pos u0
  have hW₀_cond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
      W₁ * (1 - colSpaceProj R) = 0 := by
    intro W₁
    rw [hR_entry]
    exact singleEntry_firstWeight_colSpaceProj_eq_zero hcR.ne' W₁
  have hYRT_rank : (Y * Rᵀ).rank = 1 := by
    have hYRT : Y * Rᵀ = Matrix.of fun (i : Fin (d (Fin.last 2))) (j : Fin (d 0)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cY * cR else 0 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, hR_entry]
      have hj : (j : ℕ) = 0 := by have h := j.isLt; change (j : ℕ) < 1 at h; omega
      by_cases hi : (i : ℕ) = 0 <;> simp [Y, hi, hj]
    rw [hYRT]
    exact singleEntry_rank_of_ne_zero (hd_pos _) (hd_pos _) (mul_ne_zero hcY.ne hcR.ne')
  have hopt : optimalTrainingLoss X S ι Y = 0 := by
    let Wopt : Weights 1 d := fun ℓ ↦
      Matrix.of fun i j ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (if (ℓ : ℕ) = 0 then (1 : ℝ) else cY * cR⁻¹) else 0
    have hloss_opt : trainingLoss X S ι Y Wopt = 0 := by
      rw [singleEntry_trainingLoss_h1 (hd_pos 0) (hd_pos 1) (hd_pos 2) Nat.zero_lt_one
        X S ι Y Wopt 1 (cY * cR⁻¹) cR cY hR_pt hY_pt (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
      have hc : (cY * cR⁻¹ * 1 * cR - cY) = 0 := by
        rw [mul_one, mul_assoc, inv_mul_cancel₀ hcR.ne', mul_one, sub_self]
      rw [hc, zero_pow two_ne_zero, zero_div]
    exact le_antisymm (hloss_opt ▸ optimalTrainingLoss_le X S ι Y Wopt)
      (optimalTrainingLoss_nonneg X S ι Y)
  have hloss0 : trainingLoss X S ι Y W₀ = (u0 ^ 2 * cR - cY) ^ 2 / (d1 : ℝ) := by
    rw [singleEntry_trainingLoss_h1 (hd_pos 0) (hd_pos 1) (hd_pos 2) Nat.zero_lt_one
      X S ι Y W₀ u0 u0 cR cY hR_pt hY_pt (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    have hlast : d (Fin.last 2) = d1 := rfl
    rw [hlast, Nat.one_mul]
    ring_nf
  let negY : ℝ := -cY
  have hnegY : 0 < negY := neg_pos.mpr hcY
  let b : ℝ := cR * negY⁻¹
  let a : ℝ := b + u0⁻¹ ^ 2
  let c : ℝ := (4 / (d1 : ℝ)) * cR * negY
  have hb_pos : 0 < b := mul_pos hcR (inv_pos.mpr hnegY)
  have hu0_inv_sq : 0 < u0⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hu0)
  have ha_pos : 0 < a := add_pos hb_pos hu0_inv_sq
  have hba : b < a := lt_add_of_pos_right b hu0_inv_sq
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (div_pos (by norm_num) (Nat.cast_pos.mpr hd1)) hcR) hnegY
  obtain ⟨_, hutend, huderiv⟩ := closed_form_saddle_ode ha_pos hba hc_pos
  let u : ℝ → ℝ := fun t ↦ (a * Real.exp (c * t) - b) ^ (-(1 / 2 : ℝ))
  let W : ℝ → Weights 1 d := fun t _ ↦
    Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then u t else 0
  have hW_gf : IsGradientFlow X S ι Y W₀ W := by
    rw [isGradientFlow_iff]
    refine ⟨?_, fun t ht ℓ ↦ ?_⟩
    · ext ℓ i j
      have hu0' : u 0 = u0 := by
        change (a * Real.exp (c * 0) - b) ^ (-(1 / 2 : ℝ)) = u0
        rw [mul_zero, Real.exp_zero, mul_one, show a - b = u0⁻¹ ^ 2 from add_sub_cancel_left b _,
          ← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hu0).le,
          show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = (-1 : ℤ) by norm_num,
          Real.rpow_intCast, _root_.zpow_neg_one, inv_inv]
      dsimp only [W, W₀, Matrix.of_apply]
      split_ifs <;> simp [hu0']
    · have hpg : partialGradLoss X S ι Y (W t) ℓ =
          Matrix.of fun (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) ↦
            if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then
              (2 / (d1 : ℝ)) * cR * u t * (cR * u t ^ 2 + negY)
            else 0 := by
        rw [singleEntry_partialGradLoss_h1 (hd_pos 0) (hd_pos 1) (hd_pos 2) Nat.zero_lt_one
          X S ι Y (W t) (u t) cR cY hR_pt hY_pt (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ℓ]
        ext i j; simp only [Matrix.of_apply]
        split_ifs
        · have hd2 : d (Fin.last 2) = d1 := rfl
          rw [hd2, Nat.one_mul]
          dsimp [negY]; ring
        · rfl
      have hud : HasDerivAt u (-((2 / (d1 : ℝ)) * cR * u t * (cR * u t ^ 2 + negY))) t := by
        refine (huderiv t ht).congr_deriv ?_
        have hpos_b : 0 < a * Real.exp (c * t) - b := by
          have h1 : 1 ≤ Real.exp (c * t) := Real.one_le_exp (mul_nonneg hc_pos.le ht)
          nlinarith
        have hsq : u t ^ 2 = (a * Real.exp (c * t) - b)⁻¹ := by
          dsimp [u]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_b.le,
            show (-(1 / 2 : ℝ)) * (2 : ℕ) = (-1 : ℤ) by norm_num,
            Real.rpow_intCast, _root_.zpow_neg_one]
        have hmul : (a * Real.exp (c * t) - b) * u t ^ 2 = 1 := by
          rw [hsq, mul_inv_cancel₀ hpos_b.ne']
        have hcub :
            ((a * Real.exp (c * t) - b) ^ (-(1 / 2 : ℝ))) ^ 3 = u t * u t ^ 2 := by
          dsimp [u]; ring
        rw [hcub]
        have hexp_eq : a * Real.exp (c * t) * u t ^ 2 = 1 + b * u t ^ 2 := by
          linear_combination hmul
        calc -(a * c / 2) * Real.exp (c * t) * (u t * u t ^ 2)
            = -(c / 2) * u t * (a * Real.exp (c * t) * u t ^ 2) := by ring
          _ = -(c / 2) * u t * (1 + b * u t ^ 2) := by rw [hexp_eq]
          _ = -((2 / (d1 : ℝ)) * cR * u t * (cR * u t ^ 2 + negY)) := by
              dsimp [b, c]
              have hd1_ne : (d1 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd1).ne'
              have hnegY_ne : negY ≠ 0 := hnegY.ne'
              field_simp
              ring
      rw [hpg]
      refine hasDerivAt_matrix_of
        (fun (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) s ↦
          if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then u s else 0)
        (fun (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) ↦
          -(if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then
            (2 / (d1 : ℝ)) * cR * u t * (cR * u t ^ 2 + negY) else 0))
        t fun i j ↦ ?_
      split_ifs
      · exact hud
      · simpa using hasDerivAt_const t (0 : ℝ)
  have hW_tend : Tendsto W atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun ℓ ↦ tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ by
      dsimp only [W, Matrix.of_apply, Pi.zero_apply]
      split_ifs
      · exact hutend
      · exact tendsto_const_nhds
  have hloss_zero_pt : 0 < relativeLoss X S ι Y 0 := by
    rw [relativeLoss_def, hopt, sub_zero,
      singleEntry_trainingLoss_h1 (hd_pos 0) (hd_pos 1) (hd_pos 2) Nat.zero_lt_one
        X S ι Y (0 : Weights 1 d) 0 0 cR cY hR_pt hY_pt
        (fun _ _ ↦ by change (0 : ℝ) = if _ then (0 : ℝ) else 0; simp)
        (fun _ _ ↦ by change (0 : ℝ) = if _ then (0 : ℝ) else 0; simp)]
    have hnum_eq : ((0 : ℝ) * 0 * cR - cY) ^ 2 = negY ^ 2 := by dsimp [negY]; ring
    have hlast : d (Fin.last 2) = d1 := rfl
    rw [hnum_eq, hlast]
    positivity
  have hprod_ne : weightProduct (0 : Weights 1 d) ≠ Y * matrixMoorePenrose R := by
    intro heq
    have h00 := congrFun (congrFun heq ⟨0, hd_pos _⟩) ⟨0, hd_pos _⟩
    have hlhs : weightProduct (0 : Weights 1 d) ⟨0, hd_pos _⟩ ⟨0, hd_pos _⟩ = 0 := by
      rw [singleEntry_weightProduct_h1 (hd_pos 1) (0 : Weights 1 d) 0 0
        (fun _ _ ↦ by change (0 : ℝ) = if _ then (0 : ℝ) else 0; simp)
        (fun _ _ ↦ by change (0 : ℝ) = if _ then (0 : ℝ) else 0; simp)]
      simp
    have hR_mp : matrixMoorePenrose R = Matrix.of fun (i : Fin 1) (j : Fin (d 0)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cR⁻¹ else 0 :=
      hR_entry ▸ singleEntry_moorePenrose (hd_pos 0) Nat.zero_lt_one hcR.ne'
    have hrhs : (Y * matrixMoorePenrose R) ⟨0, hd_pos _⟩ ⟨0, hd_pos _⟩ = cY * cR⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      simp [Y, hR_mp]
    rw [hlhs, hrhs] at h00
    exact (mul_ne_zero hcY.ne (inv_ne_zero hcR.ne')) h00.symm
  exact ⟨hW₀_bal, hW₀_cond, hYRT_rank, hopt, hloss0, W, hW_gf,
    fun W' hW' t ht ↦ unique_gradientFlow_of_explicit X S ι Y hW_gf hW' ht,
    hW_tend, hloss_zero_pt, hprod_ne⟩

end CounterexampleHelpers

/-! ### 2. Counterexample 1: Printed Eq. (4.4) Exponent `2H` vs `2H + 2` -/

section ExponentCounterexample

/-- Refutation of literal printed Eq. (4.4) (`A07_paper1.tex:619`)
with exponent `2H` instead of `2H + 2`: on a connected 2-node graph with self-loop shift operator
`S = selfLoopAdjMatrix G`, `H = 1`, `d = ![1, 1, 1]`, `X = !![100, 0]`, `ι = ![0]`, `Y = !![-1]`,
and balanced initialization `W₀ 0 = W₀ 1 = !![1 / 10]`, every hypothesis of Theorem 4.4 holds with
the printed exponent `2H = 2` (`L(W₀) = 4 ≤ 25 / 4`), yet the unique global gradient flow converges
to the saddle point `0` with excess loss `1 > 0` and `weightProduct 0 ≠ Y * matrixMoorePenrose R`.
-/
theorem printed_eq_bal_init_cond_exponent_counterexample :
    let H : ℕ := 1
    let d : Fin 3 → ℕ := ![1, 1, 1]
    ∃ (G : SimpleGraph (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ)
      (X : Matrix (Fin (d 0)) (Fin 2) ℝ) (ι : Fin 1 → Fin 2)
      (Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℝ) (W₀ : Weights H d),
      let m : ℝ := ((Fintype.card (Fin 1) * d (Fin.last 2) : ℕ) : ℝ)
      let R : Matrix (Fin (d 0)) (Fin 1) ℝ := (X * S ^ H).submatrix id ι
      let kBar : ℕ := min (d (Fin.last 2)) R.rank
      G.Adj 0 1 ∧
      IsGraphShiftOperator G S ∧
      (∀ ℓ : Fin H, d (Fin.last 2) ≤ d ℓ.castSucc.succ) ∧
      0 < Fintype.card (Fin 1) * d (Fin.last 2) ∧
      0 < smallestPosSingularValue R ∧
      (Y * Rᵀ).rank = kBar ∧
      IsBalanced W₀ ∧
      (let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
       W₁ * (1 - colSpaceProj R) = 0) ∧
      (W₀ 0).rank = kBar ∧
      relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H) *
          smallestPosSingularValue R ^ 2 ∧
      ∃ W : ℝ → Weights H d,
        IsGradientFlow X S ι Y W₀ W ∧
        (∀ W' : ℝ → Weights H d, IsGradientFlow X S ι Y W₀ W' → ∀ t ≥ (0 : ℝ), W' t = W t) ∧
        Tendsto W atTop (𝓝 0) ∧
        0 < relativeLoss X S ι Y 0 ∧
        weightProduct (0 : Weights H d) ≠ Y * matrixMoorePenrose R := by
  intro H d
  let X : Matrix (Fin (d 0)) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if (j : ℕ) = 0 then (100 : ℝ) else 0
  let ι : Fin 1 → Fin 2 := ![0]
  let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (-1 : ℝ) else 0
  let W₀ : Weights H d := fun _ ↦
    Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 / 10 : ℝ) else 0
  let S : Matrix (Fin 2) (Fin 2) ℝ := selfLoopAdjMatrix twoNodeGraph
  let R : Matrix (Fin (d 0)) (Fin 1) ℝ := (X * S ^ H).submatrix id ι
  have hR_entry : R = Matrix.of fun (i : Fin (d 0)) (j : Fin 1) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (100 : ℝ) else 0 := twoNodeGraph_submatrix_R 100
  have hR_spec := singleEntry_rank_and_sv (m := d 0) (n := 1) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 100)
  have hR_rank : R.rank = 1 := hR_entry ▸ hR_spec.1
  have hR_sgs : smallestPosSingularValue R = 100 := hR_entry ▸ hR_spec.2.2
  have hW₀_entry : (W₀ 0 : Matrix (Fin (d 1)) (Fin (d 0)) ℝ) =
      Matrix.of fun (i : Fin (d 1)) (j : Fin (d 0)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 / 10 : ℝ) else 0 := rfl
  have hW₀_spec := singleEntry_rank_and_sv (m := d 1) (n := d 0) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 10)
  have hW₀_rank : (W₀ 0).rank = 1 := hW₀_entry ▸ hW₀_spec.1
  have hW₀_sv : (W₀ 0).singularValue 0 = 1 / 10 := hW₀_entry ▸ hW₀_spec.2.1
  obtain ⟨hW₀_bal, hW₀_cond, hYRT_rank, hopt, hloss0, W, hW_gf, hW_uniq,
      hW_tend, hloss_zero_pt, hprod_ne⟩ :=
    singleEntry_h1_saddle_witness Nat.zero_lt_one (1 / 10) 100 (-1)
      (by norm_num) (by norm_num) (by norm_num)
  have hrel0 : relativeLoss X S ι Y W₀ = 4 := by
    rw [relativeLoss_def, hloss0, hopt, sub_zero]
    norm_num
  have hprinted_cond :
      let m : ℝ := ((Fintype.card (Fin 1) * d (Fin.last 2) : ℕ) : ℝ)
      let kBar : ℕ := min (d (Fin.last 2)) R.rank
      relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H) *
          smallestPosSingularValue R ^ 2 := by
    dsimp only
    rw [hrel0, hR_rank, show min (d (Fin.last 2)) 1 - 1 = 0 by decide, hW₀_sv, hR_sgs]
    norm_num [d, H]
  exact ⟨twoNodeGraph, S, X, ι, Y, W₀, by decide,
    isGraphShiftOperator_selfLoopAdjMatrix twoNodeGraph,
    fun ℓ ↦ by fin_cases ℓ; decide, by decide, by rw [hR_sgs]; norm_num,
    by rw [hYRT_rank, hR_rank]; decide, hW₀_bal, hW₀_cond,
    by rw [hW₀_rank, hR_rank]; decide, hprinted_cond,
    W, hW_gf, hW_uniq, hW_tend, hloss_zero_pt, hprod_ne⟩

end ExponentCounterexample

/-! ### 3. Counterexample 2: Printed `m = \bar{n} d_x` vs `m = \bar{n} d_y` -/

section DimensionCounterexample

/-- Refutation of literal printed `m = \bar{n} d_x` on line 621 (`A07_paper1.tex:621`): with
`H = 1`, `d_x = 1`, `d_1 = d_y = 64`, `n̄ = 1`, `R = !![1]`, `Y = e_0 ∈ ℝ^{64 × 1}` with entry
`-1`, and balanced initialization `W₀ 0 = e_0`, `W₀ 1 = diag(1, 0, …, 0)`, all hypotheses of
Theorem 4.4 hold with the repaired exponent `2H + 2 = 4` and printed `m_printed = n̄ d_x = 1`
(`L(W₀) = 1 / 16 ≤ 1 / 16`), yet the unique gradient flow converges to `0` with excess loss
`1 / 64 > 0` and `weightProduct 0 ≠ Y * matrixMoorePenrose R`. -/
theorem printed_eq_bal_init_cond_dim_counterexample :
    let H : ℕ := 1
    let d : Fin 3 → ℕ := ![1, 64, 64]
    ∃ (G : SimpleGraph (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ)
      (X : Matrix (Fin (d 0)) (Fin 2) ℝ) (ι : Fin 1 → Fin 2)
      (Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℝ) (W₀ : Weights H d),
      let mPrinted : ℝ := ((Fintype.card (Fin 1) * d 0 : ℕ) : ℝ)
      let R : Matrix (Fin (d 0)) (Fin 1) ℝ := (X * S ^ H).submatrix id ι
      let kBar : ℕ := min (d (Fin.last 2)) R.rank
      G.Adj 0 1 ∧
      IsGraphShiftOperator G S ∧
      (∀ ℓ : Fin H, d (Fin.last 2) ≤ d ℓ.castSucc.succ) ∧
      0 < Fintype.card (Fin 1) * d (Fin.last 2) ∧
      0 < smallestPosSingularValue R ∧
      (Y * Rᵀ).rank = kBar ∧
      IsBalanced W₀ ∧
      (let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
       W₁ * (1 - colSpaceProj R) = 0) ∧
      (W₀ 0).rank = kBar ∧
      relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * mPrinted)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2 ∧
      ∃ W : ℝ → Weights H d,
        IsGradientFlow X S ι Y W₀ W ∧
        (∀ W' : ℝ → Weights H d, IsGradientFlow X S ι Y W₀ W' → ∀ t ≥ (0 : ℝ), W' t = W t) ∧
        Tendsto W atTop (𝓝 0) ∧
        0 < relativeLoss X S ι Y 0 ∧
        weightProduct (0 : Weights H d) ≠ Y * matrixMoorePenrose R := by
  intro H d
  let X : Matrix (Fin (d 0)) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if (j : ℕ) = 0 then (1 : ℝ) else 0
  let ι : Fin 1 → Fin 2 := ![0]
  let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (-1 : ℝ) else 0
  let W₀ : Weights H d := fun _ ↦
    Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0
  let S : Matrix (Fin 2) (Fin 2) ℝ := selfLoopAdjMatrix twoNodeGraph
  let R : Matrix (Fin (d 0)) (Fin 1) ℝ := (X * S ^ H).submatrix id ι
  have hR_entry : R = Matrix.of fun (i : Fin (d 0)) (j : Fin 1) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0 := twoNodeGraph_submatrix_R 1
  have hR_spec := singleEntry_rank_and_sv (m := d 0) (n := 1) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 1)
  have hR_rank : R.rank = 1 := hR_entry ▸ hR_spec.1
  have hR_sgs : smallestPosSingularValue R = 1 := hR_entry ▸ hR_spec.2.2
  have hW₀_entry : (W₀ 0 : Matrix (Fin (d 1)) (Fin (d 0)) ℝ) =
      Matrix.of fun (i : Fin (d 1)) (j : Fin (d 0)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0 := rfl
  have hW₀_spec := singleEntry_rank_and_sv (m := d 1) (n := d 0) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 1)
  have hW₀_rank : (W₀ 0).rank = 1 := hW₀_entry ▸ hW₀_spec.1
  have hW₀_sv : (W₀ 0).singularValue 0 = 1 := hW₀_entry ▸ hW₀_spec.2.1
  obtain ⟨hW₀_bal, hW₀_cond, hYRT_rank, hopt, hloss0, W, hW_gf, hW_uniq,
      hW_tend, hloss_zero_pt, hprod_ne⟩ :=
    singleEntry_h1_saddle_witness (by decide : 0 < 64) 1 1 (-1)
      (by norm_num) (by norm_num) (by norm_num)
  have hrel0 : relativeLoss X S ι Y W₀ = 1 / 16 := by
    rw [relativeLoss_def, hloss0, hopt, sub_zero]
    norm_num
  have hprinted_cond :
      let mPrinted : ℝ := ((Fintype.card (Fin 1) * d 0 : ℕ) : ℝ)
      let kBar : ℕ := min (d (Fin.last 2)) R.rank
      relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * mPrinted)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2 := by
    dsimp only
    rw [hrel0, hR_rank, show min (d (Fin.last 2)) 1 - 1 = 0 by decide, hW₀_sv, hR_sgs]
    norm_num [d, H]
  exact ⟨twoNodeGraph, S, X, ι, Y, W₀, by decide,
    isGraphShiftOperator_selfLoopAdjMatrix twoNodeGraph,
    fun ℓ ↦ by fin_cases ℓ; decide, by decide, by rw [hR_sgs]; norm_num,
    by rw [hYRT_rank, hR_rank]; decide, hW₀_bal, hW₀_cond,
    by rw [hW₀_rank, hR_rank]; decide, hprinted_cond,
    W, hW_gf, hW_uniq, hW_tend, hloss_zero_pt, hprod_ne⟩

end DimensionCounterexample

/-! ### 4. Counterexample 3: Line 680 Missing Moore–Penrose Pseudoinverse `†` -/

section Line680Counterexample

/-- Refutation of literal line 680 (`A07_paper1.tex:680`) omitting `†` in
`σ_{kBar}(W_ℓ(0)) ≤ 2 * σ_{kBar}(Y * (X S^H)_{*ℐ}) ^ (1 / (H + 1))`: with `H = 1`, `d = ![1, 1, 1]`,
`R = !![1 / 16]`, `Y = !![1]`, and `W₀ 0 = W₀ 1 = !![4]`, every hypothesis of repaired
Theorem 4.4 holds (`L(W₀) = 0`), yet `(W₀ 0).singularValue 0 = 4 > 1 / 2 =
  2 * (Y * R).singularValue 0 ^ (1 / 2)`. -/
theorem printed_line680_pseudoinverse_counterexample :
    let H : ℕ := 1
    let d : Fin 3 → ℕ := ![1, 1, 1]
    ∃ (G : SimpleGraph (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ)
      (X : Matrix (Fin (d 0)) (Fin 2) ℝ) (ι : Fin 1 → Fin 2)
      (Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℝ) (W₀ : Weights H d),
      let m : ℝ := ((Fintype.card (Fin 1) * d (Fin.last 2) : ℕ) : ℝ)
      let R : Matrix (Fin (d 0)) (Fin 1) ℝ := (X * S ^ H).submatrix id ι
      let kBar : ℕ := min (d (Fin.last 2)) R.rank
      (G.Adj 0 1 ∧ IsGraphShiftOperator G S) ∧
      ((∀ ℓ : Fin H, d (Fin.last 2) ≤ d ℓ.castSucc.succ) ∧
        0 < Fintype.card (Fin 1) * d (Fin.last 2) ∧
        0 < smallestPosSingularValue R ∧ (Y * Rᵀ).rank = kBar) ∧
      (IsBalanced W₀ ∧
        (let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
         W₁ * (1 - colSpaceProj R) = 0) ∧
        (W₀ 0).rank = kBar) ∧
      relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2 ∧
      2 * ((Y * R.submatrix (Fin.cast (by decide : 1 = d 0)) id).singularValue (kBar - 1)) ^
          ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) <
        (W₀ 0).singularValue (kBar - 1) := by
  intro H d
  refine ⟨twoNodeGraph, selfLoopAdjMatrix twoNodeGraph,
    Matrix.of (fun _ j ↦ if (j : ℕ) = 0 then (1 / 16 : ℝ) else 0),
    ![0], Matrix.of (fun _ _ ↦ (1 : ℝ)),
    fun _ ↦ Matrix.of (fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (4 : ℝ) else 0), ?_⟩
  let X : Matrix (Fin (d 0)) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if (j : ℕ) = 0 then (1 / 16 : ℝ) else 0
  let ι : Fin 1 → Fin 2 := ![0]
  let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let W₀ : Weights H d := fun _ ↦
    Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (4 : ℝ) else 0
  let S : Matrix (Fin 2) (Fin 2) ℝ := selfLoopAdjMatrix twoNodeGraph
  let R : Matrix (Fin (d 0)) (Fin 1) ℝ := (X * S ^ H).submatrix id ι
  have hR_entry : R = Matrix.of fun (i : Fin (d 0)) (j : Fin 1) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 / 16 : ℝ) else 0 := twoNodeGraph_submatrix_R (1 / 16)
  have hR_spec := singleEntry_rank_and_sv (m := d 0) (n := 1) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 16)
  have hd_pos : ∀ i : Fin 3, 0 < d i := fun i ↦ by fin_cases i <;> decide
  have hR_rank : R.rank = 1 := hR_entry ▸ hR_spec.1
  have hR_sgs : smallestPosSingularValue R = 1 / 16 := hR_entry ▸ hR_spec.2.2
  have hYRT_rank : (Y * Rᵀ).rank = 1 := by
    have hYRT : Y * Rᵀ = Matrix.of fun (i : Fin (d (Fin.last 2))) (j : Fin (d 0)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 / 16 : ℝ) else 0 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, hR_entry]
      have hi : (i : ℕ) = 0 := by have h := i.isLt; change (i : ℕ) < 1 at h; omega
      have hj : (j : ℕ) = 0 := by have h := j.isLt; change (j : ℕ) < 1 at h; omega
      simp [Y, hi, hj]
    rw [hYRT]
    exact singleEntry_rank_of_ne_zero (hd_pos _) (hd_pos _) (by norm_num)
  have hW₀_bal : IsBalanced W₀ := isBalanced_singleEntry hd_pos 4
  have hW₀_entry : (W₀ 0 : Matrix (Fin (d 1)) (Fin (d 0)) ℝ) =
      Matrix.of fun (i : Fin (d 1)) (j : Fin (d 0)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (4 : ℝ) else 0 := rfl
  have hW₀_spec := singleEntry_rank_and_sv (m := d 1) (n := d 0) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 4)
  have hW₀_rank : (W₀ 0).rank = 1 := hW₀_entry ▸ hW₀_spec.1
  have hW₀_sv : (W₀ 0).singularValue 0 = 4 := hW₀_entry ▸ hW₀_spec.2.1
  have hW₀_cond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
      W₁ * (1 - colSpaceProj R) = 0 :=
    hR_entry ▸ singleEntry_firstWeight_colSpaceProj_eq_zero (by norm_num : (1 / 16 : ℝ) ≠ 0) (W₀ 0)
  have hR_pt : ∀ (i : Fin (d 0)) (j : Fin 1),
      R i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 / 16 : ℝ) else 0 := fun i j ↦ by
    rw [hR_entry, Matrix.of_apply]
  have hY_pt : ∀ (i : Fin (d (Fin.last 2))) (j : Fin 1),
      Y i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0 := fun i j ↦ by
    have hi : (i : ℕ) = 0 := by have h := i.isLt; change (i : ℕ) < 1 at h; omega
    simp [Y, hi]
  have hloss0 : trainingLoss X S ι Y W₀ = 0 := by
    have h1 : trainingLoss X S ι Y W₀ =
        ((4 : ℝ) * 4 * (1 / 16) - 1) ^ 2 / ((1 * d (Fin.last 2) : ℕ) : ℝ) :=
      singleEntry_trainingLoss_h1 (hd0 := by decide) (hd1 := by decide) (hd2 := by decide)
        Nat.zero_lt_one X S ι Y W₀ 4 4 (1 / 16) 1
        hR_pt hY_pt (fun i j ↦ rfl) (fun i j ↦ rfl)
    rw [h1]
    norm_num
  have hopt0 : optimalTrainingLoss X S ι Y = 0 :=
    le_antisymm (hloss0 ▸ optimalTrainingLoss_le X S ι Y W₀) (optimalTrainingLoss_nonneg X S ι Y)
  have hrel0 : relativeLoss X S ι Y W₀ = 0 := by rw [relativeLoss_def, hloss0, hopt0, sub_zero]
  have hYR_entry : Y * R.submatrix (Fin.cast (by decide : 1 = d 0)) id =
      Matrix.of fun (i : Fin (d (Fin.last 2))) (j : Fin 1) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 / 16 : ℝ) else 0 := by
    ext i j
    have hi0 : (i : ℕ) = 0 := by have hi := i.isLt; change (i : ℕ) < 1 at hi; omega
    fin_cases j
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 1)]
    · simp [Y, hR_entry, hi0]
    · intro k _ hk; fin_cases k; exact absurd rfl hk
    · simp
  have hYR_spec := singleEntry_rank_and_sv (m := d (Fin.last 2)) (n := 1) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 16)
  have hYR_sv : (Y * R.submatrix (Fin.cast (by decide : 1 = d 0)) id).singularValue 0 = 1 / 16 :=
    hYR_entry ▸ hYR_spec.2.1
  have hrhs_val :
      2 * ((Y * R.submatrix (Fin.cast (by decide : 1 = d 0)) id).singularValue 0) ^
          ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) = 1 / 2 := by
    rw [hYR_sv]
    have h16 : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [H]
  refine ⟨⟨by decide, isGraphShiftOperator_selfLoopAdjMatrix twoNodeGraph⟩,
    ⟨fun ℓ ↦ by fin_cases ℓ; decide, by decide, by rw [hR_sgs]; norm_num,
      by rw [hYRT_rank, hR_rank]; decide⟩,
    ⟨hW₀_bal, hW₀_cond, by rw [hW₀_rank, hR_rank]; decide⟩, ?_, ?_⟩
  · change relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * ((Fintype.card (Fin 1) * d (Fin.last 2) : ℕ) : ℝ))) *
          (W₀ 0).singularValue (min (d (Fin.last 2)) R.rank - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2
    rw [hrel0, hR_rank, show min (d (Fin.last 2)) 1 - 1 = 0 by decide, hW₀_sv, hR_sgs]
    positivity
  · convert_to
        2 * ((Y * R.submatrix (Fin.cast (by decide : 1 = d 0)) id).singularValue
          (min (d (Fin.last 2)) R.rank - 1)) ^ ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) <
        (W₀ 0).singularValue (min (d (Fin.last 2)) R.rank - 1)
    rw [hR_rank, show min (d (Fin.last 2)) 1 - 1 = 0 by decide, hrhs_val, hW₀_sv]
    norm_num

end Line680Counterexample

/-! ### 5. Intended-Domain Non-Vacuity Witness for Repaired Theorem 4.4 -/

section RepairedTheoremWitness

/-- Intended-domain joint non-vacuity witness for repaired Theorem 4.4
(`balanced_gradientFlow_convergence`): on a connected 3-node path graph `G` with self-loop shift
operator `S = selfLoopAdjMatrix G`, `H = 2` layers (`d = ![3, 2, 2, 1]`), labeled subset
`ι = ![0, 2]`, rank-deficient projected feature matrix `R = (X * S ^ 2).submatrix id ι` of rank
`1 < 2` (`¬ IsFullRank R`, `smallestPosSingularValue R = 4`), non-zero labels `Y = !![17 / 4, 0]`,
and balanced rank-1 initialization `W₀` with `σ_1(W₀ 0) = 1` and positive initial relative loss
`relativeLoss X S ι Y W₀ = 1 / 32 > 0`, all hypotheses of `balanced_gradientFlow_convergence` hold
and the unique gradient flow converges exponentially to a minimum-energy factorization
`IsMinEnergyFactorization (Y * matrixMoorePenrose R) WStar`. -/
theorem balanced_gradientFlow_convergence_witness :
    let H : ℕ := 2
    let d : Fin 4 → ℕ := ![3, 2, 2, 1]
    ∃ (G : SimpleGraph (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ)
      (X : Matrix (Fin (d 0)) (Fin 3) ℝ) (ι : Fin 2 → Fin 3)
      (Y : Matrix (Fin (d (Fin.last 3))) (Fin 2) ℝ) (W₀ : Weights H d),
      let m : ℝ := ((Fintype.card (Fin 2) * d (Fin.last 3) : ℕ) : ℝ)
      let R : Matrix (Fin (d 0)) (Fin 2) ℝ := (X * S ^ H).submatrix id ι
      let kBar : ℕ := min (d (Fin.last 3)) R.rank
      G.Adj 0 1 ∧ G.Adj 1 2 ∧
      ¬ IsFullRank R ∧
      IsGraphShiftOperator G S ∧
      (∀ ℓ : Fin H, d (Fin.last 3) ≤ d ℓ.castSucc.succ) ∧
      0 < Fintype.card (Fin 2) * d (Fin.last 3) ∧
      0 < smallestPosSingularValue R ∧
      IsBalanced W₀ ∧
      (let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
       W₁ * (1 - colSpaceProj R) = 0) ∧
      (W₀ 0).rank = kBar ∧
      0 < relativeLoss X S ι Y W₀ ∧
      relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2 ∧
      ∃ W : ℝ → Weights H d,
        IsGradientFlow X S ι Y W₀ W ∧
        ∃ WStar : Weights H d,
          relativeLoss X S ι Y WStar = 0 ∧
          IsBalanced WStar ∧
          weightProduct WStar = Y * matrixMoorePenrose R ∧
          IsMinEnergyFactorization (Y * matrixMoorePenrose R) WStar ∧
          Tendsto (fun t ↦ weightsVecEquiv H d (W t)) atTop (𝓝 (weightsVecEquiv H d WStar)) := by
  intro H d
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun i j ↦ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  let instDec : DecidableRel G.Adj := fun _ _ ↦ inferInstance
  let S : Matrix (Fin 3) (Fin 3) ℝ := selfLoopAdjMatrix G
  let X : Matrix (Fin (d 0)) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = 0 then (![(4 : ℝ), -2, 0] : Fin 3 → ℝ) j else 0
  let ι : Fin 2 → Fin 3 := ![0, 2]
  let Y : Matrix (Fin (d (Fin.last 3))) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if (j : ℕ) = 0 then (17 / 4 : ℝ) else 0
  let W₀ : Weights H d := fun _ ↦
    Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0
  have hG01 : G.Adj 0 1 := Or.inl rfl
  have hG12 : G.Adj 1 2 := Or.inl rfl
  have hS : IsGraphShiftOperator G S := isGraphShiftOperator_selfLoopAdjMatrix G
  have hd : ∀ ℓ : Fin H, d (Fin.last 3) ≤ d ℓ.castSucc.succ := fun ℓ ↦ by fin_cases ℓ <;> decide
  have hm_pos : 0 < Fintype.card (Fin 2) * d (Fin.last 3) := by decide
  have hd_pos : ∀ i : Fin 4, 0 < d i := fun i ↦ by fin_cases i <;> decide
  let R : Matrix (Fin (d 0)) (Fin 2) ℝ := (X * S ^ H).submatrix id ι
  have hR_entry : R = Matrix.of fun (i : Fin (d 0)) (j : Fin 2) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (4 : ℝ) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, X, S, H, ι, pow_two, selfLoopAdjMatrix_apply, Matrix.mul_apply,
        Fin.sum_univ_three, G] <;> norm_num
  have hR_spec := singleEntry_rank_and_sv (m := d 0) (n := 2) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 4)
  have hR_rank : R.rank = 1 := hR_entry ▸ hR_spec.1
  have hR_sgs : smallestPosSingularValue R = 4 := hR_entry ▸ hR_spec.2.2
  have hR_not_full : ¬ IsFullRank R := by
    rw [isFullRank_iff, hR_rank]; decide
  have hR_nz : 0 < smallestPosSingularValue R := by rw [hR_sgs]; norm_num
  have hW₀_bal : IsBalanced W₀ := isBalanced_singleEntry hd_pos 1
  have hW₀_entry : (W₀ 0 : Matrix (Fin (d 1)) (Fin (d 0)) ℝ) =
      Matrix.of fun (i : Fin (d 1)) (j : Fin (d 0)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0 := rfl
  have hW₀_spec := singleEntry_rank_and_sv (m := d 1) (n := d 0) (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 1)
  have hW₀_rank : (W₀ 0).rank = 1 := hW₀_entry ▸ hW₀_spec.1
  have hW₀_sv : (W₀ 0).singularValue 0 = 1 := hW₀_entry ▸ hW₀_spec.2.1
  have hR_mp : matrixMoorePenrose R = Matrix.of fun (i : Fin 2) (j : Fin (d 0)) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (4 : ℝ)⁻¹ else 0 :=
    hR_entry ▸ singleEntry_moorePenrose (by decide) (by decide) (by norm_num : (4 : ℝ) ≠ 0)
  have hW₀_cond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
      W₁ * (1 - colSpaceProj R) = 0 := by
    intro W₁
    have hW₁_eq : W₁ = Matrix.of fun (i : Fin (d 1)) (j : Fin (d 0)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0 := rfl
    have hP_eq : colSpaceProj R = Matrix.of fun (i : Fin (d 0)) (j : Fin (d 0)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0 := by
      ext a b
      rw [colSpaceProj_def, Matrix.mul_apply, hR_mp, hR_entry, Fin.sum_univ_two]
      by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0 <;> simp [ha, hb]
    ext i j
    rw [hW₁_eq, hP_eq, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd_pos 0⟩]
    · rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.of_apply]
      by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
      · have hj' : (⟨0, hd_pos 0⟩ : Fin (d 0)) = j := Fin.ext hj.symm
        simp [hi, hj, hj']
      · have hj' : (⟨0, hd_pos 0⟩ : Fin (d 0)) ≠ j := fun h ↦ hj (congrArg Fin.val h).symm
        simp [hi, hj, hj']
      · simp [hi]
      · simp [hi]
    · intro k _ hk
      have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hkn]
    · simp
  have hprod_eval : ∀ (c₀ : ℝ) (W : Weights H d),
      (∀ (ℓ : Fin 3) (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)),
        W ℓ i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (if (ℓ : ℕ) = 0 then c₀ else 1) else 0) →
      ∀ (i : Fin (d (Fin.last 3))) (j : Fin (d 0)),
        weightProduct W i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c₀ else 0 := by
    intro c₀ W hW i j
    rw [weightProduct_def]
    change prefixWeightProduct W (2 : Fin 3).succ i j = _
    rw [prefixWeightProduct_succ, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd_pos 2⟩]
    · change W 2 i ⟨0, hd_pos 2⟩ * prefixWeightProduct W (1 : Fin 3).succ ⟨0, hd_pos 2⟩ j = _
      rw [prefixWeightProduct_succ, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd_pos 1⟩]
      · change W 2 i ⟨0, hd_pos 2⟩ *
            (W 1 ⟨0, hd_pos 2⟩ ⟨0, hd_pos 1⟩ *
              prefixWeightProduct W (0 : Fin 3).succ ⟨0, hd_pos 1⟩ j) = _
        rw [prefixWeightProduct_succ, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd_pos 0⟩]
        · have h0 : prefixWeightProduct W (0 : Fin 3).castSucc ⟨0, hd_pos 0⟩ j =
              if (j : ℕ) = 0 then 1 else 0 := by
            change prefixWeightProduct W 0 ⟨0, hd_pos 0⟩ j = _
            rw [prefixWeightProduct_zero]
            by_cases hj : (j : ℕ) = 0
            · have hj0 : (⟨0, hd_pos 0⟩ : Fin (d 0)) = j := Fin.ext hj.symm
              rw [hj0, Matrix.one_apply_eq]
              simp [← hj0]
            · have hj0 : (⟨0, hd_pos 0⟩ : Fin (d 0)) ≠ j := fun h ↦ hj (congrArg Fin.val h).symm
              rw [Matrix.one_apply_ne hj0]
              simp [hj]
          have h2 : W 2 i ⟨0, hd_pos 2⟩ = if (i : ℕ) = 0 then 1 else 0 := by
            convert hW 2 i ⟨0, hd_pos 2⟩ using 1
            simp
          have h1 : W 1 ⟨0, hd_pos 2⟩ ⟨0, hd_pos 1⟩ = 1 := by
            convert hW 1 ⟨0, hd_pos 2⟩ ⟨0, hd_pos 1⟩ using 1
            simp
          have h0w : W 0 ⟨0, hd_pos 1⟩ ⟨0, hd_pos 0⟩ = c₀ := by
            convert hW 0 ⟨0, hd_pos 1⟩ ⟨0, hd_pos 0⟩ using 1
            simp
          rw [h0, h2, h1, h0w]
          by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj]
        · intro k _ hk
          have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
          have h0w : W 0 ⟨0, hd_pos 1⟩ k = 0 := by
            have := hW 0 ⟨0, hd_pos 1⟩ k
            simpa [hkn] using this
          rw [h0w, zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro k _ hk
        have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
        have h1w : W 1 ⟨0, hd_pos 2⟩ k = 0 := by
          have := hW 1 ⟨0, hd_pos 2⟩ k
          simpa [hkn] using this
        rw [h1w, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro k _ hk
      have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      have h2w : W 2 i k = 0 := by
        have := hW 2 i k
        simpa [hkn] using this
      rw [h2w, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hprod_W₀ : weightProduct W₀ =
      Matrix.of fun (i : Fin (d (Fin.last 3))) (j : Fin (d 0)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0 := by
    ext i j
    exact hprod_eval 1 W₀ (fun ℓ i' j' ↦ by simp only [W₀, Matrix.of_apply]; split_ifs <;> rfl) i j
  have hopt : optimalTrainingLoss X S ι Y = 0 := by
    let Wopt : Weights H d := fun ℓ ↦
      Matrix.of fun i j ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (if (ℓ : ℕ) = 0 then (17 / 16 : ℝ) else 1) else 0
    have hprod_opt : ∀ (i : Fin (d (Fin.last 3))) (j : Fin (d 0)), weightProduct Wopt i j =
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (17 / 16 : ℝ) else 0 :=
      hprod_eval (17 / 16) Wopt (fun ℓ _ _ ↦ rfl)
    have hloss_opt : trainingLoss X S ι Y Wopt = 0 := by
      have hsub : (linearGNN S Wopt X).submatrix id ι = Y := by
        ext i j
        rw [submatrix_linearGNN, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd_pos 0⟩]
        · have hp : weightProduct Wopt i ⟨0, hd_pos 0⟩ =
              if (i : ℕ) = 0 then (17 / 16 : ℝ) else 0 := by
            simpa using hprod_opt i ⟨0, hd_pos 0⟩
          have hR0 : (X * S ^ H).submatrix id ι ⟨0, hd_pos 0⟩ j =
              if (j : ℕ) = 0 then (4 : ℝ) else 0 := by
            change R ⟨0, hd_pos 0⟩ j = _
            rw [hR_entry]; simp
          rw [hp, hR0]
          have hi : (i : ℕ) = 0 := by have h := i.isLt; change (i : ℕ) < 1 at h; omega
          fin_cases j
          · simp [Y, hi]; norm_num
          · simp [Y, hi]
        · intro k _ hk
          have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
          change weightProduct Wopt i k * R k j = 0
          rw [hR_entry]; simp [hkn]
        · simp
      rw [trainingLoss_def, hsub, sub_self, Matrix.matrixFrobNorm_zero]; norm_num
    exact le_antisymm (hloss_opt ▸ optimalTrainingLoss_le X S ι Y Wopt)
      (optimalTrainingLoss_nonneg X S ι Y)
  have hloss0 : trainingLoss X S ι Y W₀ = 1 / 32 := by
    have hsub : (linearGNN S W₀ X).submatrix id ι - Y =
        Matrix.of fun (i : Fin (d (Fin.last 3))) (j : Fin 2) ↦
          if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (-1 / 4 : ℝ) else 0 := by
      ext i j
      rw [Matrix.sub_apply, submatrix_linearGNN, Matrix.mul_apply,
        Finset.sum_eq_single ⟨0, hd_pos 0⟩]
      · change weightProduct W₀ i ⟨0, hd_pos 0⟩ * R ⟨0, hd_pos 0⟩ j - Y i j = _
        rw [hprod_W₀, hR_entry]
        have hi : (i : ℕ) = 0 := by have h := i.isLt; change (i : ℕ) < 1 at h; omega
        fin_cases j
        · simp [Y, hi]; norm_num
        · simp [Y, hi]
      · intro k _ hk
        have hkn : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
        change weightProduct W₀ i k * R k j = 0
        rw [hR_entry]; simp [hkn]
      · simp
    rw [trainingLoss_def, hsub, Matrix.matrixFrobNorm_sq, Finset.sum_eq_single ⟨0, hd_pos 3⟩]
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp only [Matrix.of_apply, Fin.val_zero, and_self, ↓reduceIte, Real.norm_eq_abs,
          Fintype.card_fin]
        change (|-1 / 4| : ℝ) ^ 2 / ((2 * d (Fin.last 3) : ℕ) : ℝ) = 1 / 32
        norm_num [d]
      · intro j _ hj
        fin_cases j
        · exact absurd rfl hj
        · simp
      · simp
    · intro i _ hi
      exfalso; apply hi; ext
      have hi1 := i.isLt
      change (i : ℕ) < 1 at hi1
      change (i : ℕ) = 0
      omega
    · simp
  have hrel0 : relativeLoss X S ι Y W₀ = 1 / 32 := by rw [relativeLoss_def, hloss0, hopt, sub_zero]
  have hrel0_pos : 0 < relativeLoss X S ι Y W₀ := by rw [hrel0]; norm_num
  have hsuff :
      let m : ℝ := ((Fintype.card (Fin 2) * d (Fin.last 3) : ℕ) : ℝ)
      let kBar : ℕ := min (d (Fin.last 3)) R.rank
      relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2 := by
    change relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * ((Fintype.card (Fin 2) * d (Fin.last 3) : ℕ) : ℝ))) *
          (W₀ 0).singularValue (min (d (Fin.last 3)) R.rank - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2
    rw [hrel0, hR_rank, show min (d (Fin.last 3)) 1 - 1 = 0 by decide, hW₀_sv, hR_sgs]
    norm_num [d, H]
  have hkBar_eq :
      let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
      (W₀ 0).rank = kBar := by
    change (W₀ 0).rank = min (d (Fin.last 3)) R.rank
    rw [hW₀_rank, hR_rank]
    rfl
  obtain ⟨W, hgf, _, ⟨WStar, _, hrelStar, hbalStar, hprodStar, hminStar, htendStar, _⟩, _⟩ :=
    balanced_gradientFlow_convergence hd hm_pos X S ι Y hR_nz hW₀_bal hW₀_cond
      hkBar_eq hsuff
  exact ⟨G, S, X, ι, Y, W₀, hG01, hG12, hR_not_full, hS, hd, hm_pos, hR_nz, hW₀_bal, hW₀_cond,
    hkBar_eq, hrel0_pos, hsuff, W, hgf,
    WStar, hrelStar, hbalStar, hprodStar, hminStar, htendStar⟩

end RepairedTheoremWitness

end Papers.arxiv_2501_14440
