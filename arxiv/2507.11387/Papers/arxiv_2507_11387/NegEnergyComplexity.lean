module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences
public import Papers.arxiv_2507_11387.DiscreteComplexity

/-!
# Off-Diagonal Negative-Power Discrete Energy Complexity

Formalization of the Section 7.1.3 off-diagonal `O(N²)` evaluation complexity repair for
negative-power energy forms (`-n < α < 0`) and finiteness on disjoint discrete supports,
under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2507_11387

/-- Off-diagonal discrete energy quadratic form for `-β < 0`, omitting `i = j` diagonal terms. -/
def offDiagEnergyQuadForm {N n : ℕ} (β : ℝ) (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) : ℝ := (-1) *
  (2 * (∑ i : Fin N, ∑ j : Fin N, w₁.weights i * w₂.weights j * ‖x i - y j‖ ^ (-β)) -
    (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
      w₁.weights i * w₁.weights j * ‖x i - x j‖ ^ (-β)) -
    (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
      w₂.weights i * w₂.weights j * ‖y i - y j‖ ^ (-β)))

/-- Definitional unfolding of `offDiagEnergyQuadForm`. -/
theorem offDiagEnergyQuadForm_def {N n : ℕ} (β : ℝ) (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N))
    (x y : Fin N → EuclidVec n) : offDiagEnergyQuadForm β w₁ w₂ x y = (-1) *
      (2 * (∑ i : Fin N, ∑ j : Fin N, w₁.weights i * w₂.weights j * ‖x i - y j‖ ^ (-β)) -
        (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
          w₁.weights i * w₁.weights j * ‖x i - x j‖ ^ (-β)) -
        (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
          w₂.weights i * w₂.weights j * ‖y i - y j‖ ^ (-β))) := by rfl

/-- Explicit quadratic-time arithmetic circuit for `offDiagEnergyQuadForm β` skipping `i = j`. -/
def offDiagEnergyQuadCircuit (β : ℝ) (N n : ℕ) : Circuit (discretePairInputDim N n) 1 :=
  let pair (u v : Fin N → Fin n → Fin (discretePairInputDim N n)) (i j : Fin N) :
      RealExpr (discretePairInputDim N n) := .rpow (-β) (.sqrt (RealExpr.sumFin fun a : Fin n ↦
    .mul (.sub (.var (u i a)) (.var (v j a))) (.sub (.var (u i a)) (.var (v j a)))))
  let cross (wu wv : Fin N → Fin (discretePairInputDim N n)) (u v : Fin N → Fin n →
      Fin (discretePairInputDim N n)) (offDiag : Bool) : RealExpr (discretePairInputDim N n) :=
    RealExpr.sumFin fun i : Fin N ↦ RealExpr.sumFin fun j : Fin N ↦ if offDiag && decide (i = j)
      then .const 0 else .mul (.mul (.var (wu i)) (.var (wv j))) (pair u v i j)
  Circuit.ofExpr (.mul (.const (-1)) (.sub (.sub (.mul (.const 2)
    (cross idxW₁ idxW₂ idxX idxY false)) (cross idxW₁ idxW₁ idxX idxX true))
    (cross idxW₂ idxW₂ idxY idxY true)))

private lemma eval_offDiagPair {N n : ℕ} (β : ℝ)
    (u v : Fin N → Fin n → Fin (discretePairInputDim N n))
    (env : Fin (discretePairInputDim N n) → ℝ) (ux vx : Fin N → EuclidVec n)
    (hu : ∀ i a, env (u i a) = ux i a) (hv : ∀ j a, env (v j a) = vx j a)
    {i j : Fin N} (hne : ux i ≠ vx j) :
    (RealExpr.rpow (-β) (.sqrt (RealExpr.sumFin fun a : Fin n ↦
      .mul (.sub (.var (u i a)) (.var (v j a)))
        (.sub (.var (u i a)) (.var (v j a)))))).eval env = ‖ux i - vx j‖ ^ (-β) := by
  have hpos : 0 < ‖ux i - vx j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [RealExpr.eval_rpow, RealExpr.eval_sqrt, RealExpr.eval_sumFin]
  simp only [RealExpr.eval_mul, RealExpr.eval_sub, RealExpr.eval_var, hu, hv]
  have hsq : ∑ a : Fin n, (ux i a - vx j a) * (ux i a - vx j a) = ‖ux i - vx j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
  rw [hsq, Real.sqrt_sq hpos.le]

private lemma eval_offDiagCross {N n : ℕ} (β : ℝ)
    (wu wv : Fin N → Fin (discretePairInputDim N n))
    (u v : Fin N → Fin n → Fin (discretePairInputDim N n))
    (env : Fin (discretePairInputDim N n) → ℝ)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (ux vx : Fin N → EuclidVec n)
    (hw₁ : ∀ i, env (wu i) = w₁.weights i) (hw₂ : ∀ j, env (wv j) = w₂.weights j)
    (hu : ∀ i a, env (u i a) = ux i a) (hv : ∀ j a, env (v j a) = vx j a)
    (offDiag : Bool) (hne : ∀ i j, (offDiag = true → i ≠ j) → ux i ≠ vx j) :
    (RealExpr.sumFin fun i : Fin N ↦ RealExpr.sumFin fun j : Fin N ↦
      if offDiag && decide (i = j) then .const 0
      else .mul (.mul (.var (wu i)) (.var (wv j)))
        (.rpow (-β) (.sqrt (RealExpr.sumFin fun a : Fin n ↦
          .mul (.sub (.var (u i a)) (.var (v j a)))
            (.sub (.var (u i a)) (.var (v j a))))))).eval env =
      ∑ i : Fin N, ∑ j : Fin N, if offDiag = true ∧ i = j then (0 : ℝ) else
        w₁.weights i * w₂.weights j * ‖ux i - vx j‖ ^ (-β) := by
  simp only [RealExpr.eval_sumFin]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : (offDiag && decide (i = j)) = true <;> by_cases h2 : offDiag = true ∧ i = j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
      RealExpr.eval_const]
  · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h2 h1
  · exfalso; apply h1; simp [h2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
      RealExpr.eval_mul, RealExpr.eval_mul, RealExpr.eval_var, RealExpr.eval_var, hw₁ i, hw₂ j,
      eval_offDiagPair β u v env ux vx hu hv (hne i j fun ho hij ↦ h2 ⟨ho, hij⟩)]

/-- Evaluation of `offDiagEnergyQuadCircuit β N n` on pairwise distinct, disjoint point clouds. -/
theorem offDiagEnergyQuadCircuit_eval {N n : ℕ} (β : ℝ)
    (w₁ w₂ : Convexity.StdSimplex ℝ (Fin N)) (x y : Fin N → EuclidVec n)
    (hx : Pairwise fun i j ↦ x i ≠ x j) (hy : Pairwise fun i j ↦ y i ≠ y j)
    (hxy : ∀ i j, x i ≠ y j) :
    (offDiagEnergyQuadCircuit β N n).eval (discretePairEncode w₁ w₂ x y) 0 =
      offDiagEnergyQuadForm β w₁ w₂ x y := by
  rw [offDiagEnergyQuadCircuit, Circuit.eval_ofExpr]
  dsimp only
  rw [RealExpr.eval_mul, RealExpr.eval_const, RealExpr.eval_sub, RealExpr.eval_sub,
    RealExpr.eval_mul, RealExpr.eval_const,
    eval_offDiagCross β idxW₁ idxW₂ idxX idxY _ w₁ w₂ x y
      (fun _ ↦ discretePairEncode_idxW₁ _ _ _ _ _)
      (fun _ ↦ discretePairEncode_idxW₂ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxX _ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxY _ _ _ _ _ _)
      false (fun i j _ ↦ hxy i j),
    eval_offDiagCross β idxW₁ idxW₁ idxX idxX _ w₁ w₁ x x
      (fun _ ↦ discretePairEncode_idxW₁ _ _ _ _ _)
      (fun _ ↦ discretePairEncode_idxW₁ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxX _ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxX _ _ _ _ _ _)
      true (fun _ _ h ↦ hx (h rfl)),
    eval_offDiagCross β idxW₂ idxW₂ idxY idxY _ w₂ w₂ y y
      (fun _ ↦ discretePairEncode_idxW₂ _ _ _ _ _)
      (fun _ ↦ discretePairEncode_idxW₂ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxY _ _ _ _ _ _)
      (fun _ _ ↦ discretePairEncode_idxY _ _ _ _ _ _)
      true (fun _ _ h ↦ hy (h rfl))]
  simp [offDiagEnergyQuadForm_def]

private lemma ops_offDiagCross {N n : ℕ} (β : ℝ)
    (wu wv : Fin N → Fin (discretePairInputDim N n))
    (u v : Fin N → Fin n → Fin (discretePairInputDim N n)) (offDiag : Bool) :
    RealExpr.ops (RealExpr.sumFin fun i : Fin N ↦ RealExpr.sumFin fun j : Fin N ↦
      if offDiag && decide (i = j) then RealExpr.const 0
      else RealExpr.mul (RealExpr.mul (RealExpr.var (wu i)) (RealExpr.var (wv j)))
        (RealExpr.rpow (-β) (RealExpr.sqrt (RealExpr.sumFin fun a : Fin n ↦
          RealExpr.mul (RealExpr.sub (RealExpr.var (u i a)) (RealExpr.var (v j a)))
            (RealExpr.sub (RealExpr.var (u i a)) (RealExpr.var (v j a))))))) ≤
      N + (4 * n + 5) * N * N := by
  rw [RealExpr.ops_sumFin]
  have hrow (i : Fin N) : RealExpr.ops (RealExpr.sumFin fun j : Fin N ↦
      if offDiag && decide (i = j) then RealExpr.const 0
      else RealExpr.mul (RealExpr.mul (RealExpr.var (wu i)) (RealExpr.var (wv j)))
        (RealExpr.rpow (-β) (RealExpr.sqrt (RealExpr.sumFin fun a : Fin n ↦
          RealExpr.mul (RealExpr.sub (RealExpr.var (u i a)) (RealExpr.var (v j a)))
            (RealExpr.sub (RealExpr.var (u i a)) (RealExpr.var (v j a))))))) ≤
      N * (4 * n + 5) := by
    rw [RealExpr.ops_sumFin]
    have hterm (j : Fin N) :
        RealExpr.ops (if offDiag && decide (i = j) then RealExpr.const 0
        else RealExpr.mul (RealExpr.mul (RealExpr.var (wu i)) (RealExpr.var (wv j)))
          (RealExpr.rpow (-β) (RealExpr.sqrt (RealExpr.sumFin fun a : Fin n ↦
            RealExpr.mul (RealExpr.sub (RealExpr.var (u i a)) (RealExpr.var (v j a)))
              (RealExpr.sub (RealExpr.var (u i a)) (RealExpr.var (v j a))))))) ≤ 4 * n + 4 := by
      split_ifs
      · rw [RealExpr.ops_const]; omega
      · rw [RealExpr.ops_mul, RealExpr.ops_mul, RealExpr.ops_var, RealExpr.ops_var,
          RealExpr.ops_rpow, RealExpr.ops_sqrt, RealExpr.ops_sumFin]
        simp only [RealExpr.ops_mul, RealExpr.ops_sub, RealExpr.ops_var, Finset.sum_const,
          Finset.card_fin, smul_eq_mul]
        omega
    calc N + ∑ j : Fin N, _ ≤ N + ∑ _ : Fin N, (4 * n + 4) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ hterm j) N
      _ = N * (4 * n + 5) := by
          simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
  calc N + ∑ i : Fin N, _ ≤ N + ∑ _ : Fin N, N * (4 * n + 5) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ hrow i) N
    _ = N + (4 * n + 5) * N * N := by
        simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring

/-- Quadratic `O(N²)` operation complexity of `offDiagEnergyQuadCircuit β`. -/
theorem offDiagEnergyQuadCircuit_ops (β : ℝ) (n : ℕ) :
    HasPolyComplexity 2 (fun N ↦ ((offDiagEnergyQuadCircuit β N n).ops : ℝ)) := by
  have hle (N : ℕ) : (offDiagEnergyQuadCircuit β N n).ops ≤
      4 + 3 * N + 3 * ((4 * n + 5) * N * N) := by
    rw [offDiagEnergyQuadCircuit, Circuit.ops_ofExpr]
    dsimp only
    rw [RealExpr.ops_mul, RealExpr.ops_const, RealExpr.ops_sub, RealExpr.ops_sub,
      RealExpr.ops_mul, RealExpr.ops_const]
    have h1 := @ops_offDiagCross N n β idxW₁ idxW₂ idxX idxY false
    have h2 := @ops_offDiagCross N n β idxW₁ idxW₁ idxX idxX true
    have h3 := @ops_offDiagCross N n β idxW₂ idxW₂ idxY idxY true
    omega
  refine ⟨(4 + 3 + 3 * (4 * n + 5) : ℕ), by positivity, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h1_sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hleR : ((offDiagEnergyQuadCircuit β N n).ops : ℝ) ≤
      (4 : ℝ) + 3 * N + 3 * ((4 * n + 5) * N * N) := by exact_mod_cast hle N
  rw [Real.rpow_two]
  push_cast
  nlinarith [show (0 : ℝ) ≤ 4 * (n : ℝ) + 5 by positivity]

/-- For `β > 0` and disjoint supports `∀ i j, x i ≠ y j`, `energyCrossLIntegral (-β) < ⊤`. -/
theorem energyCrossLIntegral_neg_discreteProb_lt_top_of_disjoint {N M n : ℕ} {β : ℝ} (_hβ : 0 < β)
    (w₁ : Convexity.StdSimplex ℝ (Fin N)) (x : Fin N → EuclidVec n)
    (w₂ : Convexity.StdSimplex ℝ (Fin M)) (y : Fin M → EuclidVec n)
    (hdisj : ∀ i : Fin N, ∀ j : Fin M, x i ≠ y j) :
    energyCrossLIntegral (-β) (discreteProb w₁ x) (discreteProb w₂ y) < ⊤ := by
  let f : EuclidVec n × EuclidVec n → ℝ≥0∞ := fun p ↦ ‖p.1 - p.2‖ₑ ^ (-β)
  have hf : Measurable f := (continuous_fst.sub continuous_snd).eNorm.measurable.pow_const (-β)
  rw [energyCrossLIntegral_def, show (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ₑ ^ (-β)) =
      f from rfl, lintegral_prod _ hf.aemeasurable, discreteProb_toMeasure,
    lintegral_finsetSum_measure]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (Measurable.lintegral_prod_right' hf),
    discreteProb_toMeasure, lintegral_finsetSum_measure]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun j _ ↦ ?_)
  have hd : ∫⁻ a, f (x i, a) ∂Measure.dirac (y j) = f (x i, y j) :=
    lintegral_dirac' _ (hf.comp measurable_prodMk_left)
  rw [lintegral_smul_measure, hd]; dsimp only [f]
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj i j)))]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end Papers.arxiv_2507_11387
