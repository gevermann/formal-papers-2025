module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2509_16777.ContinuousDilation
public import Papers.arxiv_2509_16777.Discretization
public import Papers.arxiv_2509_16777.ErrorAnalysis
public import Papers.arxiv_2509_16777.ScalarGlobalBound
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Dilation Error Bound: General Non-Commuting Time-Dependent Case (Theorem 4)

Formalization of Theorem 4 (`thm:main`) and its `O(M^{-3/2} + M 2^{-M/4})` asymptotic corollary
of Seonggeun Park, *Explicit Quantum Circuits for Simulating Linear Differential Equations via
Dilation* (`arXiv:2509.16777`, `main.tex:420-464`) for arbitrary non-commuting time-dependent
continuous Hermitian `H(t)` and negative semidefinite `K(t) ⪯ 0`.

## Main results

* `Papers.arxiv_2509_16777.dilatedPropagator_lastBlock_norm_le`: interaction-picture Dyson-series
  finite-propagation bound for the `(i, M)` system block of `U_E(T) U_E(s)ᴴ`.
* `Papers.arxiv_2509_16777.thm_main_general_noncommuting`: explicit global error bound for
  arbitrary non-commuting continuous Hermitian `H(t)` and `K(t) ⪯ 0`.
* `Papers.arxiv_2509_16777.thm_main_general_noncommuting_literal_of_le_two`: exact literal
  `eq:main-bound` for arbitrary non-commuting `H(t), K(t) ⪯ 0` whenever `K_max T ≤ 2`.
* `Papers.arxiv_2509_16777.thm_main_asymptotics`: `O(M^{-3/2} + M · 2^{-M/4})` asymptotic.
* `Papers.arxiv_2509_16777.exists_thm_main_witness`: non-degenerate `2 × 2` non-commuting
  witness instantiating Theorem 4.
-/

public section

open Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_16777

section GeneralNoncommuting

private lemma dysonTerm_kronecker_factor {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) {K : ℝ → Matrix n n ℂ} (hK : Continuous K) :
    ∀ (k : ℕ) (t : ℝ),
      MulOpposite.unop
          (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (A ⊗ₖ K s)) k t) =
        (A ^ k) ⊗ₖ MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (K s)) k t) := by
  intro k
  induction k with
  | zero =>
    intro t
    simp [TauCeti.dysonTerm_zero]
  | succ k ih =>
    intro t
    rw [TauCeti.dysonTerm_succ, TauCeti.dysonTerm_succ]
    let unopL : (Matrix (m × n) (m × n) ℂ)ᵐᵒᵖ →L[ℝ] Matrix (m × n) (m × n) ℂ :=
      { toLinearMap := (MulOpposite.opLinearEquiv ℝ).symm.toLinearMap
        cont := MulOpposite.continuous_unop }
    let unopS : (Matrix n n ℂ)ᵐᵒᵖ →L[ℝ] Matrix n n ℂ :=
      { toLinearMap := (MulOpposite.opLinearEquiv ℝ).symm.toLinearMap
        cont := MulOpposite.continuous_unop }
    let kronL : Matrix n n ℂ →L[ℝ] Matrix (m × n) (m × n) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ (A ^ (k + 1)) ⊗ₖ B
          map_add' := Matrix.kronecker_add _
          map_smul' := fun c B ↦ by
            ext ⟨a, i⟩ ⟨b, j⟩
            simp [Complex.real_smul]; ring }
    have hK_op : Continuous (fun s ↦ MulOpposite.op (K s)) := MulOpposite.continuous_op.comp hK
    have hAK_op : Continuous (fun s ↦ MulOpposite.op (A ⊗ₖ K s)) := by
      refine MulOpposite.continuous_op.comp ?_
      refine continuous_pi fun ⟨a, i⟩ ↦ continuous_pi fun ⟨b, j⟩ ↦ ?_
      simp only [Matrix.kronecker_apply]
      exact continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hK))
    have hint1 : IntervalIntegrable
        (fun s ↦ TauCeti.dysonTerm (fun τ ↦ MulOpposite.op (A ⊗ₖ K τ)) k s *
          MulOpposite.op (A ⊗ₖ K s)) MeasureTheory.volume 0 t :=
      ((TauCeti.continuous_dysonTerm hAK_op k).mul hAK_op).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable
        (fun s ↦ TauCeti.dysonTerm (fun τ ↦ MulOpposite.op (K τ)) k s *
          MulOpposite.op (K s)) MeasureTheory.volume 0 t :=
      ((TauCeti.continuous_dysonTerm hK_op k).mul hK_op).intervalIntegrable 0 t
    have hL : ∀ x, MulOpposite.unop x = unopL x := fun _ ↦ rfl
    have hS : ∀ x, MulOpposite.unop x = unopS x := fun _ ↦ rfl
    have hKr : ∀ x, (A ^ (k + 1)) ⊗ₖ x = kronL x := fun _ ↦ rfl
    have hint_u : IntervalIntegrable
        (fun s ↦ unopS (TauCeti.dysonTerm (fun τ ↦ MulOpposite.op (K τ)) k s *
          MulOpposite.op (K s))) MeasureTheory.volume 0 t :=
      (unopS.continuous.comp
        ((TauCeti.continuous_dysonTerm hK_op k).mul hK_op)).intervalIntegrable 0 t
    rw [hL, hS, hKr, ← unopL.intervalIntegral_comp_comm hint1,
      ← unopS.intervalIntegral_comp_comm hint2, ← kronL.intervalIntegral_comp_comm hint_u]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← hL, ← hKr, ← hS, MulOpposite.unop_mul, MulOpposite.unop_op, ih s,
      MulOpposite.unop_mul, MulOpposite.unop_op, ← Matrix.mul_kronecker_mul, pow_succ']

/-- Block-level Lieb–Robinson / finite-propagation bound for the general non-commuting dilated
propagator `U_E(T, s)` (`main.tex:727-740`, extended to arbitrary continuous Hermitian `H(t)` and
`K(t)` with `‖K(t)‖ ≤ K_max`): for `i ≤ 3M/4` and `θ K_max T ≤ 1/(8e)`, the `(i, M)` system block
of `U_E(T) U_E(s)ᴴ` has L2-operator norm `≤ 2 · 2^{-M/4}`. -/
theorem dilatedPropagator_lastBlock_norm_le {M : ℕ} (hM : 0 < M) {n : Type*} [Fintype n]
    [DecidableEq n] {θ T Kmax : ℝ} (hθ_pos : 0 < θ) (hT : 0 ≤ T) (hKmax_nn : 0 ≤ Kmax)
    (hstep : θ * Kmax * T ≤ 1 / (8 * Real.exp 1))
    {H K : ℝ → Matrix n n ℂ} (hH : Continuous H) (hK : Continuous K)
    (hH_herm : ∀ s, (H s).IsHermitian) (hK_herm : ∀ s, (K s).IsHermitian)
    (hK_norm : ∀ s ∈ Set.Icc 0 T, ‖K s‖ ≤ Kmax)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) {i : Fin (M + 1)} (hi : (i.val : ℝ) ≤ 3 * (M : ℝ) / 4) :
    let U_E := fun t ↦
      TauCeti.dysonSeriesLeft (fun τ ↦ dilatedEvolutionGen (θ • opFh M) (H τ) (K τ)) t
    let B : Matrix n n ℂ := Matrix.of fun a b ↦ (U_E T * (U_E s)ᴴ) (i, a) (Fin.last M, b)
    ‖B‖ ≤ 2 * (2 : ℝ) ^ (-(M : ℝ) / 4) := by
  intro U_E B
  have hG : Continuous (fun τ ↦ dilatedEvolutionGen (θ • opFh M) (H τ) (K τ)) :=
    continuous_dilatedGen_local (θ • opFh M) hH hK
  have hH' : Continuous (fun τ ↦ (-Complex.I) • H τ) := hH.const_smul (-Complex.I)
  have hH_skew : ∀ τ, (-Complex.I) • H τ ∈ skewAdjoint (Matrix n n ℂ) := fun τ ↦ by
    rw [skewAdjoint.mem_iff]; change ((-Complex.I) • H τ)ᴴ = -((-Complex.I) • H τ)
    rw [Matrix.conjTranspose_smul, (hH_herm τ).eq]; simp
  have hG_skew : ∀ τ, dilatedEvolutionGen (θ • opFh M) (H τ) (K τ) ∈
      skewAdjoint (Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ) := fun τ ↦ by
    refine dilatedEvolutionGen_mem_skewAdjoint ?_ (hH_herm τ) (hK_herm τ)
    rw [skewAdjoint.mem_iff]; change (θ • opFh M)ᴴ = -(θ • opFh M)
    have hF : (opFh M)ᴴ = -opFh M := skewAdjoint.mem_iff.mp (opFh_mem_skewAdjoint M)
    rw [Matrix.conjTranspose_smul, star_trivial, hF, smul_neg]
  set V : ℝ → Matrix n n ℂ := fun τ ↦ TauCeti.dysonSeriesLeft (fun r ↦ (-Complex.I) • H r) τ
  have hV_u : ∀ τ, V τ ∈ Matrix.unitaryGroup n ℂ := fun τ ↦
    dysonSeriesLeft_mem_unitary_of_skew hH' hH_skew τ
  have hV_cont : Continuous V := TauCeti.continuous_dysonSeriesLeft hH'
  have hV_deriv : ∀ τ, HasDerivAt V (((-Complex.I) • H τ) * V τ) τ :=
    TauCeti.hasDerivAt_dysonSeriesLeft hH'
  set Ktilde : ℝ → Matrix n n ℂ := fun u ↦ (V (s + u))ᴴ * K (s + u) * V (s + u)
  have hKt_cont : Continuous Ktilde := by
    have hVs : Continuous (fun u ↦ V (s + u)) := hV_cont.comp (continuous_const.add continuous_id)
    have hKs : Continuous (fun u ↦ K (s + u)) := hK.comp (continuous_const.add continuous_id)
    exact (continuous_star.comp hVs).mul hKs |>.mul hVs
  set W : ℝ → Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ :=
    fun u ↦ TauCeti.dysonSeriesLeft (fun r ↦ (θ • opFh M) ⊗ₖ Ktilde r) u
  have hWt_cont : Continuous (fun r ↦ (θ • opFh M) ⊗ₖ Ktilde r) := by
    refine continuous_pi fun ⟨a, p⟩ ↦ continuous_pi fun ⟨b, q⟩ ↦ ?_
    simp only [Matrix.kronecker_apply]
    exact continuous_const.mul ((continuous_apply q).comp ((continuous_apply p).comp hKt_cont))
  -- Interaction picture factorization: `U_E(T) * U_E(s)ᴴ = (1 ⊗ V(T)) * W(T - s) * (1 ⊗ V(s)ᴴ)`
  have hinter : U_E T * (U_E s)ᴴ =
      ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ V T) * W (T - s) *
        ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ (V s)ᴴ) := by
    have hsh := dysonSeriesLeft_shift hG s (T - s)
    rw [norm_dysonSeriesLeft_le_unitary_mul hG hG_skew s, add_sub_cancel] at hsh
    rw [hsh]
    have hps : Continuous (fun r ↦ dilatedEvolutionGen (θ • opFh M) (H (s + r)) (K (s + r))) :=
      hG.comp (continuous_const.add continuous_id)
    have hderiv : ∀ u,
        HasDerivAt
          (fun r ↦ ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ V (s + r)) * W r *
            ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ (V s)ᴴ))
          (dilatedEvolutionGen (θ • opFh M) (H (s + u)) (K (s + u)) *
            (((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ V (s + u)) * W u *
              ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ (V s)ᴴ))) u := by
      intro u
      have hVu : HasDerivAt (fun r ↦ V (s + r)) (((-Complex.I) • H (s + u)) * V (s + u)) u := by
        have hadd : HasDerivAt (fun r : ℝ ↦ s + r) 1 u := by
          simpa using (hasDerivAt_const u s).fun_add (hasDerivAt_id u)
        have hVu' : HasDerivAt (fun r ↦ V (s + r))
            ((1 : ℝ) • (((-Complex.I) • H (s + u)) * V (s + u))) u :=
          (hV_deriv (s + u)).scomp u hadd
        rwa [one_smul] at hVu'
      have h1V : HasDerivAt (fun r ↦ (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ V (s + r))
          ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ (((-Complex.I) • H (s + u)) * V (s + u)))
          u := by
        simpa [Matrix.zero_kronecker, zero_add] using
          kronecker_hasDerivAt_mul (hasDerivAt_const u (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ))
            hVu
      have hWu : HasDerivAt W (((θ • opFh M) ⊗ₖ Ktilde u) * W u) u :=
        TauCeti.hasDerivAt_dysonSeriesLeft hWt_cont u
      have hmul := (h1V.mul hWu).mul_const ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ (V s)ᴴ)
      convert hmul using 1
      have hVVh : V (s + u) * (V (s + u))ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hV_u (s + u))
      rw [dilatedEvolutionGen_eq, Matrix.add_mul, Matrix.add_mul]
      congr 1
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ
              ((-Complex.I) • H (s + u))), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      · simp only [Matrix.mul_assoc]
        have hKstep : ((θ • opFh M) ⊗ₖ K (s + u)) *
            ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ V (s + u)) =
            ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ V (s + u)) *
              ((θ • opFh M) ⊗ₖ Ktilde u) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            Matrix.one_mul]
          congr 1; simp only [Ktilde]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVVh, Matrix.one_mul]
        rw [← Matrix.mul_assoc ((θ • opFh M) ⊗ₖ K (s + u)), hKstep, Matrix.mul_assoc]
    have heq := TauCeti.eq_dysonSeriesLeft_mul hps hderiv (T - s)
    have h0 : ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ V (s + 0)) * W 0 *
        ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ (V s)ᴴ) = 1 := by
      have hVVh : V s * (V s)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hV_u s)
      rw [add_zero, show W 0 = 1 from TauCeti.dysonSeriesLeft_zero _, Matrix.mul_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hVVh, Matrix.one_kronecker_one]
    rw [h0, Matrix.mul_one, add_sub_cancel] at heq
    exact heq.symm
  -- Extract the `(i, M)` block of `W(T - s)` via the Dyson series
  set blk : Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ Matrix.of fun a b ↦ X (i, a) (Fin.last M, b)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hblk_apply : ∀ X a b, blk X a b = X (i, a) (Fin.last M, b) := fun _ _ _ ↦ rfl
  have hB_eq : B = V T * blk (W (T - s)) * (V s)ᴴ := by
    ext a b
    have h1 : B a b = (U_E T * (U_E s)ᴴ) (i, a) (Fin.last M, b) := rfl
    rw [h1, hinter]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, hblk_apply]
    have hrow : ∀ r : n,
        ∑ c : Fin (M + 1), ∑ k : n,
          ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) i c * V T a k) *
            W (T - s) (c, k) (Fin.last M, r) =
        ∑ k : n, V T a k * W (T - s) (i, k) (Fin.last M, r) := by
      intro r
      rw [Finset.sum_eq_single i]
      · simp
      · intro c _ hci
        refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [Matrix.one_apply_ne (Ne.symm hci)]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hcol : ∑ c : Fin (M + 1), ∑ r : n,
          (∑ d : Fin (M + 1), ∑ k : n,
            ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) i d * V T a k) *
              W (T - s) (d, k) (c, r)) *
          ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) c (Fin.last M) * (V s)ᴴ r b) =
        ∑ r : n, (∑ k : n, V T a k * W (T - s) (i, k) (Fin.last M, r)) * (V s)ᴴ r b := by
      rw [Finset.sum_eq_single (Fin.last M)]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hrow r]; simp
      · intro c _ hcM; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [Matrix.one_apply_ne hcM]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hcol
  -- Bound `‖blk (W (T - s))‖` term-by-term using Lemma 9 and `TauCeti.norm_dysonTerm_le`
  set N0 : ℕ := Nat.ceil ((M : ℝ) / 4)
  have hN0_ge : (M : ℝ) / 4 ≤ (N0 : ℝ) := Nat.le_ceil _
  have hN0_pos : 0 < N0 := by
    have : (0 : ℝ) < N0 := lt_of_lt_of_le (by positivity) hN0_ge
    exact_mod_cast this
  have hdist : N0 ≤ Int.natAbs ((i.val : ℤ) - ((Fin.last M).val : ℤ)) := by
    have hiM : i.val ≤ M := Nat.le_of_lt_succ i.isLt
    have habs :
        (Int.natAbs ((i.val : ℤ) - ((Fin.last M).val : ℤ)) : ℝ) = (M : ℝ) - (i.val : ℝ) := by
      have : Int.natAbs ((i.val : ℤ) - (M : ℤ)) = M - i.val := by omega
      rw [Fin.val_last, this, Nat.cast_sub hiM]
    exact Nat.ceil_le.mpr (by rw [habs]; linarith)
  have hW_sum : HasSum (fun k ↦
      (((θ • opFh M) ^ k) i (Fin.last M)) •
        MulOpposite.unop (TauCeti.dysonTerm (fun r ↦ MulOpposite.op (Ktilde r)) k (T - s)))
      (blk (W (T - s))) := by
    have hop := TauCeti.hasSum_dysonSeries (MulOpposite.continuous_op.comp hWt_cont) (T - s)
    have hW_eq : MulOpposite.op (W (T - s)) =
        TauCeti.dysonSeries (MulOpposite.op ∘ fun r ↦ (θ • opFh M) ⊗ₖ Ktilde r) (T - s) :=
      TauCeti.op_dysonSeriesLeft _ _
    rw [← hW_eq] at hop
    let unopL : (Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ)ᵐᵒᵖ →L[ℝ]
        Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ :=
      { toLinearMap := (MulOpposite.opLinearEquiv ℝ).symm.toLinearMap
        cont := MulOpposite.continuous_unop }
    have hmap : HasSum (fun k ↦ (blk.comp unopL)
        (TauCeti.dysonTerm (MulOpposite.op ∘ fun r ↦ (θ • opFh M) ⊗ₖ Ktilde r) k (T - s)))
        (blk (W (T - s))) := hop.map (blk.comp unopL) (blk.comp unopL).continuous
    convert hmap using 1
    funext k
    change _ = blk (MulOpposite.unop (TauCeti.dysonTerm (fun r ↦ MulOpposite.op _) k (T - s)))
    rw [dysonTerm_kronecker_factor (θ • opFh M) hKt_cont k (T - s)]
    ext a b; rw [hblk_apply]; simp
  have hKt_norm : ∀ r ∈ Set.Icc 0 (T - s), ‖MulOpposite.op (Ktilde r)‖ ≤ Kmax := by
    intro r hr
    have hrs : s + r ∈ Set.Icc 0 T := ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩
    have h1 : ‖MulOpposite.op (Ktilde r)‖ = ‖Ktilde r‖ := rfl
    rw [h1]
    calc ‖(V (s + r))ᴴ * K (s + r) * V (s + r)‖
        ≤ ‖(V (s + r))ᴴ‖ * ‖K (s + r)‖ * ‖V (s + r)‖ := by
          calc ‖(V (s + r))ᴴ * K (s + r) * V (s + r)‖
              ≤ ‖(V (s + r))ᴴ * K (s + r)‖ * ‖V (s + r)‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ (‖(V (s + r))ᴴ‖ * ‖K (s + r)‖) * ‖V (s + r)‖ :=
                mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ 1 * Kmax * 1 := by
          have hVu := norm_l2Op_le_one_of_mem_unitaryGroup (hV_u (s + r))
          have hVhu : ‖(V (s + r))ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hVu
          exact mul_le_mul (mul_le_mul hVhu (hK_norm (s + r) hrs) (norm_nonneg _) zero_le_one)
            hVu (norm_nonneg _) (by positivity)
      _ = Kmax := by ring
  have hterm_bd : ∀ k : ℕ,
      ‖(((θ • opFh M) ^ k) i (Fin.last M)) •
          MulOpposite.unop (TauCeti.dysonTerm (fun r ↦ MulOpposite.op (Ktilde r)) k (T - s))‖ ≤
        if N0 ≤ k then ((2 : ℝ)⁻¹ ^ k) else 0 := by
    intro k
    have hpow_sm : ((θ • opFh M) ^ k) i (Fin.last M) =
        ((θ ^ k : ℝ) : ℂ) * (opFh M ^ k) i (Fin.last M) := by
      rw [smul_pow, Matrix.smul_apply, Complex.real_smul]
    by_cases hk : N0 ≤ k
    · simp only [hk, ↓reduceIte]
      have hk_pos : 0 < k := lt_of_lt_of_le hN0_pos hk
      have hk_rpos : (0 : ℝ) < k := by positivity
      have hk_ge : (M : ℝ) / 4 ≤ (k : ℝ) := le_trans hN0_ge (by exact_mod_cast hk)
      have hstirling : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp 1 ^ k := by
        rw [← Real.exp_nat_mul, mul_one]
        exact Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
      have hinv_fact : (k.factorial : ℝ)⁻¹ ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
        rw [div_pow, le_div_iff₀ (pow_pos hk_rpos k)]
        calc (k.factorial : ℝ)⁻¹ * (k : ℝ) ^ k = (k : ℝ) ^ k / (k.factorial : ℝ) := by ring
          _ ≤ Real.exp 1 ^ k := hstirling
      have hF_bd : ‖(opFh M ^ k) i (Fin.last M)‖ ≤ (M : ℝ) ^ k := by
        have h := opFh_pow_norm_le hM k i (Fin.last M)
        rwa [gridStep_inv M] at h
      have hD_bd : ‖MulOpposite.unop
            (TauCeti.dysonTerm (fun r ↦ MulOpposite.op (Ktilde r)) k (T - s))‖ ≤
          (Kmax * T) ^ k / (k.factorial : ℝ) := by
        have h1 := norm_dysonTerm_le_Icc (MulOpposite.continuous_op.comp hKt_cont)
          hKmax_nn hKt_norm k ⟨sub_nonneg.mpr hs.2, le_rfl⟩
        have hone : ‖(1 : (Matrix n n ℂ)ᵐᵒᵖ)‖ ≤ 1 := norm_l2Op_one_le
        have hTs : Kmax * (T - s) ≤ Kmax * T := by nlinarith [hs.1]
        have hpow_le : (Kmax * (T - s)) ^ k ≤ (Kmax * T) ^ k :=
          pow_le_pow_left₀ (mul_nonneg hKmax_nn (sub_nonneg.mpr hs.2)) hTs k
        calc ‖MulOpposite.unop
              (TauCeti.dysonTerm (fun r ↦ MulOpposite.op (Ktilde r)) k (T - s))‖
            = ‖TauCeti.dysonTerm (fun r ↦ MulOpposite.op (Ktilde r)) k (T - s)‖ := rfl
          _ ≤ ‖(1 : (Matrix n n ℂ)ᵐᵒᵖ)‖ * (Kmax * (T - s)) ^ k / (k.factorial : ℝ) := h1
          _ ≤ 1 * (Kmax * T) ^ k / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul hone hpow_le
                  (pow_nonneg (mul_nonneg hKmax_nn (sub_nonneg.mpr hs.2)) k) zero_le_one)
                (by positivity)
          _ = (Kmax * T) ^ k / (k.factorial : ℝ) := by ring
      have hbase_le : (θ * Kmax * T) * (M : ℝ) * (Real.exp 1 / (k : ℝ)) ≤ (2 : ℝ)⁻¹ := by
        have hM_div : (M : ℝ) / (k : ℝ) ≤ 4 := by rw [div_le_iff₀ hk_rpos]; linarith
        have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
        calc (θ * Kmax * T) * (M : ℝ) * (Real.exp 1 / (k : ℝ))
            = (θ * Kmax * T * Real.exp 1) * ((M : ℝ) / (k : ℝ)) := by ring
          _ ≤ (1 / (8 * Real.exp 1) * Real.exp 1) * 4 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hstep he_pos.le) hM_div
                (by positivity) (by positivity)
          _ = (2 : ℝ)⁻¹ := by field_simp [he_pos.ne']; ring
      calc ‖(((θ • opFh M) ^ k) i (Fin.last M)) •
              MulOpposite.unop (TauCeti.dysonTerm (fun r ↦ MulOpposite.op (Ktilde r)) k (T - s))‖
          = θ ^ k * ‖(opFh M ^ k) i (Fin.last M)‖ *
              ‖MulOpposite.unop
                (TauCeti.dysonTerm (fun r ↦ MulOpposite.op (Ktilde r)) k (T - s))‖ := by
            rw [hpow_sm, norm_smul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (pow_nonneg hθ_pos.le k)]
        _ ≤ θ ^ k * (M : ℝ) ^ k * ((Kmax * T) ^ k / (k.factorial : ℝ)) := by gcongr
        _ = (k.factorial : ℝ)⁻¹ * (θ * Kmax * T * (M : ℝ)) ^ k := by rw [div_eq_mul_inv]; ring
        _ ≤ (Real.exp 1 / (k : ℝ)) ^ k * (θ * Kmax * T * (M : ℝ)) ^ k := by gcongr
        _ = ((θ * Kmax * T) * (M : ℝ) * (Real.exp 1 / (k : ℝ))) ^ k := by ring
        _ ≤ (2 : ℝ)⁻¹ ^ k := pow_le_pow_left₀ (by positivity) hbase_le k
    · simp only [hk, ↓reduceIte]
      have hlt : k < Int.natAbs ((i.val : ℤ) - ((Fin.last M).val : ℤ)) := by omega
      rw [hpow_sm, opFh_pow_eq_zero_of_dist_gt M k i (Fin.last M) hlt, mul_zero, zero_smul,
        norm_zero]
  have hs_dom : Summable (fun k : ℕ ↦ if N0 ≤ k then ((2 : ℝ)⁻¹ ^ k) else 0) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hs_norm : Summable (fun k : ℕ ↦
      ‖(((θ • opFh M) ^ k) i (Fin.last M)) •
        MulOpposite.unop (TauCeti.dysonTerm (fun r ↦ MulOpposite.op (Ktilde r)) k (T - s))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hs_dom
  have h2pow : (2 : ℝ)⁻¹ ^ N0 ≤ (2 : ℝ) ^ (-(M : ℝ) / 4) := by
    have h1 : (2 : ℝ)⁻¹ ^ N0 = (2 : ℝ) ^ (-(N0 : ℝ)) := by
      rw [inv_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hblk_bd : ‖blk (W (T - s))‖ ≤ 2 * (2 : ℝ) ^ (-(M : ℝ) / 4) := by
    rw [← hW_sum.tsum_eq]
    calc ‖∑' k : ℕ, (((θ • opFh M) ^ k) i (Fin.last M)) •
            MulOpposite.unop (TauCeti.dysonTerm (fun r ↦ MulOpposite.op (Ktilde r)) k (T - s))‖
        ≤ ∑' k : ℕ, ‖(((θ • opFh M) ^ k) i (Fin.last M)) •
            MulOpposite.unop (TauCeti.dysonTerm (fun r ↦ MulOpposite.op (Ktilde r)) k (T - s))‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' k : ℕ, (if N0 ≤ k then ((2 : ℝ)⁻¹ ^ k) else 0) :=
          hs_norm.tsum_le_tsum hterm_bd hs_dom
      _ = 2 * (2 : ℝ)⁻¹ ^ N0 := tsum_geometric_inv_two_ge N0
      _ ≤ 2 * (2 : ℝ) ^ (-(M : ℝ) / 4) := by gcongr
  rw [hB_eq]
  have hVT := norm_l2Op_le_one_of_mem_unitaryGroup (hV_u T)
  have hVsh : ‖(V s)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_l2Op_le_one_of_mem_unitaryGroup (hV_u s)
  calc ‖V T * blk (W (T - s)) * (V s)ᴴ‖
      ≤ ‖V T * blk (W (T - s))‖ * ‖(V s)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖V T‖ * ‖blk (W (T - s))‖) * ‖(V s)ᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * (2 * (2 : ℝ) ^ (-(M : ℝ) / 4))) * 1 := by
        have hnn : 0 ≤ (2 : ℝ) ^ (-(M : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
        exact mul_le_mul (mul_le_mul hVT hblk_bd (norm_nonneg _) zero_le_one) hVsh
          (norm_nonneg _) (by positivity)
    _ = 2 * (2 : ℝ) ^ (-(M : ℝ) / 4) := by ring

private lemma general_energy_and_J_bound {n : Type*} [Fintype n] [DecidableEq n]
    {T Kmax : ℝ} (hT : 0 ≤ T) (hKmax_nn : 0 ≤ Kmax)
    {H K : ℝ → Matrix n n ℂ} (hH : Continuous H) (hK : Continuous K)
    (hH_herm : ∀ s, (H s).IsHermitian) (hK_nsd : ∀ s, (-K s).PosSemidef)
    (hK_norm : ∀ s ∈ Set.Icc 0 T, ‖K s‖ ≤ Kmax)
    (x0 : EuclideanSpace ℂ n) (hx0 : ‖x0‖ = 1) :
    let U_A := fun t ↦ TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s + K s) t
    let xVec := fun t ↦ U_A t *ᵥ x0.ofLp
    (∀ t j, HasDerivAt (fun s ↦ xVec s j) ((((-Complex.I) • H t + K t) *ᵥ xVec t) j) t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (xVec t)‖ ≤ 1) ∧
      Continuous (fun s ↦ ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖) ∧
      (∫ s in (0 : ℝ)..T, ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖) ≤
        min (Kmax * T) (Real.sqrt (Kmax * T / 2)) := by
  intro U_A xVec
  have hK_herm : ∀ s, (K s).IsHermitian := fun s ↦ by
    have h1 : (-K s)ᴴ = -K s := (hK_nsd s).isHermitian.eq
    rw [Matrix.conjTranspose_neg, neg_inj] at h1; exact h1
  have hA_cont : Continuous (fun s ↦ (-Complex.I) • H s + K s) :=
    (hH.const_smul (-Complex.I)).add hK
  have hx_deriv : ∀ t j,
      HasDerivAt (fun s ↦ xVec s j) ((((-Complex.I) • H t + K t) *ᵥ xVec t) j) t := by
    intro t j
    have hd := hasDerivAt_mulVec_apply (TauCeti.hasDerivAt_dysonSeriesLeft hA_cont t)
      (fun k ↦ hasDerivAt_const t (x0.ofLp k)) j
    have hz : (fun _ : n ↦ (0 : ℂ)) = 0 := rfl
    rw [hz, Matrix.mulVec_zero, Pi.zero_apply, add_zero, ← Matrix.mulVec_mulVec] at hd
    exact hd
  have hx_cont : ∀ j, Continuous (fun s ↦ xVec s j) := fun j ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t j).continuousAt
  have hnorm_sq_deriv : ∀ t,
      HasDerivAt (fun s ↦ ‖WithLp.toLp 2 (xVec s)‖ ^ 2)
        (-2 * Complex.re (star (xVec t) ⬝ᵥ ((-K t) *ᵥ xVec t))) t := by
    intro t
    have hsq_eq : (fun s ↦ ‖WithLp.toLp 2 (xVec s)‖ ^ 2) =
        fun s ↦ Complex.re (star (xVec s) ⬝ᵥ xVec s) := by
      funext s
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : star (xVec s j) * xVec s j = ((‖xVec s j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; norm_cast
      rw [hmul, Complex.ofReal_re]
    rw [hsq_eq]
    have hc : HasDerivAt (fun s ↦ star (xVec s) ⬝ᵥ xVec s)
        (star (((-Complex.I) • H t + K t) *ᵥ xVec t) ⬝ᵥ xVec t +
          star (xVec t) ⬝ᵥ (((-Complex.I) • H t + K t) *ᵥ xVec t)) t := by
      simp only [dotProduct, Pi.star_apply]
      have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (hx_deriv t j).star.fun_mul (hx_deriv t j)
      simpa [Finset.sum_add_distrib] using hsum
    have hre : HasDerivAt (fun s ↦ Complex.re (star (xVec s) ⬝ᵥ xVec s))
        (Complex.re (star (((-Complex.I) • H t + K t) *ᵥ xVec t) ⬝ᵥ xVec t +
          star (xVec t) ⬝ᵥ (((-Complex.I) • H t + K t) *ᵥ xVec t))) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
    convert hre using 1
    have hskew_H : star (((-Complex.I) • H t) *ᵥ xVec t) ⬝ᵥ xVec t +
        star (xVec t) ⬝ᵥ (((-Complex.I) • H t) *ᵥ xVec t) = 0 := by
      have h1 : star (((-Complex.I) • H t) *ᵥ xVec t) ⬝ᵥ xVec t =
          star (xVec t) ⬝ᵥ (((-Complex.I) • H t)ᴴ *ᵥ xVec t) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
          Finset.sum_mul, Finset.mul_sum, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
      rw [h1, Matrix.conjTranspose_smul, (hH_herm t).eq]
      simp [Matrix.neg_mulVec, dotProduct_neg]
    have hK_symm : star (K t *ᵥ xVec t) ⬝ᵥ xVec t = star (xVec t) ⬝ᵥ (K t *ᵥ xVec t) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hKjk : star (K t k j) = K t j k := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hK_herm t).eq j) k
      rw [hKjk]; ring
    have hsplit : star (((-Complex.I) • H t + K t) *ᵥ xVec t) ⬝ᵥ xVec t +
        star (xVec t) ⬝ᵥ (((-Complex.I) • H t + K t) *ᵥ xVec t) =
        -(2 : ℂ) * (star (xVec t) ⬝ᵥ ((-K t) *ᵥ xVec t)) := by
      rw [Matrix.add_mulVec, Pi.star_def]
      have hstar_add : star (((-Complex.I) • H t) *ᵥ xVec t + K t *ᵥ xVec t) =
          star (((-Complex.I) • H t) *ᵥ xVec t) + star (K t *ᵥ xVec t) := star_add _ _
      rw [← Pi.star_def, hstar_add, add_dotProduct, dotProduct_add]
      have hsum2 : (star (((-Complex.I) • H t) *ᵥ xVec t) ⬝ᵥ xVec t +
            star (K t *ᵥ xVec t) ⬝ᵥ xVec t) +
          (star (xVec t) ⬝ᵥ (((-Complex.I) • H t) *ᵥ xVec t) +
            star (xVec t) ⬝ᵥ (K t *ᵥ xVec t)) =
          (star (((-Complex.I) • H t) *ᵥ xVec t) ⬝ᵥ xVec t +
            star (xVec t) ⬝ᵥ (((-Complex.I) • H t) *ᵥ xVec t)) +
          (star (K t *ᵥ xVec t) ⬝ᵥ xVec t + star (xVec t) ⬝ᵥ (K t *ᵥ xVec t)) := by ring
      rw [hsum2, hskew_H, zero_add, hK_symm, Matrix.neg_mulVec, dotProduct_neg]; ring
    rw [hsplit]; simp [Complex.mul_re]
  have hx_norm_le : ∀ t ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (xVec t)‖ ≤ 1 := by
    intro t ht
    have hanti : AntitoneOn (fun s ↦ ‖WithLp.toLp 2 (xVec s)‖ ^ 2) (Set.Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (continuous_iff_continuousAt.mpr fun s ↦ (hnorm_sq_deriv s).continuousAt).continuousOn
        (fun s _ ↦ (hnorm_sq_deriv s).differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by
          rw [(hnorm_sq_deriv s).deriv]
          have hnn : 0 ≤ Complex.re (star (xVec s) ⬝ᵥ ((-K s) *ᵥ xVec s)) :=
            (hK_nsd s).re_dotProduct_nonneg (xVec s)
          linarith)
    have hle : ‖WithLp.toLp 2 (xVec t)‖ ^ 2 ≤ ‖WithLp.toLp 2 (xVec 0)‖ ^ 2 :=
      hanti ⟨le_rfl, hT⟩ ht ht.1
    have h0 : ‖WithLp.toLp 2 (xVec 0)‖ = 1 := by
      simp [xVec, U_A, TauCeti.dysonSeriesLeft_zero, hx0]
    rw [h0, one_pow] at hle
    nlinarith [norm_nonneg (WithLp.toLp 2 (xVec t))]
  have hKx_cont : Continuous (fun s ↦ ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖) := by
    refine Continuous.norm (continuous_toLp_fun fun j ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finset_sum_aux _ fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply j).comp hK)).mul (hx_cont k)
  set J : ℝ := ∫ s in (0 : ℝ)..T, ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hT fun s _ ↦ norm_nonneg _
  have hJ_le1 : J ≤ Kmax * T := by
    calc J ≤ ∫ _ in (0 : ℝ)..T, Kmax := by
          refine intervalIntegral.integral_mono_on hT (hKx_cont.intervalIntegrable 0 T)
            intervalIntegrable_const fun s hs ↦ ?_
          calc ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖
              ≤ ‖K s‖ * ‖WithLp.toLp 2 (xVec s)‖ :=
                Matrix.l2_opNorm_mulVec (K s) (WithLp.toLp 2 (xVec s))
            _ ≤ Kmax * 1 := mul_le_mul (hK_norm s hs) (hx_norm_le s hs) (norm_nonneg _) hKmax_nn
            _ = Kmax := mul_one _
      _ = Kmax * T := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hJ_le2 : J ≤ Real.sqrt (Kmax * T / 2) := by
    have hcs := intervalIntegral_sq_cauchy_schwarz hT hKx_cont
    have hquad_cont : Continuous (fun s ↦ Complex.re (star (xVec s) ⬝ᵥ ((-K s) *ᵥ xVec s))) := by
      refine Complex.continuous_re.comp ?_
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      refine continuous_finset_sum_aux _ fun j _ ↦ (continuous_star.comp (hx_cont j)).mul ?_
      exact continuous_finset_sum_aux _ fun k _ ↦
        ((continuous_apply k).comp ((continuous_apply j).comp hK.neg)).mul (hx_cont k)
    have hint_quad : ∫ s in (0 : ℝ)..T, Complex.re (star (xVec s) ⬝ᵥ ((-K s) *ᵥ xVec s)) =
        (1 - ‖WithLp.toLp 2 (xVec T)‖ ^ 2) / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ -(‖WithLp.toLp 2 (xVec s)‖ ^ 2 / 2))
        (fun s _ ↦ by convert ((hnorm_sq_deriv s).div_const 2).neg using 1; ring)
        (hquad_cont.intervalIntegrable 0 T)
      have h0 : ‖WithLp.toLp 2 (xVec 0)‖ = 1 := by
        simp [xVec, U_A, TauCeti.dysonSeriesLeft_zero, hx0]
      rw [h0, one_pow] at hftc; linarith
    have hint_sq_le : ∫ s in (0 : ℝ)..T, ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ ^ 2 ≤ Kmax / 2 := by
      calc ∫ s in (0 : ℝ)..T, ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ ^ 2
          ≤ ∫ s in (0 : ℝ)..T, Kmax * Complex.re (star (xVec s) ⬝ᵥ ((-K s) *ᵥ xVec s)) := by
            refine intervalIntegral.integral_mono_on hT ((hKx_cont.pow 2).intervalIntegrable 0 T)
              ((continuous_const.mul hquad_cont).intervalIntegrable 0 T) fun s hs ↦ ?_
            have hneg : ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ = ‖WithLp.toLp 2 ((-K s) *ᵥ xVec s)‖ := by
              rw [Matrix.neg_mulVec, WithLp.toLp_neg, norm_neg]
            rw [hneg]
            calc ‖WithLp.toLp 2 ((-K s) *ᵥ xVec s)‖ ^ 2
                ≤ ‖-K s‖ * Complex.re (star (xVec s) ⬝ᵥ ((-K s) *ᵥ xVec s)) :=
                  norm_mulVec_sq_le_of_posSemidef (hK_nsd s) (xVec s)
              _ = ‖K s‖ * Complex.re (star (xVec s) ⬝ᵥ ((-K s) *ᵥ xVec s)) := by rw [norm_neg]
              _ ≤ Kmax * Complex.re (star (xVec s) ⬝ᵥ ((-K s) *ᵥ xVec s)) :=
                  mul_le_mul_of_nonneg_right (hK_norm s hs) ((hK_nsd s).re_dotProduct_nonneg _)
        _ = Kmax * ∫ s in (0 : ℝ)..T, Complex.re (star (xVec s) ⬝ᵥ ((-K s) *ᵥ xVec s)) :=
            intervalIntegral.integral_const_mul _ _
        _ = Kmax * ((1 - ‖WithLp.toLp 2 (xVec T)‖ ^ 2) / 2) := by rw [hint_quad]
        _ ≤ Kmax * (1 / 2) := by gcongr; linarith [sq_nonneg ‖WithLp.toLp 2 (xVec T)‖]
        _ = Kmax / 2 := by ring
    have hJ_sq : J ^ 2 ≤ Kmax * T / 2 := by
      calc J ^ 2
          ≤ T * ∫ s in (0 : ℝ)..T, ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ ^ 2 := hcs
        _ ≤ T * (Kmax / 2) := mul_le_mul_of_nonneg_left hint_sq_le hT
        _ = Kmax * T / 2 := by ring
    rw [← Real.sqrt_sq hJ_nn]
    exact Real.sqrt_le_sqrt hJ_sq
  exact ⟨hx_deriv, hx_norm_le, hKx_cont, le_min hJ_le1 hJ_le2⟩

private lemma general_interior_error_E {M : ℕ} (hM : 0 < M) {n : Type*} [Fintype n]
    {θ T : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7)
    {H K : ℝ → Matrix n n ℂ} (hH : Continuous H) (hK : Continuous K)
    (hH_herm : ∀ s, (H s).IsHermitian) (hK_herm : ∀ s, (K s).IsHermitian)
    {xVec : ℝ → n → ℂ} (hx_cont : ∀ j, Continuous (fun s ↦ xVec s j))
    (hKx_cont : Continuous (fun s ↦ ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖)) :
    let β := betaOfTheta θ
    let J : ℝ := ∫ s in (0 : ℝ)..T, ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖
    let R_vec : ℝ → (Fin (M + 1) × n) → ℂ := fun t ⟨i, j⟩ ↦
      if i = Fin.last M then 0
      else (θ : ℂ) * ((opFh M *ᵥ discreteProfileVec M β) i -
        continuousF (continuousR θ) (gridNode M i)) * (K t *ᵥ xVec t) j
    ∃ E_vec : ℝ → (Fin (M + 1) × n) → ℂ,
      E_vec 0 = 0 ∧
      (∀ t p, HasDerivAt (fun s ↦ E_vec s p)
        ((dilatedEvolutionGen (θ • opFhHat M) (H t) (K t) *ᵥ E_vec t) p + R_vec t p) t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (E_vec t)‖ ≤ constC θ * J * gridStep M ^ (3 / 2 : ℝ)) ∧
      (∀ t j, E_vec t (Fin.last M, j) = 0) := by
  intro β J R_vec
  classical
  have hGhat_cont : Continuous (fun s ↦ dilatedEvolutionGen (θ • opFhHat M) (H s) (K s)) :=
    continuous_dilatedGen_local (θ • opFhHat M) hH hK
  have hGhat_skew : ∀ s, dilatedEvolutionGen (θ • opFhHat M) (H s) (K s) ∈
      skewAdjoint (Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ) := fun s ↦ by
    refine dilatedEvolutionGen_mem_skewAdjoint ?_ (hH_herm s) (hK_herm s)
    rw [skewAdjoint.mem_iff]; change (θ • opFhHat M)ᴴ = -(θ • opFhHat M)
    have hF : (opFhHat M)ᴴ = -opFhHat M := skewAdjoint.mem_iff.mp (opFhHat_mem_skewAdjoint M)
    rw [Matrix.conjTranspose_smul, star_trivial, hF, smul_neg]
  set U_hat : ℝ → Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ :=
    fun t ↦ TauCeti.dysonSeriesLeft (fun s ↦ dilatedEvolutionGen (θ • opFhHat M) (H s) (K s)) t
  have hUhat_u : ∀ t, U_hat t ∈ Matrix.unitaryGroup (Fin (M + 1) × n) ℂ := fun t ↦
    dysonSeriesLeft_mem_unitary_of_skew hGhat_cont hGhat_skew t
  have hR_cont : ∀ p, Continuous (fun s ↦ R_vec s p) := fun ⟨i, j⟩ ↦ by
    by_cases hi : i = Fin.last M
    · simp only [R_vec, hi, ↓reduceIte]; exact continuous_const
    · simp only [R_vec, hi, ↓reduceIte]
      refine continuous_const.mul ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finset_sum_aux _ fun k _ ↦
        ((continuous_apply k).comp ((continuous_apply j).comp hK)).mul (hx_cont k)
  have hUhat_cont : Continuous U_hat := TauCeti.continuous_dysonSeriesLeft hGhat_cont
  have hUR_cont : ∀ p, Continuous (fun s ↦ ((U_hat s)ᴴ *ᵥ R_vec s) p) := fun p ↦ by
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum_aux _ fun q _ ↦ ?_
    let ev : Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ X p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (ev.continuous.comp (continuous_star.comp hUhat_cont)).mul (hR_cont q)
  set E_vec : ℝ → (Fin (M + 1) × n) → ℂ := fun t ↦
    U_hat t *ᵥ (fun q ↦ ∫ s in (0 : ℝ)..t, ((U_hat s)ᴴ *ᵥ R_vec s) q)
  have hE0 : E_vec 0 = 0 := by ext p; simp [E_vec, Matrix.mulVec, dotProduct]
  have hE_deriv : ∀ t p,
      HasDerivAt (fun s ↦ E_vec s p)
        ((dilatedEvolutionGen (θ • opFhHat M) (H t) (K t) *ᵥ E_vec t) p + R_vec t p) t := by
    intro t p
    have hI : ∀ q, HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, ((U_hat τ)ᴴ *ᵥ R_vec τ) q)
        (((U_hat t)ᴴ *ᵥ R_vec t) q) t := fun q ↦
      intervalIntegral.integral_hasDerivAt_right ((hUR_cont q).intervalIntegrable 0 t)
        ((hUR_cont q).stronglyMeasurableAtFilter _ _) (hUR_cont q).continuousAt
    have hd := hasDerivAt_mulVec_apply (TauCeti.hasDerivAt_dysonSeriesLeft hGhat_cont t) hI p
    convert hd using 1
    have hUUh : U_hat t * (U_hat t)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hUhat_u t)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUUh, Matrix.one_mulVec]
  have hE_l2_bd : ∀ t ∈ Set.Icc 0 T,
      ‖WithLp.toLp 2 (E_vec t)‖ ≤ constC θ * J * gridStep M ^ (3 / 2 : ℝ) := by
    intro t ht
    have hUR_lp : Continuous (fun s ↦ WithLp.toLp 2 ((U_hat s)ᴴ *ᵥ R_vec s)) :=
      continuous_toLp_fun hUR_cont
    have hvec : WithLp.toLp 2 (E_vec t) =
        WithLp.toLp 2 (U_hat t *ᵥ
          (∫ s in (0 : ℝ)..t, WithLp.toLp 2 ((U_hat s)ᴴ *ᵥ R_vec s)).ofLp) := by
      congr 1; ext p; simp only [E_vec, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [ofLp_integral_eq (hUR_lp.intervalIntegrable 0 t) q]; rfl
    rw [hvec, norm_toLp_mulVec_of_mem_unitaryGroup (hUhat_u t), WithLp.toLp_ofLp]
    have hR_l2 : ∀ s ∈ Set.Icc 0 t,
        ‖WithLp.toLp 2 ((U_hat s)ᴴ *ᵥ R_vec s)‖ ≤
          constC θ * gridStep M ^ (3 / 2 : ℝ) * ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ := by
      intro s _
      have hUh : (U_hat s)ᴴ ∈ Matrix.unitaryGroup (Fin (M + 1) × n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        change (U_hat s)ᴴ * ((U_hat s)ᴴ)ᴴ = 1
        rw [Matrix.conjTranspose_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff'.mp (hUhat_u s)
      rw [norm_toLp_mulVec_of_mem_unitaryGroup hUh]
      have hh_pos : 0 < gridStep M := gridStep_pos hM
      have hC_nn : 0 ≤ constC θ := (constC_pos hθ_pos hθ_le).le
      have hsq : ‖WithLp.toLp 2 (R_vec s)‖ ^ 2 ≤
          (constC θ * gridStep M ^ (3 / 2 : ℝ) * ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        have hinner : ∀ i : Fin (M + 1),
            ∑ j : n, ‖R_vec s (i, j)‖ ^ 2 ≤
              if i = Fin.last M then 0
              else (constC θ * gridStep M ^ 2) ^ 2 * ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ ^ 2 := by
          intro i
          by_cases hi : i = Fin.last M
          · simp [R_vec, hi]
          · simp only [R_vec, hi, ↓reduceIte]
            have hcor := cor_g_all_nonlast hθ_pos hθ_le hM i hi
            have hfac : ∀ j : n,
                ‖(θ : ℂ) * ((opFh M *ᵥ discreteProfileVec M β) i -
                  continuousF (continuousR θ) (gridNode M i)) * (K s *ᵥ xVec s) j‖ ^ 2 =
                (θ * ‖(opFh M *ᵥ discreteProfileVec M β) i -
                  continuousF (continuousR θ) (gridNode M i)‖) ^ 2 * ‖(K s *ᵥ xVec s) j‖ ^ 2 := by
              intro j
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ_pos.le, mul_pow]
            simp_rw [hfac, ← Finset.mul_sum]
            rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (K s *ᵥ xVec s))]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hcor 2) (sq_nonneg _)
        have hM_h : (M : ℝ) * (gridStep M ^ 2) ^ 2 = (gridStep M ^ (3 / 2 : ℝ)) ^ 2 := by
          have hr1 : (gridStep M ^ (3 / 2 : ℝ)) ^ 2 = gridStep M ^ (3 : ℝ) := by
            rw [← Real.rpow_natCast (gridStep M ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hh_pos.le]
            norm_num
          rw [hr1, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, gridStep_eq]
          have hM_ne : (M : ℝ) ≠ 0 := by positivity
          field_simp [hM_ne]
        calc ∑ i : Fin (M + 1), ∑ j : n, ‖R_vec s (i, j)‖ ^ 2
            ≤ ∑ i : Fin (M + 1), if i = Fin.last M then (0 : ℝ)
                else (constC θ * gridStep M ^ 2) ^ 2 * ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hinner i
          _ = (M : ℝ) * ((constC θ * gridStep M ^ 2) ^ 2 *
                ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ ^ 2) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
              have hcard : (Finset.univ.filter fun i : Fin (M + 1) ↦ ¬i = Fin.last M).card = M := by
                have heq : Finset.univ.filter (fun i : Fin (M + 1) ↦ ¬i = Fin.last M) =
                    Finset.univ.erase (Fin.last M) := by ext i; simp [Finset.mem_erase]
                rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin]; simp
              rw [hcard]
          _ = ((M : ℝ) * (gridStep M ^ 2) ^ 2) *
                (constC θ * ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖) ^ 2 := by ring
          _ = (constC θ * gridStep M ^ (3 / 2 : ℝ) * ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖) ^ 2 := by
              rw [hM_h]; ring
      have hrhs_nn : 0 ≤ constC θ * gridStep M ^ (3 / 2 : ℝ) * ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ :=
        mul_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg hh_pos.le _)) (norm_nonneg _)
      nlinarith [norm_nonneg (WithLp.toLp 2 (R_vec s))]
    have hJt_le : ∫ s in (0 : ℝ)..t, ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ ≤ J := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hKx_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
        (hKx_cont.intervalIntegrable (μ := MeasureTheory.volume) t T)
      have hrem : 0 ≤ ∫ s in t..T, ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ :=
        intervalIntegral.integral_nonneg ht.2 fun s _ ↦ norm_nonneg _
      linarith
    have hC_nn : 0 ≤ constC θ * gridStep M ^ (3 / 2 : ℝ) :=
      mul_nonneg (constC_pos hθ_pos hθ_le).le (Real.rpow_nonneg (gridStep_pos hM).le _)
    calc ‖∫ s in (0 : ℝ)..t, WithLp.toLp 2 ((U_hat s)ᴴ *ᵥ R_vec s)‖
        ≤ ∫ s in (0 : ℝ)..t, constC θ * gridStep M ^ (3 / 2 : ℝ) *
            ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ :=
          norm_integral_le_of_nonneg_bound ht.1 (hUR_lp.intervalIntegrable 0 t)
            ((continuous_const.mul hKx_cont).intervalIntegrable 0 t) hR_l2
      _ = constC θ * gridStep M ^ (3 / 2 : ℝ) *
            ∫ s in (0 : ℝ)..t, ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ constC θ * gridStep M ^ (3 / 2 : ℝ) * J := mul_le_mul_of_nonneg_left hJt_le hC_nn
      _ = constC θ * J * gridStep M ^ (3 / 2 : ℝ) := by ring
  have hE_last : ∀ t j, E_vec t (Fin.last M, j) = 0 := by
    set E_last : ℝ → n → ℂ := fun t j ↦ E_vec t (Fin.last M, j)
    have hElast_ode : ∀ t j,
        HasDerivAt (fun s ↦ E_last s j) ((((-Complex.I) • H t) *ᵥ E_last t) j) t := by
      intro t j
      have hd := hE_deriv t (Fin.last M, j)
      convert hd using 1
      have hR0 : R_vec t (Fin.last M, j) = 0 := by simp [R_vec]
      rw [hR0, add_zero]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, dilatedEvolutionGen_eq,
        Matrix.add_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]
      have hFhat0 : ∀ c : Fin (M + 1), opFhHat M (Fin.last M) c = 0 := fun c ↦ by
        rw [opFhHat_eq, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Matrix.mul_apply]
        have hz : ∀ l, projP M (Fin.last M) l = 0 := fun l ↦ by rw [projP_apply]; simp
        simp [hz]
      rw [Finset.sum_eq_single (Fin.last M)]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [hFhat0, E_last]
      · intro c _ hcM
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [Matrix.one_apply_ne (Ne.symm hcM), hFhat0]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro t
    have hV_cont : Continuous (fun s ↦ (-Complex.I) • H s) := hH.const_smul (-Complex.I)
    set V : ℝ → Matrix n n ℂ := fun s ↦ TauCeti.dysonSeriesLeft (fun r ↦ (-Complex.I) • H r) s
    have hH_skew : ∀ s, (-Complex.I) • H s ∈ skewAdjoint (Matrix n n ℂ) := fun s ↦ by
      rw [skewAdjoint.mem_iff]; change ((-Complex.I) • H s)ᴴ = -((-Complex.I) • H s)
      rw [Matrix.conjTranspose_smul, (hH_herm s).eq]; simp
    have hVh_deriv : ∀ s, HasDerivAt (fun r ↦ (V r)ᴴ) ((V s)ᴴ * (Complex.I • H s)) s := fun s ↦ by
      have hd := (TauCeti.hasDerivAt_dysonSeriesLeft hV_cont s).star
      convert hd using 1; symm
      change (((-Complex.I) • H s) * V s)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, (hH_herm s).eq]; simp
    have hconst_d : ∀ s j, HasDerivAt (fun r ↦ ((V r)ᴴ *ᵥ E_last r) j) 0 s := fun s j ↦ by
      have hd := hasDerivAt_mulVec_apply (hVh_deriv s) (hElast_ode s) j
      convert hd using 1
      rw [Matrix.mulVec_mulVec, ← Pi.add_apply, ← Matrix.add_mulVec, ← Matrix.mul_add]
      have h0 : Complex.I • H s + (-Complex.I) • H s = 0 := by
        rw [← add_smul, add_neg_cancel, zero_smul]
      rw [h0, Matrix.mul_zero, Matrix.zero_mulVec, Pi.zero_apply]
    have hVE0 : (V t)ᴴ *ᵥ E_last t = 0 := by
      ext j
      have hc := is_const_of_deriv_eq_zero (fun s ↦ (hconst_d s j).differentiableAt)
        (fun s ↦ (hconst_d s j).deriv) t 0
      have hE0' : E_last 0 = 0 := by ext k; simp [E_last, hE0]
      rw [hc, hE0', Matrix.mulVec_zero, Pi.zero_apply]
    intro j
    have hVu := dysonSeriesLeft_mem_unitary_of_skew hV_cont hH_skew t
    have h1 : E_last t = V t *ᵥ ((V t)ᴴ *ᵥ E_last t) := by
      have hVVh : V t * (V t)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hVu
      rw [Matrix.mulVec_mulVec, hVVh, Matrix.one_mulVec]
    change E_last t j = 0
    rw [h1, hVE0, Matrix.mulVec_zero, Pi.zero_apply]
  exact ⟨E_vec, hE0, hE_deriv, hE_l2_bd, hE_last⟩

private lemma general_boundary_mismatch_Delta {M : ℕ} (hM : 0 < M) {n : Type*} [Fintype n]
    [DecidableEq n] {θ T Kmax : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7) (hT : 0 ≤ T)
    (hKmax_nn : 0 ≤ Kmax) (hstep : θ * Kmax * T ≤ 1 / (8 * Real.exp 1))
    {H K : ℝ → Matrix n n ℂ} (hH : Continuous H) (hK : Continuous K)
    (hH_herm : ∀ s, (H s).IsHermitian) (hK_herm : ∀ s, (K s).IsHermitian)
    (hK_norm : ∀ s ∈ Set.Icc 0 T, ‖K s‖ ≤ Kmax)
    {x : Fin (M + 1)} (hx : x ∈ midIndices M) (x0 : EuclideanSpace ℂ n)
    {xVec : ℝ → n → ℂ} (hx0_eq : xVec 0 = x0.ofLp)
    (hx_deriv : ∀ t j, HasDerivAt (fun s ↦ xVec s j) ((((-Complex.I) • H t + K t) *ᵥ xVec t) j) t)
    (hx_norm_le : ∀ t ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (xVec t)‖ ≤ 1)
    (hKx_cont : Continuous (fun s ↦ ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖))
    (E_vec : ℝ → (Fin (M + 1) × n) → ℂ) (hE0 : E_vec 0 = 0)
    (hE_deriv : ∀ t p, HasDerivAt (fun s ↦ E_vec s p)
      ((dilatedEvolutionGen (θ • opFhHat M) (H t) (K t) *ᵥ E_vec t) p +
        (if p.1 = Fin.last M then 0
        else (θ : ℂ) * ((opFh M *ᵥ discreteProfileVec M (betaOfTheta θ)) p.1 -
          continuousF (continuousR θ) (gridNode M p.1)) * (K t *ᵥ xVec t) p.2)) t)
    (hE_l2_bd : ∀ t ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (E_vec t)‖ ≤
      constC θ * (∫ s in (0 : ℝ)..T, ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖) * gridStep M ^ (3 / 2 : ℝ))
    (hE_last : ∀ t j, E_vec t (Fin.last M, j) = 0) :
    let β := betaOfTheta θ
    let J : ℝ := ∫ s in (0 : ℝ)..T, ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖
    let U_E := fun t ↦
      TauCeti.dysonSeriesLeft (fun s ↦ dilatedEvolutionGen (θ • opFh M) (H s) (K s)) t
    let U_d := fun t ↦ U_E t *ᵥ fun ⟨i, j⟩ ↦ discreteProfileVec M β i * x0.ofLp j
    ‖WithLp.toLp 2 (fun j : n ↦
        (discreteProfileVec M β x * xVec T j + E_vec T (x, j)) - U_d T (x, j))‖ ≤
      (2 * J + (M : ℝ) * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) / (8 * Real.exp 1)) *
        (2 : ℝ) ^ (-(M : ℝ) / 4) := by
  intro β J U_E U_d
  have hβ : 3 ≤ β := three_le_betaOfTheta hθ_pos hθ_le
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hT fun s _ ↦ norm_nonneg _
  have hx_cont : ∀ j, Continuous (fun s ↦ xVec s j) := fun j ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t j).continuousAt
  have hG_cont : Continuous (fun s ↦ dilatedEvolutionGen (θ • opFh M) (H s) (K s)) :=
    continuous_dilatedGen_local (θ • opFh M) hH hK
  have hG_skew : ∀ s, dilatedEvolutionGen (θ • opFh M) (H s) (K s) ∈
      skewAdjoint (Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ) := fun s ↦ by
    refine dilatedEvolutionGen_mem_skewAdjoint ?_ (hH_herm s) (hK_herm s)
    rw [skewAdjoint.mem_iff]; change (θ • opFh M)ᴴ = -(θ • opFh M)
    have hF : (opFh M)ᴴ = -opFh M := skewAdjoint.mem_iff.mp (opFh_mem_skewAdjoint M)
    rw [Matrix.conjTranspose_smul, star_trivial, hF, smul_neg]
  set U_ideal : ℝ → (Fin (M + 1) × n) → ℂ := fun t ⟨i, j⟩ ↦ discreteProfileVec M β i * xVec t j
  set U_ex : ℝ → (Fin (M + 1) × n) → ℂ := fun t p ↦ U_ideal t p + E_vec t p
  set Δ_vec : ℝ → (Fin (M + 1) × n) → ℂ := fun t p ↦ U_ex t p - U_d t p
  set b_sys : ℝ → n → ℂ := fun t ↦
    K t *ᵥ xVec t +
      (((θ * ((2 * (M : ℝ) - 1) / 4) : ℝ) : ℂ) • (K t *ᵥ fun j ↦ U_ex t (⟨M - 1, by omega⟩, j)))
  set B_vec : ℝ → (Fin (M + 1) × n) → ℂ := fun t ⟨i, j⟩ ↦ if i = Fin.last M then b_sys t j else 0
  have hΔ_ode : ∀ t p,
      HasDerivAt (fun s ↦ Δ_vec s p)
        ((dilatedEvolutionGen (θ • opFh M) (H t) (K t) *ᵥ Δ_vec t) p + B_vec t p) t := by
    intro t ⟨i, j⟩
    have hUd : HasDerivAt (fun s ↦ U_d s (i, j))
        ((dilatedEvolutionGen (θ • opFh M) (H t) (K t) *ᵥ U_d t) (i, j)) t := by
      have hd := hasDerivAt_mulVec_apply (TauCeti.hasDerivAt_dysonSeriesLeft hG_cont t)
        (fun p : Fin (M + 1) × n ↦ hasDerivAt_const t (discreteProfileVec M β p.1 * x0.ofLp p.2))
        (i, j)
      have hz : (fun _ : Fin (M + 1) × n ↦ (0 : ℂ)) = 0 := rfl
      rw [hz, Matrix.mulVec_zero, Pi.zero_apply, add_zero, ← Matrix.mulVec_mulVec] at hd; exact hd
    have hUideal : HasDerivAt (fun s ↦ U_ideal s (i, j))
        (discreteProfileVec M β i * (((-Complex.I) • H t + K t) *ᵥ xVec t) j) t :=
      (hx_deriv t j).const_mul (discreteProfileVec M β i)
    have hsub := (hUideal.fun_add (hE_deriv t (i, j))).fun_sub hUd
    convert hsub using 1
    have hG_lin : (dilatedEvolutionGen (θ • opFh M) (H t) (K t) *ᵥ Δ_vec t) (i, j) =
        (dilatedEvolutionGen (θ • opFh M) (H t) (K t) *ᵥ U_ideal t) (i, j) +
          (dilatedEvolutionGen (θ • opFh M) (H t) (K t) *ᵥ E_vec t) (i, j) -
          (dilatedEvolutionGen (θ • opFh M) (H t) (K t) *ᵥ U_d t) (i, j) := by
      have hdecomp : Δ_vec t = U_ideal t + E_vec t - U_d t := rfl
      rw [hdecomp, Matrix.mulVec_sub, Matrix.mulVec_add]; rfl
    rw [hG_lin]
    have hG_ideal : (dilatedEvolutionGen (θ • opFh M) (H t) (K t) *ᵥ U_ideal t) (i, j) =
        discreteProfileVec M β i * (((-Complex.I) • H t) *ᵥ xVec t) j +
          (θ : ℂ) * (opFh M *ᵥ discreteProfileVec M β) i * (K t *ᵥ xVec t) j := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, dilatedEvolutionGen_eq,
        Matrix.add_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, U_ideal]
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp only [Matrix.one_apply_eq, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        · intro c _ hci; refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [Matrix.one_apply_ne (Ne.symm hci)]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.real_smul]; ring
    have hG_E_eq : (dilatedEvolutionGen (θ • opFhHat M) (H t) (K t) *ᵥ E_vec t) (i, j) -
        (dilatedEvolutionGen (θ • opFh M) (H t) (K t) *ᵥ E_vec t) (i, j) =
        if i = Fin.last M then
          ((θ * ((2 * (M : ℝ) - 1) / 4) : ℝ) : ℂ) *
            (K t *ᵥ fun k ↦ E_vec t (⟨M - 1, by omega⟩, k)) j
        else 0 := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, dilatedEvolutionGen_eq,
        Matrix.add_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]
      trans (∑ c : Fin (M + 1), ∑ k : n,
          (θ : ℂ) * ((opFhHat M i c - opFh M i c) * K t j k * E_vec t (c, k)))
      · rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Complex.real_smul]; ring
      by_cases hi : i = Fin.last M
      · subst hi
        simp only [↓reduceIte]
        have hFhat0 : ∀ c : Fin (M + 1), opFhHat M (Fin.last M) c = 0 := fun c ↦ by
          rw [opFhHat_eq, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [Matrix.mul_apply]
          have hz : ∀ l, projP M (Fin.last M) l = 0 := fun l ↦ by rw [projP_apply]; simp
          simp [hz]
        rw [Finset.sum_eq_single ⟨M - 1, by omega⟩]
        · rw [hFhat0, zero_sub]
          have hentry : opFh M (Fin.last M) ⟨M - 1, by omega⟩ =
              -(((2 * (M : ℝ) - 1) / 4 : ℝ) : ℂ) := by
            rw [opFh_apply, Fin.val_last]
            dsimp only
            split_ifs
            · omega
            · rw [Nat.cast_sub hM, Nat.cast_one]; push_cast; ring
            · omega
          rw [hentry, neg_neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast; ring
        · intro c _ hne
          rw [hFhat0, zero_sub]
          have h0 : opFh M (Fin.last M) c = 0 := by
            have h1 : c.val ≠ M + 1 := by omega
            have h2 : M ≠ c.val + 1 := fun heq ↦ hne (Fin.ext (show c.val = M - 1 by omega))
            rw [opFh_apply, Fin.val_last, ite_eq_right (fun h ↦ absurd h h1),
              ite_eq_right (fun h ↦ absurd h h2)]
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hc : c = Fin.last M
        · subst hc; rw [hE_last t k, mul_zero, mul_zero]
        · have heq : opFhHat M i c = opFh M i c := by
            rw [opFhHat_eq, Matrix.mul_apply, Finset.sum_eq_single c]
            · rw [Matrix.mul_apply, Finset.sum_eq_single i]
              · simp [projP_apply, hi, hc]
              · intro l _ hli; simp [projP_apply, Ne.symm hli]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro l _ hlc; simp [projP_apply, hlc]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp [heq]
    by_cases hi : i = Fin.last M
    · subst hi
      have hlast_g : discreteProfileVec M β (Fin.last M) = 1 := by
        rw [discreteProfileVec_apply, gridNode_last hM, Real.one_rpow, Complex.ofReal_one]
      have hFg : (opFh M *ᵥ discreteProfileVec M β) (Fin.last M) =
          -(((2 * (M : ℝ) - 1) / 4 : ℝ) : ℂ) * discreteProfileVec M β ⟨M - 1, by omega⟩ := by
        rw [opFh_mulVec_last hM]; push_cast; ring
      have hK_lin : (K t *ᵥ fun k ↦ U_ex t (⟨M - 1, by omega⟩, k)) j =
          discreteProfileVec M β ⟨M - 1, by omega⟩ * (K t *ᵥ xVec t) j +
            (K t *ᵥ fun k ↦ E_vec t (⟨M - 1, by omega⟩, k)) j := by
        have hfn : (fun k ↦ U_ex t (⟨M - 1, by omega⟩, k)) =
            discreteProfileVec M β ⟨M - 1, by omega⟩ • xVec t +
              fun k ↦ E_vec t (⟨M - 1, by omega⟩, k) := by ext k; simp [U_ex, U_ideal]
        rw [hfn, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [B_vec, b_sys, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hG_E_eq ⊢
      rw [hG_ideal, hlast_g, one_mul, hFg, hK_lin, Matrix.add_mulVec, Pi.add_apply]
      push_cast at hG_E_eq ⊢
      linear_combination -hG_E_eq
    · have heig : (θ : ℂ) * continuousF (continuousR θ) (gridNode M i) =
          discreteProfileVec M β i := by
        have h := continuousFTheta_r_eq_of_nonneg hθ_pos (by linarith) (gridNode_nonneg M i)
        rw [continuousFTheta_apply, continuousR_apply, ← discreteProfileVec_apply] at h
        exact h
      simp only [B_vec, hi, ↓reduceIte, add_zero] at hG_E_eq ⊢
      rw [hG_ideal, Matrix.add_mulVec, Pi.add_apply]
      linear_combination -hG_E_eq + (K t *ᵥ xVec t) j * heig
  have hUE_u : ∀ s, U_E s ∈ Matrix.unitaryGroup (Fin (M + 1) × n) ℂ := fun s ↦
    dysonSeriesLeft_mem_unitary_of_skew hG_cont hG_skew s
  have hUE_cont : Continuous U_E := TauCeti.continuous_dysonSeriesLeft hG_cont
  have hUEh_deriv : ∀ s,
      HasDerivAt (fun r ↦ (U_E r)ᴴ)
        (-(U_E s)ᴴ * dilatedEvolutionGen (θ • opFh M) (H s) (K s)) s := fun s ↦ by
    have hd := (TauCeti.hasDerivAt_dysonSeriesLeft hG_cont s).star
    convert hd using 1; symm
    change (dilatedEvolutionGen (θ • opFh M) (H s) (K s) * U_E s)ᴴ = _
    have hsk : (dilatedEvolutionGen (θ • opFh M) (H s) (K s))ᴴ =
        -dilatedEvolutionGen (θ • opFh M) (H s) (K s) := skewAdjoint.mem_iff.mp (hG_skew s)
    rw [Matrix.conjTranspose_mul, hsk, Matrix.mul_neg, Matrix.neg_mul]
  have hB_cont : ∀ p, Continuous (fun s ↦ B_vec s p) := fun ⟨i, j⟩ ↦ by
    by_cases hi : i = Fin.last M
    · simp only [B_vec, hi, ↓reduceIte, b_sys, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hE_cont : ∀ p, Continuous (fun s ↦ E_vec s p) := fun p ↦
        continuous_iff_continuousAt.mpr fun s ↦ (hE_deriv s p).continuousAt
      have hUex_cont : ∀ p, Continuous (fun s ↦ U_ex s p) := fun ⟨a, k⟩ ↦
        (continuous_const.mul (hx_cont k)).add (hE_cont (a, k))
      refine Continuous.add ?_ (continuous_const.mul ?_)
      · simp only [Matrix.mulVec, dotProduct]
        exact continuous_finset_sum_aux _ fun k _ ↦
          ((continuous_apply k).comp ((continuous_apply j).comp hK)).mul (hx_cont k)
      · simp only [Matrix.mulVec, dotProduct]
        exact continuous_finset_sum_aux _ fun k _ ↦
          ((continuous_apply k).comp ((continuous_apply j).comp hK)).mul
            (hUex_cont (⟨M - 1, by omega⟩, k))
    · simp only [B_vec, hi, ↓reduceIte]; exact continuous_const
  have hUEB_cont : ∀ p, Continuous (fun s ↦ ((U_E s)ᴴ *ᵥ B_vec s) p) := fun p ↦ by
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum_aux _ fun q _ ↦ ?_
    let ev : Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ X p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (ev.continuous.comp (continuous_star.comp hUE_cont)).mul (hB_cont q)
  have hΔ_int : ∀ p, ((U_E T)ᴴ *ᵥ Δ_vec T) p =
      ∫ s in (0 : ℝ)..T, ((U_E s)ᴴ *ᵥ B_vec s) p := by
    intro p
    have hd : ∀ s, HasDerivAt (fun r ↦ ((U_E r)ᴴ *ᵥ Δ_vec r) p)
        (((U_E s)ᴴ *ᵥ B_vec s) p) s := fun s ↦ by
      have h := hasDerivAt_mulVec_apply (hUEh_deriv s) (hΔ_ode s) p
      convert h using 1
      have hadd : (fun j ↦ (dilatedEvolutionGen (θ • opFh M) (H s) (K s) *ᵥ Δ_vec s) j +
          B_vec s j) = dilatedEvolutionGen (θ • opFh M) (H s) (K s) *ᵥ Δ_vec s + B_vec s := rfl
      rw [hadd, Matrix.mulVec_add, Pi.add_apply, Matrix.neg_mul, Matrix.neg_mulVec, Pi.neg_apply,
        Matrix.mulVec_mulVec]
      ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((hUEB_cont p).intervalIntegrable 0 T)
    have hΔ0 : Δ_vec 0 = 0 := by
      ext ⟨i, j⟩
      simp [Δ_vec, U_ex, U_ideal, hE0, U_d, U_E, TauCeti.dysonSeriesLeft_zero, hx0_eq]
    rw [hΔ0, Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at heq
    exact heq.symm
  set blk_x : ℝ → Matrix n n ℂ := fun s ↦
    Matrix.of fun a b ↦ (U_E T * (U_E s)ᴴ) (x, a) (Fin.last M, b)
  have hblk_cont : Continuous (fun s ↦ WithLp.toLp 2 (blk_x s *ᵥ b_sys s)) := by
    refine continuous_toLp_fun fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct, blk_x, Matrix.of_apply]
    refine continuous_finset_sum_aux _ fun k _ ↦ ?_
    let ev : Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ X (x, j) (Fin.last M, k), map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl }
    have hmul_cont : Continuous (fun s ↦ (U_E T * (U_E s)ᴴ) (x, j) (Fin.last M, k)) :=
      ev.continuous.comp (continuous_const.mul (continuous_star.comp hUE_cont))
    have hb_k : Continuous (fun s ↦ b_sys s k) := by simpa [B_vec] using hB_cont (Fin.last M, k)
    exact hmul_cont.mul hb_k
  have hΔx_eq : WithLp.toLp 2 (fun j : n ↦ Δ_vec T (x, j)) =
      ∫ s in (0 : ℝ)..T, WithLp.toLp 2 (blk_x s *ᵥ b_sys s) := by
    ext j
    rw [WithLp.ofLp_toLp, ofLp_integral_eq (hblk_cont.intervalIntegrable 0 T) j]
    have hcancel : Δ_vec T (x, j) = (U_E T *ᵥ ((U_E T)ᴴ *ᵥ Δ_vec T)) (x, j) := by
      have hUUh : U_E T * (U_E T)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hUE_u T)
      rw [Matrix.mulVec_mulVec, hUUh, Matrix.one_mulVec]
    rw [hcancel, Matrix.mulVec, dotProduct]
    simp_rw [hΔ_int, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral_finset_sum_aux Finset.univ (fun p _ ↦
      ((hUEB_cont p).intervalIntegrable 0 T).const_mul (U_E T (x, j) p))]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, blk_x, Matrix.of_apply]
    calc ∑ p, U_E T (x, j) p * ∑ q, (U_E s)ᴴ p q * B_vec s q
        = ∑ q, (∑ p, U_E T (x, j) p * (U_E s)ᴴ p q) * B_vec s q := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]; exact Finset.sum_comm
      _ = ∑ k : n, (U_E T * (U_E s)ᴴ) (x, j) (Fin.last M, k) * b_sys s k := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last M)]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [B_vec, Matrix.mul_apply]
          · intro c _ hcM; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [B_vec, hcM]
          · intro h; exact absurd (Finset.mem_univ _) h
  have hb_sys_bd : ∀ s ∈ Set.Icc 0 T,
      ‖WithLp.toLp 2 (b_sys s)‖ ≤
        ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ +
          θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) := by
    intro s hs
    have hUex_m1 : ‖WithLp.toLp 2 (fun j ↦ U_ex s (⟨M - 1, by omega⟩, j))‖ ≤
        1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ) := by
      have hsplit : WithLp.toLp 2 (fun j ↦ U_ex s (⟨M - 1, by omega⟩, j)) =
          discreteProfileVec M β ⟨M - 1, by omega⟩ • WithLp.toLp 2 (xVec s) +
            WithLp.toLp 2 (fun j ↦ E_vec s (⟨M - 1, by omega⟩, j)) := by
        ext j; simp [U_ex, U_ideal]
      have hE_slice : ‖WithLp.toLp 2 (fun j ↦ E_vec s (⟨M - 1, by omega⟩, j))‖ ≤
          ‖WithLp.toLp 2 (E_vec s)‖ := by
        have hsq : ‖WithLp.toLp 2 (fun j ↦ E_vec s (⟨M - 1, by omega⟩, j))‖ ^ 2 ≤
            ‖WithLp.toLp 2 (E_vec s)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          exact Finset.single_le_sum (f := fun i : Fin (M + 1) ↦ ∑ j : n, ‖E_vec s (i, j)‖ ^ 2)
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
            (Finset.mem_univ (⟨M - 1, by omega⟩ : Fin (M + 1)))
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun j ↦ E_vec s (⟨M - 1, by omega⟩, j))),
          norm_nonneg (WithLp.toLp 2 (E_vec s))]
      have hg_le : ‖discreteProfileVec M β ⟨M - 1, by omega⟩‖ ≤ 1 := by
        rw [discreteProfileVec_apply, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (gridNode_nonneg M _) _)]
        exact Real.rpow_le_one (gridNode_nonneg M _) (gridNode_le_one hM _) (by linarith)
      calc ‖WithLp.toLp 2 (fun j ↦ U_ex s (⟨M - 1, by omega⟩, j))‖
          ≤ ‖discreteProfileVec M β ⟨M - 1, by omega⟩ • WithLp.toLp 2 (xVec s)‖ +
              ‖WithLp.toLp 2 (fun j ↦ E_vec s (⟨M - 1, by omega⟩, j))‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ 1 * 1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ) := by
            rw [norm_smul]
            exact add_le_add (mul_le_mul hg_le (hx_norm_le s hs) (norm_nonneg _) zero_le_one)
              (le_trans hE_slice (hE_l2_bd s hs))
        _ = 1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ) := by ring
    have hcoeff_nn : 0 ≤ θ * ((2 * (M : ℝ) - 1) / 4) := by
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      exact mul_nonneg hθ_pos.le (by linarith)
    have hcoeff_le : θ * ((2 * (M : ℝ) - 1) / 4) ≤ θ * ((M : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hθ_pos.le
    have hsplit : WithLp.toLp 2 (b_sys s) =
        WithLp.toLp 2 (K s *ᵥ xVec s) +
          (((θ * ((2 * (M : ℝ) - 1) / 4) : ℝ) : ℂ) •
            WithLp.toLp 2 (K s *ᵥ fun j ↦ U_ex s (⟨M - 1, by omega⟩, j))) := by
      ext j; simp [b_sys]
    have hKU_bd : ‖WithLp.toLp 2 (K s *ᵥ fun j ↦ U_ex s (⟨M - 1, by omega⟩, j))‖ ≤
        Kmax * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) := by
      calc ‖WithLp.toLp 2 (K s *ᵥ fun j ↦ U_ex s (⟨M - 1, by omega⟩, j))‖
          ≤ ‖K s‖ * ‖WithLp.toLp 2 (fun j ↦ U_ex s (⟨M - 1, by omega⟩, j))‖ :=
            Matrix.l2_opNorm_mulVec (K s) (WithLp.toLp 2 fun j ↦ U_ex s (⟨M - 1, by omega⟩, j))
        _ ≤ Kmax * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) :=
            mul_le_mul (hK_norm s hs) hUex_m1 (norm_nonneg _) hKmax_nn
    rw [hsplit]
    calc ‖WithLp.toLp 2 (K s *ᵥ xVec s) +
            (((θ * ((2 * (M : ℝ) - 1) / 4) : ℝ) : ℂ) •
              WithLp.toLp 2 (K s *ᵥ fun j ↦ U_ex s (⟨M - 1, by omega⟩, j)))‖
        ≤ ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ +
            ‖(((θ * ((2 * (M : ℝ) - 1) / 4) : ℝ) : ℂ) •
              WithLp.toLp 2 (K s *ᵥ fun j ↦ U_ex s (⟨M - 1, by omega⟩, j)))‖ := norm_add_le _ _
      _ = ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ +
            θ * ((2 * (M : ℝ) - 1) / 4) *
              ‖WithLp.toLp 2 (K s *ᵥ fun j ↦ U_ex s (⟨M - 1, by omega⟩, j))‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nn]
      _ ≤ ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ +
            θ * ((M : ℝ) / 2) * (Kmax * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ))) :=
          add_le_add le_rfl (mul_le_mul hcoeff_le hKU_bd (norm_nonneg _) (by positivity))
      _ = ‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ +
            θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) := by ring
  have hC_nn : 0 ≤ constC θ * J * gridStep M ^ (3 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (constC_pos hθ_pos hθ_le).le hJ_nn)
      (Real.rpow_nonneg (gridStep_pos hM).le _)
  have h2pow_nn : 0 ≤ (2 : ℝ) ^ (-(M : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
  change ‖WithLp.toLp 2 (fun j : n ↦ Δ_vec T (x, j))‖ ≤ _
  rw [hΔx_eq]
  have hint_le : ∫ s in (0 : ℝ)..T,
      (‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ +
        θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ))) ≤
      J + (1 / 2 : ℝ) * (1 / (8 * Real.exp 1)) * (M : ℝ) *
        (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_add (hKx_cont.intervalIntegrable 0 T) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hre : T * (θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ))) =
        (1 / 2 : ℝ) * (θ * Kmax * T) * (M : ℝ) *
          (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) := by ring
    rw [hre]; gcongr
  calc ‖∫ s in (0 : ℝ)..T, WithLp.toLp 2 (blk_x s *ᵥ b_sys s)‖
      ≤ ∫ s in (0 : ℝ)..T, (2 * (2 : ℝ) ^ (-(M : ℝ) / 4)) *
          (‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ +
            θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ))) := by
        refine norm_integral_le_of_nonneg_bound hT (hblk_cont.intervalIntegrable 0 T)
          ((continuous_const.mul (hKx_cont.add continuous_const)).intervalIntegrable 0 T)
          fun s hs ↦ ?_
        have hblk_n := dilatedPropagator_lastBlock_norm_le hM hθ_pos hT hKmax_nn hstep
          hH hK hH_herm hK_herm hK_norm hs (mem_midIndices_iff.mp hx).2
        calc ‖WithLp.toLp 2 (blk_x s *ᵥ b_sys s)‖
            ≤ ‖blk_x s‖ * ‖WithLp.toLp 2 (b_sys s)‖ :=
              Matrix.l2_opNorm_mulVec (blk_x s) (WithLp.toLp 2 (b_sys s))
          _ ≤ (2 * (2 : ℝ) ^ (-(M : ℝ) / 4)) *
                (‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ +
                  θ * ((M : ℝ) / 2) * Kmax *
                    (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ))) :=
              mul_le_mul hblk_n (hb_sys_bd s hs) (norm_nonneg _) (by positivity)
    _ = (2 * (2 : ℝ) ^ (-(M : ℝ) / 4)) *
          ∫ s in (0 : ℝ)..T, (‖WithLp.toLp 2 (K s *ᵥ xVec s)‖ +
            θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ))) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (2 * (2 : ℝ) ^ (-(M : ℝ) / 4)) *
          (J + (1 / 2 : ℝ) * (1 / (8 * Real.exp 1)) * (M : ℝ) *
            (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (2 * J + (M : ℝ) * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) / (8 * Real.exp 1)) *
          (2 : ℝ) ^ (-(M : ℝ) / 4) := by ring

/-- **Theorem 4 (General non-commuting time-dependent case)** (`thm:main`, `main.tex:420-464`):
For **arbitrary** continuous time-dependent Hermitian `H(t)` and negative semidefinite `K(t) ⪯ 0`
(`‖K(t)‖ ≤ K_max`), `0 < θ ≤ 2/7`, `θ K_max T ≤ 1/(8e)`, `x ∈ I_mid`, and unit `|x₀⟩`, the
dissipation integral `J := ∫₀ᵀ ‖K(s) x(s)‖₂ ds` satisfies `J ≤ min(K_max T, √(K_max T / 2))`,
and the dilation error satisfies
`‖U_A(T) |x₀⟩ - (⟨l_h| ⊗ I) U_E(T) (|r_h⟩ ⊗ |x₀⟩)‖₂ ≤`
`4^β (C(θ) J h^{3/2} + (2 J + M (1 + C(θ) J h^{3/2}) / (8e)) 2^{-M/4})`. -/
theorem thm_main_general_noncommuting {M : ℕ} (hM : 0 < M) {n : Type*} [Fintype n] [DecidableEq n]
    {θ T Kmax : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7) (hT : 0 ≤ T) (hKmax_nn : 0 ≤ Kmax)
    (hstep : θ * Kmax * T ≤ 1 / (8 * Real.exp 1))
    {H K : ℝ → Matrix n n ℂ} (hH : Continuous H) (hK : Continuous K)
    (hH_herm : ∀ s, (H s).IsHermitian) (hK_nsd : ∀ s, (-K s).PosSemidef)
    (hK_norm : ∀ s ∈ Set.Icc 0 T, ‖K s‖ ≤ Kmax)
    {x : Fin (M + 1)} (hx : x ∈ midIndices M)
    (x0 : EuclideanSpace ℂ n) (hx0 : ‖x0‖ = 1) :
    let U_A := fun t ↦ TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s + K s) t
    let U_E := fun t ↦
      TauCeti.dysonSeriesLeft (fun s ↦ dilatedEvolutionGen (θ • opFh M) (H s) (K s)) t
    let M_d := ancillaSandwich (braLh M (betaOfTheta θ) x) (ketRh M (betaOfTheta θ)).ofLp (U_E T)
    let J : ℝ := ∫ s in (0 : ℝ)..T, ‖WithLp.toLp 2 (K s *ᵥ (U_A s *ᵥ x0.ofLp))‖
    J ≤ min (Kmax * T) (Real.sqrt (Kmax * T / 2)) ∧
      ‖WithLp.toLp 2 (U_A T *ᵥ x0.ofLp - M_d *ᵥ x0.ofLp)‖ ≤
        (4 : ℝ) ^ betaOfTheta θ *
          (constC θ * J * gridStep M ^ (3 / 2 : ℝ) +
            (2 * J + (M : ℝ) * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) /
              (8 * Real.exp 1)) * (2 : ℝ) ^ (-(M : ℝ) / 4)) := by
  intro U_A U_E M_d J
  set β : ℝ := betaOfTheta θ
  have hβ : 3 ≤ β := three_le_betaOfTheta hθ_pos hθ_le
  have hK_herm : ∀ s, (K s).IsHermitian := fun s ↦ by
    have h1 : (-K s)ᴴ = -K s := (hK_nsd s).isHermitian.eq
    rw [Matrix.conjTranspose_neg, neg_inj] at h1; exact h1
  set xVec : ℝ → n → ℂ := fun t ↦ U_A t *ᵥ x0.ofLp
  obtain ⟨hx_deriv, hx_norm_le, hKx_cont, hJ_le⟩ :=
    general_energy_and_J_bound hT hKmax_nn hH hK hH_herm hK_nsd hK_norm x0 hx0
  refine ⟨hJ_le, ?_⟩
  have hx_cont : ∀ j, Continuous (fun s ↦ xVec s j) := fun j ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t j).continuousAt
  obtain ⟨E_vec, hE0, hE_deriv, hE_l2_bd, hE_last⟩ :=
    general_interior_error_E hM hθ_pos hθ_le hH hK hH_herm hK_herm hx_cont hKx_cont
  have hx0_eq : xVec 0 = x0.ofLp := by simp [xVec, U_A, TauCeti.dysonSeriesLeft_zero]
  set U_d : ℝ → (Fin (M + 1) × n) → ℂ := fun t ↦
    U_E t *ᵥ fun ⟨i, j⟩ ↦ discreteProfileVec M β i * x0.ofLp j
  have hΔx_bd := general_boundary_mismatch_Delta hM hθ_pos hθ_le hT hKmax_nn hstep hH hK hH_herm
    hK_herm hK_norm hx x0 hx0_eq hx_deriv hx_norm_le hKx_cont E_vec hE0 hE_deriv hE_l2_bd hE_last
  have hMd_slice : M_d *ᵥ x0.ofLp =
      ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) • (fun j : n ↦ U_d T (x, j)) := by
    ext j
    simp only [M_d, Matrix.mulVec, dotProduct, ancillaSandwich_apply, Pi.smul_apply, smul_eq_mul,
      U_d, Fintype.sum_prod_type]
    have hsum_a : ∀ k : n,
        ∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
          braLh M β x a * U_E T (a, j) (b, k) * (ketRh M β).ofLp b =
        ∑ b : Fin (M + 1),
          (((normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ)) *
            U_E T (x, j) (b, k) * ((((normConst M β)⁻¹ : ℝ) : ℂ) * discreteProfileVec M β b) := by
      intro k
      rw [Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_; simp [braLh_apply, ketRh_apply]
      · intro a _ hax; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [braLh_apply, hax]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hC_ne : normConst M β ≠ 0 := (normConst_pos hM β).ne'
    have hcancel : (((normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ)) *
        (((normConst M β)⁻¹ : ℝ) : ℂ) = ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hC_ne]
    trans ∑ k : n, (∑ b : Fin (M + 1),
        (((normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ)) *
          U_E T (x, j) (b, k) *
          ((((normConst M β)⁻¹ : ℝ) : ℂ) * discreteProfileVec M β b)) * x0.ofLp k
    · exact Finset.sum_congr rfl fun k _ ↦ congrArg (· * x0.ofLp k) (hsum_a k)
    calc ∑ k : n, (∑ b : Fin (M + 1),
            (((normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ)) *
              U_E T (x, j) (b, k) *
              ((((normConst M β)⁻¹ : ℝ) : ℂ) * discreteProfileVec M β b)) * x0.ofLp k
        = ∑ k : n, ∑ b : Fin (M + 1),
            ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
              (U_E T (x, j) (b, k) * (discreteProfileVec M β b * x0.ofLp k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          calc (((normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ)) *
                U_E T (x, j) (b, k) *
                ((((normConst M β)⁻¹ : ℝ) : ℂ) * discreteProfileVec M β b) * x0.ofLp k
              = ((((normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ)) *
                  (((normConst M β)⁻¹ : ℝ) : ℂ)) *
                (U_E T (x, j) (b, k) * (discreteProfileVec M β b * x0.ofLp k)) := by ring
            _ = _ := by rw [hcancel]
      _ = ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
            ∑ b : Fin (M + 1), ∑ k : n,
              U_E T (x, j) (b, k) * (discreteProfileVec M β b * x0.ofLp k) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
  have hx_pos : (0 : ℝ) < x.val := midIndex_pos hM hx
  have hM_pos : (0 : ℝ) < M := by positivity
  have hpow_cancel : ((M : ℝ) / (x.val : ℝ)) ^ β * gridNode M x ^ β = 1 := by
    rw [gridNode_eq, ← Real.mul_rpow (by positivity) (by positivity)]
    have hmul : (M : ℝ) / (x.val : ℝ) * ((x.val : ℝ) / (M : ℝ)) = 1 := by
      field_simp [hx_pos.ne', hM_pos.ne']
    rw [hmul, Real.one_rpow]
  have hdiff_eq : WithLp.toLp 2 (U_A T *ᵥ x0.ofLp - M_d *ᵥ x0.ofLp) =
      ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) •
        (WithLp.toLp 2 (fun j : n ↦ -E_vec T (x, j)) +
          WithLp.toLp 2 (fun j : n ↦ (discreteProfileVec M β x * xVec T j + E_vec T (x, j)) -
            U_d T (x, j))) := by
    rw [hMd_slice]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, discreteProfileVec_apply]
    have hcast := congrArg Complex.ofReal hpow_cancel
    push_cast at hcast
    have h1 : ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) * ((gridNode M x ^ β : ℝ) : ℂ) = 1 := by
      simpa using hcast
    calc xVec T j - ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) * U_d T (x, j)
        = ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) * ((gridNode M x ^ β : ℝ) : ℂ) * xVec T j -
            ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) * U_d T (x, j) := by rw [h1, one_mul]
      _ = ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
            (-E_vec T (x, j) + (((gridNode M x ^ β : ℝ) : ℂ) * xVec T j + E_vec T (x, j) -
              U_d T (x, j))) := by ring
  have hEx_bd : ‖WithLp.toLp 2 (fun j : n ↦ -E_vec T (x, j))‖ ≤
      constC θ * J * gridStep M ^ (3 / 2 : ℝ) := by
    have hneg : WithLp.toLp 2 (fun j : n ↦ -E_vec T (x, j)) =
        -WithLp.toLp 2 (fun j : n ↦ E_vec T (x, j)) := rfl
    rw [hneg, norm_neg]
    have hslice : ‖WithLp.toLp 2 (fun j : n ↦ E_vec T (x, j))‖ ≤ ‖WithLp.toLp 2 (E_vec T)‖ := by
      have hsq : ‖WithLp.toLp 2 (fun j : n ↦ E_vec T (x, j))‖ ^ 2 ≤
          ‖WithLp.toLp 2 (E_vec T)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun i : Fin (M + 1) ↦ ∑ j : n, ‖E_vec T (i, j)‖ ^ 2)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ x)
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : n ↦ E_vec T (x, j))),
        norm_nonneg (WithLp.toLp 2 (E_vec T))]
    exact le_trans hslice (hE_l2_bd T ⟨hT, le_rfl⟩)
  rw [hdiff_eq, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact mul_le_mul
    (Real.rpow_le_rpow (by positivity) (div_le_four_of_mem_midIndices hM hx) (by linarith))
    (le_trans (norm_add_le _ _) (add_le_add hEx_bd hΔx_bd))
    (norm_nonneg _) (Real.rpow_nonneg (by norm_num) _)

/-- **Theorem 4 (Exact literal `eq:main-bound` for general non-commuting `H(t), K(t) ⪯ 0` when
`K_max T ≤ 2`)**: whenever `K_max T ≤ 2` (in particular for every `1 / (16 e) ≤ θ ≤ 2/7` under
`θ K_max T ≤ 1/(8e)`), `J ≤ √(K_max T / 2) ≤ 1`, recovering `eq:main-bound` verbatim for
arbitrary non-commuting time-dependent Hermitian `H(t)` and `K(t) ⪯ 0`. -/
theorem thm_main_general_noncommuting_literal_of_le_two {M : ℕ} (hM : 0 < M)
    {n : Type*} [Fintype n] [DecidableEq n]
    {θ T Kmax : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7) (hT : 0 ≤ T) (hKmax_nn : 0 ≤ Kmax)
    (hstep : θ * Kmax * T ≤ 1 / (8 * Real.exp 1)) (hKT_le : Kmax * T ≤ 2)
    {H K : ℝ → Matrix n n ℂ} (hH : Continuous H) (hK : Continuous K)
    (hH_herm : ∀ s, (H s).IsHermitian) (hK_nsd : ∀ s, (-K s).PosSemidef)
    (hK_norm : ∀ s ∈ Set.Icc 0 T, ‖K s‖ ≤ Kmax)
    {x : Fin (M + 1)} (hx : x ∈ midIndices M)
    (x0 : EuclideanSpace ℂ n) (hx0 : ‖x0‖ = 1) :
    let U_A := TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s + K s) T
    let U_E := TauCeti.dysonSeriesLeft (fun s ↦ dilatedEvolutionGen (θ • opFh M) (H s) (K s)) T
    let M_d := ancillaSandwich (braLh M (betaOfTheta θ) x) (ketRh M (betaOfTheta θ)).ofLp U_E
    ‖WithLp.toLp 2 (U_A *ᵥ x0.ofLp - M_d *ᵥ x0.ofLp)‖ ≤ globalErrorBound M θ := by
  obtain ⟨hJ, hbd⟩ := thm_main_general_noncommuting hM hθ_pos hθ_le hT hKmax_nn hstep hH hK
    hH_herm hK_nsd hK_norm hx x0 hx0
  have hJ_le1 : ∫ s in (0 : ℝ)..T,
      ‖WithLp.toLp 2 (K s *ᵥ (TauCeti.dysonSeriesLeft (fun r ↦ (-Complex.I) • H r + K r) s *ᵥ
        x0.ofLp))‖ ≤ 1 := by
    have h1 := le_trans hJ (min_le_right _ _)
    have h2 : Real.sqrt (Kmax * T / 2) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    exact le_trans h1 h2
  have hC_nn : 0 ≤ constC θ := (constC_pos hθ_pos hθ_le).le
  have hh_nn : 0 ≤ gridStep M ^ (3 / 2 : ℝ) := Real.rpow_nonneg (gridStep_pos hM).le _
  have h2_nn : 0 ≤ (2 : ℝ) ^ (-(M : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
  have h4_nn : 0 ≤ (4 : ℝ) ^ betaOfTheta θ := Real.rpow_nonneg (by norm_num) _
  refine le_trans hbd ?_
  rw [globalErrorBound_eq]
  gcongr
  · nlinarith
  · nlinarith
  · nlinarith

/-- **Theorem 4 Asymptotic Corollary** (`main.tex:455-463`):
For any fixed `0 < θ ≤ 2/7`, `T ≥ 0`, continuous Hermitian `H(t)` and `K(t) ⪯ 0` with
`θ K_max T ≤ 1/(8e)`, unit `|x₀⟩`, and any choice of mid-indices `x(M) ∈ I_mid(M)` for `M ≥ 1`,
the dilation error is `O(M^{-3/2} + M · 2^{-M/4})` as `M → ∞`. -/
theorem thm_main_asymptotics {n : Type*} [Fintype n] [DecidableEq n]
    {θ T Kmax : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7) (hT : 0 ≤ T) (hKmax_nn : 0 ≤ Kmax)
    (hstep : θ * Kmax * T ≤ 1 / (8 * Real.exp 1))
    {H K : ℝ → Matrix n n ℂ} (hH : Continuous H) (hK : Continuous K)
    (hH_herm : ∀ s, (H s).IsHermitian) (hK_nsd : ∀ s, (-K s).PosSemidef)
    (hK_norm : ∀ s ∈ Set.Icc 0 T, ‖K s‖ ≤ Kmax)
    (x0 : EuclideanSpace ℂ n) (hx0 : ‖x0‖ = 1)
    (xChoice : ∀ M : ℕ, Fin (M + 1)) (hxChoice : ∀ M ≥ 1, xChoice M ∈ midIndices M) :
    Asymptotics.IsBigO Filter.atTop
      (fun M : ℕ ↦
        let U_A := TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s + K s) T
        let U_E := TauCeti.dysonSeriesLeft
          (fun s ↦ dilatedEvolutionGen (θ • opFh M) (H s) (K s)) T
        let M_d := ancillaSandwich (braLh M (betaOfTheta θ) (xChoice M))
          (ketRh M (betaOfTheta θ)).ofLp U_E
        ‖WithLp.toLp 2 (U_A *ᵥ x0.ofLp - M_d *ᵥ x0.ofLp)‖)
      (fun M : ℕ ↦ (M : ℝ) ^ (-(3 / 2 : ℝ)) + (M : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 4)) := by
  set J : ℝ := ∫ s in (0 : ℝ)..T,
    ‖WithLp.toLp 2 (K s *ᵥ (TauCeti.dysonSeriesLeft (fun r ↦ (-Complex.I) • H r + K r) s *ᵥ
      x0.ofLp))‖
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hT fun s _ ↦ norm_nonneg _
  set C0 : ℝ := (4 : ℝ) ^ betaOfTheta θ *
    max (constC θ * J) (2 * J + (1 + constC θ * J) / (8 * Real.exp 1))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C0, Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩⟩
  have hM_pos : 0 < M := by omega
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨_, hbd⟩ := thm_main_general_noncommuting hM_pos hθ_pos hθ_le hT hKmax_nn hstep hH hK
    hH_herm hK_nsd hK_norm (hxChoice M hM) x0 hx0
  have hstep_pow : gridStep M ^ (3 / 2 : ℝ) = (M : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [gridStep_eq, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  have hstep_le1 : gridStep M ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (gridStep_pos hM_pos).le (gridStep_le_one hM_pos) (by norm_num)
  have hC_nn : 0 ≤ constC θ := (constC_pos hθ_pos hθ_le).le
  have h4_nn : 0 ≤ (4 : ℝ) ^ betaOfTheta θ := Real.rpow_nonneg (by norm_num) _
  have h2_nn : 0 ≤ (2 : ℝ) ^ (-(M : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
  have hM_pow_nn : 0 ≤ (M : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hterm2_le :
      2 * J + (M : ℝ) * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) / (8 * Real.exp 1) ≤
      (2 * J + (1 + constC θ * J) / (8 * Real.exp 1)) * (M : ℝ) := by
    have h1 : 2 * J ≤ 2 * J * (M : ℝ) := by nlinarith
    have h2 : (M : ℝ) * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) / (8 * Real.exp 1) ≤
        ((1 + constC θ * J) / (8 * Real.exp 1)) * (M : ℝ) := by
      have he : 0 < 8 * Real.exp 1 := by positivity
      have hnum : 1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ) ≤ 1 + constC θ * J := by
        have hCJ : 0 ≤ constC θ * J := mul_nonneg hC_nn hJ_nn
        nlinarith
      rw [div_mul_eq_mul_div, mul_comm (1 + constC θ * J) (M : ℝ)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity)) he.le
    linarith
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc ‖WithLp.toLp 2 (TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s + K s) T *ᵥ x0.ofLp -
          ancillaSandwich (braLh M (betaOfTheta θ) (xChoice M))
            (ketRh M (betaOfTheta θ)).ofLp
            (TauCeti.dysonSeriesLeft (fun s ↦ dilatedEvolutionGen (θ • opFh M) (H s) (K s)) T) *ᵥ
            x0.ofLp)‖
      ≤ (4 : ℝ) ^ betaOfTheta θ *
          (constC θ * J * gridStep M ^ (3 / 2 : ℝ) +
            (2 * J + (M : ℝ) * (1 + constC θ * J * gridStep M ^ (3 / 2 : ℝ)) /
              (8 * Real.exp 1)) * (2 : ℝ) ^ (-(M : ℝ) / 4)) := hbd
    _ ≤ (4 : ℝ) ^ betaOfTheta θ *
          (constC θ * J * (M : ℝ) ^ (-(3 / 2 : ℝ)) +
            ((2 * J + (1 + constC θ * J) / (8 * Real.exp 1)) * (M : ℝ)) *
              (2 : ℝ) ^ (-(M : ℝ) / 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ h4_nn
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right hterm2_le h2_nn)
        rw [hstep_pow]
    _ ≤ C0 * ((M : ℝ) ^ (-(3 / 2 : ℝ)) + (M : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 4)) := by
        set D := max (constC θ * J) (2 * J + (1 + constC θ * J) / (8 * Real.exp 1))
        have ha : constC θ * J * (M : ℝ) ^ (-(3 / 2 : ℝ)) ≤ D * (M : ℝ) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hM_pow_nn
        have hb : (2 * J + (1 + constC θ * J) / (8 * Real.exp 1)) *
            ((M : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 4)) ≤ D * ((M : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        have hstep1 : constC θ * J * (M : ℝ) ^ (-(3 / 2 : ℝ)) +
            ((2 * J + (1 + constC θ * J) / (8 * Real.exp 1)) * (M : ℝ)) *
              (2 : ℝ) ^ (-(M : ℝ) / 4) ≤
            D * ((M : ℝ) ^ (-(3 / 2 : ℝ)) + (M : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 4)) := by linarith
        calc (4 : ℝ) ^ betaOfTheta θ * _
            ≤ (4 : ℝ) ^ betaOfTheta θ *
                (D * ((M : ℝ) ^ (-(3 / 2 : ℝ)) + (M : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 4))) :=
              mul_le_mul_of_nonneg_left hstep1 h4_nn
          _ = C0 * ((M : ℝ) ^ (-(3 / 2 : ℝ)) + (M : ℝ) * (2 : ℝ) ^ (-(M : ℝ) / 4)) := by
              unfold C0; ring

/-- Non-degenerate `2 × 2` witness instantiating Theorem 4 (`thm_main_general_noncommuting` and
`thm_main_general_noncommuting_literal_of_le_two`) with non-commuting Hermitian `H` (`σ_x`) and
negative semidefinite `K = diag(0, -1)` (`H K ≠ K H`), `M = 4`, `x = 2 ∈ I_mid`, `θ = 2/7`,
`T = 1 / 10`. -/
theorem exists_thm_main_witness :
    ∃ (H K : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x0 : EuclideanSpace ℂ (Fin 2)) (x : Fin 5),
      H 0 * K 0 ≠ K 0 * H 0 ∧
      Continuous H ∧ Continuous K ∧
      (∀ s, (H s).IsHermitian) ∧ (∀ s, (-K s).PosSemidef) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) (1 / 10), ‖K s‖ ≤ 1) ∧
      (2 / 7 : ℝ) * 1 * (1 / 10) ≤ 1 / (8 * Real.exp 1) ∧
      x ∈ midIndices 4 ∧ ‖x0‖ = 1 ∧
      ‖WithLp.toLp 2
          (TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s + K s) (1 / 10) *ᵥ x0.ofLp -
            ancillaSandwich (braLh 4 (betaOfTheta (2 / 7)) x)
              (ketRh 4 (betaOfTheta (2 / 7))).ofLp
              (TauCeti.dysonSeriesLeft
                (fun s ↦ dilatedEvolutionGen ((2 / 7 : ℝ) • opFh 4) (H s) (K s)) (1 / 10)) *ᵥ
              x0.ofLp)‖ ≤
        globalErrorBound 4 (2 / 7) := by
  let H0 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let K0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, (-1 : ℂ)]
  let x0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hnc : H0 * K0 ≠ K0 * H0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [H0, K0, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hH_herm : H0.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H0, Matrix.conjTranspose_apply]
  have hK_nsd : (-K0).PosSemidef := by
    have hdiag : -K0 = Matrix.diagonal ![0, (1 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [K0]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
  have hK_norm : ‖K0‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp
  have hstep : (2 / 7 : ℝ) * 1 * (1 / 10) ≤ 1 / (8 * Real.exp 1) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Real.exp 1)]; linarith
  have hx_mem : (⟨2, by omega⟩ : Fin 5) ∈ midIndices 4 := by rw [mem_midIndices_iff]; norm_num
  have hx0_norm : ‖x0‖ = 1 := by
    have hsq : ‖x0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x0]
    nlinarith [norm_nonneg x0]
  refine ⟨fun _ ↦ H0, fun _ ↦ K0, x0, ⟨2, by omega⟩, hnc, continuous_const, continuous_const,
    fun _ ↦ hH_herm, fun _ ↦ hK_nsd, fun _ _ ↦ hK_norm, hstep, hx_mem, hx0_norm, ?_⟩
  exact thm_main_general_noncommuting_literal_of_le_two (M := 4) (by omega)
    (θ := 2 / 7) (T := 1 / 10) (Kmax := 1) (by norm_num) le_rfl (by norm_num) zero_le_one
    hstep (by norm_num) continuous_const continuous_const (fun _ ↦ hH_herm) (fun _ ↦ hK_nsd)
    (fun _ _ ↦ hK_norm) hx_mem x0 hx0_norm

end GeneralNoncommuting

end Papers.arxiv_2509_16777
