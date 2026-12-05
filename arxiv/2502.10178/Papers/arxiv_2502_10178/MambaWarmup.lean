module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10178.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Warmup Confusable Sequences and Order-1 Transition Balance

Formalizes the `sec:warmup` confusable-sequence impossibility for `w = 1` `MambaZero` models
(`appendix.tex:81-116`, `theory.tex:57-59`), exact add-`1` Laplacian smoothing evaluations on the
two length-`6` confusable sequences, a counterexample showing why `θ.aParam = 0` (`a_t = 1`) is
required, and the order-`1` binary transition-balance identity (`theory.tex:78`).

## Main declarations

- Confusable sequences for `w = 1`: `mambaZero_w1_confusable_eq`,
  `exists_mambaZero_w1_confusable_ne_of_aParam_pos`, `laplacianProb_confusableSeq0_eq`,
  `laplacianProb_confusableSeq1_eq`, `mambaZero_w1_confusable_prob_ne_laplacian`.
- Order-`1` transition counts and balance: `transitionCount_one_eq_sum_fin`,
  `transitionCount_one_eq_sum`, `transitionCount_one_balance`,
  `transitionCount_one_balance_real`, `sum_range_bool_pair_smul`.

## Source correspondence

From `arXiv:2502.10178`:
- `theory.tex`: `w = 1` confusable-sequence intuition and the order-`1`
  binary transition-balance identity `n₁₀ - n₀₁ ∈ {-1, 0, 1}`.
- `appendix.tex`: `a_t = 1` setup, `w = 1` confusable sequences
  `(0, 1, 0, 1, 0, 1)` and `(0, 0, 0, 1, 1, 1)`, and their `1/4` vs `3/4` add-`1` probabilities.

## Formalization notes

None in this module; see `Papers/arxiv_2502_10178/README.md` (`## Formalization Notes`) for
notes on `theory.tex` and `appendix.tex`.
-/

public section

namespace Papers.arxiv_2502_10178

/-! ### `sec:warmup`: Confusable sequences for `w = 1` -/

private lemma causalConv_w1 {m : ℕ} (K : Fin m → Fin 1 → ℝ) (u : ℕ → Fin m → ℝ)
    (s : ℕ) (i : Fin m) :
    causalConv K u s i = K i 0 * u s i := by
  rw [causalConv_def, Fin.sum_univ_one]
  simp

private lemma mambaTokenEmb_eq_of_eq {d : ℕ} (emb0 emb1 : Fin d → ℝ)
    {x x' : ℕ → Bool} {s s' : ℕ} (h : x s = x' s') :
    mambaTokenEmb emb0 emb1 x s = mambaTokenEmb emb0 emb1 x' s' := by
  cases hx : x s <;> cases hx' : x' s'
  · rw [mambaTokenEmb_false _ _ hx, mambaTokenEmb_false _ _ hx']
  · simp [hx, hx'] at h
  · simp [hx, hx'] at h
  · rw [mambaTokenEmb_true _ _ hx, mambaTokenEmb_true _ _ hx']

private lemma mambaZeroDecay_eq_one_of_aParam_zero {d e N w : ℕ}
    (θ : MambaZeroParams d e N w) (ha : θ.aParam = 0) (x : ℕ → Bool) (s : ℕ) :
    mambaZeroDecay θ x s = 1 := by
  rw [mambaZeroDecay_def, ha]
  simp

private lemma mambaZeroXTilde_w1_eq {d e N : ℕ} (θ : MambaZeroParams d e N 1)
    {x x' : ℕ → Bool} {s s' : ℕ} (h : x s = x' s') :
    mambaZeroXTilde θ x s = mambaZeroXTilde θ x' s' := by
  ext i
  have hemb := mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 h
  rw [mambaZeroXTilde_def, mambaZeroXTilde_def]
  dsimp only
  rw [mambaZeroDelta_def, mambaZeroDelta_def, causalConv_w1, causalConv_w1, hemb]

private lemma mambaZeroB_w1_eq {d e N : ℕ} (θ : MambaZeroParams d e N 1)
    {x x' : ℕ → Bool} {s s' : ℕ} (h : x s = x' s') :
    mambaZeroB θ x s = mambaZeroB θ x' s' := by
  ext i
  have hemb := mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 h
  rw [mambaZeroB_def, mambaZeroB_def, causalConv_w1, causalConv_w1, hemb]

private lemma mambaZeroC_w1_eq {d e N : ℕ} (θ : MambaZeroParams d e N 1)
    {x x' : ℕ → Bool} {s s' : ℕ} (h : x s = x' s') :
    mambaZeroC θ x s = mambaZeroC θ x' s' := by
  ext i
  have hemb := mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 h
  rw [mambaZeroC_def, mambaZeroC_def, causalConv_w1, causalConv_w1, hemb]

private noncomputable def stepRankOneW1 {d e N : ℕ} (θ : MambaZeroParams d e N 1) (b : Bool) :
    Matrix (Fin (e * d)) (Fin N) ℝ :=
  Matrix.vecMulVec (mambaZeroXTilde θ (fun _ ↦ b) 0) (mambaZeroB θ (fun _ ↦ b) 0)

private lemma mambaZeroState_w1_eq_sum {d e N : ℕ} (θ : MambaZeroParams d e N 1)
    (ha : θ.aParam = 0) (x : ℕ → Bool) (t : ℕ) :
    mambaZeroState θ x t = ∑ s ∈ Finset.range t, stepRankOneW1 θ (x s) := by
  induction t with
  | zero => simp [mambaZeroState_zero]
  | succ s ih =>
    have hstep :
        Matrix.vecMulVec (mambaZeroXTilde θ x s) (mambaZeroB θ x s) =
          stepRankOneW1 θ (x s) := by
      rw [stepRankOneW1, mambaZeroXTilde_w1_eq θ (x' := fun _ ↦ x s) (s' := 0) rfl,
        mambaZeroB_w1_eq θ (x' := fun _ ↦ x s) (s' := 0) rfl]
    rw [mambaZeroState_succ, mambaZeroDecay_eq_one_of_aParam_zero θ ha, one_smul, ih,
      Finset.sum_range_succ, hstep]

/-- For `w = 1` and `θ.aParam = 0` (`a_t = 1`), any extensions of the two `sec:warmup`
confusable sequences `confusableSeq0 = (0, 1, 0, 1, 0, 1)` and
`confusableSeq1 = (0, 0, 0, 1, 1, 1)` produce identical hidden states, logits, and predicted
probabilities at `t = 6` (`appendix.tex:97`). -/
theorem mambaZero_w1_confusable_eq {d e N : ℕ} (θ : MambaZeroParams d e N 1)
    (ha : θ.aParam = 0) {x0 x1 : ℕ → Bool}
    (hx0 : ∀ i : Fin 6, x0 i.1 = confusableSeq0 i)
    (hx1 : ∀ i : Fin 6, x1 i.1 = confusableSeq1 i) :
    mambaZeroState θ x0 6 = mambaZeroState θ x1 6 ∧
    mambaZeroLogit θ x0 6 = mambaZeroLogit θ x1 6 ∧
    mambaZeroProb θ x0 6 = mambaZeroProb θ x1 6 := by
  have h00 : x0 0 = false := by simpa using hx0 0
  have h01 : x0 1 = true := by simpa using hx0 1
  have h02 : x0 2 = false := by simpa using hx0 2
  have h03 : x0 3 = true := by simpa using hx0 3
  have h04 : x0 4 = false := by simpa using hx0 4
  have h05 : x0 5 = true := by simpa using hx0 5
  have h10 : x1 0 = false := by simpa using hx1 0
  have h11 : x1 1 = false := by simpa using hx1 1
  have h12 : x1 2 = false := by simpa using hx1 2
  have h13 : x1 3 = true := by simpa using hx1 3
  have h14 : x1 4 = true := by simpa using hx1 4
  have h15 : x1 5 = true := by simpa using hx1 5
  have hstate : mambaZeroState θ x0 6 = mambaZeroState θ x1 6 := by
    rw [mambaZeroState_w1_eq_sum θ ha, mambaZeroState_w1_eq_sum θ ha]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [h00, h01, h02, h03, h04, h05, h10, h11, h12, h13, h14, h15]
    abel
  have hx5 : x0 5 = x1 5 := by rw [h05, h15]
  have hlogit : mambaZeroLogit θ x0 6 = mambaZeroLogit θ x1 6 := by
    rw [mambaZeroLogit_succ, mambaZeroLogit_succ, mambaZeroOutput_succ, mambaZeroOutput_succ,
      hstate, mambaZeroC_w1_eq θ hx5, mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 hx5]
  have hprob : mambaZeroProb θ x0 6 = mambaZeroProb θ x1 6 := by
    funext b
    rw [mambaZeroProb_def, mambaZeroProb_def, hlogit]
  exact ⟨hstate, hlogit, hprob⟩

/-- Without `θ.aParam = 0`, even a `w = 1` `MambaZero` model can distinguish `confusableSeq0`
from `confusableSeq1` at `t = 6`, illustrating why `a_t = 1` (`appendix.tex:84`) is needed for the
confusable-sequence argument in `appendix.tex:97`. -/
theorem exists_mambaZero_w1_confusable_ne_of_aParam_pos :
    ∃ θ : MambaZeroParams 2 1 1 1, 0 < θ.aParam ∧
      ∀ {x0 x1 : ℕ → Bool},
        (∀ i : Fin 6, x0 i.1 = confusableSeq0 i) →
        (∀ i : Fin 6, x1 i.1 = confusableSeq1 i) →
        mambaZeroState θ x0 6 ≠ mambaZeroState θ x1 6 ∧
        mambaZeroLogit θ x0 6 ≠ mambaZeroLogit θ x1 6 ∧
        mambaZeroProb θ x0 6 ≠ mambaZeroProb θ x1 6 := by
  let θ : MambaZeroParams 2 1 1 1 :=
    { emb0 := ![0, 0]
      emb1 := ![0, 1]
      wO := 1
      aParam := 1
      wDelta := 0
      delta := Real.log (Real.exp 1 - 1)
      wX := !![0, 1; 0, 0]
      wB := !![0, 1]
      wC := !![0, 1]
      convX := fun _ _ ↦ 1
      convB := fun _ _ ↦ 1
      convC := fun _ _ ↦ 1
      wL := 1 }
  refine ⟨θ, one_pos, fun {x0 x1} hx0 hx1 ↦ ?_⟩
  have hdel : ∀ x s, mambaZeroDelta θ x s = 1 := by
    intro x s
    rw [mambaZeroDelta_def]
    have hdot : dotProduct θ.wDelta (mambaTokenEmb θ.emb0 θ.emb1 x s) = 0 := by
      simp [θ, dotProduct]
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    rw [hdot, zero_add, Real.exp_log (sub_pos.mpr hexp), add_sub_cancel, Real.log_exp]
  have hdec : ∀ x s, mambaZeroDecay θ x s = Real.exp (-1) := by
    intro x s
    rw [mambaZeroDecay_def, hdel]
    simp [θ]
  have hstepF : ∀ {x s}, x s = false →
      Matrix.vecMulVec (mambaZeroXTilde θ x s) (mambaZeroB θ x s) = 0 := by
    intro x s hx
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMulVec, mambaZeroXTilde_def, mambaZeroB_def, causalConv_w1,
        mambaTokenEmb_false _ _ hx, θ]
  have hstepT : ∀ {x s}, x s = true →
      Matrix.vecMulVec (mambaZeroXTilde θ x s) (mambaZeroB θ x s) = !![1; 0] := by
    intro x s hx
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMulVec, mambaZeroXTilde_def, mambaZeroB_def, causalConv_w1, hdel,
        mambaTokenEmb_true _ _ hx, θ]
  set r : ℝ := Real.exp (-1)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h00 : x0 0 = false := by simpa using hx0 0
  have h01 : x0 1 = true := by simpa using hx0 1
  have h02 : x0 2 = false := by simpa using hx0 2
  have h03 : x0 3 = true := by simpa using hx0 3
  have h04 : x0 4 = false := by simpa using hx0 4
  have h05 : x0 5 = true := by simpa using hx0 5
  have h10 : x1 0 = false := by simpa using hx1 0
  have h11 : x1 1 = false := by simpa using hx1 1
  have h12 : x1 2 = false := by simpa using hx1 2
  have h13 : x1 3 = true := by simpa using hx1 3
  have h14 : x1 4 = true := by simpa using hx1 4
  have h15 : x1 5 = true := by simpa using hx1 5
  have hst0 : mambaZeroState θ x0 6 = !![r ^ 4 + r ^ 2 + 1; 0] := by
    simp only [mambaZeroState_succ, mambaZeroState_zero, hdec, smul_zero, zero_add,
      hstepF h00, hstepT h01, hstepF h02, hstepT h03, hstepF h04, hstepT h05]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  have hst1 : mambaZeroState θ x1 6 = !![r ^ 2 + r + 1; 0] := by
    simp only [mambaZeroState_succ, mambaZeroState_zero, hdec, smul_zero, zero_add,
      hstepF h10, hstepF h11, hstepF h12, hstepT h13, hstepT h14, hstepT h15]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  have hlt : r ^ 4 + r ^ 2 + 1 < r ^ 2 + r + 1 := by
    have hr3 : r ^ 3 < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 (by norm_num)
    have h4 : r ^ 4 < r := by
      calc r ^ 4 = r * r ^ 3 := by ring
        _ < r * 1 := mul_lt_mul_of_pos_left hr3 hr0
        _ = r := mul_one r
    linarith
  have hst_ne : mambaZeroState θ x0 6 ≠ mambaZeroState θ x1 6 := by
    intro h
    have h00' := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) h
    rw [hst0, hst1] at h00'
    simp at h00'
    linarith
  have hC : ∀ {x s}, x s = true → mambaZeroC θ x s = ![1] := by
    intro x s hx
    ext i
    fin_cases i
    simp [mambaZeroC_def, causalConv_w1, mambaTokenEmb_true _ _ hx, θ]
  have hl0 : mambaZeroLogit θ x0 6 = ![r ^ 4 + r ^ 2 + 1, 1] := by
    rw [mambaZeroLogit_succ, mambaZeroOutput_succ, hst0, hC h05, mambaTokenEmb_true _ _ h05]
    dsimp only [θ]
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp
  have hl1 : mambaZeroLogit θ x1 6 = ![r ^ 2 + r + 1, 1] := by
    rw [mambaZeroLogit_succ, mambaZeroOutput_succ, hst1, hC h15, mambaTokenEmb_true _ _ h15]
    dsimp only [θ]
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp
  have hl_ne : mambaZeroLogit θ x0 6 ≠ mambaZeroLogit θ x1 6 := by
    intro h
    have h0 := congrFun h 0
    rw [hl0, hl1] at h0
    simp at h0
    linarith
  have hp_ne : mambaZeroProb θ x0 6 ≠ mambaZeroProb θ x1 6 := by
    intro h
    have hf := congrFun h false
    rw [mambaZeroProb_def, mambaZeroProb_def, hl0, hl1] at hf
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hf
    set a := r ^ 4 + r ^ 2 + 1
    set b := r ^ 2 + r + 1
    have ha0 : 0 < a := by positivity
    have hb0 : 0 < b := by positivity
    rw [abs_of_pos ha0, abs_of_pos hb0, abs_one] at hf
    have hmul : a * (b + 1) = b * (a + 1) := by
      have ha1 : a + 1 ≠ 0 := by positivity
      have hb1 : b + 1 ≠ 0 := by positivity
      exact (div_eq_div_iff ha1 hb1).mp hf
    linarith
  exact ⟨hst_ne, hl_ne, hp_ne⟩

/-! ### Order-`1` transition count formulas and balance identity -/

/-- For `k = 1`, `transitionCount 1 (s + 1) y (fun _ ↦ u) b` counts adjacent pairs
`(y τ, y (τ + 1)) = (u, b)` over `τ : Fin s`. -/
lemma transitionCount_one_eq_sum_fin (s : ℕ) (y : Fin (s + 1) → Bool) (u b : Bool) :
    transitionCount 1 (s + 1) y (fun _ ↦ u) b =
      ∑ τ : Fin s, if y ⟨τ.1, by omega⟩ = u ∧ y ⟨τ.1 + 1, by omega⟩ = b then 1 else 0 := by
  classical
  rw [transitionCount_def]
  let S := Finset.univ.filter fun i : Fin (s + 1) ↦
    ∃ h : 1 ≤ i.1, contextAt 1 (s + 1) y i.1 h i.2 = (fun _ ↦ u) ∧ y i = b
  let T := Finset.univ.filter fun τ : Fin s ↦
    y ⟨τ.1, by omega⟩ = u ∧ y ⟨τ.1 + 1, by omega⟩ = b
  change S.card = _
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1 - 1, by
      dsimp only [S] at hi
      rw [Finset.mem_filter] at hi
      rcases hi.2 with ⟨h1, _⟩
      omega⟩) ?_ ?_ ?_
    · intro i hi
      dsimp only [S] at hi
      rw [Finset.mem_filter] at hi
      rcases hi.2 with ⟨h1, hc, hb⟩
      dsimp only [T]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hcu := congrFun hc 0
        rw [contextAt_apply] at hcu
        exact (congrArg y (Fin.ext (by simp))).trans hcu
      · exact (congrArg y (Fin.ext (by simp; omega))).trans hb
    · intro i₁ hi₁ i₂ hi₂ h
      dsimp only [S] at hi₁ hi₂
      rw [Finset.mem_filter] at hi₁ hi₂
      rcases hi₁.2 with ⟨h1, _⟩
      rcases hi₂.2 with ⟨h2, _⟩
      have hval := congrArg Fin.val h
      simp only at hval
      exact Fin.ext (by omega)
    · intro τ hτ
      have hlt : τ.1 + 1 < s + 1 := Nat.succ_lt_succ τ.2
      dsimp only [T] at hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨⟨τ.1 + 1, hlt⟩, ?_, Fin.ext (by simp)⟩
      dsimp only [S]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Nat.le_add_left 1 τ.1, ?_, hτ.2.2⟩
      ext j
      fin_cases j
      rw [contextAt_apply]
      exact (congrArg y (Fin.ext (by simp))).trans hτ.2.1
  rw [hcard]
  simp only [T, Finset.card_filter]

/-- Exact add-`1` Laplacian probability for `confusableSeq0 = (0, 1, 0, 1, 0, 1)` (`1/4`). -/
theorem laplacianProb_confusableSeq0_eq :
    laplacianProb 1 6 (by omega) 1 confusableSeq0 true = 1 / 4 := by
  have hlast : lastContext 1 6 (by omega) confusableSeq0 = fun _ ↦ true := by
    ext j
    fin_cases j
    rw [lastContext_apply]
    simp [confusableSeq0_apply]
  rw [laplacianProb_def, contextCount_def, hlast,
    transitionCount_one_eq_sum_fin 5 confusableSeq0 true true,
    transitionCount_one_eq_sum_fin 5 confusableSeq0 true false]
  simp only [confusableSeq0_apply, Fin.sum_univ_five]
  norm_num

/-- Exact add-`1` Laplacian probability for `confusableSeq1 = (0, 0, 0, 1, 1, 1)` (`3/4`). -/
theorem laplacianProb_confusableSeq1_eq :
    laplacianProb 1 6 (by omega) 1 confusableSeq1 true = 3 / 4 := by
  have hlast : lastContext 1 6 (by omega) confusableSeq1 = fun _ ↦ true := by
    ext j
    fin_cases j
    rw [lastContext_apply]
    simp [confusableSeq1_apply]
  rw [laplacianProb_def, contextCount_def, hlast,
    transitionCount_one_eq_sum_fin 5 confusableSeq1 true true,
    transitionCount_one_eq_sum_fin 5 confusableSeq1 true false]
  simp only [confusableSeq1_apply, Fin.sum_univ_five]
  norm_num

/-- Any `w = 1` `MambaZero` model with `θ.aParam = 0` must fail to match the exact add-`1`
Laplacian estimator on at least one of the two confusable sequences (`appendix.tex:97`). -/
theorem mambaZero_w1_confusable_prob_ne_laplacian {d e N : ℕ}
    (θ : MambaZeroParams d e N 1) (ha : θ.aParam = 0) {x0 x1 : ℕ → Bool}
    (hx0 : ∀ i : Fin 6, x0 i.1 = confusableSeq0 i)
    (hx1 : ∀ i : Fin 6, x1 i.1 = confusableSeq1 i) :
    mambaZeroProb θ x0 6 true ≠ laplacianProb 1 6 (by omega) 1 confusableSeq0 true ∨
      mambaZeroProb θ x1 6 true ≠ laplacianProb 1 6 (by omega) 1 confusableSeq1 true := by
  by_contra h
  push Not at h
  have hprob := (mambaZero_w1_confusable_eq θ ha hx0 hx1).2.2
  have heq : mambaZeroProb θ x0 6 true = mambaZeroProb θ x1 6 true := congrFun hprob true
  rw [h.1, h.2, laplacianProb_confusableSeq0_eq, laplacianProb_confusableSeq1_eq] at heq
  norm_num at heq

/-- Range-sum form of `transitionCount 1 (s + 1)` on an infinite sequence `x : ℕ → Bool`. -/
lemma transitionCount_one_eq_sum (x : ℕ → Bool) (s : ℕ) (u b : Bool) :
    transitionCount 1 (s + 1) (fun i : Fin (s + 1) ↦ x i.1) (fun _ ↦ u) b =
      ∑ τ ∈ Finset.range s, if x τ = u ∧ x (τ + 1) = b then 1 else 0 := by
  rw [transitionCount_one_eq_sum_fin, ← Fin.sum_univ_eq_sum_range]

/-- Order-`1` binary transition-balance lemma (`theory.tex:78`):
`n₁₀ - n₀₁ = (if x 0 then 1 else 0) - (if x (t - 1) then 1 else 0)` for all `t ≥ 1`. -/
theorem transitionCount_one_balance (x : ℕ → Bool) (t : ℕ) (ht : 1 ≤ t) :
    (transitionCount 1 t (fun i : Fin t ↦ x i.1) (fun _ ↦ true) false : ℤ) -
        (transitionCount 1 t (fun i : Fin t ↦ x i.1) (fun _ ↦ false) true : ℤ) =
      (if x 0 then (1 : ℤ) else 0) - (if x (t - 1) then (1 : ℤ) else 0) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  simp only [Nat.add_sub_cancel, transitionCount_one_eq_sum]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast at ih ⊢
    cases hxs : x s <;> cases x (s + 1) <;> (simp only [hxs] at ih; norm_num at ih ⊢; linarith)

/-- Real-valued form of `transitionCount_one_balance`. -/
theorem transitionCount_one_balance_real (x : ℕ → Bool) (t : ℕ) (ht : 1 ≤ t) :
    (transitionCount 1 t (fun i : Fin t ↦ x i.1) (fun _ ↦ true) false : ℝ) -
        (transitionCount 1 t (fun i : Fin t ↦ x i.1) (fun _ ↦ false) true : ℝ) =
      (if x 0 then (1 : ℝ) else 0) - (if x (t - 1) then (1 : ℝ) else 0) := by
  have h := congrArg (Int.cast (R := ℝ)) (transitionCount_one_balance x t ht)
  push_cast at h
  cases hx0 : x 0 <;> cases hxt : x (t - 1) <;> simp_all

/-- Decomposes any sum of adjacent-pair terms `f (x τ) (x (τ + 1))` over `Finset.range s` into
the four order-`1` transition counts `n₀₀, n₀₁, n₁₀, n₁₁`. -/
lemma sum_range_bool_pair_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (x : ℕ → Bool) (s : ℕ) (f : Bool → Bool → M) :
    ∑ τ ∈ Finset.range s, f (x τ) (x (τ + 1)) =
      (transitionCount 1 (s + 1) (fun i : Fin (s + 1) ↦ x i.1) (fun _ ↦ false) false : ℝ) •
        f false false +
      (transitionCount 1 (s + 1) (fun i : Fin (s + 1) ↦ x i.1) (fun _ ↦ false) true : ℝ) •
        f false true +
      (transitionCount 1 (s + 1) (fun i : Fin (s + 1) ↦ x i.1) (fun _ ↦ true) false : ℝ) •
        f true false +
      (transitionCount 1 (s + 1) (fun i : Fin (s + 1) ↦ x i.1) (fun _ ↦ true) true : ℝ) •
        f true true := by
  simp only [transitionCount_one_eq_sum]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    cases hx0 : x s <;> cases hx1 : x (s + 1) <;> simp [add_smul] <;> abel

end Papers.arxiv_2502_10178
