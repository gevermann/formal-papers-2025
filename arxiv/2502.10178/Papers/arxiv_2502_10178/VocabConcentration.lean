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

public import Papers.arxiv_2502_10178.VocabMarkovDefs
public import Mathlib.Probability.Distributions.Beta

/-!
# Uniform Finite-Horizon Concentration for Order-`k` `Fin S` Markov Chains

Formalizes `vocabUniformCtxPMF`, `VocabFiniteStateRecurrentHighProbConvergence`, and the uniform
Chebyshev second-moment concentration lemma `vocabLaplacianProb_bad_measure_le` for order-`k`
Markov chains over `Fin S` (`0 < S`) and add-`β` Laplacian smoothing (`β > 0`).
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Uniform context prior and high-probability tracking definition -/

/-- Uniform initial distribution on length-`k` contexts over `Fin S` (`0 < S`). -/
noncomputable def vocabUniformCtxPMF (S k : ℕ) (hS : 0 < S) : PMF (Fin k → Fin S) :=
  have : Nonempty (Fin k → Fin S) := ⟨fun _ ↦ ⟨0, hS⟩⟩
  PMF.uniformFintype (Fin k → Fin S)

lemma vocabUniformCtxPMF_def (S k : ℕ) (hS : 0 < S) :
    vocabUniformCtxPMF S k hS = (have : Nonempty (Fin k → Fin S) := ⟨fun _ ↦ ⟨0, hS⟩⟩
      PMF.uniformFintype (Fin k → Fin S)) := by rfl

@[simp]
lemma vocabUniformCtxPMF_apply (S k : ℕ) (hS : 0 < S) (u : Fin k → Fin S) :
    vocabUniformCtxPMF S k hS u = (Fintype.card (Fin k → Fin S) : ENNReal)⁻¹ := by
  have : Nonempty (Fin k → Fin S) := ⟨fun _ ↦ ⟨0, hS⟩⟩
  rw [vocabUniformCtxPMF_def, PMF.uniformFintype_apply]

/-- Repaired high-probability convergence hypothesis for finite-state (possibly time-varying)
recurrent predictors `(h, g, s₀)` over `Fin S` under `vocabDirichletKernelPriorK S k β` and
`vocabOrderKSeqPMF`. -/
def VocabFiniteStateRecurrentHighProbConvergence {State : Type*} (S k : ℕ) (β ε : ℝ)
    (hS : 0 < S) (h : ℕ → State → Fin S → State) (g : ℕ → State → Fin S → ℝ)
    (s₀ : State) : Prop :=
  ∀ δ > 0, ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t + k,
    (∫⁻ P, (vocabOrderKSeqPMF S k hS (vocabUniformCtxPMF S k hS) P (t + k)).toMeasure
      {x | ∃ j : Fin S, ε < |g (t + k) (runVocabRecurrent h s₀ (t + k) x) j -
        vocabLaplacianProb S k (t + k) ht β x j|} ∂vocabDirichletKernelPriorK S k β) ≤
      ENNReal.ofReal δ

lemma vocabFiniteStateRecurrentHighProbConvergence_def {State : Type*} (S k : ℕ) (β ε : ℝ)
    (hS : 0 < S) (h : ℕ → State → Fin S → State) (g : ℕ → State → Fin S → ℝ) (s₀ : State) :
    VocabFiniteStateRecurrentHighProbConvergence S k β ε hS h g s₀ =
      ∀ δ > 0, ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t + k,
        (∫⁻ P, (vocabOrderKSeqPMF S k hS (vocabUniformCtxPMF S k hS) P (t + k)).toMeasure
          {x | ∃ j : Fin S, ε < |g (t + k) (runVocabRecurrent h s₀ (t + k) x) j -
            vocabLaplacianProb S k (t + k) ht β x j|} ∂vocabDirichletKernelPriorK S k β) ≤
          ENNReal.ofReal δ := by rfl

@[simp]
lemma vocabFiniteStateRecurrentHighProbConvergence_iff {State : Type*} (S k : ℕ) (β ε : ℝ)
    (hS : 0 < S) (h : ℕ → State → Fin S → State) (g : ℕ → State → Fin S → ℝ) (s₀ : State) :
    VocabFiniteStateRecurrentHighProbConvergence S k β ε hS h g s₀ ↔
      ∀ δ > 0, ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t + k,
        (∫⁻ P, (vocabOrderKSeqPMF S k hS (vocabUniformCtxPMF S k hS) P (t + k)).toMeasure
          {x | ∃ j : Fin S, ε < |g (t + k) (runVocabRecurrent h s₀ (t + k) x) j -
            vocabLaplacianProb S k (t + k) ht β x j|} ∂vocabDirichletKernelPriorK S k β) ≤
          ENNReal.ofReal δ := by rfl

/-! ### Finite-sum Chebyshev second-moment LLN for `vocabLaplacianProb` -/

private def vocabSeqSnocEquiv (S t : ℕ) : (Fin (t + 1) → Fin S) ≃ (Fin t → Fin S) × Fin S where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last t))
  invFun p := vocabSnocSeq p.1 p.2
  left_inv := vocabSnocSeq_castSucc_last
  right_inv p := Prod.ext (funext fun i ↦ vocabSnocSeq_castSucc p.1 p.2 i)
    (vocabSnocSeq_last p.1 p.2)

private lemma vocabOrderKSeqWeight_cast' {S k a b : ℕ} (hab : a = b) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (x : Fin b → Fin S) :
    vocabOrderKSeqWeight S k ν P b x =
      vocabOrderKSeqWeight S k ν P a (fun i ↦ x (Fin.cast hab i)) := by subst hab; rfl

private lemma vocabTransitionCount_cast' {S k a b : ℕ} (hab : a = b) (x : Fin b → Fin S)
    (u : Fin k → Fin S) (c : Fin S) : vocabTransitionCount S k b x u c =
      vocabTransitionCount S k a (fun i ↦ x ⟨i.1, by omega⟩) u c := by subst hab; rfl

private lemma vocabContextCount_cast' {S k a b : ℕ} (hab : a = b) (x : Fin b → Fin S)
    (u : Fin k → Fin S) : vocabContextCount S k b x u =
      vocabContextCount S k a (fun i ↦ x ⟨i.1, by omega⟩) u := by subst hab; rfl

private lemma sum_vocabOrderKSeqWeight_cast' {S k a b : ℕ} (hab : a = b)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (f : (Fin b → Fin S) → ℝ) :
    ∑ x : Fin b → Fin S, vocabOrderKSeqWeight S k ν P b x * f x = ∑ x : Fin a → Fin S,
      vocabOrderKSeqWeight S k ν P a x * f (fun i ↦ x ⟨i.1, by omega⟩) := by subst hab; rfl

private lemma vocabAppendSeq_snoc_cast' {S t m : ℕ} (y : Fin t → Fin S)
    (z : Fin (m + 1) → Fin S) :
    (fun i : Fin (t + m + 1) ↦ vocabAppendSeq y z ⟨i.1, by omega⟩) =
      vocabSnocSeq (vocabAppendSeq y (fun i : Fin m ↦ z i.castSucc)) (z (Fin.last m)) := by
  funext idx; rw [vocabAppendSeq_apply, vocabSnocSeq_apply]; dsimp only [Fin.val_mk]
  by_cases htm : idx.1 < t + m
  · simp only [htm, ↓reduceDIte, vocabAppendSeq_apply]
    by_cases ht : idx.1 < t
    · simp only [ht, ↓reduceDIte]
    · simp only [ht, ↓reduceDIte]; rfl
  · simp only [htm, ↓reduceDIte, show ¬ (idx.1 < t) by omega]
    exact congrArg z (Fin.ext (by dsimp; omega))

private lemma vocabTransitionCount_snoc {S k t : ℕ} (hkt : k ≤ t) (y : Fin t → Fin S)
    (b : Fin S) (u : Fin k → Fin S) (c : Fin S) :
    vocabTransitionCount S k (t + 1) (vocabSnocSeq y b) u c = vocabTransitionCount S k t y u c +
      if vocabLastContext S k t hkt y = u ∧ b = c then 1 else 0 := by
  classical
  simp only [vocabTransitionCount_def, Finset.card_filter, Fin.sum_univ_castSucc]
  have hhead : ∑ i : Fin t, (if ∃ h : k ≤ i.castSucc.1, vocabContextAt S k (t + 1)
        (vocabSnocSeq y b) i.castSucc.1 h i.castSucc.2 = u ∧ vocabSnocSeq y b i.castSucc = c
        then 1 else 0) = ∑ i : Fin t, (if ∃ h : k ≤ i.1,
        vocabContextAt S k t y i.1 h i.2 = u ∧ y i = c then 1 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
    have hctx : ∀ h : k ≤ i.1, vocabContextAt S k (t + 1) (vocabSnocSeq y b) i.1 h i.castSucc.2 =
        vocabContextAt S k t y i.1 h i.2 := fun h ↦ funext fun j ↦ by
      rw [vocabContextAt_apply, vocabContextAt_apply, vocabSnocSeq_apply]
      simp only [show (⟨i.1 - k + j.1, by omega⟩ : Fin (t + 1)).1 < t by dsimp; omega, ↓reduceDIte]
    simp only [Fin.val_castSucc, vocabSnocSeq_castSucc]
    by_cases hk : k ≤ i.1 <;> simp [hk, hctx]
  have hlast_ctx : vocabContextAt S k (t + 1) (vocabSnocSeq y b) t hkt (by omega) =
      vocabLastContext S k t hkt y := funext fun j ↦ by
    rw [vocabContextAt_apply, vocabLastContext_apply, vocabSnocSeq_apply]
    simp only [show (⟨t - k + j.1, by omega⟩ : Fin (t + 1)).1 < t by dsimp; omega, ↓reduceDIte]
  rw [hhead]; congr 1
  simp only [Fin.val_last, hkt, exists_true_left, hlast_ctx, vocabSnocSeq_last]

private lemma vocabContextCount_snoc {S k t : ℕ} (hkt : k ≤ t) (y : Fin t → Fin S)
    (b : Fin S) (u : Fin k → Fin S) :
    vocabContextCount S k (t + 1) (vocabSnocSeq y b) u =
      vocabContextCount S k t y u + if vocabLastContext S k t hkt y = u then 1 else 0 := by
  classical
  simp only [vocabContextCount_def, vocabTransitionCount_snoc hkt, Finset.sum_add_distrib]; congr 1
  by_cases hu : vocabLastContext S k t hkt y = u <;> simp [hu]

private lemma vocabTransitionCount_appendSeq_le {S k t : ℕ} (hkt : k ≤ t) (y : Fin t → Fin S)
    (u : Fin k → Fin S) (c : Fin S) : ∀ {m : ℕ} (z : Fin m → Fin S),
    vocabTransitionCount S k t y u c ≤ vocabTransitionCount S k (t + m) (vocabAppendSeq y z) u c
  | 0, z => by
    rw [vocabTransitionCount_cast' (Nat.add_zero t).symm]
    have hz : (fun i : Fin t ↦ vocabAppendSeq y z ⟨i.1, by omega⟩) = y := funext fun i ↦ by
      rw [vocabAppendSeq_apply]; simp only [i.2, ↓reduceDIte]
    rw [hz]
  | m + 1, z => by
    rw [vocabTransitionCount_cast' (Nat.add_assoc t m 1), vocabAppendSeq_snoc_cast',
      vocabTransitionCount_snoc (by omega)]
    exact (vocabTransitionCount_appendSeq_le hkt y u c _).trans (Nat.le_add_right _ _)

private lemma vocabContextCount_appendSeq_bounds {S k t : ℕ} (hkt : k ≤ t) (y : Fin t → Fin S)
    (u : Fin k → Fin S) : ∀ {m : ℕ} (z : Fin m → Fin S),
    vocabContextCount S k t y u ≤ vocabContextCount S k (t + m) (vocabAppendSeq y z) u ∧
      vocabContextCount S k (t + m) (vocabAppendSeq y z) u ≤ vocabContextCount S k t y u + m
  | 0, z => by
    rw [vocabContextCount_cast' (Nat.add_zero t).symm]
    have hz : (fun i : Fin t ↦ vocabAppendSeq y z ⟨i.1, by omega⟩) = y := funext fun i ↦ by
      rw [vocabAppendSeq_apply]; simp only [i.2, ↓reduceDIte]
    rw [hz]; exact ⟨le_rfl, le_rfl⟩
  | m + 1, z => by
    rw [vocabContextCount_cast' (Nat.add_assoc t m 1), vocabAppendSeq_snoc_cast',
      vocabContextCount_snoc (by omega)]
    have ih := vocabContextCount_appendSeq_bounds hkt y u (fun i : Fin m ↦ z i.castSucc)
    split_ifs <;> omega

private lemma vocabContextCount_sub_transition {S k t : ℕ} (x : Fin t → Fin S)
    (u : Fin k → Fin S) (j : Fin S) :
    vocabTransitionCount S k t x u j ≤ vocabContextCount S k t x u ∧
      vocabContextCount S k t x u - vocabTransitionCount S k t x u j =
        ∑ i ∈ Finset.univ.erase j, vocabTransitionCount S k t x u i := by
  classical
  have hle : vocabTransitionCount S k t x u j ≤ vocabContextCount S k t x u :=
    vocabContextCount_def S k t x u ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hsum : vocabTransitionCount S k t x u j +
      ∑ i ∈ Finset.univ.erase j, vocabTransitionCount S k t x u i =
        vocabContextCount S k t x u := by
    rw [vocabContextCount_def, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  exact ⟨hle, by omega⟩

private lemma vocabLaplacianProb_sub_empirical_le {S k t m : ℕ} (hS : 0 < S) (hkt : k ≤ t)
    {β : ℝ} (hβ : 0 < β) (y : Fin t → Fin S) (z : Fin m → Fin S) (u : Fin k → Fin S)
    (j : Fin S) (hn : 0 < vocabContextCount S k t y u) :
    |((vocabTransitionCount S k (t + m) (vocabAppendSeq y z) u j : ℝ) + β) /
        ((vocabContextCount S k (t + m) (vocabAppendSeq y z) u : ℝ) + (S : ℝ) * β) -
        (vocabTransitionCount S k t y u j : ℝ) / (vocabContextCount S k t y u : ℝ)| ≤
      ((m : ℝ) + (S : ℝ) * β) / (vocabContextCount S k t y u : ℝ) := by
  set n := vocabContextCount S k t y u; set n₁ := vocabTransitionCount S k t y u j
  set n' := vocabContextCount S k (t + m) (vocabAppendSeq y z) u
  set n₁' := vocabTransitionCount S k (t + m) (vocabAppendSeq y z) u j
  have h1le := vocabTransitionCount_appendSeq_le hkt y u j z
  have hcb := vocabContextCount_appendSeq_bounds hkt y u z
  obtain ⟨hn_ge_n1, hsub1⟩ := vocabContextCount_sub_transition y u j
  obtain ⟨hn'_ge_n1', hsub2⟩ := vocabContextCount_sub_transition (vocabAppendSeq y z) u j
  have hrest : n - n₁ ≤ n' - n₁' := by
    rw [hsub1, hsub2]
    exact Finset.sum_le_sum fun i _ ↦ vocabTransitionCount_appendSeq_le hkt y u i z
  have h1m : n₁' ≤ n₁ + m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hden_pos : (0 : ℝ) < ((n' : ℝ) + (S : ℝ) * β) := by positivity
  rw [div_sub_div _ _ hden_pos.ne' hn_pos.ne', abs_div, abs_of_pos (mul_pos hden_pos hn_pos)]
  have hnum_abs : |((n₁' : ℝ) + β) * (n : ℝ) - ((n' : ℝ) + (S : ℝ) * β) * (n₁ : ℝ)| ≤
      ((m : ℝ) + (S : ℝ) * β) * (n : ℝ) := by
    have hn1_le_n : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_n1
    have h1 : (n₁ : ℝ) ≤ (n₁' : ℝ) := by exact_mod_cast h1le
    have h2 : (n₁' : ℝ) ≤ (n₁ : ℝ) + (m : ℝ) := by exact_mod_cast h1m
    have h3 : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hcb.1
    have h4 : (n' : ℝ) ≤ (n : ℝ) + (m : ℝ) := by exact_mod_cast hcb.2
    have hβ_le : β ≤ (S : ℝ) * β := by nlinarith
    have hid : ((n₁' : ℝ) + β) * (n : ℝ) - ((n' : ℝ) + (S : ℝ) * β) * (n₁ : ℝ) =
        ((n₁' : ℝ) - (n₁ : ℝ) + β) * (n : ℝ) - (n₁ : ℝ) * (((n' : ℝ) - (n : ℝ)) + (S : ℝ) * β) :=
      by ring
    rw [hid, abs_le]; constructor <;> nlinarith
  calc _ ≤ (((m : ℝ) + (S : ℝ) * β) * (n : ℝ)) / (((n' : ℝ) + (S : ℝ) * β) * (n : ℝ)) :=
          div_le_div_of_nonneg_right hnum_abs (by positivity)
    _ = ((m : ℝ) + (S : ℝ) * β) / ((n' : ℝ) + (S : ℝ) * β) := mul_div_mul_right _ _ hn_pos.ne'
    _ ≤ ((m : ℝ) + (S : ℝ) * β) / (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn_pos
            (by have hle : (n : ℝ) ≤ (n' : ℝ) := Nat.cast_le.mpr hcb.1; nlinarith)

private lemma vocab_weighted_martingale_step_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (u : α) (D : ℝ) :
    ∑ a, w a * (D + ((if a = u then (1 : ℝ) else 0) - w u)) ^ 2 ≤ D ^ 2 + 1 := by
  have hu0 : 0 ≤ w u := hw0 u
  have hu1 : w u ≤ 1 := hw1 ▸ Finset.single_le_sum (fun a _ ↦ hw0 a) (Finset.mem_univ u)
  have hexp : ∀ a : α, w a * (D + ((if a = u then (1 : ℝ) else 0) - w u)) ^ 2 =
      w a * (D - w u) ^ 2 + (if a = u then 2 * (D - w u) * w a + w a else 0) := fun a ↦ by
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ]
  simp only [↓reduceIte]; nlinarith [sq_nonneg (1 - w u)]

private lemma vocabSumSqTransitionDev_le {S : ℕ} (hS : 0 < S) (k : ℕ) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (hP0 : ∀ v i, 0 ≤ P v i)
    (hP1 : ∀ v, ∑ i : Fin S, P v i = 1) (u : Fin k → Fin S) (j : Fin S) :
    ∀ m : ℕ, ∑ y : Fin (k + m) → Fin S, vocabOrderKSeqWeight S k ν P (k + m) y *
      ((vocabTransitionCount S k (k + m) y u j : ℝ) -
        P u j * (vocabContextCount S k (k + m) y u : ℝ)) ^ 2 ≤ (m : ℝ)
  | 0 => by
    have hz : ∀ y : Fin (k + 0) → Fin S,
        vocabTransitionCount S k (k + 0) y u j = 0 ∧ vocabContextCount S k (k + 0) y u = 0 := by
      intro y
      have ht : ∀ c : Fin S, vocabTransitionCount S k (k + 0) y u c = 0 := fun c ↦ by
        rw [vocabTransitionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro i _ ⟨h, _⟩; exact absurd h (by omega)
      rw [vocabContextCount_def]; exact ⟨ht j, Finset.sum_eq_zero fun c _ ↦ ht c⟩
    simp_rw [fun y ↦ (hz y).1, fun y ↦ (hz y).2]; simp
  | m + 1 => by
    classical
    rw [sum_vocabOrderKSeqWeight_cast' (Nat.add_assoc k m 1)]
    have htc : ∀ y : Fin (k + m + 1) → Fin S, vocabTransitionCount S k (k + (m + 1))
        (fun i ↦ y ⟨i.1, by omega⟩) u j = vocabTransitionCount S k (k + m + 1) y u j :=
      fun _ ↦ vocabTransitionCount_cast' (Nat.add_assoc k m 1).symm _ _ _
    have hcc : ∀ y : Fin (k + m + 1) → Fin S, vocabContextCount S k (k + (m + 1))
        (fun i ↦ y ⟨i.1, by omega⟩) u = vocabContextCount S k (k + m + 1) y u :=
      fun _ ↦ vocabContextCount_cast' (Nat.add_assoc k m 1).symm _ _
    simp_rw [htc, hcc, ← Equiv.sum_comp (vocabSeqSnocEquiv S (k + m)).symm, Fintype.sum_prod_type]
    let D : (Fin (k + m) → Fin S) → ℝ := fun y ↦ (vocabTransitionCount S k (k + m) y u j : ℝ) -
      P u j * (vocabContextCount S k (k + m) y u : ℝ)
    have hstep : ∀ y : Fin (k + m) → Fin S, ∑ b : Fin S,
        vocabOrderKSeqWeight S k ν P (k + m + 1) ((vocabSeqSnocEquiv S (k + m)).symm (y, b)) *
          ((vocabTransitionCount S k (k + m + 1) ((vocabSeqSnocEquiv S (k + m)).symm (y, b)) u j :
            ℝ) - P u j * (vocabContextCount S k (k + m + 1)
            ((vocabSeqSnocEquiv S (k + m)).symm (y, b)) u : ℝ)) ^ 2 ≤
        vocabOrderKSeqWeight S k ν P (k + m) y * (D y ^ 2 + 1) := fun y ↦ by
      have hkm : k ≤ k + m := by omega
      have hsn : ∀ b : Fin S, (vocabSeqSnocEquiv S (k + m)).symm (y, b) = vocabSnocSeq y b :=
        fun _ ↦ rfl
      simp_rw [hsn, vocabOrderKSeqWeight_snoc hkm, vocabTransitionCount_snoc hkm,
        vocabContextCount_snoc hkm]
      set lc := vocabLastContext S k (k + m) hkm y
      have hw0 : ∀ b : Fin S, 0 ≤ vocabSimplexWeight S (P lc) b :=
        fun _ ↦ vocabSimplexWeight_nonneg _ _ _
      have hw1 : ∑ b : Fin S, vocabSimplexWeight S (P lc) b = 1 := vocabSimplexWeight_sum hS _
      by_cases hctx : lc = u
      · have hsw := vocabSimplexWeight_eq_of_mem_simplex (hP0 u) (hP1 u) j
        have hrew : ∀ b : Fin S, vocabOrderKSeqWeight S k ν P (k + m) y *
              vocabSimplexWeight S (P lc) b * (((vocabTransitionCount S k (k + m) y u j +
                if lc = u ∧ b = j then 1 else 0 : ℕ) : ℝ) -
              P u j * ((vocabContextCount S k (k + m) y u + if lc = u then 1 else 0 : ℕ) : ℝ)) ^ 2 =
            vocabOrderKSeqWeight S k ν P (k + m) y * (vocabSimplexWeight S (P lc) b *
              (D y + ((if b = j then (1 : ℝ) else 0) - vocabSimplexWeight S (P lc) j)) ^ 2) := by
          intro b; simp only [hctx, true_and, hsw, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
            Nat.cast_zero, ↓reduceIte, D]; ring
        simp_rw [hrew, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (vocab_weighted_martingale_step_sq_le _ hw0 hw1 j (D y))
          (vocabOrderKSeqWeight_nonneg _ _ _ _ _ _)
      · have hzero : ∀ b : Fin S, ((vocabTransitionCount S k (k + m) y u j +
              if lc = u ∧ b = j then 1 else 0 : ℕ) : ℝ) -
            P u j * ((vocabContextCount S k (k + m) y u + if lc = u then 1 else 0 : ℕ) : ℝ) = D y :=
          fun b ↦ by simp [hctx, D]
        simp_rw [hzero, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hw1, one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (vocabOrderKSeqWeight_nonneg _ _ _ _ _ _)
    have htot := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hstep y
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_vocabOrderKSeqWeight S k hS ν P] at htot
    have ih := vocabSumSqTransitionDev_le hS k ν P hP0 hP1 u j m; push_cast; linarith

private noncomputable def vocabAppendBlockWeight (S k t : ℕ) (hkt : k ≤ t)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (y : Fin t → Fin S) (m : ℕ)
    (z : Fin m → Fin S) : ℝ :=
  ∏ j : Fin m, vocabSimplexWeight S (P (vocabShiftContextN (vocabLastContext S k t hkt y) j.1
    (fun r : Fin j.1 ↦ z ⟨r.1, by omega⟩))) (z j)

private lemma sum_vocabAppendBlockWeight {S k t : ℕ} (hS : 0 < S) (hkt : k ≤ t)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (y : Fin t → Fin S) :
    ∀ m : ℕ, ∑ z : Fin m → Fin S, vocabAppendBlockWeight S k t hkt P y m z = 1
  | 0 => by simp [vocabAppendBlockWeight]
  | m + 1 => by
    rw [← Equiv.sum_comp (vocabSeqSnocEquiv S m).symm, Fintype.sum_prod_type]
    have hstep : ∀ (z0 : Fin m → Fin S) (b : Fin S), vocabAppendBlockWeight S k t hkt P y (m + 1)
        ((vocabSeqSnocEquiv S m).symm (z0, b)) = vocabAppendBlockWeight S k t hkt P y m z0 *
          vocabSimplexWeight S (P (vocabShiftContextN (vocabLastContext S k t hkt y) m z0)) b := by
      intro z0 b; change vocabAppendBlockWeight S k t hkt P y (m + 1) (vocabSnocSeq z0 b) = _
      rw [vocabAppendBlockWeight, Fin.prod_univ_castSucc, vocabSnocSeq_last]; congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [vocabSnocSeq_castSucc]; congr 2; congr 1
        funext r; exact vocabSnocSeq_castSucc z0 b ⟨r.1, by omega⟩
      · congr 2; congr 1; funext r; exact vocabSnocSeq_castSucc z0 b r
    simp_rw [hstep, ← Finset.mul_sum, vocabSimplexWeight_sum hS, mul_one]
    exact sum_vocabAppendBlockWeight hS hkt P y m

private lemma vocabAppendBlockWeight_ge_pow {S k t : ℕ} (hkt : k ≤ t)
    {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)} {c : ℝ} (hc0 : 0 ≤ c)
    (hP0 : ∀ v i, c ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1) (y : Fin t → Fin S)
    {m : ℕ} (z : Fin m → Fin S) : c ^ m ≤ vocabAppendBlockWeight S k t hkt P y m z := by
  calc c ^ m = ∏ _ : Fin m, c := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hc0) fun j _ ↦ by
        rw [vocabSimplexWeight_eq_of_mem_simplex (fun i ↦ hc0.trans (hP0 _ i)) (hP1 _)]
        exact hP0 _ _

private lemma vocab_block_end_le {k m : ℕ} (r : Fin m) : k + (r.1 + 1) * k ≤ k + m * k :=
  Nat.add_le_add_left (Nat.mul_le_mul_right k r.2) k

private def vocabBlockHits (S k m : ℕ) (u : Fin k → Fin S) (y : Fin (k + m * k) → Fin S) : ℕ :=
  ∑ r : Fin m, if vocabLastContext S k (k + (r.1 + 1) * k) (by omega)
    (fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 (vocab_block_end_le r)⟩) = u then 1 else 0

private lemma vocabBlockHits_le_contextCount {S k m t : ℕ} (hk : 1 ≤ k) (hmt : k + m * k + 1 ≤ t)
    (u : Fin k → Fin S) (x : Fin t → Fin S) : vocabBlockHits S k m u
      (fun i : Fin (k + m * k) ↦ x ⟨i.1, by omega⟩) ≤ vocabContextCount S k t x u := by
  classical
  rw [vocabContextCount_eq_card]
  let f : Fin m → Fin t := fun r ↦ ⟨k + (r.1 + 1) * k, lt_of_le_of_lt (vocab_block_end_le r) hmt⟩
  have hinj : Function.Injective f := fun r₁ r₂ hr ↦ Fin.ext <| by
    have := congrArg Fin.val hr; dsimp [f] at this
    have := Nat.eq_of_mul_eq_mul_right hk (by omega : (r₁.1 + 1) * k = (r₂.1 + 1) * k); omega
  let s_sub := Finset.univ.filter fun r : Fin m ↦ vocabLastContext S k (k + (r.1 + 1) * k)
    (by omega) (fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 ((vocab_block_end_le r).trans (by omega))⟩) =
      u
  have hhits : vocabBlockHits S k m u (fun i : Fin (k + m * k) ↦ x ⟨i.1, by omega⟩) = s_sub.card :=
    by rw [vocabBlockHits, Finset.card_filter]
  have hsub : s_sub.image f ⊆
      Finset.univ.filter fun i : Fin t ↦ ∃ h : k ≤ i.1, vocabContextAt S k t x i.1 h i.2 = u := by
    intro idx hidx; rw [Finset.mem_image] at hidx; rcases hidx with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter] at hr ⊢; refine ⟨Finset.mem_univ _, by dsimp [f]; omega, ?_⟩
    ext j; rw [vocabContextAt_apply, ← hr.2, vocabLastContext_apply]
  rw [hhits, ← Finset.card_image_of_injective s_sub hinj]; exact Finset.card_le_card hsub

private noncomputable def vocabBlockExpSum (S k : ℕ)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (u : Fin k → Fin S) :
    (m : ℕ) → (Fin (k + m * k) → Fin S) → ℝ
  | 0, _ => 0
  | m + 1, y =>
    let y0 : Fin (k + m * k) → Fin S := fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2
      (Nat.add_le_add_left (Nat.mul_le_mul_right k (Nat.le_succ m)) k)⟩
    vocabBlockExpSum S k P u m y0 + vocabAppendBlockWeight S k (k + m * k) (by omega) P y0 k u

private lemma vocabBlockExpSum_ge {S k : ℕ} {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)}
    {c : ℝ} (hc0 : 0 ≤ c) (hP0 : ∀ v i, c ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1)
    (u : Fin k → Fin S) :
    ∀ (m : ℕ) (y : Fin (k + m * k) → Fin S), (m : ℝ) * c ^ k ≤ vocabBlockExpSum S k P u m y
  | 0, _ => by simp [vocabBlockExpSum]
  | m + 1, y => by
    let y0 : Fin (k + m * k) → Fin S := fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2
      (Nat.add_le_add_left (Nat.mul_le_mul_right k (Nat.le_succ m)) k)⟩
    have ih := vocabBlockExpSum_ge hc0 hP0 hP1 u m y0
    have hbw := vocabAppendBlockWeight_ge_pow (by omega : k ≤ k + m * k) hc0 hP0 hP1 y0 u
    dsimp [vocabBlockExpSum]; push_cast; linarith

private lemma vocabSumSqBlockVisitDev_le {S : ℕ} (hS : 0 < S) (k : ℕ)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (u : Fin k → Fin S) :
    ∀ m : ℕ, ∑ y : Fin (k + m * k) → Fin S, vocabOrderKSeqWeight S k ν P (k + m * k) y *
      ((vocabBlockHits S k m u y : ℝ) - vocabBlockExpSum S k P u m y) ^ 2 ≤ (m : ℝ)
  | 0 => by simp [vocabBlockHits, vocabBlockExpSum]
  | m + 1 => by
    classical
    have hlen : k + (m + 1) * k = (k + m * k) + k := by ring
    let e : (Fin (k + (m + 1) * k) → Fin S) ≃ (Fin (k + m * k) → Fin S) × (Fin k → Fin S) :=
      { toFun := fun x ↦ (fun i ↦ x ⟨i.1, by omega⟩, fun j ↦ x ⟨k + m * k + j.1, by omega⟩)
        invFun := fun p i ↦ vocabAppendSeq p.1 p.2 ⟨i.1, by omega⟩
        left_inv := fun x ↦ funext fun i ↦ by
          dsimp only; rw [vocabAppendSeq_apply]; split_ifs with hlt
          · rfl
          · exact congrArg x (Fin.ext (by dsimp only [Fin.val_mk] at hlt ⊢; omega))
        right_inv := fun p ↦ Prod.ext
          (funext fun i ↦ by dsimp only; rw [vocabAppendSeq_apply]; simp only [i.2, ↓reduceDIte])
          (funext fun j ↦ by
            dsimp only; rw [vocabAppendSeq_apply]; split_ifs with hlt
            · exfalso; dsimp only [Fin.val_mk] at hlt
              have hkm1 : (m + 1) * k = m * k + k := by ring
              omega
            · exact congrArg p.2 (Fin.ext (by dsimp; omega))) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hstep : ∀ y : Fin (k + m * k) → Fin S, ∑ z : Fin k → Fin S,
        vocabOrderKSeqWeight S k ν P (k + (m + 1) * k) (e.symm (y, z)) *
          ((vocabBlockHits S k (m + 1) u (e.symm (y, z)) : ℝ) -
            vocabBlockExpSum S k P u (m + 1) (e.symm (y, z))) ^ 2 ≤
        vocabOrderKSeqWeight S k ν P (k + m * k) y *
          (((vocabBlockHits S k m u y : ℝ) - vocabBlockExpSum S k P u m y) ^ 2 + 1) := fun y ↦ by
      have hkm : k ≤ k + m * k := by omega
      have hwt : ∀ z : Fin k → Fin S, vocabOrderKSeqWeight S k ν P (k + (m + 1) * k)
          (e.symm (y, z)) = vocabOrderKSeqWeight S k ν P (k + m * k) y *
            vocabAppendBlockWeight S k (k + m * k) hkm P y k z := fun z ↦ by
        rw [vocabOrderKSeqWeight_cast' hlen.symm,
          show (fun i : Fin ((k + m * k) + k) ↦ e.symm (y, z) (Fin.cast hlen.symm i)) =
            vocabAppendSeq y z from funext fun _ ↦ rfl, vocabOrderKSeqWeight_appendSeq hkm]; rfl
      have hdev : ∀ z : Fin k → Fin S, ((vocabBlockHits S k (m + 1) u (e.symm (y, z)) : ℝ) -
            vocabBlockExpSum S k P u (m + 1) (e.symm (y, z))) =
          ((vocabBlockHits S k m u y : ℝ) - vocabBlockExpSum S k P u m y) + ((if z = u then (1 : ℝ)
            else 0) - vocabAppendBlockWeight S k (k + m * k) hkm P y k u) := fun z ↦ by
        have hhits : vocabBlockHits S k (m + 1) u (e.symm (y, z)) =
            vocabBlockHits S k m u y + (if z = u then 1 else 0) := by
          rw [vocabBlockHits, vocabBlockHits, Fin.sum_univ_castSucc]
          have hpre : ∑ r : Fin m, (if vocabLastContext S k (k + (r.castSucc.1 + 1) * k)
                (by omega) (fun i ↦ e.symm (y, z) ⟨i.1, Nat.lt_of_lt_of_le i.2
                  (vocab_block_end_le r.castSucc)⟩) = u then 1 else 0) =
              ∑ r : Fin m, (if vocabLastContext S k (k + (r.1 + 1) * k) (by omega)
                (fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 (vocab_block_end_le r)⟩) = u
                then 1 else 0) := Finset.sum_congr rfl fun r _ ↦ by
            have hy_eq : (fun i : Fin (k + (r.1 + 1) * k) ↦ e.symm (y, z) ⟨i.1, Nat.lt_of_lt_of_le
                i.2 (vocab_block_end_le r.castSucc)⟩) = fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2
                  (vocab_block_end_le r)⟩ := funext fun i ↦ by
              dsimp only [e, Equiv.coe_fn_symm_mk]; rw [vocabAppendSeq_apply]; split_ifs with hlt
              · rfl
              · exact absurd (Nat.lt_of_lt_of_le i.2 (vocab_block_end_le r)) hlt
            simp only [Fin.val_castSucc, hy_eq]
          have hlast : vocabLastContext S k (k + ((Fin.last m).1 + 1) * k) (by omega) (fun i ↦
              e.symm (y, z) ⟨i.1, Nat.lt_of_lt_of_le i.2 (vocab_block_end_le (Fin.last m))⟩) =
                z := by
            funext j; dsimp only [e, Equiv.coe_fn_symm_mk]; rw [vocabLastContext_apply,
              vocabAppendSeq_apply]
            have hkm1 : (m + 1) * k = m * k + k := by ring
            simp only [show ¬ (k + ((Fin.last m).1 + 1) * k - k + j.1 < k + m * k) by
              dsimp only [Fin.val_last]; omega, ↓reduceDIte]
            exact congrArg z (Fin.ext (by dsimp only [Fin.val_mk, Fin.val_last]; omega))
          rw [hpre, hlast]
        have hexp : vocabBlockExpSum S k P u (m + 1) (e.symm (y, z)) =
            vocabBlockExpSum S k P u m y + vocabAppendBlockWeight S k (k + m * k) hkm P y k u := by
          have hy0 : (fun i : Fin (k + m * k) ↦ e.symm (y, z) ⟨i.1, Nat.lt_of_lt_of_le i.2
              (Nat.add_le_add_left (Nat.mul_le_mul_right k (Nat.le_succ m)) k)⟩) = y := funext fun
                i ↦ by dsimp only [e, Equiv.coe_fn_symm_mk]; rw [vocabAppendSeq_apply]; simp [i.2]
          dsimp [vocabBlockExpSum]; rw [hy0]
        rw [hhits, hexp]; push_cast; ring
      simp_rw [hwt, hdev, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (vocab_weighted_martingale_step_sq_le _
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ vocabSimplexWeight_nonneg _ _ _)
        (sum_vocabAppendBlockWeight hS hkm P y k) u _) (vocabOrderKSeqWeight_nonneg _ _ _ _ _ _)
    have htot := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hstep y
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_vocabOrderKSeqWeight S k hS ν P] at htot
    have ih := vocabSumSqBlockVisitDev_le hS k ν P u m; push_cast; linarith

/-- Set measure formula for `vocabOrderKSeqPMF` via `Finset` indicator sum. -/
lemma vocabOrderKSeqPMF_toMeasure_set_apply {S : ℕ} (hS : 0 < S) (k : ℕ)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (t : ℕ)
    (s : Set (Fin t → Fin S)) : (vocabOrderKSeqPMF S k hS ν P t).toMeasure s =
      ENNReal.ofReal (∑ y : Fin t → Fin S, s.indicator (vocabOrderKSeqWeight S k ν P t) y) := by
  classical
  rw [PMF.toMeasure_apply_fintype]
  refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans (ENNReal.ofReal_sum_of_nonneg fun y _ ↦
    Set.indicator_nonneg (fun _ _ ↦ vocabOrderKSeqWeight_nonneg _ _ _ _ _ _) y).symm
  by_cases hy : y ∈ s <;> simp [hy, vocabOrderKSeqPMF_apply]

/-- Uniform finite-horizon Chebyshev concentration of `vocabLaplacianProb` around `P u j`
under `vocabOrderKSeqPMF` for all order-`k` Markov kernels `P` with entries bounded below by
`c > 0`. -/
theorem vocabLaplacianProb_bad_measure_le {S k : ℕ} (hS : 0 < S) (hk : 1 ≤ k) {β c γ α : ℝ}
    (hβ : 0 < β) (hc0 : 0 < c) (_hcS : (S : ℝ) * c ≤ 1) (hγ : 0 < γ) (hα : 0 < α) :
    ∃ T₀ : ℕ, k ≤ T₀ ∧ ∀ (t : ℕ) (_ : T₀ ≤ t) (ht : k ≤ t + k)
      (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)),
      (∀ u j, c ≤ P u j) → (∀ u, ∑ j : Fin S, P u j = 1) →
      (vocabOrderKSeqPMF S k hS (vocabUniformCtxPMF S k hS) P t).toMeasure
        {y : Fin t → Fin S | ∃ (u : Fin k → Fin S) (j : Fin S),
          γ < |vocabLaplacianProb S k (t + k) ht β (vocabAppendSeq y u) j - P u j|} ≤
        ENNReal.ofReal α := by
  let B := max (4 * ((k : ℝ) + (S : ℝ) * β) / (c ^ k * γ)) (max
    ((S ^ (k + 1) : ℝ) * 8 / (c ^ (2 * k) * α))
    ((S ^ (k + 1) : ℝ) * 64 * (k : ℝ) / (c ^ (2 * k) * γ ^ 2 * α)))
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max 1 B)
  have hB_lt : B < m₀ := lt_of_le_of_lt (le_max_right _ _) hm₀
  refine ⟨max (4 * k) (k + 1 + k * m₀), le_trans (by omega : k ≤ 4 * k) (le_max_left _ _), ?_⟩
  intro t ht0 ht P hPc hP1
  have ht4k : 4 * k ≤ t := le_trans (le_max_left _ _) ht0
  have ht_m₀ : k + 1 + k * m₀ ≤ t := le_trans (le_max_right _ _) ht0
  have hkt : k ≤ t := by omega
  let m := (t - k - 1) / k
  have hm_ge : m₀ ≤ m := (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; omega)
  have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmt : k + m * k + 1 ≤ t := by have := Nat.div_mul_le_self (t - k - 1) k; dsimp [m]; omega
  have ht_le_m : (t : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by
    have hlt : t - k - 1 < (m + 1) * k := by
      simpa [Nat.succ_mul] using Nat.lt_div_mul_add hk (a := t - k - 1)
    have hkm1 : (m + 1) * k = m * k + k := Nat.succ_mul m k
    have hmk : 2 * k ≤ m * k := Nat.mul_le_mul_right k hm2
    exact_mod_cast (by linarith [mul_comm m k, show t ≤ 2 * (m * k) by omega] : t ≤ 2 * k * m)
  let M : ℝ := (c ^ k / 2) * (m : ℝ); have hM_pos : 0 < M := by positivity
  have hdiv : ∀ x y : ℝ, 0 < y → x / y ≤ B → x ≤ y * (m : ℝ) := fun x y hy h ↦ by
    have h1 := (div_le_iff₀ hy).mp (h.trans (hB_lt.le.trans (Nat.cast_le.mpr hm_ge))); linarith
  have hm_r1 := hdiv _ _ (by positivity) (le_max_left _ _)
  have hkm_M : ((k : ℝ) + (S : ℝ) * β) / M ≤ γ / 2 := by
    rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 2)]
    have hid : γ * M = (c ^ k * γ * (m : ℝ)) / 2 := by dsimp [M]; ring
    linarith
  have hm_r2 := hdiv _ _ (by positivity) ((le_max_left _ _).trans (le_max_right _ _))
  have hm_r3 := hdiv _ _ (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
  let ν := vocabUniformCtxPMF S k hS
  let s := {y : Fin t → Fin S | ∃ (u : Fin k → Fin S) (j : Fin S),
    γ < |vocabLaplacianProb S k (t + k) ht β (vocabAppendSeq y u) j - P u j|}
  have hP0 : ∀ v j, 0 ≤ P v j := fun v j ↦ hc0.le.trans (hPc v j)
  classical
  rw [vocabOrderKSeqPMF_toMeasure_set_apply]; simp_rw [Set.indicator_apply]
  refine ENNReal.ofReal_le_ofReal ?_
  let pre : (Fin t → Fin S) → Fin (k + m * k) → Fin S := fun y i ↦ y ⟨i.1, by omega⟩
  have hper_u1 : ∀ u : Fin k → Fin S, ∑ y : Fin t → Fin S, (if (vocabContextCount S k t y u : ℝ) < M
      then vocabOrderKSeqWeight S k ν P t y else 0) ≤ 4 / (c ^ (2 * k) * (m : ℝ)) := fun u ↦ by
    set f : (Fin t → Fin S) → ℝ :=
      fun y ↦ (vocabBlockHits S k m u (pre y) : ℝ) - vocabBlockExpSum S k P u m (pre y)
    have hmk : ∑ y : Fin t → Fin S, (if (vocabContextCount S k t y u : ℝ) < M
          then vocabOrderKSeqWeight S k ν P t y else 0) ≤
        ∑ y : Fin t → Fin S, vocabOrderKSeqWeight S k ν P t y * f y ^ 2 / M ^ 2 :=
      Finset.sum_le_sum fun y _ ↦ by
        have hw := vocabOrderKSeqWeight_nonneg S k ν P t y
        split_ifs with hlt
        · have hbh : (vocabBlockHits S k m u (pre y) : ℝ) ≤ (vocabContextCount S k t y u : ℝ) := by
            exact_mod_cast vocabBlockHits_le_contextCount hk hmt u y
          have hex := vocabBlockExpSum_ge hc0.le hPc hP1 u m (pre y)
          have hgap : M ≤ -f y := by dsimp [M, f] at *; linarith
          rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f y + M)]) hw
        · exact div_nonneg (mul_nonneg hw (sq_nonneg _)) (sq_nonneg M)
    refine hmk.trans ?_; simp_rw [← Finset.sum_div]
    rw [show (∑ y : Fin t → Fin S, vocabOrderKSeqWeight S k ν P t y * f y ^ 2) =
        ∑ y : Fin (k + m * k) → Fin S, vocabOrderKSeqWeight S k ν P (k + m * k) y *
          ((vocabBlockHits S k m u y : ℝ) - vocabBlockExpSum S k P u m y) ^ 2 from by
      dsimp [f]; rw [sum_vocabOrderKSeqWeight_cast' (show (k + m * k) + (t - (k + m * k)) =
        t by omega)]
      exact sum_vocabOrderKSeqWeight_append_prefix hS (by omega : k ≤ k + m * k) ν P
        (fun y ↦ ((vocabBlockHits S k m u y : ℝ) - vocabBlockExpSum S k P u m y) ^ 2) _]
    calc _ ≤ (m : ℝ) / M ^ 2 :=
            div_le_div_of_nonneg_right (vocabSumSqBlockVisitDev_le hS k ν P u m) (sq_nonneg M)
      _ = 4 / (c ^ (2 * k) * (m : ℝ)) := by
          dsimp [M]; rw [mul_pow, div_pow, ← pow_mul, show k * 2 = 2 * k by ring]
          field_simp [hm_pos.ne', hc0.ne']; ring
  have hper_uj : ∀ (u : Fin k → Fin S) (j : Fin S),
      ∑ y : Fin t → Fin S, (if M ≤ (vocabContextCount S k t y u : ℝ) ∧
          γ / 2 < |(vocabTransitionCount S k t y u j : ℝ) /
            (vocabContextCount S k t y u : ℝ) - P u j|
          then vocabOrderKSeqWeight S k ν P t y else 0) ≤
        32 * (k : ℝ) / (c ^ (2 * k) * γ ^ 2 * (m : ℝ)) := fun u j ↦ by
    let A := M * (γ / 2); have hA_pos : 0 < A := by positivity
    have hmk : ∑ y : Fin t → Fin S, (if M ≤ (vocabContextCount S k t y u : ℝ) ∧
            γ / 2 < |(vocabTransitionCount S k t y u j : ℝ) /
              (vocabContextCount S k t y u : ℝ) - P u j|
            then vocabOrderKSeqWeight S k ν P t y else 0) ≤
        ∑ y : Fin t → Fin S, vocabOrderKSeqWeight S k ν P t y *
          ((vocabTransitionCount S k t y u j : ℝ) -
            P u j * (vocabContextCount S k t y u : ℝ)) ^ 2 / A ^ 2 :=
      Finset.sum_le_sum fun y _ ↦ by
        have hw := vocabOrderKSeqWeight_nonneg S k ν P t y
        split_ifs with hcond
        · have hn_pos : 0 < (vocabContextCount S k t y u : ℝ) := lt_of_lt_of_le hM_pos hcond.1
          have hdiff : |(vocabTransitionCount S k t y u j : ℝ) -
                P u j * (vocabContextCount S k t y u : ℝ)| = (vocabContextCount S k t y u : ℝ) *
                |(vocabTransitionCount S k t y u j : ℝ) /
                  (vocabContextCount S k t y u : ℝ) - P u j| := by
            conv_rhs => lhs; rw [← abs_of_pos hn_pos]
            rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hn_pos.ne']; congr 1; ring
          have hge : A ≤ |(vocabTransitionCount S k t y u j : ℝ) -
              P u j * (vocabContextCount S k t y u : ℝ)| := by
            rw [hdiff]; exact mul_le_mul hcond.1 hcond.2.le (by positivity) hn_pos.le
          rw [le_div_iff₀ (sq_pos_of_pos hA_pos)]
          exact mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ hA_pos.le hge 2).trans_eq (sq_abs _)) hw
        · exact div_nonneg (mul_nonneg hw (sq_nonneg _)) (sq_nonneg A)
    refine hmk.trans ?_; simp_rw [← Finset.sum_div]
    have heq_t : ∑ y : Fin t → Fin S, vocabOrderKSeqWeight S k ν P t y *
          ((vocabTransitionCount S k t y u j : ℝ) -
            P u j * (vocabContextCount S k t y u : ℝ)) ^ 2 ≤ (t : ℝ) := by
      rw [show (∑ y : Fin t → Fin S, vocabOrderKSeqWeight S k ν P t y * ((vocabTransitionCount S k t
          y u j : ℝ) - P u j * (vocabContextCount S k t y u : ℝ)) ^ 2) =
          ∑ y : Fin (k + (t - k)) → Fin S, vocabOrderKSeqWeight S k ν P (k + (t - k)) y *
            ((vocabTransitionCount S k (k + (t - k)) y u j : ℝ) -
              P u j * (vocabContextCount S k (k + (t - k)) y u : ℝ)) ^ 2 from by
        rw [sum_vocabOrderKSeqWeight_cast' (show k + (t - k) = t by omega)]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [vocabTransitionCount_cast' (show k + (t - k) = t by omega),
            vocabContextCount_cast' (show k + (t - k) = t by omega)]]
      exact (vocabSumSqTransitionDev_le hS k ν P hP0 hP1 u j (t - k)).trans
        (by exact_mod_cast Nat.sub_le t k)
    calc _ ≤ (t : ℝ) / A ^ 2 := div_le_div_of_nonneg_right heq_t (sq_nonneg A)
      _ ≤ (2 * (k : ℝ) * (m : ℝ)) / A ^ 2 := div_le_div_of_nonneg_right ht_le_m (sq_nonneg A)
      _ = 32 * (k : ℝ) / (c ^ (2 * k) * γ ^ 2 * (m : ℝ)) := by
          dsimp [A, M]; rw [mul_pow, mul_pow, div_pow, div_pow, ← pow_mul,
            show k * 2 = 2 * k by ring]; field_simp [hm_pos.ne', hc0.ne', hγ.ne']; ring
  have hpoint : ∀ y : Fin t → Fin S, (if y ∈ s then vocabOrderKSeqWeight S k ν P t y else 0) ≤
      ∑ p : (Fin k → Fin S) × Fin S,
        ((if (vocabContextCount S k t y p.1 : ℝ) < M then vocabOrderKSeqWeight S k ν P t y else 0) +
          (if M ≤ (vocabContextCount S k t y p.1 : ℝ) ∧
              γ / 2 < |(vocabTransitionCount S k t y p.1 p.2 : ℝ) /
                (vocabContextCount S k t y p.1 : ℝ) - P p.1 p.2|
            then vocabOrderKSeqWeight S k ν P t y else 0)) := fun y ↦ by
    have hw := vocabOrderKSeqWeight_nonneg S k ν P t y
    split_ifs with hys
    · rcases hys with ⟨u, j, huj⟩
      refine le_trans ?_ (Finset.single_le_sum (fun v _ ↦ by split_ifs <;> linarith)
        (Finset.mem_univ (u, j)))
      dsimp only
      by_cases hlt : (vocabContextCount S k t y u : ℝ) < M
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn)]
        exact le_add_of_nonneg_right (by split_ifs <;> linarith)
      · have hn_ge : M ≤ (vocabContextCount S k t y u : ℝ) := not_lt.mp hlt
        have hn_pos : 0 < vocabContextCount S k t y u := by
          exact_mod_cast lt_of_lt_of_le hM_pos hn_ge
        have hlast : vocabLastContext S k (t + k) ht (vocabAppendSeq y u) = u := funext fun r ↦ by
          rw [vocabLastContext_apply, vocabAppendSeq_apply]
          simp only [show ¬ (t + k - k + r.1 < t) by omega, ↓reduceDIte]
          exact congrArg u (Fin.ext (by dsimp; omega))
        have h1 := (vocabLaplacianProb_sub_empirical_le hS hkt hβ y u u j hn_pos).trans
          ((div_le_div_of_nonneg_left (by positivity) hM_pos hn_ge).trans hkm_M)
        rw [vocabLaplacianProb_def, hlast] at huj
        have h2 : γ / 2 < |(vocabTransitionCount S k t y u j : ℝ) /
            (vocabContextCount S k t y u : ℝ) - P u j| := by
          have htri := abs_sub_le
            (((vocabTransitionCount S k (t + k) (vocabAppendSeq y u) u j : ℝ) + β) /
              ((vocabContextCount S k (t + k) (vocabAppendSeq y u) u : ℝ) + (S : ℝ) * β))
            ((vocabTransitionCount S k t y u j : ℝ) / (vocabContextCount S k t y u : ℝ)) (P u j)
          linarith
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hn_ge, h2⟩ h), zero_add]
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
  calc ∑ y : Fin t → Fin S, (if y ∈ s then vocabOrderKSeqWeight S k ν P t y else 0)
      ≤ ∑ y : Fin t → Fin S, ∑ p : (Fin k → Fin S) × Fin S, _ :=
        Finset.sum_le_sum fun y _ ↦ hpoint y
    _ = ∑ p : (Fin k → Fin S) × Fin S,
          ((∑ y : Fin t → Fin S, if (vocabContextCount S k t y p.1 : ℝ) < M
              then vocabOrderKSeqWeight S k ν P t y else 0) +
            (∑ y : Fin t → Fin S, if M ≤ (vocabContextCount S k t y p.1 : ℝ) ∧
                γ / 2 < |(vocabTransitionCount S k t y p.1 p.2 : ℝ) /
                  (vocabContextCount S k t y p.1 : ℝ) - P p.1 p.2|
              then vocabOrderKSeqWeight S k ν P t y else 0)) := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_add_distrib]
    _ ≤ ∑ _ : (Fin k → Fin S) × Fin S, (4 / (c ^ (2 * k) * (m : ℝ)) +
          32 * (k : ℝ) / (c ^ (2 * k) * γ ^ 2 * (m : ℝ))) :=
        Finset.sum_le_sum fun p _ ↦ add_le_add (hper_u1 p.1) (hper_uj p.1 p.2)
    _ = (S ^ (k + 1) : ℝ) * (4 / (c ^ (2 * k) * (m : ℝ))) +
          (S ^ (k + 1) : ℝ) * (32 * (k : ℝ) / (c ^ (2 * k) * γ ^ 2 * (m : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, ← pow_succ, nsmul_eq_mul]; push_cast; ring
    _ ≤ α / 2 + α / 2 := add_le_add (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith)
        (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith)
    _ = α := add_halves α


end Papers.arxiv_2502_10178
