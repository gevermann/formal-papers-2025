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

import Mathlib.Tactic.FinCases

/-!
# General-Vocabulary Contexts, Laplacian Smoothing, Mamba, and MambaZero

Finite-alphabet (`Fin S`) order-`k` contexts, counts, add-`β` Laplacian smoothing
(`background.tex:119`, `appendix.tex:152`), full Mamba (`app:full-llm`, `appendix.tex:67-75`),
`MambaZero` (`theory.tex:13-33`), and the `Bool ↔ Fin 2` bridge for `arXiv:2502.10178v2`.
-/

public section
namespace Papers.arxiv_2502_10178

open PaperLib

/-! ### General `Fin S` contexts, counts, and Laplacian smoothing -/

section VocabCounts
variable (S k t : ℕ)
/-- Length-`k` context over `Fin S` immediately preceding index `i` in `x : Fin t → Fin S`. -/
def vocabContextAt (x : Fin t → Fin S) (i : ℕ) (hik : k ≤ i) (hit : i < t) : Fin k → Fin S :=
  fun j ↦ x ⟨i - k + j.1, by omega⟩
lemma vocabContextAt_def (x : Fin t → Fin S) (i : ℕ) (hik : k ≤ i) (hit : i < t) :
    vocabContextAt S k t x i hik hit = fun j ↦ x ⟨i - k + j.1, by omega⟩ := by rfl
@[simp] lemma vocabContextAt_apply (x : Fin t → Fin S) (i : ℕ) (hik : k ≤ i) (hit : i < t)
    (j : Fin k) : vocabContextAt S k t x i hik hit j = x ⟨i - k + j.1, by omega⟩ := by rfl
/-- Trailing length-`k` context of `x`. -/ def vocabLastContext (hk : k ≤ t) (x : Fin t → Fin S) :
    Fin k → Fin S := fun j ↦ x ⟨t - k + j.1, by omega⟩
lemma vocabLastContext_def (hk : k ≤ t) (x : Fin t → Fin S) :
    vocabLastContext S k t hk x = fun j ↦ x ⟨t - k + j.1, by omega⟩ := by rfl
@[simp] lemma vocabLastContext_apply (hk : k ≤ t) (x : Fin t → Fin S) (j : Fin k) :
    vocabLastContext S k t hk x j = x ⟨t - k + j.1, by omega⟩ := by rfl
/-- Initial length-`k` context of `x`. -/ def vocabFirstContext (hk : k ≤ t) (x : Fin t → Fin S) :
    Fin k → Fin S := fun j ↦ x ⟨j.1, by omega⟩
lemma vocabFirstContext_def (hk : k ≤ t) (x : Fin t → Fin S) :
    vocabFirstContext S k t hk x = fun j ↦ x ⟨j.1, by omega⟩ := by rfl
@[simp] lemma vocabFirstContext_apply (hk : k ≤ t) (x : Fin t → Fin S) (j : Fin k) :
    vocabFirstContext S k t hk x j = x ⟨j.1, by omega⟩ := by rfl
/-- Transitions in `x` from `u` to `j`. -/ def vocabTransitionCount (x : Fin t → Fin S)
    (u : Fin k → Fin S) (j : Fin S) : ℕ := Finset.card (Finset.univ.filter fun i : Fin t ↦
      ∃ h : k ≤ i.1, vocabContextAt S k t x i.1 h i.2 = u ∧ x i = j)
lemma vocabTransitionCount_def (x : Fin t → Fin S) (u : Fin k → Fin S) (j : Fin S) :
    vocabTransitionCount S k t x u j = Finset.card (Finset.univ.filter fun i : Fin t ↦
      ∃ h : k ≤ i.1, vocabContextAt S k t x i.1 h i.2 = u ∧ x i = j) := by rfl
/-- Total transitions in `x` out of `u`. -/ def vocabContextCount (x : Fin t → Fin S)
    (u : Fin k → Fin S) : ℕ := ∑ j : Fin S, vocabTransitionCount S k t x u j
lemma vocabContextCount_def (x : Fin t → Fin S) (u : Fin k → Fin S) :
    vocabContextCount S k t x u = ∑ j : Fin S, vocabTransitionCount S k t x u j := by rfl
lemma vocabContextCount_eq_card (x : Fin t → Fin S) (u : Fin k → Fin S) :
    vocabContextCount S k t x u = Finset.card (Finset.univ.filter fun i : Fin t ↦
      ∃ h : k ≤ i.1, vocabContextAt S k t x i.1 h i.2 = u) := by
  classical
  set s := Finset.univ.filter fun i : Fin t ↦ ∃ h : k ≤ i.1, vocabContextAt S k t x i.1 h i.2 = u
  rw [vocabContextCount_def, Finset.card_eq_sum_card_fiberwise (f := x) (s := s) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [vocabTransitionCount_def]; congr 1; ext i; simp only [s, Finset.mem_filter, Finset.mem_univ,
      true_and]; exact ⟨fun ⟨h, hc, hj⟩ ↦ ⟨⟨h, hc⟩, hj⟩, fun ⟨⟨h, hc⟩, hj⟩ ↦ ⟨h, hc, hj⟩⟩
/-- Add-`β` Laplacian smoothing next-token probability over alphabet `Fin S`. -/
noncomputable def vocabLaplacianProb (hk : k ≤ t) (β : ℝ) (x : Fin t → Fin S) (j : Fin S) : ℝ :=
  ((vocabTransitionCount S k t x (vocabLastContext S k t hk x) j : ℝ) + β) /
    ((vocabContextCount S k t x (vocabLastContext S k t hk x) : ℝ) + (S : ℝ) * β)
lemma vocabLaplacianProb_def (hk : k ≤ t) (β : ℝ) (x : Fin t → Fin S) (j : Fin S) :
    vocabLaplacianProb S k t hk β x j =
      ((vocabTransitionCount S k t x (vocabLastContext S k t hk x) j : ℝ) + β) /
        ((vocabContextCount S k t x (vocabLastContext S k t hk x) : ℝ) + (S : ℝ) * β) := by rfl
end VocabCounts
lemma vocabTransitionCount_one_eq_sum_fin (S s : ℕ) (y : Fin (s + 1) → Fin S) (u j : Fin S) :
    vocabTransitionCount S 1 (s + 1) y (fun _ ↦ u) j =
      ∑ τ : Fin s, if y ⟨τ.1, by omega⟩ = u ∧ y ⟨τ.1 + 1, by omega⟩ = j then 1 else 0 := by
  classical
  rw [vocabTransitionCount_def, ← Finset.card_filter]
  refine (Finset.card_bij (fun τ _ ↦ τ.succ) (fun τ hτ ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    fun i hi ↦ ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact ⟨by simp, funext fun r ↦ by
      rw [vocabContextAt_apply]; exact (congrArg y (Fin.ext (by simp))).trans hτ.1, hτ.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨h1, hc, hj⟩; refine ⟨⟨i.1 - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcu := congrFun hc 0; rw [vocabContextAt_apply] at hcu
    exact ⟨(congrArg y (Fin.ext (by simp))).trans hcu,
      (congrArg y (Fin.ext (by simp; omega))).trans hj⟩
lemma vocabTransitionCount_one_eq_sum (S : ℕ) (x : ℕ → Fin S) (s : ℕ) (u j : Fin S) :
    vocabTransitionCount S 1 (s + 1) (fun i : Fin (s + 1) ↦ x i.1) (fun _ ↦ u) j =
      ∑ τ ∈ Finset.range s, if x τ = u ∧ x (τ + 1) = j then 1 else 0 := by
  rw [vocabTransitionCount_one_eq_sum_fin, ← Fin.sum_univ_eq_sum_range]
lemma vocabLaplacianProb_pos {S k t : ℕ} (hS : 0 < S) (hk : k ≤ t) {β : ℝ} (hβ : 0 < β)
    (x : Fin t → Fin S) (j : Fin S) : 0 < vocabLaplacianProb S k t hk β x j := by
  rw [vocabLaplacianProb_def]; have : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  exact div_pos (by positivity) (by positivity)
lemma vocabLaplacianProb_sum {S k t : ℕ} (hS : 0 < S) (hk : k ≤ t) {β : ℝ} (hβ : 0 < β)
    (x : Fin t → Fin S) : ∑ j : Fin S, vocabLaplacianProb S k t hk β x j = 1 := by
  simp_rw [vocabLaplacianProb_def, ← Finset.sum_div]; have : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [div_eq_one_iff_eq (by positivity), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, vocabContextCount_def, Nat.cast_sum]
lemma vocabLaplacianProb_lt_one {S k t : ℕ} (hS : 2 ≤ S) (hk : k ≤ t) {β : ℝ} (hβ : 0 < β)
    (x : Fin t → Fin S) (j : Fin S) : vocabLaplacianProb S k t hk β x j < 1 := by
  have hSpos : 0 < S := by omega
  let j' : Fin S := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, hSpos⟩
  have hne : j' ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h
    by_cases h0 : j.1 = 0 <;> simp only [j', h0, ↓reduceIte] at hv <;> omega
  have hle : ∑ i ∈ ({j, j'} : Finset (Fin S)), vocabLaplacianProb S k t hk β x i ≤
      ∑ i : Fin S, vocabLaplacianProb S k t hk β x i := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun i _ _ ↦ (vocabLaplacianProb_pos hSpos hk hβ x i).le
  rw [Finset.sum_pair hne.symm, vocabLaplacianProb_sum hSpos hk hβ x] at hle
  linarith [vocabLaplacianProb_pos hSpos hk hβ x j']
private lemma causalConv_emb_eq {S d m w : ℕ} (emb : Fin S → Fin d → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (K : Fin m → Fin w → ℝ) {x x' : ℕ → Fin S} {s : ℕ}
    (h : ∀ i < s + 1, x i = x' i) : causalConv K (fun τ ↦ W.mulVec (emb (x τ))) s =
      causalConv K (fun τ ↦ W.mulVec (emb (x' τ))) s := by
  ext i; rw [causalConv_def, causalConv_def]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> [rw [h (s - ℓ.1) (by omega)]; rfl]
private def diagOne {m n : ℕ} : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-! ### General `Fin S` Full Mamba architecture -/

/-- Parameters of a single-layer full Mamba LM over `Fin S` (`appendix.tex:67-75`). -/
structure MambaVocabParams (S d e N w : ℕ) where
  /-- Token embedding table `e_j ∈ ℝ^d`. -/ emb : Fin S → Fin d → ℝ
  /-- Output projection `W_o`. -/ wO : Matrix (Fin d) (Fin (e * d)) ℝ
  /-- Gating projection `W_z`. -/ wZ : Matrix (Fin (e * d)) (Fin d) ℝ
  /-- Decay scale parameter `a ≥ 0`. -/ aParam : ℝ
  /-- Step-size projection `w_Δ`. -/ wDelta : Fin d → ℝ
  /-- Step-size bias `δ`. -/ delta : ℝ
  /-- Input projection `W_X`. -/ wX : Matrix (Fin (e * d)) (Fin d) ℝ
  /-- Input projection `W_B`. -/ wB : Matrix (Fin N) (Fin d) ℝ
  /-- Input projection `W_C`. -/ wC : Matrix (Fin N) (Fin d) ℝ
  /-- Depthwise kernel `conv_X`. -/ convX : Fin (e * d) → Fin w → ℝ
  /-- Depthwise kernel `conv_B`. -/ convB : Fin N → Fin w → ℝ
  /-- Depthwise kernel `conv_C`. -/ convC : Fin N → Fin w → ℝ
  /-- First MLP layer `W_1`. -/ w1 : Matrix (Fin (4 * d)) (Fin d) ℝ
  /-- Second MLP layer `W_2`. -/ w2 : Matrix (Fin d) (Fin (4 * d)) ℝ
  /-- Hadamard-gating MLP layer `W_3` (`eq:mlp`). -/ w3 : Matrix (Fin (4 * d)) (Fin d) ℝ
  /-- Final classification head `W_ℓ`. -/ wL : Matrix (Fin S) (Fin d) ℝ

section MambaVocab
variable {S d e N w : ℕ} (θ : MambaVocabParams S d e N w)
/-- Step size `Δ_t`. -/ noncomputable def mambaVocabDelta (x : ℕ → Fin S) (s : ℕ) : ℝ :=
  Real.log (1 + Real.exp (dotProduct θ.wDelta (θ.emb (x s)) + θ.delta))
lemma mambaVocabDelta_def (x : ℕ → Fin S) (s : ℕ) : mambaVocabDelta θ x s =
    Real.log (1 + Real.exp (dotProduct θ.wDelta (θ.emb (x s)) + θ.delta)) := by rfl
/-- Decay `a_t`. -/ noncomputable def mambaVocabDecay (x : ℕ → Fin S) (s : ℕ) : ℝ :=
  Real.exp (-θ.aParam * mambaVocabDelta θ x s)
lemma mambaVocabDecay_def (x : ℕ → Fin S) (s : ℕ) :
    mambaVocabDecay θ x s = Real.exp (-θ.aParam * mambaVocabDelta θ x s) := by rfl
/-- Selective input `x̃_t` (with ReLU). -/ noncomputable def mambaVocabXTilde (x : ℕ → Fin S)
    (s : ℕ) : Fin (e * d) → ℝ := fun i ↦ mambaVocabDelta θ x s *
      NeuralNetwork.relu (causalConv θ.convX (fun τ ↦ θ.wX.mulVec (θ.emb (x τ))) s i)
lemma mambaVocabXTilde_def (x : ℕ → Fin S) (s : ℕ) : mambaVocabXTilde θ x s = fun i ↦
    mambaVocabDelta θ x s *
      NeuralNetwork.relu (causalConv θ.convX (fun τ ↦ θ.wX.mulVec (θ.emb (x τ))) s i) := by rfl
/-- Selective vector `b_t` (with ReLU). -/ def mambaVocabB (x : ℕ → Fin S) (s : ℕ) : Fin N → ℝ :=
  fun i ↦ NeuralNetwork.relu (causalConv θ.convB (fun τ ↦ θ.wB.mulVec (θ.emb (x τ))) s i)
lemma mambaVocabB_def (x : ℕ → Fin S) (s : ℕ) : mambaVocabB θ x s = fun i ↦
    NeuralNetwork.relu (causalConv θ.convB (fun τ ↦ θ.wB.mulVec (θ.emb (x τ))) s i) := by rfl
/-- Selective vector `c_t` (with ReLU). -/ def mambaVocabC (x : ℕ → Fin S) (s : ℕ) : Fin N → ℝ :=
  fun i ↦ NeuralNetwork.relu (causalConv θ.convC (fun τ ↦ θ.wC.mulVec (θ.emb (x τ))) s i)
lemma mambaVocabC_def (x : ℕ → Fin S) (s : ℕ) : mambaVocabC θ x s = fun i ↦
    NeuralNetwork.relu (causalConv θ.convC (fun τ ↦ θ.wC.mulVec (θ.emb (x τ))) s i) := by rfl
/-- Hidden state `H_t` (`H_0 = 0`). -/ noncomputable def mambaVocabState (x : ℕ → Fin S) :
    ℕ → Matrix (Fin (e * d)) (Fin N) ℝ
  | 0 => 0 | s + 1 => mambaVocabDecay θ x s • mambaVocabState x s +
      Matrix.vecMulVec (mambaVocabXTilde θ x s) (mambaVocabB θ x s)
@[simp] lemma mambaVocabState_zero (x : ℕ → Fin S) : mambaVocabState θ x 0 = 0 := by rfl
@[simp] lemma mambaVocabState_succ (x : ℕ → Fin S) (s : ℕ) : mambaVocabState θ x (s + 1) =
    mambaVocabDecay θ x s • mambaVocabState θ x s +
      Matrix.vecMulVec (mambaVocabXTilde θ x s) (mambaVocabB θ x s) := by rfl
/-- Block output `o_t`. -/ noncomputable def mambaVocabBlockOutput (x : ℕ → Fin S) :
    ℕ → Fin d → ℝ
  | 0 => 0 | s + 1 => θ.wO.mulVec fun i ↦
      (mambaVocabState θ x (s + 1)).mulVec (mambaVocabC θ x s) i *
        NeuralNetwork.relu ((θ.wZ.mulVec (θ.emb (x s))) i)
@[simp] lemma mambaVocabBlockOutput_zero (x : ℕ → Fin S) :
    mambaVocabBlockOutput θ x 0 = 0 := by rfl
lemma mambaVocabBlockOutput_succ (x : ℕ → Fin S) (s : ℕ) :
    mambaVocabBlockOutput θ x (s + 1) = θ.wO.mulVec fun i ↦
      (mambaVocabState θ x (s + 1)).mulVec (mambaVocabC θ x s) i *
        NeuralNetwork.relu ((θ.wZ.mulVec (θ.emb (x s))) i) := by rfl
/-- Logits `W_ℓ v_t` with Hadamard-gated MLP (`eq:mlp`). -/ noncomputable def mambaVocabLogit
    (x : ℕ → Fin S) : ℕ → Fin S → ℝ
  | 0 => 0 | s + 1 => let u := θ.emb (x s) + mambaVocabBlockOutput θ x (s + 1)
    θ.wL.mulVec (u + θ.w2.mulVec fun i ↦ NeuralNetwork.relu ((θ.w1.mulVec u) i) * (θ.w3.mulVec u) i)
@[simp] lemma mambaVocabLogit_zero (x : ℕ → Fin S) : mambaVocabLogit θ x 0 = 0 := by rfl
lemma mambaVocabLogit_succ (x : ℕ → Fin S) (s : ℕ) : mambaVocabLogit θ x (s + 1) =
    let u := θ.emb (x s) + mambaVocabBlockOutput θ x (s + 1)
    θ.wL.mulVec (u + θ.w2.mulVec
      fun i ↦ NeuralNetwork.relu ((θ.w1.mulVec u) i) * (θ.w3.mulVec u) i) := by rfl
/-- Softmax next-token prediction (`eq:prediction`). -/ noncomputable def mambaVocabLMProb
    (x : ℕ → Fin S) (t : ℕ) (j : Fin S) : ℝ :=
  InformationTheory.softmax (mambaVocabLogit θ x t) j
lemma mambaVocabLMProb_def (x : ℕ → Fin S) (t : ℕ) (j : Fin S) :
    mambaVocabLMProb θ x t j = InformationTheory.softmax (mambaVocabLogit θ x t) j := by rfl
lemma mambaVocabLMProb_pos (x : ℕ → Fin S) (t : ℕ) (j : Fin S) :
    0 < mambaVocabLMProb θ x t j := by
  have : Nonempty (Fin S) := ⟨j⟩; exact InformationTheory.softmax_pos _ _
lemma mambaVocabLMProb_sum (hS : 0 < S) (x : ℕ → Fin S) (t : ℕ) :
    ∑ j : Fin S, mambaVocabLMProb θ x t j = 1 := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  simpa [mambaVocabLMProb_def] using InformationTheory.sum_softmax (mambaVocabLogit θ x t)
lemma mambaVocabState_eq_of_prefix_eq {x x' : ℕ → Fin S} (t : ℕ) (h : ∀ i < t, x i = x' i) :
    mambaVocabState θ x t = mambaVocabState θ x' t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hdel : mambaVocabDelta θ x s = mambaVocabDelta θ x' s := by
      simp [mambaVocabDelta_def, h s (Nat.lt_succ_self s)]
    rw [mambaVocabState_succ, mambaVocabState_succ, ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
      mambaVocabDecay_def, mambaVocabDecay_def, hdel,
      show mambaVocabXTilde θ x s = mambaVocabXTilde θ x' s from funext fun i ↦ by
        rw [mambaVocabXTilde_def, mambaVocabXTilde_def, hdel]; dsimp only
        rw [congrFun (causalConv_emb_eq θ.emb θ.wX θ.convX h) i],
      show mambaVocabB θ x s = mambaVocabB θ x' s from funext fun i ↦ by
        rw [mambaVocabB_def, mambaVocabB_def]; dsimp only
        rw [congrFun (causalConv_emb_eq θ.emb θ.wB θ.convB h) i]]
lemma mambaVocabBlockOutput_eq_of_prefix_eq {x x' : ℕ → Fin S} {t : ℕ}
    (h : ∀ i < t, x i = x' i) : mambaVocabBlockOutput θ x t = mambaVocabBlockOutput θ x' t := by
  cases t with
  | zero => rfl
  | succ s => rw [mambaVocabBlockOutput_succ, mambaVocabBlockOutput_succ,
      mambaVocabState_eq_of_prefix_eq θ (s + 1) h, h s (Nat.lt_succ_self s),
      show mambaVocabC θ x s = mambaVocabC θ x' s from funext fun i ↦ by
        rw [mambaVocabC_def, mambaVocabC_def]; dsimp only
        rw [congrFun (causalConv_emb_eq θ.emb θ.wC θ.convC h) i]]
lemma mambaVocabLogit_eq_of_prefix_eq {x x' : ℕ → Fin S} {t : ℕ} (h : ∀ i < t, x i = x' i) :
    mambaVocabLogit θ x t = mambaVocabLogit θ x' t := by
  cases t with
  | zero => rfl
  | succ s => rw [mambaVocabLogit_succ, mambaVocabLogit_succ,
      mambaVocabBlockOutput_eq_of_prefix_eq θ h, h s (Nat.lt_succ_self s)]
lemma mambaVocabLMProb_eq_of_prefix_eq {x x' : ℕ → Fin S} {t : ℕ} (h : ∀ i < t, x i = x' i) :
    mambaVocabLMProb θ x t = mambaVocabLMProb θ x' t := funext fun _ ↦ by
  rw [mambaVocabLMProb_def, mambaVocabLMProb_def, mambaVocabLogit_eq_of_prefix_eq θ h]
end MambaVocab
/-- Concrete non-degenerate `MambaVocabParams S S 1 S 2` with one-hot embeddings. -/
noncomputable def nondegenerateMambaVocabParams (S : ℕ) : MambaVocabParams S S 1 S 2 where
  emb := fun j i ↦ if i = j then 1 else 0; wO := diagOne; wZ := diagOne; aParam := 1
  wDelta := fun _ ↦ 1; delta := 0; wX := diagOne; wB := 1; wC := 1
  convX := fun _ ℓ ↦ if ℓ.1 = 0 then 1 else 1 / 2; convB := fun _ _ ↦ 1; convC := fun _ _ ↦ 1
  w1 := diagOne; w2 := diagOne; w3 := diagOne; wL := 1
lemma nondegenerateMambaVocabParams_emb_injective (S : ℕ) :
    Function.Injective (nondegenerateMambaVocabParams S).emb := by
  intro j₁ j₂ h; have hj := congrFun h j₁; dsimp [nondegenerateMambaVocabParams] at hj
  simp only [↓reduceIte] at hj; by_contra hne; simp only [hne, ↓reduceIte] at hj; norm_num at hj
lemma nondegenerateMambaVocabParams_prob_sum {S : ℕ} (hS : 0 < S) (x : ℕ → Fin S) (t : ℕ) :
    ∑ j : Fin S, mambaVocabLMProb (nondegenerateMambaVocabParams S) x t j = 1 :=
  mambaVocabLMProb_sum _ hS _ _

/-! ### General `Fin S` `MambaZero` architecture -/

/-- Simplified `MambaZero` parameters over alphabet `Fin S` (`theory.tex:13-33`). -/
structure MambaZeroVocabParams (S d e N w : ℕ) where
  /-- Token embedding table `e_j ∈ ℝ^d`. -/ emb : Fin S → Fin d → ℝ
  /-- Output projection `W_o`. -/ wO : Matrix (Fin d) (Fin (e * d)) ℝ
  /-- Decay scale parameter `a ≥ 0`. -/ aParam : ℝ
  /-- Step-size projection `w_Δ`. -/ wDelta : Fin d → ℝ
  /-- Step-size bias `δ`. -/ delta : ℝ
  /-- Input projection `W_X`. -/ wX : Matrix (Fin (e * d)) (Fin d) ℝ
  /-- Input projection `W_B`. -/ wB : Matrix (Fin N) (Fin d) ℝ
  /-- Input projection `W_C`. -/ wC : Matrix (Fin N) (Fin d) ℝ
  /-- Depthwise kernel `conv_X`. -/ convX : Fin (e * d) → Fin w → ℝ
  /-- Depthwise kernel `conv_B`. -/ convB : Fin N → Fin w → ℝ
  /-- Depthwise kernel `conv_C`. -/ convC : Fin N → Fin w → ℝ
  /-- Final classification head `W_ℓ`. -/ wL : Matrix (Fin S) (Fin d) ℝ

section MambaZeroVocab
variable {S d e N w : ℕ} (θ : MambaZeroVocabParams S d e N w)
/-- Step size `Δ_t`. -/ noncomputable def mambaZeroVocabDelta (x : ℕ → Fin S) (s : ℕ) : ℝ :=
  Real.log (1 + Real.exp (dotProduct θ.wDelta (θ.emb (x s)) + θ.delta))
lemma mambaZeroVocabDelta_def (x : ℕ → Fin S) (s : ℕ) : mambaZeroVocabDelta θ x s =
    Real.log (1 + Real.exp (dotProduct θ.wDelta (θ.emb (x s)) + θ.delta)) := by rfl
/-- Decay `a_t`. -/ noncomputable def mambaZeroVocabDecay (x : ℕ → Fin S) (s : ℕ) : ℝ :=
  Real.exp (-θ.aParam * mambaZeroVocabDelta θ x s)
lemma mambaZeroVocabDecay_def (x : ℕ → Fin S) (s : ℕ) :
    mambaZeroVocabDecay θ x s = Real.exp (-θ.aParam * mambaZeroVocabDelta θ x s) := by rfl
/-- Selective input `x̃_t` (no ReLU). -/ noncomputable def mambaZeroVocabXTilde (x : ℕ → Fin S)
    (s : ℕ) : Fin (e * d) → ℝ := fun i ↦ mambaZeroVocabDelta θ x s *
      causalConv θ.convX (fun τ ↦ θ.wX.mulVec (θ.emb (x τ))) s i
lemma mambaZeroVocabXTilde_def (x : ℕ → Fin S) (s : ℕ) : mambaZeroVocabXTilde θ x s = fun i ↦
    mambaZeroVocabDelta θ x s * causalConv θ.convX (fun τ ↦ θ.wX.mulVec (θ.emb (x τ))) s i :=
  by rfl
/-- Selective vector `b_t` (no ReLU). -/ def mambaZeroVocabB (x : ℕ → Fin S) (s : ℕ) : Fin N → ℝ :=
  causalConv θ.convB (fun τ ↦ θ.wB.mulVec (θ.emb (x τ))) s
lemma mambaZeroVocabB_def (x : ℕ → Fin S) (s : ℕ) :
    mambaZeroVocabB θ x s = causalConv θ.convB (fun τ ↦ θ.wB.mulVec (θ.emb (x τ))) s := by rfl
/-- Selective vector `c_t` (no ReLU). -/ def mambaZeroVocabC (x : ℕ → Fin S) (s : ℕ) : Fin N → ℝ :=
  causalConv θ.convC (fun τ ↦ θ.wC.mulVec (θ.emb (x τ))) s
lemma mambaZeroVocabC_def (x : ℕ → Fin S) (s : ℕ) :
    mambaZeroVocabC θ x s = causalConv θ.convC (fun τ ↦ θ.wC.mulVec (θ.emb (x τ))) s := by rfl
/-- Hidden state `H_t` (`H_0 = 0`). -/ noncomputable def mambaZeroVocabState (x : ℕ → Fin S) :
    ℕ → Matrix (Fin (e * d)) (Fin N) ℝ
  | 0 => 0 | s + 1 => mambaZeroVocabDecay θ x s • mambaZeroVocabState x s +
      Matrix.vecMulVec (mambaZeroVocabXTilde θ x s) (mambaZeroVocabB θ x s)
@[simp] lemma mambaZeroVocabState_zero (x : ℕ → Fin S) : mambaZeroVocabState θ x 0 = 0 := by rfl
@[simp] lemma mambaZeroVocabState_succ (x : ℕ → Fin S) (s : ℕ) : mambaZeroVocabState θ x (s + 1) =
    mambaZeroVocabDecay θ x s • mambaZeroVocabState θ x s +
      Matrix.vecMulVec (mambaZeroVocabXTilde θ x s) (mambaZeroVocabB θ x s) := by rfl
/-- Block output `o_t`. -/ noncomputable def mambaZeroVocabOutput (x : ℕ → Fin S) : ℕ → Fin d → ℝ
  | 0 => 0 | s + 1 => θ.wO.mulVec ((mambaZeroVocabState θ x (s + 1)).mulVec (mambaZeroVocabC θ x s))
@[simp] lemma mambaZeroVocabOutput_zero (x : ℕ → Fin S) : mambaZeroVocabOutput θ x 0 = 0 := by rfl
lemma mambaZeroVocabOutput_succ (x : ℕ → Fin S) (s : ℕ) : mambaZeroVocabOutput θ x (s + 1) =
    θ.wO.mulVec ((mambaZeroVocabState θ x (s + 1)).mulVec (mambaZeroVocabC θ x s)) := by rfl
/-- Logits `W_ℓ (x_t + o_t)`. -/ noncomputable def mambaZeroVocabLogit (x : ℕ → Fin S) :
    ℕ → Fin S → ℝ
  | 0 => 0 | s + 1 => θ.wL.mulVec (θ.emb (x s) + mambaZeroVocabOutput θ x (s + 1))
@[simp] lemma mambaZeroVocabLogit_zero (x : ℕ → Fin S) : mambaZeroVocabLogit θ x 0 = 0 := by rfl
lemma mambaZeroVocabLogit_succ (x : ℕ → Fin S) (s : ℕ) : mambaZeroVocabLogit θ x (s + 1) =
    θ.wL.mulVec (θ.emb (x s) + mambaZeroVocabOutput θ x (s + 1)) := by rfl
/-- `L_1`-normalized next-token prediction. -/ noncomputable def mambaZeroVocabProb
    (x : ℕ → Fin S) (t : ℕ) (j : Fin S) : ℝ :=
  mambaZeroVocabLogit θ x t j / ∑ i : Fin S, |mambaZeroVocabLogit θ x t i|
lemma mambaZeroVocabProb_def (x : ℕ → Fin S) (t : ℕ) (j : Fin S) : mambaZeroVocabProb θ x t j =
    mambaZeroVocabLogit θ x t j / ∑ i : Fin S, |mambaZeroVocabLogit θ x t i| := by rfl
lemma mambaZeroVocabProb_pos (x : ℕ → Fin S) {t : ℕ}
    (hpos : ∀ i : Fin S, 0 < mambaZeroVocabLogit θ x t i) (j : Fin S) :
    0 < mambaZeroVocabProb θ x t j := by
  rw [mambaZeroVocabProb_def]; exact div_pos (hpos j)
    (Finset.sum_pos (fun i _ ↦ abs_pos.mpr (ne_of_gt (hpos i))) ⟨j, Finset.mem_univ j⟩)
lemma mambaZeroVocabProb_sum (hS : 0 < S) (x : ℕ → Fin S) {t : ℕ}
    (hpos : ∀ i : Fin S, 0 < mambaZeroVocabLogit θ x t i) :
    ∑ j : Fin S, mambaZeroVocabProb θ x t j = 1 := by
  simp_rw [mambaZeroVocabProb_def, ← Finset.sum_div]
  rw [Finset.sum_congr rfl fun i _ ↦ abs_of_pos (hpos i)]
  exact div_self (ne_of_gt (Finset.sum_pos (fun i _ ↦ hpos i) ⟨⟨0, hS⟩, Finset.mem_univ _⟩))
lemma mambaZeroVocabState_eq_of_prefix_eq {x x' : ℕ → Fin S} (t : ℕ) (h : ∀ i < t, x i = x' i) :
    mambaZeroVocabState θ x t = mambaZeroVocabState θ x' t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hdel : mambaZeroVocabDelta θ x s = mambaZeroVocabDelta θ x' s := by
      simp [mambaZeroVocabDelta_def, h s (Nat.lt_succ_self s)]
    rw [mambaZeroVocabState_succ, mambaZeroVocabState_succ,
      ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)), mambaZeroVocabDecay_def,
      mambaZeroVocabDecay_def, hdel,
      show mambaZeroVocabXTilde θ x s = mambaZeroVocabXTilde θ x' s from funext fun i ↦ by
        rw [mambaZeroVocabXTilde_def, mambaZeroVocabXTilde_def, hdel]; dsimp only
        rw [congrFun (causalConv_emb_eq θ.emb θ.wX θ.convX h) i],
      show mambaZeroVocabB θ x s = mambaZeroVocabB θ x' s from by
        rw [mambaZeroVocabB_def, mambaZeroVocabB_def]; exact causalConv_emb_eq θ.emb θ.wB θ.convB h]
lemma mambaZeroVocabLogit_eq_of_prefix_eq {x x' : ℕ → Fin S} {t : ℕ} (h : ∀ i < t, x i = x' i) :
    mambaZeroVocabLogit θ x t = mambaZeroVocabLogit θ x' t := by
  cases t with
  | zero => rfl
  | succ s => rw [mambaZeroVocabLogit_succ, mambaZeroVocabLogit_succ, mambaZeroVocabOutput_succ,
      mambaZeroVocabOutput_succ, mambaZeroVocabState_eq_of_prefix_eq θ (s + 1) h,
      h s (Nat.lt_succ_self s), show mambaZeroVocabC θ x s = mambaZeroVocabC θ x' s from by
        rw [mambaZeroVocabC_def, mambaZeroVocabC_def]; exact causalConv_emb_eq θ.emb θ.wC θ.convC h]
lemma mambaZeroVocabProb_eq_of_prefix_eq {x x' : ℕ → Fin S} {t : ℕ} (h : ∀ i < t, x i = x' i) :
    mambaZeroVocabProb θ x t = mambaZeroVocabProb θ x' t := funext fun _ ↦ by
  rw [mambaZeroVocabProb_def, mambaZeroVocabProb_def, mambaZeroVocabLogit_eq_of_prefix_eq θ h]
end MambaZeroVocab

/-! ### Binary `Bool ↔ Fin 2` bridge -/

/-- Canonical embedding `Bool → Fin 2`. -/ @[expose] def boolToFin2 (b : Bool) : Fin 2 :=
  if b then 1 else 0
/-- Canonical inverse `Fin 2 → Bool`. -/ @[expose] def fin2ToBool (j : Fin 2) : Bool :=
  decide (j.1 = 1)
@[simp] lemma fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by cases b <;> rfl
@[simp] lemma boolToFin2_fin2ToBool (j : Fin 2) : boolToFin2 (fin2ToBool j) = j := by
  fin_cases j <;> rfl
lemma boolToFin2_injective : Function.Injective boolToFin2 :=
  Function.LeftInverse.injective fin2ToBool_boolToFin2
section BinaryBridge
variable {d e N w : ℕ} (θ : MambaZeroVocabParams 2 d e N w)
/-- Restrict an `S = 2` `MambaZeroVocabParams` parameter tuple to binary `MambaZeroParams`. -/
@[expose] def toMambaZeroParams : MambaZeroParams d e N w where
  emb0 := θ.emb 0; emb1 := θ.emb 1; wO := θ.wO; aParam := θ.aParam; wDelta := θ.wDelta
  delta := θ.delta; wX := θ.wX; wB := θ.wB; wC := θ.wC; convX := θ.convX; convB := θ.convB
  convC := θ.convC; wL := θ.wL
private lemma mambaTokenEmb_toMambaZeroParams (x : ℕ → Bool) (s : ℕ) :
    mambaTokenEmb (toMambaZeroParams θ).emb0 (toMambaZeroParams θ).emb1 x s =
      θ.emb (boolToFin2 (x s)) := by cases hx : x s <;> simp [toMambaZeroParams, boolToFin2, hx]
private lemma mambaZeroState_toMambaZeroParams (x : ℕ → Bool) (t : ℕ) :
    mambaZeroState (toMambaZeroParams θ) x t = mambaZeroVocabState θ (boolToFin2 ∘ x) t := by
  induction t with
  | zero => rw [mambaZeroState_zero, mambaZeroVocabState_zero]
  | succ s ih =>
    have hdel : mambaZeroDelta (toMambaZeroParams θ) x s =
        mambaZeroVocabDelta θ (boolToFin2 ∘ x) s := by
      rw [mambaZeroDelta_def, mambaZeroVocabDelta_def, mambaTokenEmb_toMambaZeroParams]; rfl
    rw [mambaZeroState_succ, mambaZeroVocabState_succ, ih, mambaZeroDecay_def,
      mambaZeroVocabDecay_def, hdel, show mambaZeroXTilde (toMambaZeroParams θ) x s =
        mambaZeroVocabXTilde θ (boolToFin2 ∘ x) s from funext fun _ ↦ by
        rw [mambaZeroXTilde_def, mambaZeroVocabXTilde_def, hdel]
        simp_rw [mambaTokenEmb_toMambaZeroParams]; rfl,
      show mambaZeroB (toMambaZeroParams θ) x s = mambaZeroVocabB θ (boolToFin2 ∘ x) s from by
        rw [mambaZeroB_def, mambaZeroVocabB_def]; simp_rw [mambaTokenEmb_toMambaZeroParams]; rfl]
    rfl
lemma mambaZeroLogit_toMambaZeroParams (x : ℕ → Bool) (t : ℕ) :
    mambaZeroLogit (toMambaZeroParams θ) x t =
      mambaZeroVocabLogit θ (fun i ↦ boolToFin2 (x i)) t := by
  cases t with
  | zero => rw [mambaZeroLogit_zero, mambaZeroVocabLogit_zero]
  | succ s =>
    rw [mambaZeroLogit_succ, mambaZeroVocabLogit_succ, mambaZeroOutput_succ,
      mambaZeroVocabOutput_succ, mambaZeroState_toMambaZeroParams, mambaTokenEmb_toMambaZeroParams,
      show mambaZeroC (toMambaZeroParams θ) x s = mambaZeroVocabC θ (boolToFin2 ∘ x) s from by
        rw [mambaZeroC_def, mambaZeroVocabC_def]; simp_rw [mambaTokenEmb_toMambaZeroParams]; rfl]
    rfl
lemma mambaZeroProb_toMambaZeroParams (x : ℕ → Bool) (t : ℕ) (b : Bool) :
    mambaZeroProb (toMambaZeroParams θ) x t b =
      mambaZeroVocabProb θ (fun i ↦ boolToFin2 (x i)) t (boolToFin2 b) := by
  rw [mambaZeroProb_def, mambaZeroVocabProb_def, mambaZeroLogit_toMambaZeroParams,
    Fin.sum_univ_two]; rfl
end BinaryBridge
lemma vocabLaplacianProb_two_eq_laplacianProb (k t : ℕ) (hk : k ≤ t) (β : ℝ)
    (x : Fin t → Bool) (b : Bool) :
    vocabLaplacianProb 2 k t hk β (fun i ↦ boolToFin2 (x i)) (boolToFin2 b) =
      laplacianProb k t hk β x b := by
  have hctx : ∀ (u : Fin k → Bool) (c : Bool), vocabTransitionCount 2 k t (boolToFin2 ∘ x)
      (boolToFin2 ∘ u) (boolToFin2 c) = transitionCount k t x u c := fun u c ↦ by
    rw [vocabTransitionCount_def, transitionCount_def]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine exists_congr fun h ↦ and_congr ?_ boolToFin2_injective.eq_iff
    exact ⟨fun hc ↦ funext fun j ↦ boolToFin2_injective (by
        simpa only [vocabContextAt_apply, contextAt_apply,
          Function.comp_apply] using congrFun hc j),
      fun hc ↦ funext fun j ↦ by
        rw [vocabContextAt_apply, Function.comp_apply, Function.comp_apply,
          ← contextAt_apply k t x i.1 h i.2 j, hc]⟩
  have hlast : vocabLastContext 2 k t hk (boolToFin2 ∘ x) = boolToFin2 ∘ lastContext k t hk x :=
    funext fun j ↦ by rw [vocabLastContext_apply, Function.comp_apply, Function.comp_apply,
      lastContext_apply]
  rw [vocabLaplacianProb_def, laplacianProb_def]; change (_ + β) / (_ + _) = _
  rw [show (fun i ↦ boolToFin2 (x i)) = boolToFin2 ∘ x from rfl, hlast, hctx, vocabContextCount_def,
    Fin.sum_univ_two, contextCount_def, show (0 : Fin 2) = boolToFin2 false from rfl,
    show (1 : Fin 2) = boolToFin2 true from rfl, hctx _ false, hctx _ true]; norm_num

end Papers.arxiv_2502_10178
