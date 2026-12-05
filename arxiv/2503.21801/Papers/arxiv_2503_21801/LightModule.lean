module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Alex Lamb, John Langford,
   "Efficient Joint Prediction of Multiple Future Tokens", arXiv:2503.21801,
   https://arxiv.org/abs/2503.21801. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2503_21801.Objectives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Single-Layer Self-Attention `Fetch` Light Module

Formalization of Section 2.3 (Eqs. (3)–(5)) of Kwangjun Ahn, Alex Lamb, and John Langford,
*Efficient Joint Prediction of Multiple Future Tokens* (`arXiv:2503.21801`,
`main.tex:270-294`).

## Main definitions

* `Papers.arxiv_2503_21801.softmaxWeights` and `softmaxPMF`: softmax probability weights and
  induced `PMF` over a finite vocabulary.
* `Papers.arxiv_2503_21801.SelfAttentionLayer`: single-layer scaled dot-product self-attention
  with linear query, key, and value projections on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2503_21801.intermediateVec`: intermediate token-conditioned hidden vector
  `h^{(j)} = γ • h + Emb(x)` (`main.tex:277`, Eq. (3)).
* `Papers.arxiv_2503_21801.fetchLight`: single-layer self-attention `Fetch` module with skip
  connection `h + SelfAttn(h^{(0)}, ..., h^{(j)})` (`main.tex:283-284`, Eq. (4)).
* `Papers.arxiv_2503_21801.ntpLossLight`: adjusted single-vector self-attention next-token loss
  (`main.tex:290`, Eq. (5)).

## Main results

* `Papers.arxiv_2503_21801.SelfAttentionLayer.causalApply_eq_applyLast_prefix`: evaluating causal
  self-attention across the `(D + 1)`-vector sequence `(h^{(0)}, ..., h^{(D)})` simultaneously
  computes `SelfAttn(h^{(0)}, ..., h^{(j)})` for every `j = 0, ..., D`.
* `Papers.arxiv_2503_21801.SelfAttentionLayer.applyLast_single_eq_valueProj`: single-vector
  self-attention reduces identically to the linear value projection `valueProj`, independently of
  `queryProj`, `keyProj`, and `scale` (`main.tex:292`).
* `Papers.arxiv_2503_21801.ntpLossLight_eq_valueProj`: Eq. (5) reduces to evaluating `head` on
  `attn.valueProj (γ • h + Emb(x_{t-1}))` (`main.tex:290-292`).
-/

public section

namespace Papers.arxiv_2503_21801

open scoped BigOperators ENNReal RealInnerProductSpace

/-- Softmax probability weights over `Fin n` for real score vector `scores`. -/
noncomputable def softmaxWeights {n : ℕ} (scores : Fin n → ℝ) (r : Fin n) : ℝ :=
  Real.exp (scores r) / ∑ k : Fin n, Real.exp (scores k)

/-- The softmax denominator is strictly positive whenever `n > 0`. -/
private theorem sum_exp_pos {α : Type*} [Fintype α] [Nonempty α] (scores : α → ℝ) :
    0 < ∑ k : α, Real.exp (scores k) :=
  Finset.sum_pos (fun k _ ↦ Real.exp_pos (scores k)) Finset.univ_nonempty

/-- Every softmax weight is strictly positive when `n > 0`. -/
theorem softmaxWeights_pos {n : ℕ} [NeZero n] (scores : Fin n → ℝ) (r : Fin n) :
    0 < softmaxWeights scores r :=
  div_pos (Real.exp_pos (scores r)) (sum_exp_pos scores)

/-- Softmax weights over `Fin n` (`n > 0`) sum to `1`. -/
theorem sum_softmaxWeights_eq_one {n : ℕ} [NeZero n] (scores : Fin n → ℝ) :
    ∑ r : Fin n, softmaxWeights scores r = 1 := by
  unfold softmaxWeights
  rw [← Finset.sum_div, div_self (sum_exp_pos scores).ne']

/-- Softmax of a length-1 score vector is identically `1` (`main.tex:292`). -/
theorem softmaxWeights_fin_one (scores : Fin 1 → ℝ) :
    softmaxWeights scores 0 = 1 := by
  unfold softmaxWeights
  simp

/-- Softmax `PMF` over a finite nonempty vocabulary `V` given real logits `logits : V → ℝ`. -/
noncomputable def softmaxPMF {V : Type*} [Fintype V] [Nonempty V] (logits : V → ℝ) : PMF V :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (Real.exp (logits x) / ∑ k : V, Real.exp (logits k))) <| by
    have hZ : 0 < ∑ k : V, Real.exp (logits k) := sum_exp_pos logits
    have hnonneg : ∀ x : V, 0 ≤ Real.exp (logits x) / ∑ k : V, Real.exp (logits k) :=
      fun x ↦ div_nonneg (Real.exp_pos _).le hZ.le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnonneg x), ← Finset.sum_div, div_self hZ.ne',
      ENNReal.ofReal_one]

/-- Evaluation formula for `softmaxPMF`. -/
theorem softmaxPMF_apply {V : Type*} [Fintype V] [Nonempty V] (logits : V → ℝ) (x : V) :
    softmaxPMF logits x =
      ENNReal.ofReal (Real.exp (logits x) / ∑ k : V, Real.exp (logits k)) := by
  unfold softmaxPMF
  simp [PMF.ofFintype_apply]

/-- Every token lies in the support of `softmaxPMF logits`. -/
theorem mem_support_softmaxPMF {V : Type*} [Fintype V] [Nonempty V] (logits : V → ℝ) (x : V) :
    x ∈ (softmaxPMF logits).support := by
  rw [PMF.mem_support_iff, softmaxPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (Real.exp_pos (logits x)) (sum_exp_pos logits)

/-- Single-layer scaled dot-product self-attention with linear query, key, and value projections
on `EuclideanSpace ℝ (Fin d)` (`main.tex:273-293`). -/
@[ext]
structure SelfAttentionLayer (d dk : ℕ) where
  /-- Linear query projection `W_Q : ℝ^d → ℝ^{d_k}`. -/
  queryProj : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin dk)
  /-- Linear key projection `W_K : ℝ^d → ℝ^{d_k}`. -/
  keyProj : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin dk)
  /-- Linear value projection `W_V : ℝ^d → ℝ^d`. -/
  valueProj : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  /-- Dot-product attention score scaling factor (canonically `1 / √d_k`). -/
  scale : ℝ

/-- Causal self-attention output at position `i` of a sequence `xs : Fin n → ℝ^d`, attending over
the causal prefix `0 ≤ r ≤ i`. -/
noncomputable def SelfAttentionLayer.causalApply {d dk n : ℕ}
    (attn : SelfAttentionLayer d dk) (xs : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  let scores : Fin (i.1 + 1) → ℝ := fun r ↦
    attn.scale * inner ℝ (attn.queryProj (xs i)) (attn.keyProj (xs ⟨r.1, by omega⟩))
  ∑ r : Fin (i.1 + 1), softmaxWeights scores r • attn.valueProj (xs ⟨r.1, by omega⟩)

/-- Self-attention output at the final query position of a nonempty sequence
`(v_0, ..., v_m)` (`SelfAttn(h^{(0)}, ..., h^{(j)})` in Eq. (4), `main.tex:283-284`). -/
noncomputable def SelfAttentionLayer.applyLast {d dk m : ℕ}
    (attn : SelfAttentionLayer d dk) (xs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  attn.causalApply xs (Fin.last m)

/-- **Causal Prefix Sharing Identity**: evaluating `causalApply` at position `j` of the full
`(D + 1)`-token sequence `(v_0, ..., v_D)` is identical to `applyLast` on the prefix
`(v_0, ..., v_j)`. Thus a single causal self-attention pass of length `D + 1` computes all `D + 1`
outputs of Eq. (4) simultaneously. -/
theorem SelfAttentionLayer.causalApply_eq_applyLast_prefix {d dk D : ℕ}
    (attn : SelfAttentionLayer d dk) (xs : Fin (D + 1) → EuclideanSpace ℝ (Fin d))
    (j : Fin (D + 1)) :
    attn.causalApply xs j =
      attn.applyLast (fun r : Fin (j.1 + 1) ↦ xs ⟨r.1, by omega⟩) := by
  unfold SelfAttentionLayer.applyLast SelfAttentionLayer.causalApply
  rfl

/-- **Single-Vector Self-Attention Reduction** (`main.tex:292`): on a single vector `v`,
self-attention acts as a no-op on the attention weights (`softmax = [1]`) and reduces identically
to the linear value projection `attn.valueProj v`, independent of `queryProj`, `keyProj`, and
`scale`. -/
theorem SelfAttentionLayer.applyLast_single_eq_valueProj {d dk : ℕ}
    (attn : SelfAttentionLayer d dk) (v : EuclideanSpace ℝ (Fin d)) :
    attn.applyLast ![v] = attn.valueProj v := by
  unfold SelfAttentionLayer.applyLast SelfAttentionLayer.causalApply
  change ∑ r : Fin 1, softmaxWeights _ r • attn.valueProj (![v] ⟨r.1, by omega⟩) = attn.valueProj v
  rw [Fin.sum_univ_one, softmaxWeights_fin_one, one_smul]
  rfl

/-- Intermediate token-conditioned hidden vector `h^{(j)} = γ • h + Emb(x)` (`main.tex:277`,
Eq. (3)). -/
def intermediateVec {V : Type*} {d : ℕ} (gamma : ℝ)
    (emb : V → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)) (x : V) :
    EuclideanSpace ℝ (Fin d) :=
  gamma • h + emb x

/-- Concrete single-layer self-attention `Fetch` module with residual skip connection
`Fetch_{x_{t-1:t+j-1}}(h) = h + SelfAttn(h^{(0)}, ..., h^{(j)})` (`main.tex:283-284`, Eq. (4)). -/
noncomputable def fetchLight {V : Type*} {d dk : ℕ}
    (attn : SelfAttentionLayer d dk) (gamma : ℝ)
    (emb : V → EuclideanSpace ℝ (Fin d)) {j : ℕ}
    (h : EuclideanSpace ℝ (Fin d)) (tokens : Fin (j + 1) → V) :
    EuclideanSpace ℝ (Fin d) :=
  h + attn.applyLast (fun r ↦ intermediateVec gamma emb h (tokens r))

/-- Adjusted next-token prediction loss using single-vector self-attention
`L_NTP(x_t | h_{t-1}) = -log head(SelfAttn(h_{t-1}^{(0)}))[x_t]` (`main.tex:290`, Eq. (5)). -/
noncomputable def ntpLossLight {V : Type*} {d dk : ℕ}
    (attn : SelfAttentionLayer d dk) (gamma : ℝ)
    (emb : V → EuclideanSpace ℝ (Fin d))
    (head : EuclideanSpace ℝ (Fin d) → PMF V)
    (h : EuclideanSpace ℝ (Fin d)) (xPrev xTarget : V) : ℝ :=
  -Real.log (head (attn.applyLast ![intermediateVec gamma emb h xPrev]) xTarget).toReal

/-- At `j = 0`, `fetchLight` reduces to `h + W_V (γ • h + Emb(x_{t-1}))` (`main.tex:283-292`). -/
theorem fetchLight_zero_eq {V : Type*} {d dk : ℕ}
    (attn : SelfAttentionLayer d dk) (gamma : ℝ)
    (emb : V → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (xPrev : V) :
    fetchLight attn gamma emb h ![xPrev] =
      h + attn.valueProj (intermediateVec gamma emb h xPrev) := by
  unfold fetchLight
  have hfn : (fun r : Fin 1 ↦ intermediateVec gamma emb h (![xPrev] r)) =
      ![intermediateVec gamma emb h xPrev] := by
    funext r
    fin_cases r
    rfl
  rw [hfn, SelfAttentionLayer.applyLast_single_eq_valueProj]

/-- **Reduction of Eq. (5) to a Linear Value Projection** (`main.tex:290-292`): the adjusted
next-token prediction loss `ntpLossLight` reduces identically to evaluating `head` on the linear
value projection `attn.valueProj (γ • h + Emb(x_{t-1}))`. -/
theorem ntpLossLight_eq_valueProj {V : Type*} {d dk : ℕ}
    (attn : SelfAttentionLayer d dk) (gamma : ℝ)
    (emb : V → EuclideanSpace ℝ (Fin d))
    (head : EuclideanSpace ℝ (Fin d) → PMF V)
    (h : EuclideanSpace ℝ (Fin d)) (xPrev xTarget : V) :
    ntpLossLight attn gamma emb head h xPrev xTarget =
      ntpLoss (fun u ↦ head (attn.valueProj u)) (intermediateVec gamma emb h xPrev) xTarget := by
  rw [ntpLossLight, ntpLoss_apply, SelfAttentionLayer.applyLast_single_eq_valueProj]

/-- Package the concrete Section 2.3 light module (for a given previous token `xPrev`) into a
`JTPPredictor` whose `Fetch` prepends `xPrev` to the `i` teacher-forced tokens. -/
noncomputable def lightJTPPredictor {V : Type*} {d dk : ℕ}
    (attn : SelfAttentionLayer d dk) (gamma : ℝ)
    (emb : V → EuclideanSpace ℝ (Fin d))
    (head : EuclideanSpace ℝ (Fin d) → PMF V) (xPrev : V) :
    JTPPredictor V (EuclideanSpace ℝ (Fin d)) where
  ntpHead h := head (attn.applyLast ![intermediateVec gamma emb h xPrev])
  fetch _ h pref := fetchLight attn gamma emb h (Fin.cons xPrev pref)
  mtpHead := head

/-- Non-vacuity witness for `SelfAttentionLayer`, `softmaxPMF`, `fetchLight`, and
`ntpLossLight_eq_valueProj` on `ℝ²` (`d = 2, d_k = 2`) with nonzero projections and binary
vocabulary `Fin 2`. -/
theorem lightModule_nonvacuity_witness :
    ∃ (attn : SelfAttentionLayer 2 2)
      (emb : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2)),
      attn.valueProj ≠ 0 ∧
      attn.queryProj ≠ 0 ∧
      attn.applyLast ![intermediateVec 1 emb h 0] = attn.valueProj (h + emb 0) ∧
      ntpLossLight attn 1 emb (fun u ↦ softmaxPMF (fun k : Fin 2 ↦ u k)) h 0 1 =
        ntpLoss (fun u ↦ softmaxPMF (fun k : Fin 2 ↦ (attn.valueProj u) k)) (h + emb 0) 1 := by
  let id2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  let attn : SelfAttentionLayer 2 2 :=
    { queryProj := id2
      keyProj := id2
      valueProj := (2 : ℝ) • id2
      scale := (Real.sqrt 2)⁻¹ }
  let emb : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then (1 : ℝ) else 0)
  let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hid_ne : id2 ≠ 0 := by
    intro hzero
    have h1 := DFunLike.congr_fun hzero h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
    simp [id2, h] at h0
  have hval_ne : attn.valueProj ≠ 0 := by
    intro hzero
    have h1 := DFunLike.congr_fun hzero h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
    simp [attn, id2, h] at h0
  refine ⟨attn, emb, h, hval_ne, hid_ne, ?_, ?_⟩
  · rw [SelfAttentionLayer.applyLast_single_eq_valueProj, intermediateVec, one_smul]
  · rw [ntpLossLight_eq_valueProj, intermediateVec, one_smul]

end Papers.arxiv_2503_21801
