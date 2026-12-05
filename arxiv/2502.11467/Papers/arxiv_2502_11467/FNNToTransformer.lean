module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Takeshita, Masaaki Imaizumi,
   "Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction
   in Column-Size", arXiv:2502.11467 (v1), https://arxiv.org/abs/2502.11467. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11467.Transformer

/-!
# Realizing ReLU FNNs by Transformers (Lemma 5)

This module formalizes Section 5.1 Lemma 5 (`\label{lm5}`) and Appendix C (`\label{sec9.3}`) from
`arXiv:2502.11467v1` (*Approximation of Permutation Invariant Polynomials by Transformers:
Efficient Construction in Column-Size* by Naoki Takeshita and Masaaki Imaizumi): any ReLU
feed-forward neural network of width at most $N$ and depth $L \ge 1$ on non-negative inputs is
realized exactly by a single-head, pure-feed-forward Transformer network of width $2N$, depth $L$,
and bounded hidden dimensions ($r \le 2N$, $m \le 2N$).

## Main declarations

- `exists_transformerNetwork_of_reluFNN`
- `exists_transformerNetwork_of_reluFNN_width_le`

## Source correspondence

- Section 5.1 Lemma 5 (`\label{lm5}`, lines 525–528) and Appendix C (`\label{sec9.3}`,
  lines 987–1038) of `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Section 5.1 & Appendix C: Realizing ReLU FNNs by Transformers (Lemma 5) -/

/-- Embedding of $\mathbb{R}^N$ into the top $N$ coordinates of $\mathbb{R}^{2N}$ with zeros in the
bottom $N$ coordinates. -/
private def embedTop {N : ℕ} (u : Fin N → ℝ) : Fin (2 * N) → ℝ := padVec (2 * N) u

private theorem embedTop_lt {N : ℕ} (u : Fin N → ℝ) (i : Fin (2 * N)) (h : i.1 < N) :
    embedTop u i = u ⟨i.1, h⟩ := by simp [embedTop, h]

private theorem embedTop_ge {N : ℕ} (u : Fin N → ℝ) (i : Fin (2 * N)) (h : N ≤ i.1) :
    embedTop u i = 0 := by simp [embedTop, h]

private theorem padVec_two_mul_eq_embedTop {d₀ N : ℕ} (hd₀ : d₀ ≤ N) (x₀ : Fin d₀ → ℝ) :
    padVec (2 * N) x₀ = embedTop (padVec N x₀) := by
  ext i
  by_cases hi : i.1 < N
  · rw [embedTop_lt _ i hi]
    by_cases hd : i.1 < d₀
    · rw [padVec_apply_lt _ _ i hd, padVec_apply_lt _ _ ⟨i.1, hi⟩ hd]
    · have hge : d₀ ≤ i.1 := Nat.not_lt.mp hd
      rw [padVec_apply_ge _ _ i hge, padVec_apply_ge _ _ ⟨i.1, hi⟩ hge]
  · rw [embedTop_ge _ i (Nat.not_lt.mp hi)]
    exact padVec_apply_ge _ _ i (by omega)

/-- Padded $N \times N$ weight matrix for layer $t$ of a ReLU FNN. -/
private def padW {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (N t : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦
    if hi : i.1 < nn.dims (t + 1) then
      if hj : j.1 < nn.dims t then nn.W t ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else 0

/-- Padded length-$N$ bias vector for layer $t$ of a ReLU FNN. -/
private def padB {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (N t : ℕ) : Fin N → ℝ := padVec N (nn.b t)

private theorem sum_fin_of_le {m N : ℕ} (hm : m ≤ N) (f : Fin m → ℝ) :
    (∑ j : Fin N, if h : j.1 < m then f ⟨j.1, h⟩ else 0) = ∑ j : Fin m, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.1 < m)]
  have hzero :
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 < m),
        if h : j.1 < m then f ⟨j.1, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero (fun j hj ↦ ?_)
    rw [Finset.mem_filter] at hj; simp [hj.2]
  rw [hzero, add_zero]; symm
  refine Finset.sum_bij (fun (i : Fin m) _ ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : Fin N))
    ?_ ?_ ?_ ?_
  · intro i _; simp [i.2]
  · intro i₁ _ i₂ _ hEq; ext; exact congr_arg (fun x : Fin N ↦ x.1) hEq
  · intro j hj; rw [Finset.mem_filter] at hj; exact ⟨⟨j.1, hj.2⟩, Finset.mem_univ _, rfl⟩
  · intro i _; simp [i.2]

private theorem mulVec_padW_add_padB {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (N t : ℕ)
    (ht : nn.dims t ≤ N) (y : Fin (nn.dims t) → ℝ) :
    Matrix.mulVec (padW nn N t) (padVec N y) + padB nn N t =
      padVec N (Matrix.mulVec (nn.W t) y + nn.b t) := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, padB]
  by_cases hi : i.1 < nn.dims (t + 1)
  · rw [padVec_apply_lt _ _ i hi, padVec_apply_lt _ _ i hi]
    simp only [Pi.add_apply]; congr 1
    have hsum :
        (∑ j : Fin N, padW nn N t i j * padVec N y j) =
          ∑ j : Fin N, if hj : j.1 < nn.dims t then
            nn.W t ⟨i.1, hi⟩ ⟨j.1, hj⟩ * y ⟨j.1, hj⟩ else 0 := by
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      by_cases hj : j.1 < nn.dims t
      · simp [padW, hi, hj]
      · simp [padW, hi, hj, padVec_apply_ge _ _ j (Nat.not_lt.mp hj)]
    rw [hsum]
    exact sum_fin_of_le ht (fun k : Fin (nn.dims t) ↦ nn.W t ⟨i.1, hi⟩ k * y k)
  · have hge : nn.dims (t + 1) ≤ i.1 := Nat.not_lt.mp hi
    rw [padVec_apply_ge _ _ i hge, padVec_apply_ge _ _ i hge, add_zero]
    exact Finset.sum_eq_zero (fun j _ ↦ by simp [padW, hi])

private theorem vecRelu_padVec {d : ℕ} (N : ℕ) (z : Fin d → ℝ) :
    vecRelu (padVec N z) = padVec N (vecRelu z) := by
  ext i
  by_cases hi : i.1 < d
  · simp [hi]
  · have hge : d ≤ i.1 := Nat.not_lt.mp hi
    simp [padVec_apply_ge _ _ i hge]

private theorem sum_fin_two_mul {N : ℕ} (f : Fin (2 * N) → ℝ) :
    (∑ j : Fin (2 * N), f j) =
      (∑ j : Fin N, f ⟨j.1, by omega⟩) + (∑ j : Fin N, f ⟨j.1 + N, by omega⟩) := by
  have hcast : 2 * N = N + N := Nat.two_mul N
  let e : Fin (N + N) ≃ Fin (2 * N) := (Fin.castOrderIso hcast.symm).toEquiv
  rw [← e.sum_comp f, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  congr 1; ext; exact Nat.add_comm N j.1

private def stepW1 (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  fun i j ↦
    if i.1 < N then
      if j.1 < N then (if i.1 = j.1 then 1 else 0) else 0
    else
      if hj : j.1 < N then A ⟨i.1 - N, by omega⟩ ⟨j.1, hj⟩ else 0

private def stepW2 (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  fun i j ↦
    if hi : i.1 < N then
      if j.1 < N then (if i.1 = j.1 then -1 else 0) else B ⟨i.1, hi⟩ ⟨j.1 - N, by omega⟩
    else 0

private def stepB1 (N : ℕ) (c : Fin N → ℝ) : Fin (2 * N) → ℝ :=
  fun i ↦ if i.1 < N then 0 else c ⟨i.1 - N, by omega⟩

private def stepB2 (N : ℕ) (d : Fin N → ℝ) : Fin (2 * N) → ℝ :=
  fun i ↦ if hi : i.1 < N then d ⟨i.1, hi⟩ else 0

/-- A single width-$2N$ feed-forward layer with hidden dimension $r = 2N$ that replaces
`embedTop u` (for $u \ge 0$) with `embedTop (B * vecRelu (A * u + c) + d)`. -/
private def stepFF (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) (c d : Fin N → ℝ) :
    FeedForwardLayer (2 * N) where
  r := 2 * N
  W1 := stepW1 N A
  W2 := stepW2 N B
  b1 := stepB1 N c
  b2 := stepB2 N d

private theorem stepFF_evalCol_embedTop {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (c d : Fin N → ℝ) {u : Fin N → ℝ} (hu : VecNonneg u) :
    (stepFF N A B c d).evalCol (embedTop u) =
      embedTop (Matrix.mulVec B (vecRelu (Matrix.mulVec A u + c)) + d) := by
  rw [FeedForwardLayer.evalCol_def]
  change embedTop u +
      Matrix.mulVec (stepW2 N B) (vecRelu (Matrix.mulVec (stepW1 N A) (embedTop u) + stepB1 N c)) +
      stepB2 N d =
    embedTop (Matrix.mulVec B (vecRelu (Matrix.mulVec A u + c)) + d)
  have hW1_top : ∀ k : Fin N,
      vecRelu (Matrix.mulVec (stepW1 N A) (embedTop u) + stepB1 N c) ⟨k.1, by omega⟩ = u k := by
    intro k
    simp only [vecRelu_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [sum_fin_two_mul]
    have hsum1 :
        (∑ j : Fin N, stepW1 N A ⟨k.1, by omega⟩ ⟨j.1, by omega⟩ *
          embedTop u ⟨j.1, by omega⟩) = u k := by
      have hcongr :
          (∑ j : Fin N, stepW1 N A ⟨k.1, by omega⟩ ⟨j.1, by omega⟩ *
            embedTop u ⟨j.1, by omega⟩) =
          ∑ j : Fin N, (if k = j then u j else 0) := by
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        have hemb : embedTop u ⟨j.1, by omega⟩ = u j := embedTop_lt u ⟨j.1, by omega⟩ j.2
        rw [hemb]; simp only [stepW1, k.2, j.2, ↓reduceIte, Fin.ext_iff]
        split_ifs <;> ring
      rw [hcongr, Finset.sum_ite_eq]; simp
    have hsum2 :
        (∑ j : Fin N, stepW1 N A ⟨k.1, by omega⟩ ⟨j.1 + N, by omega⟩ *
          embedTop u ⟨j.1 + N, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hemb : embedTop u ⟨j.1 + N, by omega⟩ = 0 :=
        embedTop_ge u ⟨j.1 + N, by omega⟩ (Nat.le_add_left N j.1)
      rw [hemb, mul_zero]
    have hb1 : stepB1 N c ⟨k.1, by omega⟩ = 0 := by simp [stepB1, k.2]
    rw [hsum1, hsum2, hb1, add_zero, add_zero, relu_of_nonneg ((vecNonneg_def _).mp hu k)]
  have hW1_bot : ∀ k : Fin N,
      vecRelu (Matrix.mulVec (stepW1 N A) (embedTop u) + stepB1 N c)
        ⟨k.1 + N, by omega⟩ = vecRelu (Matrix.mulVec A u + c) k := by
    intro k
    have hkN : ¬ (k.1 + N < N) := by omega
    simp only [vecRelu_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [sum_fin_two_mul]
    have hsum1 :
        (∑ j : Fin N, stepW1 N A ⟨k.1 + N, by omega⟩ ⟨j.1, by omega⟩ *
          embedTop u ⟨j.1, by omega⟩) = ∑ j : Fin N, A k j * u j := by
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      have hemb : embedTop u ⟨j.1, by omega⟩ = u j := embedTop_lt u ⟨j.1, by omega⟩ j.2
      rw [hemb]; simp only [stepW1, hkN, j.2, ↓reduceIte, ↓reduceDIte]
      congr 2; ext; exact Nat.add_sub_cancel k.1 N
    have hsum2 :
        (∑ j : Fin N, stepW1 N A ⟨k.1 + N, by omega⟩ ⟨j.1 + N, by omega⟩ *
          embedTop u ⟨j.1 + N, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hemb : embedTop u ⟨j.1 + N, by omega⟩ = 0 :=
        embedTop_ge u ⟨j.1 + N, by omega⟩ (Nat.le_add_left N j.1)
      rw [hemb, mul_zero]
    have hb1 : stepB1 N c ⟨k.1 + N, by omega⟩ = c k := by
      simp only [stepB1, hkN, ↓reduceIte]
      congr 1; ext; exact Nat.add_sub_cancel k.1 N
    rw [hsum1, hsum2, hb1, add_zero]
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [sum_fin_two_mul]
  by_cases hi : i.1 < N
  · rw [embedTop_lt _ i hi, embedTop_lt _ i hi]
    have hsum1 :
        (∑ j : Fin N, stepW2 N B i ⟨j.1, by omega⟩ *
          vecRelu (Matrix.mulVec (stepW1 N A) (embedTop u) + stepB1 N c)
            ⟨j.1, by omega⟩) = - u ⟨i.1, hi⟩ := by
      have hcongr :
          (∑ j : Fin N, stepW2 N B i ⟨j.1, by omega⟩ *
            vecRelu (Matrix.mulVec (stepW1 N A) (embedTop u) + stepB1 N c)
              ⟨j.1, by omega⟩) =
          ∑ j : Fin N, (if (⟨i.1, hi⟩ : Fin N) = j then - u j else 0) := by
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [hW1_top j]
        simp only [stepW2, hi, j.2, ↓reduceDIte, ↓reduceIte, Fin.ext_iff]
        split_ifs <;> ring
      rw [hcongr, Finset.sum_ite_eq]; simp
    have hsum2 :
        (∑ j : Fin N, stepW2 N B i ⟨j.1 + N, by omega⟩ *
          vecRelu (Matrix.mulVec (stepW1 N A) (embedTop u) + stepB1 N c)
            ⟨j.1 + N, by omega⟩) =
          ∑ j : Fin N, B ⟨i.1, hi⟩ j * vecRelu (Matrix.mulVec A u + c) j := by
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [hW1_bot j]
      have hjN : ¬ (j.1 + N < N) := by omega
      simp only [stepW2, hi, hjN, ↓reduceDIte, ↓reduceIte]
      congr 2; ext; exact Nat.add_sub_cancel j.1 N
    have hb2 : stepB2 N d i = d ⟨i.1, hi⟩ := by simp [stepB2, hi]
    rw [hsum1, hsum2, hb2]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]; ring
  · have hge : N ≤ i.1 := Nat.not_lt.mp hi
    rw [embedTop_ge _ i hge, embedTop_ge _ i hge]
    have hsum1 :
        (∑ j : Fin N, stepW2 N B i ⟨j.1, by omega⟩ *
          vecRelu (Matrix.mulVec (stepW1 N A) (embedTop u) + stepB1 N c)
            ⟨j.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero (fun j _ ↦ by simp [stepW2, hi])
    have hsum2 :
        (∑ j : Fin N, stepW2 N B i ⟨j.1 + N, by omega⟩ *
          vecRelu (Matrix.mulVec (stepW1 N A) (embedTop u) + stepB1 N c)
            ⟨j.1 + N, by omega⟩) = 0 :=
      Finset.sum_eq_zero (fun j _ ↦ by simp [stepW2, hi])
    have hb2 : stepB2 N d i = 0 := by simp [stepB2, hi]
    rw [hsum1, hsum2, hb2]; ring

/-- The $t$-th hidden-layer transition block of width $2N$. -/
private def hiddenStepBlock {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (N t : ℕ) :
    TransformerBlock (2 * N) :=
  TransformerBlock.ofFF (stepFF N (padW nn N t) 1 (padB nn N t) 0)

/-- The final layer block of width $2N$, computing hidden layer $L$ inside `vecRelu` and applying
output weights $\boldsymbol{W}_L, \boldsymbol{b}_L$ in the second affine map. -/
private def finalStepBlock {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (N : ℕ) :
    TransformerBlock (2 * N) :=
  TransformerBlock.ofFF
    (stepFF N (padW nn N (L - 1)) (padW nn N L) (padB nn N (L - 1)) (padB nn N L))

private theorem hiddenStepBlock_evalCol {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (N t : ℕ)
    (ht : nn.dims t ≤ N) (x₀ : Fin d₀ → ℝ)
    (hnonneg : VecNonneg (padVec N (nn.hiddenLayer x₀ t))) :
    (hiddenStepBlock nn N t).ff.evalCol (embedTop (padVec N (nn.hiddenLayer x₀ t))) =
      embedTop (padVec N (nn.hiddenLayer x₀ (t + 1))) := by
  simp only [hiddenStepBlock, TransformerBlock.ofFF_ff]
  rw [stepFF_evalCol_embedTop _ _ _ _ hnonneg, Matrix.one_mulVec, add_zero,
    mulVec_padW_add_padB nn N t ht, vecRelu_padVec,
    ReLUFNN.hiddenLayer_succ, ReLUFNN.preActivation_def]

private theorem foldl_hiddenStepBlocks {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (N : ℕ)
    (hd₀ : d₀ ≤ N) (hdims : ∀ i ∈ Finset.Icc 1 L, nn.dims i ≤ N)
    (x₀ : Fin d₀ → ℝ) (hx₀ : VecNonneg x₀) :
    ∀ k ≤ L - 1,
      ((List.range k).map (hiddenStepBlock nn N)).foldl (fun y tb ↦ tb.ff.evalCol y)
        (embedTop (padVec N (nn.hiddenLayer x₀ 0))) =
      embedTop (padVec N (nn.hiddenLayer x₀ k)) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk)]
    have htk : nn.dims k ≤ N := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa [nn.dims_zero] using hd₀
      · exact hdims k (Finset.mem_Icc.mpr ⟨hkpos, by omega⟩)
    have hnonneg : VecNonneg (padVec N (nn.hiddenLayer x₀ k)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · refine padVec_nonneg N ((vecNonneg_def _).mpr (fun j ↦ ?_))
        simpa using (vecNonneg_def _).mp hx₀ (Fin.cast nn.dims_zero j)
      · exact padVec_nonneg N (nn.hiddenLayer_nonneg x₀ hkpos)
    exact hiddenStepBlock_evalCol nn N k htk x₀ hnonneg

/-- Any ReLU feed-forward neural network of depth $L \ge 1$ and layer dimensions at most $N$ can be
constructed by a single-head pure-feed-forward Transformer network of width $2N$, depth $L$, and
bounded hidden dimensions ($r \le 2N$, $m \le 2N$) on non-negative inputs. -/
theorem exists_transformerNetwork_of_reluFNN {d₀ L N : ℕ} (nn : ReLUFNN d₀ L)
    (hL : 0 < L) (hd₀ : d₀ ≤ N) (hdims : ∀ i ∈ Finset.Icc 1 L, nn.dims i ≤ N) :
    ∃ tf : TransformerNetwork (2 * N),
      tf.width = 2 * N ∧ tf.depth = L ∧ tf.IsSingleHead ∧ tf.IsPureFF ∧
      tf.HasBoundedHiddenDim ∧ tf.HasAtMostOneAttnLayer ∧
      ∀ (x₀ : Fin d₀ → ℝ), VecNonneg x₀ → ∀ (h₀ : 0 < 2 * N),
        tf.evalCol (padVec (2 * N) x₀) ⟨0, h₀⟩ = nn.eval x₀ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  let tf : TransformerNetwork (2 * N) :=
    { blocks := (List.range M).map (hiddenStepBlock nn N) ++ [finalStepBlock nn N] }
  have hPure : tf.IsPureFF := by
    rw [TransformerNetwork.isPureFF_def]
    intro tb htb
    simp only [tf, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at htb
    rcases htb with ⟨t, _, rfl⟩ | rfl
    · exact TransformerBlock.ofFF_attn _
    · exact TransformerBlock.ofFF_attn _
  have hDim : tf.HasBoundedHiddenDim := by
    rw [TransformerNetwork.hasBoundedHiddenDim_def]
    intro tb htb
    simp only [tf, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at htb
    rcases htb with ⟨t, _, rfl⟩ | rfl
    · simp only [hiddenStepBlock, TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn]
      exact ⟨le_rfl, AttentionLayer.id_m_le (2 * N)⟩
    · simp only [finalStepBlock, TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn]
      exact ⟨le_rfl, AttentionLayer.id_m_le (2 * N)⟩
  refine ⟨tf, TransformerNetwork.width_def _, by simp [TransformerNetwork.depth_def, tf],
    hPure.isSingleHead, hPure, hDim, hPure.hasAtMostOneAttnLayer, ?_⟩
  intro x₀ hx₀ h₀
  have hN : 0 < N := by omega
  have hinit : padVec N x₀ = padVec N (nn.hiddenLayer x₀ 0) := by
    ext i
    by_cases hi : i.1 < d₀
    · have hi' : i.1 < nn.dims 0 := by simpa [nn.dims_zero] using hi
      rw [padVec_apply_lt _ _ i hi, padVec_apply_lt _ _ i hi', ReLUFNN.hiddenLayer_zero]
      rfl
    · have hi' : ¬ (i.1 < nn.dims 0) := by simpa [nn.dims_zero] using hi
      rw [padVec_apply_ge _ _ i (Nat.not_lt.mp hi), padVec_apply_ge _ _ i (Nat.not_lt.mp hi')]
  rw [padVec_two_mul_eq_embedTop hd₀ x₀, hinit]
  rw [TransformerNetwork.evalCol_def]
  simp only [tf, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [foldl_hiddenStepBlocks nn N hd₀ hdims x₀ hx₀ M le_rfl]
  have htM : nn.dims M ≤ N := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · simpa [nn.dims_zero] using hd₀
    · exact hdims M (Finset.mem_Icc.mpr ⟨hpos, Nat.le_succ M⟩)
  have htL : nn.dims (M + 1) ≤ N := hdims (M + 1) (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)
  have hnonneg : VecNonneg (padVec N (nn.hiddenLayer x₀ M)) := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · refine padVec_nonneg N ((vecNonneg_def _).mpr (fun j ↦ ?_))
      simpa using (vecNonneg_def _).mp hx₀ (Fin.cast nn.dims_zero j)
    · exact padVec_nonneg N (nn.hiddenLayer_nonneg x₀ hpos)
  simp only [finalStepBlock, Nat.succ_sub_one, TransformerBlock.ofFF_ff]
  rw [stepFF_evalCol_embedTop _ _ _ _ hnonneg,
    mulVec_padW_add_padB nn N M htM, vecRelu_padVec]
  have hLayerL :
      vecRelu (Matrix.mulVec (nn.W M) (nn.hiddenLayer x₀ M) + nn.b M) =
        nn.hiddenLayer x₀ (M + 1) := by
    rw [ReLUFNN.hiddenLayer_succ, ReLUFNN.preActivation_def]
  rw [hLayerL, mulVec_padW_add_padB nn N (M + 1) htL (nn.hiddenLayer x₀ (M + 1))]
  rw [embedTop_lt _ ⟨0, h₀⟩ hN]
  have h0lt : (0 : ℕ) < nn.dims (M + 1 + 1) := by rw [nn.dims_last]; exact Nat.one_pos
  rw [padVec_apply_lt N (Matrix.mulVec (nn.W (M + 1)) (nn.hiddenLayer x₀ (M + 1)) + nn.b (M + 1))
    ⟨0, hN⟩ h0lt, ReLUFNN.eval_def, ReLUFNN.preActivation_def]
  rfl

/-- Version of `exists_transformerNetwork_of_reluFNN` phrased using `nn.width ≤ N`. -/
theorem exists_transformerNetwork_of_reluFNN_width_le {d₀ L N : ℕ} (nn : ReLUFNN d₀ L)
    (hL : 0 < L) (hd₀ : d₀ ≤ N) (hW : nn.width ≤ N) :
    ∃ tf : TransformerNetwork (2 * N),
      tf.width = 2 * N ∧ tf.depth = L ∧ tf.IsSingleHead ∧ tf.IsPureFF ∧
      tf.HasBoundedHiddenDim ∧ tf.HasAtMostOneAttnLayer ∧
      ∀ (x₀ : Fin d₀ → ℝ), VecNonneg x₀ → ∀ (h₀ : 0 < 2 * N),
        tf.evalCol (padVec (2 * N) x₀) ⟨0, h₀⟩ = nn.eval x₀ :=
  exists_transformerNetwork_of_reluFNN nn hL hd₀ (nn.width_le_iff.mp hW)

end Papers.arxiv_2502_11467

end
