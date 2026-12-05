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

public import Papers.arxiv_2502_11467.MonomialNetwork

/-!
# Rank-1 and Higher-Rank Monomial Column-Symmetric Transformer Networks

This module formalizes Section 6 Proposition 2 (`\label{prop2}`) and Section 7 Proposition 3
(`\label{prop3}`) of `arXiv:2502.11467v1` (*Approximation of Permutation Invariant Polynomials by
Transformers: Efficient Construction in Column-Size* by Naoki Takeshita and Masaaki Imaizumi)
using the bounded-hidden-dimension `MonomialNetwork`, `ParallelMulStage`, and `InPlaceStages`
constructions, in Lean with standard Lean axioms.

## Main declarations

- Section 6 Proposition 2 (`\label{prop2}`):
  - `exists_rankOne_monomialColSym_transformerNetwork` (general width $D \ge 12 s d^s N$)
  - `exists_rankOne_monomialColSym_transformerNetwork_width_eq` (exact width $D = 12 s d^s N$)
- Section 7 Proposition 3 (`\label{prop3}`):
  - `exists_higherRank_monomialColSym_transformerNetwork` (general width $D \ge 12 (2d)^s N$)
  - `exists_higherRank_monomialColSym_transformerNetwork_width_eq` (exact width $D = 12 (2d)^s N$)

## Source correspondence

- Section 4.2, Proposition 2 (`\label{prop2}`) and Proposition 3 (`\label{prop3}`), lines 392–462
  of `main.tex`.
- Section 6 (`\label{sec4.4}`), proof of Proposition 2, lines 579–653 of `main.tex`.
- Section 7 (`\label{sec5}`), proof of Proposition 3, lines 704–800 of `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Section 6 Proposition 2: Rank-1 Monomial Column-Symmetric Transformer Network -/

/-- There exists a single-head Transformer network $\mathrm{TF}_1$ of width $D \ge 12 s d^s N$,
depth at most $(s - 1)(L + 1) + 1$, bounded hidden dimensions ($r \le D$, $m \le D$), and at most
one non-identity attention layer whose $(n + 1)$-st output column on the zero-padded input matrix
$\mathrm{padMatrix}\ D\ \boldsymbol{X}$ leaves all unallocated rows at zero and simultaneously
approximates all rank-$1$ monomial column-symmetric polynomials $m_{\boldsymbol{p}}(\boldsymbol{X})$
of degree $1 \le |\boldsymbol{p}| \le s$ with error at most $n(|\boldsymbol{p}| - 1) N^{-L}$ on
$[0, 1]^{d \times n}$. -/
theorem exists_rankOne_monomialColSym_transformerNetwork {d n s N L D : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L)
    (hD : 12 * s * d ^ s * N ≤ D) :
    ∃ (tf₁ : TransformerNetwork D) (rowIdx : (Fin d → ℕ) → Fin D),
      Set.InjOn rowIdx (boundedMultiIndices d s) ∧
      tf₁.width = D ∧
      tf₁.depth ≤ (s - 1) * (L + 1) + 1 ∧
      tf₁.IsSingleHead ∧
      tf₁.HasBoundedHiddenDim ∧
      tf₁.HasAtMostOneAttnLayer ∧
      (∀ (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin D),
        i ∉ (boundedMultiIndices d s).image rowIdx →
        matrixCol (tf₁.eval (padMatrix D X)) (Fin.last n) i = 0) ∧
      ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        ∀ p ∈ boundedMultiIndices d s,
          matrixCol (tf₁.eval (padMatrix D X)) (Fin.last n) (rowIdx p) =
            approxMonomialColSymRankOne N L X p ∧
          (0 ≤ matrixCol (tf₁.eval (padMatrix D X)) (Fin.last n) (rowIdx p) ∧
            matrixCol (tf₁.eval (padMatrix D X)) (Fin.last n) (rowIdx p) ≤ (n : ℝ)) ∧
          |signedError
              (fun Y ↦ matrixCol (tf₁.eval (padMatrix D Y)) (Fin.last n) (rowIdx p))
              (monomialColSym (fun _ : Fin 1 ↦ p)) X| ≤
            (n : ℝ) * ((multiIndexDeg p - 1 : ℕ) : ℝ) * ((N : ℝ) ^ L)⁻¹ := by
  obtain ⟨tf₀, rowIdx, hInj, _, hDepth₀, hPure₀, hSingle₀, hDim₀, _, hZero₀, hNonImg₀, hEval₀⟩ :=
    exists_monomial_transformerNetwork hd hs hN hL hD
  let tfAttn : TransformerNetwork D :=
    { blocks := [TransformerBlock.ofAttn (AttentionLayer.colSum D (n + 1 : ℝ))] }
  have hSingleAttn : tfAttn.IsSingleHead := by
    rw [TransformerNetwork.isSingleHead_def]
    intro tb htb
    simp only [tfAttn, List.mem_singleton] at htb
    subst htb
    simp
  have hDimAttn : tfAttn.HasBoundedHiddenDim := by
    rw [TransformerNetwork.hasBoundedHiddenDim_def]
    intro tb htb
    simp only [tfAttn, List.mem_singleton] at htb
    subst htb
    simp only [TransformerBlock.ofAttn_ff, TransformerBlock.ofAttn_attn,
      AttentionLayer.colSum_m]
    exact ⟨FeedForwardLayer.id_r_le D, le_rfl⟩
  have hAttn_tfAttn : tfAttn.HasAtMostOneAttnLayer := by
    rw [TransformerNetwork.hasAtMostOneAttnLayer_def]
    refine ⟨0, fun j hj hne ↦ ?_⟩
    simp only [tfAttn, List.length_singleton] at hj
    omega
  let tf₁ : TransformerNetwork D := tf₀.comp tfAttn
  have hcol_sum : ∀ (Y : Matrix (Fin d) (Fin n) ℝ) (i : Fin D),
      matrixCol (tf₁.eval (padMatrix D Y)) (Fin.last n) i =
        ∑ l : Fin n, tf₀.evalCol (padVec D (matrixCol Y l)) i := by
    intro Y i
    simp only [tf₁, tfAttn, TransformerNetwork.comp_eval, TransformerNetwork.eval_cons,
      TransformerNetwork.eval_nil, TransformerBlock.ofAttn_eval, matrixCol_apply]
    rw [AttentionLayer.colSum_eval_apply, Fin.sum_univ_castSucc]
    have hlast : (tf₀.eval (padMatrix D Y)) i (Fin.last n) = 0 := by
      rw [← matrixCol_apply (tf₀.eval (padMatrix D Y)) (Fin.last n) i,
        TransformerNetwork.matrixCol_eval_of_isPureFF hPure₀,
        matrixCol_padMatrix_last, hZero₀]
      rfl
    have hcast : ∀ l : Fin n,
        (tf₀.eval (padMatrix D Y)) i l.castSucc = tf₀.evalCol (padVec D (matrixCol Y l)) i := by
      intro l
      rw [← matrixCol_apply (tf₀.eval (padMatrix D Y)) l.castSucc i,
        TransformerNetwork.matrixCol_eval_of_isPureFF hPure₀,
        matrixCol_padMatrix_castSucc]
    simp_rw [hlast, hcast, zero_add, add_zero]
  refine ⟨tf₁, rowIdx, hInj, TransformerNetwork.width_def _, ?_, hSingle₀.comp hSingleAttn,
    hDim₀.comp hDimAttn, hPure₀.comp_hasAtMostOneAttnLayer hAttn_tfAttn, ?_, ?_⟩
  · rw [TransformerNetwork.comp_depth, TransformerNetwork.depth_def tfAttn]
    dsimp [tfAttn]
    omega
  · intro X i hi
    rw [hcol_sum X i]
    exact Finset.sum_eq_zero (fun l _ ↦ hNonImg₀ (matrixCol X l) i hi)
  · intro X hX p hp
    have hp_deg : 1 ≤ multiIndexDeg p := (mem_boundedMultiIndices_iff.mp hp).1
    have hcol : ∀ Y : Matrix (Fin d) (Fin n) ℝ, InUnitCube Y →
        matrixCol (tf₁.eval (padMatrix D Y)) (Fin.last n) (rowIdx p) =
          approxMonomialColSymRankOne N L Y p := by
      intro Y hY
      rw [hcol_sum Y (rowIdx p), approxMonomialColSymRankOne_def]
      refine Finset.sum_congr rfl (fun l _ ↦ ?_)
      exact (hEval₀ (matrixCol Y l) (matrixCol_inUnitCube hY l) p hp).1
    have hcolX := hcol X hX
    refine ⟨hcolX, ?_, ?_⟩
    · rw [hcolX]
      exact approxMonomialColSymRankOne_mem_Icc N L hX hp_deg
    · rw [signedError_apply, hcolX]
      exact abs_approxMonomialColSymRankOne_sub_le hN hL hX hp_deg

/-- Exact-width specialization of Proposition 2 (`\label{prop2}`) with $D = 12 s d^s N$. -/
theorem exists_rankOne_monomialColSym_transformerNetwork_width_eq {d n s N L : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L) :
    ∃ (tf₁ : TransformerNetwork (12 * s * d ^ s * N))
      (rowIdx : (Fin d → ℕ) → Fin (12 * s * d ^ s * N)),
      Set.InjOn rowIdx (boundedMultiIndices d s) ∧
      tf₁.width = 12 * s * d ^ s * N ∧
      tf₁.depth ≤ (s - 1) * (L + 1) + 1 ∧
      tf₁.IsSingleHead ∧
      tf₁.HasBoundedHiddenDim ∧
      tf₁.HasAtMostOneAttnLayer ∧
      (∀ (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin (12 * s * d ^ s * N)),
        i ∉ (boundedMultiIndices d s).image rowIdx →
        matrixCol (tf₁.eval (padMatrix (12 * s * d ^ s * N) X)) (Fin.last n) i = 0) ∧
      ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        ∀ p ∈ boundedMultiIndices d s,
          matrixCol (tf₁.eval (padMatrix (12 * s * d ^ s * N) X)) (Fin.last n) (rowIdx p) =
            approxMonomialColSymRankOne N L X p ∧
          (0 ≤ matrixCol (tf₁.eval (padMatrix (12 * s * d ^ s * N) X)) (Fin.last n) (rowIdx p) ∧
            matrixCol (tf₁.eval (padMatrix (12 * s * d ^ s * N) X)) (Fin.last n) (rowIdx p) ≤
              (n : ℝ)) ∧
          |signedError
              (fun Y ↦
                matrixCol (tf₁.eval (padMatrix (12 * s * d ^ s * N) Y)) (Fin.last n) (rowIdx p))
              (monomialColSym (fun _ : Fin 1 ↦ p)) X| ≤
            (n : ℝ) * ((multiIndexDeg p - 1 : ℕ) : ℝ) * ((N : ℝ) ^ L)⁻¹ :=
  exists_rankOne_monomialColSym_transformerNetwork hd hs hN hL le_rfl

/-! ## Private Combinatorial Helpers for Higher-Rank Stages -/

private theorem card_boundedMultiIndices_eq_rankedOne (d s : ℕ) :
    (boundedMultiIndices d s).card = (rankedMultiIndexTuples d s 1).card := by
  refine Finset.card_bij (fun (p : Fin d → ℕ) _ ↦ (fun _ : Fin 1 ↦ p)) ?_ ?_ ?_
  · intro p hp
    rw [mem_boundedMultiIndices_iff] at hp
    rw [mem_rankedMultiIndexTuples_iff]
    simpa using hp
  · intro p₁ _ p₂ _ hEq
    exact congr_fun hEq 0
  · intro q hq
    rw [mem_rankedMultiIndexTuples_iff] at hq
    refine ⟨q 0, ?_, ?_⟩
    · rw [mem_boundedMultiIndices_iff]
      simpa using hq
    · ext k; fin_cases k; rfl

private theorem init_mem_rankedMultiIndexTuples {d s r' : ℕ}
    {p : Fin (r' + 2) → Fin d → ℕ} (hp : p ∈ rankedMultiIndexTuples d s (r' + 2)) :
    Fin.init p ∈ rankedMultiIndexTuples d s (r' + 1) := by
  rw [mem_rankedMultiIndexTuples_iff] at hp ⊢
  refine ⟨fun k ↦ hp.1 k.castSucc, ?_⟩
  have hsum :
      (∑ k : Fin (r' + 2), multiIndexDeg (p k)) =
        (∑ k : Fin (r' + 1), multiIndexDeg (Fin.init p k)) +
          multiIndexDeg (p (Fin.last (r' + 1))) :=
    Fin.sum_univ_castSucc _
  omega

private theorem last_mem_boundedMultiIndices {d s r' : ℕ}
    {p : Fin (r' + 2) → Fin d → ℕ} (hp : p ∈ rankedMultiIndexTuples d s (r' + 2)) :
    p (Fin.last (r' + 1)) ∈ boundedMultiIndices d s := by
  rw [mem_rankedMultiIndexTuples_iff] at hp
  rw [mem_boundedMultiIndices_iff]
  refine ⟨hp.1 (Fin.last (r' + 1)), ?_⟩
  exact le_trans
    (Finset.single_le_sum (f := fun k : Fin (r' + 2) ↦ multiIndexDeg (p k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last (r' + 1))))
    hp.2

private theorem update_init_mem_rankedMultiIndexTuples {d s r' : ℕ}
    {p : Fin (r' + 2) → Fin d → ℕ} (hp : p ∈ rankedMultiIndexTuples d s (r' + 2))
    (j : Fin (r' + 1)) :
    Function.update (Fin.init p) j (Fin.init p j + p (Fin.last (r' + 1))) ∈
      rankedMultiIndexTuples d s (r' + 1) := by
  rw [mem_rankedMultiIndexTuples_iff] at hp ⊢
  refine ⟨fun k ↦ ?_, ?_⟩
  · by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self, multiIndexDeg_add]
      have hk1 : 1 ≤ multiIndexDeg (Fin.init p k) := hp.1 k.castSucc
      omega
    · rw [Function.update_of_ne hkj]; exact hp.1 k.castSucc
  · classical
    have h1 :=
      Finset.add_sum_erase Finset.univ
        (fun k : Fin (r' + 1) ↦
          multiIndexDeg (Function.update (Fin.init p) j
            (Fin.init p j + p (Fin.last (r' + 1))) k))
        (Finset.mem_univ j)
    have h2 :=
      Finset.add_sum_erase Finset.univ
        (fun k : Fin (r' + 1) ↦ multiIndexDeg (Fin.init p k))
        (Finset.mem_univ j)
    have herase :
        (∑ k ∈ Finset.univ.erase j,
          multiIndexDeg (Function.update (Fin.init p) j
            (Fin.init p j + p (Fin.last (r' + 1))) k)) =
        ∑ k ∈ Finset.univ.erase j, multiIndexDeg (Fin.init p k) := by
      refine Finset.sum_congr rfl (fun k hk ↦ ?_)
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [← h1, herase, Function.update_self, multiIndexDeg_add]
    have hsum :
        (∑ k : Fin (r' + 2), multiIndexDeg (p k)) =
          (∑ k : Fin (r' + 1), multiIndexDeg (Fin.init p k)) +
            multiIndexDeg (p (Fin.last (r' + 1))) :=
      Fin.sum_univ_castSucc _
    omega

private theorem card_bounded_add_highTuples_le {d s : ℕ} (hd : 0 < d) :
    (boundedMultiIndices d s).card +
        ((Finset.Icc 2 s).sigma (fun r ↦ rankedMultiIndexTuples d s r)).card ≤
      (2 * d) ^ s := by
  rw [Finset.card_sigma, card_boundedMultiIndices_eq_rankedOne]
  by_cases hs : 1 ≤ s
  · have hIcc : Finset.Icc 1 s = insert 1 (Finset.Icc 2 s) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 s := by simp [Finset.mem_Icc]
    calc
      (rankedMultiIndexTuples d s 1).card +
          ∑ r ∈ Finset.Icc 2 s, (rankedMultiIndexTuples d s r).card
          = ∑ r ∈ Finset.Icc 1 s, (rankedMultiIndexTuples d s r).card := by
            rw [hIcc, Finset.sum_insert hnot]
      _ ≤ (2 * d) ^ s := sum_card_rankedMultiIndexTuples_le hd
  · have hs0 : s = 0 := by omega
    subst hs0
    have h1 : rankedMultiIndexTuples d 0 1 = ∅ := by
      ext p
      simp only [mem_rankedMultiIndexTuples_iff, Finset.notMem_empty, iff_false, not_and]
      intro hp
      have : 1 ≤ multiIndexDeg (p 0) := hp 0
      rw [Fin.sum_univ_one]
      omega
    simp [h1]

/-! ## Section 7 Proposition 3: Higher-Rank Monomial Column-Symmetric Network -/

/-- Pure-feed-forward single-head Transformer network $\mathrm{TF}_2$ of width $D \ge 12 (2d)^s N$,
depth at most $(s - 1)(L + 2)$, and bounded hidden dimensions ($r \le D$, $m \le D$) constructing
all higher-rank monomial column-symmetric polynomial approximations up to rank $s$ from the
rank-$1$ approximations at coordinates `rowIdx₁ p` (with unallocated coordinates initialized to
zero). -/
theorem exists_higherRank_monomialColSym_transformerNetwork {d n s N L D : ℕ}
    (hd : 0 < d) (hN : 0 < N) (hL : 0 < L)
    (hD : 12 * (2 * d) ^ s * N ≤ D)
    (rowIdx₁ : (Fin d → ℕ) → Fin D) :
    ∃ (tf₂ : TransformerNetwork D)
      (tupleRow : ∀ r : ℕ, (Fin r → Fin d → ℕ) → Fin D),
      (∀ p ∈ boundedMultiIndices d s, tupleRow 1 (fun _ : Fin 1 ↦ p) = rowIdx₁ p) ∧
      tf₂.width = D ∧
      tf₂.depth ≤ (s - 1) * (L + 2) ∧
      tf₂.IsPureFF ∧
      tf₂.IsSingleHead ∧
      tf₂.HasBoundedHiddenDim ∧
      tf₂.HasAtMostOneAttnLayer ∧
      ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        ∀ (u : Fin D → ℝ),
          (∀ p ∈ boundedMultiIndices d s,
            u (rowIdx₁ p) = approxMonomialColSymRankOne N L X p) →
          (∀ i : Fin D, i ∉ (boundedMultiIndices d s).image rowIdx₁ → u i = 0) →
          ∀ r ∈ Finset.Icc 1 s, ∀ p ∈ rankedMultiIndexTuples d s r,
            tf₂.evalCol u (tupleRow r p) = approxMonomialColSym N L X p ∧
            |signedError (fun Y ↦ approxMonomialColSym N L Y p) (monomialColSym p) X| ≤
              ((Nat.descFactorial (n + r - 1) r : ℝ) *
                (∏ k : Fin r, ((multiIndexDeg (p k) : ℝ) + 1)) - (n : ℝ) ^ r) *
                ((N : ℝ) ^ L)⁻¹ := by
  classical
  have hpow_pos : 0 < (2 * d) ^ s := Nat.pow_pos (by omega)
  have hpow_le_D : (2 * d) ^ s ≤ D := by
    have h1 : (2 * d) ^ s ≤ 12 * (2 * d) ^ s := Nat.le_mul_of_pos_left _ (by decide)
    have h2 : 12 * (2 * d) ^ s ≤ 12 * (2 * d) ^ s * N := Nat.le_mul_of_pos_right _ hN
    omega
  have hD_pos : 0 < D := lt_of_lt_of_le hpow_pos hpow_le_D
  let r_dflt : Fin D := ⟨0, hD_pos⟩
  let S₁ : Finset (Fin D) := (boundedMultiIndices d s).image rowIdx₁
  let highTuples : Finset (Σ r : ℕ, Fin r → Fin d → ℕ) :=
    (Finset.Icc 2 s).sigma (fun r ↦ rankedMultiIndexTuples d s r)
  have hTotalCard : S₁.card + highTuples.card ≤ (2 * d) ^ s :=
    le_trans (Nat.add_le_add_right Finset.card_image_le _) (card_bounded_add_highTuples_le hd)
  have hHigh_le_compl : highTuples.card ≤ S₁ᶜ.card := by
    have hcompl : S₁.card + S₁ᶜ.card = D := by
      rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.add_sub_cancel' (by simpa using Finset.card_le_univ S₁)
    omega
  let allocHigh : highTuples ↪ Fin D :=
    highTuples.equivFin.toEmbedding.trans
      ((Fin.castLEEmb hHigh_le_compl).trans (S₁ᶜ.orderEmbOfFin rfl).toEmbedding)
  have hAlloc_not_S₁ : ∀ x : highTuples, allocHigh x ∉ S₁ := by
    intro x
    have hmem : allocHigh x ∈ S₁ᶜ := Finset.orderEmbOfFin_mem S₁ᶜ rfl _
    exact Finset.mem_compl.mp hmem
  let dataCoords : Finset (Fin D) := S₁ ∪ Finset.univ.image allocHigh
  let S_scratch : Finset (Fin D) := dataCoordsᶜ
  have hData_card : dataCoords.card ≤ (2 * d) ^ s := by
    have h1 : dataCoords.card ≤ S₁.card + (Finset.univ.image allocHigh).card :=
      Finset.card_union_le _ _
    have h2 : (Finset.univ.image allocHigh).card ≤ highTuples.card := by
      simpa using Finset.card_image_le (f := allocHigh) (s := Finset.univ)
    omega
  have hScratch_ge : 11 * (2 * d) ^ s * N ≤ S_scratch.card := by
    have h11 : (2 * d) ^ s + 11 * (2 * d) ^ s * N ≤ 12 * (2 * d) ^ s * N := by
      have hN1 : (2 * d) ^ s ≤ (2 * d) ^ s * N := Nat.le_mul_of_pos_right _ hN
      nlinarith
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  let tupleRow : ∀ r : ℕ, (Fin r → Fin d → ℕ) → Fin D := fun r p ↦
    match r with
    | 0 => r_dflt
    | 1 => rowIdx₁ (p 0)
    | r' + 2 =>
      if h : (⟨r' + 2, p⟩ : Σ r : ℕ, Fin r → Fin d → ℕ) ∈ highTuples then
        allocHigh ⟨⟨r' + 2, p⟩, h⟩
      else r_dflt
  have hp0_mem : ∀ {p : Fin 1 → Fin d → ℕ}, p ∈ rankedMultiIndexTuples d s 1 →
      p 0 ∈ boundedMultiIndices d s := by
    intro p hp
    rw [mem_rankedMultiIndexTuples_iff] at hp
    exact mem_boundedMultiIndices_iff.mpr ⟨hp.1 0, by simpa using hp.2⟩
  have htu_eq : ∀ {r' : ℕ} {q : Fin (r' + 2) → Fin d → ℕ}
      (hmem : (⟨r' + 2, q⟩ : Σ r : ℕ, Fin r → Fin d → ℕ) ∈ highTuples),
      tupleRow (r' + 2) q = allocHigh ⟨⟨r' + 2, q⟩, hmem⟩ := by
    intro r' q hmem
    change (if h : _ then allocHigh ⟨⟨r' + 2, q⟩, h⟩ else r_dflt) = _
    simp only [hmem, ↓reduceDIte]
  have hTupleRow_mem_dataCoords : ∀ r ∈ Finset.Icc 1 s, ∀ p ∈ rankedMultiIndexTuples d s r,
      tupleRow r p ∈ dataCoords := by
    intro r hr p hp
    rw [Finset.mem_Icc] at hr
    rcases r with _ | _ | r'
    · omega
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem rowIdx₁ (hp0_mem hp))
    · have hmem : (⟨r' + 2, p⟩ : Σ r : ℕ, Fin r → Fin d → ℕ) ∈ highTuples :=
        Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_left 2 r', hr.2⟩, hp⟩
      rw [Finset.mem_union, htu_eq hmem]
      exact Or.inr (Finset.mem_image_of_mem allocHigh (Finset.mem_univ _))
  let k : ℕ := Nat.log 2 N
  let P_stage : ℕ → ℕ := fun r' ↦ (rankedMultiIndexTuples d s (r' + 2)).card
  let eStage : ∀ r' : ℕ, rankedMultiIndexTuples d s (r' + 2) ≃ Fin (P_stage r') :=
    fun r' ↦ (rankedMultiIndexTuples d s (r' + 2)).equivFin
  have hP_le : ∀ r' : ℕ, P_stage r' ≤ (2 * d) ^ s :=
    fun r' ↦ card_rankedMultiIndexTuples_le_two_mul_pow hd
  have hScratchCard : ∀ r' : ℕ, P_stage r' * mulWidth k ≤ S_scratch.card := by
    intro r'
    have h1 : P_stage r' * mulWidth k ≤ (2 * d) ^ s * (6 * N) :=
      Nat.mul_le_mul (hP_le r') (le_of_lt (mulWidth_lt_six_mul hN))
    have h2 : (2 * d) ^ s * (6 * N) ≤ 11 * (2 * d) ^ s * N := by nlinarith
    exact le_trans h1 (le_trans h2 hScratch_ge)
  have hCap : ∀ r' : ℕ, 12 * P_stage r' * N ≤ D := fun r' ↦
    le_trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 12 (hP_le r'))) hD
  have hPD : ∀ r' : ℕ, P_stage r' ≤ D := fun r' ↦ by
    have : 1 ≤ 12 * N := by omega
    exact le_trans (by nlinarith) (hCap r')
  let tasks : ∀ r' : ℕ, r' + 2 ≤ s → Fin (P_stage r') → ParallelMulTask D k :=
    fun r' ht idx ↦
      let p := ((eStage r').symm idx).1
      let hp := ((eStage r').symm idx).2
      let hmem : (⟨r' + 2, p⟩ : Σ r : ℕ, Fin r → Fin d → ℕ) ∈ highTuples :=
        Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_left 2 r', ht⟩, hp⟩
      let p_init := Fin.init p
      let q := p (Fin.last (r' + 1))
      { srcA := tupleRow (r' + 1) p_init
        srcB := rowIdx₁ q
        scaleA := if r' + 1 ≤ n then ((Nat.descFactorial n (r' + 1) : ℝ))⁻¹ else 0
        scaleB := if r' + 1 ≤ n then ((n : ℝ))⁻¹ else 0
        outScale := if r' + 1 ≤ n then (n : ℝ) * (Nat.descFactorial n (r' + 1) : ℝ) else 0
        dst := allocHigh ⟨⟨r' + 2, p⟩, hmem⟩
        linCoeff := fun j ↦
          if r' + 1 ≤ n then
            -(∑ m : Fin (r' + 1),
              if j = tupleRow (r' + 1) (Function.update p_init m (p_init m + q)) then (1 : ℝ)
              else 0)
          else 0
        scratch := mkScratchFromFinset S_scratch (hScratchCard r') idx }
  have hValid : ∀ r' ht, ParallelMulValid (tasks r' ht) := by
    intro r' ht
    refine parallelMulValid_of_scratchSet S_scratch (hScratchCard r') ?_ ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro idx₁ idx₂ hEq
      have hsig :
          (⟨r' + 2, ((eStage r').symm idx₁).1⟩ : Σ r : ℕ, Fin r → Fin d → ℕ) =
            ⟨r' + 2, ((eStage r').symm idx₂).1⟩ :=
        congr_arg Subtype.val (allocHigh.injective hEq)
      exact (eStage r').symm.injective (Subtype.ext (eq_of_heq (Sigma.ext_iff.mp hsig).2))
    · intro idx hmem
      exact (Finset.mem_compl.mp hmem)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem allocHigh (Finset.mem_univ _)))
    · intro idx hmem
      exact (Finset.mem_compl.mp hmem)
        (hTupleRow_mem_dataCoords (r' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          _ (init_mem_rankedMultiIndexTuples ((eStage r').symm idx).2))
    · intro idx hmem
      exact (Finset.mem_compl.mp hmem) (Finset.mem_union_left _
        (Finset.mem_image_of_mem rowIdx₁ (last_mem_boundedMultiIndices ((eStage r').symm idx).2)))
    · intro idx j hj
      rw [Finset.mem_compl] at hj
      dsimp only [tasks]
      split_ifs with hle
      · rw [neg_eq_zero]
        refine Finset.sum_eq_zero (fun m _ ↦ ?_)
        have hm_in := hTupleRow_mem_dataCoords (r' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          _ (update_init_mem_rankedMultiIndexTuples ((eStage r').symm idx).2 m)
        have hne : j ≠ tupleRow (r' + 1) _ := fun h ↦ hj (h ▸ hm_in)
        simp [hne]
      · rfl
  let stageNet : ℕ → TransformerNetwork D := fun r' ↦
    if ht : r' + 2 ≤ s then
      let dst := fun idx ↦ (tasks r' ht idx).dst
      let M : ℝ := if r' + 1 ≤ n then (Nat.descFactorial n (r' + 2) : ℝ) else 0
      ((parallelMulStage N L (tasks r' ht)).comp (inPlaceReluStageTF dst)).comp
        (inPlaceCapStageTF dst M)
    else ⟨[]⟩
  let iterNet : ℕ → TransformerNetwork D :=
    Nat.rec ⟨[]⟩ (fun r' tf ↦ tf.comp (stageNet r'))
  have hStagePure : ∀ r', (stageNet r').IsPureFF := fun r' ↦ by
    dsimp only [stageNet]; by_cases ht : r' + 2 ≤ s <;> simp only [ht, ↓reduceDIte]
    · exact ((parallelMulStage_isPureFF _).comp (inPlaceReluStageTF_isPureFF _)).comp
        (inPlaceCapStageTF_isPureFF _ _)
    · rw [TransformerNetwork.isPureFF_def]; intro _ h; exact False.elim (List.not_mem_nil h)
  have hStageDim : ∀ r', (stageNet r').HasBoundedHiddenDim := fun r' ↦ by
    dsimp only [stageNet]; by_cases ht : r' + 2 ≤ s <;> simp only [ht, ↓reduceDIte]
    · exact ((parallelMulStage_hasBoundedHiddenDim hN (hCap r') _).comp
        (inPlaceReluStageTF_hasBoundedHiddenDim _ (hPD r'))).comp
        (inPlaceCapStageTF_hasBoundedHiddenDim _ _ (hPD r'))
    · rw [TransformerNetwork.hasBoundedHiddenDim_def]
      intro _ h; exact False.elim (List.not_mem_nil h)
  have hStageDepth : ∀ r', (stageNet r').depth ≤ L + 2 := fun r' ↦ by
    dsimp only [stageNet]; by_cases ht : r' + 2 ≤ s <;> simp only [ht, ↓reduceDIte]
    · simp [TransformerNetwork.comp_depth, parallelMulStage_depth,
        inPlaceReluStageTF_depth, inPlaceCapStageTF_depth]
    · rw [TransformerNetwork.depth_def, List.length_nil]; exact Nat.zero_le _
  have hPure : ∀ t, (iterNet t).IsPureFF := fun t ↦ by
    induction t with
    | zero => rw [TransformerNetwork.isPureFF_def]; intro _ h; simp [iterNet] at h
    | succ t ih => exact ih.comp (hStagePure t)
  have hDim : ∀ t, (iterNet t).HasBoundedHiddenDim := fun t ↦ by
    induction t with
    | zero => rw [TransformerNetwork.hasBoundedHiddenDim_def]; intro _ h; simp [iterNet] at h
    | succ t ih => exact ih.comp (hStageDim t)
  have hDepth : ∀ t, (iterNet t).depth ≤ t * (L + 2) := fun t ↦ by
    induction t with
    | zero => simp [iterNet, TransformerNetwork.depth_def]
    | succ t ih =>
      change ((iterNet t).comp (stageNet t)).depth ≤ (t + 1) * (L + 2)
      rw [TransformerNetwork.comp_depth]; have h1 := hStageDepth t; nlinarith
  refine ⟨iterNet (s - 1), tupleRow, fun _ _ ↦ rfl, TransformerNetwork.width_def _,
    hDepth (s - 1), hPure (s - 1), (hPure (s - 1)).isSingleHead, hDim (s - 1),
    (hPure (s - 1)).hasAtMostOneAttnLayer, ?_⟩
  intro X hX u hu₁ huNonImg
  have hInv : ∀ t ≤ s - 1,
      (∀ i ∉ dataCoords, (iterNet t).evalCol u i = 0) ∧
      (∀ p ∈ boundedMultiIndices d s,
        (iterNet t).evalCol u (rowIdx₁ p) = approxMonomialColSymRankOne N L X p) ∧
      (∀ r ∈ Finset.Icc 1 (t + 1), ∀ p ∈ rankedMultiIndexTuples d s r,
        (iterNet t).evalCol u (tupleRow r p) = approxMonomialColSym N L X p) ∧
      (∀ r ∈ Finset.Icc (t + 2) s, ∀ p ∈ rankedMultiIndexTuples d s r,
        (iterNet t).evalCol u (tupleRow r p) = 0) := by
    intro t; induction t with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        change (TransformerNetwork.mk []).evalCol u i = 0
        rw [TransformerNetwork.evalCol_nil]
        exact huNonImg i (fun h ↦ hi (Finset.mem_union_left _ h))
      · intro p hp
        change (TransformerNetwork.mk []).evalCol u (rowIdx₁ p) = _
        rw [TransformerNetwork.evalCol_nil]; exact hu₁ p hp
      · intro r hr p hp
        have hr1 : r = 1 := by rw [Finset.mem_Icc] at hr; omega
        subst hr1
        change (TransformerNetwork.mk []).evalCol u (tupleRow 1 p) = _
        rw [TransformerNetwork.evalCol_nil, approxMonomialColSym_one]
        exact hu₁ (p 0) (hp0_mem hp)
      · intro r hr p hp
        rw [Finset.mem_Icc] at hr
        rcases r with _ | _ | r'
        · omega
        · omega
        · change (TransformerNetwork.mk []).evalCol u (tupleRow (r' + 2) p) = 0
          rw [TransformerNetwork.evalCol_nil]
          have hmem : (⟨r' + 2, p⟩ : Σ r : ℕ, Fin r → Fin d → ℕ) ∈ highTuples :=
            Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr hr, hp⟩
          rw [htu_eq hmem]
          exact huNonImg _ (hAlloc_not_S₁ _)
    | succ t ih =>
      intro ht_le
      have ht_prev : t ≤ s - 1 := Nat.le_of_succ_le ht_le
      have ht_bound : t + 2 ≤ s := by omega
      obtain ⟨ih_nonData, ih_rank1, ih_done, ih_todo⟩ := ih ht_prev
      let v := (iterNet t).evalCol u
      have hScratch : ∀ idx q, v ((tasks t ht_bound idx).scratch q) = 0 := fun idx q ↦
        ih_nonData _ (Finset.mem_compl.mp (mkScratchFromFinset_mem S_scratch _ idx q))
      have hA : ∀ idx, 0 ≤ (tasks t ht_bound idx).scaleA * v (tasks t ht_bound idx).srcA ∧
          (tasks t ht_bound idx).scaleA * v (tasks t ht_bound idx).srcA ≤ 1 := by
        intro idx; dsimp only [tasks]; split_ifs with hle
        · have hsrc : v (tupleRow (t + 1) (Fin.init ((eStage t).symm idx).1)) =
              approxMonomialColSym N L X (Fin.init ((eStage t).symm idx).1) :=
            ih_done (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) _
              (init_mem_rankedMultiIndexTuples ((eStage t).symm idx).2)
          have hIcc := approxMonomialColSym_mem_Icc N L hX (Fin.init ((eStage t).symm idx).1)
            (fun m ↦ (mem_rankedMultiIndexTuples_iff.mp ((eStage t).symm idx).2).1 m.castSucc)
          have hP_pos : (0 : ℝ) < (Nat.descFactorial n (t + 1) : ℝ) :=
            Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hle)
          rw [hsrc, inv_mul_eq_div]
          exact ⟨div_nonneg hIcc.1 (le_of_lt hP_pos), (div_le_one hP_pos).mpr hIcc.2⟩
        · simp
      have hB : ∀ idx, 0 ≤ (tasks t ht_bound idx).scaleB * v (tasks t ht_bound idx).srcB ∧
          (tasks t ht_bound idx).scaleB * v (tasks t ht_bound idx).srcB ≤ 1 := by
        intro idx; dsimp only [tasks]; split_ifs with hle
        · have hq_mem := last_mem_boundedMultiIndices ((eStage t).symm idx).2
          have hsrc : v (rowIdx₁ (((eStage t).symm idx).1 (Fin.last (t + 1)))) =
              approxMonomialColSymRankOne N L X (((eStage t).symm idx).1 (Fin.last (t + 1))) :=
            ih_rank1 _ hq_mem
          have hIcc := approxMonomialColSymRankOne_mem_Icc N L hX
            (mem_boundedMultiIndices_iff.mp hq_mem).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 0 < n := by omega
            exact_mod_cast this
          rw [hsrc, inv_mul_eq_div]
          exact ⟨div_nonneg hIcc.1 (le_of_lt hn_pos), (div_le_one hn_pos).mpr hIcc.2⟩
        · simp
      let dst := fun idx ↦ (tasks t ht_bound idx).dst
      let M : ℝ := if t + 1 ≤ n then (Nat.descFactorial n (t + 2) : ℝ) else 0
      have hdst_inj : Function.Injective dst :=
        (parallelMulValid_def (tasks t ht_bound)).mp (hValid t ht_bound) |>.1
      have hM_nonneg : 0 ≤ M := by
        dsimp only [M]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
      have hStage_other : ∀ {i : Fin D}, (∀ idx, i ≠ dst idx) →
          (stageNet t).evalCol v i = v i := by
        intro i hi
        dsimp only [stageNet]; simp only [ht_bound, ↓reduceDIte, TransformerNetwork.comp_evalCol]
        rw [inPlaceCapStageTF_evalCol_other _ _ _ hi, inPlaceReluStageTF_evalCol_other _ _ hi,
          parallelMulStage_evalCol_other hL (hValid t ht_bound) hScratch hA hB hi]
      have hStage_dst : ∀ idx, (stageNet t).evalCol v (dst idx) =
          approxMonomialColSym N L X ((eStage t).symm idx).1 := by
        intro idx
        let p := ((eStage t).symm idx).1
        have hp := ((eStage t).symm idx).2
        dsimp only [stageNet]; simp only [ht_bound, ↓reduceDIte, TransformerNetwork.comp_evalCol]
        change (inPlaceCapStageTF dst M).evalCol
          ((inPlaceReluStageTF dst).evalCol
            ((parallelMulStage N L (tasks t ht_bound)).evalCol v)) (dst idx) = _
        rw [inPlaceCapStageTF_evalCol_dst hdst_inj, inPlaceReluStageTF_evalCol_dst hdst_inj,
          relu_sub_relu_sub_eq_clamp hM_nonneg,
          parallelMulStage_evalCol_dst hL (hValid t ht_bound) hScratch hA hB idx]
        have hdst_zero : v (tasks t ht_bound idx).dst = 0 := by
          have hmem : (⟨t + 2, p⟩ : Σ r : ℕ, Fin r → Fin d → ℕ) ∈ highTuples :=
            Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_left 2 t, ht_bound⟩, hp⟩
          have htu : tupleRow (t + 2) p = (tasks t ht_bound idx).dst := htu_eq hmem
          rw [← htu]
          exact ih_todo (t + 2) (Finset.mem_Icc.mpr ⟨le_rfl, ht_bound⟩) p hp
        rw [hdst_zero, zero_add, approxMonomialColSym_succ_succ]
        dsimp only [M]
        by_cases hle : t + 1 ≤ n
        · simp only [hle, ↓reduceIte]
          have hlin : (∑ j : Fin D, (tasks t ht_bound idx).linCoeff j * v j) =
              -(∑ m : Fin (t + 1), approxMonomialColSym N L X
                (Function.update (Fin.init p) m (Fin.init p m + p (Fin.last (t + 1))))) := by
            have hdef : ∀ j : Fin D, (tasks t ht_bound idx).linCoeff j * v j =
                -(∑ m : Fin (t + 1),
                  if j = tupleRow (t + 1)
                      (Function.update (Fin.init p) m (Fin.init p m + p (Fin.last (t + 1))))
                  then v j else 0) := by
              intro j
              change (if t + 1 ≤ n then _ else 0) * v j = _
              simp only [hle, ↓reduceIte, neg_mul, Finset.sum_mul]
              congr 1; refine Finset.sum_congr rfl (fun m _ ↦ ?_); split_ifs <;> ring
            simp_rw [hdef, Finset.sum_neg_distrib]; rw [Finset.sum_comm]; congr 1
            refine Finset.sum_congr rfl (fun m _ ↦ ?_)
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            exact ih_done (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) _
              (update_init_mem_rankedMultiIndexTuples hp m)
          have hsrcA_val : (tasks t ht_bound idx).scaleA * v (tasks t ht_bound idx).srcA =
              approxMonomialColSym N L X (Fin.init p) / (Nat.descFactorial n (t + 1) : ℝ) := by
            change (if t + 1 ≤ n then ((Nat.descFactorial n (t + 1) : ℝ))⁻¹ else 0) *
              v (tupleRow (t + 1) (Fin.init p)) = _
            simp only [hle, ↓reduceIte]; dsimp only [v]
            rw [ih_done (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) _
              (init_mem_rankedMultiIndexTuples hp), inv_mul_eq_div]
          have hsrcB_val : (tasks t ht_bound idx).scaleB * v (tasks t ht_bound idx).srcB =
              approxMonomialColSymRankOne N L X (p (Fin.last (t + 1))) / (n : ℝ) := by
            change (if t + 1 ≤ n then ((n : ℝ))⁻¹ else 0) *
              v (rowIdx₁ (p (Fin.last (t + 1)))) = _
            simp only [hle, ↓reduceIte]; dsimp only [v]
            rw [ih_rank1 _ (last_mem_boundedMultiIndices hp), inv_mul_eq_div]
          have hout_val : (tasks t ht_bound idx).outScale =
              (n : ℝ) * (Nat.descFactorial n (t + 1) : ℝ) := by
            change (if t + 1 ≤ n then _ else 0) = _; simp only [hle, ↓reduceIte]
          rw [hout_val, hsrcA_val, hsrcB_val, hlin, ← sub_eq_add_neg]
        · simp only [hle, ↓reduceIte]
          have hout_val : (tasks t ht_bound idx).outScale = 0 := by
            change (if t + 1 ≤ n then _ else 0) = _; simp only [hle, ↓reduceIte]
          have hlin_val : (tasks t ht_bound idx).linCoeff = 0 := by
            ext j; change (if t + 1 ≤ n then _ else 0) = (0 : Fin D → ℝ) j
            simp only [hle, ↓reduceIte, Pi.zero_apply]
          rw [hout_val, hlin_val]; simp [clamp_of_mem_Icc le_rfl le_rfl]
      have hstep_eval : ∀ i : Fin D,
          (iterNet (t + 1)).evalCol u i = (stageNet t).evalCol v i := by
        intro i; change ((iterNet t).comp (stageNet t)).evalCol u i = _
        rw [TransformerNetwork.comp_evalCol]
      have hdst_not_S₁ : ∀ idx, dst idx ∉ S₁ := fun idx ↦ hAlloc_not_S₁ _
      have hdst_ne_rank : ∀ {r : ℕ} (hr2 : 2 ≤ r) (hrs : r ≤ s) (hrne : r ≠ t + 2)
          (q : Fin r → Fin d → ℕ) (hq : q ∈ rankedMultiIndexTuples d s r) (idx : Fin (P_stage t)),
          tupleRow r q ≠ dst idx := by
        intro r hr2 hrs hrne q hq idx heq
        rcases r with _ | _ | r'
        · omega
        · omega
        · have hmem : (⟨r' + 2, q⟩ : Σ r : ℕ, Fin r → Fin d → ℕ) ∈ highTuples :=
            Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hr2, hrs⟩, hq⟩
          rw [htu_eq hmem] at heq
          have hsig :
              (⟨r' + 2, q⟩ : Σ r : ℕ, Fin r → Fin d → ℕ) =
                ⟨t + 2, ((eStage t).symm idx).1⟩ :=
            congr_arg Subtype.val (allocHigh.injective heq)
          exact hrne (Sigma.ext_iff.mp hsig).1
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        have hne : ∀ idx, i ≠ dst idx := fun idx heq ↦ hi <| by
          rw [heq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem allocHigh (Finset.mem_univ _))
        rw [hstep_eval i, hStage_other hne]; exact ih_nonData i hi
      · intro p hp
        have hne : ∀ idx, rowIdx₁ p ≠ dst idx :=
          fun idx heq ↦ hdst_not_S₁ idx (heq ▸ Finset.mem_image_of_mem rowIdx₁ hp)
        rw [hstep_eval _, hStage_other hne]; exact ih_rank1 p hp
      · intro r hr p hp
        rw [Finset.mem_Icc] at hr
        by_cases hrt : r = t + 2
        · subst hrt
          let idx : Fin (P_stage t) := eStage t ⟨p, hp⟩
          have hmem : (⟨t + 2, p⟩ : Σ r : ℕ, Fin r → Fin d → ℕ) ∈ highTuples :=
            Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_left 2 t, ht_bound⟩, hp⟩
          have hheq : ((eStage t).symm idx).1 = p :=
            congr_arg Subtype.val ((eStage t).symm_apply_apply ⟨p, hp⟩)
          have hsub :
              (⟨⟨t + 2, p⟩, hmem⟩ : highTuples) =
                ⟨⟨t + 2, ((eStage t).symm idx).1⟩,
                  Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_left 2 t, ht_bound⟩,
                    ((eStage t).symm idx).2⟩⟩ :=
            Subtype.ext (Sigma.ext rfl (heq_of_eq hheq.symm))
          have htu : tupleRow (t + 2) p = dst idx :=
            (htu_eq hmem).trans (congr_arg allocHigh hsub)
          rw [hstep_eval _, htu, hStage_dst idx, hheq]
        · have hr_prev : r ∈ Finset.Icc 1 (t + 1) := Finset.mem_Icc.mpr ⟨hr.1, by omega⟩
          have hne : ∀ idx, tupleRow r p ≠ dst idx := by
            intro idx heq
            rcases r with _ | _ | r'
            · omega
            · exact hdst_not_S₁ idx (heq ▸ Finset.mem_image_of_mem rowIdx₁ (hp0_mem hp))
            · exact hdst_ne_rank (by omega) (by omega) hrt p hp idx heq
          rw [hstep_eval _, hStage_other hne]; exact ih_done r hr_prev p hp
      · intro r hr p hp
        rw [Finset.mem_Icc] at hr
        have hr_prev : r ∈ Finset.Icc (t + 2) s := Finset.mem_Icc.mpr ⟨by omega, hr.2⟩
        have hne : ∀ idx, tupleRow r p ≠ dst idx :=
          hdst_ne_rank (by omega) hr.2 (by omega) p hp
        rw [hstep_eval _, hStage_other hne]; exact ih_todo r hr_prev p hp
  intro r hr p hp
  have hr_bound : r ∈ Finset.Icc 1 (s - 1 + 1) := by
    rw [Finset.mem_Icc] at hr ⊢
    omega
  refine ⟨(hInv (s - 1) le_rfl).2.2.1 r hr_bound p hp, ?_⟩
  rw [signedError_apply]
  exact abs_approxMonomialColSym_sub_le hN hL (Finset.mem_Icc.mp hr).1 p
    (mem_rankedMultiIndexTuples_iff.mp hp).1 hX

/-- Exact-width specialization of Proposition 3 (`\label{prop3}`) with $D = 12 (2d)^s N$. -/
theorem exists_higherRank_monomialColSym_transformerNetwork_width_eq {d n s N L : ℕ}
    (hd : 0 < d) (hN : 0 < N) (hL : 0 < L)
    (rowIdx₁ : (Fin d → ℕ) → Fin (12 * (2 * d) ^ s * N)) :
    ∃ (tf₂ : TransformerNetwork (12 * (2 * d) ^ s * N))
      (tupleRow : ∀ r : ℕ, (Fin r → Fin d → ℕ) → Fin (12 * (2 * d) ^ s * N)),
      (∀ p ∈ boundedMultiIndices d s, tupleRow 1 (fun _ : Fin 1 ↦ p) = rowIdx₁ p) ∧
      tf₂.width = 12 * (2 * d) ^ s * N ∧
      tf₂.depth ≤ (s - 1) * (L + 2) ∧
      tf₂.IsPureFF ∧
      tf₂.IsSingleHead ∧
      tf₂.HasBoundedHiddenDim ∧
      tf₂.HasAtMostOneAttnLayer ∧
      ∀ (X : Matrix (Fin d) (Fin n) ℝ), InUnitCube X →
        ∀ (u : Fin (12 * (2 * d) ^ s * N) → ℝ),
          (∀ p ∈ boundedMultiIndices d s,
            u (rowIdx₁ p) = approxMonomialColSymRankOne N L X p) →
          (∀ i : Fin (12 * (2 * d) ^ s * N),
            i ∉ (boundedMultiIndices d s).image rowIdx₁ → u i = 0) →
          ∀ r ∈ Finset.Icc 1 s, ∀ p ∈ rankedMultiIndexTuples d s r,
            tf₂.evalCol u (tupleRow r p) = approxMonomialColSym N L X p ∧
            |signedError (fun Y ↦ approxMonomialColSym N L Y p) (monomialColSym p) X| ≤
              ((Nat.descFactorial (n + r - 1) r : ℝ) *
                (∏ k : Fin r, ((multiIndexDeg (p k) : ℝ) + 1)) - (n : ℝ) ^ r) *
                ((N : ℝ) ^ L)⁻¹ :=
  exists_higherRank_monomialColSym_transformerNetwork hd hN hL le_rfl rowIdx₁

end Papers.arxiv_2502_11467

end
