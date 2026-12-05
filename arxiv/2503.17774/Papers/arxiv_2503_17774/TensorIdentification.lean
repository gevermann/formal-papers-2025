module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Shenghan Mei, Can Chen, "Tensor-based homogeneous polynomial dynamical system analysis from
   data", arXiv:2503.17774 (arXiv:2503.17774v1), https://arxiv.org/abs/2503.17774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_17774.AutonomousIdentification
public import Papers.arxiv_2503_17774.PreliminariesHTD

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Data-Driven TTD- and HTD-Based HPDS Identification

This module formalizes the data-driven tensor train decomposition (TTD) and hierarchical Tucker
decomposition (HTD) identification procedures for autonomous tensor-based homogeneous polynomial
dynamical systems (HPDSs), together with concrete non-degenerate two-dimensional counterexamples
documenting typographical discrepancies in the pseudocode, formalized under standard Lean axioms:

1. **Right-to-left TT-SVD HPDS identification**: recursive compact-SVD factorization
   `exactTTDOfLastModeMat` and data-driven estimator `alg1ReconstructTTD`, with exact tensor and
   drift recovery proved in `alg1_ttd_exact_reconstruction`.
2. **Bottom-up HTD-SVD HPDS identification exploiting almost-symmetry**: shared input-mode leaf
   basis `alg2SharedLeafBasis` ($U_1 = \dots = U_{k-1}$), output-mode leaf basis
   `alg2LastLeafBasis` ($U_k$), bottom-up node-unfolding SVD transfer assembly
   `exactHTDOfAlmostSymm` and `alg2ReconstructHTD`, and exact tensor and drift recovery
   `alg2_htd_exact_reconstruction`.
3. **Non-degenerate `n = 2` pseudocode discrepancy witnesses**:
   `erratum_alg1_alg2_sigma_transpose_counterexample` on `CubicOrderTensor 3 2` refuting
   $\hat{\Sigma}_0^\top$ in place of $\hat{\Sigma}_0^+$, and
   `erratum_alg2_step9_unfolding_counterexample` certifying both the height mismatch (`4 ≠ 2`) on
   `HTDTree 3` and `HTDTree 4` and the strict node-unfolding rank excess
   `rank(M_{\{0,1\}}) = 3 > 2 = rank(M)` on `CubicOrderTensor 4 2`.

## Main declarations

* `Papers.arxiv_2503_17774.exactTTDOfLastModeMat`,
  `Papers.arxiv_2503_17774.alg1ReconstructTTD`,
  `Papers.arxiv_2503_17774.alg1_ttd_exact_reconstruction`: right-to-left TT-SVD reconstruction
  from unfolded matrix and sampled state data.
* `Papers.arxiv_2503_17774.alg2SharedLeafBasis`,
  `Papers.arxiv_2503_17774.alg2LastLeafBasis`,
  `Papers.arxiv_2503_17774.alg2SubtreeRank`,
  `Papers.arxiv_2503_17774.alg2SubtreeRanks`,
  `Papers.arxiv_2503_17774.alg2HTDRanks`,
  `Papers.arxiv_2503_17774.exactHTDOfAlmostSymm`,
  `Papers.arxiv_2503_17774.alg2ReconstructHTD`,
  `Papers.arxiv_2503_17774.alg2_htd_exact_reconstruction`: bottom-up HTD reconstruction sharing
  a single leaf basis across the first `k - 1` modes.
* `Papers.arxiv_2503_17774.erratum_alg1_alg2_sigma_transpose_counterexample`,
  `Papers.arxiv_2503_17774.erratumAlg2Step9Tensor`,
  `Papers.arxiv_2503_17774.erratum_alg2_step9_unfolding_counterexample`: non-degenerate `n = 2`
  counterexamples for the pseudocode typographical discrepancies.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2503.17774v1`), Section 3.2
(`\label{sec: sysid}`, lines 249–313):
* Algorithm 3.1 (`\label{alg: TTD}`, lines 260–278): `exactTTDOfLastModeMat`,
  `alg1ReconstructTTD`, `alg1_ttd_exact_reconstruction`.
* Shared input-mode leaf identity $U_1 = \dots = U_{k-1}$ (line 285) and Algorithm 3.2
  (`\label{alg: HTD}`, lines 293–312): `alg2SharedLeafBasis`, `alg2LastLeafBasis`,
  `exactHTDOfAlmostSymm`, `alg2ReconstructHTD`, `alg2_htd_exact_reconstruction`.

## Formalization Notes

1. In `arXiv:2503.17774v1`, Algorithm 3.1 Step 2 (line 267) and Algorithm 3.2 Step 2 (line 299)
   write $M = X_1 \hat{V}_0 \hat{\Sigma}_0^\top \hat{U}_0^\top$ instead of using the Moore–Penrose
   pseudoinverse $\hat{\Sigma}_0^+$ as proved in Proposition 3.2;
   certified on `n = 2` (`CubicOrderTensor 3 2`) by
   `erratum_alg1_alg2_sigma_transpose_counterexample`.
2. In `arXiv:2503.17774v1`, Algorithm 3.2 Step 9 (line 306) writes the compact SVD of $M$ rather
   than the node unfolding $M_{\mathcal{Q}}$ constructed in Step 8 (line 305). On `n = 2`, $M$ has
   height $2$ whereas $U_{\mathcal{Q}_l} \otimes U_{\mathcal{Q}_r}$ at $\mathcal{Q} = \{1, 2\}$ has
   height $4$, and on `CubicOrderTensor 4 2` an almost-symmetric tensor can satisfy
   $\mathrm{rank}(M_{\{1, 2\}}) = 3 > 2 = \mathrm{rank}(M)$; certified by
   `erratum_alg2_step9_unfolding_counterexample`.
-/

public section

namespace Papers.arxiv_2503_17774

open scoped Kronecker Matrix

/-! ### 1. Right-to-left TT-SVD reconstruction of HPDS tensors -/

private structure RightTTSVDChain (m n rRight : ℕ) where
  ranks : Fin (m + 2) → ℕ
  rank_zero : ranks 0 = 1
  rank_last : ranks (Fin.last (m + 1)) = rRight
  tt : TensorTrain.TTDecomposition (m + 1) (fun _ ↦ n) ranks ℝ

private noncomputable def buildRightTTSVDChain (n : ℕ) :
    (m rRight : ℕ) → Matrix (Fin (rRight * n)) (Fin (n ^ m)) ℝ → RightTTSVDChain m n rRight
  | 0, rRight, M =>
      { ranks := ![1, rRight]
        rank_zero := rfl
        rank_last := rfl
        tt := ⟨fun p _ s β ↦ M (finMulEquiv rRight n (Fin.cast (by fin_cases p; rfl) β, s))
          ⟨0, by simp⟩⟩ }
  | m + 1, rRight, M =>
      let svd := Matrix.exists_unitary_reduced_svd M
      let rMid := M.rank
      let U := svd.choose
      let V := svd.choose_spec.choose
      let σ := svd.choose_spec.choose_spec.choose
      let W := Matrix.diagonal σ * Vᵀ
      let M_next : Matrix (Fin (rMid * n)) (Fin (n ^ m)) ℝ := Matrix.of fun row col ↦
        let γs := (finMulEquiv rMid n).symm row
        W γs.1 (cubicPsiEquiv (m + 1) n (Fin.snoc ((cubicPsiEquiv m n).symm col) γs.2))
      let prev := buildRightTTSVDChain n m rMid M_next
      let rCurr : Fin (m + 3) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) prev.ranks rRight
      { ranks := rCurr
        rank_zero := by
          change Fin.snoc (α := fun _ ↦ ℕ) prev.ranks rRight (0 : Fin (m + 2)).castSucc = 1
          rw [Fin.snoc_castSucc]
          exact prev.rank_zero
        rank_last := Fin.snoc_last (α := fun _ ↦ ℕ) rRight prev.ranks
        tt := ⟨fun p α s β ↦ if hp : p.1 < m + 1 then
            let p' : Fin (m + 1) := ⟨p.1, hp⟩
            prev.tt.cores p' (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks
              p'.castSucc) α) s (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks
              p'.succ) β)
          else
            have hp_last : p.succ = Fin.last (m + 2) := Fin.ext (by simp; have := p.2; omega)
            have hp_cast : p.castSucc = (Fin.last (m + 1)).castSucc :=
              Fin.ext (by simp; have := p.2; omega)
            U (finMulEquiv rRight n (Fin.cast (by
              dsimp only [rCurr]; rw [hp_last, Fin.snoc_last]) β, s))
              (Fin.cast (by
                dsimp only [rCurr]; rw [hp_cast, Fin.snoc_castSucc, prev.rank_last]) α)⟩ }

private lemma buildRightTTSVDChain_prefixMat_eq (n : ℕ) :
    ∀ (m rRight : ℕ) (M : Matrix (Fin (rRight * n)) (Fin (n ^ m)) ℝ)
      (idx : Fin (m + 1) → Fin n) (β : Fin rRight),
      let ch := buildRightTTSVDChain n m rRight M
      ch.tt.prefixMat (m + 1) le_rfl idx ⟨0, by change 0 < ch.ranks 0; rw [ch.rank_zero]; omega⟩
        (Fin.cast ch.rank_last.symm β) =
      M (finMulEquiv rRight n (β, idx (Fin.last m)))
        (cubicPsiEquiv m n (fun q : Fin m ↦ idx q.castSucc))
  | 0, rRight, M, idx, β => by
    dsimp only [buildRightTTSVDChain]
    rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_zero,
      Matrix.one_mul, TensorTrain.TTDecomposition.slice_apply]
    dsimp only
    congr 1
    exact Fin.ext (by
      have h2 := (cubicPsiEquiv 0 n (fun q : Fin 0 ↦ idx q.castSucc)).2
      simp at h2 ⊢)
  | m + 1, rRight, M, idx, β => by
    let svd := Matrix.exists_unitary_reduced_svd M
    let rMid := M.rank
    let U := svd.choose
    let V := svd.choose_spec.choose
    let σ := svd.choose_spec.choose_spec.choose
    have hM_fac : M = U * (Matrix.diagonal σ * Vᵀ) := by
      obtain ⟨_, _, _, _, hM⟩ := (Matrix.isUnitaryReducedSVD_def M U σ V).mp
        svd.choose_spec.choose_spec.choose_spec.1
      simpa [Matrix.mul_assoc] using hM
    let W := Matrix.diagonal σ * Vᵀ
    let M_next : Matrix (Fin (rMid * n)) (Fin (n ^ m)) ℝ := Matrix.of fun row col ↦
      let γs := (finMulEquiv rMid n).symm row
      W γs.1 (cubicPsiEquiv (m + 1) n (Fin.snoc ((cubicPsiEquiv m n).symm col) γs.2))
    let prev := buildRightTTSVDChain n m rMid M_next
    let ch := buildRightTTSVDChain n (m + 1) rRight M
    let idxInit : Fin (m + 1) → Fin n := fun q ↦ idx q.castSucc
    have hpref : ∀ (l : ℕ) (hl : l ≤ m + 1) α γ,
        ch.tt.prefixMat l (hl.trans (Nat.le_succ (m + 1))) idx
          (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks 0).symm α)
          (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks
            ⟨l, Nat.lt_succ_of_le hl⟩).symm γ) =
        prev.tt.prefixMat l hl idxInit α γ := by
      intro l hl
      induction l with
      | zero =>
        intro α γ
        rw [TensorTrain.TTDecomposition.prefixMat_zero,
          TensorTrain.TTDecomposition.prefixMat_zero]
        let αL : Fin (ch.ranks 0) :=
          Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks 0).symm α
        let γL : Fin (ch.ranks 0) :=
          Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks
            ⟨0, Nat.lt_succ_of_le hl⟩).symm γ
        let γR : Fin (prev.ranks 0) := γ
        change (1 : Matrix (Fin (ch.ranks 0)) (Fin (ch.ranks 0)) ℝ) αL γL =
          (1 : Matrix (Fin (prev.ranks 0)) (Fin (prev.ranks 0)) ℝ) α γR
        by_cases h : (α : ℕ) = (γ : ℕ)
        · have hL : αL = γL := Fin.ext h
          have hR : α = γR := Fin.ext h
          rw [hL, hR, Matrix.one_apply_eq, Matrix.one_apply_eq]
        · have hL : αL ≠ γL := fun hc ↦ h (congr_arg Fin.val hc)
          have hR : α ≠ γR := fun hc ↦ h (congr_arg Fin.val hc)
          rw [Matrix.one_apply_ne hL, Matrix.one_apply_ne hR]
      | succ l ihl =>
        intro α γ
        simp only [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
        let e : Fin (prev.ranks ⟨l, by omega⟩) ≃ Fin (ch.ranks ⟨l, by omega⟩) :=
          finCongr (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks ⟨l, by omega⟩).symm
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        have h1 : ch.tt.prefixMat l _ idx _ (e δ) =
            prev.tt.prefixMat l (Nat.le_of_succ_le hl) idxInit α δ :=
          ihl (Nat.le_of_succ_le hl) α δ
        dsimp only
        rw [h1]
        congr 1
        rw [TensorTrain.TTDecomposition.slice_apply, TensorTrain.TTDecomposition.slice_apply]
        dsimp only [ch, buildRightTTSVDChain]
        split_ifs with hp
        · have ha : Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks
              (⟨l, hp⟩ : Fin (m + 1)).castSucc) (e δ) = δ := Fin.ext rfl
          have hb : Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks
              (⟨l, hp⟩ : Fin (m + 1)).succ)
              (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks
                ⟨l + 1, Nat.lt_succ_of_le hl⟩).symm γ) = γ := Fin.ext rfl
          change prev.tt.cores ⟨l, hl⟩
            (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks
              (⟨l, hp⟩ : Fin (m + 1)).castSucc) (e δ))
            (idxInit ⟨l, hl⟩)
            (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks
              (⟨l, hp⟩ : Fin (m + 1)).succ)
              (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks
                ⟨l + 1, Nat.lt_succ_of_le hl⟩).symm γ)) =
            prev.tt.cores ⟨l, hl⟩ δ (idxInit ⟨l, hl⟩) γ
          rw [ha, hb]
        · omega
    change ch.tt.prefixMat (m + 2) le_rfl idx _ _ = _
    rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    let eMid : Fin rMid ≃ Fin (ch.ranks ⟨m + 1, by omega⟩) :=
      (finCongr prev.rank_last.symm).trans
        (finCongr (Fin.snoc_castSucc (α := fun _ ↦ ℕ) rRight prev.ranks (Fin.last (m + 1))).symm)
    rw [← eMid.sum_comp]
    have hsum : ∀ γ : Fin rMid,
        ch.tt.prefixMat (m + 1) (Nat.le_succ (m + 1)) idx
          ⟨0, by change 0 < ch.ranks 0; rw [ch.rank_zero]; omega⟩ (eMid γ) *
          ch.tt.slice ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ (idx ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
            (eMid γ) (Fin.cast ch.rank_last.symm β) =
        U (finMulEquiv rRight n (β, idx (Fin.last (m + 1)))) γ *
          W γ (cubicPsiEquiv (m + 1) n idxInit) := by
      intro γ
      have hL : ch.tt.prefixMat (m + 1) (Nat.le_succ (m + 1)) idx
          ⟨0, by change 0 < ch.ranks 0; rw [ch.rank_zero]; omega⟩ (eMid γ) =
          W γ (cubicPsiEquiv (m + 1) n idxInit) := by
        have hL' := hpref (m + 1) le_rfl
          ⟨0, by rw [prev.rank_zero]; omega⟩
          (Fin.cast prev.rank_last.symm γ)
        have hL'' : ch.tt.prefixMat (m + 1) (Nat.le_succ (m + 1)) idx
            ⟨0, by change 0 < ch.ranks 0; rw [ch.rank_zero]; omega⟩ (eMid γ) =
            prev.tt.prefixMat (m + 1) le_rfl idxInit
              ⟨0, by change 0 < prev.ranks 0; rw [prev.rank_zero]; omega⟩
              (Fin.cast prev.rank_last.symm γ) := hL'
        rw [hL'', buildRightTTSVDChain_prefixMat_eq n m rMid M_next idxInit γ]
        simp only [M_next, Matrix.of_apply, Equiv.symm_apply_apply]
        congr 2
        funext q
        refine Fin.lastCases (by simp [idxInit]) (fun p ↦ by simp [idxInit]) q
      have hR : ch.tt.slice ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
          (idx ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) (eMid γ) (Fin.cast ch.rank_last.symm β) =
          U (finMulEquiv rRight n (β, idx (Fin.last (m + 1)))) γ := by
        rw [TensorTrain.TTDecomposition.slice_apply]
        dsimp only [ch, buildRightTTSVDChain]
        rw [dite_eq_right (Nat.lt_irrefl (m + 1))]
        congr 2
      rw [hL, hR, mul_comm]
    simp_rw [hsum]
    rw [← Matrix.mul_apply, ← hM_fac]

/-- Right-to-left sequential compact-SVD construction extracting an exact tensor train
decomposition of `(lastModeMatricizeEquiv d n).symm M_init` from an `n × n^d` matrix `M_init`. -/
noncomputable def exactTTDOfLastModeMat {d n : ℕ} (M_init : Matrix (Fin n) (Fin (n ^ d)) ℝ) :
    ExactTTD ((lastModeMatricizeEquiv d n).symm M_init) :=
  let M_pad : Matrix (Fin (1 * n)) (Fin (n ^ d)) ℝ :=
    Matrix.of fun row col ↦ M_init ((finMulEquiv 1 n).symm row).2 col
  let ch := buildRightTTSVDChain n d 1 M_pad
  { ranks := ch.ranks
    rank_zero := ch.rank_zero
    rank_last := ch.rank_last
    tt := ch.tt
    eval_eq := by
      have : NeZero (ch.ranks 0) := ⟨by rw [ch.rank_zero]; exact one_ne_zero⟩
      have : NeZero (ch.ranks (Fin.last (d + 1))) := ⟨by rw [ch.rank_last]; exact one_ne_zero⟩
      funext idx
      rw [TensorTrain.TTDecomposition.eval_def]
      have hmain : ch.tt.prefixMat (d + 1) le_rfl idx
          ⟨0, by change 0 < ch.ranks 0; rw [ch.rank_zero]; omega⟩
          (Fin.cast ch.rank_last.symm 0) =
          M_pad (finMulEquiv 1 n (0, idx (Fin.last d)))
            (cubicPsiEquiv d n (fun q : Fin d ↦ idx q.castSucc)) :=
        buildRightTTSVDChain_prefixMat_eq n d 1 M_pad idx 0
      refine Eq.trans ?_ (show M_pad (finMulEquiv 1 n (0, idx (Fin.last d)))
          (cubicPsiEquiv d n (fun q : Fin d ↦ idx q.castSucc)) =
          (lastModeMatricizeEquiv d n).symm M_init idx by
        rw [lastModeMatricizeEquiv_symm_apply]; simp [M_pad])
      have h0 : Fin.cast ch.rank_last.symm (0 : Fin 1) = 0 := Fin.ext rfl
      rw [h0] at hmain
      exact hmain }

/-- Data-driven right-to-left TT-SVD estimator reconstructing a tensor train decomposition from
`X₁` and a compact SVD `(U₀, σ₀, V₀)` of `khatriRaoPow X₀ d` using `(diag σ₀).pinv`. -/
noncomputable def alg1ReconstructTTD {d n T r₀ : ℕ}
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin (n ^ d)) (Fin r₀) ℝ)
    (σ₀ : Fin r₀ → ℝ) (V₀ : Matrix (Fin T) (Fin r₀) ℝ) :
    ExactTTD ((lastModeMatricizeEquiv d n).symm (X₁ * V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ)) :=
  exactTTDOfLastModeMat (X₁ * V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ)

/-- Exact TTD parameter and drift recovery from sampled autonomous HPDS data: under the rank
condition `(khatriRaoPow X₀ d).rank = almostSymmColDim d n` (`1 ≤ d`), `alg1ReconstructTTD`
evaluates entrywise to `𝒜₀` and induces the exact HPDS drift map `hpdsDrift 𝒜₀`. -/
theorem alg1_ttd_exact_reconstruction {d n T r₀ : ℕ} (hd : 1 ≤ d)
    {𝒜₀ : CubicOrderTensor (d + 1) n} (h𝒜₀ : IsAlmostSymmetric 𝒜₀)
    {X₀ X₁ : Matrix (Fin n) (Fin T) ℝ}
    (hdata : X₁ = lastModeMatricize 𝒜₀ * khatriRaoPow X₀ d)
    (hrank : (khatriRaoPow X₀ d).rank = almostSymmColDim d n)
    {U₀ : Matrix (Fin (n ^ d)) (Fin r₀) ℝ} {σ₀ : Fin r₀ → ℝ} {V₀ : Matrix (Fin T) (Fin r₀) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD (khatriRaoPow X₀ d) U₀ σ₀ V₀) :
    let E := alg1ReconstructTTD X₁ U₀ σ₀ V₀
    have : NeZero (E.ranks 0) := ⟨by rw [E.rank_zero]; exact one_ne_zero⟩
    have : NeZero (E.ranks (Fin.last (d + 1))) := ⟨by rw [E.rank_last]; exact one_ne_zero⟩
    E.tt.eval = 𝒜₀ ∧ ∀ x : Fin n → ℝ, ttdHpdsDrift E.tt x = hpdsDrift 𝒜₀ x := by
  intro E
  have : NeZero (E.ranks 0) := ⟨by rw [E.rank_zero]; exact one_ne_zero⟩
  have : NeZero (E.ranks (Fin.last (d + 1))) := ⟨by rw [E.rank_last]; exact one_ne_zero⟩
  have heval := E.eval_eq.trans (prop_3_2_auconstruct hd h𝒜₀ hdata hrank hSVD).2.2.2
  exact ⟨heval, fun x ↦ by rw [ttdHpdsDrift_eq_hpdsDrift, heval]⟩

/-! ### 2. Bottom-up HTD reconstruction exploiting almost-symmetry -/

private lemma proj_mul_self_of_isUnitaryReducedSVD {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {U₁ : Matrix (Fin m) (Fin k) ℝ}
    {σ₁ : Fin k → ℝ} {V₁ : Matrix (Fin n) (Fin k) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD A U₁ σ₁ V₁) :
    (U₁ * U₁ᵀ) * A = A := by
  obtain ⟨hU, _, _, _, hA⟩ := (Matrix.isUnitaryReducedSVD_def A U₁ σ₁ V₁).mp hSVD
  have hUU : U₁ᵀ * U₁ = 1 := by simpa using Matrix.isUnitaryCols_iff.mp hU
  have hA' : A = U₁ * Matrix.diagonal σ₁ * V₁ᵀ := by simpa using hA
  calc (U₁ * U₁ᵀ) * A = U₁ * (U₁ᵀ * U₁) * Matrix.diagonal σ₁ * V₁ᵀ := by
        rw [hA']; simp only [Matrix.mul_assoc]
    _ = A := by rw [hUU, Matrix.mul_one, ← hA']

/-- Shared orthonormal leaf basis matrix extracted from the compact SVD of the mode-`0`
matricization of `𝓜`, reused across all `d` input modes `0, …, d - 1` of an almost-symmetric
`(d + 1)`-th order tensor. -/
noncomputable def alg2SharedLeafBasis {d n : ℕ} (𝓜 : CubicOrderTensor (d + 1) n) :
    Matrix (Fin n) (Fin (modeMatricize (n := fun _ ↦ n) 𝓜 0).rank) ℝ :=
  (Matrix.exists_unitary_reduced_svd (modeMatricize (n := fun _ ↦ n) 𝓜 0)).choose

/-- Orthonormal leaf basis matrix for the output mode `d` (`k`-th mode), extracted directly from
the compact SVD of the unfolded matrix `M_init`. -/
noncomputable def alg2LastLeafBasis {d n : ℕ} (M_init : Matrix (Fin n) (Fin (n ^ d)) ℝ) :
    Matrix (Fin n) (Fin M_init.rank) ℝ :=
  (Matrix.exists_unitary_reduced_svd M_init).choose

/-- Hierarchical rank assigned to a subtree `tSub` during bottom-up HTD reconstruction from
`M_init`. -/
noncomputable def alg2SubtreeRank {d n : ℕ} (M_init : Matrix (Fin n) (Fin (n ^ d)) ℝ) :
    HTDTree (d + 1) → ℕ
  | .leaf p =>
      let 𝓜 := (lastModeMatricizeEquiv d n).symm M_init
      if p.1 < d then (modeMatricize (n := fun _ ↦ n) 𝓜 0).rank else M_init.rank
  | .branch l r =>
      let 𝓜 := (lastModeMatricizeEquiv d n).symm M_init
      if hnd : (HTDTree.branch l r).modes.Nodup then
        (nodeMatricize (n := fun _ ↦ n) 𝓜 (.branch l r) hnd).rank
      else 0

/-- Subtree rank assignment induced by `alg2SubtreeRank` across all paths in `tSub`. -/
noncomputable def alg2SubtreeRanks {d n : ℕ} (M_init : Matrix (Fin n) (Fin (n ^ d)) ℝ)
    (tSub : HTDTree (d + 1)) : HTDRanks tSub :=
  fun w ↦ alg2SubtreeRank M_init (tSub.subtree w)

/-- Full hierarchical rank assignment with root rank `1` and child ranks given by
`alg2SubtreeRank`. -/
noncomputable def alg2HTDRanks {d n : ℕ} (M_init : Matrix (Fin n) (Fin (n ^ d)) ℝ) :
    (t : HTDTree (d + 1)) → HTDRanks t
  | _, .here => 1
  | .branch l _, .left w => alg2SubtreeRank M_init (l.subtree w)
  | .branch _ r, .right w => alg2SubtreeRank M_init (r.subtree w)

private lemma leaf_proj_fixes_nodeMatricize_lt {d n : ℕ}
    {M_init : Matrix (Fin n) (Fin (n ^ d)) ℝ}
    (hSymm : IsAlmostSymmetric ((lastModeMatricizeEquiv d n).symm M_init))
    {p : Fin (d + 1)} (hp : p.1 < d) (hnd : (HTDTree.leaf p).modes.Nodup) :
    let 𝓜 := (lastModeMatricizeEquiv d n).symm M_init
    let U := (alg2SharedLeafBasis 𝓜).submatrix (finCongr (htdBasisDim_leaf (fun _ ↦ n) p)) id
    (U * Uᵀ) * nodeMatricize (n := fun _ ↦ n) 𝓜 (.leaf p) hnd =
      nodeMatricize (n := fun _ ↦ n) 𝓜 (.leaf p) hnd := by
  intro 𝓜 U
  let M₀ := modeMatricize (n := fun _ ↦ n) 𝓜 0
  have hproj₀ := proj_mul_self_of_isUnitaryReducedSVD
    (Matrix.exists_unitary_reduced_svd M₀).choose_spec.choose_spec.choose_spec.1
  let p₀ : Fin d := ⟨0, Nat.zero_lt_of_lt hp⟩
  let q₀ : Fin d := ⟨p.1, hp⟩
  let σ : Equiv.Perm (Fin d) := Equiv.swap p₀ q₀
  ext rIdx cIdx
  let eRow := finCongr (htdBasisDim_leaf (fun _ ↦ n) p)
  have hU_mul : ((U * Uᵀ) * nodeMatricize (n := fun _ ↦ n) 𝓜 (.leaf p) hnd) rIdx cIdx =
      ∑ v : Fin n, (alg2SharedLeafBasis 𝓜 * (alg2SharedLeafBasis 𝓜)ᵀ) (eRow rIdx) v *
        nodeMatricize (n := fun _ ↦ n) 𝓜 (.leaf p) hnd (eRow.symm v) cIdx := by
    rw [Matrix.mul_apply, ← eRow.symm.sum_comp]
    exact Finset.sum_congr rfl fun v _ ↦ by rfl
  rw [hU_mul]
  let baseIdx := subtreeSplitEquiv (fun _ ↦ n) (.leaf p) hnd (rIdx, cIdx)
  let baseInit : Fin d → Fin n := fun q ↦ baseIdx q.castSucc
  let rest : Fin d → Fin n := fun q ↦
    if hq : (0 : Fin (d + 1)).succAbove q = Fin.last d then baseIdx (Fin.last d)
    else (baseInit ∘ σ) ⟨((0 : Fin (d + 1)).succAbove q).1, by
      have hlt := ((0 : Fin (d + 1)).succAbove q).2
      have hne : ((0 : Fin (d + 1)).succAbove q).1 ≠ d := fun he ↦ hq (Fin.ext he)
      omega⟩
  let col₀ := psiEquiv (fun _ : Fin d ↦ n) rest
  have hcol_eq : ∀ v : Fin n,
      nodeMatricize (n := fun _ ↦ n) 𝓜 (.leaf p) hnd (eRow.symm v) cIdx = M₀ v col₀ := by
    intro v
    simp only [nodeMatricize_apply, M₀, col₀, modeMatricize_psiEquiv]
    let lhsIdx := subtreeSplitEquiv (fun _ ↦ n) (.leaf p) hnd (eRow.symm v, cIdx)
    have hlhs_p : lhsIdx p = v :=
      subtreeSplitEquiv_apply_mode (fun _ ↦ n) (.leaf p) hnd (eRow.symm v) cIdx ⟨0, by simp⟩
    have hlhs_other : ∀ m : Fin (d + 1), m ≠ p → lhsIdx m = baseIdx m := fun m hm ↦
      subtreeSplitEquiv_apply_not_mem (fun _ ↦ n) (.leaf p) hnd (eRow.symm v) rIdx cIdx
        (by simp [hm])
    have hpne : Fin.last d ≠ p := fun h ↦ by have := congr_arg Fin.val h; simp at this; omega
    let lhsInit : Fin d → Fin n := fun q ↦ lhsIdx q.castSucc
    have hlhs_snoc : lhsIdx = Fin.snoc (α := fun _ ↦ Fin n) lhsInit (baseIdx (Fin.last d)) := by
      funext m
      refine Fin.lastCases ?_ (fun q ↦ ?_) m
      · simp [hlhs_other (Fin.last d) hpne]
      · simp [lhsInit]
    have hrhs_snoc : (0 : Fin (d + 1)).insertNth (α := fun _ ↦ Fin n) v rest =
        Fin.snoc (α := fun _ ↦ Fin n) (lhsInit ∘ σ) (baseIdx (Fin.last d)) := by
      funext m
      by_cases hm0 : m = 0
      · subst hm0
        rw [Fin.insertNth_apply_same, show (0 : Fin (d + 1)) = p₀.castSucc from Fin.ext rfl,
          Fin.snoc_castSucc]
        change v = lhsIdx (σ p₀).castSucc
        rw [show (σ p₀).castSucc = p from Fin.ext (by simp [σ, p₀, q₀]), hlhs_p]
      · obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hm0
        change (0 : Fin (d + 1)).insertNth (α := fun _ ↦ Fin n) v rest
          ((0 : Fin (d + 1)).succAbove q) =
          Fin.snoc (α := fun _ ↦ Fin n) (lhsInit ∘ σ) (baseIdx (Fin.last d)) q.succ
        rw [Fin.insertNth_apply_succAbove]
        by_cases hlast : (0 : Fin (d + 1)).succAbove q = Fin.last d
        · dsimp only [rest]
          rw [dite_eq_left hlast, show q.succ = Fin.last d from hlast, Fin.snoc_last]
        · dsimp only [rest]
          rw [dite_eq_right hlast]
          have hlt_q : q.1 + 1 < d := by
            have h1 := q.succ.2
            have hne : q.1 + 1 ≠ d := fun he ↦ hlast (Fin.ext he)
            omega
          let q' : Fin d := ⟨q.1 + 1, hlt_q⟩
          rw [show q.succ = q'.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
          have hq'_ne : q' ≠ p₀ := fun h ↦ by
            have := congr_arg Fin.val h; dsimp [q', p₀] at this; omega
          refine (hlhs_other (σ q').castSucc fun hc ↦ hq'_ne <| σ.injective ?_).symm
          have h1 : σ q' = q₀ := Fin.ext (by
            have hval := congr_arg Fin.val hc; simp only [Fin.val_castSucc] at hval; exact hval)
          exact h1.trans (Equiv.swap_apply_left p₀ q₀).symm
    change 𝓜 lhsIdx = 𝓜 _
    rw [hlhs_snoc, hrhs_snoc]
    exact ((isAlmostSymmetric_def 𝓜).mp hSymm σ lhsInit (baseIdx (Fin.last d))).symm
  simp_rw [hcol_eq]
  have hmul0 := congr_fun (congr_fun hproj₀ (eRow rIdx)) col₀
  rw [Matrix.mul_apply] at hmul0
  exact hmul0.trans (hcol_eq (eRow rIdx)).symm

private lemma leaf_proj_fixes_nodeMatricize_last {d n : ℕ}
    (M_init : Matrix (Fin n) (Fin (n ^ d)) ℝ)
    {p : Fin (d + 1)} (hp : ¬ p.1 < d) (hnd : (HTDTree.leaf p).modes.Nodup) :
    let 𝓜 := (lastModeMatricizeEquiv d n).symm M_init
    let U := (alg2LastLeafBasis M_init).submatrix (finCongr (htdBasisDim_leaf (fun _ ↦ n) p)) id
    (U * Uᵀ) * nodeMatricize (n := fun _ ↦ n) 𝓜 (.leaf p) hnd =
      nodeMatricize (n := fun _ ↦ n) 𝓜 (.leaf p) hnd := by
  intro 𝓜 U
  have hp_eq : p = Fin.last d := Fin.ext (by simp; have := p.2; omega)
  have hproj := proj_mul_self_of_isUnitaryReducedSVD
    (Matrix.exists_unitary_reduced_svd M_init).choose_spec.choose_spec.choose_spec.1
  ext rIdx cIdx
  let eRow := finCongr (htdBasisDim_leaf (fun _ ↦ n) p)
  have hU_mul : ((U * Uᵀ) * nodeMatricize (n := fun _ ↦ n) 𝓜 (.leaf p) hnd) rIdx cIdx =
      ∑ v : Fin n, (alg2LastLeafBasis M_init * (alg2LastLeafBasis M_init)ᵀ) (eRow rIdx) v *
        nodeMatricize (n := fun _ ↦ n) 𝓜 (.leaf p) hnd (eRow.symm v) cIdx := by
    rw [Matrix.mul_apply, ← eRow.symm.sum_comp]
    exact Finset.sum_congr rfl fun v _ ↦ by rfl
  rw [hU_mul]
  let baseIdx := subtreeSplitEquiv (fun _ ↦ n) (.leaf p) hnd (rIdx, cIdx)
  let col := cubicPsiEquiv d n (fun q : Fin d ↦ baseIdx q.castSucc)
  have hcol_eq : ∀ v : Fin n,
      nodeMatricize (n := fun _ ↦ n) 𝓜 (.leaf p) hnd (eRow.symm v) cIdx = M_init v col := by
    intro v
    simp only [nodeMatricize_apply, 𝓜, lastModeMatricizeEquiv_symm_apply]
    let lhsIdx := subtreeSplitEquiv (fun _ ↦ n) (.leaf p) hnd (eRow.symm v, cIdx)
    have hlhs_last : lhsIdx (Fin.last d) = v := hp_eq ▸
      subtreeSplitEquiv_apply_mode (fun _ ↦ n) (.leaf p) hnd (eRow.symm v) cIdx ⟨0, by simp⟩
    have hlhs_init : (fun q : Fin d ↦ lhsIdx q.castSucc) = fun q ↦ baseIdx q.castSucc :=
      funext fun q ↦ subtreeSplitEquiv_apply_not_mem (fun _ ↦ n) (.leaf p) hnd (eRow.symm v)
        rIdx cIdx (by simp [hp_eq, Fin.castSucc_ne_last])
    change M_init (lhsIdx (Fin.last d)) (cubicPsiEquiv d n (fun q : Fin d ↦ lhsIdx q.castSucc)) = _
    rw [hlhs_last, hlhs_init]
  simp_rw [hcol_eq]
  have hmul := congr_fun (congr_fun hproj (eRow rIdx)) col
  rw [Matrix.mul_apply] at hmul
  exact hmul.trans (hcol_eq (eRow rIdx)).symm

private lemma treeFlattenEquiv_branch_symm_left' {k n : ℕ} (l r : HTDTree k)
    (uL : Fin (htdBasisDim (fun _ ↦ n) l)) (uR : Fin (htdBasisDim (fun _ ↦ n) r))
    (qL : Fin l.modes.length) (q : Fin (HTDTree.branch l r).modes.length) (hq : q.1 = qL.1) :
    (treeFlattenEquiv (fun _ ↦ n) (.branch l r)).symm
      ((finCongr (htdBasisDim_branch (fun _ ↦ n) l r)).symm (finMulEquiv _ _ (uL, uR))) q =
      (treeFlattenEquiv (fun _ ↦ n) l).symm uL qL :=
  Fin.ext (treeFlattenEquiv_branch_symm_left (fun _ ↦ n) l r uL uR qL q hq)

private lemma treeFlattenEquiv_branch_symm_right' {k n : ℕ} (l r : HTDTree k)
    (uL : Fin (htdBasisDim (fun _ ↦ n) l)) (uR : Fin (htdBasisDim (fun _ ↦ n) r))
    (qR : Fin r.modes.length) (q : Fin (HTDTree.branch l r).modes.length)
    (hq : q.1 = l.modes.length + qR.1) :
    (treeFlattenEquiv (fun _ ↦ n) (.branch l r)).symm
      ((finCongr (htdBasisDim_branch (fun _ ↦ n) l r)).symm (finMulEquiv _ _ (uL, uR))) q =
      (treeFlattenEquiv (fun _ ↦ n) r).symm uR qR :=
  Fin.ext (treeFlattenEquiv_branch_symm_right (fun _ ↦ n) l r uL uR qR q hq)

private lemma branch_indep_l {k n : ℕ} (l r : HTDTree k)
    (ht : (HTDTree.branch l r).modes.Nodup) (uR : Fin (htdBasisDim (fun _ ↦ n) r))
    (c : Fin (∏ _ : {p : Fin k // p ∉ (HTDTree.branch l r).modes}, n))
    (uL : Fin (htdBasisDim (fun _ ↦ n) l)) :
    ∃ cL : Fin (∏ _ : {p : Fin k // p ∉ l.modes}, n),
      ∀ vL : Fin (htdBasisDim (fun _ ↦ n) l),
        subtreeSplitEquiv (fun _ ↦ n) (.branch l r) ht
          (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (vL, uR)), c) =
        subtreeSplitEquiv (fun _ ↦ n) l (List.nodup_append.mp ht).1 (vL, cL) := by
  classical
  have hl_nd := (List.nodup_append.mp ht).1
  let j0 := subtreeSplitEquiv (fun _ ↦ n) (.branch l r) ht
    (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (uL, uR)), c)
  let cL := ((subtreeSplitEquiv (fun _ ↦ n) l hl_nd).symm j0).2
  refine ⟨cL, fun vL ↦ funext fun p ↦ ?_⟩
  by_cases hpL : p ∈ l.modes
  · obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hpL
    let q' : Fin (HTDTree.branch l r).modes.length := ⟨q, by simp [List.length_append]; omega⟩
    have hm : (HTDTree.branch l r).modes[q'] = p := by
      simp [q', List.getElem_append_left hq_lt, hq_eq]
    have h1 := subtreeSplitEquiv_apply_mode (fun _ ↦ n) (.branch l r) ht
      (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (vL, uR))) c q'
    have h2 := subtreeSplitEquiv_apply_mode (fun _ ↦ n) l hl_nd vL cL ⟨q, hq_lt⟩
    rw [hm] at h1
    have h2' : subtreeSplitEquiv (fun _ ↦ n) l hl_nd (vL, cL) p =
        (treeFlattenEquiv (fun _ ↦ n) l).symm vL ⟨q, hq_lt⟩ := by
      have hq' : l.modes[(⟨q, hq_lt⟩ : Fin l.modes.length)] = p := hq_eq
      rw [← hq']; exact h2
    exact h1.trans
      ((treeFlattenEquiv_branch_symm_left' l r vL uR ⟨q, hq_lt⟩ q' rfl).trans h2'.symm)
  · have hj_eq : subtreeSplitEquiv (fun _ ↦ n) (.branch l r) ht
        (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (vL, uR)), c) p =
        j0 p := by
      by_cases hpR : p ∈ r.modes
      · obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hpR
        let q' : Fin (HTDTree.branch l r).modes.length :=
          ⟨l.modes.length + q, by simp [hq_lt]⟩
        have hm : (HTDTree.branch l r).modes[q'] = p := by
          simp [q', List.getElem_append_right (Nat.le_add_right _ _), hq_eq]
        have h1 := subtreeSplitEquiv_apply_mode (fun _ ↦ n) (.branch l r) ht
          (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (vL, uR))) c q'
        have h2 := subtreeSplitEquiv_apply_mode (fun _ ↦ n) (.branch l r) ht
          (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (uL, uR))) c q'
        rw [hm] at h1 h2
        exact (h1.trans (treeFlattenEquiv_branch_symm_right' l r vL uR ⟨q, hq_lt⟩ q' rfl)).trans
          (h2.trans (treeFlattenEquiv_branch_symm_right' l r uL uR ⟨q, hq_lt⟩ q' rfl)).symm
      · exact subtreeSplitEquiv_apply_not_mem (fun _ ↦ n) (.branch l r) ht _ _ c
          (by simp [hpL, hpR])
    exact hj_eq.trans
      ((congr_fun ((subtreeSplitEquiv (fun _ ↦ n) l hl_nd).apply_symm_apply j0) p).symm.trans
        (subtreeSplitEquiv_apply_not_mem (fun _ ↦ n) l hl_nd _ vL cL hpL))

private lemma branch_indep_r {k n : ℕ} (l r : HTDTree k)
    (ht : (HTDTree.branch l r).modes.Nodup) (uL : Fin (htdBasisDim (fun _ ↦ n) l))
    (c : Fin (∏ _ : {p : Fin k // p ∉ (HTDTree.branch l r).modes}, n))
    (uR : Fin (htdBasisDim (fun _ ↦ n) r)) :
    ∃ cR : Fin (∏ _ : {p : Fin k // p ∉ r.modes}, n),
      ∀ vR : Fin (htdBasisDim (fun _ ↦ n) r),
        subtreeSplitEquiv (fun _ ↦ n) (.branch l r) ht
          (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (uL, vR)), c) =
        subtreeSplitEquiv (fun _ ↦ n) r (List.nodup_append.mp ht).2.1 (vR, cR) := by
  classical
  have hr_nd := (List.nodup_append.mp ht).2.1
  let j0 := subtreeSplitEquiv (fun _ ↦ n) (.branch l r) ht
    (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (uL, uR)), c)
  let cR := ((subtreeSplitEquiv (fun _ ↦ n) r hr_nd).symm j0).2
  refine ⟨cR, fun vR ↦ funext fun p ↦ ?_⟩
  by_cases hpR : p ∈ r.modes
  · obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hpR
    let q' : Fin (HTDTree.branch l r).modes.length :=
      ⟨l.modes.length + q, by simp [hq_lt]⟩
    have hm : (HTDTree.branch l r).modes[q'] = p := by
      simp [q', List.getElem_append_right (Nat.le_add_right _ _), hq_eq]
    have h1 := subtreeSplitEquiv_apply_mode (fun _ ↦ n) (.branch l r) ht
      (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (uL, vR))) c q'
    have h2 := subtreeSplitEquiv_apply_mode (fun _ ↦ n) r hr_nd vR cR ⟨q, hq_lt⟩
    rw [hm] at h1
    have h2' : subtreeSplitEquiv (fun _ ↦ n) r hr_nd (vR, cR) p =
        (treeFlattenEquiv (fun _ ↦ n) r).symm vR ⟨q, hq_lt⟩ := by
      have hq' : r.modes[(⟨q, hq_lt⟩ : Fin r.modes.length)] = p := hq_eq
      rw [← hq']; exact h2
    exact h1.trans
      ((treeFlattenEquiv_branch_symm_right' l r uL vR ⟨q, hq_lt⟩ q' rfl).trans h2'.symm)
  · have hj_eq : subtreeSplitEquiv (fun _ ↦ n) (.branch l r) ht
        (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (uL, vR)), c) p =
        j0 p := by
      by_cases hpL : p ∈ l.modes
      · obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hpL
        let q' : Fin (HTDTree.branch l r).modes.length := ⟨q, by simp [List.length_append]; omega⟩
        have hm : (HTDTree.branch l r).modes[q'] = p := by
          simp [q', List.getElem_append_left hq_lt, hq_eq]
        have h1 := subtreeSplitEquiv_apply_mode (fun _ ↦ n) (.branch l r) ht
          (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (uL, vR))) c q'
        have h2 := subtreeSplitEquiv_apply_mode (fun _ ↦ n) (.branch l r) ht
          (finCongr (htdBasisDim_branch (fun _ ↦ n) l r).symm (finMulEquiv _ _ (uL, uR))) c q'
        rw [hm] at h1 h2
        exact (h1.trans (treeFlattenEquiv_branch_symm_left' l r uL vR ⟨q, hq_lt⟩ q' rfl)).trans
          (h2.trans (treeFlattenEquiv_branch_symm_left' l r uL uR ⟨q, hq_lt⟩ q' rfl)).symm
      · exact subtreeSplitEquiv_apply_not_mem (fun _ ↦ n) (.branch l r) ht _ _ c
          (by simp [hpL, hpR])
    exact hj_eq.trans
      ((congr_fun ((subtreeSplitEquiv (fun _ ↦ n) r hr_nd).apply_symm_apply j0) p).symm.trans
        (subtreeSplitEquiv_apply_not_mem (fun _ ↦ n) r hr_nd _ vR cR hpR))

private lemma kronecker_orthProj_fixes_branch_nodeMatricize {k n : ℕ}
    (𝒜 : OrderTensor k (fun _ ↦ n)) (l r : HTDTree k) (ht : (HTDTree.branch l r).modes.Nodup)
    {rL rR : ℕ} (UL : Matrix (Fin (htdBasisDim (fun _ ↦ n) l)) (Fin rL) ℝ)
    (UR : Matrix (Fin (htdBasisDim (fun _ ↦ n) r)) (Fin rR) ℝ)
    (hL : (UL * ULᵀ) * nodeMatricize 𝒜 l (List.nodup_append.mp ht).1 =
      nodeMatricize 𝒜 l (List.nodup_append.mp ht).1)
    (hR : (UR * URᵀ) * nodeMatricize 𝒜 r (List.nodup_append.mp ht).2.1 =
      nodeMatricize 𝒜 r (List.nodup_append.mp ht).2.1) :
    let K := (kroneckerMat UL UR).submatrix (finCongr (htdBasisDim_branch (fun _ ↦ n) l r)) id
    (K * Kᵀ) * nodeMatricize 𝒜 (.branch l r) ht = nodeMatricize 𝒜 (.branch l r) ht := by
  intro K
  let PL := UL * ULᵀ
  let PR := UR * URᵀ
  let eBr := finCongr (htdBasisDim_branch (fun _ ↦ n) l r)
  have hKK : K * Kᵀ = (kroneckerMat PL PR).submatrix eBr eBr := by
    have hmul : kroneckerMat UL UR * (kroneckerMat UL UR)ᵀ = kroneckerMat PL PR := by
      rw [transpose_kroneckerMat, kroneckerMat_mul]
    ext i j
    rw [Matrix.submatrix_apply, ← hmul]
    simp [K, eBr, Matrix.mul_apply]
  rw [hKK]
  ext u c
  obtain ⟨u', rfl⟩ := eBr.symm.surjective u
  obtain ⟨⟨uL, uR⟩, rfl⟩ := (finMulEquiv _ _).surjective u'
  rw [Matrix.mul_apply, ← eBr.symm.sum_comp, ← (finMulEquiv _ _).sum_comp, Fintype.sum_prod_type]
  have hstep1 : ∀ vL, (∑ vR, (kroneckerMat PL PR).submatrix eBr eBr
      (eBr.symm (finMulEquiv _ _ (uL, uR))) (eBr.symm (finMulEquiv _ _ (vL, vR))) *
      nodeMatricize 𝒜 (.branch l r) ht (eBr.symm (finMulEquiv _ _ (vL, vR))) c) =
      PL uL vL * nodeMatricize 𝒜 (.branch l r) ht (eBr.symm (finMulEquiv _ _ (vL, uR))) c := by
    intro vL
    have hsub : ∀ vR, (kroneckerMat PL PR).submatrix eBr eBr
        (eBr.symm (finMulEquiv _ _ (uL, uR))) (eBr.symm (finMulEquiv _ _ (vL, vR))) =
        PL uL vL * PR uR vR := fun vR ↦ by
      rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        kroneckerMat_finMulEquiv]
    simp_rw [hsub, mul_assoc, ← Finset.mul_sum]
    congr 1
    obtain ⟨cR, hcR⟩ := branch_indep_r l r ht vL c uR
    have hA_r : ∀ vR, nodeMatricize 𝒜 (.branch l r) ht (eBr.symm (finMulEquiv _ _ (vL, vR))) c =
        nodeMatricize 𝒜 r (List.nodup_append.mp ht).2.1 vR cR := fun vR ↦ by
      rw [nodeMatricize_apply, nodeMatricize_apply]
      exact congr_arg 𝒜 (hcR vR)
    simp_rw [hA_r]
    rw [← Matrix.mul_apply, hR]
  simp_rw [hstep1]
  obtain ⟨cL, hcL⟩ := branch_indep_l l r ht uR c uL
  have hA_l : ∀ vL, nodeMatricize 𝒜 (.branch l r) ht (eBr.symm (finMulEquiv _ _ (vL, uR))) c =
      nodeMatricize 𝒜 l (List.nodup_append.mp ht).1 vL cL := fun vL ↦ by
    rw [nodeMatricize_apply, nodeMatricize_apply]
    exact congr_arg 𝒜 (hcL vL)
  simp_rw [hA_l]
  rw [← Matrix.mul_apply, hL]

private noncomputable def buildAlg2SubtreeFactors {d n : ℕ}
    (M_init : Matrix (Fin n) (Fin (n ^ d)) ℝ) :
    (tSub : HTDTree (d + 1)) → HTDFactors (d + 1) (fun _ ↦ n) tSub (alg2SubtreeRanks M_init tSub)
  | .leaf p =>
      let 𝓜 := (lastModeMatricizeEquiv d n).symm M_init
      let rLeaf := alg2SubtreeRanks M_init (.leaf p)
      if hp : p.1 < d then
        HTDFactors.leaf p rLeaf ((alg2SharedLeafBasis 𝓜).submatrix id
          (finCongr (by
            change alg2SubtreeRank M_init (.leaf p) = (modeMatricize (n := fun _ ↦ n) 𝓜 0).rank
            simp [alg2SubtreeRank, hp, 𝓜])))
      else
        HTDFactors.leaf p rLeaf ((alg2LastLeafBasis M_init).submatrix id
          (finCongr (by
            change alg2SubtreeRank M_init (.leaf p) = M_init.rank
            simp [alg2SubtreeRank, hp])))
  | .branch l r =>
      let 𝓜 := (lastModeMatricizeEquiv d n).symm M_init
      let rBr := alg2SubtreeRanks M_init (.branch l r)
      let fL := buildAlg2SubtreeFactors M_init l
      let fR := buildAlg2SubtreeFactors M_init r
      if hnd : (HTDTree.branch l r).modes.Nodup then
        let M_Q := nodeMatricize (n := fun _ ↦ n) 𝓜 (.branch l r) hnd
        let U_Q := (Matrix.exists_unitary_reduced_svd M_Q).choose
        let G_Q := (kroneckerMat fL.basisMatᵀ fR.basisMatᵀ).submatrix
          id (finCongr (htdBasisDim_branch (fun _ ↦ n) l r)) *
          U_Q.submatrix id (finCongr (by
            change alg2SubtreeRank M_init (.branch l r) = M_Q.rank
            dsimp only [alg2SubtreeRank]; rw [dite_eq_left hnd]))
        HTDFactors.branch rBr fL fR G_Q
      else HTDFactors.branch rBr fL fR 0

private lemma buildAlg2SubtreeFactors_orthProj {d n : ℕ}
    {M_init : Matrix (Fin n) (Fin (n ^ d)) ℝ}
    (hSymm : IsAlmostSymmetric ((lastModeMatricizeEquiv d n).symm M_init))
    (tSub : HTDTree (d + 1)) (hnd : tSub.modes.Nodup) :
    let 𝓜 := (lastModeMatricizeEquiv d n).symm M_init
    let f := buildAlg2SubtreeFactors M_init tSub
    (f.basisMat * f.basisMatᵀ) * nodeMatricize (n := fun _ ↦ n) 𝓜 tSub hnd =
      nodeMatricize (n := fun _ ↦ n) 𝓜 tSub hnd := by
  have hmul_sub : ∀ {a a' b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
      (er : Fin a' → Fin a) (ec : Fin c ≃ Fin b),
      ((A.submatrix id ec).submatrix er id) * ((A.submatrix id ec).submatrix er id)ᵀ =
        (A.submatrix er id) * (A.submatrix er id)ᵀ := fun A er ec ↦ by
    ext i j; simp [Matrix.mul_apply, ← ec.sum_comp]
  induction tSub with
  | leaf p =>
    intro 𝓜 f
    by_cases hp : p.1 < d
    · have hf : f.basisMat * f.basisMatᵀ =
          ((alg2SharedLeafBasis 𝓜).submatrix (finCongr (htdBasisDim_leaf (fun _ ↦ n) p)) id) *
          ((alg2SharedLeafBasis 𝓜).submatrix (finCongr (htdBasisDim_leaf (fun _ ↦ n) p)) id)ᵀ := by
        dsimp only [f, buildAlg2SubtreeFactors]
        rw [dite_eq_left hp, HTDFactors.basisMat_leaf]
        exact hmul_sub (alg2SharedLeafBasis 𝓜) _ _
      rw [hf]
      exact leaf_proj_fixes_nodeMatricize_lt hSymm hp hnd
    · have hf : f.basisMat * f.basisMatᵀ =
          ((alg2LastLeafBasis M_init).submatrix (finCongr (htdBasisDim_leaf (fun _ ↦ n) p)) id) *
          ((alg2LastLeafBasis M_init).submatrix
            (finCongr (htdBasisDim_leaf (fun _ ↦ n) p)) id)ᵀ := by
        dsimp only [f, buildAlg2SubtreeFactors]
        rw [dite_eq_right hp, HTDFactors.basisMat_leaf]
        exact hmul_sub (alg2LastLeafBasis M_init) _ _
      rw [hf]
      exact leaf_proj_fixes_nodeMatricize_last M_init hp hnd
  | branch l r ihl ihr =>
    intro 𝓜 f
    let fL := buildAlg2SubtreeFactors M_init l
    let fR := buildAlg2SubtreeFactors M_init r
    let K := (kroneckerMat fL.basisMat fR.basisMat).submatrix
      (finCongr (htdBasisDim_branch (fun _ ↦ n) l r)) id
    let M_Q := nodeMatricize (n := fun _ ↦ n) 𝓜 (.branch l r) hnd
    have hKK := kronecker_orthProj_fixes_branch_nodeMatricize 𝓜 l r hnd fL.basisMat fR.basisMat
      (ihl (List.nodup_append.mp hnd).1) (ihr (List.nodup_append.mp hnd).2.1)
    let svd := Matrix.exists_unitary_reduced_svd M_Q
    let U_Q := svd.choose
    let V_Q := svd.choose_spec.choose
    let σ_Q := svd.choose_spec.choose_spec.choose
    have hSVD_Q := svd.choose_spec.choose_spec.choose_spec.1
    have hU_fac : U_Q = M_Q * V_Q * Matrix.diagonal (fun i ↦ (σ_Q i)⁻¹) :=
      leftFactor_eq_of_isUnitaryReducedSVD hSVD_Q
    have hKU_Q : (K * Kᵀ) * U_Q = U_Q := by
      calc (K * Kᵀ) * U_Q
          = (K * Kᵀ) * (M_Q * V_Q * Matrix.diagonal (fun i ↦ (σ_Q i)⁻¹)) := by rw [← hU_fac]
        _ = ((K * Kᵀ) * M_Q) * (V_Q * Matrix.diagonal (fun i ↦ (σ_Q i)⁻¹)) := by
            simp only [Matrix.mul_assoc]
        _ = U_Q := by rw [hKK, ← Matrix.mul_assoc, ← hU_fac]
    let ec : Fin (alg2SubtreeRanks M_init (.branch l r) .here) ≃ Fin M_Q.rank :=
      finCongr (by
        change alg2SubtreeRank M_init (.branch l r) = M_Q.rank
        dsimp only [alg2SubtreeRank]; rw [dite_eq_left hnd])
    have hfb : f.basisMat = U_Q.submatrix id ec := by
      let G_Q : Matrix
          (Fin (alg2SubtreeRanks M_init (.branch l r) (.left .here) *
            alg2SubtreeRanks M_init (.branch l r) (.right .here)))
          (Fin (alg2SubtreeRanks M_init (.branch l r) .here)) ℝ :=
        (kroneckerMat fL.basisMatᵀ fR.basisMatᵀ).submatrix
          id (finCongr (htdBasisDim_branch (fun _ ↦ n) l r)) *
          U_Q.submatrix id ec
      have hf_eq : f = HTDFactors.branch (alg2SubtreeRanks M_init (.branch l r)) fL fR G_Q := by
        dsimp only [f, buildAlg2SubtreeFactors]
        exact dite_eq_left hnd
      rw [hf_eq]
      refine (HTDFactors.basisMat_branch (alg2SubtreeRanks M_init (.branch l r)) fL fR G_Q).trans ?_
      have hKT : (kroneckerMat fL.basisMatᵀ fR.basisMatᵀ).submatrix
          id (finCongr (htdBasisDim_branch (fun _ ↦ n) l r)) = Kᵀ := by
        rw [← transpose_kroneckerMat]
        ext a b; rfl
      change K * ((kroneckerMat fL.basisMatᵀ fR.basisMatᵀ).submatrix
          id (finCongr (htdBasisDim_branch (fun _ ↦ n) l r)) * U_Q.submatrix id ec) =
        U_Q.submatrix id ec
      rw [hKT, ← Matrix.mul_assoc]
      ext i j
      simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using
        congr_fun (congr_fun hKU_Q i) (ec j)
    have hfb_sq : f.basisMat * f.basisMatᵀ = U_Q * U_Qᵀ := by
      rw [hfb]
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply, ← ec.sum_comp]
      rfl
    rw [hfb_sq]
    exact proj_mul_self_of_isUnitaryReducedSVD hSVD_Q

/-- Bottom-up HTD construction for an almost-symmetric `(d + 1)`-th order tensor represented by its
last-mode unfolding `M_init`: reuses `alg2SharedLeafBasis` across all `d` input leaves and computes
internal transfer matrices from the compact SVDs of node unfoldings `M_{\mathcal{Q}}`. -/
noncomputable def exactHTDOfAlmostSymm {d n : ℕ} (M_init : Matrix (Fin n) (Fin (n ^ d)) ℝ)
    (hSymm : IsAlmostSymmetric ((lastModeMatricizeEquiv d n).symm M_init))
    (t : HTDTree (d + 1)) (ht : t.IsValid) :
    ExactHTD ((lastModeMatricizeEquiv d n).symm M_init) := by
  classical
  let 𝓜 := (lastModeMatricizeEquiv d n).symm M_init
  have hcard : (∏ _ : {p : Fin (d + 1) // p ∉ t.modes}, n) = 1 :=
    Fintype.prod_eq_one _ fun ⟨q, hq⟩ ↦ absurd (ht.2 q) hq
  cases htree : t with
  | leaf p =>
    have hcardL : (∏ _ : {q : Fin (d + 1) // q ∉ (HTDTree.leaf p).modes}, n) = 1 := htree ▸ hcard
    let ranks : HTDRanks (.leaf p) := fun _ ↦ 1
    let c0L : Fin (∏ _ : {q : Fin (d + 1) // q ∉ (HTDTree.leaf p).modes}, n) :=
      ⟨0, by rw [hcardL]; omega⟩
    let M_leaf : Matrix (Fin n) (Fin 1) ℝ :=
      (nodeMatricize (n := fun _ ↦ n) 𝓜 (.leaf p) (htree ▸ ht.1)).submatrix
        (finCongr (htdBasisDim_leaf (fun _ ↦ n) p).symm) (fun _ ↦ c0L)
    refine
      { tree := .leaf p
        valid_tree := htree ▸ ht
        ranks := ranks
        root_rank_one := rfl
        factors := .leaf p ranks M_leaf
        eval_eq := fun idx ↦ ?_ }
    simp only [HTDFactors.basisMat_leaf, Matrix.submatrix_apply, id_eq, M_leaf,
      nodeMatricize_apply]
    rw [show finCongr (htdBasisDim_leaf (fun _ ↦ n) p).symm =
      (finCongr (htdBasisDim_leaf (fun _ ↦ n) p)).symm from rfl, Equiv.symm_apply_apply]
    exact congr_arg 𝓜 (subtreeSplitEquiv_valid_eq (fun _ ↦ n) (htree ▸ ht) idx c0L)
  | branch l r =>
    have hcardB : (∏ _ : {q : Fin (d + 1) // q ∉ (HTDTree.branch l r).modes}, n) = 1 :=
      htree ▸ hcard
    let ranks : HTDRanks (.branch l r) := alg2HTDRanks M_init (.branch l r)
    let fL := buildAlg2SubtreeFactors M_init l
    let fR := buildAlg2SubtreeFactors M_init r
    have hbr_nd : (HTDTree.branch l r).modes.Nodup := htree ▸ ht.1
    let c0B : Fin (∏ _ : {q : Fin (d + 1) // q ∉ (HTDTree.branch l r).modes}, n) :=
      ⟨0, by rw [hcardB]; omega⟩
    let M_vec := (nodeMatricize (n := fun _ ↦ n) 𝓜 (.branch l r) hbr_nd).submatrix
      id (fun _ : Fin 1 ↦ c0B)
    let K := (kroneckerMat fL.basisMat fR.basisMat).submatrix
      (finCongr (htdBasisDim_branch (fun _ ↦ n) l r)) id
    let G_root := Kᵀ * M_vec
    refine
      { tree := .branch l r
        valid_tree := htree ▸ ht
        ranks := ranks
        root_rank_one := rfl
        factors := .branch ranks fL fR G_root
        eval_eq := fun idx ↦ ?_ }
    have hKK := kronecker_orthProj_fixes_branch_nodeMatricize 𝓜 l r hbr_nd fL.basisMat fR.basisMat
      (buildAlg2SubtreeFactors_orthProj hSymm l (List.nodup_append.mp hbr_nd).1)
      (buildAlg2SubtreeFactors_orthProj hSymm r (List.nodup_append.mp hbr_nd).2.1)
    have hbasis : (HTDFactors.branch ranks fL fR G_root).basisMat = M_vec := by
      change K * (Kᵀ * M_vec) = M_vec
      rw [← Matrix.mul_assoc]
      ext i j
      exact congr_fun (congr_fun hKK i) c0B
    rw [hbasis]
    exact congr_arg 𝓜 (subtreeSplitEquiv_valid_eq (fun _ ↦ n) (htree ▸ ht) idx c0B)

/-- Data-driven bottom-up HTD estimator reconstructing hierarchical Tucker factors over any valid
dimension tree `t` from `X₁` and a compact SVD `(U₀, σ₀, V₀)` of `khatriRaoPow X₀ d`. -/
noncomputable def alg2ReconstructHTD {d n T r₀ : ℕ}
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin (n ^ d)) (Fin r₀) ℝ)
    (σ₀ : Fin r₀ → ℝ) (V₀ : Matrix (Fin T) (Fin r₀) ℝ)
    {X₀ : Matrix (Fin n) (Fin T) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD (khatriRaoPow X₀ d) U₀ σ₀ V₀)
    (t : HTDTree (d + 1)) (ht : t.IsValid) :
    ExactHTD ((lastModeMatricizeEquiv d n).symm (X₁ * V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ)) :=
  exactHTDOfAlmostSymm (X₁ * V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ)
    ((isAlmostSymmetric_lastModeMatricizeEquiv_symm_iff _).mpr
      (isAlmostSymmMatrix_svdReconstruct X₁ hSVD)) t ht

/-- Exact HTD parameter and drift recovery from sampled autonomous HPDS data: under
`(khatriRaoPow X₀ d).rank = almostSymmColDim d n` (`1 ≤ d`), `alg2ReconstructHTD` over any valid
dimension tree `t` reconstructs `𝒜₀` entrywise and induces the exact HPDS drift `hpdsDrift 𝒜₀`. -/
theorem alg2_htd_exact_reconstruction {d n T r₀ : ℕ} (hd : 1 ≤ d)
    {𝒜₀ : CubicOrderTensor (d + 1) n} (h𝒜₀ : IsAlmostSymmetric 𝒜₀)
    {X₀ X₁ : Matrix (Fin n) (Fin T) ℝ}
    (hdata : X₁ = lastModeMatricize 𝒜₀ * khatriRaoPow X₀ d)
    (hrank : (khatriRaoPow X₀ d).rank = almostSymmColDim d n)
    {U₀ : Matrix (Fin (n ^ d)) (Fin r₀) ℝ} {σ₀ : Fin r₀ → ℝ} {V₀ : Matrix (Fin T) (Fin r₀) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD (khatriRaoPow X₀ d) U₀ σ₀ V₀)
    (t : HTDTree (d + 1)) (ht : t.IsValid) :
    let E := alg2ReconstructHTD X₁ U₀ σ₀ V₀ hSVD t ht
    have : 0 < E.ranks .here := by rw [E.root_rank_one]; omega
    (∀ idx, E.factors.basisMat (validTreeFlattenEquiv (fun _ ↦ n) E.valid_tree idx)
        ⟨0, this⟩ = 𝒜₀ idx) ∧
      ∀ x : Fin n → ℝ, htdHpdsDrift E x = hpdsDrift 𝒜₀ x := by
  intro E hpos
  have hrec := (prop_3_2_auconstruct hd h𝒜₀ hdata hrank hSVD).2.2.2
  have heval : ∀ idx, E.factors.basisMat (validTreeFlattenEquiv (fun _ ↦ n) E.valid_tree idx)
      ⟨0, hpos⟩ = 𝒜₀ idx := fun idx ↦ by rw [E.eval_eq idx, hrec]
  exact ⟨heval, fun x ↦ htdHpdsDrift_eq_hpdsDrift
    { tree := E.tree, valid_tree := E.valid_tree, ranks := E.ranks,
      root_rank_one := E.root_rank_one, factors := E.factors, eval_eq := heval } x⟩

/-! ### 3. Non-degenerate `n = 2` counterexamples for pseudocode discrepancies -/

/-- Non-degenerate two-dimensional (`n = 2`, `k = 3`, `d = 2`) counterexample showing that
replacing the Moore–Penrose pseudoinverse `(diag σ₀).pinv` by the transpose `(diag σ₀)ᵀ` in the
compact-SVD initialization fails to recover `lastModeMatricize 𝒜₀`, whereas `(diag σ₀).pinv`
recovers `lastModeMatricize 𝒜₀` exactly. -/
theorem erratum_alg1_alg2_sigma_transpose_counterexample :
    ∃ (𝒜₀ : CubicOrderTensor 3 2) (X₀ X₁ : Matrix (Fin 2) (Fin 4) ℝ)
      (U₀ : Matrix (Fin (2 ^ 2)) (Fin 3) ℝ) (σ₀ : Fin 3 → ℝ) (V₀ : Matrix (Fin 4) (Fin 3) ℝ),
      𝒜₀ ≠ 0 ∧ IsAlmostSymmetric 𝒜₀ ∧
      X₁ = lastModeMatricize 𝒜₀ * khatriRaoPow X₀ 2 ∧
      (khatriRaoPow X₀ 2).rank = almostSymmColDim 2 2 ∧
      Matrix.IsUnitaryReducedSVD (khatriRaoPow X₀ 2) U₀ σ₀ V₀ ∧
      X₁ * V₀ * (Matrix.diagonal σ₀)ᵀ * U₀ᵀ ≠ lastModeMatricize 𝒜₀ ∧
      X₁ * V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ = lastModeMatricize 𝒜₀ := by
  let s2 := Real.sqrt 2
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2ne : s2 ≠ 0 := hs2pos.ne'
  let 𝒜₀ : CubicOrderTensor 3 2 := fun j ↦
    if j (Fin.last 2) = 0 then
      if ∀ p q : Fin 2, j p.castSucc = j q.castSucc then 1 else 0
    else
      if ∀ p q : Fin 2, j p.castSucc = j q.castSucc then 0 else 1
  let X₀ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![s2, 1, 0, 1], ![0, 1, s2, -1]]
  let X₁ : Matrix (Fin 2) (Fin 4) ℝ := lastModeMatricize 𝒜₀ * khatriRaoPow X₀ 2
  let U₀ : Matrix (Fin (2 ^ 2)) (Fin 3) ℝ :=
    Matrix.of ![![1 / s2, 1 / s2, 0], ![0, 0, 1 / s2], ![0, 0, 1 / s2], ![1 / s2, -(1 / s2), 0]]
  let σ₀ : Fin 3 → ℝ := ![2 * s2, 2, 2]
  let V₀ : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of
    ![![1 / 2, 1 / s2, 0], ![1 / 2, 0, 1 / s2], ![1 / 2, -(1 / s2), 0], ![1 / 2, 0, -(1 / s2)]]
  have h𝒜_ne : 𝒜₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (fun _ ↦ 0)
    simp [𝒜₀] at h0
  have h𝒜_symm : IsAlmostSymmetric 𝒜₀ := by
    rw [isAlmostSymmetric_def]
    intro σ idx i
    have heq : (∀ p q : Fin 2, idx (σ p) = idx (σ q)) ↔ ∀ p q : Fin 2, idx p = idx q :=
      ⟨fun h p q ↦ by simpa using h (σ.symm p) (σ.symm q), fun h p q ↦ h (σ p) (σ q)⟩
    simp only [𝒜₀, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply, heq]
  have hc0 : (0 : Fin (2 ^ 2)) = cubicPsiEquiv 2 2 ![0, 0] := by
    ext; rw [val_cubicPsiEquiv]; simp [Fin.sum_univ_two]
  have hc1 : (1 : Fin (2 ^ 2)) = cubicPsiEquiv 2 2 ![1, 0] := by
    ext; rw [val_cubicPsiEquiv]; simp [Fin.sum_univ_two]
  have hc2 : (2 : Fin (2 ^ 2)) = cubicPsiEquiv 2 2 ![0, 1] := by
    ext; rw [val_cubicPsiEquiv]; simp [Fin.sum_univ_two]
  have hc3 : (3 : Fin (2 ^ 2)) = cubicPsiEquiv 2 2 ![1, 1] := by
    ext; rw [val_cubicPsiEquiv]; simp [Fin.sum_univ_two]
  have hKR : khatriRaoPow X₀ 2 =
      Matrix.of ![![2, 1, 0, 1], ![0, 1, 0, -1], ![0, 1, 0, -1], ![0, 1, 2, 1]] := by
    ext u t
    fin_cases u
    · change khatriRaoPow X₀ 2 0 t = _
      rw [hc0, khatriRaoPow_apply, kroneckerVecPow_cubicPsiEquiv, Fin.prod_univ_two]
      fin_cases t <;> simp [X₀]; nlinarith [hs2]
    · change khatriRaoPow X₀ 2 1 t = _
      rw [hc1, khatriRaoPow_apply, kroneckerVecPow_cubicPsiEquiv, Fin.prod_univ_two]
      fin_cases t <;> simp [X₀]
    · change khatriRaoPow X₀ 2 2 t = _
      rw [hc2, khatriRaoPow_apply, kroneckerVecPow_cubicPsiEquiv, Fin.prod_univ_two]
      fin_cases t <;> simp [X₀]
    · change khatriRaoPow X₀ 2 3 t = _
      rw [hc3, khatriRaoPow_apply, kroneckerVecPow_cubicPsiEquiv, Fin.prod_univ_two]
      fin_cases t <;> simp [X₀]; nlinarith [hs2]
  have hdim22 : almostSymmColDim 2 2 = 3 := by
    rw [almostSymmColDim_eq_choose (by decide)]
    decide
  have hrank : (khatriRaoPow X₀ 2).rank = almostSymmColDim 2 2 := by
    refine le_antisymm (rank_khatriRaoPow_le_almostSymmColDim X₀ (by decide)) ?_
    rw [hdim22, hKR]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![2, 1, 0, 1], ![0, 1, 0, -1], ![0, 1, 0, -1], ![0, 1, 2, 1]]
    let sub3 : Matrix (Fin 3) (Fin 3) ℝ := M4.submatrix ![0, 1, 3] ![0, 1, 2]
    have hdet : sub3.det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp [sub3, M4]
    have hsub_rank : sub3.rank = 3 := by simpa using Matrix.rank_of_det_ne_zero hdet
    have hle : sub3.rank ≤ M4.rank := Matrix.rank_submatrix_le M4 (![0, 1, 3] : Fin 3 → Fin 4)
      (![0, 1, 2] : Fin 3 → Fin 4)
    rw [hsub_rank] at hle
    exact hle
  have hU_orth : U₀ᴴ * U₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> linarith [hs2]
  have hV_orth : V₀ᴴ * V₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V₀, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> linarith [hs2]
  have hσ_pos : ∀ i : Fin 3, 0 < σ₀ i := fun i ↦ by fin_cases i <;> simp [σ₀]; linarith
  have hσ_anti : Antitone σ₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [σ₀] at hij ⊢
    all_goals nlinarith [hs2, hs2pos]
  have hSVD : Matrix.IsUnitaryReducedSVD (khatriRaoPow X₀ 2) U₀ σ₀ V₀ := by
    rw [Matrix.isUnitaryReducedSVD_iff]
    refine ⟨hU_orth, hV_orth, hσ_pos, hσ_anti, ?_⟩
    rw [hKR]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₀, σ₀, V₀, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three] <;>
      field_simp <;> linarith [hs2]
  have hA0_0 : lastModeMatricize 𝒜₀ 0 0 = 1 := by
    rw [hc0, lastModeMatricize_cubicPsiEquiv]
    have hlast : Fin.snoc (α := fun _ ↦ Fin 2) ![0, 0] 0 (Fin.last 2) = 0 := by simp
    have hall : ∀ p q : Fin 2,
        Fin.snoc (α := fun _ ↦ Fin 2) ![0, 0] 0 p.castSucc =
          Fin.snoc (α := fun _ ↦ Fin 2) ![0, 0] 0 q.castSucc := by decide
    dsimp only [𝒜₀]
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hlast hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd hall hc]
  have hA0_1 : lastModeMatricize 𝒜₀ 0 1 = 0 := by
    rw [hc1, lastModeMatricize_cubicPsiEquiv]
    have hlast : Fin.snoc (α := fun _ ↦ Fin 2) ![1, 0] 0 (Fin.last 2) = 0 := by simp
    have hnot : ¬ ∀ p q : Fin 2,
        Fin.snoc (α := fun _ ↦ Fin 2) ![1, 0] 0 p.castSucc =
          Fin.snoc (α := fun _ ↦ Fin 2) ![1, 0] 0 q.castSucc := by decide
    dsimp only [𝒜₀]
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hlast hc,
      ite_eq_right_iff.mpr fun hall ↦ absurd hall hnot]
  have hA0_2 : lastModeMatricize 𝒜₀ 0 2 = 0 := by
    rw [hc2, lastModeMatricize_cubicPsiEquiv]
    have hlast : Fin.snoc (α := fun _ ↦ Fin 2) ![0, 1] 0 (Fin.last 2) = 0 := by simp
    have hnot : ¬ ∀ p q : Fin 2,
        Fin.snoc (α := fun _ ↦ Fin 2) ![0, 1] 0 p.castSucc =
          Fin.snoc (α := fun _ ↦ Fin 2) ![0, 1] 0 q.castSucc := by decide
    dsimp only [𝒜₀]
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hlast hc,
      ite_eq_right_iff.mpr fun hall ↦ absurd hall hnot]
  have hA0_3 : lastModeMatricize 𝒜₀ 0 3 = 1 := by
    rw [hc3, lastModeMatricize_cubicPsiEquiv]
    have hlast : Fin.snoc (α := fun _ ↦ Fin 2) ![1, 1] 0 (Fin.last 2) = 0 := by simp
    have hall : ∀ p q : Fin 2,
        Fin.snoc (α := fun _ ↦ Fin 2) ![1, 1] 0 p.castSucc =
          Fin.snoc (α := fun _ ↦ Fin 2) ![1, 1] 0 q.castSucc := by decide
    dsimp only [𝒜₀]
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hlast hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd hall hc]
  have hAU0 : ∀ k : Fin 3, (lastModeMatricize 𝒜₀ * U₀) 0 k =
      if k = 0 then 2 * (1 / s2) else 0 := fun k ↦ by
    rw [Matrix.mul_apply]
    let e4 : Fin 4 ≃ Fin (2 ^ 2) := finCongr rfl
    rw [← e4.sum_comp, Fin.sum_univ_four]
    change lastModeMatricize 𝒜₀ 0 0 * U₀ 0 k + lastModeMatricize 𝒜₀ 0 1 * U₀ 1 k +
      lastModeMatricize 𝒜₀ 0 2 * U₀ 2 k + lastModeMatricize 𝒜₀ 0 3 * U₀ 3 k = _
    rw [hA0_0, hA0_1, hA0_2, hA0_3]
    fin_cases k <;> simp [U₀]; ring
  have hne : X₁ * V₀ * (Matrix.diagonal σ₀)ᵀ * U₀ᵀ ≠ lastModeMatricize 𝒜₀ := fun h ↦ by
    have hVV : V₀ᵀ * V₀ = 1 := by simpa using hV_orth
    have hfac : khatriRaoPow X₀ 2 = U₀ * Matrix.diagonal σ₀ * V₀ᵀ := by
      simpa using ((Matrix.isUnitaryReducedSVD_def _ _ _ _).mp hSVD).2.2.2.2
    have hsimp : X₁ * V₀ * (Matrix.diagonal σ₀)ᵀ * U₀ᵀ =
        lastModeMatricize 𝒜₀ * U₀ *
          (Matrix.diagonal σ₀ * Matrix.diagonal σ₀) * U₀ᵀ := by
      dsimp only [X₁]
      rw [hfac, Matrix.diagonal_transpose]
      calc lastModeMatricize 𝒜₀ * (U₀ * Matrix.diagonal σ₀ * V₀ᵀ) * V₀ *
            Matrix.diagonal σ₀ * U₀ᵀ
          = lastModeMatricize 𝒜₀ * U₀ * Matrix.diagonal σ₀ * (V₀ᵀ * V₀) *
              Matrix.diagonal σ₀ * U₀ᵀ := by simp only [Matrix.mul_assoc]
        _ = lastModeMatricize 𝒜₀ * U₀ *
              (Matrix.diagonal σ₀ * Matrix.diagonal σ₀) * U₀ᵀ := by
            rw [hVV, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    have h00 : (X₁ * V₀ * (Matrix.diagonal σ₀)ᵀ * U₀ᵀ) 0 0 = lastModeMatricize 𝒜₀ 0 0 := by rw [h]
    rw [hsimp, hA0_0, Matrix.diagonal_mul_diagonal, Matrix.mul_apply, Fin.sum_univ_three] at h00
    simp only [Matrix.mul_diagonal, hAU0, Matrix.transpose_apply] at h00
    simp [U₀, σ₀] at h00
    field_simp [hs2ne] at h00
    nlinarith [hs2]
  exact ⟨𝒜₀, X₀, X₁, U₀, σ₀, V₀, h𝒜_ne, h𝒜_symm, rfl, hrank, hSVD, hne,
    (prop_3_2_auconstruct (d := 2) (by decide) h𝒜_symm rfl hrank hSVD).2.2.1⟩

/-- Explicit almost-symmetric 4th-order tensor on `Fin 2` (`k = 4`, `n = 2`) whose mode-`{0, 1}`
node matricization has rank `3` while its last-mode matricization has rank `2`. -/
def erratumAlg2Step9Tensor : CubicOrderTensor 4 2 := fun j ↦
  let s : ℕ := ∑ p : Fin 3, (j p.castSucc).1
  if j (Fin.last 3) = 0 then
    if s = 0 then 1 else 0
  else
    if s = 1 ∨ s = 3 then 1 else 0

/-- Non-degenerate `n = 2` counterexample certifying both the row-count mismatch (`4 ≠ 2`) between
`M = lastModeMatricize 𝓜` and `U_{\mathcal{Q}_l} ⊗ U_{\mathcal{Q}_r}` at internal node `{0, 1}` on
`HTDTree 3` and `HTDTree 4`, and the strict rank inequality
`rank(nodeMatricize 𝓜 {0, 1}) = 3 > 2 = rank(lastModeMatricize 𝓜)` on `erratumAlg2Step9Tensor`. -/
theorem erratum_alg2_step9_unfolding_counterexample :
    let t3 : HTDTree 3 := .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)
    let t4 : HTDTree 4 := .branch (.branch (.leaf 0) (.leaf 1)) (.branch (.leaf 2) (.leaf 3))
    let q4 : HTDTree 4 := t4.subtree (.left .here)
    have hq4 : q4.modes.Nodup := by decide
    let 𝓜 := erratumAlg2Step9Tensor
    htdBasisDim (fun _ : Fin 3 ↦ 2) (t3.subtree (.left .here)) = 4 ∧
      htdBasisDim (fun _ : Fin 4 ↦ 2) q4 = 4 ∧
      (4 : ℕ) ≠ 2 ∧
      IsAlmostSymmetric 𝓜 ∧
      (lastModeMatricize 𝓜).rank = 2 ∧
      (nodeMatricize (n := fun _ ↦ 2) 𝓜 q4 hq4).rank = 3 ∧
      (lastModeMatricize 𝓜).rank < (nodeMatricize (n := fun _ ↦ 2) 𝓜 q4 hq4).rank := by
  intro t3 t4 q4 hq4 𝓜
  have hsymm : IsAlmostSymmetric 𝓜 := by
    rw [isAlmostSymmetric_def]
    intro σ idx i
    have hsum : (∑ p : Fin 3, (idx (σ p)).1) = ∑ p : Fin 3, (idx p).1 :=
      Equiv.sum_comp σ (fun p ↦ (idx p).1)
    simp only [𝓜, erratumAlg2Step9Tensor, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply,
      hsum]
  have hlast_rank : (lastModeMatricize 𝓜).rank = 2 := by
    refine le_antisymm ((lastModeMatricize 𝓜).rank_le_card_height.trans_eq (Fintype.card_fin 2)) ?_
    let c₀ := cubicPsiEquiv 3 2 ![0, 0, 0]
    let c₁ := cubicPsiEquiv 3 2 ![1, 0, 0]
    let sub2 := (lastModeMatricize 𝓜).submatrix id ![c₀, c₁]
    have hsub2 : sub2 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sub2, c₀, c₁, 𝓜, erratumAlg2Step9Tensor, Fin.sum_univ_three]
    have hrank2 : sub2.rank = 2 := by
      rw [hsub2]
      simp
    have hle : sub2.rank ≤ (lastModeMatricize 𝓜).rank :=
      Matrix.rank_submatrix_le (lastModeMatricize 𝓜) id ![c₀, c₁]
    rw [hrank2] at hle
    exact hle
  have hnode_rank : (nodeMatricize (n := fun _ ↦ 2) 𝓜 q4 hq4).rank = 3 := by
    let eR := treeFlattenEquiv (fun _ : Fin 4 ↦ 2) q4
    let eS := subtreeSplitEquiv (fun _ : Fin 4 ↦ 2) q4 hq4
    let r₀ := eR fun i ↦ if i.1 = 0 then 0 else 0
    let r₁ := eR fun i ↦ if i.1 = 0 then 1 else 0
    let r' := eR fun i ↦ if i.1 = 0 then 0 else 1
    let r₂ := eR fun i ↦ if i.1 = 0 then 1 else 1
    have hc012 : (0 : Fin 3).castSucc = (0 : Fin 4) ∧
        (1 : Fin 3).castSucc = (1 : Fin 4) ∧
        (2 : Fin 3).castSucc = (2 : Fin 4) := ⟨rfl, rfl, rfl⟩
    have hval_split : ∀ (f : (p : Fin q4.modes.length) → Fin 2)
        (c : Fin (∏ _ : {p : Fin 4 // p ∉ q4.modes}, 2)),
        eS (eR f, c) 0 = f ⟨0, by decide⟩ ∧ eS (eR f, c) 1 = f ⟨1, by decide⟩ := fun f c ↦ by
      have hm0 := subtreeSplitEquiv_apply_mode (fun _ : Fin 4 ↦ 2) q4 hq4 (eR f) c ⟨0, by decide⟩
      have hm1 := subtreeSplitEquiv_apply_mode (fun _ : Fin 4 ↦ 2) q4 hq4 (eR f) c ⟨1, by decide⟩
      rw [Equiv.symm_apply_apply] at hm0 hm1
      exact ⟨hm0, hm1⟩
    have hrow_eq : ∀ c, nodeMatricize (n := fun _ ↦ 2) 𝓜 q4 hq4 r' c =
        nodeMatricize (n := fun _ ↦ 2) 𝓜 q4 hq4 r₁ c := fun c ↦ by
      rw [nodeMatricize_apply, nodeMatricize_apply]
      obtain ⟨h0', h1'⟩ := hval_split (fun i ↦ if i.1 = 0 then 0 else 1) c
      obtain ⟨h0₁, h1₁⟩ := hval_split (fun i ↦ if i.1 = 0 then 1 else 0) c
      have h2 := subtreeSplitEquiv_apply_not_mem (fun _ : Fin 4 ↦ 2) q4 hq4 r' r₁ c
        (p := 2) (by decide)
      have h3 := subtreeSplitEquiv_apply_not_mem (fun _ : Fin 4 ↦ 2) q4 hq4 r' r₁ c
        (p := 3) (by decide)
      dsimp only [eS] at h0' h1' h0₁ h1₁
      simp only [𝓜, erratumAlg2Step9Tensor, Fin.sum_univ_three, hc012.1, hc012.2.1, hc012.2.2]
      change (if subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (r', c) 3 = 0 then _ else _) =
        (if subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (r₁, c) 3 = 0 then _ else _)
      have hsum : (subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (r', c) 0).1 +
          (subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (r', c) 1).1 +
          (subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (r', c) 2).1 =
          (subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (r₁, c) 0).1 +
          (subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (r₁, c) 1).1 +
          (subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (r₁, c) 2).1 := by
        rw [h0', h1', h0₁, h1₁, h2]
        norm_num
      rw [h3, hsum]
    have hle3 : (nodeMatricize (n := fun _ ↦ 2) 𝓜 q4 hq4).rank ≤ 3 := by
      let N := nodeMatricize (n := fun _ ↦ 2) 𝓜 q4 hq4
      let R3 := N.submatrix ![r₀, r₁, r₂] id
      let S : Matrix (Fin (htdBasisDim (fun _ : Fin 4 ↦ 2) q4)) (Fin 3) ℝ :=
        Matrix.of fun u k ↦
          if u = r₀ then (if k = 0 then 1 else 0)
          else if u = r' ∨ u = r₁ then (if k = 1 then 1 else 0)
          else (if k = 2 then 1 else 0)
      have hExhaust : ∀ u : Fin (htdBasisDim (fun _ : Fin 4 ↦ 2) q4),
          u = r₀ ∨ u = r' ∨ u = r₁ ∨ u = r₂ := fun u ↦ by
        obtain ⟨f, rfl⟩ := eR.surjective u
        have hext2 : ∀ g : (p : Fin q4.modes.length) → Fin 2,
            g ⟨0, by decide⟩ = f ⟨0, by decide⟩ →
              g ⟨1, by decide⟩ = f ⟨1, by decide⟩ → f = g :=
          fun g h0 h1 ↦ funext fun ⟨i, hi⟩ ↦ by
            have hi2 : i = 0 ∨ i = 1 := by have : i < 2 := hi; omega
            rcases hi2 with rfl | rfl
            · exact h0.symm
            · exact h1.symm
        obtain ⟨v0, hv0⟩ : ∃ v, f ⟨0, by decide⟩ = v := ⟨_, rfl⟩
        obtain ⟨v1, hv1⟩ : ∃ v, f ⟨1, by decide⟩ = v := ⟨_, rfl⟩
        fin_cases v0 <;> fin_cases v1
        · exact Or.inl (congr_arg eR (hext2 _ (by simpa using hv0.symm) (by simpa using hv1.symm)))
        · exact Or.inr (Or.inl
            (congr_arg eR (hext2 _ (by simpa using hv0.symm) (by simpa using hv1.symm))))
        · exact Or.inr (Or.inr (Or.inl
            (congr_arg eR (hext2 _ (by simpa using hv0.symm) (by simpa using hv1.symm)))))
        · exact Or.inr (Or.inr (Or.inr
            (congr_arg eR (hext2 _ (by simpa using hv0.symm) (by simpa using hv1.symm)))))
      have hr_ne : r₀ ≠ r' ∧ r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r' ≠ r₂ ∧ r₁ ≠ r₂ := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · have := congr_fun (eR.injective h) ⟨1, by decide⟩; simp at this
        · have := congr_fun (eR.injective h) ⟨0, by decide⟩; simp at this
        · have := congr_fun (eR.injective h) ⟨0, by decide⟩; simp at this
        · have := congr_fun (eR.injective h) ⟨0, by decide⟩; simp at this
        · have := congr_fun (eR.injective h) ⟨1, by decide⟩; simp at this
      have hfac : N = S * R3 := by
        ext u c
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        rcases hExhaust u with rfl | rfl | rfl | rfl
        · simp [S, R3]
        · simpa [S, R3, N, hr_ne.1.symm] using hrow_eq c
        · simp [S, R3, hr_ne.2.1.symm]
        · simp [S, R3, hr_ne.2.2.1.symm, hr_ne.2.2.2.1.symm, hr_ne.2.2.2.2.symm]
      exact (hfac ▸ Matrix.rank_mul_le_right S R3).trans
        (R3.rank_le_card_height.trans_eq (Fintype.card_fin 3))
    have hge3 : 3 ≤ (nodeMatricize (n := fun _ ↦ 2) 𝓜 q4 hq4).rank := by
      let c₀ := (eS.symm ![0, 0, 0, 0]).2
      let c₁ := (eS.symm ![0, 0, 0, 1]).2
      let c₂ := (eS.symm ![0, 0, 1, 1]).2
      have hc_out : ∀ (r : Fin (htdBasisDim (fun _ : Fin 4 ↦ 2) q4)) (v : Fin 4 → Fin 2),
          eS (r, (eS.symm v).2) 2 = v 2 ∧ eS (r, (eS.symm v).2) 3 = v 3 := fun r v ↦ by
        have h2 := subtreeSplitEquiv_apply_not_mem (fun _ : Fin 4 ↦ 2) q4 hq4 r (eS.symm v).1
          (eS.symm v).2 (p := 2) (by decide)
        have h3 := subtreeSplitEquiv_apply_not_mem (fun _ : Fin 4 ↦ 2) q4 hq4 r (eS.symm v).1
          (eS.symm v).2 (p := 3) (by decide)
        have hpair : ((eS.symm v).1, (eS.symm v).2) = eS.symm v := Prod.mk.eta
        exact ⟨h2.trans (by dsimp only [eS]; rw [hpair, eS.apply_symm_apply]),
          h3.trans (by dsimp only [eS]; rw [hpair, eS.apply_symm_apply])⟩
      let sub3 := (nodeMatricize (n := fun _ ↦ 2) 𝓜 q4 hq4).submatrix ![r₀, r₁, r₂] ![c₀, c₁, c₂]
      have eval_entry : ∀ (f : (p : Fin q4.modes.length) → Fin 2) (v : Fin 4 → Fin 2),
          𝓜 (subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (eR f, (eS.symm v).2)) =
            let s := (f ⟨0, by decide⟩).1 + (f ⟨1, by decide⟩).1 + (v 2).1
            if v 3 = 0 then (if s = 0 then 1 else 0) else (if s = 1 ∨ s = 3 then 1 else 0) := by
        intro f v
        obtain ⟨h0, h1⟩ := hval_split f (eS.symm v).2
        obtain ⟨h2, h3⟩ := hc_out (eR f) v
        dsimp only [eS] at h0 h1 h2 h3
        simp only [𝓜, erratumAlg2Step9Tensor, Fin.sum_univ_three, hc012.1, hc012.2.1, hc012.2.2]
        change (if subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (eR f, (eS.symm v).2) 3 = 0
          then _ else _) = _
        have hs : (subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (eR f, (eS.symm v).2) 0).1 +
            (subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (eR f, (eS.symm v).2) 1).1 +
            (subtreeSplitEquiv (fun _ ↦ 2) q4 hq4 (eR f, (eS.symm v).2) 2).1 =
            (f ⟨0, by decide⟩).1 + (f ⟨1, by decide⟩).1 + (v 2).1 := by
          rw [h0, h1, h2]
        rw [h3, hs]
      have hsub3 : sub3 = Matrix.of ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]] := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [sub3, r₀, r₁, r₂, c₀, c₁, c₂, eS, eval_entry]
      have hdet : sub3.det ≠ 0 := by
        rw [hsub3, Matrix.det_fin_three]
        simp
      have hrank3 : sub3.rank = 3 := by simpa using Matrix.rank_of_det_ne_zero hdet
      have hle : sub3.rank ≤ (nodeMatricize (n := fun _ ↦ 2) 𝓜 q4 hq4).rank :=
        Matrix.rank_submatrix_le (nodeMatricize (n := fun _ ↦ 2) 𝓜 q4 hq4)
          ![r₀, r₁, r₂] ![c₀, c₁, c₂]
      rw [hrank3] at hle
      exact hle
    omega
  refine ⟨?_, ?_, by decide, hsymm, hlast_rank, hnode_rank, by omega⟩
  · change htdBasisDim (fun _ : Fin 3 ↦ 2) (.branch (.leaf 0) (.leaf 1)) = 4
    simp
  · change htdBasisDim (fun _ : Fin 4 ↦ 2) (.branch (.leaf 0) (.leaf 1)) = 4
    simp

end Papers.arxiv_2503_17774
