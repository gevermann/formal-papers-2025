module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, "Decentralized Stochastic Nonconvex Optimization
under the $(L_0,L_1)$-Smoothness", arXiv:2509.08726, https://arxiv.org/abs/2509.08726,
DOI: 10.1145/3770855.3817843. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.ChebyshevGossip

/-!
# Network Mixing Matrices and Chebyshev-Accelerated Gossip (`arXiv:2509.08726`)

Formalization of the decentralized network mixing assumption, the spectral-gap contraction factor,
logarithmic communication-round thresholds, mean preservation, and geometric `L²`-contraction
for Chebyshev-accelerated multi-consensus gossip over connected undirected graphs on any real inner
product space `E`.

## Main declarations

* **Network mixing matrices**: `Papers.arxiv_2509_08726.IsNetworkMixingMatrix`,
  `Papers.arxiv_2509_08726.isNetworkMixingMatrix_def`,
  `Papers.arxiv_2509_08726.isNetworkMixingMatrix_iff`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.isHermitian`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.nonempty`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.transpose_mulVec_const_one`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.mem_ker_one_sub_iff_const`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.toIsGossipMixing`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.of_connected`,
  `Papers.arxiv_2509_08726.spectralGap_pos_of_networkMixing`,
  `Papers.arxiv_2509_08726.spectralGap_le_one_of_networkMixing`.
* **Chebyshev contraction factor and logarithmic round thresholds**:
  `Papers.arxiv_2509_08726.gossipContractionFactor`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_def`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_zero`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_nonneg`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_pos`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_antitone_nat`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_le_inv_of_ge`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_lt_inv_of_ge`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_lt_one_of_ge`.
* **Mean preservation and `L²`-contraction of accelerated gossip**:
  `Papers.arxiv_2509_08726.finiteMean_accGossip_of_networkMixing`,
  `Papers.arxiv_2509_08726.norm_accGossip_sub_mean_le_of_networkMixing`,
  `Papers.arxiv_2509_08726.accGossip_mean_and_contraction`.
* **Concrete witnesses**:
  `Papers.arxiv_2509_08726.isNetworkMixingMatrix_finTwo_witness`,
  `Papers.arxiv_2509_08726.accGossip_finTwo_witness`,
  `Papers.arxiv_2509_08726.not_isNetworkMixingMatrix_one_finTwo`,
  `Papers.arxiv_2509_08726.not_isNetworkMixingMatrix_flip_finTwo`.

## Source correspondence

Corresponds to `sample-sigconf.tex` (`arXiv:2509.08726v1`):
* Section 2 (Assumption 5, lines 247–256): `Papers.arxiv_2509_08726.IsNetworkMixingMatrix`,
  `Papers.arxiv_2509_08726.isNetworkMixingMatrix_def`,
  `Papers.arxiv_2509_08726.isNetworkMixingMatrix_iff`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.isHermitian`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.nonempty`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.transpose_mulVec_const_one`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.mem_ker_one_sub_iff_const`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.toIsGossipMixing`,
  `Papers.arxiv_2509_08726.IsNetworkMixingMatrix.of_connected`,
  `Papers.arxiv_2509_08726.spectralGap_pos_of_networkMixing`,
  `Papers.arxiv_2509_08726.spectralGap_le_one_of_networkMixing`.
* Section 2 (Proposition 2, lines 258–265) and Section 4 (lines 447–452,
  Lemma 3, lines 468–473):
  `Papers.arxiv_2509_08726.gossipContractionFactor`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_def`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_zero`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_nonneg`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_pos`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_antitone_nat`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_le_inv_of_ge`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_lt_inv_of_ge`,
  `Papers.arxiv_2509_08726.gossipContractionFactor_lt_one_of_ge`,
  `Papers.arxiv_2509_08726.finiteMean_accGossip_of_networkMixing`,
  `Papers.arxiv_2509_08726.norm_accGossip_sub_mean_le_of_networkMixing`,
  `Papers.arxiv_2509_08726.accGossip_mean_and_contraction`.
* Non-vacuity and negative witnesses:
  `Papers.arxiv_2509_08726.isNetworkMixingMatrix_finTwo_witness`,
  `Papers.arxiv_2509_08726.accGossip_finTwo_witness`,
  `Papers.arxiv_2509_08726.not_isNetworkMixingMatrix_one_finTwo`,
  `Papers.arxiv_2509_08726.not_isNetworkMixingMatrix_flip_finTwo`.
-/

@[expose] public section

namespace Papers.arxiv_2509_08726

open scoped Matrix

/-! ### 1. Network Mixing Matrices -/

section NetworkMixing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real matrix `W : Matrix ι ι ℝ` is a *network mixing matrix* for a simple graph `G` when `G`
is connected, `W` is symmetric entrywise nonnegative with support matching `G.Adj i j ∨ i = j`,
both `W` and `1 - W` are positive semidefinite, `W *ᵥ 1 = 1`, and `ker (1 - W)` consists solely
of constant vectors. -/
class IsNetworkMixingMatrix (G : SimpleGraph ι) (W : Matrix ι ι ℝ) : Prop where
  /-- The underlying communication network graph `G` is connected (and nonempty). -/
  connected : G.Connected
  /-- `W` is symmetric. -/
  isSymm : W.IsSymm
  /-- All entries of `W` are nonnegative. -/
  nonneg : ∀ i j : ι, 0 ≤ W i j
  /-- Positive entries correspond exactly to graph edges and diagonal entries. -/
  ne_zero_iff : ∀ i j : ι, W i j ≠ 0 ↔ G.Adj i j ∨ i = j
  /-- `W` is symmetric positive semidefinite (`0 ≼ W`). -/
  posSemidef : W.PosSemidef
  /-- `1 - W` is symmetric positive semidefinite (`W ≼ 1`). -/
  one_sub_posSemidef : (1 - W).PosSemidef
  /-- `W` is row-stochastic (`W *ᵥ 1 = 1`). -/
  mulVec_const_one : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1
  /-- Every vector in `ker (1 - W)` is constant across `ι`. -/
  ker_one_sub_le_const : ∀ x : ι → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : ι, x i = x j

/-- Definitional unfolding characterization of `Optimization.DNSGD.IsNetworkMixingMatrix`. -/
theorem isNetworkMixingMatrix_def (G : SimpleGraph ι) (W : Matrix ι ι ℝ) :
    IsNetworkMixingMatrix G W ↔
      G.Connected ∧ W.IsSymm ∧ (∀ i j : ι, 0 ≤ W i j) ∧
        (∀ i j : ι, W i j ≠ 0 ↔ G.Adj i j ∨ i = j) ∧
        W.PosSemidef ∧ (1 - W).PosSemidef ∧ W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
        ∀ x : ι → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : ι, x i = x j :=
  ⟨fun h ↦ ⟨h.connected, h.isSymm, h.nonneg, h.ne_zero_iff, h.posSemidef,
      h.one_sub_posSemidef, h.mulVec_const_one, h.ker_one_sub_le_const⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

@[simp, grind =] theorem isNetworkMixingMatrix_iff (G : SimpleGraph ι) (W : Matrix ι ι ℝ) :
    IsNetworkMixingMatrix G W ↔
      G.Connected ∧ W.IsSymm ∧ (∀ i j : ι, 0 ≤ W i j) ∧
        (∀ i j : ι, W i j ≠ 0 ↔ G.Adj i j ∨ i = j) ∧
        W.PosSemidef ∧ (1 - W).PosSemidef ∧ W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
        ∀ x : ι → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : ι, x i = x j :=
  isNetworkMixingMatrix_def G W

/-- Every network mixing matrix is Hermitian. -/
theorem IsNetworkMixingMatrix.isHermitian {G : SimpleGraph ι} {W : Matrix ι ι ℝ}
    [hW : IsNetworkMixingMatrix G W] : W.IsHermitian :=
  hW.posSemidef.isHermitian

/-- Connectedness of the network graph guarantees that the node index type `ι` is nonempty. -/
theorem IsNetworkMixingMatrix.nonempty {G : SimpleGraph ι} {W : Matrix ι ι ℝ}
    [hW : IsNetworkMixingMatrix G W] : Nonempty ι :=
  hW.connected.nonempty

/-- Every network mixing matrix is column-stochastic (`Wᵀ *ᵥ 1 = 1`). -/
theorem IsNetworkMixingMatrix.transpose_mulVec_const_one {G : SimpleGraph ι} {W : Matrix ι ι ℝ}
    [hW : IsNetworkMixingMatrix G W] : Wᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  rw [hW.isSymm.eq, hW.mulVec_const_one]

/-- The nullspace of `1 - W` equals the span of the all-ones vector. -/
theorem IsNetworkMixingMatrix.mem_ker_one_sub_iff_const {G : SimpleGraph ι} {W : Matrix ι ι ℝ}
    [hW : IsNetworkMixingMatrix G W] (x : ι → ℝ) :
    (1 - W) *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨i₀⟩ := hW.nonempty
    exact ⟨x i₀, funext fun i ↦ hW.ker_one_sub_le_const x hx i i₀⟩
  · subst hc
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hWc : W *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
      have hc1 : (fun _ : ι ↦ c) = c • fun _ : ι ↦ (1 : ℝ) := by ext; simp
      rw [hc1, Matrix.mulVec_smul, hW.mulVec_const_one]
    rw [hWc, sub_self]

/-- Any network mixing matrix for a connected graph `G` satisfies `Matrix.IsGossipMixing`. -/
theorem IsNetworkMixingMatrix.toIsGossipMixing {G : SimpleGraph ι} {W : Matrix ι ι ℝ}
    [hW : IsNetworkMixingMatrix G W] : Matrix.IsGossipMixing W :=
  ⟨hW.posSemidef, hW.one_sub_posSemidef, hW.mulVec_const_one, hW.ker_one_sub_le_const⟩

/-- Connected-graph constructor for `Optimization.DNSGD.IsNetworkMixingMatrix`: any symmetric
positive semidefinite row-stochastic matrix with nonnegative entries whose nonzero support is
`G.Adj i j ∨ i = j` over a connected graph `G` is a network mixing matrix. -/
theorem IsNetworkMixingMatrix.of_connected {G : SimpleGraph ι} {W : Matrix ι ι ℝ}
    (hG : G.Connected) (hWsym : W.IsSymm) (hWpsd : W.PosSemidef) (hWnn : ∀ i j, 0 ≤ W i j)
    (hWnz : ∀ i j, W i j ≠ 0 ↔ G.Adj i j ∨ i = j)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) :
    IsNetworkMixingMatrix G W := by
  have : Nonempty ι := hG.nonempty
  have hgm : Matrix.IsGossipMixing W :=
    Matrix.IsGossipMixing.of_connected hG hWsym hWpsd hWnn hW1 fun i j hij ↦
      lt_of_le_of_ne (hWnn i j) ((hWnz i j).mpr (Or.inl hij)).symm
  exact ⟨hG, hWsym, hWnn, hWnz, hWpsd, hgm.one_sub_posSemidef, hW1, hgm.ker_one_sub_le_const⟩

/-- The spectral gap of any network mixing matrix is strictly positive. -/
theorem spectralGap_pos_of_networkMixing (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [hWmix : IsNetworkMixingMatrix G W] (hW : W.IsHermitian) :
    0 < Matrix.hermitianSpectralGap hW := by
  have : Matrix.IsGossipMixing W := hWmix.toIsGossipMixing
  exact Matrix.hermitianSpectralGap_pos hW

/-- The spectral gap of any network mixing matrix is at most `1`. -/
theorem spectralGap_le_one_of_networkMixing (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [hWmix : IsNetworkMixingMatrix G W] (hW : W.IsHermitian) :
    Matrix.hermitianSpectralGap hW ≤ 1 := by
  have : Matrix.IsGossipMixing W := hWmix.toIsGossipMixing
  exact Matrix.hermitianSpectralGap_le_one hW

end NetworkMixing

/-! ### 2. Contraction Factor and Communication-Round Thresholds -/

section ContractionFactor

/-- Accelerated-gossip contraction factor `ρ(γ, K) = √14 * (1 - (1 - 1 / √2) * √γ) ^ K`
for spectral gap `γ` and `K` Chebyshev multi-consensus rounds. -/
noncomputable def gossipContractionFactor (γ : ℝ) (K : ℕ) : ℝ :=
  Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) * Real.sqrt γ) ^ K

/-- Definitional unfolding lemma for `Optimization.DNSGD.gossipContractionFactor`. -/
theorem gossipContractionFactor_def (γ : ℝ) (K : ℕ) :
    gossipContractionFactor γ K =
      Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) * Real.sqrt γ) ^ K := rfl

@[simp] theorem gossipContractionFactor_zero (γ : ℝ) :
    gossipContractionFactor γ 0 = Real.sqrt 14 := by
  simp [gossipContractionFactor_def]

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

private lemma one_sub_inv_sqrt_two_pos : 0 < 1 - 1 / Real.sqrt 2 := by
  have h1 : 1 / Real.sqrt 2 < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr one_lt_sqrt_two
  linarith

private lemma one_sub_inv_sqrt_two_lt_one : 1 - 1 / Real.sqrt 2 < 1 := by
  have hpos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  linarith

private lemma one_sub_inv_sqrt_two_mul : (1 - 1 / Real.sqrt 2) * (2 + Real.sqrt 2) = 1 := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hsqrt2_pos.ne']
  nlinarith [hsq2]

private lemma contractionBase_pos {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    0 < 1 - (1 - 1 / Real.sqrt 2) * Real.sqrt γ := by
  have hsq : Real.sqrt γ ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt hγ0]
    exact hγ1
  have hsqrtγ : Real.sqrt γ ≤ 1 := by nlinarith [Real.sqrt_nonneg γ]
  have hmul : (1 - 1 / Real.sqrt 2) * Real.sqrt γ ≤ 1 - 1 / Real.sqrt 2 :=
    mul_le_of_le_one_right one_sub_inv_sqrt_two_pos.le hsqrtγ
  linarith [one_sub_inv_sqrt_two_lt_one]

private lemma contractionBase_le_one (γ : ℝ) :
    1 - (1 - 1 / Real.sqrt 2) * Real.sqrt γ ≤ 1 := by
  have hmul : 0 ≤ (1 - 1 / Real.sqrt 2) * Real.sqrt γ :=
    mul_nonneg one_sub_inv_sqrt_two_pos.le (Real.sqrt_nonneg _)
  linarith

/-- For `γ ∈ [0, 1]`, `Optimization.DNSGD.gossipContractionFactor γ K` is strictly positive. -/
theorem gossipContractionFactor_pos {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (K : ℕ) :
    0 < gossipContractionFactor γ K := by
  rw [gossipContractionFactor_def]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos (contractionBase_pos hγ0 hγ1) K)

/-- For `γ ∈ [0, 1]`, `Optimization.DNSGD.gossipContractionFactor γ K` is nonnegative. -/
theorem gossipContractionFactor_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (K : ℕ) :
    0 ≤ gossipContractionFactor γ K :=
  (gossipContractionFactor_pos hγ0 hγ1 K).le

/-- For `γ ∈ [0, 1]`, `Optimization.DNSGD.gossipContractionFactor γ K` is antitone in `K`. -/
theorem gossipContractionFactor_antitone_nat {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) :
    gossipContractionFactor γ K₂ ≤ gossipContractionFactor γ K₁ := by
  rw [gossipContractionFactor_def, gossipContractionFactor_def]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (contractionBase_pos hγ0 hγ1).le (contractionBase_le_one γ) hK)
    (Real.sqrt_nonneg _)

private lemma exp_neg_contraction_le_inv {γ C : ℝ} (hγ0 : 0 < γ) (hC : 0 < C) {K : ℕ}
    (hK : ((2 + Real.sqrt 2) / Real.sqrt γ) * Real.log (Real.sqrt 14 * C) ≤ K) :
    Real.exp (-((K : ℝ) * ((1 - 1 / Real.sqrt 2) * Real.sqrt γ))) ≤ (Real.sqrt 14 * C)⁻¹ := by
  have hsqrtγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hu_pos : 0 < (1 - 1 / Real.sqrt 2) * Real.sqrt γ :=
    mul_pos one_sub_inv_sqrt_two_pos hsqrtγ
  have hmul : ((1 - 1 / Real.sqrt 2) * Real.sqrt γ) * ((2 + Real.sqrt 2) / Real.sqrt γ) = 1 := by
    calc ((1 - 1 / Real.sqrt 2) * Real.sqrt γ) * ((2 + Real.sqrt 2) / Real.sqrt γ)
        = ((1 - 1 / Real.sqrt 2) * (2 + Real.sqrt 2)) * (Real.sqrt γ / Real.sqrt γ) := by ring
      _ = 1 * 1 := by rw [one_sub_inv_sqrt_two_mul, div_self hsqrtγ.ne']
      _ = 1 := one_mul 1
  have hlog : Real.log (Real.sqrt 14 * C) ≤ (K : ℝ) * ((1 - 1 / Real.sqrt 2) * Real.sqrt γ) := by
    have h1 := mul_le_mul_of_nonneg_left hK hu_pos.le
    rw [← mul_assoc, hmul, one_mul, mul_comm _ (K : ℝ)] at h1
    exact h1
  have h14C : 0 < Real.sqrt 14 * C := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hC
  calc Real.exp (-((K : ℝ) * ((1 - 1 / Real.sqrt 2) * Real.sqrt γ)))
      ≤ Real.exp (-Real.log (Real.sqrt 14 * C)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
    _ = (Real.exp (Real.log (Real.sqrt 14 * C)))⁻¹ := Real.exp_neg _
    _ = (Real.sqrt 14 * C)⁻¹ := by rw [Real.exp_log h14C]

private lemma sqrt14_mul_inv_sqrt14_mul (C : ℝ) :
    Real.sqrt 14 * (Real.sqrt 14 * C)⁻¹ = C⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_mul]

/-- Logarithmic round bound: for `0 < γ ≤ 1` and `0 < C`, taking
`K ≥ ((2 + √2) / √γ) * log (√14 * C)` guarantees `gossipContractionFactor γ K ≤ C⁻¹`. -/
theorem gossipContractionFactor_le_inv_of_ge {γ C : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hC : 0 < C)
    {K : ℕ} (hK : ((2 + Real.sqrt 2) / Real.sqrt γ) * Real.log (Real.sqrt 14 * C) ≤ K) :
    gossipContractionFactor γ K ≤ C⁻¹ := by
  have hpow : (1 - (1 - 1 / Real.sqrt 2) * Real.sqrt γ) ^ K ≤
      Real.exp (-((K : ℝ) * ((1 - 1 / Real.sqrt 2) * Real.sqrt γ))) := by
    calc (1 - (1 - 1 / Real.sqrt 2) * Real.sqrt γ) ^ K
        ≤ (Real.exp (-((1 - 1 / Real.sqrt 2) * Real.sqrt γ))) ^ K :=
          pow_le_pow_left₀ (contractionBase_pos hγ0.le hγ1).le (Real.one_sub_le_exp_neg _) K
      _ = Real.exp (-((K : ℝ) * ((1 - 1 / Real.sqrt 2) * Real.sqrt γ))) := by
          rw [← Real.exp_nat_mul, mul_neg]
  have hle := hpow.trans (exp_neg_contraction_le_inv hγ0 hC hK)
  rw [gossipContractionFactor_def]
  exact (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)).trans_eq (sqrt14_mul_inv_sqrt14_mul C)

/-- Strict logarithmic round bound: for `0 < γ ≤ 1` and `1 ≤ C`, taking
`K ≥ ((2 + √2) / √γ) * log (√14 * C)` forces `K ≥ 1` and guarantees
`gossipContractionFactor γ K < C⁻¹`. -/
theorem gossipContractionFactor_lt_inv_of_ge {γ C : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hC : 1 ≤ C)
    {K : ℕ} (hK : ((2 + Real.sqrt 2) / Real.sqrt γ) * Real.log (Real.sqrt 14 * C) ≤ K) :
    gossipContractionFactor γ K < C⁻¹ := by
  have h14_gt_one : (1 : ℝ) < Real.sqrt 14 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h14C_gt_one : 1 < Real.sqrt 14 * C :=
    lt_of_lt_of_le h14_gt_one (le_mul_of_one_le_right (Real.sqrt_nonneg _) hC)
  have hlog_pos : 0 < Real.log (Real.sqrt 14 * C) := Real.log_pos h14C_gt_one
  have hden_pos : 0 < (2 + Real.sqrt 2) / Real.sqrt γ :=
    div_pos (by positivity) (Real.sqrt_pos.mpr hγ0)
  have hK_pos : 0 < K := Nat.cast_pos.mp ((mul_pos hden_pos hlog_pos).trans_le hK)
  have hu_pos : 0 < (1 - 1 / Real.sqrt 2) * Real.sqrt γ :=
    mul_pos one_sub_inv_sqrt_two_pos (Real.sqrt_pos.mpr hγ0)
  have hpow_lt : (1 - (1 - 1 / Real.sqrt 2) * Real.sqrt γ) ^ K <
      Real.exp (-((K : ℝ) * ((1 - 1 / Real.sqrt 2) * Real.sqrt γ))) := by
    calc (1 - (1 - 1 / Real.sqrt 2) * Real.sqrt γ) ^ K
        < (Real.exp (-((1 - 1 / Real.sqrt 2) * Real.sqrt γ))) ^ K :=
          pow_lt_pow_left₀ (Real.one_sub_lt_exp_neg hu_pos.ne')
            (contractionBase_pos hγ0.le hγ1).le hK_pos.ne'
      _ = Real.exp (-((K : ℝ) * ((1 - 1 / Real.sqrt 2) * Real.sqrt γ))) := by
          rw [← Real.exp_nat_mul, mul_neg]
  have hlt := hpow_lt.trans_le (exp_neg_contraction_le_inv hγ0 (zero_lt_one.trans_le hC) hK)
  rw [gossipContractionFactor_def]
  exact (mul_lt_mul_of_pos_left hlt (Real.sqrt_pos.mpr (by norm_num))).trans_eq
    (sqrt14_mul_inv_sqrt14_mul C)

/-- Strict contraction below `1`: for `0 < γ ≤ 1`, taking `K ≥ ((2 + √2) / √γ) * log (√14)`
guarantees `gossipContractionFactor γ K < 1`. -/
theorem gossipContractionFactor_lt_one_of_ge {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {K : ℕ}
    (hK : ((2 + Real.sqrt 2) / Real.sqrt γ) * Real.log (Real.sqrt 14) ≤ K) :
    gossipContractionFactor γ K < 1 := by
  simpa using gossipContractionFactor_lt_inv_of_ge hγ0 hγ1 le_rfl (by simpa using hK)

end ContractionFactor

/-! ### 3. Accelerated Gossip Mean Preservation and Contraction -/

section FastMix

/-- Every iterate of Chebyshev-accelerated gossip under a network mixing matrix preserves the
agent mean `TauCeti.finiteMean ℝ`. -/
theorem finiteMean_accGossip_of_networkMixing {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [hWmix : IsNetworkMixingMatrix G W] (hW : W.IsHermitian) (Y : PiLp 2 fun _ : ι ↦ E) (K : ℕ) :
    TauCeti.finiteMean ℝ (Matrix.accGossip W hW Y K) = TauCeti.finiteMean ℝ Y := by
  have : Matrix.IsGossipMixing W := hWmix.toIsGossipMixing
  exact Matrix.finiteMean_accGossip hW Y K

/-- Chebyshev-accelerated gossip under a network mixing matrix contracts the `L²(ι; E)` consensus
error by `gossipContractionFactor (Matrix.hermitianSpectralGap hW) K`. -/
theorem norm_accGossip_sub_mean_le_of_networkMixing {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [hWmix : IsNetworkMixingMatrix G W] (hW : W.IsHermitian) (Y : PiLp 2 fun _ : ι ↦ E) (K : ℕ) :
    let yMean : PiLp 2 fun _ : ι ↦ E := WithLp.toLp 2 fun _ ↦ TauCeti.finiteMean ℝ Y
    ‖Matrix.accGossip W hW Y K - yMean‖ ≤
      gossipContractionFactor (Matrix.hermitianSpectralGap hW) K * ‖Y - yMean‖ := by
  have : Nonempty ι := hWmix.nonempty
  have : Matrix.IsGossipMixing W := hWmix.toIsGossipMixing
  simpa [gossipContractionFactor_def] using Matrix.norm_accGossip_sub_mean_le hW Y K

/-- Combined mean preservation and geometric `L²(ι; E)` contraction for Chebyshev-accelerated
gossip under `Optimization.DNSGD.IsNetworkMixingMatrix`. -/
theorem accGossip_mean_and_contraction {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [hWmix : IsNetworkMixingMatrix G W] (hW : W.IsHermitian) (Y : PiLp 2 fun _ : ι ↦ E) (K : ℕ) :
    let yMean : PiLp 2 fun _ : ι ↦ E := WithLp.toLp 2 fun _ ↦ TauCeti.finiteMean ℝ Y
    TauCeti.finiteMean ℝ (Matrix.accGossip W hW Y K) = TauCeti.finiteMean ℝ Y ∧
      ‖Matrix.accGossip W hW Y K - yMean‖ ≤
        gossipContractionFactor (Matrix.hermitianSpectralGap hW) K * ‖Y - yMean‖ :=
  ⟨finiteMean_accGossip_of_networkMixing G hW Y K,
    norm_accGossip_sub_mean_le_of_networkMixing G hW Y K⟩

end FastMix

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Non-vacuity witness on the complete 2-node graph: `W = [[4/5, 1/5], [1/5, 4/5]]` satisfies
`Optimization.DNSGD.IsNetworkMixingMatrix (⊤ : SimpleGraph (Fin 2)) W`, with
`secondLargestEigenvalue = 3/5`, `hermitianSpectralGap = 2/5`, and `chebyshevGossipParam = 1/9`. -/
theorem isNetworkMixingMatrix_finTwo_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 4 / 5 else 1 / 5
    IsNetworkMixingMatrix (⊤ : SimpleGraph (Fin 2)) W ∧
      ∀ hW : W.IsHermitian,
        Matrix.secondLargestEigenvalue hW = 3 / 5 ∧
          Matrix.hermitianSpectralGap hW = 2 / 5 ∧
          Matrix.chebyshevGossipParam (Matrix.secondLargestEigenvalue hW) = 1 / 9 := by
  intro W
  obtain ⟨hgm, heigs⟩ := Matrix.isGossipMixing_finTwo_witness
  have : Matrix.IsGossipMixing W := hgm
  refine ⟨⟨SimpleGraph.connected_top, Matrix.IsGossipMixing.isSymm W, ?_, ?_,
    hgm.posSemidef, hgm.one_sub_posSemidef, hgm.mulVec_const_one, hgm.ker_one_sub_le_const⟩,
    heigs⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [W]
  · intro i j
    constructor
    · intro _
      exact (em (i = j)).elim Or.inr fun hne ↦ Or.inl ((SimpleGraph.top_adj i j).mpr hne)
    · intro _
      fin_cases i <;> fin_cases j <;> norm_num [W]

/-- Concrete contraction witness on `(⊤ : SimpleGraph (Fin 2))` with mixing matrix
`W = [[4/5, 1/5], [1/5, 4/5]]` and explicit spectral gap `2/5`. -/
theorem accGossip_finTwo_witness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Y : PiLp 2 fun _ : Fin 2 ↦ E) (K : ℕ) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 4 / 5 else 1 / 5
    let yMean : PiLp 2 fun _ : Fin 2 ↦ E := WithLp.toLp 2 fun _ ↦ TauCeti.finiteMean ℝ Y
    ∀ hW : W.IsHermitian,
      TauCeti.finiteMean ℝ (Matrix.accGossip W hW Y K) = TauCeti.finiteMean ℝ Y ∧
        ‖Matrix.accGossip W hW Y K - yMean‖ ≤
          gossipContractionFactor (2 / 5) K * ‖Y - yMean‖ := by
  intro W yMean hW
  have : IsNetworkMixingMatrix (⊤ : SimpleGraph (Fin 2)) W := isNetworkMixingMatrix_finTwo_witness.1
  have hgap : Matrix.hermitianSpectralGap hW = 2 / 5 :=
    (isNetworkMixingMatrix_finTwo_witness.2 hW).2.1
  simpa [yMean, hgap] using accGossip_mean_and_contraction ⊤ hW Y K

/-- Negative witness: the identity matrix on `Fin 2` fails `IsNetworkMixingMatrix` on the complete
2-node graph. -/
theorem not_isNetworkMixingMatrix_one_finTwo :
    ¬ IsNetworkMixingMatrix (⊤ : SimpleGraph (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  fun h ↦ Matrix.not_isGossipMixing_one_finTwo h.toIsGossipMixing

/-- Negative witness: the off-diagonal swap matrix `[[0, 1], [1, 0]]` on `Fin 2` fails
`IsNetworkMixingMatrix` on the complete 2-node graph due to negative eigenvalue `-1`. -/
theorem not_isNetworkMixingMatrix_flip_finTwo :
    ¬ IsNetworkMixingMatrix (⊤ : SimpleGraph (Fin 2))
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) :=
  fun h ↦ Matrix.not_isGossipMixing_neg_eig_finTwo h.toIsGossipMixing

end Witnesses

end Papers.arxiv_2509_08726
