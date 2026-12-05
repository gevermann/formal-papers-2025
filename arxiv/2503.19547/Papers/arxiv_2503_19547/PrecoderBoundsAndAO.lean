module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Santamaria, Mohammad Soleymani,
   Eduard Jorswieck, Jesus Gutierrez, "Interference Minimization in Beyond-Diagonal RIS-assisted
   MIMO Interference Channels", arXiv:2503.19547 (v1), https://arxiv.org/abs/2503.19547.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2503_19547.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Stage II Precoder Design, Rate Lower Bounds, and Joint Min-IL Alternating Optimization

This module formalizes Section IV and Subsection IV-A of Santamaria et al. (`arXiv:2503.19547v1`):
- **Min-IL Precoders & Decoders (Section IV, Equation (19))**:
  - `rxInterfCov` and `txInterfCov`: receiver interference covariance and transmitter reciprocity
    covariance matrices, both positive semidefinite.
  - `precodedIlCost_eq_sum_rxInterfCov` and `precodedIlCost_eq_sum_txInterfCov`: exact
    reformulations of `precodedIlCost` and reciprocity duality.
  - `sum_smallest_eigenvalues_le_trace_semiUnitary`, `bottomEigenvectors`, and
    `exists_semiUnitary_eq_sum_smallest_eigenvalues`: bottom-`d` eigenvectors minimize
    `Re tr(Uᴴ S U)` over semi-unitary matrices `IsSemiUnitary U`.
- **Achievable TIN Rate & Lemma 2 (`\label{lem-3}`, Equation (20))**:
  - `userRate` and `userRate_nonneg`: achievable rate treating interference as noise (TIN).
  - `logDet_quadFrac_lower_bound_rect`, `logDet_quadFrac_lower_bound`,
    `logDet_quadFrac_lower_bound_self`, and `logDet_quadFrac_lower_bound_counterexample_literal`:
    repaired matrix log-determinant lower bound (fixing the typo `\Upsilon^{-1}` →
    `\bar{\Upsilon}^{-1}` in line 550 of `main_2column.tex`) together with self-equality and a
    `Fin 1` counterexample to the literal text.
- **Lemma 3 & MM Surrogate for Max Sum-Rate**:
  - `userRateSurrogate`, `userRateSurrogate_le_userRate`, `userRateSurrogate_self`,
    `concaveOn_userRateSurrogate`, `mm_surrogate_monotone`, and
    `userRateSurrogate_counterexample_literal`: repaired concave minorant (fixing the spurious
    `∑_l` in line 575 and unbound index `H̃_{lk}` in lines 586 & 590) together with a `K = 2, N = 1`
    counterexample to the literal formula.
- **Joint Min-IL Alternating Optimization (Subsection IV-A, Eq. (25), Algorithm 4)**:
  - `jointMinIL_three_step_monotone` and `algorithm4_precodedIlCost_converges`: three-step descent
    and objective convergence of Algorithm 4.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2503_19547

/-! ### 1. Min-IL Precoders & Decoders (Section IV, Equation (19)) -/

/-- Receiver interference covariance matrix at receiver `k`:
`S_k = ∑_{l ≠ k} H̃_{lk} V_l V_lᴴ H̃_{lk}ᴴ`. -/
def rxInterfCov {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ) (k : Fin K) :
    Matrix (Fin (N_R k)) (Fin (N_R k)) ℂ :=
  ∑ l ∈ Finset.univ.erase k,
    ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ

theorem rxInterfCov_def {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ) (k : Fin K) :
    rxInterfCov ch Θ V k = ∑ l ∈ Finset.univ.erase k,
      ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ := by
  unfold rxInterfCov; rfl

/-- Receiver interference covariance `rxInterfCov` is positive semidefinite. -/
theorem rxInterfCov_posSemidef {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ) (k : Fin K) :
    (rxInterfCov ch Θ V k).PosSemidef := by
  rw [rxInterfCov_def]
  refine Matrix.posSemidef_sum _ fun l _ ↦ ?_
  have h : ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ =
      (ch.effChannel Θ l k * V l) * (ch.effChannel Θ l k * V l)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Receiver interference covariance `rxInterfCov` is Hermitian. -/
theorem rxInterfCov_isHermitian {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ) (k : Fin K) :
    (rxInterfCov ch Θ V k).IsHermitian :=
  (rxInterfCov_posSemidef ch Θ V k).isHermitian

/-- Transmitter reciprocity interference covariance matrix at transmitter `l`:
`∑_{k ≠ l} H̃_{lk}ᴴ U_k U_kᴴ H̃_{lk}`. -/
def txInterfCov {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ) (l : Fin K) :
    Matrix (Fin (N_T l)) (Fin (N_T l)) ℂ :=
  ∑ k ∈ Finset.univ.erase l,
    (ch.effChannel Θ l k)ᴴ * U k * (U k)ᴴ * ch.effChannel Θ l k

theorem txInterfCov_def {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ) (l : Fin K) :
    txInterfCov ch Θ U l = ∑ k ∈ Finset.univ.erase l,
      (ch.effChannel Θ l k)ᴴ * U k * (U k)ᴴ * ch.effChannel Θ l k := by
  unfold txInterfCov; rfl

/-- Transmitter reciprocity covariance `txInterfCov` is positive semidefinite. -/
theorem txInterfCov_posSemidef {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ) (l : Fin K) :
    (txInterfCov ch Θ U l).PosSemidef := by
  rw [txInterfCov_def]
  refine Matrix.posSemidef_sum _ fun k _ ↦ ?_
  have h : (ch.effChannel Θ l k)ᴴ * U k * (U k)ᴴ * ch.effChannel Θ l k =
      ((U k)ᴴ * ch.effChannel Θ l k)ᴴ * ((U k)ᴴ * ch.effChannel Θ l k) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Transmitter reciprocity covariance `txInterfCov` is Hermitian. -/
theorem txInterfCov_isHermitian {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ) (l : Fin K) :
    (txInterfCov ch Θ U l).IsHermitian :=
  (txInterfCov_posSemidef ch Θ U l).isHermitian

/-- Decoder-side interference leakage identity (Equation (19)):
`precodedIlCost U V Θ = ∑ k, Re tr(U_kᴴ * rxInterfCov ch Θ V k * U_k)`. -/
theorem precodedIlCost_eq_sum_rxInterfCov {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R)
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    ch.precodedIlCost U V Θ =
      ∑ k : Fin K, Complex.re ((U k)ᴴ * rxInterfCov ch Θ V k * U k).trace := by
  rw [BDRISChannel.precodedIlCost_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rxInterfCov_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sqFrobeniusNorm_def, BDRISChannel.postChannel_def]
  have htr : (((U k)ᴴ * ch.effChannel Θ l k * V l)ᴴ *
      ((U k)ᴴ * ch.effChannel Θ l k * V l)).trace =
      ((U k)ᴴ * (ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ) * U k).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [htr]

/-- Precoder-side reciprocity duality identity (Equation (19)):
`precodedIlCost U V Θ = ∑ l, Re tr(V_lᴴ * txInterfCov ch Θ U l * V_l)`. -/
theorem precodedIlCost_eq_sum_txInterfCov {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R)
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    ch.precodedIlCost U V Θ =
      ∑ l : Fin K, Complex.re ((V l)ᴴ * txInterfCov ch Θ U l * V l).trace := by
  rw [BDRISChannel.precodedIlCost_def]
  have hswap :
      (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
        sqFrobeniusNorm (ch.postChannel U V Θ l k)) =
      ∑ l : Fin K, ∑ k ∈ Finset.univ.erase l,
        sqFrobeniusNorm (ch.postChannel U V Θ l k) := by
    simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [txInterfCov_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sqFrobeniusNorm_def, BDRISChannel.postChannel_def]
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Any semi-unitary matrix `U : Matrix (Fin N) (Fin d) ℂ` (`Uᴴ * U = 1`) satisfies `d ≤ N`. -/
theorem semiUnitary_col_le_row {N d : ℕ} {U : Matrix (Fin N) (Fin d) ℂ} (hU : IsSemiUnitary U) :
    d ≤ N := by
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul
    (Matrix.isHermitian_one (n := Fin N) (α := ℂ)) (isSemiUnitary_def U |>.mp hU)
  simpa using hinter.card_le

/-- Poincare separation lower bound: for any Hermitian matrix `S : Matrix (Fin N) (Fin N) ℂ`
and semi-unitary matrix `U : Matrix (Fin N) (Fin d) ℂ`, `Re tr(Uᴴ S U)` is bounded below by
the sum of the `d` smallest eigenvalues of `S`. -/
theorem sum_smallest_eigenvalues_le_trace_semiUnitary {N d : ℕ}
    {S : Matrix (Fin N) (Fin N) ℂ} (hS : S.IsHermitian)
    {U : Matrix (Fin N) (Fin d) ℂ} (hU : IsSemiUnitary U) (hdN : d ≤ N) :
    ∑ i : Fin d, hS.eigenvaluesInc (Fin.castLE (by simpa using hdN) i) ≤
      Complex.re (Uᴴ * S * U).trace := by
  have hU' : Uᴴ * U = 1 := (isSemiUnitary_def U).mp hU
  have hB : (Uᴴ * S * U).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U hS
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul hS hU'
  have htr : Complex.re (Uᴴ * S * U).trace =
      ∑ i : Fin (Fintype.card (Fin d)), hB.eigenvaluesInc i := by
    have htrC : (Uᴴ * S * U).trace = ∑ j : Fin d, (hB.eigenvalues j : ℂ) :=
      hB.trace_eq_sum_eigenvalues
    rw [htrC, Complex.re_sum]
    simp only [Complex.ofReal_re]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    have h1 : (∑ j : Fin d, hB.eigenvalues j) =
        ∑ i : Fin (Fintype.card (Fin d)), hB.eigenvalues (e i.rev) := by
      rw [← Equiv.sum_comp (Fin.revPerm.trans e)]
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues, e]
    congr 1
    exact Equiv.symm_apply_apply (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
      i.rev
  rw [htr]
  have hcast : (∑ i : Fin d, hS.eigenvaluesInc (Fin.castLE (by simpa using hdN) i)) =
      ∑ i : Fin (Fintype.card (Fin d)), hS.eigenvaluesInc (Fin.castLE hinter.card_le i) := by
    rw [← Equiv.sum_comp (finCongr (Fintype.card_fin d))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
  rw [hcast]
  exact Finset.sum_le_sum fun i _ ↦ hinter.le_eigenvaluesInc i

/-- Bottom-`d` eigenvectors of a Hermitian matrix `S : Matrix (Fin N) (Fin N) ℂ` stacked as the
columns of an `N × d` semi-unitary matrix. -/
def bottomEigenvectors {N d : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.IsHermitian) (hdN : d ≤ N) : Matrix (Fin N) (Fin d) ℂ :=
  Matrix.of fun a i ↦
    (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) a
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
        (Fin.rev (Fin.castLE (by simpa using hdN) i)))

/-- `bottomEigenvectors hS hdN` satisfies `IsSemiUnitary`. -/
theorem isSemiUnitary_bottomEigenvectors {N d : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.IsHermitian) (hdN : d ≤ N) :
    IsSemiUnitary (bottomEigenvectors hS hdN) := by
  rw [isSemiUnitary_def]
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let f : Fin d → Fin N := fun i ↦ e (Fin.rev (Fin.castLE (by simpa using hdN) i))
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 := e.injective hij
    have h2 := Fin.rev_injective h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bottomEigenvectors, Matrix.of_apply,
    RCLike.star_def, Matrix.one_apply]
  have hQ : (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ *
      (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    hS.eigenvectorUnitary.2.1
  have hcol := congrFun (congrFun hQ (f i)) (f j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Matrix.one_apply] at hcol
  simpa [f, hf_inj.eq_iff] using hcol

/-- `bottomEigenvectors hS hdN` achieves the sum of the `d` smallest eigenvalues of `S`. -/
theorem trace_bottomEigenvectors_eq_sum_smallest_eigenvalues {N d : ℕ}
    {S : Matrix (Fin N) (Fin N) ℂ} (hS : S.IsHermitian) (hdN : d ≤ N) :
    Complex.re ((bottomEigenvectors hS hdN)ᴴ * S * bottomEigenvectors hS hdN).trace =
      ∑ i : Fin d, hS.eigenvaluesInc (Fin.castLE (by simpa using hdN) i) := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let f : Fin d → Fin N := fun i ↦ e (Fin.rev (Fin.castLE (by simpa using hdN) i))
  let U := bottomEigenvectors hS hdN
  have hSU : S * U =
      Matrix.of fun a j ↦ (hS.eigenvalues (f j) : ℂ) * U a j := by
    ext a j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hmul := congrFun (hS.mulVec_eigenvectorBasis (f j)) a
    rw [Matrix.mulVec, dotProduct] at hmul
    simpa [Matrix.IsHermitian.eigenvectorUnitary_apply, U, bottomEigenvectors, f,
      smul_eq_mul] using hmul
  have hU' : Uᴴ * U = 1 := (isSemiUnitary_def U).mp (isSemiUnitary_bottomEigenvectors hS hdN)
  have hUSU : Uᴴ * S * U = Matrix.diagonal fun i : Fin d ↦ (hS.eigenvalues (f i) : ℂ) := by
    rw [Matrix.mul_assoc, hSU]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, RCLike.star_def]
    have hmul : (∑ a : Fin N, starRingEnd ℂ (U a i) * ((hS.eigenvalues (f j) : ℂ) * U a j)) =
        (hS.eigenvalues (f j) : ℂ) * (Uᴴ * U) i j := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hmul, hU', Matrix.one_apply]
    split_ifs with hij
    · subst hij; simp
    · simp
  rw [hUSU, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.ofReal_re, f, e, Matrix.IsHermitian.eigenvalues,
    Matrix.IsHermitian.eigenvaluesInc_def, Equiv.symm_apply_apply]

/-- Existence of a semi-unitary matrix attaining the minimum trace of `Uᴴ S U`. -/
theorem exists_semiUnitary_eq_sum_smallest_eigenvalues {N d : ℕ}
    {S : Matrix (Fin N) (Fin N) ℂ} (hS : S.IsHermitian) (hdN : d ≤ N) :
    ∃ U : Matrix (Fin N) (Fin d) ℂ, IsSemiUnitary U ∧
      Complex.re (Uᴴ * S * U).trace =
        ∑ i : Fin d, hS.eigenvaluesInc (Fin.castLE (by simpa using hdN) i) :=
  ⟨bottomEigenvectors hS hdN, isSemiUnitary_bottomEigenvectors hS hdN,
    trace_bottomEigenvectors_eq_sum_smallest_eigenvalues hS hdN⟩

/-- `bottomEigenvectors hS hdN` minimizes `W ↦ Re tr(Wᴴ S W)` over all semi-unitary `W`. -/
theorem trace_bottomEigenvectors_le_semiUnitary {N d : ℕ}
    {S : Matrix (Fin N) (Fin N) ℂ} (hS : S.IsHermitian) (hdN : d ≤ N)
    {W : Matrix (Fin N) (Fin d) ℂ} (hW : IsSemiUnitary W) :
    Complex.re ((bottomEigenvectors hS hdN)ᴴ * S * bottomEigenvectors hS hdN).trace ≤
      Complex.re (Wᴴ * S * W).trace := by
  rw [trace_bottomEigenvectors_eq_sum_smallest_eigenvalues hS hdN]
  exact sum_smallest_eigenvalues_le_trace_semiUnitary hS hW hdN

/-- Existence of optimal semi-unitary decoders minimizing `precodedIlCost · V Θ`. -/
theorem exists_min_rxInterfCov_decoders {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (hdR : ∀ k : Fin K, d k ≤ N_R k) :
    ∃ U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ,
      (∀ k, IsSemiUnitary (U k)) ∧
        ∀ W : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ,
          (∀ k, IsSemiUnitary (W k)) →
          ch.precodedIlCost U V Θ ≤ ch.precodedIlCost W V Θ := by
  let U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ :=
    fun k ↦ bottomEigenvectors (rxInterfCov_isHermitian ch Θ V k) (hdR k)
  refine ⟨U, fun k ↦ isSemiUnitary_bottomEigenvectors _ (hdR k), fun W hW ↦ ?_⟩
  rw [precodedIlCost_eq_sum_rxInterfCov, precodedIlCost_eq_sum_rxInterfCov]
  exact Finset.sum_le_sum fun k _ ↦
    trace_bottomEigenvectors_le_semiUnitary (rxInterfCov_isHermitian ch Θ V k) (hdR k) (hW k)

/-- Existence of optimal semi-unitary precoders minimizing `precodedIlCost U · Θ`. -/
theorem exists_min_txInterfCov_precoders {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (U : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (hdT : ∀ l : Fin K, d l ≤ N_T l) :
    ∃ V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ,
      (∀ l, IsSemiUnitary (V l)) ∧
        ∀ W : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ,
          (∀ l, IsSemiUnitary (W l)) →
          ch.precodedIlCost U V Θ ≤ ch.precodedIlCost U W Θ := by
  let V : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ :=
    fun l ↦ bottomEigenvectors (txInterfCov_isHermitian ch Θ U l) (hdT l)
  refine ⟨V, fun l ↦ isSemiUnitary_bottomEigenvectors _ (hdT l), fun W hW ↦ ?_⟩
  rw [precodedIlCost_eq_sum_txInterfCov, precodedIlCost_eq_sum_txInterfCov]
  exact Finset.sum_le_sum fun l _ ↦
    trace_bottomEigenvectors_le_semiUnitary (txInterfCov_isHermitian ch Θ U l) (hdT l) (hW l)

/-! ### 2. Achievable TIN Rate & Lemma 2 -/

/-- Achievable TIN rate of user `k` in the symmetric $N \times N$ link setting (Equation (20)):
`r_k = log det (I_N + (σ^2 I_N + rxInterfCov ch Θ V k)⁻¹ * (H̃_{kk} V_k V_kᴴ H̃_{kk}ᴴ))`. -/
def userRate {K M N : ℕ} {d : Fin K → ℕ}
    (ch : BDRISChannel K M (fun _ ↦ N) (fun _ ↦ N))
    (Θ : Matrix (Fin M) (Fin M) ℂ) (σsq : ℝ)
    (V : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ) (k : Fin K) : ℝ :=
  Real.log (Complex.re
    (1 + ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + rxInterfCov ch Θ V k)⁻¹ *
      (ch.effChannel Θ k k * V k * (V k)ᴴ * (ch.effChannel Θ k k)ᴴ)).det)

theorem userRate_def {K M N : ℕ} {d : Fin K → ℕ}
    (ch : BDRISChannel K M (fun _ ↦ N) (fun _ ↦ N))
    (Θ : Matrix (Fin M) (Fin M) ℂ) (σsq : ℝ)
    (V : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ) (k : Fin K) :
    userRate ch Θ σsq V k = Real.log (Complex.re
      (1 + ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + rxInterfCov ch Θ V k)⁻¹ *
        (ch.effChannel Θ k k * V k * (V k)ᴴ * (ch.effChannel Θ k k)ᴴ)).det) := by
  unfold userRate; rfl

private lemma posDef_smul_one {N : ℕ} {σsq : ℝ} (hσsq : 0 < σsq) :
    ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef := by
  have h1 : (σsq • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef := Matrix.PosDef.one.smul hσsq
  simpa [Complex.real_smul] using h1

private lemma det_one_add_inv_mul_mul_conjTranspose_ge_one {N d : ℕ}
    {Υ : Matrix (Fin N) (Fin N) ℂ} (hΥ : Υ.PosDef) (Λ : Matrix (Fin N) (Fin d) ℂ) :
    1 ≤ Complex.re (1 + Υ⁻¹ * Λ * Λᴴ).det := by
  let X : Matrix (Fin d) (Fin d) ℂ := 1 + Λᴴ * Υ⁻¹ * Λ
  have hX_psd : (Λᴴ * Υ⁻¹ * Λ).PosSemidef :=
    hΥ.inv.posSemidef.conjTranspose_mul_mul_same Λ
  have hX : X.PosDef := Matrix.PosDef.one.add_posSemidef hX_psd
  have hdet : (1 + Υ⁻¹ * Λ * Λᴴ).det = X.det := by
    rw [Matrix.det_one_add_mul_comm (Υ⁻¹ * Λ) Λᴴ, ← Matrix.mul_assoc]
  have hre : Complex.re X.det = ∏ i : Fin d, hX.isHermitian.eigenvalues i :=
    PaperLib.Matrix.PosDef.re_det_eq_prod_eigenvalues hX
  rw [hdet, hre]
  refine Finset.one_le_prod₀ fun i _ ↦ ?_
  have heig := hX.isHermitian.eigenvalues_eq i
  let v := ⇑(hX.isHermitian.eigenvectorBasis i)
  have h1 : Complex.re (dotProduct (star v) v) = 1 := by
    have hin : ⟪hX.isHermitian.eigenvectorBasis i, hX.isHermitian.eigenvectorBasis i⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hX.isHermitian.eigenvectorBasis.orthonormal.1 i]
      norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hin
    simpa [v] using congrArg Complex.re hin
  have hmul : dotProduct (star v) (X *ᵥ v) =
      dotProduct (star v) v + dotProduct (star v) ((Λᴴ * Υ⁻¹ * Λ) *ᵥ v) := by
    simp only [X, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  have hnonneg : 0 ≤ Complex.re (dotProduct (star v) ((Λᴴ * Υ⁻¹ * Λ) *ᵥ v)) :=
    hX_psd.re_dotProduct_nonneg v
  rw [heig, RCLike.re_to_complex, hmul, Complex.add_re, h1]
  linarith

/-- Nonnegativity of achievable TIN user rate `userRate` when `0 < σsq`. -/
theorem userRate_nonneg {K M N : ℕ} {d : Fin K → ℕ}
    (ch : BDRISChannel K M (fun _ ↦ N) (fun _ ↦ N))
    (Θ : Matrix (Fin M) (Fin M) ℂ) {σsq : ℝ} (hσsq : 0 < σsq)
    (V : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ) (k : Fin K) :
    0 ≤ userRate ch Θ σsq V k := by
  rw [userRate_def]
  have hΥ : ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + rxInterfCov ch Θ V k).PosDef :=
    (posDef_smul_one hσsq).add_posSemidef (rxInterfCov_posSemidef ch Θ V k)
  have hprod : ch.effChannel Θ k k * V k * (V k)ᴴ * (ch.effChannel Θ k k)ᴴ =
      (ch.effChannel Θ k k * V k) * (ch.effChannel Θ k k * V k)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hprod, ← Matrix.mul_assoc]
  exact Real.log_nonneg (det_one_add_inv_mul_mul_conjTranspose_ge_one hΥ _)

private lemma re_trace_posDef_mul_posSemidef_nonneg {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosSemidef) :
    0 ≤ Complex.re (A * B).trace := by
  classical
  let Q : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)
  have hA_spec : A = Q * D * Qᴴ := by
    simpa [Q, D, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hA.isHermitian.spectral_theorem
  let C : Matrix n n ℂ := Qᴴ * B * Q
  have hC : C.PosSemidef := hB.conjTranspose_mul_mul_same Q
  have htr : (A * B).trace = ∑ i : n, (hA.isHermitian.eigenvalues i : ℂ) * C i i := by
    calc (A * B).trace = (Q * D * Qᴴ * B).trace := by rw [hA_spec]
      _ = (D * (Qᴴ * B * Q)).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (D * C).trace := rfl
      _ = ∑ i : n, (hA.isHermitian.eigenvalues i : ℂ) * C i i := by
          simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, D]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hpos : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  have hdiag : (0 : ℂ) ≤ C i i := hC.diag_nonneg
  have hdiag_re : 0 ≤ (C i i).re := (RCLike.nonneg_iff.mp hdiag).1
  have hdiag_im : (C i i).im = 0 := (RCLike.nonneg_iff.mp hdiag).2
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hdiag_im]
  nlinarith

private lemma woodbury_one_add_inv {N d : ℕ} (Λ : Matrix (Fin N) (Fin d) ℂ)
    {Υ : Matrix (Fin N) (Fin N) ℂ} (hΥ : Υ.PosDef) :
    (1 + Λᴴ * Υ⁻¹ * Λ)⁻¹ = 1 - Λᴴ * (Λ * Λᴴ + Υ)⁻¹ * Λ := by
  let M : Matrix (Fin N) (Fin N) ℂ := Λ * Λᴴ + Υ
  let X : Matrix (Fin d) (Fin d) ℂ := 1 + Λᴴ * Υ⁻¹ * Λ
  have hM : M.PosDef := hΥ.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose Λ)
  have hX : X.PosDef :=
    Matrix.PosDef.one.add_posSemidef (hΥ.inv.posSemidef.conjTranspose_mul_mul_same Λ)
  have hM_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hΥ_unit : IsUnit Υ.det := (Matrix.isUnit_iff_isUnit_det Υ).mp hΥ.isUnit
  refine Matrix.inv_eq_right_inv ?_
  have h1 : Υ⁻¹ * (Λ * Λᴴ) * M⁻¹ = Υ⁻¹ - M⁻¹ := by
    have hsub : Λ * Λᴴ = M - Υ := by simp [M]
    calc
      Υ⁻¹ * (Λ * Λᴴ) * M⁻¹
        = Υ⁻¹ * (M - Υ) * M⁻¹ := by rw [hsub]
      _ = (Υ⁻¹ * M) * M⁻¹ - (Υ⁻¹ * Υ) * M⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = Υ⁻¹ * (M * M⁻¹) - (Υ⁻¹ * Υ) * M⁻¹ := by rw [Matrix.mul_assoc]
      _ = Υ⁻¹ - M⁻¹ := by
          rw [M.mul_nonsing_inv hM_unit, Matrix.mul_one,
            Matrix.nonsing_inv_mul Υ hΥ_unit, Matrix.one_mul]
  calc
    X * (1 - Λᴴ * M⁻¹ * Λ)
      = (1 + Λᴴ * Υ⁻¹ * Λ) - (1 + Λᴴ * Υ⁻¹ * Λ) * (Λᴴ * M⁻¹ * Λ) := by
        rw [Matrix.mul_sub, Matrix.mul_one]
    _ = 1 + Λᴴ * Υ⁻¹ * Λ - Λᴴ * M⁻¹ * Λ - Λᴴ * (Υ⁻¹ * (Λ * Λᴴ) * M⁻¹) * Λ := by
        simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    _ = 1 + Λᴴ * Υ⁻¹ * Λ - Λᴴ * M⁻¹ * Λ - Λᴴ * (Υ⁻¹ - M⁻¹) * Λ := by rw [h1]
    _ = 1 := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]
        abel

private lemma woodbury_inv_sub_add_inv {N d : ℕ} (Λbar : Matrix (Fin N) (Fin d) ℂ)
    {Υbar : Matrix (Fin N) (Fin N) ℂ} (hΥbar : Υbar.PosDef) :
    Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹ =
      Υbar⁻¹ * Λbar * (1 + Λbarᴴ * Υbar⁻¹ * Λbar)⁻¹ * Λbarᴴ * Υbar⁻¹ := by
  let Mbar : Matrix (Fin N) (Fin N) ℂ := Λbar * Λbarᴴ + Υbar
  let Xbar : Matrix (Fin d) (Fin d) ℂ := 1 + Λbarᴴ * Υbar⁻¹ * Λbar
  have hMbar : Mbar.PosDef :=
    hΥbar.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose Λbar)
  have hXbar : Xbar.PosDef :=
    Matrix.PosDef.one.add_posSemidef (hΥbar.inv.posSemidef.conjTranspose_mul_mul_same Λbar)
  have hΥbar_unit : IsUnit Υbar.det := (Matrix.isUnit_iff_isUnit_det Υbar).mp hΥbar.isUnit
  have hXbar_unit : IsUnit Xbar.det := (Matrix.isUnit_iff_isUnit_det Xbar).mp hXbar.isUnit
  have hMinv : Mbar⁻¹ = Υbar⁻¹ - Υbar⁻¹ * Λbar * Xbar⁻¹ * Λbarᴴ * Υbar⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have hXbar_split : Λbarᴴ * Υbar⁻¹ * Λbar + 1 = Xbar := by simp [Xbar, add_comm]
    have hterm2 :
        (Λbar * Λbarᴴ + Υbar) * (Υbar⁻¹ * Λbar * Xbar⁻¹ * Λbarᴴ * Υbar⁻¹) =
          Λbar * ((Λbarᴴ * Υbar⁻¹ * Λbar + 1) * Xbar⁻¹) * Λbarᴴ * Υbar⁻¹ := by
      have hsub1 :
          Λbar * Λbarᴴ * (Υbar⁻¹ * Λbar * Xbar⁻¹ * Λbarᴴ * Υbar⁻¹) =
            Λbar * ((Λbarᴴ * Υbar⁻¹ * Λbar) * Xbar⁻¹ * Λbarᴴ * Υbar⁻¹) := by
        simp only [Matrix.mul_assoc]
      have hsub2 :
          Υbar * (Υbar⁻¹ * Λbar * Xbar⁻¹ * Λbarᴴ * Υbar⁻¹) =
            Λbar * (Xbar⁻¹ * Λbarᴴ * Υbar⁻¹) := by
        calc
          Υbar * (Υbar⁻¹ * Λbar * Xbar⁻¹ * Λbarᴴ * Υbar⁻¹)
            = (Υbar * Υbar⁻¹) * (Λbar * (Xbar⁻¹ * Λbarᴴ * Υbar⁻¹)) := by
              simp only [Matrix.mul_assoc]
          _ = Λbar * (Xbar⁻¹ * Λbarᴴ * Υbar⁻¹) := by
              rw [Υbar.mul_nonsing_inv hΥbar_unit, Matrix.one_mul]
      rw [Matrix.add_mul, hsub1, hsub2, ← Matrix.mul_add]
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    calc
      Mbar * (Υbar⁻¹ - Υbar⁻¹ * Λbar * Xbar⁻¹ * Λbarᴴ * Υbar⁻¹)
        = (Λbar * Λbarᴴ + Υbar) * Υbar⁻¹ -
            (Λbar * Λbarᴴ + Υbar) * (Υbar⁻¹ * Λbar * Xbar⁻¹ * Λbarᴴ * Υbar⁻¹) := by
          rw [Matrix.mul_sub]
      _ = Λbar * Λbarᴴ * Υbar⁻¹ + 1 -
            Λbar * ((Λbarᴴ * Υbar⁻¹ * Λbar + 1) * Xbar⁻¹) * Λbarᴴ * Υbar⁻¹ := by
          rw [Matrix.add_mul, Υbar.mul_nonsing_inv hΥbar_unit, hterm2]
      _ = Λbar * Λbarᴴ * Υbar⁻¹ + 1 - Λbar * (Xbar * Xbar⁻¹) * Λbarᴴ * Υbar⁻¹ := by
          rw [hXbar_split]
      _ = 1 := by
          rw [Xbar.mul_nonsing_inv hXbar_unit, Matrix.mul_one]
          abel
  rw [hMinv]
  abel

private lemma quad_trace_identity_aux {N d : ℕ}
    (Λ Λbar : Matrix (Fin N) (Fin d) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ)
    (Xbar : Matrix (Fin d) (Fin d) ℂ) (Υbar : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin d) (Fin N) ℂ)
    (hBherm : Bᴴ = B)
    (hMherm : (M⁻¹)ᴴ = M⁻¹)
    (hM_unit : IsUnit M.det)
    (hXY : Xbar * Y = Λbarᴴ * Υbar⁻¹)
    (hYhXbar : Yᴴ * Xbar = Υbar⁻¹ * Λbar)
    (hYhXbarY : Yᴴ * Xbar * Y = B) :
    let Z : Matrix (Fin d) (Fin N) ℂ := Y - Λᴴ * M⁻¹
    (Xbar * (Z * M * Zᴴ)).trace =
      (Bᴴ * M).trace -
        (Υbar⁻¹ * Λbar * Λᴴ).trace - (Λ * Λbarᴴ * Υbar⁻¹).trace +
        (Xbar * Λᴴ * M⁻¹ * Λ).trace := by
  intro Z
  have hcyc : (Xbar * (Z * M * Zᴴ)).trace = (Zᴴ * Xbar * Z * M).trace := by
    calc (Xbar * (Z * M * Zᴴ)).trace
        = (Z * M * Zᴴ * Xbar).trace := Matrix.trace_mul_comm Xbar (Z * M * Zᴴ)
      _ = ((Z * M) * (Zᴴ * Xbar)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Zᴴ * Xbar) * (Z * M)).trace := Matrix.trace_mul_comm (Z * M) (Zᴴ * Xbar)
      _ = (Zᴴ * Xbar * Z * M).trace := by simp only [Matrix.mul_assoc]
  have hZ_exp : Zᴴ * Xbar * Z =
      B - Yᴴ * Xbar * Λᴴ * M⁻¹ - M⁻¹ * Λ * Xbar * Y +
        M⁻¹ * Λ * Xbar * Λᴴ * M⁻¹ := by
    have hZh : Zᴴ = Yᴴ - M⁻¹ * Λ := by
      dsimp only [Z]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hMherm,
        Matrix.conjTranspose_conjTranspose]
    calc Zᴴ * Xbar * Z
        = (Yᴴ - M⁻¹ * Λ) * Xbar * (Y - Λᴴ * M⁻¹) := by rw [hZh]
      _ = Yᴴ * Xbar * Y - Yᴴ * Xbar * Λᴴ * M⁻¹ - M⁻¹ * Λ * Xbar * Y +
            M⁻¹ * Λ * Xbar * Λᴴ * M⁻¹ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
      _ = B - Yᴴ * Xbar * Λᴴ * M⁻¹ - M⁻¹ * Λ * Xbar * Y +
            M⁻¹ * Λ * Xbar * Λᴴ * M⁻¹ := by rw [hYhXbarY]
  have ht1 : (Yᴴ * Xbar * Λᴴ * M⁻¹ * M).trace = (Υbar⁻¹ * Λbar * Λᴴ).trace := by
    rw [hYhXbar, Matrix.mul_assoc (Υbar⁻¹ * Λbar * Λᴴ) M⁻¹ M,
      M.nonsing_inv_mul hM_unit, Matrix.mul_one]
  have ht2 : (M⁻¹ * Λ * Xbar * Y * M).trace = (Λ * Λbarᴴ * Υbar⁻¹).trace := by
    calc (M⁻¹ * Λ * Xbar * Y * M).trace
        = ((M⁻¹ * (Λ * (Xbar * Y))) * M).trace := by simp only [Matrix.mul_assoc]
      _ = (M * (M⁻¹ * (Λ * (Xbar * Y)))).trace := Matrix.trace_mul_comm _ M
      _ = ((M * M⁻¹) * (Λ * (Xbar * Y))).trace := by simp only [Matrix.mul_assoc]
      _ = (Λ * (Λbarᴴ * Υbar⁻¹)).trace := by
          rw [M.mul_nonsing_inv hM_unit, Matrix.one_mul, hXY]
      _ = (Λ * Λbarᴴ * Υbar⁻¹).trace := by simp only [Matrix.mul_assoc]
  have ht3 : (M⁻¹ * Λ * Xbar * Λᴴ * M⁻¹ * M).trace = (Xbar * Λᴴ * M⁻¹ * Λ).trace := by
    calc (M⁻¹ * Λ * Xbar * Λᴴ * M⁻¹ * M).trace
        = ((M⁻¹ * Λ * Xbar * Λᴴ) * (M⁻¹ * M)).trace := by simp only [Matrix.mul_assoc]
      _ = (M⁻¹ * Λ * Xbar * Λᴴ).trace := by
          rw [M.nonsing_inv_mul hM_unit, Matrix.mul_one]
      _ = (Λ * Xbar * Λᴴ * M⁻¹).trace := by
          rw [Matrix.mul_assoc M⁻¹ Λ Xbar, Matrix.mul_assoc M⁻¹ (Λ * Xbar) Λᴴ]
          exact Matrix.trace_mul_comm M⁻¹ (Λ * Xbar * Λᴴ)
      _ = (Λ * (Xbar * Λᴴ * M⁻¹)).trace := by simp only [Matrix.mul_assoc]
      _ = (Xbar * Λᴴ * M⁻¹ * Λ).trace := Matrix.trace_mul_comm Λ (Xbar * Λᴴ * M⁻¹)
  rw [hcyc, hZ_exp, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_sub, hBherm, ht1, ht2, ht3]

private lemma logDet_quadFrac_trace_re_eq {N d : ℕ}
    (Λ Λbar : Matrix (Fin N) (Fin d) ℂ) {Υ Υbar : Matrix (Fin N) (Fin N) ℂ}
    (hΥ : Υ.PosDef) (hΥbar : Υbar.PosDef)
    (X Xbar : Matrix (Fin d) (Fin d) ℂ)
    (hX_def : X = 1 + Λᴴ * Υ⁻¹ * Λ)
    (hXbar_def : Xbar = 1 + Λbarᴴ * Υbar⁻¹ * Λbar)
    (hXbar : Xbar.PosDef) :
    0 ≤ Complex.re ((Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹)ᴴ * (Λ * Λᴴ + Υ)).trace -
        2 * Complex.re (Υbar⁻¹ * Λbar * Λᴴ).trace +
        (Fintype.card (Fin d) - Complex.re (Xbar * X⁻¹).trace) +
        Complex.re (Υbar⁻¹ * Λbar * Λbarᴴ).trace := by
  let M : Matrix (Fin N) (Fin N) ℂ := Λ * Λᴴ + Υ
  let Mbar : Matrix (Fin N) (Fin N) ℂ := Λbar * Λbarᴴ + Υbar
  have hM : M.PosDef := hΥ.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose Λ)
  have hMbar : Mbar.PosDef :=
    hΥbar.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose Λbar)
  have hXinv : X⁻¹ = 1 - Λᴴ * M⁻¹ * Λ := by
    rw [hX_def]
    exact woodbury_one_add_inv Λ hΥ
  have hB : Υbar⁻¹ - Mbar⁻¹ = Υbar⁻¹ * Λbar * Xbar⁻¹ * Λbarᴴ * Υbar⁻¹ := by
    rw [hXbar_def]
    exact woodbury_inv_sub_add_inv Λbar hΥbar
  have hBherm : (Υbar⁻¹ - Mbar⁻¹)ᴴ = Υbar⁻¹ - Mbar⁻¹ :=
    (hΥbar.inv.isHermitian.sub hMbar.inv.isHermitian).eq
  let Y : Matrix (Fin d) (Fin N) ℂ := Xbar⁻¹ * Λbarᴴ * Υbar⁻¹
  let Z : Matrix (Fin d) (Fin N) ℂ := Y - Λᴴ * M⁻¹
  have hnonneg : 0 ≤ Complex.re (Xbar * (Z * M * Zᴴ)).trace :=
    re_trace_posDef_mul_posSemidef_nonneg hXbar (hM.posSemidef.mul_mul_conjTranspose_same Z)
  have hM_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hXbar_unit : IsUnit Xbar.det := (Matrix.isUnit_iff_isUnit_det Xbar).mp hXbar.isUnit
  have hXY : Xbar * Y = Λbarᴴ * Υbar⁻¹ := by
    calc Xbar * (Xbar⁻¹ * Λbarᴴ * Υbar⁻¹)
        = (Xbar * Xbar⁻¹) * Λbarᴴ * Υbar⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Λbarᴴ * Υbar⁻¹ := by rw [Xbar.mul_nonsing_inv hXbar_unit, Matrix.one_mul]
  have hYhXbar : Yᴴ * Xbar = Υbar⁻¹ * Λbar := by
    calc (Xbar⁻¹ * Λbarᴴ * Υbar⁻¹)ᴴ * Xbar
        = Υbar⁻¹ * Λbar * (Xbar⁻¹ * Xbar) := by
          simp only [Matrix.conjTranspose_mul, hΥbar.inv.isHermitian.eq,
            hXbar.inv.isHermitian.eq, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Υbar⁻¹ * Λbar := by rw [Xbar.nonsing_inv_mul hXbar_unit, Matrix.mul_one]
  have hYhXbarY : Yᴴ * Xbar * Y = Υbar⁻¹ - Mbar⁻¹ := by
    calc Yᴴ * Xbar * Y = (Υbar⁻¹ * Λbar) * Y := by rw [hYhXbar]
      _ = Υbar⁻¹ * Λbar * Xbar⁻¹ * Λbarᴴ * Υbar⁻¹ := by
          dsimp only [Y]; simp only [Matrix.mul_assoc]
      _ = Υbar⁻¹ - Mbar⁻¹ := hB.symm
  have hquad_id :
      (Xbar * (Z * M * Zᴴ)).trace =
        ((Υbar⁻¹ - Mbar⁻¹)ᴴ * M).trace -
          (Υbar⁻¹ * Λbar * Λᴴ).trace - (Λ * Λbarᴴ * Υbar⁻¹).trace +
          (Xbar * Λᴴ * M⁻¹ * Λ).trace :=
    quad_trace_identity_aux Λ Λbar M (Υbar⁻¹ - Mbar⁻¹) Xbar Υbar Y
      hBherm hM.inv.isHermitian.eq hM_unit hXY hYhXbar hYhXbarY
  have hcross_re : Complex.re (Λ * Λbarᴴ * Υbar⁻¹).trace =
      Complex.re (Υbar⁻¹ * Λbar * Λᴴ).trace := by
    have hconj : star (Υbar⁻¹ * Λbar * Λᴴ).trace = (Λ * Λbarᴴ * Υbar⁻¹).trace := by
      rw [← Matrix.trace_conjTranspose]
      simp only [Matrix.conjTranspose_mul, hΥbar.inv.isHermitian.eq,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← hconj, RCLike.star_def, Complex.conj_re]
  have hcy : (Λbarᴴ * Υbar⁻¹ * Λbar).trace = (Υbar⁻¹ * Λbar * Λbarᴴ).trace := by
    calc (Λbarᴴ * Υbar⁻¹ * Λbar).trace
        = ((Λbarᴴ * Υbar⁻¹) * Λbar).trace := rfl
      _ = (Λbar * (Λbarᴴ * Υbar⁻¹)).trace := Matrix.trace_mul_comm _ _
      _ = (Λbar * Λbarᴴ * Υbar⁻¹).trace := by simp only [Matrix.mul_assoc]
      _ = (Υbar⁻¹ * (Λbar * Λbarᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (Υbar⁻¹ * Λbar * Λbarᴴ).trace := by simp only [Matrix.mul_assoc]
  have hXbarXinv :
      ((1 : Matrix (Fin d) (Fin d) ℂ).trace - (Xbar * X⁻¹).trace) =
        (Xbar * Λᴴ * M⁻¹ * Λ).trace - (Υbar⁻¹ * Λbar * Λbarᴴ).trace := by
    have hmul : Xbar * X⁻¹ = Xbar - Xbar * (Λᴴ * M⁻¹ * Λ) := by
      rw [hXinv, Matrix.mul_sub, Matrix.mul_one]
    have hXbar_tr : Xbar.trace = (1 : Matrix (Fin d) (Fin d) ℂ).trace +
        (Υbar⁻¹ * Λbar * Λbarᴴ).trace := by
      rw [hXbar_def, Matrix.trace_add, hcy]
    rw [hmul, Matrix.trace_sub, hXbar_tr]
    simp only [Matrix.mul_assoc]
    abel
  have hsub_re : (Fintype.card (Fin d) : ℝ) - Complex.re (Xbar * X⁻¹).trace =
      Complex.re (Xbar * Λᴴ * M⁻¹ * Λ).trace -
        Complex.re (Υbar⁻¹ * Λbar * Λbarᴴ).trace := by
    have h1 := congrArg Complex.re hXbarXinv
    simpa only [Complex.sub_re, Matrix.trace_one, Complex.natCast_re, Fintype.card_fin] using h1
  rw [hquad_id, Complex.add_re, Complex.sub_re, Complex.sub_re, hcross_re] at hnonneg
  dsimp only [M, Mbar] at hnonneg hsub_re
  linarith

/-- Repaired Lemma 2 (`\label{lem-3}` in `main_2column.tex` lines 546–568), generalized to
arbitrary rectangular `N × d` matrices `Λ, Λbar` (fixing the typo `\Upsilon^{-1}` →
`\bar{\Upsilon}^{-1}` in the first RHS term of line 550):
`ln det(I_N + Υ⁻¹ Λ Λᴴ) ≥ ln det(I_N + Υbar⁻¹ Λbar Λbarᴴ) - tr(Υbar⁻¹ Λbar Λbarᴴ) +
  2 Re tr(Υbar⁻¹ Λbar Λᴴ) - tr((Υbar⁻¹ - (Λbar Λbarᴴ + Υbar)⁻¹)ᴴ (Λ Λᴴ + Υ))`. -/
theorem logDet_quadFrac_lower_bound_rect {N d : ℕ}
    (Λ Λbar : Matrix (Fin N) (Fin d) ℂ) {Υ Υbar : Matrix (Fin N) (Fin N) ℂ}
    (hΥ : Υ.PosDef) (hΥbar : Υbar.PosDef) :
    Real.log (Complex.re (1 + Υ⁻¹ * Λ * Λᴴ).det) ≥
      Real.log (Complex.re (1 + Υbar⁻¹ * Λbar * Λbarᴴ).det) -
        Complex.re (Υbar⁻¹ * Λbar * Λbarᴴ).trace +
        2 * Complex.re (Υbar⁻¹ * Λbar * Λᴴ).trace -
        Complex.re ((Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹)ᴴ * (Λ * Λᴴ + Υ)).trace := by
  let X : Matrix (Fin d) (Fin d) ℂ := 1 + Λᴴ * Υ⁻¹ * Λ
  let Xbar : Matrix (Fin d) (Fin d) ℂ := 1 + Λbarᴴ * Υbar⁻¹ * Λbar
  have hX : X.PosDef :=
    Matrix.PosDef.one.add_posSemidef (hΥ.inv.posSemidef.conjTranspose_mul_mul_same Λ)
  have hXbar : Xbar.PosDef :=
    Matrix.PosDef.one.add_posSemidef (hΥbar.inv.posSemidef.conjTranspose_mul_mul_same Λbar)
  have hdetX : (1 + Υ⁻¹ * Λ * Λᴴ).det = X.det := by
    rw [Matrix.det_one_add_mul_comm (Υ⁻¹ * Λ) Λᴴ, ← Matrix.mul_assoc]
  have hdetXbar : (1 + Υbar⁻¹ * Λbar * Λbarᴴ).det = Xbar.det := by
    rw [Matrix.det_one_add_mul_comm (Υbar⁻¹ * Λbar) Λbarᴴ, ← Matrix.mul_assoc]
  have hld : 0 ≤ PaperLib.Matrix.logDetDiv Xbar X :=
    PaperLib.Matrix.PosDef.logDetDiv_nonneg hXbar hX
  rw [PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hXbar hX] at hld
  have hld' : Real.log (Complex.re Xbar.det) + Fintype.card (Fin d) -
      Complex.re (Xbar * X⁻¹).trace ≤ Real.log (Complex.re X.det) := by
    change 0 ≤ Complex.re (Xbar * X⁻¹).trace -
        (Real.log (Complex.re Xbar.det) - Real.log (Complex.re X.det)) -
        Fintype.card (Fin d) at hld
    linarith
  have hquad := logDet_quadFrac_trace_re_eq Λ Λbar hΥ hΥbar X Xbar rfl rfl hXbar
  rw [hdetX, hdetXbar]
  linarith

/-- Square specialization (`N × N`) of `logDet_quadFrac_lower_bound_rect`, matching Lemma 2 in
`main_2column.tex` lines 546–568. -/
theorem logDet_quadFrac_lower_bound {N : ℕ}
    (Λ Λbar Υ Υbar : Matrix (Fin N) (Fin N) ℂ)
    (hΥ : Υ.PosDef) (hΥbar : Υbar.PosDef) :
    Real.log (Complex.re (1 + Υ⁻¹ * Λ * Λᴴ).det) ≥
      Real.log (Complex.re (1 + Υbar⁻¹ * Λbar * Λbarᴴ).det) -
        Complex.re (Υbar⁻¹ * Λbar * Λbarᴴ).trace +
        2 * Complex.re (Υbar⁻¹ * Λbar * Λᴴ).trace -
        Complex.re ((Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹)ᴴ * (Λ * Λᴴ + Υ)).trace :=
  logDet_quadFrac_lower_bound_rect Λ Λbar hΥ hΥbar

/-- Tightness (equality) in `logDet_quadFrac_lower_bound_rect` at `(Λ, Υ) = (Λbar, Υbar)`. -/
theorem logDet_quadFrac_lower_bound_self {N d : ℕ}
    (Λ : Matrix (Fin N) (Fin d) ℂ) {Υ : Matrix (Fin N) (Fin N) ℂ} (hΥ : Υ.PosDef) :
    Real.log (Complex.re (1 + Υ⁻¹ * Λ * Λᴴ).det) -
        Complex.re (Υ⁻¹ * Λ * Λᴴ).trace +
        2 * Complex.re (Υ⁻¹ * Λ * Λᴴ).trace -
        Complex.re ((Υ⁻¹ - (Λ * Λᴴ + Υ)⁻¹)ᴴ * (Λ * Λᴴ + Υ)).trace =
      Real.log (Complex.re (1 + Υ⁻¹ * Λ * Λᴴ).det) := by
  let M : Matrix (Fin N) (Fin N) ℂ := Λ * Λᴴ + Υ
  have hM : M.PosDef := hΥ.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose Λ)
  have hM_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hΥ_unit : IsUnit Υ.det := (Matrix.isUnit_iff_isUnit_det Υ).mp hΥ.isUnit
  have hBherm : (Υ⁻¹ - M⁻¹)ᴴ = Υ⁻¹ - M⁻¹ :=
    (hΥ.inv.isHermitian.sub hM.inv.isHermitian).eq
  have hprod : (Υ⁻¹ - M⁻¹)ᴴ * M = Υ⁻¹ * Λ * Λᴴ := by
    rw [hBherm, Matrix.sub_mul, M.nonsing_inv_mul hM_unit]
    calc Υ⁻¹ * M - 1 = Υ⁻¹ * (Λ * Λᴴ + Υ) - 1 := rfl
      _ = Υ⁻¹ * (Λ * Λᴴ) + Υ⁻¹ * Υ - 1 := by rw [Matrix.mul_add]
      _ = Υ⁻¹ * Λ * Λᴴ := by
          rw [Υ.nonsing_inv_mul hΥ_unit, Matrix.mul_assoc]
          abel
  rw [hprod]
  ring

/-- Counterexample to the literal first term `ln det(I_N + Υ⁻¹ Λbar Λbarᴴ)` in line 550 of
`main_2column.tex` (with `N = 1, Λ = Λbar = 1, Υ = 1/2, Υbar = 1`), where the literal RHS evaluates
to `ln 3 + 1/4 > ln 3`. -/
theorem logDet_quadFrac_lower_bound_counterexample_literal :
    let Λ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Λbar : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Υ : Matrix (Fin 1) (Fin 1) ℂ := (1 / 2 : ℂ) • 1
    let Υbar : Matrix (Fin 1) (Fin 1) ℂ := 1
    Υ.PosDef ∧ Υbar.PosDef ∧
      Real.log (Complex.re (1 + Υ⁻¹ * Λ * Λᴴ).det) = Real.log 3 ∧
      Real.log (Complex.re (1 + Υ⁻¹ * Λbar * Λbarᴴ).det) -
        Complex.re (Υbar⁻¹ * Λbar * Λbarᴴ).trace +
        2 * Complex.re (Υbar⁻¹ * Λbar * Λᴴ).trace -
        Complex.re ((Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹)ᴴ * (Λ * Λᴴ + Υ)).trace =
          Real.log 3 + 1 / 4 ∧
      Real.log (Complex.re (1 + Υ⁻¹ * Λ * Λᴴ).det) <
        Real.log (Complex.re (1 + Υ⁻¹ * Λbar * Λbarᴴ).det) -
          Complex.re (Υbar⁻¹ * Λbar * Λbarᴴ).trace +
          2 * Complex.re (Υbar⁻¹ * Λbar * Λᴴ).trace -
          Complex.re ((Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹)ᴴ * (Λ * Λᴴ + Υ)).trace := by
  dsimp only
  let Λ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Υ : Matrix (Fin 1) (Fin 1) ℂ := (1 / 2 : ℂ) • 1
  let Υbar : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hΥ : Υ.PosDef := by
    have h : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef :=
      Matrix.PosDef.one.smul (by norm_num)
    convert h using 1
    ext i j; fin_cases i; fin_cases j; simp [Υ, Complex.real_smul]
  have hΥbar : Υbar.PosDef := Matrix.PosDef.one
  have hΥ_inv : Υ⁻¹ = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Υ]
  have hMbar_inv : (Λ * Λᴴ + Υbar)⁻¹ = (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Λ, Υbar]
    norm_num
  have hlhs : Real.log (Complex.re (1 + Υ⁻¹ * Λ * Λᴴ).det) = Real.log 3 := by
    rw [hΥ_inv]
    simp [Λ]
    norm_num
  have hrhs : Real.log (Complex.re (1 + Υ⁻¹ * Λ * Λᴴ).det) -
      Complex.re (Υbar⁻¹ * Λ * Λᴴ).trace +
      2 * Complex.re (Υbar⁻¹ * Λ * Λᴴ).trace -
      Complex.re ((Υbar⁻¹ - (Λ * Λᴴ + Υbar)⁻¹)ᴴ * (Λ * Λᴴ + Υ)).trace =
        Real.log 3 + 1 / 4 := by
    rw [hlhs, hMbar_inv]
    simp [Λ, Υ, Υbar, Matrix.trace, Matrix.mul_apply]
    ring
  refine ⟨hΥ, hΥbar, hlhs, hrhs, ?_⟩
  linarith

/-! ### 3. Lemma 3 & MM Surrogate for Max Sum-Rate -/

/-- Repaired concave lower-bound surrogate `r̄_k(V | V̄)` for `userRate` (Lemma 3):
fixes the spurious `∑_l` in line 575 of `main_2column.tex` (using only the `l = k` linear term
`2 Re tr(A_k V_kᴴ H̃_{kk}ᴴ)`) and the unbound index `H̃_{lk}` → `H̃_{kk}` in lines 586 & 590. -/
def userRateSurrogate {K M N : ℕ} {d : Fin K → ℕ}
    (ch : BDRISChannel K M (fun _ ↦ N) (fun _ ↦ N))
    (Θ : Matrix (Fin M) (Fin M) ℂ) (σsq : ℝ)
    (Vbar V : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ) (k : Fin K) : ℝ :=
  let Rk := ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + rxInterfCov ch Θ Vbar k)⁻¹
  let Sbar := ∑ l : Fin K,
    ch.effChannel Θ l k * Vbar l * (Vbar l)ᴴ * (ch.effChannel Θ l k)ᴴ
  let S := ∑ l : Fin K,
    ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ
  let Hkk := ch.effChannel Θ k k
  let ak := Real.log (Complex.re (1 + Rk * Hkk * Vbar k * (Vbar k)ᴴ * Hkkᴴ).det) -
    Complex.re (Rk * Hkk * Vbar k * (Vbar k)ᴴ * Hkkᴴ).trace
  let Ak := Rk * Hkk * Vbar k
  let Bk := Rk - ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + Sbar)⁻¹
  ak + 2 * Complex.re (Ak * (V k)ᴴ * Hkkᴴ).trace -
    Complex.re (Bk * ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + S)).trace

theorem userRateSurrogate_def {K M N : ℕ} {d : Fin K → ℕ}
    (ch : BDRISChannel K M (fun _ ↦ N) (fun _ ↦ N))
    (Θ : Matrix (Fin M) (Fin M) ℂ) (σsq : ℝ)
    (Vbar V : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ) (k : Fin K) :
    userRateSurrogate ch Θ σsq Vbar V k =
      let Rk := ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + rxInterfCov ch Θ Vbar k)⁻¹
      let Sbar := ∑ l : Fin K,
        ch.effChannel Θ l k * Vbar l * (Vbar l)ᴴ * (ch.effChannel Θ l k)ᴴ
      let S := ∑ l : Fin K,
        ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ
      let Hkk := ch.effChannel Θ k k
      let ak := Real.log (Complex.re (1 + Rk * Hkk * Vbar k * (Vbar k)ᴴ * Hkkᴴ).det) -
        Complex.re (Rk * Hkk * Vbar k * (Vbar k)ᴴ * Hkkᴴ).trace
      let Ak := Rk * Hkk * Vbar k
      let Bk := Rk - ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + Sbar)⁻¹
      ak + 2 * Complex.re (Ak * (V k)ᴴ * Hkkᴴ).trace -
        Complex.re (Bk * ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + S)).trace := by
  unfold userRateSurrogate; rfl

private lemma sum_cov_eq_self_add_rxInterfCov {K M N : ℕ} {d : Fin K → ℕ}
    (ch : BDRISChannel K M (fun _ ↦ N) (fun _ ↦ N))
    (Θ : Matrix (Fin M) (Fin M) ℂ)
    (V : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ) (k : Fin K) :
    (∑ l : Fin K, ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ) =
      (ch.effChannel Θ k k * V k) * (ch.effChannel Θ k k * V k)ᴴ + rxInterfCov ch Θ V k := by
  rw [rxInterfCov_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The matrix `B_k` in Lemma 3 is positive semidefinite when `0 < σsq`. -/
theorem userRateSurrogate_B_posSemidef {K M N : ℕ} {d : Fin K → ℕ}
    (ch : BDRISChannel K M (fun _ ↦ N) (fun _ ↦ N))
    (Θ : Matrix (Fin M) (Fin M) ℂ) {σsq : ℝ} (hσsq : 0 < σsq)
    (Vbar : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ) (k : Fin K) :
    (((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + rxInterfCov ch Θ Vbar k)⁻¹ -
      ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + ∑ l : Fin K,
        ch.effChannel Θ l k * Vbar l * (Vbar l)ᴴ * (ch.effChannel Θ l k)ᴴ)⁻¹).PosSemidef := by
  let Υbar := (σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + rxInterfCov ch Θ Vbar k
  let Λbar := ch.effChannel Θ k k * Vbar k
  have hΥbar : Υbar.PosDef :=
    (posDef_smul_one hσsq).add_posSemidef (rxInterfCov_posSemidef ch Θ Vbar k)
  have hsum : (σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ∑ l : Fin K, ch.effChannel Θ l k * Vbar l * (Vbar l)ᴴ * (ch.effChannel Θ l k)ᴴ =
      Λbar * Λbarᴴ + Υbar := by
    rw [sum_cov_eq_self_add_rxInterfCov]
    dsimp only [Λbar, Υbar]
    abel
  rw [show ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      rxInterfCov ch Θ Vbar k)⁻¹ = Υbar⁻¹ from rfl, hsum, woodbury_inv_sub_add_inv Λbar hΥbar]
  let Xbar := 1 + Λbarᴴ * Υbar⁻¹ * Λbar
  have hXbar : Xbar.PosDef :=
    Matrix.PosDef.one.add_posSemidef (hΥbar.inv.posSemidef.conjTranspose_mul_mul_same Λbar)
  have hrewrite :
      Υbar⁻¹ * Λbar * Xbar⁻¹ * Λbarᴴ * Υbar⁻¹ =
        (Υbar⁻¹ * Λbar) * Xbar⁻¹ * (Υbar⁻¹ * Λbar)ᴴ := by
    simp only [Matrix.conjTranspose_mul, hΥbar.inv.isHermitian.eq, Matrix.mul_assoc]
  rw [hrewrite]
  exact hXbar.inv.posSemidef.mul_mul_conjTranspose_same (Υbar⁻¹ * Λbar)

/-- Lemma 3 (`\label{lem-4}`, lower-bound property): `userRateSurrogate ch Θ σsq Vbar V k ≤
userRate ch Θ σsq V k` for all `Vbar, V` when `0 < σsq`. -/
theorem userRateSurrogate_le_userRate {K M N : ℕ} {d : Fin K → ℕ}
    (ch : BDRISChannel K M (fun _ ↦ N) (fun _ ↦ N))
    (Θ : Matrix (Fin M) (Fin M) ℂ) {σsq : ℝ} (hσsq : 0 < σsq)
    (Vbar V : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ) (k : Fin K) :
    userRateSurrogate ch Θ σsq Vbar V k ≤ userRate ch Θ σsq V k := by
  let Υ := (σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + rxInterfCov ch Θ V k
  let Υbar := (σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + rxInterfCov ch Θ Vbar k
  let Λ := ch.effChannel Θ k k * V k
  let Λbar := ch.effChannel Θ k k * Vbar k
  have hΥ : Υ.PosDef := (posDef_smul_one hσsq).add_posSemidef (rxInterfCov_posSemidef ch Θ V k)
  have hΥbar : Υbar.PosDef :=
    (posDef_smul_one hσsq).add_posSemidef (rxInterfCov_posSemidef ch Θ Vbar k)
  have hlem := logDet_quadFrac_lower_bound_rect Λ Λbar hΥ hΥbar
  have hsum : (σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ∑ l : Fin K, ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ =
      Λ * Λᴴ + Υ := by
    rw [sum_cov_eq_self_add_rxInterfCov]; dsimp only [Λ, Υ]; abel
  have hsum_bar : (σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ∑ l : Fin K, ch.effChannel Θ l k * Vbar l * (Vbar l)ᴴ * (ch.effChannel Θ l k)ᴴ =
      Λbar * Λbarᴴ + Υbar := by
    rw [sum_cov_eq_self_add_rxInterfCov]; dsimp only [Λbar, Υbar]; abel
  have hB_herm : (Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹)ᴴ = Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹ :=
    (hΥbar.inv.isHermitian.sub
      (hΥbar.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose Λbar)).inv.isHermitian).eq
  have hsurr_eq : userRateSurrogate ch Θ σsq Vbar V k =
      Real.log (Complex.re (1 + Υbar⁻¹ * Λbar * Λbarᴴ).det) -
        Complex.re (Υbar⁻¹ * Λbar * Λbarᴴ).trace +
        2 * Complex.re (Υbar⁻¹ * Λbar * Λᴴ).trace -
        Complex.re ((Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹)ᴴ * (Λ * Λᴴ + Υ)).trace := by
    rw [userRateSurrogate_def]
    dsimp only
    rw [hsum, hsum_bar, hB_herm]
    simp only [Λ, Λbar, Υ, Υbar, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hrate_eq : userRate ch Θ σsq V k = Real.log (Complex.re (1 + Υ⁻¹ * Λ * Λᴴ).det) := by
    rw [userRate_def]
    simp only [Λ, Υ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hsurr_eq, hrate_eq]
  exact hlem

/-- Lemma 3 (`\label{lem-4}`, tangency/equality at `V = Vbar`):
`userRateSurrogate ch Θ σsq Vbar Vbar k = userRate ch Θ σsq Vbar k`. -/
theorem userRateSurrogate_self {K M N : ℕ} {d : Fin K → ℕ}
    (ch : BDRISChannel K M (fun _ ↦ N) (fun _ ↦ N))
    (Θ : Matrix (Fin M) (Fin M) ℂ) {σsq : ℝ} (hσsq : 0 < σsq)
    (Vbar : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ) (k : Fin K) :
    userRateSurrogate ch Θ σsq Vbar Vbar k = userRate ch Θ σsq Vbar k := by
  let Υbar := (σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + rxInterfCov ch Θ Vbar k
  let Λbar := ch.effChannel Θ k k * Vbar k
  have hΥbar : Υbar.PosDef :=
    (posDef_smul_one hσsq).add_posSemidef (rxInterfCov_posSemidef ch Θ Vbar k)
  have hsum_bar : (σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ∑ l : Fin K, ch.effChannel Θ l k * Vbar l * (Vbar l)ᴴ * (ch.effChannel Θ l k)ᴴ =
      Λbar * Λbarᴴ + Υbar := by
    rw [sum_cov_eq_self_add_rxInterfCov]; dsimp only [Λbar, Υbar]; abel
  have hB_herm : (Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹)ᴴ = Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹ :=
    (hΥbar.inv.isHermitian.sub
      (hΥbar.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose Λbar)).inv.isHermitian).eq
  rw [userRateSurrogate_def]
  dsimp only
  rw [hsum_bar, ← hB_herm, userRate_def]
  have heq :
      Real.log (Complex.re (1 + Υbar⁻¹ * Λbar * Λbarᴴ).det) -
        Complex.re (Υbar⁻¹ * Λbar * Λbarᴴ).trace +
        2 * Complex.re (Υbar⁻¹ * Λbar * Λbarᴴ).trace -
        Complex.re ((Υbar⁻¹ - (Λbar * Λbarᴴ + Υbar)⁻¹)ᴴ * (Λbar * Λbarᴴ + Υbar)).trace =
      Real.log (Complex.re (1 + Υbar⁻¹ * Λbar * Λbarᴴ).det) :=
    logDet_quadFrac_lower_bound_self Λbar hΥbar
  simpa only [Λbar, Υbar, Matrix.conjTranspose_mul, Matrix.mul_assoc] using heq

private lemma real_smul_matrix_eq {m n : ℕ} (c : ℝ) (W : Matrix (Fin m) (Fin n) ℂ) :
    c • W = (c : ℂ) • W := by
  ext i j
  simp [Complex.real_smul]

private lemma real_smul_conjTranspose {m n : ℕ} (c : ℝ) (W : Matrix (Fin m) (Fin n) ℂ) :
    (c • W)ᴴ = (c : ℂ) • Wᴴ := by
  rw [real_smul_matrix_eq]
  ext i j
  simp [Complex.conj_ofReal]

private lemma re_complex_smul_trace {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Complex.re ((c : ℂ) • M).trace = c * Complex.re M.trace := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma convexOn_re_trace_posSemidef_quad {m n : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (fun W : Matrix (Fin m) (Fin n) ℂ ↦ Complex.re (Wᴴ * Q * W).trace) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  let f : Matrix (Fin m) (Fin n) ℂ → ℝ := fun W ↦ Complex.re (Wᴴ * Q * W).trace
  let g : Matrix (Fin m) (Fin n) ℂ → Matrix (Fin m) (Fin n) ℂ → ℝ :=
    fun X Y ↦ Complex.re (Xᴴ * Q * Y).trace
  have hsymm : Complex.re (W₂ᴴ * Q * W₁).trace = Complex.re (W₁ᴴ * Q * W₂).trace := by
    have hconj : star (W₂ᴴ * Q * W₁).trace = (W₁ᴴ * Q * W₂).trace := by
      rw [← Matrix.trace_conjTranspose]
      simp only [Matrix.conjTranspose_mul, hQ.isHermitian.eq,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← hconj, RCLike.star_def, Complex.conj_re]
  have hcomb : f (a • W₁ + b • W₂) =
      a ^ 2 * f W₁ + 2 * a * b * g W₁ W₂ + b ^ 2 * f W₂ := by
    have hW : (a • W₁ + b • W₂)ᴴ * Q * (a • W₁ + b • W₂) =
        ((a ^ 2 : ℝ) : ℂ) • (W₁ᴴ * Q * W₁) + ((a * b : ℝ) : ℂ) • (W₁ᴴ * Q * W₂) +
          ((a * b : ℝ) : ℂ) • (W₂ᴴ * Q * W₁) + ((b ^ 2 : ℝ) : ℂ) • (W₂ᴴ * Q * W₂) := by
      rw [Matrix.conjTranspose_add, real_smul_conjTranspose, real_smul_conjTranspose,
        real_smul_matrix_eq a W₁, real_smul_matrix_eq b W₂]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      simp only [smul_smul, Complex.ofReal_pow, Complex.ofReal_mul]
      rw [mul_comm (b : ℂ) (a : ℂ), sq (a : ℂ), sq (b : ℂ)]
      abel
    simp only [f, g, hW, Matrix.trace_add, Complex.add_re, re_complex_smul_trace]
    rw [hsymm]
    ring
  have hdiff_mat : f (W₁ - W₂) = f W₁ + f W₂ - 2 * g W₁ W₂ := by
    have hsub : (W₁ - W₂)ᴴ * Q * (W₁ - W₂) =
        W₁ᴴ * Q * W₁ - W₁ᴴ * Q * W₂ - W₂ᴴ * Q * W₁ + W₂ᴴ * Q * W₂ := by
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    simp only [f, g, hsub, Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
    rw [hsymm]
    ring
  have hnonneg : 0 ≤ f (W₁ - W₂) := by
    have hpsd : ((W₁ - W₂)ᴴ * Q * (W₁ - W₂)).PosSemidef := hQ.conjTranspose_mul_mul_same _
    exact (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1
  have hprod : 0 ≤ a * b * f (W₁ - W₂) := mul_nonneg (mul_nonneg ha hb) hnonneg
  have h1 : a * f W₁ + b * f W₂ = (a + b) * (a * f W₁ + b * f W₂) := by
    rw [hab, one_mul]
  change f (a • W₁ + b • W₂) ≤ a * f W₁ + b * f W₂
  rw [hcomb]
  rw [hdiff_mat] at hprod
  nlinarith

/-- Concavity of the MM surrogate `userRateSurrogate ch Θ σsq Vbar · k` on all precoders when
`0 < σsq` (Lemma 3). -/
theorem concaveOn_userRateSurrogate {K M N : ℕ} {d : Fin K → ℕ}
    (ch : BDRISChannel K M (fun _ ↦ N) (fun _ ↦ N))
    (Θ : Matrix (Fin M) (Fin M) ℂ) {σsq : ℝ} (hσsq : 0 < σsq)
    (Vbar : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ) (k : Fin K) :
    ConcaveOn ℝ Set.univ
      (fun V : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ ↦
        userRateSurrogate ch Θ σsq Vbar V k) := by
  let Rk := ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + rxInterfCov ch Θ Vbar k)⁻¹
  let Sbar := ∑ l : Fin K,
    ch.effChannel Θ l k * Vbar l * (Vbar l)ᴴ * (ch.effChannel Θ l k)ᴴ
  let Hkk := ch.effChannel Θ k k
  let ak := Real.log (Complex.re (1 + Rk * Hkk * Vbar k * (Vbar k)ᴴ * Hkkᴴ).det) -
    Complex.re (Rk * Hkk * Vbar k * (Vbar k)ᴴ * Hkkᴴ).trace
  let Ak := Rk * Hkk * Vbar k
  let Bk := Rk - ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + Sbar)⁻¹
  have hBk : Bk.PosSemidef := userRateSurrogate_B_posSemidef ch Θ hσsq Vbar k
  let c0 : ℝ := ak - Complex.re (Bk * ((σsq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).trace
  have hc0 : ConcaveOn ℝ Set.univ
      (fun _ : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ ↦ c0) :=
    concaveOn_const c0 convex_univ
  let lin : (∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ) → ℝ :=
    fun V ↦ 2 * Complex.re (Ak * (V k)ᴴ * Hkkᴴ).trace
  have hlin : ConcaveOn ℝ Set.univ lin := by
    refine ⟨convex_univ, fun V₁ _ V₂ _ a b _ _ _ ↦ ?_⟩
    have hadd : Ak * (a • V₁ k + b • V₂ k)ᴴ * Hkkᴴ =
        (a : ℂ) • (Ak * (V₁ k)ᴴ * Hkkᴴ) + (b : ℂ) • (Ak * (V₂ k)ᴴ * Hkkᴴ) := by
      rw [Matrix.conjTranspose_add, real_smul_conjTranspose, real_smul_conjTranspose,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    simp only [lin, Pi.add_apply, Pi.smul_apply, hadd, Matrix.trace_add, Complex.add_re,
      re_complex_smul_trace]
    exact le_of_eq (by ring)
  have hquad_term (l : Fin K) :
      ConvexOn ℝ Set.univ (fun V : ∀ j : Fin K, Matrix (Fin N) (Fin (d j)) ℂ ↦
        Complex.re (Bk * (ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ)).trace) := by
    let Q := (ch.effChannel Θ l k)ᴴ * Bk * ch.effChannel Θ l k
    have hQ : Q.PosSemidef := hBk.conjTranspose_mul_mul_same (ch.effChannel Θ l k)
    have hq_eq (V : ∀ j : Fin K, Matrix (Fin N) (Fin (d j)) ℂ) :
        Complex.re (Bk * (ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ)).trace =
          Complex.re ((V l)ᴴ * Q * V l).trace := by
      congr 1
      rw [Matrix.trace_mul_comm Bk _, Matrix.mul_assoc (ch.effChannel Θ l k * V l * (V l)ᴴ) _ Bk]
      rw [Matrix.mul_assoc (ch.effChannel Θ l k * V l) (V l)ᴴ _,
        Matrix.trace_mul_comm (ch.effChannel Θ l k * V l) _]
      simp only [Q, Matrix.mul_assoc]
    simp_rw [hq_eq]
    have hcvx := convexOn_re_trace_posSemidef_quad (n := d l) hQ
    exact ⟨convex_univ, fun V₁ _ V₂ _ a b ha hb hab ↦
      hcvx.2 (Set.mem_univ (V₁ l)) (Set.mem_univ (V₂ l)) ha hb hab⟩
  have hquad_sum :
      ConvexOn ℝ Set.univ (fun V : ∀ j : Fin K, Matrix (Fin N) (Fin (d j)) ℂ ↦
        ∑ l : Fin K, Complex.re
          (Bk * (ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ)).trace) := by
    refine ⟨convex_univ, fun V₁ _ V₂ _ a b ha hb hab ↦ ?_⟩
    have hle := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin K))) ↦
      (hquad_term l).2 (Set.mem_univ V₁) (Set.mem_univ V₂) ha hb hab
    simpa only [Finset.mul_sum, Finset.sum_add_distrib, smul_eq_mul] using hle
  have hcongr :
      (fun V : ∀ j : Fin K, Matrix (Fin N) (Fin (d j)) ℂ ↦
        userRateSurrogate ch Θ σsq Vbar V k) =
      (fun V ↦ c0 + lin V - ∑ l : Fin K, Complex.re
        (Bk * (ch.effChannel Θ l k * V l * (V l)ᴴ * (ch.effChannel Θ l k)ᴴ)).trace) := by
    ext V
    rw [userRateSurrogate_def]
    dsimp only
    simp only [c0, lin, ak, Ak, Bk, Rk, Sbar, Hkk]
    rw [Matrix.mul_add, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_sum,
      Complex.add_re, Complex.re_sum]
    ring
  rw [hcongr]
  exact (hc0.add hlin).sub hquad_sum

/-- Majorization-Minimization (MM) monotonicity: if `V_next` improves the sum of concave
surrogates centered at `V_curr`, then the true sum rate does not decrease. -/
theorem mm_surrogate_monotone {K M N : ℕ} {d : Fin K → ℕ}
    (ch : BDRISChannel K M (fun _ ↦ N) (fun _ ↦ N))
    (Θ : Matrix (Fin M) (Fin M) ℂ) {σsq : ℝ} (hσsq : 0 < σsq)
    (V_curr V_next : ∀ l : Fin K, Matrix (Fin N) (Fin (d l)) ℂ)
    (hstep : ∑ k : Fin K, userRateSurrogate ch Θ σsq V_curr V_curr k ≤
      ∑ k : Fin K, userRateSurrogate ch Θ σsq V_curr V_next k) :
    ∑ k : Fin K, userRate ch Θ σsq V_curr k ≤ ∑ k : Fin K, userRate ch Θ σsq V_next k := by
  have h1 : ∑ k : Fin K, userRate ch Θ σsq V_curr k =
      ∑ k : Fin K, userRateSurrogate ch Θ σsq V_curr V_curr k :=
    Finset.sum_congr rfl fun k _ ↦ (userRateSurrogate_self ch Θ hσsq V_curr k).symm
  have h2 : ∑ k : Fin K, userRateSurrogate ch Θ σsq V_curr V_next k ≤
      ∑ k : Fin K, userRate ch Θ σsq V_next k :=
    Finset.sum_le_sum fun k _ ↦ userRateSurrogate_le_userRate ch Θ hσsq V_curr V_next k
  linarith

/-- Counterexample (`K = 2, N = 1`) to the literal line 575 formula in `main_2column.tex`
(with the spurious `∑_l` in `2 ∑_l Re tr(A_{lk} V_lᴴ H̃_{lk}ᴴ)`), where even at `V = Vbar` the
literal surrogate evaluates strictly above the true user rate `userRate`. -/
theorem userRateSurrogate_counterexample_literal :
    let ch : BDRISChannel 2 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
      { H := fun _ _ ↦ 1, G := fun _ ↦ 0, F := fun _ ↦ 0 }
    let Θ : Matrix (Fin 1) (Fin 1) ℂ := 0
    let Vbar : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let R0 := ((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + rxInterfCov ch Θ Vbar 0)⁻¹
    let Sbar := ∑ l : Fin 2,
      ch.effChannel Θ l 0 * Vbar l * (Vbar l)ᴴ * (ch.effChannel Θ l 0)ᴴ
    let a0 := Real.log (Complex.re
      (1 + R0 * ch.effChannel Θ 0 0 * Vbar 0 * (Vbar 0)ᴴ * (ch.effChannel Θ 0 0)ᴴ).det) -
      Complex.re (R0 * ch.effChannel Θ 0 0 * Vbar 0 * (Vbar 0)ᴴ * (ch.effChannel Θ 0 0)ᴴ).trace
    let A0 := R0 * ch.effChannel Θ 0 0 * Vbar 0
    let B0 := R0 - ((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + Sbar)⁻¹
    let litSurrogate := a0 +
      2 * ∑ l : Fin 2, Complex.re (A0 * (Vbar l)ᴴ * (ch.effChannel Θ l 0)ᴴ).trace -
      Complex.re (B0 * ((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + Sbar)).trace
    litSurrogate = userRate ch Θ 1 Vbar 0 + 1 ∧ userRate ch Θ 1 Vbar 0 < litSurrogate := by
  dsimp only
  let ch : BDRISChannel 2 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { H := fun _ _ ↦ 1, G := fun _ ↦ 0, F := fun _ ↦ 0 }
  let Θ : Matrix (Fin 1) (Fin 1) ℂ := 0
  let Vbar : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  have hrx : rxInterfCov ch Θ Vbar 0 = 1 := by
    rw [rxInterfCov_def]
    have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [h0, Finset.sum_singleton]
    simp [ch, Θ, Vbar, BDRISChannel.effChannel_def]
  have hR0 : ((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + rxInterfCov ch Θ Vbar 0)⁻¹ =
      (1 / 2 : ℂ) • 1 := by
    rw [hrx]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp
    norm_num
  have hsurr : userRateSurrogate ch Θ 1 Vbar Vbar 0 = userRate ch Θ 1 Vbar 0 :=
    userRateSurrogate_self ch Θ one_pos Vbar 0
  have hlit_diff :
      (∑ l : Fin 2, Complex.re (((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) +
          rxInterfCov ch Θ Vbar 0)⁻¹ * ch.effChannel Θ 0 0 * Vbar 0 *
          (Vbar l)ᴴ * (ch.effChannel Θ l 0)ᴴ).trace) -
        Complex.re (((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) +
          rxInterfCov ch Θ Vbar 0)⁻¹ * ch.effChannel Θ 0 0 * Vbar 0 *
          (Vbar 0)ᴴ * (ch.effChannel Θ 0 0)ᴴ).trace = 1 / 2 := by
    rw [Fin.sum_univ_two, hR0]
    simp [ch, Θ, Vbar, BDRISChannel.effChannel_def]
  have heq :
      (Real.log (Complex.re (1 + ((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) +
          rxInterfCov ch Θ Vbar 0)⁻¹ * ch.effChannel Θ 0 0 * Vbar 0 *
          (Vbar 0)ᴴ * (ch.effChannel Θ 0 0)ᴴ).det) -
        Complex.re (((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + rxInterfCov ch Θ Vbar 0)⁻¹ *
          ch.effChannel Θ 0 0 * Vbar 0 * (Vbar 0)ᴴ * (ch.effChannel Θ 0 0)ᴴ).trace +
        2 * ∑ l : Fin 2, Complex.re (((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) +
          rxInterfCov ch Θ Vbar 0)⁻¹ * ch.effChannel Θ 0 0 * Vbar 0 *
          (Vbar l)ᴴ * (ch.effChannel Θ l 0)ᴴ).trace -
        Complex.re ((((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + rxInterfCov ch Θ Vbar 0)⁻¹ -
          ((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + ∑ l : Fin 2,
            ch.effChannel Θ l 0 * Vbar l * (Vbar l)ᴴ * (ch.effChannel Θ l 0)ᴴ)⁻¹) *
          ((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + ∑ l : Fin 2,
            ch.effChannel Θ l 0 * Vbar l * (Vbar l)ᴴ * (ch.effChannel Θ l 0)ᴴ)).trace) =
      userRate ch Θ 1 Vbar 0 + 1 := by
    rw [← hsurr, userRateSurrogate_def]
    dsimp only
    simp only [Complex.ofReal_one]
    linarith
  exact ⟨heq, by linarith⟩

/-! ### 4. Joint Min-IL Alternating Optimization (Section IV-A, Eq. (25), Algorithm 4) -/

/-- Three-step alternating optimization monotonicity (Algorithm 4):
if `U'` minimizes `precodedIlCost · V Θ` over semi-unitary decoders, `V'` minimizes
`precodedIlCost U' · Θ` over semi-unitary precoders, and `Θ'` decreases
`(ch.projectedChannel U' V').ilCost`, then
`ch.precodedIlCost U' V' Θ' ≤ ch.precodedIlCost U V Θ`. -/
theorem jointMinIL_three_step_monotone {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R)
    (U U' : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (V V' : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (Θ Θ' : Matrix (Fin M) (Fin M) ℂ)
    (hU : ∀ k, IsSemiUnitary (U k))
    (hV : ∀ l, IsSemiUnitary (V l))
    (hstep1 : (∀ k, IsSemiUnitary (U' k)) ∧
      ∀ W : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ,
        (∀ k, IsSemiUnitary (W k)) → ch.precodedIlCost U' V Θ ≤ ch.precodedIlCost W V Θ)
    (hstep2 : (∀ l, IsSemiUnitary (V' l)) ∧
      ∀ W : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ,
        (∀ l, IsSemiUnitary (W l)) → ch.precodedIlCost U' V' Θ ≤ ch.precodedIlCost U' W Θ)
    (hstep3 : (ch.projectedChannel U' V').ilCost Θ' ≤
      (ch.projectedChannel U' V').ilCost Θ) :
    ch.precodedIlCost U' V' Θ' ≤ ch.precodedIlCost U V Θ := by
  have h1 : ch.precodedIlCost U' V Θ ≤ ch.precodedIlCost U V Θ := hstep1.2 U hU
  have h2 : ch.precodedIlCost U' V' Θ ≤ ch.precodedIlCost U' V Θ := hstep2.2 V hV
  have h3 : ch.precodedIlCost U' V' Θ' ≤ ch.precodedIlCost U' V' Θ := by
    rw [BDRISChannel.precodedIlCost_eq_projected_ilCost,
      BDRISChannel.precodedIlCost_eq_projected_ilCost]
    exact hstep3
  exact h3.trans (h2.trans h1)

/-- Convergence of the joint min-IL alternating optimization objective sequence in Algorithm 4:
every trajectory generated by the three-step updates converges to
a nonnegative limit `L ≥ 0`. -/
theorem algorithm4_precodedIlCost_converges {K M : ℕ} {N_T N_R d : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R)
    (Useq : ℕ → ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ)
    (Vseq : ℕ → ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ)
    (Θseq : ℕ → Matrix (Fin M) (Fin M) ℂ)
    (hU0 : ∀ k, IsSemiUnitary (Useq 0 k))
    (hV0 : ∀ l, IsSemiUnitary (Vseq 0 l))
    (hstep1 : ∀ t : ℕ, (∀ k, IsSemiUnitary (Useq (t + 1) k)) ∧
      ∀ W : ∀ k : Fin K, Matrix (Fin (N_R k)) (Fin (d k)) ℂ,
        (∀ k, IsSemiUnitary (W k)) →
        ch.precodedIlCost (Useq (t + 1)) (Vseq t) (Θseq t) ≤
          ch.precodedIlCost W (Vseq t) (Θseq t))
    (hstep2 : ∀ t : ℕ, (∀ l, IsSemiUnitary (Vseq (t + 1) l)) ∧
      ∀ W : ∀ l : Fin K, Matrix (Fin (N_T l)) (Fin (d l)) ℂ,
        (∀ l, IsSemiUnitary (W l)) →
        ch.precodedIlCost (Useq (t + 1)) (Vseq (t + 1)) (Θseq t) ≤
          ch.precodedIlCost (Useq (t + 1)) W (Θseq t))
    (hstep3 : ∀ t : ℕ,
      (ch.projectedChannel (Useq (t + 1)) (Vseq (t + 1))).ilCost (Θseq (t + 1)) ≤
        (ch.projectedChannel (Useq (t + 1)) (Vseq (t + 1))).ilCost (Θseq t)) :
    ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto
      (fun t ↦ ch.precodedIlCost (Useq t) (Vseq t) (Θseq t)) Filter.atTop (nhds L) := by
  have hU_all : ∀ t k, IsSemiUnitary (Useq t k) := fun t ↦ by
    cases t with
    | zero => exact hU0
    | succ t => exact (hstep1 t).1
  have hV_all : ∀ t l, IsSemiUnitary (Vseq t l) := fun t ↦ by
    cases t with
    | zero => exact hV0
    | succ t => exact (hstep2 t).1
  let f : ℕ → ℝ := fun t ↦ ch.precodedIlCost (Useq t) (Vseq t) (Θseq t)
  have hmono : ∀ t : ℕ, f (t + 1) ≤ f t := fun t ↦
    jointMinIL_three_step_monotone ch (Useq t) (Useq (t + 1)) (Vseq t) (Vseq (t + 1))
      (Θseq t) (Θseq (t + 1)) (hU_all t) (hV_all t) (hstep1 t) (hstep2 t) (hstep3 t)
  have hant : Antitone f := antitone_nat_of_succ_le hmono
  have hbdd : BddBelow (Set.range f) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact ch.precodedIlCost_nonneg _ _ _⟩
  exact ⟨⨅ t, f t, le_ciInf fun t ↦ ch.precodedIlCost_nonneg _ _ _,
    tendsto_atTop_ciInf hant hbdd⟩

end Papers.arxiv_2503_19547
