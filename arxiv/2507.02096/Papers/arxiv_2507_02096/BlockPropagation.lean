module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.BlockDisordered
public import Papers.arxiv_2507_02096.Transfer
public import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Characterizations via Transfer and Block Propagation Matrices

Formalization of the finite-chain spectral characterizations and block propagation decomposition of
Section 4.1 (`\label{sec:dos}`, equations `\label{eq:transfermat_spectrumcharact}`, and
`\label{eq:symmblockprop}`) of Ammari, Barandun,
Thalhammer, and Uhlmann, *Competing edge and bulk localisation in non-reciprocal disordered
systems* (`arXiv:2507.02096v2`).

## Main declarations

- `ResonatorChain.exists_eigenvector_iff_totalSymmTransferMat`,
  `ResonatorChain.exists_eigenvector_iff_totalSymmPropMat`,
  `ResonatorChain.mem_spectrum_symmGen_iff_totalSymmTransferMat`,
  `ResonatorChain.mem_spectrum_symmGen_iff_totalSymmPropMat`,
  `ResonatorChain.mem_spectrum_genGaugeCapacitance_iff_totalSymmPropMat`:
  exact spectral characterizations of $V J^\gamma$ and $\mathcal{C}^\gamma = V C^\gamma$ in terms
  of the total symmetrised transfer matrix $\tilde{T}_{\mathrm{tot}}(\lambda)$ and the total
  symmetrised propagation matrix
  $\tilde{P}_{\mathrm{tot}}(\lambda)$.
- `blockPropMat`, `blockSymmPropMat`, `det_blockSymmPropMat`, `blockSymmPropMatSL`,
  `det_blockPropMat`, `det_blockPropMat_ne_one`: unsymmetrised and symmetrised block propagation
  matrices $P_{B_d}(\lambda)$ and $\tilde{P}_{B_d}(\lambda) \in \mathrm{SL}(2, \mathbb{R})$,
  together with the determinant formula showing
  $\det P_{B_d}(\lambda) \ne 1$ whenever $\sum_k \gamma_k(B_d)\ell_k(B_d) \ne 0$.
- `totalBlockSymmPropMat`, `totalSymmPropMat_unrollFiniteBlocks`: block factorisation
  $\tilde{P}_{\mathrm{tot}}(\lambda) = \prod_{j=1}^M \tilde{P}_{B_{\chi^{(j)}}}(\lambda)$ along any
  unrolled finite block sequence $\chi \in \mathbb{L}_D(M)$.

## Source correspondence

- `\label{eq:transfermat_spectrumcharact}`,
  `\label{eq:symmblockprop}`: Section 4.1 (`main.tex:439-473`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_02096

namespace ResonatorChain

variable {N : ℕ} (c : ResonatorChain N)

/-- Action of $Q_{N-1}$ on the initial transfer boundary vector
$(1, \sqrt{\zeta(-\gamma_1\ell_1)/\zeta(\gamma_N\ell_N)})^\top$. -/
lemma basisChangeQ_last_mulVec_init (hN : 0 < N) :
    (c.basisChangeQ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩).mulVec
      ![1, Real.sqrt (zeta (-c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩) /
        zeta (c.gamma ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ *
          c.ell ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))] =
    Real.sqrt (zeta (-c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩)) • ![1, 0] := by
  set last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hlast_succ : (last : ℕ) + 1 = N := by dsimp [last]; omega
  have hnext : c.nextIdx last = ⟨0, hN⟩ := by
    ext; simp [nextIdx_val, hlast_succ]
  have hq11 := c.basisChangeQ_entry_one_one last
  rw [funext_iff, Fin.forall_fin_two]
  constructor
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, basisChangeQ_def, hnext,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul, mul_one, zero_mul, add_zero]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hq11, Pi.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero]
    simp only [basisChangeQ_def, hnext, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    have ha_pos : 0 < Real.sqrt (zeta (c.gamma last * c.ell last)) :=
      Real.sqrt_pos.mpr (zeta_pos _)
    rw [Real.sqrt_div (zeta_pos _).le]
    field_simp [ha_pos.ne', (c.spacing_pos last).ne']
    ring

/-- Action of $Q_{N-1}$ on the terminal transfer boundary vector
$(\sqrt{\zeta(\gamma_N\ell_N)/\zeta(-\gamma_1\ell_1)}, 1)^\top$. -/
lemma basisChangeQ_last_mulVec_term (hN : 0 < N) :
    (c.basisChangeQ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩).mulVec
      ![Real.sqrt (zeta (c.gamma ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ *
          c.ell ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) /
        zeta (-c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩)), 1] =
    Real.sqrt (zeta (c.gamma ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ *
      c.ell ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) • ![1, 0] := by
  set last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hlast_succ : (last : ℕ) + 1 = N := by dsimp [last]; omega
  have hnext : c.nextIdx last = ⟨0, hN⟩ := by
    ext; simp [nextIdx_val, hlast_succ]
  have hq11 := c.basisChangeQ_entry_one_one last
  rw [funext_iff, Fin.forall_fin_two]
  constructor
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, basisChangeQ_def, hnext,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_zero, Pi.smul_apply, smul_eq_mul, mul_one]
    have hb_pos : 0 < Real.sqrt (zeta (-c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩)) :=
      Real.sqrt_pos.mpr (zeta_pos _)
    rw [Real.sqrt_div (zeta_pos _).le, mul_div_cancel₀ _ hb_pos.ne']
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hq11, Pi.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero]
    simp only [basisChangeQ_def, hnext, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    have hb_pos : 0 < Real.sqrt (zeta (-(c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩))) :=
      Real.sqrt_pos.mpr (zeta_pos _)
    rw [neg_mul, Real.sqrt_div (zeta_pos _).le]
    field_simp [hb_pos.ne', (c.spacing_pos last).ne']
    ring

/-- Equivalence between the transfer-matrix boundary condition and the propagation-matrix boundary
condition $(1, 0)^\top \mapsto \nu (1, 0)^\top$. -/
theorem exists_totalSymmTransferMat_iff_exists_totalSymmPropMat (hN : 0 < N) (lambda : ℝ) :
    (∃ nu : ℝ, (c.totalSymmTransferMat lambda).mulVec
        ![1, Real.sqrt (zeta (-c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩) /
          zeta (c.gamma ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ *
            c.ell ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))] =
      nu • ![Real.sqrt (zeta (c.gamma ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ *
          c.ell ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) /
        zeta (-c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩)), 1]) ↔
    (∃ nu : ℝ, (c.totalSymmPropMat lambda).mulVec ![1, 0] = nu • ![1, 0]) := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  let Qlast := c.basisChangeQ last
  have hunit : IsUnit Qlast :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ (c.det_basisChangeQ_ne_zero last))
  let b0 := Real.sqrt (zeta (-c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩))
  let aN := Real.sqrt (zeta (c.gamma last * c.ell last))
  have hb0_pos : 0 < b0 := Real.sqrt_pos.mpr (zeta_pos _)
  have haN_pos : 0 < aN := Real.sqrt_pos.mpr (zeta_pos _)
  have hmulQ : c.totalSymmPropMat lambda * Qlast = Qlast * c.totalSymmTransferMat lambda :=
    c.totalSymmPropMat_mul_basisChangeQ_last hN lambda
  constructor
  · rintro ⟨nu, hT⟩
    refine ⟨nu * (aN / b0), ?_⟩
    have h1 := congrArg Qlast.mulVec hT
    rw [Matrix.mulVec_mulVec, ← hmulQ, ← Matrix.mulVec_mulVec,
      c.basisChangeQ_last_mulVec_init hN, Matrix.mulVec_smul, Matrix.mulVec_smul,
      c.basisChangeQ_last_mulVec_term hN] at h1
    have h2 : (c.totalSymmPropMat lambda).mulVec ![1, 0] =
        b0⁻¹ • (b0 • (c.totalSymmPropMat lambda).mulVec ![1, 0]) := by
      rw [smul_smul, inv_mul_cancel₀ hb0_pos.ne', one_smul]
    rw [h2, h1, smul_smul, smul_smul]
    congr 1; field_simp [hb0_pos.ne']; ring
  · rintro ⟨nu, hP⟩
    refine ⟨nu * (b0 / aN), ?_⟩
    refine (Matrix.mulVec_injective_of_isUnit hunit) ?_
    rw [Matrix.mulVec_mulVec, ← hmulQ, ← Matrix.mulVec_mulVec,
      c.basisChangeQ_last_mulVec_init hN, Matrix.mulVec_smul, hP, Matrix.mulVec_smul,
      c.basisChangeQ_last_mulVec_term hN, smul_smul, smul_smul]
    congr 1; field_simp [haN_pos.ne']; dsimp [b0, aN, last]; rw [neg_mul]; ring

private lemma exists_eigenvector_iff_totalSymmTransferMat_of_two_le (hN : 2 ≤ N) (lambda : ℝ) :
    (∃ v : Fin N → ℝ, v ≠ 0 ∧
        (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v = lambda • v) ↔
    (∃ nu : ℝ, (c.totalSymmTransferMat lambda).mulVec
        ![1, Real.sqrt (zeta (-c.gamma ⟨0, by omega⟩ * c.ell ⟨0, by omega⟩) /
          zeta (c.gamma ⟨N - 1, by omega⟩ * c.ell ⟨N - 1, by omega⟩))] =
      nu • ![Real.sqrt (zeta (c.gamma ⟨N - 1, by omega⟩ * c.ell ⟨N - 1, by omega⟩) /
        zeta (-c.gamma ⟨0, by omega⟩ * c.ell ⟨0, by omega⟩)), 1]) := by
  set i0 : Fin N := ⟨0, by omega⟩
  set ilast : Fin N := ⟨N - 1, by omega⟩
  let alpha0 := Real.sqrt (zeta (-c.gamma i0 * c.ell i0) / zeta (c.gamma ilast * c.ell ilast))
  let betaN := Real.sqrt (zeta (c.gamma ilast * c.ell ilast) / zeta (-c.gamma i0 * c.ell i0))
  have hN_not_le1 : ¬(N ≤ 1) := by omega
  have hprev0 : c.prevIdx i0 = ilast := by
    ext; simp [prevIdx_val, i0, ilast]
  have hilast_succ : (ilast : ℕ) + 1 = N := by dsimp [ilast]; omega
  have hnextlast : c.nextIdx ilast = i0 := by
    ext; simp [nextIdx_val, hilast_succ, i0]
  have hrow0_equiv : ∀ (v : Fin N → ℝ),
      ((c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v i0 = (lambda • v) i0) ↔
      ((c.symmTransferMat i0 lambda).mulVec ![v i0, alpha0 * v i0] =
        ![v ⟨1, by omega⟩, v i0]) := by
    intro v
    have hmul0 : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v i0 =
        (c.speed i0 ^ 2 / c.ell i0) *
          (c.gaugeCapacitanceMatrix i0 i0 * v i0 - c.perOffDiag i0 * v ⟨1, by omega⟩) := by
      rw [c.materialMatrix_def]
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      have huniv : (Finset.univ : Finset (Fin N)) =
          insert i0 (insert ⟨1, by omega⟩ (Finset.univ \ {i0, ⟨1, by omega⟩})) := by
        ext j; simp; tauto
      rw [huniv, Finset.sum_insert, Finset.sum_insert]
      · have hrest : ∑ j ∈ Finset.univ \ {i0, ⟨1, by omega⟩},
            c.symmGaugeCapacitanceMatrix i0 j * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or, Fin.ext_iff, i0] at hj
          rw [c.symmGaugeCapacitanceMatrix_apply]
          simp [hN_not_le1, i0, show (0 : ℕ) ≠ (j : ℕ) by omega,
            show (1 : ℕ) ≠ (j : ℕ) by omega]
        have hd0 : c.symmGaugeCapacitanceMatrix i0 i0 = c.gaugeCapacitanceMatrix i0 i0 :=
          c.symmGaugeCapacitanceMatrix_diag i0
        have hs0 : c.symmGaugeCapacitanceMatrix i0 ⟨1, by omega⟩ = -(c.perOffDiag i0) := by
          rw [c.perOffDiag_eq_symmOffDiag i0 (by simp [i0]; omega),
            c.symmGaugeCapacitanceMatrix_apply]
          simp [hN_not_le1, i0]
        rw [hrest, hd0, hs0]; ring
      · simp [Fin.ext_iff, i0]
      · simp [Fin.ext_iff, i0]
    have hdiag0 : c.perDiag i0 =
        zeta (-(c.gamma i0 * c.ell i0)) / c.spacing ilast + c.gaugeCapacitanceMatrix i0 i0 := by
      rw [c.perDiag_def, c.gaugeCapacitanceMatrix_apply]
      simp [hN_not_le1, hprev0, i0]
    have hprod0 : c.perOffDiag (c.prevIdx i0) * alpha0 =
        zeta (-(c.gamma i0 * c.ell i0)) / c.spacing ilast := by
      rw [hprev0, c.perOffDiag_def, hnextlast]
      have ha_pos : 0 < Real.sqrt (zeta (c.gamma ilast * c.ell ilast)) :=
        Real.sqrt_pos.mpr (zeta_pos _)
      dsimp [alpha0]
      rw [neg_mul, Real.sqrt_mul (zeta_pos _).le, Real.sqrt_div (zeta_pos _).le]
      field_simp [ha_pos.ne', (c.spacing_pos ilast).ne']
      exact Real.sq_sqrt (zeta_pos _).le
    rw [hmul0, Pi.smul_apply, smul_eq_mul, funext_iff, Fin.forall_fin_two]
    simp only [symmTransferMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul,
      add_zero, and_true]
    rw [hdiag0, ← hprod0]
    have hs_ne : c.perOffDiag i0 ≠ 0 := c.perOffDiag_ne_zero i0
    have hv_ne : c.speed i0 ≠ 0 := (c.speed_pos i0).ne'
    have hl_ne : c.ell i0 ≠ 0 := (c.ell_pos i0).ne'
    constructor
    · intro h
      field_simp [hs_ne, hv_ne, hl_ne] at h ⊢
      linear_combination h
    · intro h
      field_simp [hs_ne, hv_ne, hl_ne] at h ⊢
      linear_combination h
  have hrowlast_equiv : ∀ (v : Fin N → ℝ),
      ((c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v ilast = (lambda • v) ilast) ↔
      ((c.symmTransferMat ilast lambda).mulVec ![v ilast, v ⟨N - 2, by omega⟩] =
        ![betaN * v ilast, v ilast]) := by
    intro v
    have hprevlast : c.prevIdx ilast = ⟨N - 2, by omega⟩ := by
      ext; simp [prevIdx_val, ilast, show N - 1 ≠ 0 by omega]; omega
    have hmullast : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v ilast =
        (c.speed ilast ^ 2 / c.ell ilast) *
          (-(c.perOffDiag ⟨N - 2, by omega⟩) * v ⟨N - 2, by omega⟩ +
            c.gaugeCapacitanceMatrix ilast ilast * v ilast) := by
      rw [c.materialMatrix_def]
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      have huniv : (Finset.univ : Finset (Fin N)) =
          insert ⟨N - 2, by omega⟩ (insert ilast (Finset.univ \ {⟨N - 2, by omega⟩, ilast})) := by
        ext j; simp; tauto
      rw [huniv, Finset.sum_insert, Finset.sum_insert]
      · have hrest : ∑ j ∈ Finset.univ \ {⟨N - 2, by omega⟩, ilast},
            c.symmGaugeCapacitanceMatrix ilast j * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or, Fin.ext_iff, ilast] at hj
          rw [c.symmGaugeCapacitanceMatrix_apply]
          simp [hN_not_le1, ilast, show N - 1 ≠ (j : ℕ) by omega,
            show N - 1 + 1 ≠ (j : ℕ) by omega, show (j : ℕ) + 1 ≠ N - 1 by omega]
        have hsublast : c.symmGaugeCapacitanceMatrix ilast ⟨N - 2, by omega⟩ =
            -(c.perOffDiag ⟨N - 2, by omega⟩) := by
          rw [c.perOffDiag_eq_symmOffDiag ⟨N - 2, by omega⟩ (by dsimp; omega),
            c.symmGaugeCapacitanceMatrix_apply]
          simp [hN_not_le1, ilast, show N - 1 ≠ N - 2 by omega,
            show N - 1 + 1 ≠ N - 2 by omega, show N - 2 + 1 = N - 1 by omega]
        have hdlast : c.symmGaugeCapacitanceMatrix ilast ilast =
            c.gaugeCapacitanceMatrix ilast ilast :=
          c.symmGaugeCapacitanceMatrix_diag ilast
        rw [hrest, hsublast, hdlast]; ring
      · simp [Fin.ext_iff, ilast]
      · simp [Fin.ext_iff, ilast]; omega
    have hdiaglast : c.perDiag ilast =
        c.gaugeCapacitanceMatrix ilast ilast +
          zeta (c.gamma ilast * c.ell ilast) / c.spacing ilast := by
      rw [c.perDiag_def, c.gaugeCapacitanceMatrix_apply]
      simp [hN_not_le1, hprevlast, ilast, show N - 1 ≠ 0 by omega,
        show N - 1 - 1 = N - 2 by omega]
    have hprodlast : c.perOffDiag ilast * betaN =
        zeta (c.gamma ilast * c.ell ilast) / c.spacing ilast := by
      rw [c.perOffDiag_def, hnextlast]
      have hb_pos : 0 < Real.sqrt (zeta (-(c.gamma i0 * c.ell i0))) :=
        Real.sqrt_pos.mpr (zeta_pos _)
      dsimp [betaN]
      rw [neg_mul, Real.sqrt_mul (zeta_pos _).le, Real.sqrt_div (zeta_pos _).le]
      field_simp [hb_pos.ne', (c.spacing_pos ilast).ne']
      exact Real.sq_sqrt (zeta_pos _).le
    rw [hmullast, Pi.smul_apply, smul_eq_mul, funext_iff, Fin.forall_fin_two]
    simp only [symmTransferMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul,
      add_zero, and_true, hprevlast]
    rw [hdiaglast, ← hprodlast]
    have hs_ne : c.perOffDiag ilast ≠ 0 := c.perOffDiag_ne_zero ilast
    have hv_ne : c.speed ilast ≠ 0 := (c.speed_pos ilast).ne'
    have hl_ne : c.ell ilast ≠ 0 := (c.ell_pos ilast).ne'
    constructor
    · intro h
      field_simp [hs_ne, hv_ne, hl_ne] at h ⊢
      linear_combination h
    · intro h
      field_simp [hs_ne, hv_ne, hl_ne] at h ⊢
      linear_combination h
  have hrow_int_rev : ∀ (v : Fin N → ℝ) (idx : Fin N),
      0 < (idx : ℕ) → (idx : ℕ) + 1 < N →
      (c.symmTransferMat idx lambda).mulVec ![v idx, v (c.prevIdx idx)] =
        ![v (c.nextIdx idx), v idx] →
      (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v idx = (lambda • v) idx := by
    intro v idx h0 hlt hvec
    have hprev_eq : c.prevIdx idx = ⟨(idx : ℕ) - 1, by omega⟩ := by
      ext; simp [prevIdx_val, Nat.ne_of_gt h0]
    have hnext_eq : c.nextIdx idx = ⟨(idx : ℕ) + 1, hlt⟩ := by
      ext; simp [nextIdx_val, Nat.ne_of_lt hlt]
    have hmul_int : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v idx =
        (c.speed idx ^ 2 / c.ell idx) *
          (-(c.perOffDiag (c.prevIdx idx)) * v (c.prevIdx idx) + c.perDiag idx * v idx -
            c.perOffDiag idx * v (c.nextIdx idx)) := by
      rw [c.materialMatrix_def]
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      have huniv : (Finset.univ : Finset (Fin N)) =
          insert (c.prevIdx idx) (insert idx (insert (c.nextIdx idx)
            (Finset.univ \ {c.prevIdx idx, idx, c.nextIdx idx}))) := by
        ext j; simp; tauto
      rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
      · have hrest : ∑ j ∈ Finset.univ \ {c.prevIdx idx, idx, c.nextIdx idx},
            c.symmGaugeCapacitanceMatrix idx j * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hj
          have h1 : (j : ℕ) ≠ (idx : ℕ) - 1 :=
            fun h ↦ hj.1 (Fin.ext (by rw [hprev_eq]; exact h))
          have h2 : (j : ℕ) ≠ (idx : ℕ) := fun h ↦ hj.2.1 (Fin.ext h)
          have h3 : (j : ℕ) ≠ (idx : ℕ) + 1 :=
            fun h ↦ hj.2.2 (Fin.ext (by rw [hnext_eq]; exact h))
          rw [c.symmGaugeCapacitanceMatrix_apply]
          simp [hN_not_le1, show (idx : ℕ) ≠ (j : ℕ) by omega,
            show (idx : ℕ) + 1 ≠ (j : ℕ) by omega, show (j : ℕ) + 1 ≠ (idx : ℕ) by omega]
        have hprev_entry : c.symmGaugeCapacitanceMatrix idx (c.prevIdx idx) =
            -(c.perOffDiag (c.prevIdx idx)) := by
          rw [c.perOffDiag_eq_symmOffDiag (c.prevIdx idx) (by rw [hprev_eq]; dsimp; omega)]
          have hsub : ((c.prevIdx idx : Fin N) : ℕ) + 1 = (idx : ℕ) := by
            rw [hprev_eq]; dsimp; omega
          rw [c.symmGaugeCapacitanceMatrix_apply]
          simp [hN_not_le1, show (idx : ℕ) ≠ (c.prevIdx idx : ℕ) by omega,
            show (idx : ℕ) + 1 ≠ (c.prevIdx idx : ℕ) by omega, hsub]
        have hdiag_entry : c.symmGaugeCapacitanceMatrix idx idx = c.perDiag idx :=
          (c.perDiag_eq_symmGaugeCapacitance_diag idx h0 hlt).symm
        have hnext_entry : c.symmGaugeCapacitanceMatrix idx (c.nextIdx idx) =
            -(c.perOffDiag idx) := by
          rw [c.perOffDiag_eq_symmOffDiag idx hlt]
          have hsup : (idx : ℕ) + 1 = ((c.nextIdx idx : Fin N) : ℕ) := by rw [hnext_eq]
          rw [c.symmGaugeCapacitanceMatrix_apply]
          simp [hN_not_le1, show (idx : ℕ) ≠ (c.nextIdx idx : ℕ) by omega, hsup]
        rw [hrest, hprev_entry, hdiag_entry, hnext_entry]; ring
      · simp [Fin.ext_iff, hnext_eq]
      · simp [Fin.ext_iff, hprev_eq, hnext_eq]
      · simp [Fin.ext_iff, hprev_eq, hnext_eq]; omega
    have h0_row := congrFun hvec 0
    simp only [symmTransferMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0_row
    rw [hmul_int, Pi.smul_apply, smul_eq_mul]
    have hs_ne : c.perOffDiag idx ≠ 0 := c.perOffDiag_ne_zero idx
    have hv_ne : c.speed idx ≠ 0 := (c.speed_pos idx).ne'
    have hl_ne : c.ell idx ≠ 0 := (c.ell_pos idx).ne'
    field_simp [hs_ne, hv_ne, hl_ne] at h0_row ⊢
    linear_combination h0_row
  constructor
  · rintro ⟨v, hv_ne, heig⟩
    let v_ext : ℕ → ℝ := fun k ↦
      if k = 0 then alpha0 * v i0
      else if hk : k - 1 < N then v ⟨k - 1, hk⟩
      else betaN * v ilast
    have hstep : ∀ k : ℕ, k ≤ N →
        ![v_ext (k + 1), v_ext k] =
          (c.symmTransferPrefix lambda k).mulVec ![v i0, alpha0 * v i0] := by
      intro k hk
      induction k with
      | zero =>
        simp [v_ext, i0, show 0 < N by omega]
      | succ k ih =>
        have hkN : k < N := Nat.lt_of_succ_le hk
        rw [c.symmTransferPrefix_succ]
        simp only [hkN, ↓reduceDIte]
        rw [← Matrix.mulVec_mulVec, ← ih hkN.le]
        by_cases hk0 : k = 0
        · subst hk0
          have heq0 : (⟨0, hkN⟩ : Fin N) = i0 := rfl
          have hv1 : v_ext 1 = v i0 := by simp [v_ext, i0, hkN]
          have hv0 : v_ext 0 = alpha0 * v i0 := by simp [v_ext]
          have hv2 : v_ext 2 = v ⟨1, by omega⟩ := by simp [v_ext, show 1 < N by omega]
          rw [heq0, hv1, hv0, hv2]
          exact ((hrow0_equiv v).mp (congrFun heig i0)).symm
        · by_cases hklast : k = N - 1
          · subst hklast
            have heql : (⟨N - 1, hkN⟩ : Fin N) = ilast := rfl
            have hvl : v_ext (N - 1 + 1) = v ilast := by
              simp only [v_ext, show N - 1 + 1 ≠ 0 by omega, ↓reduceIte,
                Nat.add_sub_cancel, hkN, ↓reduceDIte, ilast]
            have hvp : v_ext (N - 1) = v ⟨N - 2, by omega⟩ := by
              have hlt' : N - 1 - 1 < N := by omega
              simp only [v_ext, show N - 1 ≠ 0 by omega, ↓reduceIte, hlt', ↓reduceDIte]
              exact congrArg v (Fin.ext (by dsimp; omega))
            have hvn : v_ext (N - 1 + 1 + 1) = betaN * v ilast := by
              have hN1 : N - 1 + 1 = N := by omega
              rw [hN1]
              simp [v_ext]
            rw [heql, hvl, hvp, hvn]
            exact ((hrowlast_equiv v).mp (congrFun heig ilast)).symm
          · have hvk : v_ext (k + 1) = v ⟨k, hkN⟩ := by simp [v_ext, hkN]
            have hvkm : v_ext k = v (c.prevIdx ⟨k, hkN⟩) := by
              have hprevk : c.prevIdx ⟨k, hkN⟩ = ⟨k - 1, by omega⟩ := by
                ext; simp [prevIdx_val, hk0]
              simp [v_ext, hk0, hprevk, show k - 1 < N by omega]
            have hvkp : v_ext (k + 1 + 1) = v (c.nextIdx ⟨k, hkN⟩) := by
              have hnextk : c.nextIdx ⟨k, hkN⟩ = ⟨k + 1, by omega⟩ := by
                ext; simp [nextIdx_val, show k + 1 ≠ N by omega]
              simp [v_ext, hnextk, show k + 1 < N by omega]
            rw [hvk, hvkm, hvkp]
            exact (c.symmTransferMat_mulVec_eigenvector lambda v heig ⟨k, hkN⟩
              (Nat.pos_of_ne_zero hk0) (by dsimp; omega)).symm
    have hv0_ne : v i0 ≠ 0 := by
      intro hv0
      apply hv_ne
      ext idx
      have hs := hstep (idx : ℕ) idx.2.le
      have hv_idx : v_ext ((idx : ℕ) + 1) = v idx := by simp [v_ext, idx.2]
      have hinit0 : (![v i0, alpha0 * v i0] : Fin 2 → ℝ) = 0 := by
        rw [funext_iff, Fin.forall_fin_two]; simp [hv0]
      rw [hv_idx, hinit0, Matrix.mulVec_zero] at hs
      simpa using congrFun hs 0
    refine ⟨v ilast / v i0, ?_⟩
    have hN_res := hstep N le_rfl
    have hvN1 : v_ext (N + 1) = betaN * v ilast := by
      simp [v_ext]
    have hvN : v_ext N = v ilast := by
      simp [v_ext, show N ≠ 0 by omega, show N - 1 < N by omega, ilast]
    rw [hvN1, hvN] at hN_res
    have hinit_scale : ![v i0, alpha0 * v i0] = v i0 • ![1, alpha0] := by
      rw [funext_iff, Fin.forall_fin_two]; simp [mul_comm]
    rw [hinit_scale, Matrix.mulVec_smul] at hN_res
    have hdiv := congrArg ((v i0)⁻¹ • ·) hN_res
    rw [smul_smul, inv_mul_cancel₀ hv0_ne, one_smul] at hdiv
    rw [c.totalSymmTransferMat_def]
    change (c.symmTransferPrefix lambda N).mulVec ![1, alpha0] = (v ilast / v i0) • ![betaN, 1]
    rw [← hdiv, funext_iff, Fin.forall_fin_two]
    constructor <;> simp [div_eq_mul_inv] <;> ring
  · rintro ⟨nu, hT⟩
    let initVec : Fin 2 → ℝ := ![1, alpha0]
    let state : ℕ → Fin 2 → ℝ := fun k ↦ (c.symmTransferPrefix lambda k).mulVec initVec
    let v : Fin N → ℝ := fun idx ↦ state ((idx : ℕ) + 1) 1
    have hstate_shift : ∀ k : ℕ, k < N → state (k + 1) 1 = state k 0 := by
      intro k hk
      dsimp [state]
      rw [c.symmTransferPrefix_succ]
      simp only [hk, ↓reduceDIte, ← Matrix.mulVec_mulVec]
      simp [symmTransferMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hstate_pair : ∀ k : ℕ, (hk : k < N) → ![v ⟨k, hk⟩, state k 1] = state k := by
      intro k hk
      rw [funext_iff, Fin.forall_fin_two]
      exact ⟨hstate_shift k hk, rfl⟩
    have hv0_eq : v i0 = 1 := by
      change state 1 1 = 1
      rw [hstate_shift 0 (by omega)]
      simp [state, initVec]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have : v i0 = 0 := congrFun hv0 i0
      linarith
    refine ⟨v, hv_ne, ?_⟩
    ext idx
    by_cases hidx0 : (idx : ℕ) = 0
    · have hidx_eq : idx = i0 := Fin.ext hidx0
      rw [hidx_eq, hrow0_equiv v]
      have hs0 : ![v i0, alpha0 * v i0] = state 0 := by
        rw [funext_iff, Fin.forall_fin_two]; simp [hv0_eq, state, initVec]
      have hs1 : ![v ⟨1, by omega⟩, v i0] = state 1 := by
        have hp := hstate_pair 1 (by omega)
        rw [hstate_shift 0 (by omega)] at hp
        simpa [state, initVec, hv0_eq] using hp
      rw [hs0, hs1]
      dsimp [state]
      rw [c.symmTransferPrefix_succ]
      have h0N : 0 < N := by omega
      simp [h0N, i0]
    · by_cases hidxlast : (idx : ℕ) = N - 1
      · have hidx_eq : idx = ilast := Fin.ext hidxlast
        rw [hidx_eq, hrowlast_equiv v]
        have hs_prev : ![v ilast, v ⟨N - 2, by omega⟩] = state (N - 1) := by
          have hp := hstate_pair (N - 1) (by omega)
          have hsub : v ⟨N - 2, by omega⟩ = state (N - 1) 1 := by
            simp [v, show N - 2 + 1 = N - 1 by omega]
          simpa [ilast, hsub] using hp
        have hs_end : ![betaN * v ilast, v ilast] = state N := by
          have hTN : state N = nu • ![betaN, 1] := by
            rw [c.totalSymmTransferMat_def] at hT
            exact hT
          have hvl : v ilast = nu := by
            have := congrFun hTN 1
            simpa [v, ilast, show N - 1 + 1 = N by omega] using this
          rw [hTN, hvl, funext_iff, Fin.forall_fin_two]
          simp [mul_comm]
        rw [hs_prev, hs_end]
        have hstepN := c.symmTransferPrefix_succ lambda (N - 1)
        have hlastN : N - 1 < N := by omega
        rw [show N - 1 + 1 = N by omega] at hstepN
        dsimp [state]
        rw [hstepN]
        simp [hlastN, ilast]
      · have hidx_lt : (idx : ℕ) + 1 < N := by omega
        refine hrow_int_rev v idx (Nat.pos_of_ne_zero hidx0) hidx_lt ?_
        have hprev_eq : v (c.prevIdx idx) = state (idx : ℕ) 1 := by
          have hp : ((c.prevIdx idx : Fin N) : ℕ) + 1 = (idx : ℕ) := by
            simp [prevIdx_val, hidx0]; omega
          simp [v, hp]
        have hnext_eq : v (c.nextIdx idx) = state ((idx : ℕ) + 1) 0 := by
          have hn : ((c.nextIdx idx : Fin N) : ℕ) = (idx : ℕ) + 1 := by
            simp [nextIdx_val, show (idx : ℕ) + 1 ≠ N by omega]
          have hsh := hstate_shift ((idx : ℕ) + 1) hidx_lt
          simp [v, hn, hsh]
        have hs_cur : ![v idx, v (c.prevIdx idx)] = state (idx : ℕ) := by
          rw [hprev_eq]; exact hstate_pair (idx : ℕ) idx.2
        have hs_nxt : ![v (c.nextIdx idx), v idx] = state ((idx : ℕ) + 1) := by
          rw [hnext_eq, funext_iff, Fin.forall_fin_two]
          exact ⟨rfl, rfl⟩
        rw [hs_cur, hs_nxt]
        dsimp [state]
        rw [c.symmTransferPrefix_succ]
        simp [idx.2]

/-- Eigenvalue characterization via the total symmetrised propagation matrix: for $N \ge 1$,
$\lambda \in \mathbb{R}$ is an eigenvalue of $V J^\gamma$ if and only if
$\tilde{P}_{\mathrm{tot}}(\lambda)(1, 0)^\top = \nu (1, 0)^\top$ for some $\nu \in \mathbb{R}$. -/
theorem exists_eigenvector_iff_totalSymmPropMat (hN : 0 < N) (lambda : ℝ) :
    (∃ v : Fin N → ℝ, v ≠ 0 ∧
        (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v = lambda • v) ↔
    (∃ nu : ℝ, (c.totalSymmPropMat lambda).mulVec ![1, 0] = nu • ![1, 0]) := by
  by_cases hN2 : 2 ≤ N
  · exact (c.exists_eigenvector_iff_totalSymmTransferMat_of_two_le hN2 lambda).trans
      (c.exists_totalSymmTransferMat_iff_exists_totalSymmPropMat hN lambda)
  · have hN1 : N = 1 := by omega
    subst hN1
    let i0 : Fin 1 := ⟨0, zero_lt_one⟩
    have hJ0 : c.symmGaugeCapacitanceMatrix = 0 := by
      ext i j; rw [c.symmGaugeCapacitanceMatrix_apply]; simp
    have hP1 : c.totalSymmPropMat lambda = c.symmPropMatAt i0 lambda := by
      rw [c.totalSymmPropMat_def, c.symmPropPrefix_succ]
      simp [i0]
    have hlhs : (∃ v : Fin 1 → ℝ, v ≠ 0 ∧
        (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v = lambda • v) ↔ lambda = 0 := by
      rw [hJ0, Matrix.mul_zero]
      constructor
      · rintro ⟨v, hv_ne, heq⟩
        have hv0 : v i0 ≠ 0 := fun h0 ↦ hv_ne (by ext j; fin_cases j; exact h0)
        have hrow := congrFun heq i0
        simp only [Matrix.zero_mulVec, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hrow
        exact (mul_eq_zero.mp hrow.symm).resolve_right hv0
      · rintro rfl
        refine ⟨fun _ ↦ 1, ?_, by simp⟩
        intro h0
        have := congrFun h0 i0
        norm_num at this
    have hrhs : (∃ nu : ℝ, (c.totalSymmPropMat lambda).mulVec ![1, 0] = nu • ![1, 0]) ↔
        lambda = 0 := by
      rw [hP1]
      constructor
      · rintro ⟨nu, hP⟩
        have h1 := congrFun hP 1
        simp only [symmPropMatAt_def, symmPropMat_def, propMat_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, mul_zero, add_zero,
          Pi.smul_apply] at h1
        have hexp_ne : Real.exp ((1 / 2 : ℝ) * c.gamma i0 * c.ell i0) ≠ 0 := Real.exp_ne_zero _
        have hcoeff_ne : -(c.ell i0 / (zeta (c.gamma i0 * c.ell i0) * c.speed i0 ^ 2)) ≠ 0 :=
          neg_ne_zero.mpr (div_ne_zero (c.ell_pos i0).ne'
            (mul_ne_zero (zeta_ne_zero _) (pow_ne_zero 2 (c.speed_pos i0).ne')))
        have hmul0 :
            (Real.exp ((1 / 2 : ℝ) * c.gamma i0 * c.ell i0) *
              -(c.ell i0 / (zeta (c.gamma i0 * c.ell i0) * c.speed i0 ^ 2))) * lambda = 0 := by
          linarith
        exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hexp_ne hcoeff_ne)
      · rintro rfl
        refine ⟨(c.symmPropMatAt i0 0) 0 0, ?_⟩
        rw [funext_iff, Fin.forall_fin_two]
        constructor
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [symmPropMatAt_def, symmPropMat_def, propMat_def, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
    exact hlhs.trans hrhs.symm

/-- Eigenvalue characterization via the total symmetrised transfer matrix for all $N \ge 1$. -/
theorem exists_eigenvector_iff_totalSymmTransferMat (hN : 0 < N) (lambda : ℝ) :
    (∃ v : Fin N → ℝ, v ≠ 0 ∧
        (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v = lambda • v) ↔
    (∃ nu : ℝ, (c.totalSymmTransferMat lambda).mulVec
        ![1, Real.sqrt (zeta (-c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩) /
          zeta (c.gamma ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ *
            c.ell ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))] =
      nu • ![Real.sqrt (zeta (c.gamma ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ *
          c.ell ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) /
        zeta (-c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩)), 1]) :=
  (c.exists_eigenvector_iff_totalSymmPropMat hN lambda).trans
    (c.exists_totalSymmTransferMat_iff_exists_totalSymmPropMat hN lambda).symm

/-- Spectral characterization of $V J^\gamma$ via the total symmetrised transfer matrix
$\tilde{T}_{\mathrm{tot}}(\lambda)$. -/
theorem mem_spectrum_symmGen_iff_totalSymmTransferMat (hN : 0 < N) (lambda : ℝ) :
    lambda ∈ spectrum ℝ (c.materialMatrix * c.symmGaugeCapacitanceMatrix) ↔
    (∃ nu : ℝ, (c.totalSymmTransferMat lambda).mulVec
        ![1, Real.sqrt (zeta (-c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩) /
          zeta (c.gamma ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ *
            c.ell ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))] =
      nu • ![Real.sqrt (zeta (c.gamma ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ *
          c.ell ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) /
        zeta (-c.gamma ⟨0, hN⟩ * c.ell ⟨0, hN⟩)), 1]) :=
  Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.trans
    (c.exists_eigenvector_iff_totalSymmTransferMat hN lambda)

/-- Spectral characterization of $V J^\gamma$ via the total symmetrised propagation matrix
$\tilde{P}_{\mathrm{tot}}(\lambda)$. -/
theorem mem_spectrum_symmGen_iff_totalSymmPropMat (hN : 0 < N) (lambda : ℝ) :
    lambda ∈ spectrum ℝ (c.materialMatrix * c.symmGaugeCapacitanceMatrix) ↔
    (∃ nu : ℝ, (c.totalSymmPropMat lambda).mulVec ![1, 0] = nu • ![1, 0]) :=
  Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.trans
    (c.exists_eigenvector_iff_totalSymmPropMat hN lambda)

/-- Spectral equivalence $\sigma(V J^\gamma) = \sigma(\mathcal{C}^\gamma)$. -/
theorem mem_spectrum_genGaugeCapacitance_iff_symmGen (lambda : ℝ) :
    lambda ∈ spectrum ℝ c.genGaugeCapacitanceMatrix ↔
      lambda ∈ spectrum ℝ (c.materialMatrix * c.symmGaugeCapacitanceMatrix) := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  have hunit : IsUnit c.transformMatrix :=
    (Matrix.isUnit_iff_isUnit_det _).mpr c.isUnit_det_transformMatrix
  constructor
  · rintro ⟨u, hu_ne, heig⟩
    let v := c.transformMatrix⁻¹.mulVec u
    have hRv : c.transformMatrix.mulVec v = u := by
      simp [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ c.isUnit_det_transformMatrix]
    have hv_ne : v ≠ 0 := fun hv0 ↦ hu_ne (by rw [← hRv, hv0, Matrix.mulVec_zero])
    refine ⟨v, hv_ne, (c.eigenvector_symm_iff lambda v).mpr ?_⟩
    rwa [hRv]
  · rintro ⟨v, hv_ne, heig⟩
    refine ⟨c.transformMatrix.mulVec v, ?_, (c.eigenvector_symm_iff lambda v).mp heig⟩
    intro hRv0
    exact hv_ne (Matrix.mulVec_injective_of_isUnit hunit (by rw [hRv0, Matrix.mulVec_zero]))

/-- Spectral characterization of $\mathcal{C}^\gamma = V C^\gamma$ via the total symmetrised
propagation matrix $\tilde{P}_{\mathrm{tot}}(\lambda)$. -/
theorem mem_spectrum_genGaugeCapacitance_iff_totalSymmPropMat (hN : 0 < N) (lambda : ℝ) :
    lambda ∈ spectrum ℝ c.genGaugeCapacitanceMatrix ↔
      (∃ nu : ℝ, (c.totalSymmPropMat lambda).mulVec ![1, 0] = nu • ![1, 0]) :=
  (c.mem_spectrum_genGaugeCapacitance_iff_symmGen lambda).trans
    (c.mem_spectrum_symmGen_iff_totalSymmPropMat hN lambda)

end ResonatorChain

/-! ### Block Propagation Matrices and Finite Block Factorisation -/

/-- Unsymmetrised block propagation matrix $P_{B_d}(\lambda) = \prod_{k=1}^{\mathrm{len}(B_d)}
P_{v_k(B_d), \ell_k(B_d), s_k(B_d), \gamma_k(B_d)}(\lambda)$. -/
def blockPropMat (B : ResonatorBlock) (lambda : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  B.chain.totalPropMat lambda

lemma blockPropMat_def (B : ResonatorBlock) (lambda : ℝ) :
    blockPropMat B lambda = B.chain.totalPropMat lambda := by rfl

/-- Determinant $\det P_{B_d}(\lambda) = e^{-\sum_{k=1}^{\mathrm{len}(B_d)}
\gamma_k(B_d)\ell_k(B_d)}$ of the unsymmetrised block propagation matrix. -/
theorem det_blockPropMat (B : ResonatorBlock) (lambda : ℝ) :
    (blockPropMat B lambda).det =
      Real.exp (-∑ k : Fin B.len, B.chain.gamma k * B.chain.ell k) :=
  B.chain.det_totalPropMat lambda

/-- Whenever a block has nonzero net nonreciprocal phase
$\sum_{k=1}^{\mathrm{len}(B_d)} \gamma_k(B_d)\ell_k(B_d) \ne 0$, the unsymmetrised product
`blockPropMat` satisfies $\det P_{B_d}(\lambda) \ne 1$, so $P_{B_d}(\lambda) \notin
\mathrm{SL}(2, \mathbb{R})$. -/
theorem det_blockPropMat_ne_one (B : ResonatorBlock) (lambda : ℝ)
    (hphase : ∑ k : Fin B.len, B.chain.gamma k * B.chain.ell k ≠ 0) :
    (blockPropMat B lambda).det ≠ 1 := by
  rw [det_blockPropMat]
  intro h1
  rcases lt_trichotomy (-∑ k : Fin B.len, B.chain.gamma k * B.chain.ell k) 0 with hlt | heq | hgt
  · linarith [Real.exp_lt_one_iff.mpr hlt]
  · exact hphase (neg_eq_zero.mp heq)
  · linarith [Real.one_lt_exp_iff.mpr hgt]

/-- Symmetrised block propagation matrix $\tilde{P}_{B_d}(\lambda) = \prod_{k=1}^{\mathrm{len}(B_d)}
\tilde{P}_{v_k(B_d), \ell_k(B_d), s_k(B_d), \gamma_k(B_d)}(\lambda)$. -/
def blockSymmPropMat (B : ResonatorBlock) (lambda : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  B.chain.totalSymmPropMat lambda

lemma blockSymmPropMat_def (B : ResonatorBlock) (lambda : ℝ) :
    blockSymmPropMat B lambda = B.chain.totalSymmPropMat lambda := by rfl

/-- Unimodularity $\det \tilde{P}_{B_d}(\lambda) = 1$. -/
theorem det_blockSymmPropMat (B : ResonatorBlock) (lambda : ℝ) :
    (blockSymmPropMat B lambda).det = 1 :=
  B.chain.det_totalSymmPropMat lambda

/-- Bundled element $\tilde{P}_{B_d}(\lambda) \in \mathrm{SL}(2, \mathbb{R})$. -/
def blockSymmPropMatSL (B : ResonatorBlock) (lambda : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨blockSymmPropMat B lambda, det_blockSymmPropMat B lambda⟩

@[simp] lemma coe_blockSymmPropMatSL (B : ResonatorBlock) (lambda : ℝ) :
    (blockSymmPropMatSL B lambda : Matrix (Fin 2) (Fin 2) ℝ) = blockSymmPropMat B lambda := by rfl

/-- Prefix product of symmetrised block propagation matrices over the first `m` blocks of
`chi : FiniteBlockSeq D M`. -/
def blockSymmPropPrefix {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (lambda : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | m + 1 =>
      if hm : m < M then
        blockSymmPropMat (blocks (chi ⟨m, hm⟩)) lambda *
          blockSymmPropPrefix blocks chi lambda m
      else blockSymmPropPrefix blocks chi lambda m

@[simp] lemma blockSymmPropPrefix_zero {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (lambda : ℝ) :
    blockSymmPropPrefix blocks chi lambda 0 = 1 := by rfl

lemma blockSymmPropPrefix_succ {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (lambda : ℝ) (m : ℕ) :
    blockSymmPropPrefix blocks chi lambda (m + 1) =
      if hm : m < M then
        blockSymmPropMat (blocks (chi ⟨m, hm⟩)) lambda *
          blockSymmPropPrefix blocks chi lambda m
      else blockSymmPropPrefix blocks chi lambda m := by rfl

/-- Total block propagation product $\prod_{j=1}^M \tilde{P}_{B_{\chi^{(j)}}}(\lambda)$. -/
def totalBlockSymmPropMat {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (lambda : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  blockSymmPropPrefix blocks chi lambda M

lemma totalBlockSymmPropMat_def {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (lambda : ℝ) :
    totalBlockSymmPropMat blocks chi lambda = blockSymmPropPrefix blocks chi lambda M := by rfl

/-- Exact factorisation $\tilde{P}_{\mathrm{tot}}(\lambda) = \prod_{j=1}^M
\tilde{P}_{B_{\chi^{(j)}}}(\lambda)$ along any unrolled finite block sequence
$\chi \in \mathbb{L}_D(M)$. -/
theorem totalSymmPropMat_unrollFiniteBlocks {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (lambda : ℝ) :
    (unrollFiniteBlocks blocks chi).totalSymmPropMat lambda =
      totalBlockSymmPropMat blocks chi lambda := by
  let off : ℕ → ℕ := fun m ↦
    ∑ j ∈ Finset.filter (fun j : Fin M ↦ (j : ℕ) < m) Finset.univ, (blocks (chi j)).len
  have hoff_eq : ∀ (m : ℕ) (hm : m < M), off m = blockOffset blocks chi ⟨m, hm⟩ := by
    intro m hm
    rw [blockOffset_def]
    rfl
  have hprefix : ∀ m : ℕ, m ≤ M →
      (unrollFiniteBlocks blocks chi).symmPropPrefix lambda (off m) =
        blockSymmPropPrefix blocks chi lambda m := by
    intro m hm
    induction m with
    | zero =>
      have h0 : off 0 = 0 := by simp [off]
      simp [h0]
    | succ m ih =>
      have hmM : m < M := Nat.lt_of_succ_le hm
      let jm : Fin M := ⟨m, hmM⟩
      have hoff_m : off m = blockOffset blocks chi jm := hoff_eq m hmM
      have hoff_succ : off (m + 1) = blockOffset blocks chi jm + (blocks (chi jm)).len := by
        have hsplit : Finset.filter (fun j : Fin M ↦ (j : ℕ) < m + 1) Finset.univ =
            insert jm (Finset.filter (fun j : Fin M ↦ (j : ℕ) < m) Finset.univ) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, jm]
          omega
        have hnot : jm ∉ Finset.filter (fun j : Fin M ↦ (j : ℕ) < m) Finset.univ := by simp [jm]
        dsimp [off]
        rw [hsplit, Finset.sum_insert hnot, add_comm]
        change off m + (blocks (chi jm)).len = _
        rw [hoff_m]
      have hinner : ∀ r : ℕ, r ≤ (blocks (chi jm)).len →
          (unrollFiniteBlocks blocks chi).symmPropPrefix lambda (blockOffset blocks chi jm + r) =
            (blocks (chi jm)).chain.symmPropPrefix lambda r *
              blockSymmPropPrefix blocks chi lambda m := by
        intro r hr
        induction r with
        | zero =>
          simpa [hoff_m] using ih hmM.le
        | succ r ihr =>
          have hr_lt : r < (blocks (chi jm)).len := Nat.lt_of_succ_le hr
          have hidx_lt : blockOffset blocks chi jm + r < totalResonators blocks chi :=
            lt_of_lt_of_le (Nat.add_lt_add_left hr_lt _)
              (blockOffset_add_len_le_totalResonators blocks chi jm)
          let idx : Fin (totalResonators blocks chi) := ⟨blockOffset blocks chi jm + r, hidx_lt⟩
          have hloc : locateBlockResonator blocks chi idx = ⟨jm, ⟨r, hr_lt⟩⟩ :=
            locateBlockResonator_offset_add blocks chi jm ⟨r, hr_lt⟩
          have hmat : (unrollFiniteBlocks blocks chi).symmPropMatAt idx lambda =
              (blocks (chi jm)).chain.symmPropMatAt ⟨r, hr_lt⟩ lambda := by
            simp only [ResonatorChain.symmPropMatAt_def, unrollFiniteBlocks_speed,
              unrollFiniteBlocks_ell, unrollFiniteBlocks_spacing, unrollFiniteBlocks_gamma]
            rw [hloc]
          rw [Nat.add_succ, (unrollFiniteBlocks blocks chi).symmPropPrefix_succ,
            (blocks (chi jm)).chain.symmPropPrefix_succ]
          simp only [hidx_lt, hr_lt, ↓reduceDIte]
          change (unrollFiniteBlocks blocks chi).symmPropMatAt idx lambda *
              (unrollFiniteBlocks blocks chi).symmPropPrefix lambda
                (blockOffset blocks chi jm + r) = _
          rw [hmat, ihr hr_lt.le, Matrix.mul_assoc]
      rw [hoff_succ, hinner (blocks (chi jm)).len le_rfl, blockSymmPropPrefix_succ]
      simp only [hmM, ↓reduceDIte, blockSymmPropMat_def, ResonatorChain.totalSymmPropMat_def, jm]
  have hoff_M : off M = totalResonators blocks chi := by
    simp [off, totalResonators_def]
  have hM := hprefix M le_rfl
  rwa [hoff_M, ← ResonatorChain.totalSymmPropMat_def, ← totalBlockSymmPropMat_def] at hM

end Papers.arxiv_2507_02096
