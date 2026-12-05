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

public import Papers.arxiv_2507_02096.Setting
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Nonreciprocal Propagation Matrices and Symmetrised Transfer Matrices

Formalization of Section 2.4 and the total propagation and
transfer products of Section 4.1 and Section 5.1
of Ammari, Barandun, Thalhammer, and Uhlmann, *Competing edge and bulk localisation in
non-reciprocal disordered systems* (`arXiv:2507.02096v2`).

## Main declarations

- `propMat`, `det_propMat`, `symmPropMat`, `det_symmPropMat`, `symmPropMatSL`: single-resonator
  nonreciprocal propagation matrix $P_{v,\ell,s,\gamma}(\lambda)$ with
  determinant $e^{-\gamma\ell}$, symmetrised propagation matrix
  $\tilde{P}_{v,\ell,s,\gamma}(\lambda) = e^{\frac{1}{2}\gamma\ell} P_{v,\ell,s,\gamma}(\lambda)$,
  and its bundled $\mathrm{SL}(2, \mathbb{R})$ element.
- `ResonatorChain.symmTransferMat`, `ResonatorChain.symmTransferMat_mulVec_eigenvector`: periodic
  boundary extension and symmetrised transfer matrix $\tilde{T}_i(\lambda)$, together with the
  interior eigenvector recurrence $\tilde{T}_i(\lambda)(\bm{v}^{(i)}, \bm{v}^{(i-1)})^\top =
  (\bm{v}^{(i+1)}, \bm{v}^{(i)})^\top$.
- `ResonatorChain.basisChangeQ`, `ResonatorChain.det_basisChangeQ_ne_zero`,
  `ResonatorChain.symmPropMatAt_eq_conj_symmTransferMat`: change-of-basis matrix $Q_i$ and
  conjugacy $\tilde{P}_i(\lambda) = Q_i \tilde{T}_i(\lambda) Q_{i-1}^{-1}$.
- `ResonatorChain.totalPropMat`, `ResonatorChain.totalSymmPropMat`,
  `ResonatorChain.totalSymmTransferMat`,
  `ResonatorChain.totalPropMat_eq_exp_smul_totalSymmPropMat`,
  `ResonatorChain.totalSymmTransferMat_eq_conj_totalSymmPropMat`: total propagation and transfer
  products, exact nonreciprocal phase factorisation, and telescoping conjugacy.

## Source correspondence

- `\label{eq:propmatdef}`, `\label{eq:propmat-transfermat similarity}`: Section 2.4.
- Total propagation and transfer products $\tilde{T}_{\mathrm{tot}}$, $\tilde{P}_{\mathrm{tot}}$,
  $P_{\mathrm{tot}}$: Section 4.1 (`main.tex:439-453`) and Section 5.1 (`main.tex:531-534`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_02096

/-! ### Propagation and Symmetrised Propagation Matrices -/

/-- Nonreciprocal single-resonator propagation matrix $P_{v,\ell,s,\gamma}(\lambda)$. -/
def propMat (v ell s gamma lambda : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - s * (ell / (zeta (gamma * ell) * v ^ 2)) * lambda,
                Real.exp (-gamma * ell) * s],
              ![-(ell / (zeta (gamma * ell) * v ^ 2)) * lambda,
                Real.exp (-gamma * ell)]]

/-- Definitional formula for `propMat`. -/
lemma propMat_def (v ell s gamma lambda : ℝ) :
    propMat v ell s gamma lambda =
      Matrix.of ![![1 - s * (ell / (zeta (gamma * ell) * v ^ 2)) * lambda,
                    Real.exp (-gamma * ell) * s],
                  ![-(ell / (zeta (gamma * ell) * v ^ 2)) * lambda,
                    Real.exp (-gamma * ell)]] := by rfl

/-- Determinant $\det P_{v,\ell,s,\gamma}(\lambda) = e^{-\gamma\ell}$. -/
theorem det_propMat (v ell s gamma lambda : ℝ) :
    (propMat v ell s gamma lambda).det = Real.exp (-gamma * ell) := by
  rw [propMat_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Symmetrised single-resonator propagation matrix
$\tilde{P}_{v,\ell,s,\gamma}(\lambda) = e^{\frac{1}{2}\gamma\ell} P_{v,\ell,s,\gamma}(\lambda)$. -/
def symmPropMat (v ell s gamma lambda : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp ((1 / 2 : ℝ) * gamma * ell) • propMat v ell s gamma lambda

/-- Definitional formula for `symmPropMat`. -/
lemma symmPropMat_def (v ell s gamma lambda : ℝ) :
    symmPropMat v ell s gamma lambda =
      Real.exp ((1 / 2 : ℝ) * gamma * ell) • propMat v ell s gamma lambda := by rfl

/-- Inverse scaling $P_{v,\ell,s,\gamma}(\lambda) = e^{-\frac{1}{2}\gamma\ell}
\tilde{P}_{v,\ell,s,\gamma}(\lambda)$. -/
lemma propMat_eq_exp_smul_symmPropMat (v ell s gamma lambda : ℝ) :
    propMat v ell s gamma lambda =
      Real.exp (-(1 / 2 : ℝ) * gamma * ell) • symmPropMat v ell s gamma lambda := by
  rw [symmPropMat_def, smul_smul, ← Real.exp_add]
  have h0 : -(1 / 2 : ℝ) * gamma * ell + (1 / 2 : ℝ) * gamma * ell = 0 := by ring
  rw [h0, Real.exp_zero, one_smul]

/-- Unimodularity $\det \tilde{P}_{v,\ell,s,\gamma}(\lambda) = 1$. -/
theorem det_symmPropMat (v ell s gamma lambda : ℝ) :
    (symmPropMat v ell s gamma lambda).det = 1 := by
  rw [symmPropMat_def, Matrix.det_smul, Fintype.card_fin, det_propMat, ← Real.exp_nat_mul,
    ← Real.exp_add]
  convert Real.exp_zero
  ring

/-- Bundled element $\tilde{P}_{v,\ell,s,\gamma}(\lambda) \in \mathrm{SL}(2, \mathbb{R})$. -/
def symmPropMatSL (v ell s gamma lambda : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨symmPropMat v ell s gamma lambda, det_symmPropMat v ell s gamma lambda⟩

/-- Coercion of `symmPropMatSL` to a $2 \times 2$ real matrix is `symmPropMat`. -/
@[simp] lemma coe_symmPropMatSL (v ell s gamma lambda : ℝ) :
    (symmPropMatSL v ell s gamma lambda : Matrix (Fin 2) (Fin 2) ℝ) =
      symmPropMat v ell s gamma lambda := by rfl

private lemma exp_half_mul_sqrt_zeta_neg (z : ℝ) :
    Real.exp (z / 2) * Real.sqrt (zeta (-z)) = Real.sqrt (zeta z) := by
  have h1 : (Real.exp (z / 2) * Real.sqrt (zeta (-z))) ^ 2 = Real.sqrt (zeta z) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (zeta_pos _).le, Real.sq_sqrt (zeta_pos _).le,
      zeta_neg_eq_exp_mul_zeta, ← mul_assoc, ← Real.exp_add]
    have h0 : (2 : ℕ) * (z / 2) + -z = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  exact (sq_eq_sq₀ (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)).mp h1

namespace ResonatorChain

variable {N : ℕ} (c : ResonatorChain N)

/-- Propagation matrix $P_i(\lambda)$ at resonator `i`. -/
def propMatAt (i : Fin N) (lambda : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  propMat (c.speed i) (c.ell i) (c.spacing i) (c.gamma i) lambda

lemma propMatAt_def (i : Fin N) (lambda : ℝ) :
    c.propMatAt i lambda = propMat (c.speed i) (c.ell i) (c.spacing i) (c.gamma i) lambda := by rfl

/-- Symmetrised propagation matrix $\tilde{P}_i(\lambda)$ at resonator `i`. -/
def symmPropMatAt (i : Fin N) (lambda : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  symmPropMat (c.speed i) (c.ell i) (c.spacing i) (c.gamma i) lambda

lemma symmPropMatAt_def (i : Fin N) (lambda : ℝ) :
    c.symmPropMatAt i lambda =
      symmPropMat (c.speed i) (c.ell i) (c.spacing i) (c.gamma i) lambda := by rfl

/-- Bundled $\mathrm{SL}(2, \mathbb{R})$ element for $\tilde{P}_i(\lambda)$. -/
def symmPropMatSLAt (i : Fin N) (lambda : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  symmPropMatSL (c.speed i) (c.ell i) (c.spacing i) (c.gamma i) lambda

@[simp] lemma coe_symmPropMatSLAt (i : Fin N) (lambda : ℝ) :
    (c.symmPropMatSLAt i lambda : Matrix (Fin 2) (Fin 2) ℝ) = c.symmPropMatAt i lambda := by rfl

/-- Periodic predecessor index $i - 1 \pmod{N}$ on `Fin N`. -/
def prevIdx (_c : ResonatorChain N) (i : Fin N) : Fin N :=
  ⟨if (i : ℕ) = 0 then N - 1 else (i : ℕ) - 1, by
    have hi := i.2
    split_ifs <;> omega⟩

lemma prevIdx_val (i : Fin N) :
    (c.prevIdx i : ℕ) = if (i : ℕ) = 0 then N - 1 else (i : ℕ) - 1 := by rfl

/-- Periodic successor index $i + 1 \pmod{N}$ on `Fin N`. -/
def nextIdx (_c : ResonatorChain N) (i : Fin N) : Fin N :=
  ⟨if (i : ℕ) + 1 = N then 0 else (i : ℕ) + 1, by
    have hi := i.2
    split_ifs <;> omega⟩

lemma nextIdx_val (i : Fin N) :
    (c.nextIdx i : ℕ) = if (i : ℕ) + 1 = N then 0 else (i : ℕ) + 1 := by rfl

@[simp] lemma prevIdx_nextIdx (i : Fin N) : c.prevIdx (c.nextIdx i) = i := by
  ext
  have hi : (i : ℕ) < N := i.2
  simp only [prevIdx, nextIdx]
  by_cases h1 : (i : ℕ) + 1 = N
  · simp [h1]; omega
  · simp [h1]

@[simp] lemma nextIdx_prevIdx (i : Fin N) : c.nextIdx (c.prevIdx i) = i := by
  ext
  have hi : (i : ℕ) < N := i.2
  simp only [prevIdx, nextIdx]
  by_cases h0 : (i : ℕ) = 0
  · simp [h0]; omega
  · simp [h0, show (i : ℕ) - 1 + 1 = (i : ℕ) by omega, Nat.ne_of_lt hi]

/-- Periodic diagonal entry $\bm{q}^{(i)}_{\mathrm{per}} = \zeta(-\gamma_i\ell_i)/s_{i-1} +
\zeta(\gamma_i\ell_i)/s_i$. -/
def perDiag (i : Fin N) : ℝ :=
  zeta (-c.gamma i * c.ell i) / c.spacing (c.prevIdx i) +
    zeta (c.gamma i * c.ell i) / c.spacing i

lemma perDiag_def (i : Fin N) :
    c.perDiag i =
      zeta (-c.gamma i * c.ell i) / c.spacing (c.prevIdx i) +
        zeta (c.gamma i * c.ell i) / c.spacing i := by rfl

/-- Periodic off-diagonal entry $\bm{s}^{(i)}_{\mathrm{per}} =
\sqrt{\zeta(\gamma_i\ell_i)\zeta(-\gamma_{i+1}\ell_{i+1})} / s_i$. -/
def perOffDiag (i : Fin N) : ℝ :=
  Real.sqrt (zeta (c.gamma i * c.ell i) *
    zeta (-c.gamma (c.nextIdx i) * c.ell (c.nextIdx i))) / c.spacing i

lemma perOffDiag_def (i : Fin N) :
    c.perOffDiag i =
      Real.sqrt (zeta (c.gamma i * c.ell i) *
        zeta (-c.gamma (c.nextIdx i) * c.ell (c.nextIdx i))) / c.spacing i := by rfl

/-- Positivity $\bm{s}^{(i)}_{\mathrm{per}} > 0$. -/
lemma perOffDiag_pos (i : Fin N) : 0 < c.perOffDiag i :=
  div_pos (Real.sqrt_pos.mpr (mul_pos (zeta_pos _) (zeta_pos _))) (c.spacing_pos i)

/-- Nonvanishing $\bm{s}^{(i)}_{\mathrm{per}} \ne 0$. -/
lemma perOffDiag_ne_zero (i : Fin N) : c.perOffDiag i ≠ 0 := (c.perOffDiag_pos i).ne'

/-- Agreement of `perOffDiag` with `symmOffDiag` on interior bonds $(i : ℕ) + 1 < N$. -/
lemma perOffDiag_eq_symmOffDiag (i : Fin N) (hi : (i : ℕ) + 1 < N) :
    c.perOffDiag i = c.symmOffDiag i hi := by
  rw [perOffDiag, c.symmOffDiag_eq_sqrt_div i hi]
  have hnext : c.nextIdx i = ⟨(i : ℕ) + 1, hi⟩ := by
    ext; simp [nextIdx, Nat.ne_of_lt hi]
  rw [hnext]

/-- Agreement of `perDiag` with the diagonal entry of $J^\gamma$ on interior sites
$0 < (i : ℕ)$ and $(i : ℕ) + 1 < N$. -/
lemma perDiag_eq_symmGaugeCapacitance_diag (i : Fin N) (h0 : 0 < (i : ℕ))
    (hi : (i : ℕ) + 1 < N) :
    c.perDiag i = c.symmGaugeCapacitanceMatrix i i := by
  have hN : ¬(N ≤ 1) := by omega
  have hne0 : (i : ℕ) ≠ 0 := by omega
  have hnelast : (i : ℕ) ≠ N - 1 := by omega
  have hprev : c.prevIdx i = ⟨(i : ℕ) - 1, by omega⟩ := by
    ext; simp [prevIdx, hne0]
  rw [c.symmGaugeCapacitanceMatrix_diag, c.gaugeCapacitanceMatrix_apply]
  simp [perDiag, hN, hne0, hnelast, hprev]

/-- Symmetrised transfer matrix $\tilde{T}_i(\lambda)$. -/
def symmTransferMat (i : Fin N) (lambda : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(c.perDiag i - c.ell i * (c.speed i)⁻¹ ^ 2 * lambda) / c.perOffDiag i,
                -(c.perOffDiag (c.prevIdx i) / c.perOffDiag i)],
              ![1, 0]]

lemma symmTransferMat_def (i : Fin N) (lambda : ℝ) :
    c.symmTransferMat i lambda =
      Matrix.of ![![(c.perDiag i - c.ell i * (c.speed i)⁻¹ ^ 2 * lambda) / c.perOffDiag i,
                    -(c.perOffDiag (c.prevIdx i) / c.perOffDiag i)],
                  ![1, 0]] := by rfl

/-- Interior eigenvector transfer relation: if $(V J^\gamma - \lambda I_N)\bm{v} = 0$, then
$\tilde{T}_i(\lambda)(\bm{v}^{(i)}, \bm{v}^{(i-1)})^\top = (\bm{v}^{(i+1)}, \bm{v}^{(i)})^\top$
for all interior indices $1 \le i \le N - 2$. -/
theorem symmTransferMat_mulVec_eigenvector (lambda : ℝ) (v : Fin N → ℝ)
    (heig : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v = lambda • v)
    (i : Fin N) (h0 : 0 < (i : ℕ)) (hi : (i : ℕ) + 1 < N) :
    (c.symmTransferMat i lambda).mulVec ![v i, v (c.prevIdx i)] = ![v (c.nextIdx i), v i] := by
  have hrow := congrFun heig i
  have hN : ¬(N ≤ 1) := by omega
  have hprev_eq : c.prevIdx i = ⟨(i : ℕ) - 1, by omega⟩ := by
    ext; simp [prevIdx, Nat.ne_of_gt h0]
  have hnext_eq : c.nextIdx i = ⟨(i : ℕ) + 1, hi⟩ := by
    ext; simp [nextIdx, Nat.ne_of_lt hi]
  have hrow_expanded : (c.speed i ^ 2 / c.ell i) *
      (-(c.perOffDiag (c.prevIdx i)) * v (c.prevIdx i) + c.perDiag i * v i -
        c.perOffDiag i * v (c.nextIdx i)) = lambda * v i := by
    have hmul : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v i =
        (c.speed i ^ 2 / c.ell i) * ∑ j : Fin N, c.symmGaugeCapacitanceMatrix i j * v j := by
      rw [c.materialMatrix_def]
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, mul_assoc]
      rw [← Finset.mul_sum]
    rw [hmul, Pi.smul_apply, smul_eq_mul] at hrow
    have hsum : ∑ j : Fin N, c.symmGaugeCapacitanceMatrix i j * v j =
        -(c.perOffDiag (c.prevIdx i)) * v (c.prevIdx i) + c.perDiag i * v i -
          c.perOffDiag i * v (c.nextIdx i) := by
      have huniv : (Finset.univ : Finset (Fin N)) =
          insert (c.prevIdx i) (insert i (insert (c.nextIdx i)
            (Finset.univ \ {c.prevIdx i, i, c.nextIdx i}))) := by
        ext j; simp; tauto
      rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
      · have hrest : ∑ j ∈ Finset.univ \ {c.prevIdx i, i, c.nextIdx i},
            c.symmGaugeCapacitanceMatrix i j * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hj
          have h1 : (j : ℕ) ≠ (i : ℕ) - 1 := fun h ↦ hj.1 (Fin.ext (by rw [hprev_eq]; exact h))
          have h2 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj.2.1 (Fin.ext h)
          have h3 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj.2.2 (Fin.ext (by rw [hnext_eq]; exact h))
          rw [c.symmGaugeCapacitanceMatrix_apply]
          simp [hN, show (i : ℕ) ≠ (j : ℕ) by omega, show (i : ℕ) + 1 ≠ (j : ℕ) by omega,
            show (j : ℕ) + 1 ≠ (i : ℕ) by omega]
        have hprev_entry : c.symmGaugeCapacitanceMatrix i (c.prevIdx i) =
            -(c.perOffDiag (c.prevIdx i)) := by
          rw [c.perOffDiag_eq_symmOffDiag (c.prevIdx i) (by rw [hprev_eq]; dsimp; omega)]
          have hsub : ((c.prevIdx i : Fin N) : ℕ) + 1 = (i : ℕ) := by rw [hprev_eq]; dsimp; omega
          rw [c.symmGaugeCapacitanceMatrix_apply]
          simp [hN, show (i : ℕ) ≠ (c.prevIdx i : ℕ) by omega,
            show (i : ℕ) + 1 ≠ (c.prevIdx i : ℕ) by omega, hsub]
        have hdiag_entry : c.symmGaugeCapacitanceMatrix i i = c.perDiag i :=
          (c.perDiag_eq_symmGaugeCapacitance_diag i h0 hi).symm
        have hnext_entry : c.symmGaugeCapacitanceMatrix i (c.nextIdx i) = -(c.perOffDiag i) := by
          rw [c.perOffDiag_eq_symmOffDiag i hi]
          have hsup : (i : ℕ) + 1 = ((c.nextIdx i : Fin N) : ℕ) := by rw [hnext_eq]
          rw [c.symmGaugeCapacitanceMatrix_apply]
          simp [hN, show (i : ℕ) ≠ (c.nextIdx i : ℕ) by omega, hsup]
        rw [hrest, hprev_entry, hdiag_entry, hnext_entry]
        ring
      · simp [Fin.ext_iff, hnext_eq]
      · simp [Fin.ext_iff, hprev_eq, hnext_eq]
      · simp [Fin.ext_iff, hprev_eq, hnext_eq]; omega
    rwa [hsum] at hrow
  rw [funext_iff, Fin.forall_fin_two]
  constructor
  · simp only [symmTransferMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hs_ne : c.perOffDiag i ≠ 0 := c.perOffDiag_ne_zero i
    have hv_ne : c.speed i ≠ 0 := (c.speed_pos i).ne'
    have hl_ne : c.ell i ≠ 0 := (c.ell_pos i).ne'
    field_simp [hs_ne, hv_ne, hl_ne] at hrow_expanded ⊢
    linear_combination hrow_expanded
  · simp [symmTransferMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Change-of-basis matrix $Q_i$. -/
def basisChangeQ (i : Fin N) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.sqrt (zeta (-c.gamma (c.nextIdx i) * c.ell (c.nextIdx i))), 0],
              ![Real.sqrt (zeta (-c.gamma (c.nextIdx i) * c.ell (c.nextIdx i))) / c.spacing i,
                -Real.exp (c.gamma i * c.ell i / 2) *
                  Real.sqrt (zeta (-c.gamma i * c.ell i)) / c.spacing i]]

lemma basisChangeQ_def (i : Fin N) :
    c.basisChangeQ i =
      Matrix.of ![![Real.sqrt (zeta (-c.gamma (c.nextIdx i) * c.ell (c.nextIdx i))), 0],
                  ![Real.sqrt (zeta (-c.gamma (c.nextIdx i) * c.ell (c.nextIdx i))) / c.spacing i,
                    -Real.exp (c.gamma i * c.ell i / 2) *
                      Real.sqrt (zeta (-c.gamma i * c.ell i)) / c.spacing i]] := by rfl

/-- Simplified `(1, 1)` entry of $Q_i$ using
$e^{\gamma_i \ell_i / 2} \sqrt{\zeta(-\gamma_i \ell_i)} = \sqrt{\zeta(\gamma_i \ell_i)}$. -/
lemma basisChangeQ_entry_one_one (i : Fin N) :
    c.basisChangeQ i 1 1 = -(Real.sqrt (zeta (c.gamma i * c.ell i)) / c.spacing i) := by
  simp only [basisChangeQ, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [neg_mul, neg_mul, neg_div, exp_half_mul_sqrt_zeta_neg]

/-- Nonvanishing $\det Q_i \ne 0$ of the change-of-basis matrix. -/
theorem det_basisChangeQ_ne_zero (i : Fin N) : (c.basisChangeQ i).det ≠ 0 := by
  rw [Matrix.det_fin_two, c.basisChangeQ_entry_one_one]
  simp only [basisChangeQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, sub_zero]
  have h1 : Real.sqrt (zeta (-c.gamma (c.nextIdx i) * c.ell (c.nextIdx i))) ≠ 0 :=
    (Real.sqrt_pos.mpr (zeta_pos _)).ne'
  have h2 : Real.sqrt (zeta (c.gamma i * c.ell i)) ≠ 0 :=
    (Real.sqrt_pos.mpr (zeta_pos _)).ne'
  have h4 : c.spacing i ≠ 0 := (c.spacing_pos i).ne'
  exact mul_ne_zero h1 (neg_ne_zero.mpr (div_ne_zero h2 h4))

/-- Intertwining identity $\tilde{P}_i(\lambda) Q_{i-1} = Q_i \tilde{T}_i(\lambda)$. -/
theorem symmPropMatAt_mul_basisChangeQ_prev (i : Fin N) (lambda : ℝ) :
    c.symmPropMatAt i lambda * c.basisChangeQ (c.prevIdx i) =
      c.basisChangeQ i * c.symmTransferMat i lambda := by
  set E := Real.exp ((1 / 2 : ℝ) * c.gamma i * c.ell i)
  set a_i := Real.sqrt (zeta (c.gamma i * c.ell i))
  set a_prev := Real.sqrt (zeta (c.gamma (c.prevIdx i) * c.ell (c.prevIdx i)))
  set b_next := Real.sqrt (zeta (-c.gamma (c.nextIdx i) * c.ell (c.nextIdx i)))
  have hE_ne : E ≠ 0 := Real.exp_ne_zero _
  have ha_i_ne : a_i ≠ 0 := (Real.sqrt_pos.mpr (zeta_pos _)).ne'
  have hb_next_ne : b_next ≠ 0 := (Real.sqrt_pos.mpr (zeta_pos _)).ne'
  have hsp_i : c.spacing i ≠ 0 := (c.spacing_pos i).ne'
  have hsp_p : c.spacing (c.prevIdx i) ≠ 0 := (c.spacing_pos _).ne'
  have hv_i : c.speed i ≠ 0 := (c.speed_pos i).ne'
  have ha_i_sq : zeta (c.gamma i * c.ell i) = a_i ^ 2 := (Real.sq_sqrt (zeta_pos _).le).symm
  have hb_inv : Real.sqrt (zeta (-c.gamma i * c.ell i)) = E⁻¹ * a_i := by
    have hmul : E * Real.sqrt (zeta (-c.gamma i * c.ell i)) = a_i := by
      have harg : (1 / 2 : ℝ) * c.gamma i * c.ell i = c.gamma i * c.ell i / 2 := by ring
      have hneg : -c.gamma i * c.ell i = -(c.gamma i * c.ell i) := by ring
      dsimp [E, a_i]
      rw [harg, hneg]
      exact exp_half_mul_sqrt_zeta_neg (c.gamma i * c.ell i)
    calc Real.sqrt (zeta (-c.gamma i * c.ell i))
        = E⁻¹ * (E * Real.sqrt (zeta (-c.gamma i * c.ell i))) := by field_simp [hE_ne]
      _ = E⁻¹ * a_i := by rw [hmul]
  have hb_i_sq : zeta (-c.gamma i * c.ell i) = (E⁻¹ * a_i) ^ 2 := by
    rw [← Real.sq_sqrt (zeta_pos (-c.gamma i * c.ell i)).le, hb_inv]
  have hexp_neg : Real.exp (-c.gamma i * c.ell i) = E⁻¹ ^ 2 := by
    dsimp [E]
    rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; ring
  have hexp_half : Real.exp (c.gamma i * c.ell i / 2) = E := by
    dsimp [E]; congr 1; ring
  have hs_i : c.perOffDiag i = a_i * b_next / c.spacing i := by
    rw [perOffDiag, Real.sqrt_mul (zeta_pos _).le]
  have hs_prev : c.perOffDiag (c.prevIdx i) = a_prev * (E⁻¹ * a_i) / c.spacing (c.prevIdx i) := by
    rw [perOffDiag, nextIdx_prevIdx, Real.sqrt_mul (zeta_pos _).le, hb_inv]
  have hq_i : c.perDiag i = (E⁻¹ * a_i) ^ 2 / c.spacing (c.prevIdx i) + a_i ^ 2 / c.spacing i := by
    rw [perDiag, hb_i_sq, ha_i_sq]
  have hq11_prev := c.basisChangeQ_entry_one_one (c.prevIdx i)
  have hb_next_norm :
      Real.sqrt (zeta (-(c.gamma (c.nextIdx i) * c.ell (c.nextIdx i)))) = b_next := by
    dsimp [b_next]; rw [neg_mul]
  have ha_prev_norm :
      Real.sqrt (zeta (c.gamma (c.prevIdx i) * c.ell (c.prevIdx i))) = a_prev := rfl
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, symmPropMatAt, symmPropMat_def, propMat_def,
      basisChangeQ, symmTransferMat, nextIdx_prevIdx, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    rw [hs_i, hq_i, hb_inv, hexp_neg, ha_i_sq]
    field_simp [hE_ne, ha_i_ne, hb_next_ne, hsp_i, hsp_p, hv_i]
    rw [hexp_half, hb_next_norm]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hq11_prev]
    simp only [symmPropMatAt, symmPropMat_def, propMat_def, basisChangeQ, symmTransferMat,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    rw [hs_i, hs_prev, hexp_neg]
    field_simp [hE_ne, ha_i_ne, hb_next_ne, hsp_i, hsp_p]
    rw [hexp_half, hb_next_norm, ha_prev_norm]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, symmPropMatAt, symmPropMat_def, propMat_def,
      basisChangeQ, symmTransferMat, nextIdx_prevIdx, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    rw [hs_i, hq_i, hb_inv, hexp_neg, hexp_half, ha_i_sq]
    field_simp [hE_ne, ha_i_ne, hb_next_ne, hsp_i, hsp_p, hv_i]
    rw [hexp_half, hb_next_norm]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hq11_prev]
    simp only [symmPropMatAt, symmPropMat_def, propMat_def, basisChangeQ, symmTransferMat,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    rw [hs_i, hs_prev, hexp_neg]
    field_simp [hE_ne, ha_i_ne, hb_next_ne, hsp_i, hsp_p]
    rw [hexp_half, hb_next_norm, ha_prev_norm]
    ring

/-- Conjugacy $\tilde{P}_i(\lambda) = Q_i \tilde{T}_i(\lambda) Q_{i-1}^{-1}$. -/
theorem symmPropMatAt_eq_conj_symmTransferMat (i : Fin N) (lambda : ℝ) :
    c.symmPropMatAt i lambda =
      c.basisChangeQ i * c.symmTransferMat i lambda * (c.basisChangeQ (c.prevIdx i))⁻¹ := by
  have hunit : IsUnit (c.basisChangeQ (c.prevIdx i)).det :=
    IsUnit.mk0 _ (c.det_basisChangeQ_ne_zero (c.prevIdx i))
  rw [← c.symmPropMatAt_mul_basisChangeQ_prev i lambda, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]

/-- Prefix product $P_{k-1}(\lambda) \cdots P_0(\lambda)$ of unsymmetrised propagation matrices. -/
def propPrefix (c : ResonatorChain N) (lambda : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 =>
      if hk : k < N then
        c.propMatAt ⟨k, hk⟩ lambda * propPrefix c lambda k
      else propPrefix c lambda k

@[simp] lemma propPrefix_zero (lambda : ℝ) : c.propPrefix lambda 0 = 1 := by rfl

lemma propPrefix_succ (lambda : ℝ) (k : ℕ) :
    c.propPrefix lambda (k + 1) =
      if hk : k < N then
        c.propMatAt ⟨k, hk⟩ lambda * c.propPrefix lambda k
      else c.propPrefix lambda k := by rfl

/-- Prefix product $\tilde{T}_{k-1}(\lambda) \cdots \tilde{T}_0(\lambda)$ of symmetrised transfer
matrices. -/
def symmTransferPrefix (c : ResonatorChain N) (lambda : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 =>
      if hk : k < N then
        c.symmTransferMat ⟨k, hk⟩ lambda * symmTransferPrefix c lambda k
      else symmTransferPrefix c lambda k

@[simp] lemma symmTransferPrefix_zero (lambda : ℝ) : c.symmTransferPrefix lambda 0 = 1 := by rfl

lemma symmTransferPrefix_succ (lambda : ℝ) (k : ℕ) :
    c.symmTransferPrefix lambda (k + 1) =
      if hk : k < N then
        c.symmTransferMat ⟨k, hk⟩ lambda * c.symmTransferPrefix lambda k
      else c.symmTransferPrefix lambda k := by rfl

/-- Prefix product $\tilde{P}_{k-1}(\lambda) \cdots \tilde{P}_0(\lambda)$ of symmetrised
propagation matrices. -/
def symmPropPrefix (c : ResonatorChain N) (lambda : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 =>
      if hk : k < N then
        c.symmPropMatAt ⟨k, hk⟩ lambda * symmPropPrefix c lambda k
      else symmPropPrefix c lambda k

@[simp] lemma symmPropPrefix_zero (lambda : ℝ) : c.symmPropPrefix lambda 0 = 1 := by rfl

lemma symmPropPrefix_succ (lambda : ℝ) (k : ℕ) :
    c.symmPropPrefix lambda (k + 1) =
      if hk : k < N then
        c.symmPropMatAt ⟨k, hk⟩ lambda * c.symmPropPrefix lambda k
      else c.symmPropPrefix lambda k := by rfl

/-- Total unsymmetrised propagation matrix $P_{\mathrm{tot}}(\lambda) = \prod_{i=1}^N
P_i(\lambda)$. -/
def totalPropMat (lambda : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  c.propPrefix lambda N

lemma totalPropMat_def (lambda : ℝ) : c.totalPropMat lambda = c.propPrefix lambda N := by rfl

/-- Total symmetrised transfer matrix $\tilde{T}_{\mathrm{tot}}(\lambda) = \prod_{i=1}^N
\tilde{T}_i(\lambda)$. -/
def totalSymmTransferMat (lambda : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  c.symmTransferPrefix lambda N

lemma totalSymmTransferMat_def (lambda : ℝ) :
    c.totalSymmTransferMat lambda = c.symmTransferPrefix lambda N := by rfl

/-- Total symmetrised propagation matrix $\tilde{P}_{\mathrm{tot}}(\lambda) = \prod_{i=1}^N
\tilde{P}_i(\lambda)$. -/
def totalSymmPropMat (lambda : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  c.symmPropPrefix lambda N

lemma totalSymmPropMat_def (lambda : ℝ) :
    c.totalSymmPropMat lambda = c.symmPropPrefix lambda N := by rfl

/-- Unimodularity $\det \tilde{P}_{\mathrm{tot}}(\lambda) = 1$. -/
theorem det_totalSymmPropMat (lambda : ℝ) : (c.totalSymmPropMat lambda).det = 1 := by
  have hprefix : ∀ k : ℕ, (c.symmPropPrefix lambda k).det = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [c.symmPropPrefix_succ]
      split_ifs with hk
      · rw [Matrix.det_mul, symmPropMatAt_def, det_symmPropMat, ih, one_mul]
      · exact ih
  exact hprefix N

/-- Bundled element $\tilde{P}_{\mathrm{tot}}(\lambda) \in \mathrm{SL}(2, \mathbb{R})$. -/
def totalSymmPropMatSL (lambda : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨c.totalSymmPropMat lambda, c.det_totalSymmPropMat lambda⟩

@[simp] lemma coe_totalSymmPropMatSL (lambda : ℝ) :
    (c.totalSymmPropMatSL lambda : Matrix (Fin 2) (Fin 2) ℝ) = c.totalSymmPropMat lambda := by rfl

/-- Exact scalar factorisation $P_{\mathrm{tot}}(\lambda) =
e^{-\frac{1}{2}\sum_{i=1}^N \gamma_i \ell_i} \tilde{P}_{\mathrm{tot}}(\lambda)$. -/
theorem totalPropMat_eq_exp_smul_totalSymmPropMat (lambda : ℝ) :
    c.totalPropMat lambda =
      Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin N, c.gamma i * c.ell i) • c.totalSymmPropMat lambda := by
  have hprefix : ∀ k : ℕ, k ≤ N →
      c.propPrefix lambda k =
        Real.exp (-(1 / 2 : ℝ) *
          ∑ i ∈ Finset.filter (fun j : Fin N ↦ (j : ℕ) < k) Finset.univ, c.gamma i * c.ell i) •
          c.symmPropPrefix lambda k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hk
      have hsplit : Finset.filter (fun j : Fin N ↦ (j : ℕ) < k + 1) Finset.univ =
          insert ⟨k, hkN⟩ (Finset.filter (fun j : Fin N ↦ (j : ℕ) < k) Finset.univ) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem :
          (⟨k, hkN⟩ : Fin N) ∉ Finset.filter (fun j : Fin N ↦ (j : ℕ) < k) Finset.univ := by simp
      rw [c.propPrefix_succ, c.symmPropPrefix_succ]
      simp only [hkN, ↓reduceDIte]
      rw [ih hkN.le, c.propMatAt_def, propMat_eq_exp_smul_symmPropMat, ← c.symmPropMatAt_def,
        smul_mul_smul_comm, ← Real.exp_add, hsplit, Finset.sum_insert hnotmem]
      congr 2; ring
  have hfilter : Finset.filter (fun j : Fin N ↦ (j : ℕ) < N) Finset.univ = Finset.univ := by
    ext j; simp
  simpa [totalPropMat_def, totalSymmPropMat_def, hfilter] using hprefix N le_rfl

/-- Determinant $\det P_{\mathrm{tot}}(\lambda) = e^{-\sum_{i=1}^N \gamma_i \ell_i}$. -/
theorem det_totalPropMat (lambda : ℝ) :
    (c.totalPropMat lambda).det = Real.exp (-∑ i : Fin N, c.gamma i * c.ell i) := by
  rw [c.totalPropMat_eq_exp_smul_totalSymmPropMat, Matrix.det_smul, Fintype.card_fin,
    c.det_totalSymmPropMat, mul_one, ← Real.exp_nat_mul]
  congr 1; ring

/-- Telescoping intertwining $\tilde{P}_{\mathrm{tot}}(\lambda) Q_{N-1} = Q_{N-1}
\tilde{T}_{\mathrm{tot}}(\lambda)$. -/
theorem totalSymmPropMat_mul_basisChangeQ_last (hN : 0 < N) (lambda : ℝ) :
    c.totalSymmPropMat lambda * c.basisChangeQ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      c.basisChangeQ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ * c.totalSymmTransferMat lambda := by
  let qIdx : ℕ → Fin N := fun k ↦
    if _hk : 0 < k then ⟨min (k - 1) (N - 1), by omega⟩ else ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hprefix : ∀ k : ℕ, k ≤ N →
      c.symmPropPrefix lambda k * c.basisChangeQ (qIdx 0) =
        c.basisChangeQ (qIdx k) * c.symmTransferPrefix lambda k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hk
      have hprev : c.prevIdx ⟨k, hkN⟩ = qIdx k := by
        ext
        by_cases hk0 : k = 0
        · subst hk0; simp [prevIdx_val, qIdx]
        · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          simp [prevIdx_val, qIdx, hk0, hk_pos]; omega
      have hcur : qIdx (k + 1) = ⟨k, hkN⟩ := by
        ext
        simp [qIdx]; omega
      rw [c.symmPropPrefix_succ, c.symmTransferPrefix_succ]
      simp only [hkN, ↓reduceDIte]
      rw [Matrix.mul_assoc, ih hkN.le, ← Matrix.mul_assoc, ← hprev,
        c.symmPropMatAt_mul_basisChangeQ_prev ⟨k, hkN⟩ lambda, hcur, Matrix.mul_assoc]
  have hN_eq : qIdx N = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
    ext
    simp only [qIdx, hN, ↓reduceDIte, Fin.val_mk]
    omega
  have h0_eq : qIdx 0 = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := rfl
  have hres := hprefix N le_rfl
  rwa [h0_eq, hN_eq] at hres

/-- Telescoping conjugacy $\tilde{T}_{\mathrm{tot}}(\lambda) = Q_{N-1}^{-1}
\tilde{P}_{\mathrm{tot}}(\lambda) Q_{N-1}$. -/
theorem totalSymmTransferMat_eq_conj_totalSymmPropMat (hN : 0 < N) (lambda : ℝ) :
    c.totalSymmTransferMat lambda =
      (c.basisChangeQ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)⁻¹ *
        c.totalSymmPropMat lambda *
        c.basisChangeQ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  let Qlast := c.basisChangeQ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hunit : IsUnit Qlast.det := IsUnit.mk0 _ (c.det_basisChangeQ_ne_zero _)
  symm
  rw [Matrix.mul_assoc, c.totalSymmPropMat_mul_basisChangeQ_last hN lambda, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

end ResonatorChain

end Papers.arxiv_2507_02096
