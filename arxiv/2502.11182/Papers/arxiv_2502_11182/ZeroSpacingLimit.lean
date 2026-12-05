module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Chao Xu,
   Jiancheng An, Chau Yuen, Lajos Hanzo, "Stacked Intelligent Metasurface-Based Transceiver
   Design for Near-Field Wideband Systems", arXiv:2502.11182 (v1),
   https://arxiv.org/abs/2502.11182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11182.PerformanceAnalysis

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Zero Inter-Layer Spacing Limit: Theorem 3, Appendix B, and Remark 2

Formalization of **Theorem 3** (eqs. (32)–(33)), **Appendix B** (*"Proof of Theorem 3"*,
eqs. (38)–(41)), $d_l \to 0^+$ sum-rate limit convergence, and **Remark 2** (phase
non-uniqueness and multi-layer degradation under imperfect SIM hardware) of Qingchao Li,
Mohammed El-Hajjar, Chao Xu, Jiancheng An, Chau Yuen, and Lajos Hanzo, *"Stacked Intelligent
Metasurface-Based Transceiver Design for Near-Field Wideband Systems"* (`arXiv:2502.11182v1`).

## Main declarations

* `Papers.arxiv_2502_11182.appendixB_diagChannelProduct`,
  `Papers.arxiv_2502_11182.appendixB_diagChannelProduct_def`,
  `Papers.arxiv_2502_11182.appendixB_diagChannelProduct_apply`,
  `Papers.arxiv_2502_11182.appendixB_diagChannelProduct_mul_conjTranspose`,
  `Papers.arxiv_2502_11182.appendixB_beamformer`,
  `Papers.arxiv_2502_11182.appendixB_mean`,
  `Papers.arxiv_2502_11182.appendixB_cov`: diagonal phase-accumulation matrix
  $\mathbf{\Xi}_k$, unitarity, and exact Appendix B cascade, mean, and covariance identities
  (eqs. (38)–(41)).
* `Papers.arxiv_2502_11182.zeroSpacingInterferenceCov`,
  `Papers.arxiv_2502_11182.zeroSpacingInterferenceCov_def`,
  `Papers.arxiv_2502_11182.zeroSpacingSumRate`,
  `Papers.arxiv_2502_11182.zeroSpacingSumRate_def`,
  `Papers.arxiv_2502_11182.theorem3_zeroSpacing_rate`,
  `Papers.arxiv_2502_11182.tendsto_sumRate_zeroSpacing`,
  `Papers.arxiv_2502_11182.remark2_phase_nonuniqueness`,
  `Papers.arxiv_2502_11182.remark2_layer_degradation`: **Theorem 3** (eqs. (32)–(33)),
  $d_l \to 0^+$ limit convergence of the MMSE sum-rate under half-space $2\pi$ aperture
  normalization (`interLayerPowerGainHalfSpace`), and **Remark 2** (phase non-uniqueness and
  multi-layer degradation when $d_l \to 0$).

## Formalization Notes

* In Theorem 3 eq. (33) and Appendix B eq. (39) (lines 637–645, 847–855), the diagonal exponents of
  $\mathbf{\Xi}_k = \overline{\mathbf{\Theta}}^{(L)} \mathbf{F}_k^{(L)} \cdots
  \overline{\mathbf{\Theta}}^{(1)} \mathbf{F}_k^{(1)} \overline{\mathbf{\Theta}}^{(0)}$ are
  $+\jmath(\overline{\theta}_n^{(0)} + \sum_{l=1}^L (\overline{\theta}_n^{(l)} -
  \frac{2\pi}{\lambda_k}\|\mathbf{p}_n^{(l)} - \mathbf{p}_n^{(l-1)}\|))$ (matching Remark 2 line
  654), with an opposite overall minus sign in the printed display. Also in eq. (32) line 630,
  $\mathbf{g}_{u'}\mathbf{\Xi}_k$ denotes $\mathbf{g}_{u'}^{(k)\mathrm{H}}\mathbf{\Xi}_k$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2502_11182

section Theorem3AndAppendixB

/-- Diagonal phase-accumulation matrix $\mathbf{\Xi}_k \in \mathbb{C}^{N \times N}$ of
Theorem 3 (eq. (33)) and Appendix B (eq. (39)), defined by
$[\mathbf{\Xi}_k]_{n,n} = \exp\!\left(\jmath\left(\overline{\theta}_n^{(0)} +
\sum_{l=1}^L \left(\overline{\theta}_n^{(l)} - \frac{2\pi}{\lambda_k}
\|\mathbf{p}_n^{(l)} - \mathbf{p}_n^{(l-1)}\|\right)\right)\right)$. -/
noncomputable def appendixB_diagChannelProduct {L N M : ℕ} (g : SimGeometry L N M)
    (lam : ℝ) (θBar : Fin (L + 1) → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (Complex.I *
    (((θBar 0 n + ∑ l : Fin L, (θBar l.succ n -
      2 * Real.pi / lam * ‖g.elemPos l.succ n - g.elemPos l.castSucc n‖) : ℝ) : ℂ)))

lemma appendixB_diagChannelProduct_def {L N M : ℕ} (g : SimGeometry L N M)
    (lam : ℝ) (θBar : Fin (L + 1) → Fin N → ℝ) :
    appendixB_diagChannelProduct g lam θBar =
      Matrix.diagonal fun n ↦ Complex.exp (Complex.I *
        (((θBar 0 n + ∑ l : Fin L, (θBar l.succ n -
          2 * Real.pi / lam * ‖g.elemPos l.succ n - g.elemPos l.castSucc n‖) : ℝ) : ℂ))) := rfl

@[simp]
lemma appendixB_diagChannelProduct_apply {L N M : ℕ} (g : SimGeometry L N M)
    (lam : ℝ) (θBar : Fin (L + 1) → Fin N → ℝ) (n : Fin N) :
    appendixB_diagChannelProduct g lam θBar n n =
      Complex.exp (Complex.I *
        (((θBar 0 n + ∑ l : Fin L, (θBar l.succ n -
          2 * Real.pi / lam * ‖g.elemPos l.succ n - g.elemPos l.castSucc n‖) : ℝ) : ℂ))) := by
  simp [appendixB_diagChannelProduct]

/-- Unitarity $\mathbf{\Xi}_k \mathbf{\Xi}_k^{\mathrm{H}} = \mathbf{I}_N$ of
`appendixB_diagChannelProduct`. -/
@[simp]
theorem appendixB_diagChannelProduct_mul_conjTranspose {L N M : ℕ} (g : SimGeometry L N M)
    (lam : ℝ) (θBar : Fin (L + 1) → Fin N → ℝ) :
    appendixB_diagChannelProduct g lam θBar * (appendixB_diagChannelProduct g lam θBar)ᴴ = 1 := by
  rw [appendixB_diagChannelProduct_def]
  change phaseShiftMatrix _ * (phaseShiftMatrix _)ᴴ = 1
  exact phaseShiftMatrix_mul_conjTranspose _

/-- Exact diagonal-cascade identity (Appendix B eq. (39)):
$\overline{\mathbf{\Theta}}^{(L)} \mathbf{F}_k^{(L)} \cdots \overline{\mathbf{\Theta}}^{(1)}
\mathbf{F}_k^{(1)} \overline{\mathbf{\Theta}}^{(0)} \mathbf{F}_k^{(0)} =
\mathbf{\Xi}_k \mathbf{F}_k^{(0)}$ when $\beta_{n_2,n_1}^{(l)} = \delta_{n_2,n_1}$. -/
theorem appendixB_beamformer {L N M : ℕ} (geom : SimGeometry L N M)
    (lam : ℝ) (θBar : Fin (L + 1) → Fin N → ℝ) :
    holographicBeamformer (inputLayerChannel geom lam)
        (fun l ↦ interLayerChannel geom
          (fun _ n₂ n₁ ↦ if n₂ = n₁ then (1 : ℝ) else 0) lam l)
        (fun l ↦ phaseShiftMatrix (θBar l)) =
      appendixB_diagChannelProduct geom lam θBar * inputLayerChannel geom lam := by
  let F0 := inputLayerChannel geom lam
  let F : Fin L → Matrix (Fin N) (Fin N) ℂ := fun l ↦
    interLayerChannel geom (fun _ n₂ n₁ ↦ if n₂ = n₁ then (1 : ℝ) else 0) lam l
  let Θ := fun l ↦ phaseShiftMatrix (θBar l)
  have hprefix : ∀ (l : ℕ) (hl : l ≤ L),
      simCascadePrefix F0 F Θ l hl =
        (Matrix.diagonal fun n ↦ Complex.exp (Complex.I *
          (((θBar 0 n + ∑ j : Fin l, (θBar ⟨(j : ℕ) + 1, by omega⟩ n -
            2 * Real.pi / lam *
              ‖geom.elemPos ⟨(j : ℕ) + 1, by omega⟩ n -
                geom.elemPos ⟨(j : ℕ), by omega⟩ n‖)) : ℝ) : ℂ))) * F0 := by
    intro l
    induction l with
    | zero =>
        intro hl
        simp [simCascadePrefix_zero, Θ, phaseShiftMatrix_def]
    | succ l ih =>
        intro hl
        rw [simCascadePrefix_succ, ih (Nat.le_of_lt hl)]
        have hF : F ⟨l, hl⟩ = Matrix.diagonal (fun n ↦ Complex.exp (-Complex.I *
            (2 * Real.pi / lam *
              ‖geom.elemPos ⟨l + 1, Nat.lt_succ_of_le hl⟩ n -
                geom.elemPos ⟨l, Nat.lt_succ_of_le (Nat.le_of_lt hl)⟩ n‖))) :=
          interLayerChannel_eq_diagonal_of_kronecker geom lam ⟨l, hl⟩
        rw [hF, show Θ ⟨l + 1, Nat.lt_succ_of_le hl⟩ =
          phaseShiftMatrix (θBar ⟨l + 1, Nat.lt_succ_of_le hl⟩) from rfl,
          phaseShiftMatrix_def, ← Matrix.mul_assoc,
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 2
        ext n
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [Fin.sum_univ_castSucc]
        push_cast
        simp only [Fin.val_castSucc]
        ring
  rw [holographicBeamformer_def, hprefix L le_rfl, appendixB_diagChannelProduct_def]
  rfl

/-- **Appendix B eq. (40)**: when $\beta_{n_2, n_1}^{(l)} = \delta_{n_2, n_1}$, the deterministic
mean channel equals $\overline{\mathbf{h}}_u^{(k)} = \xi^{L+1}
(\mathbf{\Xi}_k \mathbf{F}_k^{(0)})^{\mathrm{H}} \mathbf{g}_u^{(k)}$
(whose conjugate transpose is $\xi^{L+1} \mathbf{g}_u^{(k)\mathrm{H}}
\mathbf{\Xi}_k \mathbf{F}_k^{(0)}$). -/
theorem appendixB_mean {L N M : ℕ} (ξ : ℝ) (geom : SimGeometry L N M)
    (lam : ℝ) (θBar : Fin (L + 1) → Fin N → ℝ) (g : Fin N → ℂ) :
    detBasebandChannelVec ξ (inputLayerChannel geom lam)
        (fun l ↦ interLayerChannel geom
          (fun _ n₂ n₁ ↦ if n₂ = n₁ then (1 : ℝ) else 0) lam l)
        (fun l ↦ phaseShiftMatrix (θBar l)) g =
      ((ξ ^ (L + 1) : ℝ) : ℂ) •
        ((appendixB_diagChannelProduct geom lam θBar * inputLayerChannel geom lam)ᴴ *ᵥ g) := by
  rw [detBasebandChannelVec_def, basebandChannelVec_def, appendixB_beamformer]

private lemma diag_conjTranspose_mul_diag {N : ℕ} (d : Fin N → ℂ)
    (hd : ∀ n, ‖d n‖ = 1) (P : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.diagonal d)ᴴ * (P ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) * Matrix.diagonal d =
      P ⊙ (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hsq1 : ∀ n, star (d n) * d n = 1 := by
    intro n
    have h : ‖d n‖ ^ 2 = 1 := by rw [hd n, one_pow]
    rw [← Complex.normSq_eq_norm_sq] at h
    have hc : ((Complex.normSq (d n) : ℝ) : ℂ) = 1 := by exact_mod_cast h
    rwa [Complex.normSq_eq_conj_mul_self] at hc
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.mul_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply,
      Matrix.hadamard_apply, Matrix.one_apply_eq, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
    calc star (d i) * P i i * d i = P i i * (star (d i) * d i) := by ring
      _ = P i i := by rw [hsq1 i, mul_one]
  · simp [Matrix.diagonal_conjTranspose, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.hadamard_apply, hij]

private lemma diag_conjTranspose_mul_hadamard_one {N : ℕ} (d : Fin N → ℂ)
    (P : Matrix (Fin N) (Fin N) ℂ) (hd : ∀ n, ‖d n‖ = 1) :
    ((Matrix.diagonal d)ᴴ * P * Matrix.diagonal d) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ) =
      P ⊙ (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hsq1 : ∀ n, star (d n) * d n = 1 := by
    intro n
    have h : ‖d n‖ ^ 2 = 1 := by rw [hd n, one_pow]
    rw [← Complex.normSq_eq_norm_sq] at h
    have hc : ((Complex.normSq (d n) : ℝ) : ℂ) = 1 := by exact_mod_cast h
    rwa [Complex.normSq_eq_conj_mul_self] at hc
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.hadamard_apply, Matrix.one_apply_eq, mul_one, Matrix.mul_apply,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc star (d i) * P i i * d i = P i i * (star (d i) * d i) := by ring
      _ = P i i := by rw [hsq1 i, mul_one]
  · simp [Matrix.hadamard_apply, Matrix.one_apply_ne hij]

/-- **Appendix B eq. (41)**: when $\beta_{n_2, n_1}^{(l)} = \delta_{n_2, n_1}$, the channel
error covariance matrix collapses to
$\mathbf{C}_{\widetilde{\mathbf{h}}_u^{(k)} \widetilde{\mathbf{h}}_u^{(k)}} =
(1 - \xi^{2(L+1)}) \mathbf{F}_k^{(0)\mathrm{H}}
((\mathbf{g}_u^{(k)} \mathbf{g}_u^{(k)\mathrm{H}}) \odot \mathbf{I}_N)
\mathbf{F}_k^{(0)}$. -/
theorem appendixB_cov {L N M : ℕ} (ξ : ℝ) (geom : SimGeometry L N M)
    (lam : ℝ) (θBar : Fin (L + 1) → Fin N → ℝ) (g : Fin N → ℂ) :
    basebandChannelCov ξ (inputLayerChannel geom lam)
        (fun l ↦ interLayerChannel geom
          (fun _ n₂ n₁ ↦ if n₂ = n₁ then (1 : ℝ) else 0) lam l)
        (fun l ↦ phaseShiftMatrix (θBar l)) g =
      ((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
        ((inputLayerChannel geom lam)ᴴ *
          ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) *
          inputLayerChannel geom lam) := by
  let F0 := inputLayerChannel geom lam
  let F : Fin L → Matrix (Fin N) (Fin N) ℂ := fun l ↦
    interLayerChannel geom (fun _ n₂ n₁ ↦ if n₂ = n₁ then (1 : ℝ) else 0) lam l
  let Θ := fun l ↦ phaseShiftMatrix (θBar l)
  let D : Fin L → Matrix (Fin N) (Fin N) ℂ := fun l ↦
    Matrix.diagonal fun n ↦ Complex.exp (-Complex.I *
      (2 * Real.pi / lam * ‖geom.elemPos l.succ n - geom.elemPos l.castSucc n‖))
  have hF : ∀ l : Fin L, F l = D l := fun l ↦
    interLayerChannel_eq_diagonal_of_kronecker geom lam l
  have hD_unit : ∀ (l : Fin L) (n : Fin N), ‖Complex.exp (-Complex.I *
      (2 * Real.pi / lam * ‖geom.elemPos l.succ n - geom.elemPos l.castSucc n‖))‖ = 1 := by
    intro l n
    rw [show -Complex.I * (2 * Real.pi / lam *
        (‖geom.elemPos l.succ n - geom.elemPos l.castSucc n‖ : ℂ)) =
        ((-(2 * Real.pi / lam * ‖geom.elemPos l.succ n - geom.elemPos l.castSucc n‖) : ℝ) : ℂ) *
          Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hΘ_unit : ∀ (l : Fin (L + 1)) (n : Fin N), ‖Complex.exp (Complex.I * (θBar l n : ℂ))‖ = 1 :=
    fun l n ↦ norm_exp_I_mul_ofReal (θBar l n)
  let diagProd : (k : ℕ) → k ≤ L → Fin N → ℂ := fun k hk n ↦
    Complex.exp (Complex.I * (((θBar ⟨L - k, by omega⟩ n +
      ∑ j ∈ Finset.Ico (L - k) L,
        (if hj : j < L then
          θBar ⟨j + 1, Nat.succ_lt_succ hj⟩ n -
            2 * Real.pi / lam *
              ‖geom.elemPos ⟨j + 1, Nat.succ_lt_succ hj⟩ n -
                geom.elemPos ⟨j, Nat.lt_succ_of_lt hj⟩ n‖
        else 0)) : ℝ) : ℂ))
  have hdiagProd_unit : ∀ (k : ℕ) (hk : k ≤ L) (n : Fin N), ‖diagProd k hk n‖ = 1 := by
    intro k hk n
    exact norm_exp_I_mul_ofReal _
  have hdiagProd_zero : ∀ (hk : 0 ≤ L),
      diagProd 0 hk = fun n ↦ Complex.exp (Complex.I * (θBar ⟨L, Nat.lt_succ_self L⟩ n : ℂ)) := by
    intro hk
    funext n
    simp only [diagProd, Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
  have hdiagProd_succ : ∀ (k : ℕ) (hk : k + 1 ≤ L) (n : Fin N),
      let lF : Fin L := ⟨L - (k + 1), by omega⟩
      let lΘ : Fin (L + 1) := ⟨L - (k + 1), by omega⟩
      diagProd (k + 1) hk n = diagProd k (Nat.le_of_lt hk) n *
        Complex.exp (-Complex.I *
          (2 * Real.pi / lam * ‖geom.elemPos lF.succ n - geom.elemPos lF.castSucc n‖)) *
        Complex.exp (Complex.I * (θBar lΘ n : ℂ)) := by
    intro k hk n lF lΘ
    have hIco : Finset.Ico (L - (k + 1)) L =
        insert (L - (k + 1)) (Finset.Ico (L - k) L) := by
      have hsucc : L - (k + 1) + 1 = L - k := by omega
      rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega), hsucc]
    have hnotmem : L - (k + 1) ∉ Finset.Ico (L - k) L := by
      simp only [Finset.mem_Ico]
      omega
    dsimp [diagProd]
    rw [hIco, Finset.sum_insert hnotmem, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hlt : L - (k + 1) < L := by omega
    simp only [hlt, ↓reduceDIte]
    have heq_idx : (⟨L - (k + 1) + 1, Nat.succ_lt_succ hlt⟩ : Fin (L + 1)) =
        ⟨L - k, by omega⟩ := by
      ext
      dsimp
      omega
    have hsucc_eq : (⟨L - (k + 1), hlt⟩ : Fin L).succ = ⟨L - k, by omega⟩ := by
      ext
      simp only [Fin.val_succ]
      omega
    have hcast_eq : (⟨L - (k + 1), hlt⟩ : Fin L).castSucc =
        ⟨L - (k + 1), Nat.lt_succ_of_lt hlt⟩ := rfl
    rw [heq_idx, hsucc_eq, hcast_eq]
    push_cast
    ring
  have hstep : ∀ (d : Fin N → ℂ) (α : ℝ) (P : Matrix (Fin N) (Fin N) ℂ),
      (∀ n, ‖d n‖ = 1) →
      phaseNoiseStep ξ (Matrix.diagonal d)
          (((α : ℝ) : ℂ) • P + ((1 - α : ℝ) : ℂ) •
            ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ))) =
        ((ξ ^ 2 * α : ℝ) : ℂ) • ((Matrix.diagonal d)ᴴ * P * Matrix.diagonal d) +
          ((1 - ξ ^ 2 * α : ℝ) : ℂ) •
            ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) -
          ((1 - ξ ^ 2 : ℝ) : ℂ) • ((α : ℝ) : ℂ) •
            (((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) -
              (P ⊙ (1 : Matrix (Fin N) (Fin N) ℂ))) := by
    intro d α P hd
    rw [phaseNoiseStep_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, diag_conjTranspose_mul_diag d hd]
    have hhad : (((α : ℝ) : ℂ) • P + ((1 - α : ℝ) : ℂ) •
          ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ))) ⊙
          (1 : Matrix (Fin N) (Fin N) ℂ) =
        ((α : ℝ) : ℂ) • (P ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) +
          ((1 - α : ℝ) : ℂ) •
            ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.hadamard_apply]
      · simp [Matrix.hadamard_apply, hij]
    rw [hhad]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hΦ : ∀ (k : ℕ) (hk : k ≤ L),
      channelNoiseMatrixAux ξ F Θ g k hk =
        ((ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
          ((Matrix.diagonal (diagProd k hk))ᴴ * Matrix.vecMulVec g (star g) *
            Matrix.diagonal (diagProd k hk)) +
        ((1 - ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
          ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    intro k
    induction k with
    | zero =>
        intro hk
        rw [show channelNoiseMatrixAux ξ F Θ g 0 hk =
            phaseNoiseStep ξ (Θ ⟨L, Nat.lt_succ_self L⟩) (Matrix.vecMulVec g (star g)) from rfl,
          phaseNoiseStep_def, show Θ ⟨L, Nat.lt_succ_self L⟩ =
          phaseShiftMatrix (θBar ⟨L, Nat.lt_succ_self L⟩) from rfl, phaseShiftMatrix_def,
          hdiagProd_zero hk]
    | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_lt hk)
        let lF : Fin L := ⟨L - (k + 1), by omega⟩
        let lΘ : Fin (L + 1) := ⟨L - (k + 1), by omega⟩
        let fVec : Fin N → ℂ := fun n ↦ Complex.exp (-Complex.I *
          (2 * Real.pi / lam * ‖geom.elemPos lF.succ n - geom.elemPos lF.castSucc n‖))
        let θVec : Fin N → ℂ := fun n ↦ Complex.exp (Complex.I * (θBar lΘ n : ℂ))
        have hf_eq : F lF = Matrix.diagonal fVec := hF lF
        have hθ_eq : Θ lΘ = Matrix.diagonal θVec := rfl
        have hconj_F : (Matrix.diagonal fVec)ᴴ *
              (((ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
                  ((Matrix.diagonal (diagProd k (Nat.le_of_lt hk)))ᴴ * Matrix.vecMulVec g (star g) *
                    Matrix.diagonal (diagProd k (Nat.le_of_lt hk))) +
                ((1 - ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
                  ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ))) *
              Matrix.diagonal fVec =
            ((ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
                ((Matrix.diagonal (fun n ↦ diagProd k (Nat.le_of_lt hk) n * fVec n))ᴴ *
                  Matrix.vecMulVec g (star g) *
                  Matrix.diagonal (fun n ↦ diagProd k (Nat.le_of_lt hk) n * fVec n)) +
              ((1 - ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
                ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, diag_conjTranspose_mul_diag fVec (hD_unit lF)]
          congr 2
          rw [show Matrix.diagonal (fun n ↦ diagProd k (Nat.le_of_lt hk) n * fVec n) =
              Matrix.diagonal (diagProd k (Nat.le_of_lt hk)) * Matrix.diagonal fVec by
            rw [Matrix.diagonal_mul_diagonal], Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        have hstep_k := hstep θVec (ξ ^ (2 * (k + 1)))
          ((Matrix.diagonal (fun n ↦ diagProd k (Nat.le_of_lt hk) n * fVec n))ᴴ *
            Matrix.vecMulVec g (star g) *
            Matrix.diagonal (fun n ↦ diagProd k (Nat.le_of_lt hk) n * fVec n)) (hΘ_unit lΘ)
        have hpow_succ : ξ ^ 2 * ξ ^ (2 * (k + 1)) = ξ ^ (2 * (k + 1 + 1)) := by
          rw [← pow_add]
          congr 1
          omega
        have hhad_g : ((Matrix.diagonal (fun n ↦ diagProd k (Nat.le_of_lt hk) n * fVec n))ᴴ *
              Matrix.vecMulVec g (star g) *
              Matrix.diagonal (fun n ↦ diagProd k (Nat.le_of_lt hk) n * fVec n)) ⊙
              (1 : Matrix (Fin N) (Fin N) ℂ) =
            (Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ) :=
          diag_conjTranspose_mul_hadamard_one _ (Matrix.vecMulVec g (star g)) fun n ↦ by
            rw [norm_mul, hdiagProd_unit k (Nat.le_of_lt hk) n, hD_unit lF n, mul_one]
        have hconj_θ : (Matrix.diagonal θVec)ᴴ *
              ((Matrix.diagonal (fun n ↦ diagProd k (Nat.le_of_lt hk) n * fVec n))ᴴ *
                Matrix.vecMulVec g (star g) *
                Matrix.diagonal (fun n ↦ diagProd k (Nat.le_of_lt hk) n * fVec n)) *
              Matrix.diagonal θVec =
            (Matrix.diagonal (diagProd (k + 1) hk))ᴴ * Matrix.vecMulVec g (star g) *
              Matrix.diagonal (diagProd (k + 1) hk) := by
          have hd' : Matrix.diagonal (diagProd (k + 1) hk) =
              Matrix.diagonal (fun n ↦ diagProd k (Nat.le_of_lt hk) n * fVec n) *
                Matrix.diagonal θVec := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1
            ext n
            exact hdiagProd_succ k hk n
          rw [hd', Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        change phaseNoiseStep ξ (Θ lΘ)
            ((F lF)ᴴ * channelNoiseMatrixAux ξ F Θ g k (Nat.le_of_lt hk) * F lF) = _
        rw [hprev, hf_eq, hconj_F, hθ_eq, hstep_k, hhad_g, hconj_θ, hpow_succ, sub_self, smul_zero,
          smul_zero, sub_zero]
  have hdiag_eq_Ξ : Matrix.diagonal (diagProd L le_rfl) =
      appendixB_diagChannelProduct geom lam θBar := by
    rw [appendixB_diagChannelProduct_def]
    congr 1
    ext n
    dsimp [diagProd]
    congr 2
    have hidx0 : (⟨L - L, by omega⟩ : Fin (L + 1)) = 0 := Fin.ext (Nat.sub_self L)
    rw [hidx0]
    congr 1
    have hsum_eq : (∑ j ∈ Finset.Ico (L - L) L,
        (if hj : j < L then
          θBar ⟨j + 1, Nat.succ_lt_succ hj⟩ n -
            2 * Real.pi / lam *
              ‖geom.elemPos ⟨j + 1, Nat.succ_lt_succ hj⟩ n -
                geom.elemPos ⟨j, Nat.lt_succ_of_lt hj⟩ n‖
        else 0)) =
        ∑ l : Fin L, (θBar l.succ n -
          2 * Real.pi / lam * ‖geom.elemPos l.succ n - geom.elemPos l.castSucc n‖) := by
      rw [Nat.sub_self, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [l.isLt, ↓reduceDIte]
      rfl
    rw [hsum_eq]
  have h0 := hΦ L le_rfl
  rw [hdiag_eq_Ξ] at h0
  have hcm : channelNoiseMatrix ξ F Θ g ⟨0, Nat.zero_lt_succ L⟩ =
      channelNoiseMatrixAux ξ F Θ g L le_rfl := by
    rw [channelNoiseMatrix_def]
    rfl
  have heq_beam : (holographicBeamformer F0 F Θ)ᴴ * Matrix.vecMulVec g (star g) *
        holographicBeamformer F0 F Θ =
      F0ᴴ * ((appendixB_diagChannelProduct geom lam θBar)ᴴ * Matrix.vecMulVec g (star g) *
        appendixB_diagChannelProduct geom lam θBar) * F0 := by
    rw [appendixB_beamformer, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  rw [basebandChannelCov_eq, hcm, h0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, heq_beam]
  have hsub :
      (((ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
          (F0ᴴ * ((appendixB_diagChannelProduct geom lam θBar)ᴴ * Matrix.vecMulVec g (star g) *
            appendixB_diagChannelProduct geom lam θBar) * F0) +
        ((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
          (F0ᴴ * (Matrix.vecMulVec g (star g) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) * F0)) -
      ((ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
          (F0ᴴ * ((appendixB_diagChannelProduct geom lam θBar)ᴴ * Matrix.vecMulVec g (star g) *
            appendixB_diagChannelProduct geom lam θBar) * F0) =
      ((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
        (F0ᴴ * (Matrix.vecMulVec g (star g) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) * F0) := by
    abel
  rw [hsub]

/-- Interference-plus-phase-error covariance matrix in the zero-spacing limit $d_l \to 0^+$
appearing inside the inverse of Theorem 3 (eq. (32)):
$$(1 - \xi^{2(L+1)}) \sum_{u'=1}^U \rho_{u'}^{(k)} \mathbf{S}^{(k)\mathrm{H}}
\mathbf{F}_k^{(0)\mathrm{H}} ((\mathbf{g}_{u'}^{(k)} \mathbf{g}_{u'}^{(k)\mathrm{H}}) \odot
\mathbf{I}_N) \mathbf{F}_k^{(0)} \mathbf{S}^{(k)} +
\xi^{2(L+1)} \sum_{u' \neq u} \rho_{u'}^{(k)} \mathbf{S}^{(k)\mathrm{H}}
\mathbf{F}_k^{(0)\mathrm{H}} \mathbf{\Xi}_k^{\mathrm{H}} \mathbf{g}_{u'}^{(k)}
\mathbf{g}_{u'}^{(k)\mathrm{H}} \mathbf{\Xi}_k \mathbf{F}_k^{(0)} \mathbf{S}^{(k)}.$$ -/
noncomputable def zeroSpacingInterferenceCov {U L N M : ℕ} (ξ : ℝ)
    (geom : SimGeometry L N M) (lam : ℝ) (θBar : Fin (L + 1) → Fin N → ℝ)
    (g : Fin U → Fin N → ℂ) (S : Matrix (Fin M) (Fin M) ℂ) (ρ : Fin U → ℝ) (u : Fin U) :
    Matrix (Fin M) (Fin M) ℂ :=
  let F0 := inputLayerChannel geom lam
  let Ξ := appendixB_diagChannelProduct geom lam θBar
  ∑ u' : Fin U, (((1 - ξ ^ (2 * (L + 1))) * ρ u' : ℝ) : ℂ) •
      (Sᴴ * (F0ᴴ * ((Matrix.vecMulVec (g u') (star (g u'))) ⊙
        (1 : Matrix (Fin N) (Fin N) ℂ)) * F0) * S) +
    ∑ u' ∈ Finset.univ.erase u, ((ξ ^ (2 * (L + 1)) * ρ u' : ℝ) : ℂ) •
      (Sᴴ * (F0ᴴ * (Ξᴴ * Matrix.vecMulVec (g u') (star (g u')) * Ξ) * F0) * S)

lemma zeroSpacingInterferenceCov_def {U L N M : ℕ} (ξ : ℝ)
    (geom : SimGeometry L N M) (lam : ℝ) (θBar : Fin (L + 1) → Fin N → ℝ)
    (g : Fin U → Fin N → ℂ) (S : Matrix (Fin M) (Fin M) ℂ) (ρ : Fin U → ℝ) (u : Fin U) :
    zeroSpacingInterferenceCov ξ geom lam θBar g S ρ u =
      let F0 := inputLayerChannel geom lam
      let Ξ := appendixB_diagChannelProduct geom lam θBar
      ∑ u' : Fin U, (((1 - ξ ^ (2 * (L + 1))) * ρ u' : ℝ) : ℂ) •
          (Sᴴ * (F0ᴴ * ((Matrix.vecMulVec (g u') (star (g u'))) ⊙
            (1 : Matrix (Fin N) (Fin N) ℂ)) * F0) * S) +
        ∑ u' ∈ Finset.univ.erase u, ((ξ ^ (2 * (L + 1)) * ρ u' : ℝ) : ℂ) •
          (Sᴴ * (F0ᴴ * (Ξᴴ * Matrix.vecMulVec (g u') (star (g u')) * Ξ) * F0) * S) := rfl

private lemma interferenceCovMatrix_zeroSpacing_eq {U L N M : ℕ} (ξ : ℝ)
    (geom : SimGeometry L N M) (lam : ℝ) (θBar : Fin (L + 1) → Fin N → ℝ)
    (g : Fin U → Fin N → ℂ) (S : Matrix (Fin M) (Fin M) ℂ) (ρ : Fin U → ℝ) (u : Fin U) :
    let F0 := inputLayerChannel geom lam
    let F := fun l ↦ interLayerChannel geom
      (fun _ n₂ n₁ ↦ if n₂ = n₁ then (1 : ℝ) else 0) lam l
    let Θ := fun l ↦ phaseShiftMatrix (θBar l)
    interferenceCovMatrix
        (fun u' ↦ detBasebandChannelVec ξ F0 F Θ (g u'))
        (fun u' ↦ basebandChannelCov ξ F0 F Θ (g u')) S ρ u =
      zeroSpacingInterferenceCov ξ geom lam θBar g S ρ u := by
  intro F0 F Θ
  rw [interferenceCovMatrix_def, zeroSpacingInterferenceCov_def]
  have hC : ∀ u', basebandChannelCov ξ F0 F Θ (g u') =
      ((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
        (F0ᴴ * ((Matrix.vecMulVec (g u') (star (g u'))) ⊙
          (1 : Matrix (Fin N) (Fin N) ℂ)) * F0) :=
    fun u' ↦ appendixB_cov ξ geom lam θBar (g u')
  have hh : ∀ u',
      Matrix.vecMulVec (detBasebandChannelVec ξ F0 F Θ (g u'))
          (star (detBasebandChannelVec ξ F0 F Θ (g u'))) =
        ((ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
          (F0ᴴ * ((appendixB_diagChannelProduct geom lam θBar)ᴴ *
            Matrix.vecMulVec (g u') (star (g u')) *
            appendixB_diagChannelProduct geom lam θBar) * F0) := by
    intro u'
    have heq := basebandChannelCov_eq ξ F0 F Θ (g u')
    rw [basebandChannelCov_def] at heq
    have hvec :
        Matrix.vecMulVec (detBasebandChannelVec ξ F0 F Θ (g u'))
            (star (detBasebandChannelVec ξ F0 F Θ (g u'))) =
          ((ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
            ((holographicBeamformer F0 F Θ)ᴴ * Matrix.vecMulVec (g u') (star (g u')) *
              holographicBeamformer F0 F Θ) := by
      have hsub := congrArg (fun M ↦ F0ᴴ * channelNoiseMatrix ξ F Θ (g u')
          ⟨0, Nat.zero_lt_succ L⟩ * F0 - M) heq
      simpa using hsub
    rw [hvec, appendixB_beamformer, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  simp_rw [hC, hh]
  let A : Fin U → Matrix (Fin M) (Fin M) ℂ := fun u' ↦
    Sᴴ * (F0ᴴ * ((Matrix.vecMulVec (g u') (star (g u'))) ⊙
      (1 : Matrix (Fin N) (Fin N) ℂ)) * F0) * S
  let B : Fin U → Matrix (Fin M) (Fin M) ℂ := fun u' ↦
    Sᴴ * (F0ᴴ * ((appendixB_diagChannelProduct geom lam θBar)ᴴ *
      Matrix.vecMulVec (g u') (star (g u')) * appendixB_diagChannelProduct geom lam θBar) * F0) * S
  have h1 : ((ρ u : ℝ) : ℂ) •
        (Sᴴ * (((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
          (F0ᴴ * ((Matrix.vecMulVec (g u) (star (g u))) ⊙
            (1 : Matrix (Fin N) (Fin N) ℂ)) * F0)) * S) =
      (((1 - ξ ^ (2 * (L + 1))) * ρ u : ℝ) : ℂ) • A u := by
    change ((ρ u : ℝ) : ℂ) • (Sᴴ * (((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
          (F0ᴴ * ((Matrix.vecMulVec (g u) (star (g u))) ⊙
            (1 : Matrix (Fin N) (Fin N) ℂ)) * F0)) * S) =
      (((1 - ξ ^ (2 * (L + 1))) * ρ u : ℝ) : ℂ) •
        (Sᴴ * (F0ᴴ * ((Matrix.vecMulVec (g u) (star (g u))) ⊙
          (1 : Matrix (Fin N) (Fin N) ℂ)) * F0) * S)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    push_cast
    ring
  have h2 : ∑ u' ∈ Finset.univ.erase u,
        ((ρ u' : ℝ) : ℂ) • (Sᴴ *
          (((ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
              (F0ᴴ * ((appendixB_diagChannelProduct geom lam θBar)ᴴ *
                Matrix.vecMulVec (g u') (star (g u')) *
                appendixB_diagChannelProduct geom lam θBar) * F0) +
            ((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
              (F0ᴴ * ((Matrix.vecMulVec (g u') (star (g u'))) ⊙
                (1 : Matrix (Fin N) (Fin N) ℂ)) * F0)) * S) =
      (∑ u' ∈ Finset.univ.erase u, (((1 - ξ ^ (2 * (L + 1))) * ρ u' : ℝ) : ℂ) • A u') +
      (∑ u' ∈ Finset.univ.erase u, ((ξ ^ (2 * (L + 1)) * ρ u' : ℝ) : ℂ) • B u') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, smul_smul]
    push_cast
    rw [add_comm]
    congr 2
    · ring
    · ring
  rw [h1, h2, ← add_assoc]
  have hsumA : (((1 - ξ ^ (2 * (L + 1))) * ρ u : ℝ) : ℂ) • A u +
      ∑ u' ∈ Finset.univ.erase u, (((1 - ξ ^ (2 * (L + 1))) * ρ u' : ℝ) : ℂ) • A u' =
      ∑ u' : Fin U, (((1 - ξ ^ (2 * (L + 1))) * ρ u' : ℝ) : ℂ) • A u' :=
    Finset.add_sum_erase Finset.univ
      (fun u' ↦ (((1 - ξ ^ (2 * (L + 1))) * ρ u' : ℝ) : ℂ) • A u') (Finset.mem_univ u)
  rw [hsumA]

/-- Achievable zero-spacing limit sum-rate $R^{(d \to 0)}$ of Theorem 3 (eq. (32)). -/
noncomputable def zeroSpacingSumRate {K U L N M : ℕ} (ξ : ℝ)
    (geom : SimGeometry L N M) (lam : Fin K → ℝ) (θBar : Fin (L + 1) → Fin N → ℝ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin K → Fin U → ℝ) (σwSq : ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ∑ u : Fin U,
    Real.logb 2 (1 + ξ ^ (2 * (L + 1)) * ρ k u * Complex.re
      ((star (g k u) ᵥ* (appendixB_diagChannelProduct geom (lam k) θBar *
          inputLayerChannel geom (lam k))) ⬝ᵥ
        (S k *ᵥ ((zeroSpacingInterferenceCov ξ geom (lam k) θBar (g k) (S k) (ρ k) u +
            ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
          ((S k)ᴴ *ᵥ ((appendixB_diagChannelProduct geom (lam k) θBar *
            inputLayerChannel geom (lam k))ᴴ *ᵥ (g k u)))))))

lemma zeroSpacingSumRate_def {K U L N M : ℕ} (ξ : ℝ)
    (geom : SimGeometry L N M) (lam : Fin K → ℝ) (θBar : Fin (L + 1) → Fin N → ℝ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin K → Fin U → ℝ) (σwSq : ℝ) :
    zeroSpacingSumRate ξ geom lam θBar g S ρ σwSq =
      (1 / (K : ℝ)) * ∑ k : Fin K, ∑ u : Fin U,
        Real.logb 2 (1 + ξ ^ (2 * (L + 1)) * ρ k u * Complex.re
          ((star (g k u) ᵥ* (appendixB_diagChannelProduct geom (lam k) θBar *
              inputLayerChannel geom (lam k))) ⬝ᵥ
            (S k *ᵥ ((zeroSpacingInterferenceCov ξ geom (lam k) θBar (g k) (S k) (ρ k) u +
                ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
              ((S k)ᴴ *ᵥ ((appendixB_diagChannelProduct geom (lam k) θBar *
                inputLayerChannel geom (lam k))ᴴ *ᵥ (g k u))))))) := rfl

/-- **Theorem 3 (Zero Inter-Layer Spacing Exact Rate Formula, eqs. (32)–(33))**:
when the inter-layer power gain takes its zero-spacing Kronecker limit
$\beta_{n_2, n_1}^{(l)} = \delta_{n_2, n_1}$, the MMSE achievable sum-rate
$\sum_{u=1}^U R_u$ equals `zeroSpacingSumRate`. -/
theorem theorem3_zeroSpacing_rate {K U L N M : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (geom : SimGeometry L N M) (lam : Fin K → ℝ) (θBar : Fin (L + 1) → Fin N → ℝ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {ρ : Fin K → Fin U → ℝ} (hρ : ∀ k u, 0 ≤ ρ k u)
    {σwSq : ℝ} (hσ : 0 < σwSq) :
    ∑ u : Fin U, avgUserSpectralEfficiency ξ (fun k ↦ inputLayerChannel geom (lam k))
        (fun k l ↦ interLayerChannel geom
          (fun _ n₂ n₁ ↦ if n₂ = n₁ then (1 : ℝ) else 0) (lam k) l)
        (fun l ↦ phaseShiftMatrix (θBar l)) g S ρ σwSq u =
      zeroSpacingSumRate ξ geom lam θBar g S ρ σwSq := by
  have hterm : ∀ u : Fin U,
      avgUserSpectralEfficiency ξ (fun k ↦ inputLayerChannel geom (lam k))
          (fun k l ↦ interLayerChannel geom
            (fun _ n₂ n₁ ↦ if n₂ = n₁ then (1 : ℝ) else 0) (lam k) l)
          (fun l ↦ phaseShiftMatrix (θBar l)) g S ρ σwSq u =
        (1 / (K : ℝ)) * ∑ k : Fin K, Real.logb 2 (1 + ξ ^ (2 * (L + 1)) * ρ k u * Complex.re
          ((star (g k u) ᵥ* (appendixB_diagChannelProduct geom (lam k) θBar *
              inputLayerChannel geom (lam k))) ⬝ᵥ
            (S k *ᵥ ((zeroSpacingInterferenceCov ξ geom (lam k) θBar (g k) (S k) (ρ k) u +
                ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
              ((S k)ᴴ *ᵥ ((appendixB_diagChannelProduct geom (lam k) θBar *
                inputLayerChannel geom (lam k))ᴴ *ᵥ (g k u))))))) := by
    intro u
    rw [avgUserSpectralEfficiency_eq hξ _ _ _ g S hρ hσ u]
    congr 1
    refine Finset.sum_congr rfl fun (k : Fin K) _ ↦ ?_
    rw [appendixB_beamformer geom (lam k) θBar,
      interferenceCovMatrix_zeroSpacing_eq ξ geom (lam k) θBar (g k) (S k) (ρ k) u]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm, zeroSpacingSumRate_def]

private lemma continuous_conjTranspose_matrix {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {A : X → Matrix (Fin n) (Fin m) ℂ} (hA : Continuous A) :
    Continuous fun x ↦ (A x)ᴴ :=
  continuous_matrix fun i j ↦ continuous_star.comp (hA.matrix_elem j i)

private lemma continuous_hadamard_one {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) ℂ} (hA : Continuous A) :
    Continuous fun x ↦ (A x) ⊙ (1 : Matrix (Fin n) (Fin n) ℂ) :=
  continuous_matrix fun i j ↦ (hA.matrix_elem i j).mul continuous_const

private lemma continuous_phaseNoiseStep {N : ℕ} (ξ : ℝ) (ΘBar : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun P : Matrix (Fin N) (Fin N) ℂ ↦ phaseNoiseStep ξ ΘBar P) := by
  simp only [phaseNoiseStep_def]
  exact (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul
    ((ξ ^ 2 : ℝ) : ℂ)).add
    ((continuous_hadamard_one continuous_id).const_smul ((1 - ξ ^ 2 : ℝ) : ℂ))

/-- **Continuous Convergence of Achievable Sum-Rate as $d_l \to 0^+$ (Theorem 3)**:
For any aligned SIM geometry with separated elements, under the half-space $2\pi$ aperture
normalization `interLayerPowerGainHalfSpace` (so $\beta_{n_2, n_1}^{(l)} \to \delta_{n_2, n_1}$),
as the common inter-layer spacing $d \to 0^+$, `Fof d k l` converges entrywise to the flat
Kronecker-diagonal inter-layer channel `Matrix.diagonal (fun _ ↦ 1)`, and the MMSE achievable
sum-rate converges continuously to the collapsed zero-spacing limit `zeroSpacingSumRate` (for a
zero-spacing geometry whose phase path lengths collapse to `0`). -/
theorem tendsto_sumRate_zeroSpacing {K U L N M : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (geom : SimGeometry L N M) (hAlign : geom.IsAligned) (hSep : geom.HasSeparatedElements)
    (lam : Fin K → ℝ) (θBar : Fin (L + 1) → Fin N → ℝ)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {ρ : Fin K → Fin U → ℝ} (hρ : ∀ k u, 0 ≤ ρ k u)
    {σwSq : ℝ} (hσ : 0 < σwSq) :
    let Fof : ℝ → Fin K → Fin L → Matrix (Fin N) (Fin N) ℂ := fun d k l ↦
      if hd : 0 < d then
        interLayerChannel (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd))
          (interLayerPowerGainHalfSpace (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd))) (lam k) l
      else
        Matrix.diagonal fun _ ↦ (1 : ℂ)
    let F0 : Fin K → Matrix (Fin N) (Fin M) ℂ := fun k ↦ inputLayerChannel geom (lam k)
    let Flim : Fin K → Fin L → Matrix (Fin N) (Fin N) ℂ := fun _ _ ↦ Matrix.diagonal fun _ ↦ 1
    Tendsto
      (fun d : ℝ ↦ ∑ u : Fin U, avgUserSpectralEfficiency ξ F0 (Fof d)
        (fun l ↦ phaseShiftMatrix (θBar l)) g S ρ σwSq u)
      (𝓝[>] 0)
      (𝓝 (∑ u : Fin U, avgUserSpectralEfficiency ξ F0 Flim
        (fun l ↦ phaseShiftMatrix (θBar l)) g S ρ σwSq u)) := by
  intro Fof F0 Flim
  have hF_tendsto : ∀ (k : Fin K) (l : Fin L),
      Tendsto (fun d : ℝ ↦ Fof d k l) (𝓝[>] 0) (𝓝 (Flim k l)) := by
    intro k l
    refine tendsto_pi_nhds.mpr fun n₂ ↦ tendsto_pi_nhds.mpr fun n₁ ↦ ?_
    have hbeta : Tendsto (fun d : ℝ ↦
        if hd : 0 < d then
          interLayerPowerGainHalfSpace (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)) l n₂ n₁
        else 0)
        (𝓝[>] 0) (𝓝 (if n₂ = n₁ then (1 : ℝ) else 0)) :=
      tendsto_interLayerPowerGainHalfSpace_nhdsGT_zero hAlign hSep l n₂ n₁
    have hsqrt : Tendsto (fun d : ℝ ↦
        Real.sqrt (if hd : 0 < d then
          interLayerPowerGainHalfSpace (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)) l n₂ n₁
        else 0))
        (𝓝[>] 0) (𝓝 (if n₂ = n₁ then (1 : ℝ) else 0)) := by
      have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hbeta
      have hlim : Real.sqrt (if n₂ = n₁ then (1 : ℝ) else 0) = if n₂ = n₁ then 1 else 0 := by
        split_ifs <;> simp
      rwa [hlim] at hc
    have hsqrt_c : Tendsto (fun d : ℝ ↦
        ((Real.sqrt (if hd : 0 < d then
          interLayerPowerGainHalfSpace (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)) l n₂ n₁
        else 0) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (if n₂ = n₁ then (1 : ℂ) else 0)) := by
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt
      have hlim : ((if n₂ = n₁ then (1 : ℝ) else 0 : ℝ) : ℂ) = if n₂ = n₁ then 1 else 0 := by
        split_ifs <;> simp
      rwa [hlim] at hc
    by_cases hne : n₂ = n₁
    · subst hne
      have hdist : Tendsto (fun d : ℝ ↦
          if hd : 0 < d then
            ‖(geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.succ n₂ -
              (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.castSucc n₂‖
          else 0) (𝓝[>] 0) (𝓝 0) := by
        have hev : (fun d : ℝ ↦
            if hd : 0 < d then
              ‖(geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.succ n₂ -
                (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.castSucc n₂‖
            else 0) =ᶠ[𝓝[>] 0] id := by
          filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
          simp only [hd, ↓reduceDIte]
          have hdist_d := SimGeometry.dist_same_elem_eq_spacing
            (geom.withSpacing_isAligned hAlign (fun _ ↦ d) (fun _ ↦ hd)) l n₂
          simpa using hdist_d
        rw [tendsto_congr' hev]
        exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hexp : Tendsto (fun d : ℝ ↦
          Complex.exp (-Complex.I * ((2 * Real.pi / lam k *
            (if hd : 0 < d then
              ‖(geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.succ n₂ -
                (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.castSucc n₂‖
            else 0) : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun r : ℝ ↦
            Complex.exp (-Complex.I * ((2 * Real.pi / lam k * r : ℝ) : ℂ))) := by fun_prop
        have hcomp := hc.continuousAt.tendsto.comp hdist
        simp only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat] at hcomp ⊢
        simpa using hcomp
      have hprod := hsqrt_c.mul hexp
      simp only [↓reduceIte, mul_one] at hprod
      have hev_eq : (fun d : ℝ ↦
          ((Real.sqrt (if hd : 0 < d then
            interLayerPowerGainHalfSpace (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)) l n₂ n₂
          else 0) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi / lam k *
            (if hd : 0 < d then
              ‖(geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.succ n₂ -
                (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.castSucc n₂‖
            else 0) : ℝ) : ℂ))) =ᶠ[𝓝[>] 0]
          (fun d : ℝ ↦ Fof d k l n₂ n₂) := by
        filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
        simp only [Fof, hd, ↓reduceDIte, interLayerChannel_apply]
        push_cast
        rfl
      rw [← tendsto_congr' hev_eq]
      have hflim : Flim k l n₂ n₂ = 1 := by simp [Flim]
      rwa [hflim]
    · have hzero : Tendsto (fun d : ℝ ↦
          ((Real.sqrt (if hd : 0 < d then
            interLayerPowerGainHalfSpace (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)) l n₂ n₁
          else 0) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi / lam k *
            (if hd : 0 < d then
              ‖(geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.succ n₂ -
                (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.castSucc n₁‖
            else 0) : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 0) := by
        simp only [hne, ↓reduceIte] at hsqrt_c
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun d ↦ ?_)
          (tendsto_zero_iff_norm_tendsto_zero.mp hsqrt_c)
        rw [norm_mul, show -Complex.I * ((2 * Real.pi / lam k *
            (if hd : 0 < d then
              ‖(geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.succ n₂ -
                (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.castSucc n₁‖
            else 0) : ℝ) : ℂ) =
            ((-(2 * Real.pi / lam k *
              (if hd : 0 < d then
                ‖(geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.succ n₂ -
                  (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.castSucc n₁‖
              else 0)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hev_zero : (fun d : ℝ ↦
          ((Real.sqrt (if hd : 0 < d then
            interLayerPowerGainHalfSpace (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)) l n₂ n₁
          else 0) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi / lam k *
            (if hd : 0 < d then
              ‖(geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.succ n₂ -
                (geom.withSpacing (fun _ ↦ d) (fun _ ↦ hd)).elemPos l.castSucc n₁‖
            else 0) : ℝ) : ℂ))) =ᶠ[𝓝[>] 0]
          (fun d : ℝ ↦ Fof d k l n₂ n₁) := by
        filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
        simp only [Fof, hd, ↓reduceDIte, interLayerChannel_apply]
        push_cast
        rfl
      rw [← tendsto_congr' hev_zero]
      have hflim : Flim k l n₂ n₁ = 0 := by simp [Flim, hne]
      rwa [hflim]
  have hbeam_cont : ∀ (k : Fin K) (l : ℕ) (hl : l ≤ L),
      Continuous (fun Fs : Fin L → Matrix (Fin N) (Fin N) ℂ ↦
        simCascadePrefix (F0 k) Fs (fun j ↦ phaseShiftMatrix (θBar j)) l hl) := by
    intro k l
    induction l with
    | zero =>
        intro hl
        simp only [simCascadePrefix_zero]
        exact continuous_const
    | succ l ih =>
        intro hl
        have hcont0 : Continuous (fun Fs : Fin L → Matrix (Fin N) (Fin N) ℂ ↦
            phaseShiftMatrix (θBar ⟨l + 1, Nat.lt_succ_of_le hl⟩) * Fs ⟨l, hl⟩) :=
          continuous_const.matrix_mul (continuous_apply (⟨l, hl⟩ : Fin L))
        have hmul : Continuous (fun Fs : Fin L → Matrix (Fin N) (Fin N) ℂ ↦
            (phaseShiftMatrix (θBar ⟨l + 1, Nat.lt_succ_of_le hl⟩) * Fs ⟨l, hl⟩) *
              simCascadePrefix (F0 k) Fs (fun j ↦ phaseShiftMatrix (θBar j)) l (Nat.le_of_lt hl)) :=
          hcont0.matrix_mul (ih (Nat.le_of_lt hl))
        simpa [simCascadePrefix_succ] using hmul
  have hΦ_cont : ∀ (k : Fin K) (u : Fin U) (j : ℕ) (hj : j ≤ L),
      Continuous (fun Fs : Fin L → Matrix (Fin N) (Fin N) ℂ ↦
        channelNoiseMatrixAux ξ Fs (fun l ↦ phaseShiftMatrix (θBar l)) (g k u) j hj) := by
    intro k u j
    induction j with
    | zero =>
        intro hj
        exact continuous_const
    | succ j ih =>
        intro hj
        have hcF : Continuous (fun Fs : Fin L → Matrix (Fin N) (Fin N) ℂ ↦
            Fs (⟨L - (j + 1), by omega⟩ : Fin L)) := continuous_apply _
        have hcP : Continuous (fun Fs : Fin L → Matrix (Fin N) (Fin N) ℂ ↦
            (Fs (⟨L - (j + 1), by omega⟩ : Fin L))ᴴ *
              channelNoiseMatrixAux ξ Fs (fun l ↦ phaseShiftMatrix (θBar l)) (g k u) j
                (Nat.le_of_lt hj) *
              Fs (⟨L - (j + 1), by omega⟩ : Fin L)) :=
          ((continuous_conjTranspose_matrix hcF).matrix_mul (ih (Nat.le_of_lt hj))).matrix_mul hcF
        exact (continuous_phaseNoiseStep ξ _).comp hcP
  have hsum_tend : ∀ u : Fin U,
      Tendsto (fun d : ℝ ↦ avgUserSpectralEfficiency ξ F0 (Fof d)
        (fun l ↦ phaseShiftMatrix (θBar l)) g S ρ σwSq u)
        (𝓝[>] 0)
        (𝓝 (avgUserSpectralEfficiency ξ F0 Flim
          (fun l ↦ phaseShiftMatrix (θBar l)) g S ρ σwSq u)) := by
    intro u
    simp only [avgUserSpectralEfficiency_def]
    refine (tendsto_finsetSum Finset.univ fun (k : Fin K) _ ↦ ?_).const_mul _
    have hFs_lim : Tendsto (fun d : ℝ ↦ Fof d k) (𝓝[>] 0) (𝓝 (Flim k)) :=
      tendsto_pi_nhds.mpr (hF_tendsto k)
    have hhBar_cont : ∀ u' : Fin U,
        Continuous (fun Fs : Fin L → Matrix (Fin N) (Fin N) ℂ ↦
          detBasebandChannelVec ξ (F0 k) Fs (fun l ↦ phaseShiftMatrix (θBar l)) (g k u')) := by
      intro u'
      have hbeam_L := continuous_conjTranspose_matrix (hbeam_cont k L le_rfl)
      have hmv : Continuous (fun Fs : Fin L → Matrix (Fin N) (Fin N) ℂ ↦
          (simCascadePrefix (F0 k) Fs (fun l ↦ phaseShiftMatrix (θBar l)) L le_rfl)ᴴ *ᵥ
            g k u') :=
        hbeam_L.matrix_mulVec continuous_const
      have hsm : Continuous (fun Fs : Fin L → Matrix (Fin N) (Fin N) ℂ ↦
          ((ξ ^ (L + 1) : ℝ) : ℂ) •
            ((simCascadePrefix (F0 k) Fs (fun l ↦ phaseShiftMatrix (θBar l)) L le_rfl)ᴴ *ᵥ
              g k u')) :=
        hmv.const_smul ((ξ ^ (L + 1) : ℝ) : ℂ)
      simpa only [detBasebandChannelVec_def, basebandChannelVec_def, holographicBeamformer_def]
        using hsm
    have hC_cont : ∀ u' : Fin U,
        Continuous (fun Fs : Fin L → Matrix (Fin N) (Fin N) ℂ ↦
          basebandChannelCov ξ (F0 k) Fs (fun l ↦ phaseShiftMatrix (θBar l)) (g k u')) := by
      intro u'
      have hcm := (((continuous_const (y := (F0 k)ᴴ)).matrix_mul
          (hΦ_cont k u' (L - 0) (Nat.sub_le L 0))).matrix_mul
        (continuous_const (y := F0 k))).sub ((hhBar_cont u').matrix_vecMulVec
        (continuous_star.comp (hhBar_cont u')))
      exact hcm
    have hQ_cont : Continuous (fun Fs : Fin L → Matrix (Fin N) (Fin N) ℂ ↦
        interferenceCovMatrix
          (fun u' ↦ detBasebandChannelVec ξ (F0 k) Fs (fun l ↦ phaseShiftMatrix (θBar l))
            (g k u'))
          (fun u' ↦ basebandChannelCov ξ (F0 k) Fs (fun l ↦ phaseShiftMatrix (θBar l))
            (g k u'))
          (S k) (ρ k) u) := by
      simp only [interferenceCovMatrix_def]
      refine (((continuous_const.matrix_mul (hC_cont u)).matrix_mul continuous_const).const_smul
        ((ρ k u : ℝ) : ℂ)).add ?_
      refine continuous_finsetSum _ fun u' _ ↦ ?_
      exact ((continuous_const.matrix_mul (((hhBar_cont u').matrix_vecMulVec
        (continuous_star.comp (hhBar_cont u'))).add (hC_cont u'))).matrix_mul
        continuous_const).const_smul ((ρ k u' : ℝ) : ℂ)
    have hQ_pos_lim : (interferenceCovMatrix
        (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Flim k) (fun l ↦ phaseShiftMatrix (θBar l))
          (g k u'))
        (fun u' ↦ basebandChannelCov ξ (F0 k) (Flim k) (fun l ↦ phaseShiftMatrix (θBar l))
          (g k u'))
        (S k) (ρ k) u).PosSemidef :=
      interferenceCovMatrix_posSemidef _ (S k) (hρ k)
        (fun u' ↦ basebandChannelCov_posSemidef hξ (F0 k) (Flim k) _ (g k u')) u
    have hM_pos_lim := interferenceCovPlusNoise_posDef hQ_pos_lim hσ
    have hMat_tend : Tendsto (fun d : ℝ ↦
        (interferenceCovMatrix
          (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Fof d k) (fun l ↦ phaseShiftMatrix (θBar l))
            (g k u'))
          (fun u' ↦ basebandChannelCov ξ (F0 k) (Fof d k) (fun l ↦ phaseShiftMatrix (θBar l))
            (g k u'))
          (S k) (ρ k) u + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹)
        (𝓝[>] 0)
        (𝓝 (interferenceCovMatrix
          (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Flim k) (fun l ↦ phaseShiftMatrix (θBar l))
            (g k u'))
          (fun u' ↦ basebandChannelCov ξ (F0 k) (Flim k) (fun l ↦ phaseShiftMatrix (θBar l))
            (g k u'))
          (S k) (ρ k) u + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹) :=
      (continuousAt_matrix_inv_of_posDef hM_pos_lim).tendsto.comp
        ((hQ_cont.continuousAt.tendsto.comp hFs_lim).add tendsto_const_nhds)
    have hsinr_eq : ∀ d : ℝ,
        userSubcarrierRate
            (detBasebandChannelVec ξ (F0 k) (Fof d k) (fun l ↦ phaseShiftMatrix (θBar l)) (g k u))
            (S k)
            (interferenceCovMatrix
              (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Fof d k) (fun l ↦ phaseShiftMatrix (θBar l))
                (g k u'))
              (fun u' ↦ basebandChannelCov ξ (F0 k) (Fof d k) (fun l ↦ phaseShiftMatrix (θBar l))
                (g k u'))
              (S k) (ρ k) u) (ρ k u) σwSq
            (mmsePrecoder
              (interferenceCovMatrix
                (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Fof d k)
                  (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
                (fun u' ↦ basebandChannelCov ξ (F0 k) (Fof d k)
                  (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
                (S k) (ρ k) u)
              σwSq (S k)
              (detBasebandChannelVec ξ (F0 k) (Fof d k)
                (fun l ↦ phaseShiftMatrix (θBar l)) (g k u))) =
          Real.logb 2 (1 + ρ k u * Complex.re
            (star (detBasebandChannelVec ξ (F0 k) (Fof d k) (fun l ↦ phaseShiftMatrix (θBar l))
                (g k u)) ⬝ᵥ
              (S k *ᵥ ((interferenceCovMatrix
                (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Fof d k)
                  (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
                (fun u' ↦ basebandChannelCov ξ (F0 k) (Fof d k)
                  (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
                (S k) (ρ k) u + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
                ((S k)ᴴ *ᵥ detBasebandChannelVec ξ (F0 k) (Fof d k)
                  (fun l ↦ phaseShiftMatrix (θBar l)) (g k u)))))) := by
      intro d
      have hQd : (interferenceCovMatrix
          (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Fof d k) (fun l ↦ phaseShiftMatrix (θBar l))
            (g k u'))
          (fun u' ↦ basebandChannelCov ξ (F0 k) (Fof d k) (fun l ↦ phaseShiftMatrix (θBar l))
            (g k u'))
          (S k) (ρ k) u).PosSemidef :=
        interferenceCovMatrix_posSemidef _ (S k) (hρ k)
          (fun u' ↦ basebandChannelCov_posSemidef hξ (F0 k) (Fof d k) _ (g k u')) u
      rw [userSubcarrierRate_def, mmsePrecoder_sinr_eq _ (S k) hQd (ρ k u) hσ]
    have hsinr_lim :
        userSubcarrierRate
            (detBasebandChannelVec ξ (F0 k) (Flim k) (fun l ↦ phaseShiftMatrix (θBar l)) (g k u))
            (S k)
            (interferenceCovMatrix
              (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Flim k) (fun l ↦ phaseShiftMatrix (θBar l))
                (g k u'))
              (fun u' ↦ basebandChannelCov ξ (F0 k) (Flim k) (fun l ↦ phaseShiftMatrix (θBar l))
                (g k u'))
              (S k) (ρ k) u) (ρ k u) σwSq
            (mmsePrecoder
              (interferenceCovMatrix
                (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Flim k)
                  (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
                (fun u' ↦ basebandChannelCov ξ (F0 k) (Flim k)
                  (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
                (S k) (ρ k) u)
              σwSq (S k)
              (detBasebandChannelVec ξ (F0 k) (Flim k)
                (fun l ↦ phaseShiftMatrix (θBar l)) (g k u))) =
          Real.logb 2 (1 + ρ k u * Complex.re
            (star (detBasebandChannelVec ξ (F0 k) (Flim k) (fun l ↦ phaseShiftMatrix (θBar l))
                (g k u)) ⬝ᵥ
              (S k *ᵥ ((interferenceCovMatrix
                (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Flim k)
                  (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
                (fun u' ↦ basebandChannelCov ξ (F0 k) (Flim k)
                  (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
                (S k) (ρ k) u + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
                ((S k)ᴴ *ᵥ detBasebandChannelVec ξ (F0 k) (Flim k)
                  (fun l ↦ phaseShiftMatrix (θBar l)) (g k u)))))) := by
      rw [userSubcarrierRate_def, mmsePrecoder_sinr_eq _ (S k) hQ_pos_lim (ρ k u) hσ]
    simp_rw [hsinr_eq]
    rw [hsinr_lim]
    have hh_tend : Tendsto (fun d : ℝ ↦
        detBasebandChannelVec ξ (F0 k) (Fof d k) (fun l ↦ phaseShiftMatrix (θBar l)) (g k u))
        (𝓝[>] 0)
        (𝓝 (detBasebandChannelVec ξ (F0 k) (Flim k)
          (fun l ↦ phaseShiftMatrix (θBar l)) (g k u))) :=
      (hhBar_cont u).continuousAt.tendsto.comp hFs_lim
    have hre_tend : Tendsto (fun d : ℝ ↦
        1 + ρ k u * Complex.re
          (star (detBasebandChannelVec ξ (F0 k) (Fof d k) (fun l ↦ phaseShiftMatrix (θBar l))
              (g k u)) ⬝ᵥ
            (S k *ᵥ ((interferenceCovMatrix
              (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Fof d k)
                (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
              (fun u' ↦ basebandChannelCov ξ (F0 k) (Fof d k)
                (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
              (S k) (ρ k) u + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
              ((S k)ᴴ *ᵥ detBasebandChannelVec ξ (F0 k) (Fof d k)
                (fun l ↦ phaseShiftMatrix (θBar l)) (g k u))))))
        (𝓝[>] 0)
        (𝓝 (1 + ρ k u * Complex.re
          (star (detBasebandChannelVec ξ (F0 k) (Flim k) (fun l ↦ phaseShiftMatrix (θBar l))
              (g k u)) ⬝ᵥ
            (S k *ᵥ ((interferenceCovMatrix
              (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Flim k)
                (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
              (fun u' ↦ basebandChannelCov ξ (F0 k) (Flim k)
                (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
              (S k) (ρ k) u + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
              ((S k)ᴴ *ᵥ detBasebandChannelVec ξ (F0 k) (Flim k)
                (fun l ↦ phaseShiftMatrix (θBar l)) (g k u))))))) := by
      refine tendsto_const_nhds.add
        ((Complex.continuous_re.continuousAt.tendsto.comp ?_).const_mul _)
      refine tendsto_finsetSum Finset.univ fun n _ ↦ ?_
      have hvec_cont : Continuous (fun p : Matrix (Fin M) (Fin M) ℂ × (Fin M → ℂ) ↦
          S k *ᵥ (p.1 *ᵥ ((S k)ᴴ *ᵥ p.2))) :=
        continuous_const.matrix_mulVec
          (continuous_fst.matrix_mulVec (continuous_const.matrix_mulVec continuous_snd))
      exact (tendsto_pi_nhds.mp hh_tend.star n).mul
        (tendsto_pi_nhds.mp (hvec_cont.continuousAt.tendsto.comp (hMat_tend.prodMk_nhds hh_tend)) n)
    have hpos_lim : 0 < 1 + ρ k u * Complex.re
        (star (detBasebandChannelVec ξ (F0 k) (Flim k) (fun l ↦ phaseShiftMatrix (θBar l))
            (g k u)) ⬝ᵥ
          (S k *ᵥ ((interferenceCovMatrix
            (fun u' ↦ detBasebandChannelVec ξ (F0 k) (Flim k)
              (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
            (fun u' ↦ basebandChannelCov ξ (F0 k) (Flim k)
              (fun l ↦ phaseShiftMatrix (θBar l)) (g k u'))
            (S k) (ρ k) u + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
            ((S k)ᴴ *ᵥ detBasebandChannelVec ξ (F0 k) (Flim k)
              (fun l ↦ phaseShiftMatrix (θBar l)) (g k u))))) := by
      have hgain_nn := subcarrierChannelGain_nonneg
        (detBasebandChannelVec ξ (F0 k) (Flim k) (fun l ↦ phaseShiftMatrix (θBar l)) (g k u))
        (S k) hQ_pos_lim (hρ k u) hσ
      rw [subcarrierChannelGain_def] at hgain_nn
      linarith
    exact (Real.continuousAt_logb hpos_lim.ne').tendsto.comp hre_tend
  exact tendsto_finsetSum Finset.univ fun u _ ↦ hsum_tend u

/-- **Remark 2 (Phase Non-Uniqueness when $d_l \to 0$)**:
Whenever two phase-shift configurations $\overline{\boldsymbol{\theta}}$ and
$\overline{\boldsymbol{\theta}}'$ induce identical per-element accumulated phase sums
$\sum_{l=0}^L \overline{\theta}_n^{(l)} = \sum_{l=0}^L \overline{\theta}_n'^{(l)}$ (for $L \ge 1$,
infinitely many distinct configurations exist), they yield identical $\mathbf{\Xi}_k$, identical
zero-spacing mean channels and covariances, and identical `zeroSpacingSumRate`. -/
theorem remark2_phase_nonuniqueness {K U L N M : ℕ} (ξ : ℝ)
    (geom : SimGeometry L N M) (lam : Fin K → ℝ)
    (θBar θBar' : Fin (L + 1) → Fin N → ℝ)
    (hsum : ∀ n : Fin N, ∑ l : Fin (L + 1), θBar l n = ∑ l : Fin (L + 1), θBar' l n)
    (g : Fin K → Fin U → Fin N → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin K → Fin U → ℝ) (σwSq : ℝ) :
    (∀ k : Fin K, appendixB_diagChannelProduct geom (lam k) θBar =
        appendixB_diagChannelProduct geom (lam k) θBar') ∧
      zeroSpacingSumRate ξ geom lam θBar g S ρ σwSq =
        zeroSpacingSumRate ξ geom lam θBar' g S ρ σwSq := by
  have hΞ : ∀ k : Fin K, appendixB_diagChannelProduct geom (lam k) θBar =
      appendixB_diagChannelProduct geom (lam k) θBar' := by
    intro k
    rw [appendixB_diagChannelProduct_def, appendixB_diagChannelProduct_def]
    congr 1
    ext n
    have hadd : θBar 0 n + ∑ l : Fin L, θBar l.succ n =
        θBar' 0 n + ∑ l : Fin L, θBar' l.succ n := by
      have hs1 := hsum n
      rwa [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs1
    have hrearr :
        θBar 0 n + ∑ l : Fin L, (θBar l.succ n -
          2 * Real.pi / lam k * ‖geom.elemPos l.succ n - geom.elemPos l.castSucc n‖) =
        θBar' 0 n + ∑ l : Fin L, (θBar' l.succ n -
          2 * Real.pi / lam k * ‖geom.elemPos l.succ n - geom.elemPos l.castSucc n‖) := by
      simp only [Finset.sum_sub_distrib]
      linarith
    rw [hrearr]
  refine ⟨hΞ, ?_⟩
  simp only [zeroSpacingSumRate_def, zeroSpacingInterferenceCov_def, hΞ]

/-- **Remark 2 (Layer-Count Attenuation when $d_l \to 0$)**:
For imperfect SIM hardware with $0 \le \xi^2 \le 1$, each additional intermediate layer multiplies
the useful signal power scale $\xi^{2(L+1)}$ by $\xi^2 \le 1$ and raises the phase-error fraction
$1 - \xi^{2(L+1)}$; in the single-user ($U = 1$), zero-spacing regime (`appendixB_mean`,
`appendixB_cov`), increasing `L₁ ≤ L₂` under fixed
$\mathbf{\Xi}, \mathbf{F}^{(0)}, \mathbf{S}, \mathbf{g}$ degrades the achieved MMSE spectral
efficiency. -/
theorem remark2_layer_degradation {M N : ℕ} {ξ : ℝ} (hξ_nn : 0 ≤ ξ ^ 2) (hξ_le : ξ ^ 2 ≤ 1)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (F0 : Matrix (Fin N) (Fin M) ℂ) (Ξ : Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (S : Matrix (Fin M) (Fin M) ℂ)
    {ρ₀ σwSq : ℝ} (hρ : 0 ≤ ρ₀) (hσ : 0 < σwSq) :
    let hVec : ℕ → Fin M → ℂ := fun L ↦
      ((ξ ^ (L + 1) : ℝ) : ℂ) • ((Ξ * F0)ᴴ *ᵥ g)
    let CMat : ℕ → Matrix (Fin M) (Fin M) ℂ := fun L ↦
      ((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
        (F0ᴴ * ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) * F0)
    let QMat : ℕ → Matrix (Fin M) (Fin M) ℂ := fun L ↦
      ((ρ₀ : ℝ) : ℂ) • (Sᴴ * CMat L * S)
    userSubcarrierRate (hVec L₂) S (QMat L₂) ρ₀ σwSq (mmsePrecoder (QMat L₂) σwSq S (hVec L₂)) ≤
      userSubcarrierRate (hVec L₁) S (QMat L₁) ρ₀ σwSq
        (mmsePrecoder (QMat L₁) σwSq S (hVec L₁)) := by
  intro hVec CMat QMat
  have hpow_le : ξ ^ (2 * (L₂ + 1)) ≤ ξ ^ (2 * (L₁ + 1)) := by
    have hpow : (ξ ^ 2) ^ (L₂ + 1) ≤ (ξ ^ 2) ^ (L₁ + 1) :=
      pow_le_pow_of_le_one hξ_nn hξ_le (by omega)
    simpa only [← pow_mul] using hpow
  have hpow_nn : ∀ L, 0 ≤ ξ ^ (2 * (L + 1)) := fun L ↦ Even.pow_nonneg (even_two_mul _) _
  have hpow_le1 : ∀ L, ξ ^ (2 * (L + 1)) ≤ 1 := fun L ↦ by
    have h := pow_le_one₀ hξ_nn hξ_le (n := L + 1)
    simpa only [← pow_mul] using h
  have hC_pos : ∀ L, (CMat L).PosSemidef := by
    intro L
    dsimp [CMat]
    exact (((posSemidef_hadamard_vecMulVec_self_star g).conjTranspose_mul_mul_same F0)).smul
      (sub_nonneg.mpr (hpow_le1 L))
  have hQ_pos : ∀ L, (QMat L).PosSemidef := fun L ↦ by
    dsimp [QMat]
    exact ((hC_pos L).conjTranspose_mul_mul_same S).smul hρ
  have hM1_pos : (QMat L₁ + ((σwSq : ℝ) : ℂ) • 1).PosDef :=
    interferenceCovPlusNoise_posDef (hQ_pos L₁) hσ
  have hM2_pos : (QMat L₂ + ((σwSq : ℝ) : ℂ) • 1).PosDef :=
    interferenceCovPlusNoise_posDef (hQ_pos L₂) hσ
  have hsinr_eq : ∀ L,
      userSubcarrierRate (hVec L) S (QMat L) ρ₀ σwSq (mmsePrecoder (QMat L) σwSq S (hVec L)) =
        Real.logb 2 (1 + ξ ^ (2 * (L + 1)) * ρ₀ * Complex.re
          (star (Sᴴ *ᵥ ((Ξ * F0)ᴴ *ᵥ g)) ⬝ᵥ
            ((QMat L + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ
              (Sᴴ *ᵥ ((Ξ * F0)ᴴ *ᵥ g))))) := by
    intro L
    rw [userSubcarrierRate_def, mmsePrecoder_sinr_eq _ S (hQ_pos L) ρ₀ hσ]
    have hstar : star (hVec L) = ((ξ ^ (L + 1) : ℝ) : ℂ) • star ((Ξ * F0)ᴴ *ᵥ g) := by
      dsimp [hVec]
      rw [star_smul, star_trivial]
    have hrhs : Sᴴ *ᵥ hVec L = ((ξ ^ (L + 1) : ℝ) : ℂ) • (Sᴴ *ᵥ ((Ξ * F0)ᴴ *ᵥ g)) := by
      dsimp [hVec]
      rw [Matrix.mulVec_smul]
    rw [hstar, hrhs, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : ((ξ ^ (L + 1) : ℝ) : ℂ) * ((ξ ^ (L + 1) : ℝ) : ℂ) =
        ((ξ ^ (2 * (L + 1)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsq, Complex.re_ofReal_mul]
    conv_lhs =>
      rw [Matrix.dotProduct_mulVec]
    conv_rhs =>
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    congr 2
    ring
  rw [hsinr_eq L₂, hsinr_eq L₁]
  set a := Sᴴ *ᵥ ((Ξ * F0)ᴴ *ᵥ g)
  set M1 := QMat L₁ + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  set M2 := QMat L₂ + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hM_le : ∀ x : Fin M → ℂ,
      Complex.re (star x ⬝ᵥ (M1 *ᵥ x)) ≤ Complex.re (star x ⬝ᵥ (M2 *ᵥ x)) := by
    intro x
    have hB_nn : 0 ≤ Complex.re (star x ⬝ᵥ ((Sᴴ * (F0ᴴ * ((Matrix.vecMulVec g (star g)) ⊙
        (1 : Matrix (Fin N) (Fin N) ℂ)) * F0) * S) *ᵥ x)) :=
      (RCLike.nonneg_iff.mp (((posSemidef_hadamard_vecMulVec_self_star g).conjTranspose_mul_mul_same
        F0).conjTranspose_mul_mul_same S |>.dotProduct_mulVec_nonneg x)).1
    have hdiff_nn : 0 ≤ ρ₀ * ((1 - ξ ^ (2 * (L₂ + 1))) - (1 - ξ ^ (2 * (L₁ + 1)))) :=
      mul_nonneg hρ (by linarith)
    have h12 : Complex.re (star x ⬝ᵥ (M2 *ᵥ x)) - Complex.re (star x ⬝ᵥ (M1 *ᵥ x)) =
        (ρ₀ * ((1 - ξ ^ (2 * (L₂ + 1))) - (1 - ξ ^ (2 * (L₁ + 1))))) *
          Complex.re (star x ⬝ᵥ ((Sᴴ * (F0ᴴ * ((Matrix.vecMulVec g (star g)) ⊙
            (1 : Matrix (Fin N) (Fin N) ℂ)) * F0) * S) *ᵥ x)) := by
      let B := star x ⬝ᵥ ((Sᴴ * (F0ᴴ * ((Matrix.vecMulVec g (star g)) ⊙
        (1 : Matrix (Fin N) (Fin N) ℂ)) * F0) * S) *ᵥ x)
      have hre_eval : ∀ L, Complex.re (star x ⬝ᵥ ((QMat L + ((σwSq : ℝ) : ℂ) • 1) *ᵥ x)) =
          ρ₀ * (1 - ξ ^ (2 * (L + 1))) * B.re + σwSq * (star x ⬝ᵥ x).re := by
        intro L
        have hlin : star x ⬝ᵥ ((QMat L + ((σwSq : ℝ) : ℂ) • 1) *ᵥ x) =
            ((ρ₀ * (1 - ξ ^ (2 * (L + 1))) : ℝ) : ℂ) * B +
              ((σwSq : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
          dsimp [QMat, CMat, B]
          rw [Matrix.add_mulVec, dotProduct_add]
          have h1v : star x ⬝ᵥ ((((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ x) =
              ((σwSq : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          have hBv : star x ⬝ᵥ ((((ρ₀ : ℝ) : ℂ) • (Sᴴ * (((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
              (F0ᴴ * ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) * F0)) *
              S)) *ᵥ x) =
              ((ρ₀ * (1 - ξ ^ (2 * (L + 1))) : ℝ) : ℂ) * B := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
              show Sᴴ * (((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
                (F0ᴴ * ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) * F0)) *
                S = ((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
                (Sᴴ * (F0ᴴ * ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) *
                  F0) * S) by rw [Matrix.mul_smul, Matrix.smul_mul],
              Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc]
            push_cast
            rfl
          change star x ⬝ᵥ ((((ρ₀ : ℝ) : ℂ) • (Sᴴ * (((1 - ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
              (F0ᴴ * ((Matrix.vecMulVec g (star g)) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)) * F0)) *
              S)) *ᵥ x) +
            star x ⬝ᵥ ((((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ x) = _
          rw [hBv, h1v]
        rw [hlin, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      change Complex.re (star x ⬝ᵥ ((QMat L₂ + ((σwSq : ℝ) : ℂ) • 1) *ᵥ x)) -
        Complex.re (star x ⬝ᵥ ((QMat L₁ + ((σwSq : ℝ) : ℂ) • 1) *ᵥ x)) =
        ρ₀ * ((1 - ξ ^ (2 * (L₂ + 1))) - (1 - ξ ^ (2 * (L₁ + 1)))) * B.re
      rw [hre_eval L₂, hre_eval L₁]
      ring
    linarith [mul_nonneg hdiff_nn hB_nn]
  have hinv_le : Complex.re (star a ⬝ᵥ (M2⁻¹ *ᵥ a)) ≤ Complex.re (star a ⬝ᵥ (M1⁻¹ *ᵥ a)) :=
    re_dotProduct_inv_le_of_le hM1_pos hM2_pos hM_le a
  have h2_nn : 0 ≤ Complex.re (star a ⬝ᵥ (M2⁻¹ *ᵥ a)) :=
    (RCLike.nonneg_iff.mp (hM2_pos.inv.posSemidef.dotProduct_mulVec_nonneg a)).1
  have hsinr_le : ξ ^ (2 * (L₂ + 1)) * ρ₀ * Complex.re (star a ⬝ᵥ (M2⁻¹ *ᵥ a)) ≤
      ξ ^ (2 * (L₁ + 1)) * ρ₀ * Complex.re (star a ⬝ᵥ (M1⁻¹ *ᵥ a)) := by
    calc ξ ^ (2 * (L₂ + 1)) * ρ₀ * Complex.re (star a ⬝ᵥ (M2⁻¹ *ᵥ a))
        ≤ ξ ^ (2 * (L₁ + 1)) * ρ₀ * Complex.re (star a ⬝ᵥ (M2⁻¹ *ᵥ a)) := by
          gcongr
      _ ≤ ξ ^ (2 * (L₁ + 1)) * ρ₀ * Complex.re (star a ⬝ᵥ (M1⁻¹ *ᵥ a)) := by
          gcongr
          exact mul_nonneg (hpow_nn L₁) hρ
  have hpos2 : 0 < 1 + ξ ^ (2 * (L₂ + 1)) * ρ₀ * Complex.re (star a ⬝ᵥ (M2⁻¹ *ᵥ a)) := by
    linarith [mul_nonneg (mul_nonneg (hpow_nn L₂) hρ) h2_nn]
  exact Real.logb_le_logb_of_le one_lt_two hpos2 (add_le_add_right hsinr_le 1)

end Theorem3AndAppendixB

end Papers.arxiv_2502_11182
