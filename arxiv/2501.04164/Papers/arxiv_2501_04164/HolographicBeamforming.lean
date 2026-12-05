module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Kaijun
   Cao, Chao Xu, Harald Haas, Lajos Hanzo, "Holographic Metasurface-Based Beamforming for
   Multi-Altitude LEO Satellite Networks", arXiv:2501.04164 (v1),
   https://arxiv.org/abs/2501.04164v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2501_04164.SystemModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Arg
import Mathlib.Data.Matrix.Block

/-!
# Hybrid Holographic and Digital Beamforming Signal Model and Phase Optimization

This module formalizes the block-diagonal holographic metasurface matrices, coupled baseband
channel model, received signal decomposition, SINR and throughput expressions, and closed-form
Lorentzian-constrained holographic phase optimization of Section III (`\label{Beamforming_Design}`,
equations– and) of `arXiv:2501.04164v1`.

## Main declarations
- `Papers.arxiv_2501_04164.waveguideBlockMatrix`,
  `Papers.arxiv_2501_04164.holographicDiagMatrix`,
  `Papers.arxiv_2501_04164.holographicAnalogMatrix`: block-diagonal waveguide matrix
  $\mathbf{Q} \in \mathbb{C}^{M \times MN}$, diagonal metasurface coefficient matrix
  $\mathbf{B} \in \mathbb{C}^{MN \times MN}$, and analog holographic matrix
  $\mathbf{A} = \mathbf{Q}\mathbf{B} \in \mathbb{C}^{M \times MN}$.
- `Papers.arxiv_2501_04164.coupledChannel`, `Papers.arxiv_2501_04164.basebandChannel`:
  mutually coupled channel vector $\mathbf{F}'^{(l)} = \mathbf{C}\mathbf{f}^{(l)}$ and
  baseband equivalent channel $\mathbf{h}^{(l)} = \mathbf{A}\mathbf{F}'^{(l)}$.
- `Papers.arxiv_2501_04164.receivedSignal`, `Papers.arxiv_2501_04164.sinr`,
  `Papers.arxiv_2501_04164.throughput`: baseband received signal $\mathbf{y}$, SINR $\gamma_0$,
  and throughput $R = P_{\mathrm{S}} \log_2(1 + \gamma_0)$.
- `Papers.arxiv_2501_04164.servingChannelGainSq`,
  `Papers.arxiv_2501_04164.optimalHolographicPhase`,
  `Papers.arxiv_2501_04164.alignedServingChannel`: serving channel gain $\|\mathbf{h}^{(0)}\|^2$,
  closed-form optimal phase $\phi_n^{(m)\star}$, and magnitude-aligned serving channel vector.
- `Papers.arxiv_2501_04164.servingChannelGainSq_le_upperBound`,
  `Papers.arxiv_2501_04164.optimalHolographicPhase_achieves_max`,
  `Papers.arxiv_2501_04164.norm_basebandChannel_optimal_eq_aligned`,
  `Papers.arxiv_2501_04164.interferingChannel_expand`: global optimality of the closed-form
  Lorentzian phase assignment and expansion of the interfering baseband channels.

## Source correspondence
- `TAMS.tex` Section III, equations
  through and.

## Formalization Notes
- Equation prints the second equality with the inner sum over
  $n=1,\dots,N$ pulled outside the squared modulus:
  $\sum_{m=1}^M \sum_{n=1}^N |q_n^{(m)} \beta_n^{(m)} f'^{(0,m)}_n|^2$ instead of
  $\sum_{m=1}^M |\sum_{n=1}^N q_n^{(m)} \beta_n^{(m)} f'^{(0,m)}_n|^2$ (which is immediately
  restored in). We prove the exact identity
  `basebandChannel_normSq_eq` and document the discrepancy in `source_beamforming10_typo_ne`.
- Equation writes the entries of $\mathbf{h}^{(0)}$ at the
  optimal phases $\phi_n^{(m)\star}$ as the non-negative real magnitudes
  $\frac{1}{2}(|\sum_{n=1}^N q_n^{(m)} f'^{(0,m)}_n| + \sum_{n=1}^N |q_n^{(m)}||f'^{(0,m)}_n|)$,
  omitting the per-RF-chain unit-modulus phase factor
  $\exp(\mathrm{i}(\angle(\sum_{n=1}^N q_n^{(m)} f'^{(0,m)}_n) + \pi/2))$. We prove both the
  exact complex identity `basebandChannel_optimal_apply` and the entrywise modulus equality
  `norm_basebandChannel_optimal_eq_aligned`, and exhibit the omitted phase factor in
  `source_beamforming13_phase_ne`.
-/

public section

namespace Papers.arxiv_2501_04164

open scoped Real

/-! ### Block-Diagonal Holographic Metasurface Matrices (`Beamforming_Design_2`, `19_1`) -/

/-- Block-diagonal waveguide propagation response matrix $\mathbf{Q} \in \mathbb{C}^{M \times MN}$
across $M$ microstrips of $N$ elements (`Beamforming_Design_19_1`). -/
def waveguideBlockMatrix {M N : ℕ} (q : Fin M → Fin N → ℂ) :
    Matrix (Fin M) (Fin M × Fin N) ℂ :=
  Matrix.of fun m idx ↦ if m = idx.1 then q m idx.2 else 0

lemma waveguideBlockMatrix_def {M N : ℕ} (q : Fin M → Fin N → ℂ) :
    waveguideBlockMatrix q = Matrix.of fun m idx ↦ if m = idx.1 then q m idx.2 else 0 := by rfl

@[simp]
lemma waveguideBlockMatrix_apply {M N : ℕ} (q : Fin M → Fin N → ℂ)
    (m m' : Fin M) (n : Fin N) :
    waveguideBlockMatrix q m (m', n) = if m = m' then q m n else 0 := by rfl

/-- Diagonal matrix $\mathbf{B} \in \mathbb{C}^{MN \times MN}$ of reconfigurable metasurface
element weights $\beta_n^{(m)}$ across all $M$ microstrips (`Beamforming_Design_2`). -/
def holographicDiagMatrix {M N : ℕ} (β : Fin M → Fin N → ℂ) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
  Matrix.diagonal fun idx ↦ β idx.1 idx.2

lemma holographicDiagMatrix_def {M N : ℕ} (β : Fin M → Fin N → ℂ) :
    holographicDiagMatrix β = Matrix.diagonal fun idx ↦ β idx.1 idx.2 := by rfl

@[simp]
lemma holographicDiagMatrix_apply {M N : ℕ} (β : Fin M → Fin N → ℂ)
    (idx₁ idx₂ : Fin M × Fin N) :
    holographicDiagMatrix β idx₁ idx₂ = if idx₁ = idx₂ then β idx₁.1 idx₁.2 else 0 := by
  rw [holographicDiagMatrix_def, Matrix.diagonal_apply]

/-- Block-diagonal holographic analog beamforming matrix $\mathbf{A} \in \mathbb{C}^{M \times MN}$
with $m$th block row $\mathbf{q}^{(m)\mathsf{T}} \mathbf{B}^{(m)}$ (`Beamforming_Design_2`). -/
def holographicAnalogMatrix {M N : ℕ} (q β : Fin M → Fin N → ℂ) :
    Matrix (Fin M) (Fin M × Fin N) ℂ :=
  Matrix.of fun m idx ↦ if m = idx.1 then q m idx.2 * β m idx.2 else 0

lemma holographicAnalogMatrix_def {M N : ℕ} (q β : Fin M → Fin N → ℂ) :
    holographicAnalogMatrix q β =
      Matrix.of fun m idx ↦ if m = idx.1 then q m idx.2 * β m idx.2 else 0 := by rfl

@[simp]
lemma holographicAnalogMatrix_apply {M N : ℕ} (q β : Fin M → Fin N → ℂ)
    (m m' : Fin M) (n : Fin N) :
    holographicAnalogMatrix q β m (m', n) = if m = m' then q m n * β m n else 0 := by rfl

/-- Factorization $\mathbf{A} = \mathbf{Q}\mathbf{B}$ of the analog holographic beamformer into
the waveguide response matrix $\mathbf{Q}$ and diagonal element-weight matrix $\mathbf{B}$. -/
theorem holographicAnalogMatrix_eq_mul {M N : ℕ} (q β : Fin M → Fin N → ℂ) :
    holographicAnalogMatrix q β = waveguideBlockMatrix q * holographicDiagMatrix β := by
  ext m ⟨m', n⟩
  rw [Matrix.mul_apply, holographicAnalogMatrix_apply]
  rw [Finset.sum_eq_single (m', n)]
  · simp only [holographicDiagMatrix_apply, ↓reduceIte, waveguideBlockMatrix_apply]
    split_ifs with h
    · subst h; rfl
    · ring
  · intro k _ hk
    simp [holographicDiagMatrix_apply, hk]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-! ### Baseband Channel, Received Signal, SINR & Throughput (`Beamforming_Design_1`–`7`) -/

/-- Mutually coupled channel vector $\mathbf{F}'^{(l)} = \mathbf{C}\mathbf{f}^{(l)} \in
\mathbb{C}^{MN}$ spanning from the $l$th satellite to the metasurface elements
(`Beamforming_Design_3`). -/
def coupledChannel {M N : ℕ} (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (f : Fin M × Fin N → ℂ) : Fin M × Fin N → ℂ :=
  C.mulVec f

lemma coupledChannel_def {M N : ℕ} (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (f : Fin M × Fin N → ℂ) :
    coupledChannel C f = C.mulVec f := by rfl

/-- Equivalent baseband channel vector $\mathbf{h}^{(l)} = \mathbf{A}\mathbf{F}'^{(l)} \in
\mathbb{C}^{M}$ spanning from the $l$th satellite to the $M$ RF chains
(`Beamforming_Design_1`). -/
def basebandChannel {M N : ℕ} (q β : Fin M → Fin N → ℂ)
    (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (f : Fin M × Fin N → ℂ) : Fin M → ℂ :=
  (holographicAnalogMatrix q β).mulVec (coupledChannel C f)

lemma basebandChannel_def {M N : ℕ} (q β : Fin M → Fin N → ℂ)
    (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (f : Fin M × Fin N → ℂ) :
    basebandChannel q β C f = (holographicAnalogMatrix q β).mulVec (coupledChannel C f) := by rfl

/-- Entrywise expansion $h_m^{(l)} = \sum_{n=1}^N q_n^{(m)} \beta_n^{(m)} f'^{(l,m)}_n$ of the
baseband channel at the $m$th RF chain (`Beamforming_Design_4`). -/
theorem basebandChannel_apply {M N : ℕ} (q β : Fin M → Fin N → ℂ)
    (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (f : Fin M × Fin N → ℂ) (m : Fin M) :
    basebandChannel q β C f m = ∑ n : Fin N, q m n * β m n * coupledChannel C f (m, n) := by
  rw [basebandChannel_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [holographicAnalogMatrix_apply]
  · intro m' _ hm'
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp [holographicAnalogMatrix_apply, Ne.symm hm']
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Equivalent additive noise vector $\mathbf{w}' = \mathbf{A}\mathbf{C}\mathbf{w} \in
\mathbb{C}^{M}$ at the RF chains (`Beamforming_Design_5`). -/
def equivalentNoise {M N : ℕ} (q β : Fin M → Fin N → ℂ)
    (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (w : Fin M × Fin N → ℂ) : Fin M → ℂ :=
  (holographicAnalogMatrix q β).mulVec (C.mulVec w)

lemma equivalentNoise_def {M N : ℕ} (q β : Fin M → Fin N → ℂ)
    (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (w : Fin M × Fin N → ℂ) :
    equivalentNoise q β C w = (holographicAnalogMatrix q β).mulVec (C.mulVec w) := by rfl

/-- Baseband received signal $\mathbf{y} = \sqrt{\rho}\mathbf{h}^{(0)}s_0 +
\sum_{l \in \mathcal{I}} \sqrt{\rho}\mathbf{h}^{(l)}s_l + \mathbf{A}\mathbf{C}\mathbf{w}
\in \mathbb{C}^{M}$ at the terrestrial user (`Beamforming_Design_5`). -/
noncomputable def receivedSignal {M N : ℕ} {ι : Type*} [Fintype ι]
    (q β : Fin M → Fin N → ℂ) (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (ρ : ℝ) (f₀ : Fin M × Fin N → ℂ) (s₀ : ℂ)
    (fI : ι → Fin M × Fin N → ℂ) (sI : ι → ℂ) (w : Fin M × Fin N → ℂ) : Fin M → ℂ :=
  (((Real.sqrt ρ : ℝ) : ℂ) * s₀) • basebandChannel q β C f₀ +
    (∑ l : ι, (((Real.sqrt ρ : ℝ) : ℂ) * sI l) • basebandChannel q β C (fI l)) +
    equivalentNoise q β C w

lemma receivedSignal_def {M N : ℕ} {ι : Type*} [Fintype ι]
    (q β : Fin M → Fin N → ℂ) (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (ρ : ℝ) (f₀ : Fin M × Fin N → ℂ) (s₀ : ℂ)
    (fI : ι → Fin M × Fin N → ℂ) (sI : ι → ℂ) (w : Fin M × Fin N → ℂ) :
    receivedSignal q β C ρ f₀ s₀ fI sI w =
      (((Real.sqrt ρ : ℝ) : ℂ) * s₀) • basebandChannel q β C f₀ +
        (∑ l : ι, (((Real.sqrt ρ : ℝ) : ℂ) * sI l) • basebandChannel q β C (fI l)) +
        equivalentNoise q β C w := by rfl

/-- Downlink signal-to-interference-plus-noise ratio $\gamma_0 =
\frac{\rho|\mathbf{v}^{\mathsf{H}}\mathbf{h}^{(0)}|^2}
{\sum_{l} \rho|\mathbf{v}^{\mathsf{H}}\mathbf{h}^{(l)}|^2 + |\mathbf{v}^{\mathsf{H}}\mathbf{w}'|^2}$
after digital combining (`Beamforming_Design_6`). -/
noncomputable def sinr {M : ℕ} {ι : Type*} [Fintype ι] (ρ : ℝ) (v h₀ : Fin M → ℂ)
    (hI : ι → Fin M → ℂ) (w' : Fin M → ℂ) : ℝ :=
  (ρ * ‖star v ⬝ᵥ h₀‖ ^ 2) /
    ((∑ l : ι, ρ * ‖star v ⬝ᵥ hI l‖ ^ 2) + ‖star v ⬝ᵥ w'‖ ^ 2)

lemma sinr_def {M : ℕ} {ι : Type*} [Fintype ι] (ρ : ℝ) (v h₀ : Fin M → ℂ)
    (hI : ι → Fin M → ℂ) (w' : Fin M → ℂ) :
    sinr ρ v h₀ hI w' =
      (ρ * ‖star v ⬝ᵥ h₀‖ ^ 2) /
        ((∑ l : ι, ρ * ‖star v ⬝ᵥ hI l‖ ^ 2) + ‖star v ⬝ᵥ w'‖ ^ 2) := by rfl

/-- Non-negativity of the downlink SINR $\gamma_0$ whenever transmit power $\rho \ge 0$. -/
lemma sinr_nonneg {M : ℕ} {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (v h₀ : Fin M → ℂ) (hI : ι → Fin M → ℂ) (w' : Fin M → ℂ) :
    0 ≤ sinr ρ v h₀ hI w' := by
  rw [sinr_def]
  refine div_nonneg (mul_nonneg hρ (sq_nonneg _)) ?_
  refine add_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg hρ (sq_nonneg _)) (sq_nonneg _)

/-- Downlink throughput $R = P_{\mathrm{S}} \log_2(1 + \gamma_0)$ (`Beamforming_Design_7`). -/
noncomputable def throughput {M : ℕ} {ι : Type*} [Fintype ι] (pS ρ : ℝ) (v h₀ : Fin M → ℂ)
    (hI : ι → Fin M → ℂ) (w' : Fin M → ℂ) : ℝ :=
  pS * Real.logb 2 (1 + sinr ρ v h₀ hI w')

lemma throughput_def {M : ℕ} {ι : Type*} [Fintype ι] (pS ρ : ℝ) (v h₀ : Fin M → ℂ)
    (hI : ι → Fin M → ℂ) (w' : Fin M → ℂ) :
    throughput pS ρ v h₀ hI w' = pS * Real.logb 2 (1 + sinr ρ v h₀ hI w') := by rfl

/-- Non-negativity of the downlink throughput $R$ when $P_{\mathrm{S}} \ge 0$ and $\rho \ge 0$. -/
lemma throughput_nonneg {M : ℕ} {ι : Type*} [Fintype ι] {pS ρ : ℝ}
    (hpS : 0 ≤ pS) (hρ : 0 ≤ ρ) (v h₀ : Fin M → ℂ)
    (hI : ι → Fin M → ℂ) (w' : Fin M → ℂ) :
    0 ≤ throughput pS ρ v h₀ hI w' := by
  rw [throughput_def]
  refine mul_nonneg hpS (Real.logb_nonneg (by norm_num) ?_)
  linarith [sinr_nonneg hρ v h₀ hI w']

/-! ### Holographic Beamformer Optimization $\mathcal{P}2$ / $\mathcal{P}3$
(`Beamforming_Design_9`–`14`) -/

/-- Squared Euclidean norm $\|\mathbf{h}^{(0)}\|^2 = \sum_{m=1}^M |\sum_{n=1}^N q_n^{(m)}
\beta_n^{(m)} f'^{(0,m)}_n|^2$ of the serving baseband channel (first equality of
`Beamforming_Design_10`). -/
theorem basebandChannel_normSq_eq {M N : ℕ} (q β : Fin M → Fin N → ℂ)
    (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (f₀ : Fin M × Fin N → ℂ) :
    (∑ m : Fin M, ‖basebandChannel q β C f₀ m‖ ^ 2) =
      ∑ m : Fin M, ‖∑ n : Fin N, q m n * β m n * coupledChannel C f₀ (m, n)‖ ^ 2 := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [basebandChannel_apply]

/-- Verbatim expression printed on the second line of `Beamforming_Design_10` with the inner
sum over $n$ pulled outside the squared modulus, retained to document the source typo. -/
noncomputable def paperSourceBeamforming10Typo {M N : ℕ} (q β f'₀ : Fin M → Fin N → ℂ) : ℝ :=
  ∑ m : Fin M, ∑ n : Fin N, ‖q m n * β m n * f'₀ m n‖ ^ 2

/-- Counterexample showing that the second line of `Beamforming_Design_10` differs from the
actual squared Euclidean norm $\|\mathbf{h}^{(0)}\|^2$ used in `Beamforming_Design_11`. -/
theorem source_beamforming10_typo_ne :
    let q : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ 1
    let β : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ 1
    let f'₀ : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ 1
    paperSourceBeamforming10Typo q β f'₀ ≠
      ∑ m : Fin 1, ‖∑ n : Fin 2, q m n * β m n * f'₀ m n‖ ^ 2 := by
  intro q β f'₀
  simp [paperSourceBeamforming10Typo, q, β, f'₀]
  norm_num

/-- Serving channel squared Euclidean norm
$\|\mathbf{h}^{(0)}(\boldsymbol{\Phi})\|^2 = \sum_{m=1}^M \left|\sum_{n=1}^N q_n^{(m)}
\frac{\mathrm{i} + \mathrm{e}^{\mathrm{i}\phi_n^{(m)}}}{2} f'^{(0,m)}_n\right|^2$
as a function of the metasurface phase shifts $\phi_n^{(m)}$ (`Beamforming_Design_11`). -/
noncomputable def servingChannelGainSq {M N : ℕ} (q f'₀ : Fin M → Fin N → ℂ)
    (φ : Fin M → Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, ‖∑ n : Fin N, q m n * lorentzianWeight (φ m n) * f'₀ m n‖ ^ 2

lemma servingChannelGainSq_def {M N : ℕ} (q f'₀ : Fin M → Fin N → ℂ)
    (φ : Fin M → Fin N → ℝ) :
    servingChannelGainSq q f'₀ φ =
      ∑ m : Fin M, ‖∑ n : Fin N, q m n * lorentzianWeight (φ m n) * f'₀ m n‖ ^ 2 := by rfl

/-- Identification between `servingChannelGainSq` and the squared Euclidean norm of
`basebandChannel` evaluated at Lorentzian weights $\beta_n^{(m)}(\phi_n^{(m)})$. -/
theorem servingChannelGainSq_eq_normSq {M N : ℕ} (q : Fin M → Fin N → ℂ)
    (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (f₀ : Fin M × Fin N → ℂ)
    (φ : Fin M → Fin N → ℝ) :
    servingChannelGainSq q (fun m n ↦ coupledChannel C f₀ (m, n)) φ =
      ∑ m : Fin M,
        ‖basebandChannel q (fun m n ↦ lorentzianWeight (φ m n)) C f₀ m‖ ^ 2 := by
  rw [servingChannelGainSq_def, basebandChannel_normSq_eq]

/-- Closed-form optimal holographic phase shift
$\phi_n^{(m)\star} = \angle\left(\sum_{k=1}^N q_k^{(m)} f'^{(0,m)}_k\right) + \frac{\pi}{2}
- (\angle q_n^{(m)} + \angle f'^{(0,m)}_n)$ (`Beamforming_Design_12`). -/
noncomputable def optimalHolographicPhase {M N : ℕ} (q f'₀ : Fin M → Fin N → ℂ)
    (m : Fin M) (n : Fin N) : ℝ :=
  Complex.arg (∑ k : Fin N, q m k * f'₀ m k) + Real.pi / 2 -
    (Complex.arg (q m n) + Complex.arg (f'₀ m n))

lemma optimalHolographicPhase_def {M N : ℕ} (q f'₀ : Fin M → Fin N → ℂ)
    (m : Fin M) (n : Fin N) :
    optimalHolographicPhase q f'₀ m n =
      Complex.arg (∑ k : Fin N, q m k * f'₀ m k) + Real.pi / 2 -
        (Complex.arg (q m n) + Complex.arg (f'₀ m n)) := by rfl

/-- Magnitude-aligned post-holographic serving channel vector entry
$\frac{1}{2}\left(\left|\sum_{n=1}^N q_n^{(m)} f'^{(0,m)}_n\right| +
\sum_{n=1}^N |q_n^{(m)}||f'^{(0,m)}_n|\right)$ (`Beamforming_Design_13`). -/
noncomputable def alignedServingChannel {M N : ℕ} (q f'₀ : Fin M → Fin N → ℂ)
    (m : Fin M) : ℂ :=
  ((1 / 2 : ℝ) *
    (‖∑ n : Fin N, q m n * f'₀ m n‖ + ∑ n : Fin N, ‖q m n‖ * ‖f'₀ m n‖) : ℝ)

lemma alignedServingChannel_def {M N : ℕ} (q f'₀ : Fin M → Fin N → ℂ) (m : Fin M) :
    alignedServingChannel q f'₀ m =
      ((1 / 2 : ℝ) *
        (‖∑ n : Fin N, q m n * f'₀ m n‖ + ∑ n : Fin N, ‖q m n‖ * ‖f'₀ m n‖) : ℝ) := by rfl

/-- Norm of the magnitude-aligned serving channel entry at RF chain `m`. -/
lemma norm_alignedServingChannel {M N : ℕ} (q f'₀ : Fin M → Fin N → ℂ) (m : Fin M) :
    ‖alignedServingChannel q f'₀ m‖ =
      (1 / 2 : ℝ) * (‖∑ n : Fin N, q m n * f'₀ m n‖ + ∑ n : Fin N, ‖q m n‖ * ‖f'₀ m n‖) := by
  rw [alignedServingChannel_def, Complex.norm_real, Real.norm_of_nonneg]
  have h1 : 0 ≤ ‖∑ n : Fin N, q m n * f'₀ m n‖ := norm_nonneg _
  have h2 : 0 ≤ ∑ n : Fin N, ‖q m n‖ * ‖f'₀ m n‖ :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  positivity

private lemma exp_I_pi_div_two : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  have hmul : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by ring
  rw [hmul, Complex.exp_mul_I]
  simp

private lemma microstrip_sum_triangle_bound {N : ℕ} (q f'₀ : Fin N → ℂ) (φ : Fin N → ℝ) :
    ‖∑ n : Fin N, q n * lorentzianWeight (φ n) * f'₀ n‖ ≤
      (1 / 2 : ℝ) * (‖∑ n : Fin N, q n * f'₀ n‖ + ∑ n : Fin N, ‖q n‖ * ‖f'₀ n‖) := by
  have hsplit :
      (∑ n : Fin N, q n * lorentzianWeight (φ n) * f'₀ n) =
        (1 / 2 : ℂ) * (Complex.I * (∑ n : Fin N, q n * f'₀ n) +
          ∑ n : Fin N, q n * f'₀ n * Complex.exp (Complex.I * (φ n : ℂ))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [lorentzianWeight_def]
    ring
  rw [hsplit, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    ‖Complex.I * (∑ n : Fin N, q n * f'₀ n) +
        ∑ n : Fin N, q n * f'₀ n * Complex.exp (Complex.I * (φ n : ℂ))‖
      ≤ ‖Complex.I * (∑ n : Fin N, q n * f'₀ n)‖ +
          ‖∑ n : Fin N, q n * f'₀ n * Complex.exp (Complex.I * (φ n : ℂ))‖ := norm_add_le _ _
    _ ≤ ‖∑ n : Fin N, q n * f'₀ n‖ +
          ∑ n : Fin N, ‖q n * f'₀ n * Complex.exp (Complex.I * (φ n : ℂ))‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
        gcongr
        exact norm_sum_le _ _
    _ = ‖∑ n : Fin N, q n * f'₀ n‖ + ∑ n : Fin N, ‖q n‖ * ‖f'₀ n‖ := by
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have harg : Complex.I * (φ n : ℂ) = (φ n : ℂ) * Complex.I := by ring
        rw [norm_mul, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Triangle-inequality upper bound on the serving channel squared gain for every Lorentzian
metasurface phase configuration $\boldsymbol{\Phi} \in \mathbb{R}^{M \times N}$. -/
theorem servingChannelGainSq_le_upperBound {M N : ℕ} (q f'₀ : Fin M → Fin N → ℂ)
    (φ : Fin M → Fin N → ℝ) :
    servingChannelGainSq q f'₀ φ ≤
      ∑ m : Fin M,
        ((1 / 2 : ℝ) *
          (‖∑ n : Fin N, q m n * f'₀ m n‖ + ∑ n : Fin N, ‖q m n‖ * ‖f'₀ m n‖)) ^ 2 := by
  rw [servingChannelGainSq_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hle := microstrip_sum_triangle_bound (q m) (f'₀ m) (φ m)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma term_exp_optimal_phase (a b : ℂ) (θ : ℝ) :
    a * b *
        Complex.exp (Complex.I * ((θ + Real.pi / 2 - (Complex.arg a + Complex.arg b) : ℝ) : ℂ)) =
      Complex.I * ((‖a‖ : ℂ) * (‖b‖ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have hexp_split :
      Complex.exp (Complex.I * ((θ + Real.pi / 2 - (Complex.arg a + Complex.arg b) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp ((θ : ℂ) * Complex.I) *
          Complex.exp (-(Complex.arg a : ℂ) * Complex.I) *
          Complex.exp (-(Complex.arg b : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_split, exp_I_pi_div_two]
  have ha : a * Complex.exp (-(Complex.arg a : ℂ) * Complex.I) = (‖a‖ : ℂ) := by
    calc
      a * Complex.exp (-(Complex.arg a : ℂ) * Complex.I)
        = ((‖a‖ : ℂ) * Complex.exp ((Complex.arg a : ℂ) * Complex.I)) *
            Complex.exp (-(Complex.arg a : ℂ) * Complex.I) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖a‖ : ℂ) * (Complex.exp ((Complex.arg a : ℂ) * Complex.I) *
            Complex.exp (-(Complex.arg a : ℂ) * Complex.I)) := by ring
      _ = (‖a‖ : ℂ) := by
          rw [← Complex.exp_add]
          have h0 :
              (Complex.arg a : ℂ) * Complex.I + -(Complex.arg a : ℂ) * Complex.I = 0 := by ring
          rw [h0, Complex.exp_zero, mul_one]
  have hb : b * Complex.exp (-(Complex.arg b : ℂ) * Complex.I) = (‖b‖ : ℂ) := by
    calc
      b * Complex.exp (-(Complex.arg b : ℂ) * Complex.I)
        = ((‖b‖ : ℂ) * Complex.exp ((Complex.arg b : ℂ) * Complex.I)) *
            Complex.exp (-(Complex.arg b : ℂ) * Complex.I) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖b‖ : ℂ) * (Complex.exp ((Complex.arg b : ℂ) * Complex.I) *
            Complex.exp (-(Complex.arg b : ℂ) * Complex.I)) := by ring
      _ = (‖b‖ : ℂ) := by
          rw [← Complex.exp_add]
          have h0 :
              (Complex.arg b : ℂ) * Complex.I + -(Complex.arg b : ℂ) * Complex.I = 0 := by ring
          rw [h0, Complex.exp_zero, mul_one]
  calc
    a * b * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I) *
        Complex.exp (-(Complex.arg a : ℂ) * Complex.I) *
        Complex.exp (-(Complex.arg b : ℂ) * Complex.I))
      = Complex.I * ((a * Complex.exp (-(Complex.arg a : ℂ) * Complex.I)) *
          (b * Complex.exp (-(Complex.arg b : ℂ) * Complex.I))) *
          Complex.exp ((θ : ℂ) * Complex.I) := by ring
    _ = Complex.I * ((‖a‖ : ℂ) * (‖b‖ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [ha, hb]

private lemma microstrip_sum_optimal_eq {M N : ℕ} (q f'₀ : Fin M → Fin N → ℂ) (m : Fin M) :
    (∑ n : Fin N, q m n * lorentzianWeight (optimalHolographicPhase q f'₀ m n) * f'₀ m n) =
      Complex.I * Complex.exp ((Complex.arg (∑ k : Fin N, q m k * f'₀ m k) : ℂ) * Complex.I) *
        alignedServingChannel q f'₀ m := by
  set S : ℂ := ∑ k : Fin N, q m k * f'₀ m k
  have hsplit :
      (∑ n : Fin N, q m n * lorentzianWeight (optimalHolographicPhase q f'₀ m n) * f'₀ m n) =
        (1 / 2 : ℂ) * (Complex.I * S +
          ∑ n : Fin N, q m n * f'₀ m n *
            Complex.exp (Complex.I * (optimalHolographicPhase q f'₀ m n : ℂ))) := by
    dsimp only [S]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [lorentzianWeight_def]
    ring
  rw [hsplit]
  have hsum2 :
      (∑ n : Fin N, q m n * f'₀ m n *
          Complex.exp (Complex.I * (optimalHolographicPhase q f'₀ m n : ℂ))) =
        Complex.I * ((∑ n : Fin N, ‖q m n‖ * ‖f'₀ m n‖ : ℝ) : ℂ) *
          Complex.exp ((Complex.arg S : ℂ) * Complex.I) := by
    have hterm :
        (∑ n : Fin N, q m n * f'₀ m n *
            Complex.exp (Complex.I * (optimalHolographicPhase q f'₀ m n : ℂ))) =
          ∑ n : Fin N, Complex.I * ((‖q m n‖ : ℂ) * (‖f'₀ m n‖ : ℂ)) *
            Complex.exp ((Complex.arg S : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [optimalHolographicPhase_def]
      exact term_exp_optimal_phase (q m n) (f'₀ m n) (Complex.arg S)
    rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    push_cast
    rfl
  rw [hsum2, alignedServingChannel_def]
  have hS : Complex.I * S =
      Complex.I * ((‖S‖ : ℂ) * Complex.exp ((Complex.arg S : ℂ) * Complex.I)) := by
    congr 1
    exact (Complex.norm_mul_exp_arg_mul_I S).symm
  rw [hS]
  push_cast
  ring

/-- Complex entrywise expression for the baseband serving channel $\mathbf{h}^{(0)}$ under the
closed-form optimal phase shifts $\phi_n^{(m)\star}$, making explicit the per-RF-chain
unit-modulus phase factor $\mathrm{i}\,\mathrm{e}^{\mathrm{i}\angle(\sum_n q_n^{(m)} f'^{(0,m)}_n)}$
omitted in. -/
theorem basebandChannel_optimal_apply {M N : ℕ} (q : Fin M → Fin N → ℂ)
    (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (f₀ : Fin M × Fin N → ℂ) (m : Fin M) :
    let f'₀ : Fin M → Fin N → ℂ := fun m' n ↦ coupledChannel C f₀ (m', n)
    basebandChannel q (fun m' n ↦ lorentzianWeight (optimalHolographicPhase q f'₀ m' n)) C f₀ m =
      Complex.I * Complex.exp ((Complex.arg (∑ k : Fin N, q m k * f'₀ m k) : ℂ) * Complex.I) *
        alignedServingChannel q f'₀ m := by
  intro f'₀
  rw [basebandChannel_apply]
  exact microstrip_sum_optimal_eq q f'₀ m

/-- Entrywise modulus equality $\|\mathbf{h}^{(0)}_m(\boldsymbol{\Phi}^\star)\| =
\|\mathbf{h}^{(0)}_{\mathrm{aligned},m}\|$ between the optimal post-holographic serving
channel and the real magnitude vector of. -/
theorem norm_basebandChannel_optimal_eq_aligned {M N : ℕ} (q : Fin M → Fin N → ℂ)
    (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (f₀ : Fin M × Fin N → ℂ) (m : Fin M) :
    let f'₀ : Fin M → Fin N → ℂ := fun m' n ↦ coupledChannel C f₀ (m', n)
    ‖basebandChannel q (fun m' n ↦ lorentzianWeight (optimalHolographicPhase q f'₀ m' n)) C f₀ m‖ =
      ‖alignedServingChannel q f'₀ m‖ := by
  intro f'₀
  rw [basebandChannel_optimal_apply, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]

/-- Counterexample showing that the complex entry $h_m^{(0)}(\boldsymbol{\Phi}^\star)$ carries
the phase factor $\mathrm{i}\,\mathrm{e}^{\mathrm{i}\angle(\sum_n q_n^{(m)} f'^{(0,m)}_n)}$
omitted when writes $h_m^{(0)}$ as a real scalar. -/
theorem source_beamforming13_phase_ne :
    let q : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let C : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := 1
    let f₀ : Fin 1 × Fin 1 → ℂ := fun _ ↦ 1
    let f'₀ : Fin 1 → Fin 1 → ℂ := fun m n ↦ coupledChannel C f₀ (m, n)
    basebandChannel q (fun m n ↦ lorentzianWeight (optimalHolographicPhase q f'₀ m n)) C f₀ 0 ≠
      alignedServingChannel q f'₀ 0 := by
  intro q C f₀ f'₀
  rw [basebandChannel_optimal_apply]
  have hsum : (∑ k : Fin 1, q 0 k * f'₀ 0 k) = 1 := by
    simp [q, f'₀, coupledChannel, C, f₀]
  have haligned : alignedServingChannel q f'₀ 0 = 1 := by
    simp [alignedServingChannel, q, f'₀, coupledChannel, C, f₀]
    norm_num
  rw [hsum, haligned, Complex.arg_one]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ne_eq]
  intro h
  have him := congr_arg Complex.im h
  simp at him

/-- Closed-form optimality theorem (`Beamforming_Design_12`): the phase assignment
`optimalHolographicPhase q f'₀` achieves the triangle-inequality upper bound on the serving
channel squared Euclidean norm. -/
theorem optimalHolographicPhase_achieves_max {M N : ℕ} (q f'₀ : Fin M → Fin N → ℂ) :
    servingChannelGainSq q f'₀ (optimalHolographicPhase q f'₀) =
      ∑ m : Fin M,
        ((1 / 2 : ℝ) *
          (‖∑ n : Fin N, q m n * f'₀ m n‖ + ∑ n : Fin N, ‖q m n‖ * ‖f'₀ m n‖)) ^ 2 := by
  rw [servingChannelGainSq_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [microstrip_sum_optimal_eq, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_exp_ofReal_mul_I, one_mul, one_mul, norm_alignedServingChannel]

/-- Global optimality of `optimalHolographicPhase q f'₀` for problem $\mathcal{P}3$
(`Beamforming_Design_11`–`12`) over all phase assignments $\boldsymbol{\Phi}$. -/
theorem optimalHolographicPhase_isMax {M N : ℕ} (q f'₀ : Fin M → Fin N → ℂ)
    (φ : Fin M → Fin N → ℝ) :
    servingChannelGainSq q f'₀ φ ≤ servingChannelGainSq q f'₀ (optimalHolographicPhase q f'₀) := by
  rw [optimalHolographicPhase_achieves_max]
  exact servingChannelGainSq_le_upperBound q f'₀ φ

/-- Expansion $h_m^{(l)} = \frac{1}{2}\left(\mathrm{i}\sum_{n=1}^N q_n^{(m)} f'^{(l,m)}_n +
\sum_{n=1}^N q_n^{(m)} f'^{(l,m)}_n \mathrm{e}^{\mathrm{i}\phi_n^{(m)}}\right)$ of the
interfering satellite baseband channel at the $m$th RF chain (`Beamforming_Design_14`). -/
theorem interferingChannel_expand {M N : ℕ} (q f'l : Fin M → Fin N → ℂ)
    (φ : Fin M → Fin N → ℝ) (m : Fin M) :
    (∑ n : Fin N, q m n * lorentzianWeight (φ m n) * f'l m n) =
      (1 / 2 : ℂ) *
        (Complex.I * (∑ n : Fin N, q m n * f'l m n) +
          ∑ n : Fin N, q m n * f'l m n * Complex.exp (Complex.I * (φ m n : ℂ))) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [lorentzianWeight_def]
  ring

end Papers.arxiv_2501_04164
