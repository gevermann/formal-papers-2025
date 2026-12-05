module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianfeng Feng, Tianqi Xiao, Yu Wang,
   Shengshi Pang, Farhan Hanif, Xiaoqi Zhou, Qi Zhao, M. S. Kim, Jinzhao Sun, "Two measurement
   bases are asymptotically informationally complete for any pure state tomography",
   arXiv:2501.17061 (v1), https://arxiv.org/abs/2501.17061v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import PaperLib.NumberTheory.Transcendental.ElementaryValues

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Algebraic and Transcendental Pure States, Fault-Tolerant Circuits, and Qubit-Qudit Equivalence

This module formalizes the state-space foundations of asymptotic informational completeness from
`main_arxiv_r1.tex`:

1. **Algebraic and transcendental pure states** ($\mathbb{P}_A$ and $\mathbb{P}_{\overline{A}}$):
   the predicate `IsAlgebraicState` requiring all computational-basis amplitudes of
   $\psi \in \ell^2(\iota, \mathbb{C})$ to be algebraic over $\mathbb{Q}$, the partition of
   normalized pure states into `algebraicPureStates` and `transcendentalPureStates`, closure
   under complex conjugation, Cartesian and polar characterizations of algebraic amplitudes, and
   algebraic global phase fixing (`exists_isPhaseFixed_algebraic`).
2. **Asymptotic density of $\mathbb{P}_A$ in $\mathbb{P}$** (Remark 1): norm-topology density of
`algebraicPureStates ι` in the unit sphere of
   `EuclideanSpace ℂ ι` (`exists_algebraicPureState_norm_sub_lt` and
   `exists_seq_algebraicPureState_tendsto`).
3. **Algebraic operations and fault-tolerant quantum circuits** (Remark 2): the predicate
   `IsAlgebraicOp` on linear endomorphisms, algebraicity of $e^{i q \pi}$ for $q \in \mathbb{Q}$,
   unitary and algebraic single-qubit gates (`hadamardMat2`, `phaseSMat2`, `tGateMat2`,
   `rotZPiMat2`, `rotXPiMat2`, `rotYPiMat2`), the two-qubit controlled-NOT gate `cnotGateOp`, and
   the proof (`evalCircuit_mem_algebraicPureStates`) that any finite-depth circuit from Clifford +
   $T$ or rational-$\pi$ single-qubit rotations plus CNOT maps $|0\cdots 0\rangle$ into
   $\mathbb{P}_A$.
4. **Canonical multi-qubit to qudit bridge**: explicit binary bijection
   `finBoolEquivFinPow : (Fin n → Bool) ≃ Fin (2 ^ n)` and linear isometric equivalence
   `qubitEquivQudit : QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n))` preserving and
   reflecting both `IsNormalizedState` and `IsAlgebraicState`.

## Main declarations

- `Papers.arxiv_2501_17061.IsAlgebraicState`,
  `Papers.arxiv_2501_17061.algebraicPureStates`,
  `Papers.arxiv_2501_17061.transcendentalPureStates`: algebraic state predicate and pure-state
  partition $\mathbb{P} = \mathbb{P}_A \sqcup \mathbb{P}_{\overline{A}}$.
- `Papers.arxiv_2501_17061.isAlgebraic_star_iff`,
  `Papers.arxiv_2501_17061.isAlgebraic_iff_re_im`,
  `Papers.arxiv_2501_17061.isAlgebraic_norm_of_isAlgebraic`,
  `Papers.arxiv_2501_17061.isAlgebraic_polar_iff`,
  `Papers.arxiv_2501_17061.exists_isPhaseFixed_algebraic`: Cartesian, polar, modulus, and global
  phase-fixing properties of algebraic numbers and algebraic states.
- `Papers.arxiv_2501_17061.exists_algebraicPureState_norm_sub_lt`,
  `Papers.arxiv_2501_17061.exists_seq_algebraicPureState_tendsto`: norm-topology density of
  $\mathbb{P}_A$ in the set of all normalized pure states.
- `Papers.arxiv_2501_17061.IsAlgebraicOp`,
  `Papers.arxiv_2501_17061.isAlgebraic_exp_rat_mul_pi_mul_I`,
  `Papers.arxiv_2501_17061.singleQubitGateOp`,
  `Papers.arxiv_2501_17061.cnotGateOp`,
  `Papers.arxiv_2501_17061.FaultTolerantGate`,
  `Papers.arxiv_2501_17061.evalCircuit`,
  `Papers.arxiv_2501_17061.evalCircuit_mem_algebraicPureStates`: algebraic operators and
  preservation of $\mathbb{P}_A$ under fault-tolerant quantum circuits.
- `Papers.arxiv_2501_17061.finBoolEquivFinPow`,
  `Papers.arxiv_2501_17061.qubitEquivQudit`: canonical multi-qubit to $2^n$-dimensional qudit
  isometric and algebraic equivalence.

## Source correspondence

- `main_arxiv_r1.tex` (main text, lines 215–232):
  `IsAlgebraicState`, `algebraicPureStates`, `transcendentalPureStates`,
  `algebraicPureStates_union_transcendentalPureStates`,
  `disjoint_algebraicPureStates_transcendentalPureStates`.
- `main_arxiv_r1.tex` (Methods, lines 886–921): `exists_algebraicPureState_norm_sub_lt`,
  `exists_seq_algebraicPureState_tendsto`.
- `main_arxiv_r1.tex` (Methods, lines 925–935, 1195, 2396):
  `IsAlgebraicOp`, `isAlgebraicOp_id`, `IsAlgebraicOp.comp`, `IsAlgebraicOp.apply_isAlgebraicState`,
  `isAlgebraic_exp_rat_mul_pi_mul_I`, `singleQubitGateOp`, `hadamardMat2`, `phaseSMat2`,
  `tGateMat2`, `rotZPiMat2`, `rotXPiMat2`, `rotYPiMat2`, `cnotGateOp`, `FaultTolerantGate`,
  `evalCircuit`, `evalCircuit_mem_algebraicPureStates`.
- `main_arxiv_r1.tex` (Methods & Numerical setup, lines 1883–1887, 2505–2516):
  `isAlgebraic_star_iff`,
  `isAlgebraic_iff_re_im`, `isAlgebraicState_iff_re_im`, `isAlgebraic_norm_of_isAlgebraic`,
  `isAlgebraic_polar_iff`, `exists_isPhaseFixed_algebraic`, `finBoolEquivFinPow`,
  `qubitEquivQudit`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2501_17061

section AlgebraicNumbersAndStates

private lemma isAlgebraic_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isAlgebraic_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isAlgebraic_complex_I : IsAlgebraic ℚ Complex.I :=
  (Complex.isIntegral_I ℚ).isAlgebraic

private lemma isAlgebraic_ofReal_iff {r : ℝ} : IsAlgebraic ℚ (r : ℂ) ↔ IsAlgebraic ℚ r :=
  isAlgebraic_algebraMap_iff Complex.ofReal_injective

private lemma isAlgebraic_sqrt_two : IsAlgebraic ℚ (Real.sqrt 2) := by
  have hsq : IsAlgebraic ℚ (Real.sqrt 2 ^ 2) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact isAlgebraic_natCast 2
  exact hsq.of_pow two_pos

/-- A state vector $\psi \in \ell^2(\iota, \mathbb{C})$ is an algebraic state if every
computational-basis coordinate $\psi(k)$ is algebraic over $\mathbb{Q}$. -/
def IsAlgebraicState {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∀ k, IsAlgebraic ℚ (ψ.ofLp k)

/-- Definitional unfolding of `IsAlgebraicState`. -/
lemma isAlgebraicState_def {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    IsAlgebraicState ψ ↔ ∀ k, IsAlgebraic ℚ (ψ.ofLp k) :=
  Iff.rfl

/-- Coordinate characterization of `IsAlgebraicState`. -/
@[simp, grind =]
lemma isAlgebraicState_iff {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    IsAlgebraicState ψ ↔ ∀ k, IsAlgebraic ℚ (ψ.ofLp k) :=
  Iff.rfl

/-- The zero vector in `EuclideanSpace ℂ ι` is an algebraic state. -/
lemma isAlgebraicState_zero {ι : Type*} :
    IsAlgebraicState (0 : EuclideanSpace ℂ ι) := by
  intro k
  simpa using isAlgebraic_zero

/-- Any single-coordinate basis vector with an algebraic coefficient is an algebraic state. -/
lemma isAlgebraicState_single {ι : Type*} [DecidableEq ι] (i : ι) {c : ℂ}
    (hc : IsAlgebraic ℚ c) :
    IsAlgebraicState (EuclideanSpace.single i c) := by
  intro k
  rw [PiLp.single_apply]
  split_ifs
  · exact hc
  · exact isAlgebraic_zero

/-- Every computational-basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$ is an algebraic state. -/
lemma isAlgebraicState_ket {n : ℕ} (x : Fin n → Bool) :
    IsAlgebraicState (QuantumInformation.ket x) := by
  intro y
  rw [QuantumInformation.ket_apply]
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- The sum of two algebraic states is an algebraic state. -/
lemma IsAlgebraicState.add {ι : Type*} {ψ φ : EuclideanSpace ℂ ι}
    (hψ : IsAlgebraicState ψ) (hφ : IsAlgebraicState φ) :
    IsAlgebraicState (ψ + φ) := by
  intro k
  simpa using (hψ k).add (hφ k)

/-- Negating an algebraic state yields an algebraic state. -/
lemma IsAlgebraicState.neg {ι : Type*} {ψ : EuclideanSpace ℂ ι}
    (hψ : IsAlgebraicState ψ) :
    IsAlgebraicState (-ψ) := by
  intro k
  simpa using (hψ k).neg

/-- The difference of two algebraic states is an algebraic state. -/
lemma IsAlgebraicState.sub {ι : Type*} {ψ φ : EuclideanSpace ℂ ι}
    (hψ : IsAlgebraicState ψ) (hφ : IsAlgebraicState φ) :
    IsAlgebraicState (ψ - φ) := by
  intro k
  simpa using (hψ k).sub (hφ k)

/-- Scaling an algebraic state by an algebraic scalar yields an algebraic state. -/
lemma IsAlgebraicState.smul {ι : Type*} {c : ℂ} (hc : IsAlgebraic ℚ c)
    {ψ : EuclideanSpace ℂ ι} (hψ : IsAlgebraicState ψ) :
    IsAlgebraicState (c • ψ) := by
  intro k
  simpa using hc.mul (hψ k)

/-- Scaling by a nonzero algebraic complex scalar preserves and reflects `IsAlgebraicState`. -/
lemma isAlgebraicState_smul_iff {ι : Type*} {c : ℂ} (hc0 : c ≠ 0) (hc : IsAlgebraic ℚ c)
    (ψ : EuclideanSpace ℂ ι) :
    IsAlgebraicState (c • ψ) ↔ IsAlgebraicState ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hc⟩
  have hinv : c⁻¹ • (c • ψ) = ψ := inv_smul_smul₀ hc0 ψ
  rw [← hinv]
  exact h.smul hc.inv

/-- The set $\mathbb{P}_A$ of normalized algebraic pure states on a finite index type $\iota$. -/
def algebraicPureStates (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℂ ι) :=
  {ψ | QuantumInformation.IsNormalizedState ψ ∧ IsAlgebraicState ψ}

/-- Definitional unfolding of `algebraicPureStates`. -/
lemma algebraicPureStates_def (ι : Type*) [Fintype ι] :
    algebraicPureStates ι = {ψ | QuantumInformation.IsNormalizedState ψ ∧ IsAlgebraicState ψ} :=
  rfl

/-- Membership characterization for `algebraicPureStates`. -/
@[simp, grind =]
lemma mem_algebraicPureStates_iff {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ algebraicPureStates ι ↔ QuantumInformation.IsNormalizedState ψ ∧ IsAlgebraicState ψ :=
  Iff.rfl

/-- The set $\mathbb{P}_{\overline{A}}$ of normalized transcendental pure states on a finite index
type $\iota$ (normalized states having at least one transcendental computational-basis
amplitude). -/
def transcendentalPureStates (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℂ ι) :=
  {ψ | QuantumInformation.IsNormalizedState ψ ∧ ¬ IsAlgebraicState ψ}

/-- Definitional unfolding of `transcendentalPureStates`. -/
lemma transcendentalPureStates_def (ι : Type*) [Fintype ι] :
    transcendentalPureStates ι =
      {ψ | QuantumInformation.IsNormalizedState ψ ∧ ¬ IsAlgebraicState ψ} :=
  rfl

/-- Membership characterization for `transcendentalPureStates`. -/
@[simp, grind =]
lemma mem_transcendentalPureStates_iff {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ transcendentalPureStates ι ↔
      QuantumInformation.IsNormalizedState ψ ∧ ¬ IsAlgebraicState ψ :=
  Iff.rfl

/-- Every normalized pure state belongs to either $\mathbb{P}_A$ or $\mathbb{P}_{\overline{A}}$. -/
theorem algebraicPureStates_union_transcendentalPureStates (ι : Type*) [Fintype ι] :
    algebraicPureStates ι ∪ transcendentalPureStates ι =
      {ψ | QuantumInformation.IsNormalizedState ψ} := by
  ext ψ
  simp only [Set.mem_union, mem_algebraicPureStates_iff, mem_transcendentalPureStates_iff,
    Set.mem_ofPred_eq]
  tauto

/-- The sets $\mathbb{P}_A$ and $\mathbb{P}_{\overline{A}}$ are disjoint. -/
theorem disjoint_algebraicPureStates_transcendentalPureStates (ι : Type*) [Fintype ι] :
    Disjoint (algebraicPureStates ι) (transcendentalPureStates ι) := by
  rw [Set.disjoint_left]
  intro ψ hA hT
  exact hT.2 hA.2

/-- Every computational-basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$ is a normalized state. -/
lemma isNormalizedState_ket {n : ℕ} (x : Fin n → Bool) :
    QuantumInformation.IsNormalizedState (QuantumInformation.ket x) := by
  rw [QuantumInformation.isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ),
    QuantumInformation.inner_ket_left, QuantumInformation.ket_apply]
  simp

/-- Every computational-basis ket $|x\rangle$ belongs to $\mathbb{P}_A$. -/
lemma ket_mem_algebraicPureStates {n : ℕ} (x : Fin n → Bool) :
    QuantumInformation.ket x ∈ algebraicPureStates (Fin n → Bool) :=
  ⟨isNormalizedState_ket x, isAlgebraicState_ket x⟩

/-- Complex conjugation preserves and reflects algebraicity over $\mathbb{Q}$. -/
theorem isAlgebraic_star_iff {z : ℂ} :
    IsAlgebraic ℚ (star z) ↔ IsAlgebraic ℚ z := by
  have hconj : ∀ w : ℂ, IsAlgebraic ℚ w → IsAlgebraic ℚ (star w) := fun w hw ↦
    hw.algHom (starRingEnd ℂ).toRatAlgHom
  exact ⟨fun h ↦ by simpa using hconj (star z) h, hconj z⟩

/-- A complex number $z$ is algebraic over $\mathbb{Q}$ if and only if both $\mathrm{Re}(z)$ and
$\mathrm{Im}(z)$ are algebraic over $\mathbb{Q}$. -/
theorem isAlgebraic_iff_re_im {z : ℂ} :
    IsAlgebraic ℚ z ↔ IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ z.im := by
  refine ⟨fun hz ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · have hstar : IsAlgebraic ℚ (star z) := isAlgebraic_star_iff.mpr hz
    have htwo_inv : IsAlgebraic ℚ ((2 : ℂ)⁻¹) := (isAlgebraic_natCast 2).inv
    have hre_eq : (z.re : ℂ) = (z + star z) * (2 : ℂ)⁻¹ := by
      apply Complex.ext
      · simp
        ring
      · simp
    have him_eq : (z.im : ℂ) = (z - star z) * (-Complex.I) * (2 : ℂ)⁻¹ := by
      apply Complex.ext
      · simp
        ring
      · simp
    have hreC : IsAlgebraic ℚ (z.re : ℂ) := hre_eq ▸ (hz.add hstar).mul htwo_inv
    have himC : IsAlgebraic ℚ (z.im : ℂ) :=
      him_eq ▸ ((hz.sub hstar).mul isAlgebraic_complex_I.neg).mul htwo_inv
    exact ⟨isAlgebraic_ofReal_iff.mp hreC, isAlgebraic_ofReal_iff.mp himC⟩
  · rw [← Complex.re_add_im z]
    exact (isAlgebraic_ofReal_iff.mpr hre).add
      ((isAlgebraic_ofReal_iff.mpr him).mul isAlgebraic_complex_I)

/-- A state vector $\psi$ is algebraic if and only if the real and imaginary parts of every
coordinate $\psi(k)$ are algebraic over $\mathbb{Q}$. -/
theorem isAlgebraicState_iff_re_im {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    IsAlgebraicState ψ ↔
      ∀ k, IsAlgebraic ℚ (ψ.ofLp k).re ∧ IsAlgebraic ℚ (ψ.ofLp k).im := by
  simp only [isAlgebraicState_iff, isAlgebraic_iff_re_im]

/-- If $z \in \mathbb{C}$ is algebraic over $\mathbb{Q}$, then its modulus $\|z\| \in \mathbb{R}$
is algebraic over $\mathbb{Q}$. -/
theorem isAlgebraic_norm_of_isAlgebraic {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ ‖z‖ := by
  obtain ⟨hre, him⟩ := isAlgebraic_iff_re_im.mp hz
  have hsq : IsAlgebraic ℚ (‖z‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    exact (hre.mul hre).add (him.mul him)
  exact hsq.of_pow two_pos

/-- Polar characterization of algebraic numbers: for $r \ge 0$, $r e^{i\varphi}$ is algebraic
over $\mathbb{Q}$ if and only if $r$ is algebraic over $\mathbb{Q}$ and, whenever $r \ne 0$, both
$\cos\varphi$ and $\sin\varphi$ are algebraic over $\mathbb{Q}$. -/
theorem isAlgebraic_polar_iff {r φ : ℝ} (hr0 : 0 ≤ r) :
    IsAlgebraic ℚ ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ↔
      IsAlgebraic ℚ r ∧ (r ≠ 0 → IsAlgebraic ℚ (Real.cos φ) ∧ IsAlgebraic ℚ (Real.sin φ)) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  have hexp_norm : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hznorm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, hexp_norm, mul_one]
  have hexp_re_im : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  refine ⟨fun hz ↦ ?_, fun ⟨hr, htrig⟩ ↦ ?_⟩
  · have hr : IsAlgebraic ℚ r := by
      rw [← hznorm]
      exact isAlgebraic_norm_of_isAlgebraic hz
    refine ⟨hr, fun hr_ne ↦ ?_⟩
    have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    have hexp_eq : Complex.exp (Complex.I * (φ : ℂ)) = (r : ℂ)⁻¹ * z := by
      dsimp [z]
      rw [← mul_assoc, inv_mul_cancel₀ hrC_ne, one_mul]
    have hexp_alg : IsAlgebraic ℚ (Complex.exp (Complex.I * (φ : ℂ))) :=
      hexp_eq ▸ (isAlgebraic_ofReal_iff.mpr hr).inv.mul hz
    obtain ⟨hre, him⟩ := isAlgebraic_iff_re_im.mp hexp_alg
    have hre_val : (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
      rw [hexp_re_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him_val : (Complex.exp (Complex.I * (φ : ℂ))).im = Real.sin φ := by
      rw [hexp_re_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    exact ⟨hre_val ▸ hre, him_val ▸ him⟩
  · rcases eq_or_ne r 0 with rfl | hr_ne
    · simp only [z, Complex.ofReal_zero, zero_mul]
      exact isAlgebraic_zero
    · obtain ⟨hcos, hsin⟩ := htrig hr_ne
      have hexp_alg : IsAlgebraic ℚ (Complex.exp (Complex.I * (φ : ℂ))) := by
        rw [hexp_re_im]
        exact (isAlgebraic_ofReal_iff.mpr hcos).add
          ((isAlgebraic_ofReal_iff.mpr hsin).mul isAlgebraic_complex_I)
      exact (isAlgebraic_ofReal_iff.mpr hr).mul hexp_alg

/-- Every coordinate modulus $\|\psi(k)\|$ of an algebraic state is algebraic over $\mathbb{Q}$. -/
lemma IsAlgebraicState.norm_ofLp {ι : Type*} {ψ : EuclideanSpace ℂ ι}
    (hψ : IsAlgebraicState ψ) (k : ι) :
    IsAlgebraic ℚ ‖ψ.ofLp k‖ :=
  isAlgebraic_norm_of_isAlgebraic (hψ k)

/-- Multiplying a state by an algebraic global phase $e^{i\theta}$ preserves and reflects
`IsAlgebraicState`. -/
lemma isAlgebraicState_smul_exp_of_isAlgebraic {ι : Type*} {θ : ℝ}
    (hθ : IsAlgebraic ℚ (Complex.exp (Complex.I * (θ : ℂ))))
    (ψ : EuclideanSpace ℂ ι) :
    IsAlgebraicState (Complex.exp (Complex.I * (θ : ℂ)) • ψ) ↔ IsAlgebraicState ψ :=
  isAlgebraicState_smul_iff (Complex.exp_ne_zero _) hθ ψ

/-- Global phase fixing in $\mathbb{P}_A$: any normalized algebraic pure state $\psi$ on a finite
linearly ordered basis admits a global phase $\theta \in \mathbb{R}$ such that
$\psi_0 = e^{i\theta}\psi \in \mathbb{P}_A$ has its earliest nonzero coordinate strictly positive
and real. -/
theorem exists_isPhaseFixed_algebraic {ι : Type*} [Fintype ι] [LinearOrder ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : QuantumInformation.IsNormalizedState ψ)
    (halg : IsAlgebraicState ψ) :
    ∃ θ : ℝ,
      let ψ₀ := Complex.exp (Complex.I * (θ : ℂ)) • ψ
      IsAlgebraicState ψ₀ ∧ QuantumInformation.IsNormalizedState ψ₀ ∧
        ∃ k₀ : ι, ψ₀.ofLp k₀ ≠ 0 ∧ (∀ j < k₀, ψ₀.ofLp j = 0) ∧
          (ψ₀.ofLp k₀).im = 0 ∧ 0 < (ψ₀.ofLp k₀).re := by
  classical
  let s : Finset ι := Finset.univ.filter (fun k ↦ ψ.ofLp k ≠ 0)
  have hs : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hψ.ne_zero
    ext k
    have hk : k ∉ s := by simp [hemp]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    exact hk
  let k₀ : ι := s.min' hs
  have hk₀_ne : ψ.ofLp k₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hk₀_min : ∀ j < k₀, ψ.ofLp j = 0 := by
    intro j hj
    by_contra hj_ne
    exact not_le_of_gt hj
      (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
  let z : ℂ := ψ.ofLp k₀
  let θ : ℝ := -Complex.arg z
  have hz_polar : (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
    have h := Complex.norm_mul_cos_add_sin_mul_I z
    rw [← Complex.exp_mul_I] at h
    simpa [mul_comm] using h
  have hexp_mul : Complex.exp (Complex.I * (θ : ℂ)) * z = (‖z‖ : ℂ) := by
    have hθ_eq : Complex.I * (θ : ℂ) = -(Complex.I * (Complex.arg z : ℂ)) := by
      dsimp [θ]
      push_cast
      ring
    calc Complex.exp (Complex.I * (θ : ℂ)) * z
      _ = Complex.exp (-(Complex.I * (Complex.arg z : ℂ))) *
            ((‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ))) := by
          rw [hθ_eq, hz_polar]
      _ = (‖z‖ : ℂ) * (Complex.exp (-(Complex.I * (Complex.arg z : ℂ))) *
            Complex.exp (Complex.I * (Complex.arg z : ℂ))) := by ring
      _ = (‖z‖ : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add, neg_add_cancel]
      _ = (‖z‖ : ℂ) := by simp
  have hθ_alg : IsAlgebraic ℚ (Complex.exp (Complex.I * (θ : ℂ))) := by
    have hexp_eq : Complex.exp (Complex.I * (θ : ℂ)) = (‖z‖ : ℂ) * z⁻¹ := by
      rw [← hexp_mul, mul_assoc, mul_inv_cancel₀ hk₀_ne, mul_one]
    rw [hexp_eq]
    exact (isAlgebraic_ofReal_iff.mpr (isAlgebraic_norm_of_isAlgebraic (halg k₀))).mul
      (halg k₀).inv
  let ψ₀ : EuclideanSpace ℂ ι := Complex.exp (Complex.I * (θ : ℂ)) • ψ
  have hψ₀_alg : IsAlgebraicState ψ₀ :=
    (isAlgebraicState_smul_exp_of_isAlgebraic hθ_alg ψ).mpr halg
  have hψ₀_norm : QuantumInformation.IsNormalizedState ψ₀ := by
    have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [QuantumInformation.isNormalizedState_iff, norm_smul, hexp_norm, one_mul, hψ.norm_eq_one]
  have hψ₀_k₀ : ψ₀.ofLp k₀ = (‖z‖ : ℂ) := by
    simp only [ψ₀, PiLp.smul_apply, smul_eq_mul]
    exact hexp_mul
  refine ⟨θ, hψ₀_alg, hψ₀_norm, k₀, ?_, ?_, ?_, ?_⟩
  · rw [hψ₀_k₀]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk₀_ne)
  · intro j hj
    simp [hk₀_min j hj]
  · rw [hψ₀_k₀, Complex.ofReal_im]
  · rw [hψ₀_k₀, Complex.ofReal_re]
    exact norm_pos_iff.mpr hk₀_ne

end AlgebraicNumbersAndStates

section AsymptoticDensity

/-- Norm-topology density of $\mathbb{P}_A$: every normalized pure state $\psi$ on a finite basis
can be approximated arbitrarily closely in $\ell^2$ norm by a normalized algebraic state
$\varphi \in \mathbb{P}_A$. -/
theorem exists_algebraicPureState_norm_sub_lt {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : QuantumInformation.IsNormalizedState ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ ∈ algebraicPureStates ι, ‖φ - ψ‖ < ε := by
  have hne_ι : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hψ.ne_zero (by ext k; exact IsEmpty.elim hemp k)
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  let η : ℝ := min (ε / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  let δ : ℝ := η / (Fintype.card ι : ℝ)
  have hδ_pos : 0 < δ := div_pos hη_pos hcard_pos
  have hex_re : ∀ k : ι, ∃ q : ℚ, |(q : ℝ) - (ψ.ofLp k).re| < δ := fun k ↦ by
    obtain ⟨q, hq₁, hq₂⟩ :=
      exists_rat_btwn (by linarith : (ψ.ofLp k).re - δ < (ψ.ofLp k).re + δ)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hex_im : ∀ k : ι, ∃ q : ℚ, |(q : ℝ) - (ψ.ofLp k).im| < δ := fun k ↦ by
    obtain ⟨q, hq₁, hq₂⟩ :=
      exists_rat_btwn (by linarith : (ψ.ofLp k).im - δ < (ψ.ofLp k).im + δ)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q₁ hq₁ using hex_re
  choose q₂ hq₂ using hex_im
  let φ₀ : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 (fun k ↦ (q₁ k : ℂ) + Complex.I * (q₂ k : ℂ))
  have hcoord : ∀ k : ι, ‖(φ₀ - ψ).ofLp k‖ < 2 * δ := fun k ↦ by
    have hre : ((φ₀ - ψ).ofLp k).re = (q₁ k : ℝ) - (ψ.ofLp k).re := by simp [φ₀]
    have him : ((φ₀ - ψ).ofLp k).im = (q₂ k : ℝ) - (ψ.ofLp k).im := by simp [φ₀]
    calc ‖(φ₀ - ψ).ofLp k‖
      _ ≤ |((φ₀ - ψ).ofLp k).re| + |((φ₀ - ψ).ofLp k).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |(q₁ k : ℝ) - (ψ.ofLp k).re| + |(q₂ k : ℝ) - (ψ.ofLp k).im| := by rw [hre, him]
      _ < δ + δ := add_lt_add (hq₁ k) (hq₂ k)
      _ = 2 * δ := by ring
  have hdist₀ : ‖φ₀ - ψ‖ < 2 * η := by
    have hsq : ‖φ₀ - ψ‖ ^ 2 < (2 * η) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ k : ι, ‖(φ₀ - ψ).ofLp k‖ ^ 2
        _ < ∑ _k : ι, (2 * δ) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
              sq_lt_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]
                exact hcoord k)
        _ = (Fintype.card ι : ℝ) * (2 * δ) ^ 2 := by simp
        _ ≤ (Fintype.card ι : ℝ) ^ 2 * (2 * δ) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = ((Fintype.card ι : ℝ) * (2 * δ)) ^ 2 := by ring
        _ = (2 * η) ^ 2 := by
            dsimp [δ]
            rw [mul_left_comm, mul_div_cancel₀ _ hcard_pos.ne']
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hnorm_pos : 0 < ‖φ₀‖ := by
    have htri : ‖ψ‖ ≤ ‖φ₀ - ψ‖ + ‖φ₀‖ := by
      calc ‖ψ‖ = ‖(ψ - φ₀) + φ₀‖ := by congr 1; abel
        _ ≤ ‖ψ - φ₀‖ + ‖φ₀‖ := norm_add_le _ _
        _ = ‖φ₀ - ψ‖ + ‖φ₀‖ := by rw [norm_sub_rev]
    rw [hψ.norm_eq_one] at htri
    linarith [min_le_right (ε / 4) (1 / 4)]
  let φ : EuclideanSpace ℂ ι := ((‖φ₀‖ : ℝ)⁻¹ : ℂ) • φ₀
  have hφ_eq : φ = ‖φ₀‖⁻¹ • φ₀ := by
    dsimp [φ]
    rw [← Complex.ofReal_inv, Complex.coe_smul]
  have hφ_norm : QuantumInformation.IsNormalizedState φ := by
    rw [hφ_eq]
    exact QuantumInformation.isNormalizedState_smul_inv_norm (norm_pos_iff.mp hnorm_pos)
  have hφ₀_alg : IsAlgebraicState φ₀ := fun k ↦
    (isAlgebraic_ratCast ℚ (q₁ k)).add
      (isAlgebraic_complex_I.mul (isAlgebraic_ratCast ℚ (q₂ k)))
  have hnorm_alg : IsAlgebraic ℚ ‖φ₀‖ := by
    let qsum : ℚ := ∑ k : ι, (q₁ k ^ 2 + q₂ k ^ 2)
    have hsq_eq : ‖φ₀‖ ^ 2 = (qsum : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [qsum, Rat.cast_sum, Rat.cast_add, Rat.cast_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [φ₀]
      ring
    have hsq_alg : IsAlgebraic ℚ (‖φ₀‖ ^ 2) := by
      rw [hsq_eq]
      exact isAlgebraic_ratCast ℚ qsum
    exact hsq_alg.of_pow two_pos
  have hφ_alg : IsAlgebraicState φ :=
    hφ₀_alg.smul (isAlgebraic_ofReal_iff.mpr hnorm_alg).inv
  have hsub : ‖φ - φ₀‖ ≤ ‖φ₀ - ψ‖ := by
    have heq : φ - φ₀ = (‖φ₀‖⁻¹ - 1) • φ₀ := by
      rw [hφ_eq, sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs,
      ← abs_of_nonneg (norm_nonneg φ₀), ← abs_mul, sub_mul]
    simp only [abs_norm]
    rw [inv_mul_cancel₀ hnorm_pos.ne', one_mul, ← hψ.norm_eq_one]
    exact (abs_norm_sub_norm_le ψ φ₀).trans (by rw [norm_sub_rev])
  refine ⟨φ, ⟨hφ_norm, hφ_alg⟩, ?_⟩
  calc ‖φ - ψ‖ = ‖(φ - φ₀) + (φ₀ - ψ)‖ := by congr 1; abel
    _ ≤ ‖φ - φ₀‖ + ‖φ₀ - ψ‖ := norm_add_le _ _
    _ ≤ ‖φ₀ - ψ‖ + ‖φ₀ - ψ‖ := by linarith
    _ = 2 * ‖φ₀ - ψ‖ := by ring
    _ < 2 * (2 * η) := by linarith
    _ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 4)]

/-- Every normalized pure state $\psi$ on a finite basis is the $\ell^2$-norm limit of a sequence
of normalized algebraic pure states in $\mathbb{P}_A$. -/
theorem exists_seq_algebraicPureState_tendsto {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : QuantumInformation.IsNormalizedState ψ) :
    ∃ φ : ℕ → EuclideanSpace ℂ ι,
      (∀ n, φ n ∈ algebraicPureStates ι) ∧
        Filter.Tendsto (fun n ↦ ‖φ n - ψ‖) Filter.atTop (nhds 0) := by
  have hex : ∀ n : ℕ, ∃ φn ∈ algebraicPureStates ι, ‖φn - ψ‖ < 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_algebraicPureState_norm_sub_lt hψ (by positivity)
  choose φ hφ_mem hφ_dist using hex
  refine ⟨φ, hφ_mem, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1_lt : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith
  exact (hφ_dist n).trans h1

end AsymptoticDensity

section AlgebraicOperatorsAndCircuits

/-- A linear operator $O$ on `EuclideanSpace ℂ ι` is algebraic if all of its computational-basis
matrix elements $\langle j | O | k \rangle$ are algebraic over $\mathbb{Q}$. -/
def IsAlgebraicOp {ι : Type*} [Fintype ι]
    (O : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) : Prop :=
  ∀ j k, IsAlgebraic ℚ
    (⟪EuclideanSpace.basisFun ι ℂ j, O (EuclideanSpace.basisFun ι ℂ k)⟫_ℂ)

/-- Definitional unfolding of `IsAlgebraicOp`. -/
lemma isAlgebraicOp_def {ι : Type*} [Fintype ι]
    (O : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) :
    IsAlgebraicOp O ↔
      ∀ j k, IsAlgebraic ℚ
        (⟪EuclideanSpace.basisFun ι ℂ j, O (EuclideanSpace.basisFun ι ℂ k)⟫_ℂ) :=
  Iff.rfl

/-- Characterization of `IsAlgebraicOp` in terms of computational-basis matrix entries. -/
@[simp, grind =]
lemma isAlgebraicOp_iff {ι : Type*} [Fintype ι]
    (O : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) :
    IsAlgebraicOp O ↔
      ∀ j k, IsAlgebraic ℚ
        (⟪EuclideanSpace.basisFun ι ℂ j, O (EuclideanSpace.basisFun ι ℂ k)⟫_ℂ) :=
  Iff.rfl

/-- Coordinate characterization of `IsAlgebraicOp` via `EuclideanSpace.single`. -/
lemma isAlgebraicOp_iff_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) :
    IsAlgebraicOp O ↔ ∀ j k, IsAlgebraic ℚ ((O (EuclideanSpace.single k 1)).ofLp j) := by
  simp only [isAlgebraicOp_iff, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul]

/-- The identity operator on `EuclideanSpace ℂ ι` is algebraic. -/
lemma isAlgebraicOp_id {ι : Type*} [Fintype ι] :
    IsAlgebraicOp (LinearMap.id : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) := by
  classical
  rw [isAlgebraicOp_iff_ofLp]
  intro j k
  rw [LinearMap.id_apply, PiLp.single_apply]
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- The composition of two algebraic operators is algebraic. -/
lemma IsAlgebraicOp.comp {ι : Type*} [Fintype ι]
    {O₁ O₂ : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι}
    (h₁ : IsAlgebraicOp O₁) (h₂ : IsAlgebraicOp O₂) :
    IsAlgebraicOp (O₁ ∘ₗ O₂) := by
  intro j k
  let b := EuclideanSpace.basisFun ι ℂ
  have hdecomp : O₂ (b k) = ∑ m : ι, ⟪b m, O₂ (b k)⟫_ℂ • b m := by
    conv_lhs => rw [← b.sum_repr (O₂ (b k))]
    simp [OrthonormalBasis.repr_apply_apply]
  have happly : O₁ (O₂ (b k)) = ∑ m : ι, ⟪b m, O₂ (b k)⟫_ℂ • O₁ (b m) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    simp_rw [map_smul]
  rw [LinearMap.comp_apply, happly, inner_sum]
  refine isAlgebraic_sum Finset.univ _ fun m _ ↦ ?_
  rw [inner_smul_right]
  exact (h₂ m k).mul (h₁ j m)

/-- An algebraic operator maps every algebraic state to an algebraic state. -/
lemma IsAlgebraicOp.apply_isAlgebraicState {ι : Type*} [Fintype ι]
    {O : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι} (hO : IsAlgebraicOp O)
    {ψ : EuclideanSpace ℂ ι} (hψ : IsAlgebraicState ψ) :
    IsAlgebraicState (O ψ) := by
  intro j
  let b := EuclideanSpace.basisFun ι ℂ
  have hdecomp : ψ = ∑ k : ι, ψ.ofLp k • b k := by
    conv_lhs => rw [← b.sum_repr ψ]
    simp [b, OrthonormalBasis.repr_apply_apply]
  have happly : O ψ = ∑ k : ι, ψ.ofLp k • O (b k) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    simp_rw [map_smul]
  have hcoord : (O ψ).ofLp j = ⟪b j, O ψ⟫_ℂ := (EuclideanSpace.basisFun_inner ι ℂ (O ψ) j).symm
  rw [hcoord, happly, inner_sum]
  refine isAlgebraic_sum Finset.univ _ fun k _ ↦ ?_
  rw [inner_smul_right]
  exact (hψ k).mul (hO j k)

/-- For every rational number $q \in \mathbb{Q}$, $e^{i q \pi}$ is algebraic over $\mathbb{Q}$. -/
theorem isAlgebraic_exp_rat_mul_pi_mul_I (q : ℚ) :
    IsAlgebraic ℚ (Complex.exp ((q : ℂ) * Real.pi * Complex.I)) := by
  have hpow : Complex.exp ((q : ℂ) * Real.pi * Complex.I) ^ (2 * q.den) = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : ((2 * q.den : ℕ) : ℂ) * ((q : ℂ) * Real.pi * Complex.I) =
        (q.num : ℂ) * (2 * Real.pi * Complex.I) := by
      have hden : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by
        exact_mod_cast q.den_mul_eq_num
      calc ((2 * q.den : ℕ) : ℂ) * ((q : ℂ) * Real.pi * Complex.I)
        _ = 2 * ((q.den : ℂ) * (q : ℂ)) * Real.pi * Complex.I := by push_cast; ring
        _ = 2 * (q.num : ℂ) * Real.pi * Complex.I := by rw [hden]
        _ = (q.num : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  exact (hpow ▸ isAlgebraic_one).of_pow (by positivity : 0 < 2 * q.den)

/-- For every rational number $q \in \mathbb{Q}$, $\cos(q \pi)$ is algebraic over $\mathbb{Q}$. -/
lemma isAlgebraic_cos_rat_mul_pi (q : ℚ) :
    IsAlgebraic ℚ (Real.cos ((q : ℝ) * Real.pi)) := by
  have hexp := isAlgebraic_exp_rat_mul_pi_mul_I q
  have heq : (Complex.exp ((q : ℂ) * Real.pi * Complex.I)).re = Real.cos ((q : ℝ) * Real.pi) := by
    have h1 : (q : ℂ) * Real.pi * Complex.I = (((q : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  exact heq ▸ (isAlgebraic_iff_re_im.mp hexp).1

/-- For every rational number $q \in \mathbb{Q}$, $\sin(q \pi)$ is algebraic over $\mathbb{Q}$. -/
lemma isAlgebraic_sin_rat_mul_pi (q : ℚ) :
    IsAlgebraic ℚ (Real.sin ((q : ℝ) * Real.pi)) := by
  have hexp := isAlgebraic_exp_rat_mul_pi_mul_I q
  have heq : (Complex.exp ((q : ℂ) * Real.pi * Complex.I)).im = Real.sin ((q : ℝ) * Real.pi) := by
    have h1 : (q : ℂ) * Real.pi * Complex.I = (((q : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  exact heq ▸ (isAlgebraic_iff_re_im.mp hexp).2

/-- Lifting a $2 \times 2$ single-qubit matrix $U : \mathrm{Matrix}\,\mathrm{Bool}\,\mathrm{Bool}\,
\mathbb{C}$ to a linear operator on the $n$-qubit space $\mathrm{QubitSpace}(n)$ acting on qubit
`target`. -/
def singleQubitGateOp (n : ℕ) (target : Fin n) (U : Matrix Bool Bool ℂ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦
    ∑ b : Bool, U (x target) b * ψ.ofLp (Function.update x target b))
  map_add' ψ φ := by
    ext x
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_left_comm]

/-- Definitional expansion of `singleQubitGateOp`. -/
lemma singleQubitGateOp_def (n : ℕ) (target : Fin n) (U : Matrix Bool Bool ℂ)
    (ψ : QuantumInformation.QubitSpace n) :
    singleQubitGateOp n target U ψ =
      WithLp.toLp 2 (fun x ↦
        ∑ b : Bool, U (x target) b * ψ.ofLp (Function.update x target b)) :=
  rfl

/-- Coordinate evaluation of `singleQubitGateOp`. -/
@[simp, grind =]
lemma singleQubitGateOp_apply (n : ℕ) (target : Fin n) (U : Matrix Bool Bool ℂ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (singleQubitGateOp n target U ψ).ofLp x =
      ∑ b : Bool, U (x target) b * ψ.ofLp (Function.update x target b) :=
  rfl

/-- Coordinate expansion of `singleQubitGateOp` into diagonal and bit-flipped amplitudes. -/
lemma singleQubitGateOp_apply_bitFlip (n : ℕ) (target : Fin n) (U : Matrix Bool Bool ℂ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (singleQubitGateOp n target U ψ).ofLp x =
      U (x target) (x target) * ψ.ofLp x +
        U (x target) (!x target) * ψ.ofLp (QuantumInformation.bitFlip target x) := by
  rw [singleQubitGateOp_apply, Fintype.sum_bool]
  cases hx : x target
  · have hupd : Function.update x target false = x := by
      rw [← hx, Function.update_eq_self]
    simp [QuantumInformation.bitFlip_apply, hx, hupd, add_comm]
  · have hupd : Function.update x target true = x := by
      rw [← hx, Function.update_eq_self]
    simp [QuantumInformation.bitFlip_apply, hx, hupd]

/-- A single-qubit gate `singleQubitGateOp n target U` is an algebraic operator whenever every
entry of $U$ is algebraic over $\mathbb{Q}$. -/
lemma isAlgebraicOp_singleQubitGateOp (n : ℕ) (target : Fin n) (U : Matrix Bool Bool ℂ)
    (hU : ∀ a b, IsAlgebraic ℚ (U a b)) :
    IsAlgebraicOp (singleQubitGateOp n target U) := by
  rw [isAlgebraicOp_iff_ofLp]
  intro j k
  rw [singleQubitGateOp_apply]
  refine isAlgebraic_sum Finset.univ _ fun b _ ↦ ?_
  refine (hU (j target) b).mul ?_
  rw [PiLp.single_apply]
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- Any unitary $2 \times 2$ single-qubit gate ($U^\dagger U = I_2$) preserves inner products on
$\mathrm{QubitSpace}(n)$. -/
lemma inner_singleQubitGateOp (n : ℕ) (target : Fin n) (U : Matrix Bool Bool ℂ)
    (hU : Uᴴ * U = 1) (ψ φ : QuantumInformation.QubitSpace n) :
    ⟪singleQubitGateOp n target U ψ, singleQubitGateOp n target U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have hentry : ∀ a b : Bool,
      star (U true a) * U true b + star (U false a) * U false b = if a = b then 1 else 0 := by
    intro a b
    have h := congr_fun (congr_fun hU a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have h00 := hentry false false
  have h01 := hentry false true
  have h10 := hentry true false
  have h11 := hentry true true
  simp only [ite_true, Bool.false_eq_true, ite_false, Bool.true_eq_false] at h00 h01 h10 h11
  let f : (Fin n → Bool) → ℂ := fun x ↦
    (singleQubitGateOp n target U φ).ofLp x * star ((singleQubitGateOp n target U ψ).ofLp x)
  let g : (Fin n → Bool) → ℂ := fun x ↦ φ.ofLp x * star (ψ.ofLp x)
  have hpair : ∀ x : Fin n → Bool,
      f x + f (QuantumInformation.bitFlip target x) =
        g x + g (QuantumInformation.bitFlip target x) := by
    intro x
    let y := QuantumInformation.bitFlip target x
    have hy_target : y target = !x target := QuantumInformation.bitFlip_same target x
    have hy_flip : QuantumInformation.bitFlip target y = x :=
      QuantumInformation.bitFlip_bitFlip target x
    have hfx : f x =
        (U (x target) (x target) * φ.ofLp x + U (x target) (!x target) * φ.ofLp y) *
          star (U (x target) (x target) * ψ.ofLp x + U (x target) (!x target) * ψ.ofLp y) := by
      change (singleQubitGateOp n target U φ).ofLp x *
          star ((singleQubitGateOp n target U ψ).ofLp x) = _
      rw [singleQubitGateOp_apply_bitFlip n target U φ x,
        singleQubitGateOp_apply_bitFlip n target U ψ x]
    have hfy : f y =
        (U (!x target) (!x target) * φ.ofLp y + U (!x target) (x target) * φ.ofLp x) *
          star (U (!x target) (!x target) * ψ.ofLp y + U (!x target) (x target) * ψ.ofLp x) := by
      change (singleQubitGateOp n target U φ).ofLp y *
          star ((singleQubitGateOp n target U ψ).ofLp y) = _
      rw [singleQubitGateOp_apply_bitFlip n target U φ y,
        singleQubitGateOp_apply_bitFlip n target U ψ y, hy_target, hy_flip, Bool.not_not]
    have hgx : g x = φ.ofLp x * star (ψ.ofLp x) := rfl
    have hgy : g y = φ.ofLp y * star (ψ.ofLp y) := rfl
    change f x + f y = g x + g y
    rw [hfx, hfy, hgx, hgy]
    cases hx : x target <;> simp only [Bool.not_false, Bool.not_true, star_add, star_mul]
    · linear_combination (φ.ofLp x * star (ψ.ofLp x)) * h00 +
        (φ.ofLp x * star (ψ.ofLp y)) * h10 +
        (φ.ofLp y * star (ψ.ofLp x)) * h01 +
        (φ.ofLp y * star (ψ.ofLp y)) * h11
    · linear_combination (φ.ofLp x * star (ψ.ofLp x)) * h11 +
        (φ.ofLp x * star (ψ.ofLp y)) * h01 +
        (φ.ofLp y * star (ψ.ofLp x)) * h10 +
        (φ.ofLp y * star (ψ.ofLp y)) * h00
  have hsum_f : ∑ x : Fin n → Bool, f (QuantumInformation.bitFlip target x) =
      ∑ x : Fin n → Bool, f x :=
    Fintype.sum_bijective (QuantumInformation.bitFlip target)
      (QuantumInformation.bitFlip_involutive target).bijective _ _ fun _ ↦ rfl
  have hsum_g : ∑ x : Fin n → Bool, g (QuantumInformation.bitFlip target x) =
      ∑ x : Fin n → Bool, g x :=
    Fintype.sum_bijective (QuantumInformation.bitFlip target)
      (QuantumInformation.bitFlip_involutive target).bijective _ _ fun _ ↦ rfl
  have htwo : (2 : ℂ) * ∑ x, f x = (2 : ℂ) * ∑ x, g x := by
    calc (2 : ℂ) * ∑ x, f x
      _ = ∑ x, f x + ∑ x, f (QuantumInformation.bitFlip target x) := by rw [hsum_f, two_mul]
      _ = ∑ x, (f x + f (QuantumInformation.bitFlip target x)) := Finset.sum_add_distrib.symm
      _ = ∑ x, (g x + g (QuantumInformation.bitFlip target x)) :=
          Finset.sum_congr rfl fun x _ ↦ hpair x
      _ = ∑ x, g x + ∑ x, g (QuantumInformation.bitFlip target x) := Finset.sum_add_distrib
      _ = (2 : ℂ) * ∑ x, g x := by rw [hsum_g, two_mul]
  have hsum_eq : ∑ x, f x = ∑ x, g x := mul_left_cancel₀ two_ne_zero htwo
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  exact hsum_eq

/-- Any unitary $2 \times 2$ single-qubit gate preserves the $\ell^2$ norm. -/
lemma norm_singleQubitGateOp (n : ℕ) (target : Fin n) (U : Matrix Bool Bool ℂ)
    (hU : Uᴴ * U = 1) (ψ : QuantumInformation.QubitSpace n) :
    ‖singleQubitGateOp n target U ψ‖ = ‖ψ‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    inner_singleQubitGateOp n target U hU ψ ψ]

/-- Any unitary $2 \times 2$ single-qubit gate preserves and reflects `IsNormalizedState`. -/
lemma isNormalizedState_singleQubitGateOp_iff (n : ℕ) (target : Fin n) (U : Matrix Bool Bool ℂ)
    (hU : Uᴴ * U = 1) (ψ : QuantumInformation.QubitSpace n) :
    QuantumInformation.IsNormalizedState (singleQubitGateOp n target U ψ) ↔
      QuantumInformation.IsNormalizedState ψ := by
  simp only [QuantumInformation.isNormalizedState_iff, norm_singleQubitGateOp n target U hU]

/-- The single-qubit Hadamard matrix $\frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1
\end{pmatrix}$. -/
noncomputable def hadamardMat2 : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * if a && b then -1 else 1

/-- Definitional unfolding of `hadamardMat2`. -/
lemma hadamardMat2_def :
    hadamardMat2 =
      Matrix.of fun a b : Bool ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * if a && b then -1 else 1 :=
  rfl

/-- Entry evaluation of `hadamardMat2`. -/
@[simp, grind =]
lemma hadamardMat2_apply (a b : Bool) :
    hadamardMat2 a b = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * if a && b then -1 else 1 :=
  rfl

/-- Every entry of `hadamardMat2` is algebraic over $\mathbb{Q}$. -/
lemma isAlgebraic_hadamardMat2 (a b : Bool) : IsAlgebraic ℚ (hadamardMat2 a b) := by
  rw [hadamardMat2_apply]
  refine (isAlgebraic_ofReal_iff.mpr isAlgebraic_sqrt_two).inv.mul ?_
  split_ifs
  · exact isAlgebraic_one.neg
  · exact isAlgebraic_one

/-- `hadamardMat2` is unitary ($H^\dagger H = I_2$). -/
lemma hadamardMat2_conjTranspose_mul_self : hadamardMat2ᴴ * hadamardMat2 = 1 := by
  have hsqrt : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, hsqrt]
    norm_num
  ext a b
  cases a <;> cases b
  · simp [Matrix.mul_apply, hadamardMat2_apply, star_inv₀, hinv]
  · simp [Matrix.mul_apply, hadamardMat2_apply, star_inv₀, hinv]
  · simp [Matrix.mul_apply, hadamardMat2_apply, hinv]
  · simp [Matrix.mul_apply, hadamardMat2_apply, hinv]
    norm_num

/-- The single-qubit Clifford phase matrix $S = \begin{pmatrix} 1 & 0 \\ 0 & i \end{pmatrix}$. -/
def phaseSMat2 : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool ↦ if a = b then (if a then Complex.I else 1) else 0

/-- Definitional unfolding of `phaseSMat2`. -/
lemma phaseSMat2_def :
    phaseSMat2 = Matrix.of fun a b : Bool ↦ if a = b then (if a then Complex.I else 1) else 0 :=
  rfl

/-- Entry evaluation of `phaseSMat2`. -/
@[simp, grind =]
lemma phaseSMat2_apply (a b : Bool) :
    phaseSMat2 a b = if a = b then (if a then Complex.I else 1) else 0 :=
  rfl

/-- Every entry of `phaseSMat2` is algebraic over $\mathbb{Q}$. -/
lemma isAlgebraic_phaseSMat2 (a b : Bool) : IsAlgebraic ℚ (phaseSMat2 a b) := by
  rw [phaseSMat2_apply]
  split_ifs
  · exact isAlgebraic_complex_I
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- `phaseSMat2` is unitary ($S^\dagger S = I_2$). -/
lemma phaseSMat2_conjTranspose_mul_self : phaseSMat2ᴴ * phaseSMat2 = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, phaseSMat2_apply]

/-- The single-qubit rational-$\pi$ $Z$-rotation matrix
$\mathrm{diag}(1, e^{i q \pi})$ for $q \in \mathbb{Q}$. -/
noncomputable def rotZPiMat2 (q : ℚ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool ↦
    if a = b then (if a then Complex.exp ((q : ℂ) * Real.pi * Complex.I) else 1) else 0

/-- Definitional unfolding of `rotZPiMat2`. -/
lemma rotZPiMat2_def (q : ℚ) :
    rotZPiMat2 q =
      Matrix.of fun a b : Bool ↦
        if a = b then (if a then Complex.exp ((q : ℂ) * Real.pi * Complex.I) else 1) else 0 :=
  rfl

/-- Entry evaluation of `rotZPiMat2`. -/
@[simp, grind =]
lemma rotZPiMat2_apply (q : ℚ) (a b : Bool) :
    rotZPiMat2 q a b =
      if a = b then (if a then Complex.exp ((q : ℂ) * Real.pi * Complex.I) else 1) else 0 :=
  rfl

/-- Every entry of `rotZPiMat2 q` is algebraic over $\mathbb{Q}$. -/
lemma isAlgebraic_rotZPiMat2 (q : ℚ) (a b : Bool) : IsAlgebraic ℚ (rotZPiMat2 q a b) := by
  rw [rotZPiMat2_apply]
  split_ifs
  · exact isAlgebraic_exp_rat_mul_pi_mul_I q
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- `rotZPiMat2 q` is unitary for every $q \in \mathbb{Q}$. -/
lemma rotZPiMat2_conjTranspose_mul_self (q : ℚ) : (rotZPiMat2 q)ᴴ * rotZPiMat2 q = 1 := by
  have hexp : starRingEnd ℂ (Complex.exp ((q : ℂ) * Real.pi * Complex.I)) *
      Complex.exp ((q : ℂ) * Real.pi * Complex.I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj : starRingEnd ℂ ((q : ℂ) * Real.pi * Complex.I) +
        (q : ℂ) * Real.pi * Complex.I = 0 := by
      simp [mul_assoc]
    rw [hconj, Complex.exp_zero]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, rotZPiMat2_apply, hexp]

/-- The single-qubit $T$-gate matrix $\mathrm{diag}(1, e^{i \pi / 4})$ ($\beta = 1/4$). -/
noncomputable def tGateMat2 : Matrix Bool Bool ℂ :=
  rotZPiMat2 (1 / 4)

/-- Definitional unfolding of `tGateMat2`. -/
lemma tGateMat2_def : tGateMat2 = rotZPiMat2 (1 / 4) :=
  rfl

/-- Every entry of `tGateMat2` is algebraic over $\mathbb{Q}$. -/
lemma isAlgebraic_tGateMat2 (a b : Bool) : IsAlgebraic ℚ (tGateMat2 a b) :=
  isAlgebraic_rotZPiMat2 (1 / 4) a b

/-- `tGateMat2` is unitary ($T^\dagger T = I_2$). -/
lemma tGateMat2_conjTranspose_mul_self : tGateMat2ᴴ * tGateMat2 = 1 :=
  rotZPiMat2_conjTranspose_mul_self (1 / 4)

/-- The single-qubit rational-$\pi$ $X$-rotation matrix
$R_X(q\pi) = \cos(q\pi/2) I_2 - i \sin(q\pi/2) X$ for $q \in \mathbb{Q}$. -/
noncomputable def rotXPiMat2 (q : ℚ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool ↦
    if a = b then (Real.cos ((q : ℝ) * Real.pi / 2) : ℂ)
    else -Complex.I * (Real.sin ((q : ℝ) * Real.pi / 2) : ℂ)

/-- Definitional unfolding of `rotXPiMat2`. -/
lemma rotXPiMat2_def (q : ℚ) :
    rotXPiMat2 q =
      Matrix.of fun a b : Bool ↦
        if a = b then (Real.cos ((q : ℝ) * Real.pi / 2) : ℂ)
        else -Complex.I * (Real.sin ((q : ℝ) * Real.pi / 2) : ℂ) :=
  rfl

/-- Entry evaluation of `rotXPiMat2`. -/
@[simp, grind =]
lemma rotXPiMat2_apply (q : ℚ) (a b : Bool) :
    rotXPiMat2 q a b =
      if a = b then (Real.cos ((q : ℝ) * Real.pi / 2) : ℂ)
      else -Complex.I * (Real.sin ((q : ℝ) * Real.pi / 2) : ℂ) :=
  rfl

/-- Every entry of `rotXPiMat2 q` is algebraic over $\mathbb{Q}$. -/
lemma isAlgebraic_rotXPiMat2 (q : ℚ) (a b : Bool) : IsAlgebraic ℚ (rotXPiMat2 q a b) := by
  have harg : (q : ℝ) * Real.pi / 2 = ((q / 2 : ℚ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [rotXPiMat2_apply, harg]
  split_ifs
  · exact isAlgebraic_ofReal_iff.mpr (isAlgebraic_cos_rat_mul_pi (q / 2))
  · exact isAlgebraic_complex_I.neg.mul
      (isAlgebraic_ofReal_iff.mpr (isAlgebraic_sin_rat_mul_pi (q / 2)))

/-- `rotXPiMat2 q` is unitary for every $q \in \mathbb{Q}$. -/
lemma rotXPiMat2_conjTranspose_mul_self (q : ℚ) : (rotXPiMat2 q)ᴴ * rotXPiMat2 q = 1 := by
  have htrig : ((Real.cos ((q : ℝ) * Real.pi / 2) : ℂ) ^ 2 +
      (Real.sin ((q : ℝ) * Real.pi / 2) : ℂ) ^ 2) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, rotXPiMat2_apply,
      ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false, Matrix.one_apply,
      Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  · linear_combination htrig - (Real.sin ((q : ℝ) * Real.pi / 2) : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination htrig - (Real.sin ((q : ℝ) * Real.pi / 2) : ℂ) ^ 2 * Complex.I_sq

/-- `singleQubitGateOp n i (rotXPiMat2 q)` agrees with `QuantumInformation.pauliXRotOp` at angle
$q \pi / 2$. -/
lemma singleQubitGateOp_rotXPiMat2_eq_pauliXRotOp (n : ℕ) (i : Fin n) (q : ℚ) :
    singleQubitGateOp n i (rotXPiMat2 q) =
      QuantumInformation.pauliXRotOp ((q : ℝ) * Real.pi / 2) i := by
  ext ψ x
  rw [singleQubitGateOp_apply_bitFlip, QuantumInformation.pauliXRotOp_apply]
  have hne : x i ≠ !x i := by cases hx : x i <;> simp
  simp [rotXPiMat2_apply, hne, sub_eq_add_neg, mul_assoc]

/-- The single-qubit rational-$\pi$ $Y$-rotation matrix
$R_Y(q\pi) = \cos(q\pi/2) I_2 - i \sin(q\pi/2) Y$ for $q \in \mathbb{Q}$. -/
noncomputable def rotYPiMat2 (q : ℚ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool ↦
    if a = b then (Real.cos ((q : ℝ) * Real.pi / 2) : ℂ)
    else if b then -(Real.sin ((q : ℝ) * Real.pi / 2) : ℂ)
    else (Real.sin ((q : ℝ) * Real.pi / 2) : ℂ)

/-- Definitional unfolding of `rotYPiMat2`. -/
lemma rotYPiMat2_def (q : ℚ) :
    rotYPiMat2 q =
      Matrix.of fun a b : Bool ↦
        if a = b then (Real.cos ((q : ℝ) * Real.pi / 2) : ℂ)
        else if b then -(Real.sin ((q : ℝ) * Real.pi / 2) : ℂ)
        else (Real.sin ((q : ℝ) * Real.pi / 2) : ℂ) :=
  rfl

/-- Entry evaluation of `rotYPiMat2`. -/
@[simp, grind =]
lemma rotYPiMat2_apply (q : ℚ) (a b : Bool) :
    rotYPiMat2 q a b =
      if a = b then (Real.cos ((q : ℝ) * Real.pi / 2) : ℂ)
      else if b then -(Real.sin ((q : ℝ) * Real.pi / 2) : ℂ)
      else (Real.sin ((q : ℝ) * Real.pi / 2) : ℂ) :=
  rfl

/-- Every entry of `rotYPiMat2 q` is algebraic over $\mathbb{Q}$. -/
lemma isAlgebraic_rotYPiMat2 (q : ℚ) (a b : Bool) : IsAlgebraic ℚ (rotYPiMat2 q a b) := by
  have harg : (q : ℝ) * Real.pi / 2 = ((q / 2 : ℚ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [rotYPiMat2_apply, harg]
  split_ifs
  · exact isAlgebraic_ofReal_iff.mpr (isAlgebraic_cos_rat_mul_pi (q / 2))
  · exact (isAlgebraic_ofReal_iff.mpr (isAlgebraic_sin_rat_mul_pi (q / 2))).neg
  · exact isAlgebraic_ofReal_iff.mpr (isAlgebraic_sin_rat_mul_pi (q / 2))

/-- `rotYPiMat2 q` is unitary for every $q \in \mathbb{Q}$. -/
lemma rotYPiMat2_conjTranspose_mul_self (q : ℚ) : (rotYPiMat2 q)ᴴ * rotYPiMat2 q = 1 := by
  have htrig : ((Real.cos ((q : ℝ) * Real.pi / 2) : ℂ) ^ 2 +
      (Real.sin ((q : ℝ) * Real.pi / 2) : ℂ) ^ 2) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, rotYPiMat2_apply,
      ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false, Matrix.one_apply,
      Complex.star_def, map_neg, Complex.conj_ofReal]
  · linear_combination htrig
  · ring
  · ring
  · linear_combination htrig

/-- Computational-basis bitstring permutation of the two-qubit controlled-NOT gate with control
qubit `ctrl` and target qubit `target`. -/
def cnotBitMap (n : ℕ) (ctrl target : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  if x ctrl then QuantumInformation.bitFlip target x else x

/-- Definitional unfolding of `cnotBitMap`. -/
lemma cnotBitMap_def (n : ℕ) (ctrl target : Fin n) (x : Fin n → Bool) :
    cnotBitMap n ctrl target x = if x ctrl then QuantumInformation.bitFlip target x else x :=
  rfl

/-- Evaluation of `cnotBitMap`. -/
@[simp, grind =]
lemma cnotBitMap_apply (n : ℕ) (ctrl target : Fin n) (x : Fin n → Bool) :
    cnotBitMap n ctrl target x = if x ctrl then QuantumInformation.bitFlip target x else x :=
  rfl

/-- When `ctrl ≠ target`, `cnotBitMap n ctrl target` is an involution on `Fin n → Bool`. -/
lemma cnotBitMap_involutive (n : ℕ) (ctrl target : Fin n) (hne : ctrl ≠ target) :
    Function.Involutive (cnotBitMap n ctrl target) := by
  intro x
  by_cases hctrl : x ctrl = true
  · have hflip_ctrl : (QuantumInformation.bitFlip target x) ctrl = true := by
      rw [QuantumInformation.bitFlip_ne x hne, hctrl]
    simp [cnotBitMap_apply, hctrl, hflip_ctrl]
  · simp [cnotBitMap_apply, hctrl]

/-- The multi-qubit controlled-NOT linear operator $\mathrm{CNOT}_{\mathrm{ctrl}, \mathrm{target}}$
on $\mathrm{QubitSpace}(n)$. -/
def cnotGateOp (n : ℕ) (ctrl target : Fin n) (_hne : ctrl ≠ target) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (cnotBitMap n ctrl target x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `cnotGateOp`. -/
lemma cnotGateOp_def (n : ℕ) (ctrl target : Fin n) (hne : ctrl ≠ target)
    (ψ : QuantumInformation.QubitSpace n) :
    cnotGateOp n ctrl target hne ψ =
      WithLp.toLp 2 (fun x ↦ ψ.ofLp (cnotBitMap n ctrl target x)) :=
  rfl

/-- Coordinate evaluation of `cnotGateOp`. -/
@[simp, grind =]
lemma cnotGateOp_apply (n : ℕ) (ctrl target : Fin n) (hne : ctrl ≠ target)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (cnotGateOp n ctrl target hne ψ).ofLp x = ψ.ofLp (cnotBitMap n ctrl target x) :=
  rfl

/-- `cnotGateOp` is an algebraic operator. -/
lemma isAlgebraicOp_cnotGateOp (n : ℕ) (ctrl target : Fin n) (hne : ctrl ≠ target) :
    IsAlgebraicOp (cnotGateOp n ctrl target hne) := by
  rw [isAlgebraicOp_iff_ofLp]
  intro j k
  rw [cnotGateOp_apply, PiLp.single_apply]
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- `cnotGateOp` preserves inner products on $\mathrm{QubitSpace}(n)$. -/
lemma inner_cnotGateOp (n : ℕ) (ctrl target : Fin n) (hne : ctrl ≠ target)
    (ψ φ : QuantumInformation.QubitSpace n) :
    ⟪cnotGateOp n ctrl target hne ψ, cnotGateOp n ctrl target hne φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp only [PiLp.inner_apply, cnotGateOp_apply]
  exact Fintype.sum_bijective (cnotBitMap n ctrl target)
    (cnotBitMap_involutive n ctrl target hne).bijective _ _ fun _ ↦ rfl

/-- `cnotGateOp` preserves the $\ell^2$ norm. -/
lemma norm_cnotGateOp (n : ℕ) (ctrl target : Fin n) (hne : ctrl ≠ target)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖cnotGateOp n ctrl target hne ψ‖ = ‖ψ‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    inner_cnotGateOp n ctrl target hne ψ ψ]

/-- `cnotGateOp` preserves and reflects `IsNormalizedState`. -/
lemma isNormalizedState_cnotGateOp_iff (n : ℕ) (ctrl target : Fin n) (hne : ctrl ≠ target)
    (ψ : QuantumInformation.QubitSpace n) :
    QuantumInformation.IsNormalizedState (cnotGateOp n ctrl target hne ψ) ↔
      QuantumInformation.IsNormalizedState ψ := by
  simp only [QuantumInformation.isNormalizedState_iff, norm_cnotGateOp n ctrl target hne]

/-- Fault-tolerant universal gate set on $n$ qubits consisting of Clifford + $T$ gates,
rational-$\pi$ single-qubit $X/Y/Z$ rotations, and two-qubit CNOT gates. -/
inductive FaultTolerantGate (n : ℕ) : Type
  | hadamard (target : Fin n)
  | phaseS (target : Fin n)
  | tGate (target : Fin n)
  | rotZPi (q : ℚ) (target : Fin n)
  | rotXPi (q : ℚ) (target : Fin n)
  | rotYPi (q : ℚ) (target : Fin n)
  | cnot (ctrl target : Fin n) (hne : ctrl ≠ target)

/-- Linear operator realization of a `FaultTolerantGate n` on $\mathrm{QubitSpace}(n)$. -/
noncomputable def FaultTolerantGate.toOp {n : ℕ} :
    FaultTolerantGate n → (QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n)
  | .hadamard target => singleQubitGateOp n target hadamardMat2
  | .phaseS target => singleQubitGateOp n target phaseSMat2
  | .tGate target => singleQubitGateOp n target tGateMat2
  | .rotZPi q target => singleQubitGateOp n target (rotZPiMat2 q)
  | .rotXPi q target => singleQubitGateOp n target (rotXPiMat2 q)
  | .rotYPi q target => singleQubitGateOp n target (rotYPiMat2 q)
  | .cnot ctrl target hne => cnotGateOp n ctrl target hne

/-- Every gate in `FaultTolerantGate n` is an algebraic operator. -/
lemma FaultTolerantGate.isAlgebraicOp_toOp {n : ℕ} (g : FaultTolerantGate n) :
    IsAlgebraicOp g.toOp := by
  cases g with
  | hadamard target => exact isAlgebraicOp_singleQubitGateOp n target _ isAlgebraic_hadamardMat2
  | phaseS target => exact isAlgebraicOp_singleQubitGateOp n target _ isAlgebraic_phaseSMat2
  | tGate target => exact isAlgebraicOp_singleQubitGateOp n target _ isAlgebraic_tGateMat2
  | rotZPi q target =>
      exact isAlgebraicOp_singleQubitGateOp n target _ (isAlgebraic_rotZPiMat2 q)
  | rotXPi q target =>
      exact isAlgebraicOp_singleQubitGateOp n target _ (isAlgebraic_rotXPiMat2 q)
  | rotYPi q target =>
      exact isAlgebraicOp_singleQubitGateOp n target _ (isAlgebraic_rotYPiMat2 q)
  | cnot ctrl target hne => exact isAlgebraicOp_cnotGateOp n ctrl target hne

/-- Every gate in `FaultTolerantGate n` is unitary and therefore preserves and reflects
`IsNormalizedState`. -/
lemma FaultTolerantGate.isNormalizedState_toOp_iff {n : ℕ} (g : FaultTolerantGate n)
    (ψ : QuantumInformation.QubitSpace n) :
    QuantumInformation.IsNormalizedState (g.toOp ψ) ↔ QuantumInformation.IsNormalizedState ψ := by
  cases g with
  | hadamard target =>
      exact isNormalizedState_singleQubitGateOp_iff n target _
        hadamardMat2_conjTranspose_mul_self ψ
  | phaseS target =>
      exact isNormalizedState_singleQubitGateOp_iff n target _
        phaseSMat2_conjTranspose_mul_self ψ
  | tGate target =>
      exact isNormalizedState_singleQubitGateOp_iff n target _
        tGateMat2_conjTranspose_mul_self ψ
  | rotZPi q target =>
      exact isNormalizedState_singleQubitGateOp_iff n target _
        (rotZPiMat2_conjTranspose_mul_self q) ψ
  | rotXPi q target =>
      exact isNormalizedState_singleQubitGateOp_iff n target _
        (rotXPiMat2_conjTranspose_mul_self q) ψ
  | rotYPi q target =>
      exact isNormalizedState_singleQubitGateOp_iff n target _
        (rotYPiMat2_conjTranspose_mul_self q) ψ
  | cnot ctrl target hne => exact isNormalizedState_cnotGateOp_iff n ctrl target hne ψ

/-- Sequential evaluation of a finite-depth quantum circuit `gates : List (FaultTolerantGate n)`
on an $n$-qubit input state $\psi \in \mathrm{QubitSpace}(n)$. -/
noncomputable def evalCircuit {n : ℕ} (gates : List (FaultTolerantGate n))
    (ψ : QuantumInformation.QubitSpace n) : QuantumInformation.QubitSpace n :=
  gates.foldl (fun acc g ↦ g.toOp acc) ψ

/-- Definitional unfolding of `evalCircuit`. -/
lemma evalCircuit_def {n : ℕ} (gates : List (FaultTolerantGate n))
    (ψ : QuantumInformation.QubitSpace n) :
    evalCircuit gates ψ = gates.foldl (fun acc g ↦ g.toOp acc) ψ :=
  rfl

/-- Evaluating the empty circuit leaves the input state unchanged. -/
@[simp, grind =]
lemma evalCircuit_nil {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    evalCircuit ([] : List (FaultTolerantGate n)) ψ = ψ :=
  rfl

/-- Evaluating `g :: gates` on $\psi$ applies `g.toOp` first and then `gates`. -/
@[simp, grind =]
lemma evalCircuit_cons {n : ℕ} (g : FaultTolerantGate n) (gates : List (FaultTolerantGate n))
    (ψ : QuantumInformation.QubitSpace n) :
    evalCircuit (g :: gates) ψ = evalCircuit gates (g.toOp ψ) :=
  rfl

/-- Evaluating a concatenated circuit `gates₁ ++ gates₂` composes the two evaluations. -/
lemma evalCircuit_append {n : ℕ} (gates₁ gates₂ : List (FaultTolerantGate n))
    (ψ : QuantumInformation.QubitSpace n) :
    evalCircuit (gates₁ ++ gates₂) ψ = evalCircuit gates₂ (evalCircuit gates₁ ψ) := by
  simp [evalCircuit, List.foldl_append]

/-- Every finite-depth circuit from `FaultTolerantGate n` preserves `algebraicPureStates`. -/
lemma evalCircuit_mem_algebraicPureStates_of_mem {n : ℕ} (gates : List (FaultTolerantGate n))
    {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ algebraicPureStates (Fin n → Bool)) :
    evalCircuit gates ψ ∈ algebraicPureStates (Fin n → Bool) := by
  induction gates generalizing ψ with
  | nil => exact hψ
  | cons g gates ih =>
    rw [evalCircuit_cons]
    refine ih ⟨(g.isNormalizedState_toOp_iff ψ).mpr hψ.1, ?_⟩
    exact g.isAlgebraicOp_toOp.apply_isAlgebraicState hψ.2

/-- Any quantum state prepared from $|0\cdots 0\rangle$ by a finite-depth circuit of Clifford + $T$
gates or rational-$\pi$ single-qubit rotations plus CNOT belongs to $\mathbb{P}_A$. -/
theorem evalCircuit_mem_algebraicPureStates {n : ℕ} (gates : List (FaultTolerantGate n)) :
    evalCircuit gates (QuantumInformation.ket (fun _ ↦ false)) ∈
      algebraicPureStates (Fin n → Bool) :=
  evalCircuit_mem_algebraicPureStates_of_mem gates (ket_mem_algebraicPureStates _)

end AlgebraicOperatorsAndCircuits

section QubitQuditBridge

/-- Canonical equivalence between `Bool` and `Fin 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.1 == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Evaluation of `boolEquivFinTwo` on `false`. -/
@[simp, grind =]
lemma boolEquivFinTwo_false : boolEquivFinTwo false = 0 :=
  rfl

/-- Evaluation of `boolEquivFinTwo` on `true`. -/
@[simp, grind =]
lemma boolEquivFinTwo_true : boolEquivFinTwo true = 1 :=
  rfl

/-- Canonical binary bijection between $n$-qubit computational-basis bitstrings `Fin n → Bool`
and qudit indices `Fin (2 ^ n)`. -/
def finBoolEquivFinPow : (n : ℕ) → (Fin n → Bool) ≃ Fin (2 ^ n)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun x ↦ by
        ext i
        exact Fin.elim0 i
      right_inv := fun k ↦ by
        ext
        have hk := k.isLt
        simp at hk
        omega }
  | n + 1 =>
    { toFun := fun x ↦
        (finProdFinEquiv.trans (finCongr (pow_succ' 2 n).symm))
          (boolEquivFinTwo (x 0), finBoolEquivFinPow n (Fin.tail x))
      invFun := fun k ↦
        let p := (finProdFinEquiv.trans (finCongr (pow_succ' 2 n).symm)).symm k
        Fin.cons (boolEquivFinTwo.symm p.1) ((finBoolEquivFinPow n).symm p.2)
      left_inv := fun x ↦ by
        simp only [Equiv.symm_apply_apply, Fin.cons_self_tail]
      right_inv := fun k ↦ by
        simp only [Fin.cons_zero, Equiv.apply_symm_apply, Fin.tail_cons, Prod.mk.eta] }

/-- The all-zero bitstring $|0\cdots 0\rangle$ maps to index $0 \in \mathrm{Fin}(2^n)$. -/
@[simp]
lemma finBoolEquivFinPow_false (n : ℕ) :
    finBoolEquivFinPow n (fun _ ↦ false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (finProdFinEquiv.trans (finCongr (pow_succ' 2 n).symm))
      (boolEquivFinTwo false, finBoolEquivFinPow n (fun _ ↦ false)) = 0
    rw [ih]
    ext
    simp

/-- Canonical $\mathbb{C}$-linear isometric equivalence identifying the $n$-qubit Hilbert space
$\mathrm{QubitSpace}(n)$ with the $2^n$-dimensional qudit space
`EuclideanSpace ℂ (Fin (2 ^ n))`. -/
noncomputable def qubitEquivQudit (n : ℕ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finBoolEquivFinPow n)

/-- Definitional unfolding of `qubitEquivQudit`. -/
lemma qubitEquivQudit_def (n : ℕ) :
    qubitEquivQudit n = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finBoolEquivFinPow n) :=
  rfl

/-- Coordinate evaluation of `qubitEquivQudit n`. -/
@[simp, grind =]
lemma qubitEquivQudit_apply (n : ℕ) (ψ : QuantumInformation.QubitSpace n) (k : Fin (2 ^ n)) :
    (qubitEquivQudit n ψ).ofLp k = ψ.ofLp ((finBoolEquivFinPow n).symm k) :=
  rfl

/-- Coordinate evaluation of the inverse `(qubitEquivQudit n).symm`. -/
@[simp, grind =]
lemma qubitEquivQudit_symm_apply (n : ℕ) (φ : EuclideanSpace ℂ (Fin (2 ^ n)))
    (x : Fin n → Bool) :
    ((qubitEquivQudit n).symm φ).ofLp x = φ.ofLp (finBoolEquivFinPow n x) := by
  simp [qubitEquivQudit_def]

/-- `qubitEquivQudit n` maps computational-basis kets $|x\rangle$ to standard qudit basis
vectors. -/
@[simp]
lemma qubitEquivQudit_ket (n : ℕ) (x : Fin n → Bool) :
    qubitEquivQudit n (QuantumInformation.ket x) =
      EuclideanSpace.single (finBoolEquivFinPow n x) 1 := by
  rw [qubitEquivQudit_def, QuantumInformation.ket_def]
  exact LinearIsometryEquiv.piLpCongrLeft_single (finBoolEquivFinPow n) x 1

/-- `qubitEquivQudit n` preserves and reflects `IsNormalizedState`. -/
theorem qubitEquivQudit_isNormalizedState_iff (n : ℕ) (ψ : QuantumInformation.QubitSpace n) :
    QuantumInformation.IsNormalizedState (qubitEquivQudit n ψ) ↔
      QuantumInformation.IsNormalizedState ψ :=
  (qubitEquivQudit n).isNormalizedState_iff ψ

/-- `qubitEquivQudit n` preserves and reflects `IsAlgebraicState`. -/
theorem qubitEquivQudit_isAlgebraicState_iff (n : ℕ) (ψ : QuantumInformation.QubitSpace n) :
    IsAlgebraicState (qubitEquivQudit n ψ) ↔ IsAlgebraicState ψ := by
  refine ⟨fun h x ↦ ?_, fun h k ↦ ?_⟩
  · have hx := h (finBoolEquivFinPow n x)
    simpa only [qubitEquivQudit_apply, Equiv.symm_apply_apply] using hx
  · rw [qubitEquivQudit_apply]
    exact h ((finBoolEquivFinPow n).symm k)

/-- `qubitEquivQudit n` preserves and reflects membership in `algebraicPureStates`. -/
theorem qubitEquivQudit_mem_algebraicPureStates_iff (n : ℕ)
    (ψ : QuantumInformation.QubitSpace n) :
    qubitEquivQudit n ψ ∈ algebraicPureStates (Fin (2 ^ n)) ↔
      ψ ∈ algebraicPureStates (Fin n → Bool) := by
  simp only [mem_algebraicPureStates_iff, qubitEquivQudit_isNormalizedState_iff,
    qubitEquivQudit_isAlgebraicState_iff]

end QubitQuditBridge

end Papers.arxiv_2501_17061
