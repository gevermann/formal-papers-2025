module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lane P. Hughston, Levent A. Mengütürk,
   "Martingale Projections and Quantum Decoherence", arXiv:2509.19491 (v1),
   https://arxiv.org/abs/2509.19491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19491.PathSpace
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Quantum States, Filtrations, and Shannon–Wiener Information (Section 4)

This module formalizes the Section 4 setup of Hughston and Mengütürk (`arXiv:2509.19491v1`):
phase-homogeneous pure states on a complex separable Hilbert space $\mathbb{H}$, rank-one
density operators and density coordinate matrices (`Matrix.IsDensityMatrix`), the discrete compact
time horizon $\mathbb{T} = \{t_0, \dots, t_M\}$, equivalence of the state-generated and
probability-generated window $\sigma$-algebras, conditional density matrix coordinates, and
Shannon–Wiener information $\mathcal{S} = -H(\pi)$ via `InformationTheory.finiteShannonEntropy`.

## Main declarations

- `polishSpace_quantumHilbert`, `pureState`, `densityOp`, `densityCoord`, `densityCoord_eq`,
  `norm_densityCoord_eq`, `pureState_norm_sq`, `pureState_norm_eq_one`, `densityCoordMatrix`,
  `densityCoordMatrix_isDensityMatrix`: pure states, rank-one density operators, and density
  matrix coordinates in an orthonormal eigenbasis (Equations (23)–(27), (34), Remark 4.1).
- `discreteHorizon`, `discreteTime`, `discreteTime_le_iff`, `discreteHorizon_isCompact`,
  `discreteHorizon_nonempty`, `probProcess`, `probProcess_apply`, `probWindowSigma`,
  `probWindowSigma_le_ambient`, `measurable_prob_of_mem_window`, `stateProcess`,
  `stateProcess_apply`, `stateWindowSigma`, `stateWindowSigma_eq_probWindowSigma`: discrete
  horizon $\mathbb{T} = \{t_0, \dots, t_M\}$ and equivalence of state and probability window
  $\sigma$-algebras (Equations (28)–(30), (38)–(42)).
- `condDensityCoord`, `condDensityCoord_def`, `condDensityCoord_eq_condExp`,
  `norm_condDensityCoord_eq`, `condDensityCoord_eq_condExp_stateWindowSigma`: expected density
  matrix coordinates given past history and their magnitudes (Equations (28)–(30), (40), (56)).
- `shannonInfo`, `shannonInfo_def`, `shannonInfo_eq_neg_finiteShannonEntropy`,
  `shannonInfo_eq_neg_sum_negMulLog`, `shannonInfo_nonpos_of_prob`,
  `integrable_shannonInfo_of_prob`, `condExp_shannonInfo_prev_eq`: Shannon–Wiener information
  $\mathcal{S}_{t_k} = \sum_q \pi^{(q)}_{t_k} \log \pi^{(q)}_{t_k}$ (Equations (58)–(64)).

## Source correspondence

- `Martingale_Projections_arxiv_revised_3_Feb_2026.tex`, Section 4:
  - Eqs. (23)–(27), (34), Remark 4.1: `pureState`, `densityOp`, `densityCoord`,
    `densityCoord_eq`, `norm_densityCoord_eq`, `pureState_norm_sq`, `pureState_norm_eq_one`,
    `densityCoordMatrix_isDensityMatrix`.
  - Eqs. (28)–(30), (38)–(42), (56): `discreteHorizon`, `probProcess`, `probWindowSigma`,
    `stateProcess`, `stateWindowSigma`, `stateWindowSigma_eq_probWindowSigma`,
    `condDensityCoord`, `condDensityCoord_eq_condExp_stateWindowSigma`,
    `norm_condDensityCoord_eq`.
  - Eqs. (58)–(64): `shannonInfo`, `shannonInfo_nonpos_of_prob`,
    `integrable_shannonInfo_of_prob`, `condExp_shannonInfo_prev_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ComplexOrder ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2509_19491

/-! ### Complex Separable Hilbert Space, Pure States, and Density Matrix Coordinates -/

section QuantumStates

/-- Every separable Banach space (in particular every complex separable Hilbert space $\mathbb{H}$)
is automatically a Polish space. -/
theorem polishSpace_quantumHilbert (H : Type*) [NormedAddCommGroup H]
    [CompleteSpace H] [SeparableSpace H] :
    PolishSpace H :=
  inferInstance

/-- Pure state $|\psi\rangle = \sum_{q \in \mathcal{Q}} \sqrt{\pi^{(q)}} e^{\mathrm{i}\theta^{(q)}}
|E^{(q)}\rangle$ expanded in an orthonormal eigenbasis with phases $\theta^{(q)}$
(Equations (23), (27)). -/
noncomputable def pureState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : ℕ} (eigenstate : Fin Q → H) (phase : Fin Q → ℝ) (p : Fin Q → ℝ) : H :=
  ∑ q : Fin Q,
    ((Real.sqrt (p q) : ℂ) * Complex.exp (Complex.I * (phase q : ℂ))) • eigenstate q

/-- Pure-state rank-one density operator $\Psi = |\psi\rangle\langle\psi|$ on $\mathbb{H}$. -/
noncomputable def densityOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : ℕ} (eigenstate : Fin Q → H) (phase : Fin Q → ℝ) (p : Fin Q → ℝ) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ (pureState eigenstate phase p) (pureState eigenstate phase p)

/-- Density matrix coordinates $\Psi^{(i,j)} = \langle E^{(i)} | \psi \rangle \langle \psi |
E^{(j)} \rangle$ in the eigenbasis $\{|E^{(q)}\rangle\}$ (Equation (24)). -/
noncomputable def densityCoord {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : ℕ} (eigenstate : Fin Q → H) (phase : Fin Q → ℝ) (p : Fin Q → ℝ) (i j : Fin Q) : ℂ :=
  ⟪eigenstate i, densityOp eigenstate phase p (eigenstate j)⟫_ℂ

private lemma inner_eigenstate_pureState {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : ℕ} {eigenstate : Fin Q → H}
    (horth : Orthonormal ℂ eigenstate) (phase : Fin Q → ℝ) (p : Fin Q → ℝ) (i : Fin Q) :
    ⟪eigenstate i, pureState eigenstate phase p⟫_ℂ =
      (Real.sqrt (p i) : ℂ) * Complex.exp (Complex.I * (phase i : ℂ)) := by
  unfold pureState
  rw [inner_sum, Finset.sum_eq_single i]
  · have hi1 : ⟪eigenstate i, eigenstate i⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, horth.1 i]; simp
    rw [inner_smul_right, hi1, mul_one]
  · intro q _ hqi
    rw [inner_smul_right, horth.2 hqi.symm, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma inner_pureState_eigenstate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : ℕ} {eigenstate : Fin Q → H}
    (horth : Orthonormal ℂ eigenstate) (phase : Fin Q → ℝ) (p : Fin Q → ℝ) (j : Fin Q) :
    ⟪pureState eigenstate phase p, eigenstate j⟫_ℂ =
      (Real.sqrt (p j) : ℂ) * Complex.exp (-(Complex.I * (phase j : ℂ))) := by
  rw [← inner_conj_symm, inner_eigenstate_pureState horth phase p j, map_mul]
  congr 1
  · exact Complex.conj_ofReal _
  · rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf

/-- Equation (24): in an orthonormal eigenbasis, the density matrix coordinates of a pure state
are $\Psi^{(i,j)} = \sqrt{\pi^{(i)}\pi^{(j)}} \exp(\mathrm{i}(\theta^{(i)} - \theta^{(j)}))$. -/
theorem densityCoord_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : ℕ} {eigenstate : Fin Q → H} (horth : Orthonormal ℂ eigenstate)
    (phase : Fin Q → ℝ) {p : Fin Q → ℝ} (hpi : ∀ q, 0 ≤ p q) (i j : Fin Q) :
    densityCoord eigenstate phase p i j =
      ((Real.sqrt (p i * p j) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((phase i : ℂ) - (phase j : ℂ))) := by
  unfold densityCoord densityOp
  rw [InnerProductSpace.rankOne_apply, inner_smul_right,
    inner_pureState_eigenstate horth phase p j, inner_eigenstate_pureState horth phase p i,
    Real.sqrt_mul (hpi i), Complex.ofReal_mul]
  have hexp : Complex.exp (-(Complex.I * (phase j : ℂ))) *
      Complex.exp (Complex.I * (phase i : ℂ)) =
      Complex.exp (Complex.I * ((phase i : ℂ) - (phase j : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc ((Real.sqrt (p j) : ℂ) * Complex.exp (-(Complex.I * (phase j : ℂ)))) *
        ((Real.sqrt (p i) : ℂ) * Complex.exp (Complex.I * (phase i : ℂ)))
      = ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
          (Complex.exp (-(Complex.I * (phase j : ℂ))) *
            Complex.exp (Complex.I * (phase i : ℂ))) := by ring
    _ = ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
          Complex.exp (Complex.I * ((phase i : ℂ) - (phase j : ℂ))) := by rw [hexp]

/-- Equations (25) and (34): the magnitude of each density matrix coordinate is
$|\Psi^{(i,j)}| = \sqrt{\pi^{(i)} \pi^{(j)}}$. -/
theorem norm_densityCoord_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : ℕ} {eigenstate : Fin Q → H} (horth : Orthonormal ℂ eigenstate)
    (phase : Fin Q → ℝ) {p : Fin Q → ℝ} (hpi : ∀ q, 0 ≤ p q) (i j : Fin Q) :
    ‖densityCoord eigenstate phase p i j‖ = Real.sqrt (p i * p j) := by
  rw [densityCoord_eq horth phase hpi i j, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hdiff : Complex.I * ((phase i : ℂ) - (phase j : ℂ)) =
      ((phase i - phase j : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hdiff, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Normalization of a pure state (Remark 4.1):
$\|\psi\|^2 = \sum_{q \in \mathcal{Q}} \pi^{(q)}$. -/
theorem pureState_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : ℕ} {eigenstate : Fin Q → H} (horth : Orthonormal ℂ eigenstate)
    (phase : Fin Q → ℝ) {p : Fin Q → ℝ} (hpi : ∀ q, 0 ≤ p q) :
    ‖pureState eigenstate phase p‖ ^ 2 = ∑ q : Fin Q, p q := by
  have hinner : ⟪pureState eigenstate phase p, pureState eigenstate phase p⟫_ℂ =
      ∑ q : Fin Q, (p q : ℂ) := by
    nth_rw 1 [pureState]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [inner_smul_left, inner_eigenstate_pureState horth phase p q, map_mul,
      Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hexp : Complex.exp (-Complex.I * (phase q : ℂ)) *
        Complex.exp (Complex.I * (phase q : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
    calc ((Real.sqrt (p q) : ℂ) * Complex.exp (-Complex.I * (phase q : ℂ))) *
          ((Real.sqrt (p q) : ℂ) * Complex.exp (Complex.I * (phase q : ℂ)))
        = ((Real.sqrt (p q) : ℂ) * (Real.sqrt (p q) : ℂ)) *
            (Complex.exp (-Complex.I * (phase q : ℂ)) *
              Complex.exp (Complex.I * (phase q : ℂ))) := by ring
      _ = (p q : ℂ) := by
          rw [hexp, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (hpi q)]
  have hre : RCLike.re ⟪pureState eigenstate phase p, pureState eigenstate phase p⟫_ℂ =
      ‖pureState eigenstate phase p‖ ^ 2 := inner_self_eq_norm_sq _
  rw [← hre, hinner, map_sum]
  simp

/-- Unit normalization of a pure state (Remark 4.1): $\|\psi\| = 1$ when
$\pi^{(q)} \ge 0$ and $\sum_{q \in \mathcal{Q}} \pi^{(q)} = 1$. -/
theorem pureState_norm_eq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : ℕ} {eigenstate : Fin Q → H} (horth : Orthonormal ℂ eigenstate)
    (phase : Fin Q → ℝ) {p : Fin Q → ℝ} (hpi : ∀ q, 0 ≤ p q)
    (hsum : ∑ q : Fin Q, p q = 1) :
    ‖pureState eigenstate phase p‖ = 1 := by
  have hsq : ‖pureState eigenstate phase p‖ ^ 2 = 1 := by
    rw [pureState_norm_sq horth phase hpi, hsum]
  nlinarith [norm_nonneg (pureState eigenstate phase p)]

/-- Matrix of density coordinates $(\Psi^{(i,j)})_{i,j \in \mathcal{Q}}$ in the
orthonormal eigenbasis $\{|E^{(q)}\rangle\}$. -/
noncomputable def densityCoordMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : ℕ} (eigenstate : Fin Q → H) (phase : Fin Q → ℝ) (p : Fin Q → ℝ) :
    Matrix (Fin Q) (Fin Q) ℂ :=
  Matrix.of (densityCoord eigenstate phase p)

@[simp]
theorem densityCoordMatrix_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : ℕ} (eigenstate : Fin Q → H) (phase : Fin Q → ℝ) (p : Fin Q → ℝ) (i j : Fin Q) :
    densityCoordMatrix eigenstate phase p i j = densityCoord eigenstate phase p i j :=
  rfl

/-- Under `NeZero Q`, orthonormal eigenstates, and a probability distribution $\pi$,
`densityCoordMatrix eigenstate phase p` satisfies the canonical `Matrix.IsDensityMatrix`
predicate (positive semidefinite and unit trace). -/
theorem densityCoordMatrix_isDensityMatrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : ℕ} [NeZero Q] {eigenstate : Fin Q → H}
    (horth : Orthonormal ℂ eigenstate) (phase : Fin Q → ℝ) {p : Fin Q → ℝ}
    (hpi : ∀ q, 0 ≤ p q) (hsum : ∑ q : Fin Q, p q = 1) :
    Matrix.IsDensityMatrix (densityCoordMatrix eigenstate phase p) := by
  have _ : Nonempty (Fin Q) := Fin.pos_iff_nonempty.mp (NeZero.pos Q)
  rw [Matrix.isDensityMatrix_iff]
  let u : Fin Q → ℂ := fun q ↦
    (Real.sqrt (p q) : ℂ) * Complex.exp (Complex.I * (phase q : ℂ))
  have hcoord : ∀ i j : Fin Q, densityCoordMatrix eigenstate phase p i j = u i * star (u j) := by
    intro i j
    rw [densityCoordMatrix_apply, densityCoord_eq horth phase hpi i j, Real.sqrt_mul (hpi i),
      Complex.ofReal_mul]
    have hstar : star (u j) =
        (Real.sqrt (p j) : ℂ) * Complex.exp (-(Complex.I * (phase j : ℂ))) := by
      simp only [u, star_mul, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
    rw [hstar, show Complex.I * ((phase i : ℂ) - (phase j : ℂ)) =
        Complex.I * (phase i : ℂ) + -(Complex.I * (phase j : ℂ)) by ring, Complex.exp_add]
    simp only [u]
    ring
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, hcoord i j, hcoord j i, star_mul, star_star]
    · have hquad : star x ⬝ᵥ (densityCoordMatrix eigenstate phase p *ᵥ x) =
          star (∑ j : Fin Q, x j * star (u j)) * (∑ i : Fin Q, x i * star (u i)) := by
        simp only [dotProduct, Matrix.mulVec, hcoord]
        calc ∑ i : Fin Q, star (x i) * ∑ j : Fin Q, u i * star (u j) * x j
            = ∑ i : Fin Q, (star (x i) * u i) * ∑ j : Fin Q, x j * star (u j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                ring
          _ = (∑ i : Fin Q, star (x i) * u i) * (∑ j : Fin Q, x j * star (u j)) := by
                rw [← Finset.sum_mul]
          _ = star (∑ j : Fin Q, x j * star (u j)) * (∑ i : Fin Q, x i * star (u i)) := by
                congr 1
                rw [star_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [mul_comm]
      rw [hquad]
      exact star_mul_self_nonneg _
  · simp only [Matrix.trace, Matrix.diag_apply, densityCoordMatrix_apply]
    have hdiag : ∀ i : Fin Q, densityCoord eigenstate phase p i i = (p i : ℂ) := by
      intro i
      rw [densityCoord_eq horth phase hpi i i, sub_self, mul_zero, Complex.exp_zero, mul_one,
        Real.sqrt_mul_self (hpi i)]
    simp_rw [hdiag, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

end QuantumStates

/-! ### Discrete Time Horizon, State/Probability Window $\sigma$-Algebras,
  and Conditional Density -/

section DiscreteQuantumEvolution

/-- Discrete finite time horizon $\mathbb{T} = \{t_0, t_1, \dots, t_M\} \subset \mathbb{R}$. -/
def discreteHorizon {M : ℕ} (t : Fin (M + 1) → ℝ) : Set ℝ :=
  Set.range t

/-- Embed a grid index $k \in \{0, \dots, M\}$ into $\mathbb{T} = \{t_0, \dots, t_M\}$. -/
def discreteTime {M : ℕ} {t : Fin (M + 1) → ℝ} (_ : StrictMono t) (k : Fin (M + 1)) :
    discreteHorizon t :=
  ⟨t k, k, rfl⟩

theorem discreteTime_le_iff {M : ℕ} {t : Fin (M + 1) → ℝ} (ht : StrictMono t)
    {j k : Fin (M + 1)} :
    discreteTime ht j ≤ discreteTime ht k ↔ j ≤ k :=
  ht.le_iff_le

/-- Every finite discrete horizon $\mathbb{T} = \{t_0, \dots, t_M\}$ is compact. -/
theorem discreteHorizon_isCompact {M : ℕ} (t : Fin (M + 1) → ℝ) :
    IsCompact (discreteHorizon t) :=
  (Set.finite_range t).isCompact

/-- Every discrete horizon $\mathbb{T} = \{t_0, \dots, t_M\}$ is nonempty (contains $t_0$). -/
theorem discreteHorizon_nonempty {M : ℕ} (t : Fin (M + 1) → ℝ) :
    (discreteHorizon t).Nonempty :=
  ⟨t 0, 0, rfl⟩

/-- View a grid-indexed probability coordinate $\{\pi^{(q)}_{t_k}\}_{k=0}^M$ as a
$\mathbb{T}$-indexed stochastic process on `discreteHorizon t`. -/
noncomputable def probProcess {Ω : Type*} {M Q : ℕ} {t : Fin (M + 1) → ℝ}
    (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (_ : StrictMono t) (q : Fin Q) :
    discreteHorizon t → Ω → ℝ :=
  fun s ω ↦ prob (Classical.choose s.2) q ω

@[simp]
theorem probProcess_apply {Ω : Type*} {M Q : ℕ} {t : Fin (M + 1) → ℝ}
    (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (ht : StrictMono t)
    (k : Fin (M + 1)) (q : Fin Q) (ω : Ω) :
    probProcess prob ht q (discreteTime ht k) ω = prob k q ω := by
  unfold probProcess discreteTime
  have hk : Classical.choose (⟨k, rfl⟩ : ∃ j, t j = t k) = k :=
    ht.injective (Classical.choose_spec (⟨k, rfl⟩ : ∃ j, t j = t k))
  rw [hk]

/-- System window $\sigma$-algebra $\mathcal{G}_{\mathbb{T}_{[r,k]}} =
\sigma(\{\pi^{(q)}_{t_j} : q \in \mathcal{Q},\, r \le j \le k\})$ (Equation (42)). -/
abbrev probWindowSigma {Ω : Type*} {M Q : ℕ}
    (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (r k : Fin (M + 1)) : MeasurableSpace Ω :=
  ⨆ (q : Fin Q) (j : {j : Fin (M + 1) // r ≤ j ∧ j ≤ k}),
    MeasurableSpace.comap (prob j.1 q) inferInstance

theorem probWindowSigma_le_ambient {Ω : Type*} [m₀ : MeasurableSpace Ω] {M Q : ℕ}
    {prob : Fin (M + 1) → Fin Q → Ω → ℝ}
    (hprob_meas : ∀ m q, Measurable[m₀] (prob m q)) (r k : Fin (M + 1)) :
    probWindowSigma prob r k ≤ m₀ :=
  iSup_le fun q ↦ iSup_le fun j ↦ (hprob_meas j.1 q).comap_le

theorem measurable_prob_of_mem_window {Ω : Type*} {M Q : ℕ}
    (prob : Fin (M + 1) → Fin Q → Ω → ℝ) {r j k : Fin (M + 1)}
    (hrj : r ≤ j) (hjk : j ≤ k) (q : Fin Q) :
    Measurable[probWindowSigma prob r k] (prob j q) := by
  intro A hA
  have hle : MeasurableSpace.comap (prob j q) inferInstance ≤ probWindowSigma prob r k :=
    le_trans
      (le_iSup (fun u : {u : Fin (M + 1) // r ≤ u ∧ u ≤ k} ↦
        MeasurableSpace.comap (prob u.1 q) inferInstance) ⟨j, hrj, hjk⟩)
      (le_iSup (fun q' : Fin Q ↦ ⨆ u : {u : Fin (M + 1) // r ≤ u ∧ u ≤ k},
        MeasurableSpace.comap (prob u.1 q') inferInstance) q)
  exact hle _ (MeasurableSpace.measurableSet_comap.mpr ⟨A, hA, rfl⟩)

/-- View the pure-state evolution $\{|\psi_{t_k}\rangle\}_{k=0}^M$ as a
$\mathbb{T}$-indexed Hilbert-space stochastic process on `discreteHorizon t`
(Equations (28)–(30), (38)–(39)). -/
noncomputable def stateProcess {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M Q : ℕ} {t : Fin (M + 1) → ℝ} (eigenstate : Fin Q → H) (phase : Fin Q → ℝ)
    (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (_ : StrictMono t) :
    discreteHorizon t → Ω → H :=
  fun s ω ↦ pureState eigenstate phase (fun q ↦ prob (Classical.choose s.2) q ω)

@[simp]
theorem stateProcess_apply {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M Q : ℕ} {t : Fin (M + 1) → ℝ} (eigenstate : Fin Q → H) (phase : Fin Q → ℝ)
    (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (ht : StrictMono t)
    (k : Fin (M + 1)) (ω : Ω) :
    stateProcess eigenstate phase prob ht (discreteTime ht k) ω =
      pureState eigenstate phase (fun q ↦ prob k q ω) := by
  unfold stateProcess discreteTime
  have hk : Classical.choose (⟨k, rfl⟩ : ∃ j, t j = t k) = k :=
    ht.injective (Classical.choose_spec (⟨k, rfl⟩ : ∃ j, t j = t k))
  rw [hk]

/-- State window $\sigma$-algebra $\mathcal{G}^{\boldsymbol{\psi}}_{\mathbb{T}_{[r,k]}} =
\sigma(\{|\psi_{t_j}\rangle : r \le j \le k\})$ generated by the pure-state process on the
sub-window $\mathbb{T}_{[r,k]}$ (Equations (28)–(30), (38)–(42)). -/
noncomputable abbrev stateWindowSigma {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H]
    {M Q : ℕ} (eigenstate : Fin Q → H) (phase : Fin Q → ℝ)
    (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (r k : Fin (M + 1)) : MeasurableSpace Ω :=
  ⨆ (j : {j : Fin (M + 1) // r ≤ j ∧ j ≤ k}),
    MeasurableSpace.comap (fun ω ↦ pureState eigenstate phase (fun q ↦ prob j.1 q ω))
      inferInstance

/-- Equations (28)–(30) and (38)–(42): for an orthonormal eigenbasis $\{|E^{(q)}\rangle\}$ and
nonnegative probability coordinates $\pi_{t_j}^{(q)} \ge 0$, conditioning on the quantum pure
states $\{|\psi_{t_j}\rangle\}_{j=r}^k$ coincides with conditioning on the measurement outcome
probabilities $\{\pi_{t_j}^{(q)}\}_{j=r}^k$:
$\mathcal{G}^{\boldsymbol{\psi}}_{\mathbb{T}_{[r,k]}} = \mathcal{G}_{\mathbb{T}_{[r,k]}}$. -/
theorem stateWindowSigma_eq_probWindowSigma {Ω H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace H] [BorelSpace H]
    {M Q : ℕ} {eigenstate : Fin Q → H} (horth : Orthonormal ℂ eigenstate)
    (phase : Fin Q → ℝ) {prob : Fin (M + 1) → Fin Q → Ω → ℝ}
    (hprob_nonneg : ∀ m q ω, 0 ≤ prob m q ω) (r k : Fin (M + 1)) :
    stateWindowSigma eigenstate phase prob r k = probWindowSigma prob r k := by
  apply le_antisymm
  · refine iSup_le fun j ↦ Measurable.comap_le ?_
    have hcont : Continuous (fun p : Fin Q → ℝ ↦ pureState eigenstate phase p) := by
      unfold pureState
      have hterm : ∀ q : Fin Q, Continuous (fun p : Fin Q → ℝ ↦
          ((Real.sqrt (p q) : ℂ) * Complex.exp (Complex.I * (phase q : ℂ))) •
            eigenstate q) := fun q ↦
        ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_apply q))).mul
          continuous_const).smul continuous_const
      clear horth hprob_nonneg
      induction (Finset.univ : Finset (Fin Q)) using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : Fin Q → ℝ ↦ (0 : H)))
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm a).add ih
    have hprob_vec :
        Measurable[probWindowSigma prob r k] (fun ω (q : Fin Q) ↦ prob j.1 q ω) := by
      rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]
      intro q
      rw [MeasurableSpace.comap_comp]
      exact (measurable_prob_of_mem_window prob j.2.1 j.2.2 q).comap_le
    exact hcont.measurable.comp hprob_vec
  · refine iSup_le fun q ↦ iSup_le fun j ↦ Measurable.comap_le ?_
    let f : H → ℝ := fun ψ ↦ ‖⟪eigenstate q, ψ⟫_ℂ‖ ^ 2
    have hf_cont : Continuous f :=
      ((continuous_const.inner continuous_id).norm).pow 2
    have hstate_meas :
        Measurable[stateWindowSigma eigenstate phase prob r k]
          (fun ω ↦ pureState eigenstate phase (fun q' ↦ prob j.1 q' ω)) := by
      intro A hA
      have hle :
          MeasurableSpace.comap
            (fun ω ↦ pureState eigenstate phase (fun q' ↦ prob j.1 q' ω)) inferInstance ≤
            stateWindowSigma eigenstate phase prob r k :=
        le_iSup (fun u : {u : Fin (M + 1) // r ≤ u ∧ u ≤ k} ↦
          MeasurableSpace.comap
            (fun ω ↦ pureState eigenstate phase (fun q' ↦ prob u.1 q' ω)) inferInstance) j
      exact hle _ (MeasurableSpace.measurableSet_comap.mpr ⟨A, hA, rfl⟩)
    have hcomp :
        (fun ω ↦ f (pureState eigenstate phase (fun q' ↦ prob j.1 q' ω))) = prob j.1 q := by
      funext ω
      simp only [f]
      rw [inner_eigenstate_pureState horth phase (fun q' ↦ prob j.1 q' ω) q, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hphase : Complex.I * (phase q : ℂ) = ((phase q : ℝ) : ℂ) * Complex.I := by ring
      rw [hphase, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.sq_sqrt (hprob_nonneg j.1 q ω)]
    rw [← hcomp]
    exact hf_cont.measurable.comp hstate_meas

/-- Expected density matrix coordinates $\mathbb{E}^{\nu^{[t_0,t_{k-1}]}}[\Psi_{t_k}^{(i,j)}]$
at time $t_k$ given history up to $t_{k-1}$ (Equations (28)–(30), (40)). -/
noncomputable def condDensityCoord {Ω : Type*} [MeasurableSpace Ω]
    {M Q : ℕ} (ν : Measure Ω) (phase : Fin Q → ℝ)
    (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (k : Fin M) (i j : Fin Q) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * ((phase i : ℂ) - (phase j : ℂ))) *
    (ν[fun ω' ↦ Real.sqrt (prob k.succ i ω' * prob k.succ j ω') |
      probWindowSigma prob 0 k.castSucc] ω : ℂ)

theorem condDensityCoord_def {Ω : Type*} [MeasurableSpace Ω]
    {M Q : ℕ} (ν : Measure Ω) (phase : Fin Q → ℝ)
    (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (k : Fin M) (i j : Fin Q) (ω : Ω) :
    condDensityCoord ν phase prob k i j ω =
      Complex.exp (Complex.I * ((phase i : ℂ) - (phase j : ℂ))) *
        (ν[fun ω' ↦ Real.sqrt (prob k.succ i ω' * prob k.succ j ω') |
          probWindowSigma prob 0 k.castSucc] ω : ℂ) :=
  rfl

theorem integrable_prob_coord {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsFiniteMeasure ν] {M Q : ℕ}
    {prob : Fin (M + 1) → Fin Q → Ω → ℝ}
    (hprob_meas : ∀ m q, Measurable[m₀] (prob m q))
    (hprob_nonneg : ∀ m q ω, 0 ≤ prob m q ω)
    (hprob_le_one : ∀ m q ω, prob m q ω ≤ 1)
    (m : Fin (M + 1)) (q : Fin Q) :
    Integrable (prob m q) ν :=
  (integrable_const (1 : ℝ)).mono' (hprob_meas m q).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hprob_nonneg m q ω)]
      exact hprob_le_one m q ω)

theorem integrable_sqrt_prob_mul {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsFiniteMeasure ν] {M Q : ℕ}
    {prob : Fin (M + 1) → Fin Q → Ω → ℝ}
    (hprob_meas : ∀ m q, Measurable[m₀] (prob m q))
    (hprob_nonneg : ∀ m q ω, 0 ≤ prob m q ω)
    (hprob_le_one : ∀ m q ω, prob m q ω ≤ 1)
    (m : Fin (M + 1)) (i j : Fin Q) :
    Integrable (fun ω ↦ Real.sqrt (prob m i ω * prob m j ω)) ν := by
  have haes : AEStronglyMeasurable (fun ω ↦ Real.sqrt (prob m i ω * prob m j ω)) ν :=
    (((hprob_meas m i).mul (hprob_meas m j)).sqrt).aestronglyMeasurable
  refine (integrable_const (1 : ℝ)).mono' haes (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  calc prob m i ω * prob m j ω ≤ 1 * 1 :=
        mul_le_mul (hprob_le_one m i ω) (hprob_le_one m j ω) (hprob_nonneg m j ω) zero_le_one
    _ = 1 := one_mul 1

/-- Equations (28)–(30) and (40): the conditional expectation of the density matrix coordinate
$\Psi_{t_k}^{(i,j)}$ given $\mathcal{G}_{\mathbb{T}_{[t_0, t_{k-1}]}}$ equals
`condDensityCoord ν phase prob k i j` $\nu$-almost surely. -/
theorem condDensityCoord_eq_condExp {Ω H : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsFiniteMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M Q : ℕ} {eigenstate : Fin Q → H} (horth : Orthonormal ℂ eigenstate)
    (phase : Fin Q → ℝ) {prob : Fin (M + 1) → Fin Q → Ω → ℝ}
    (hprob_meas : ∀ m q, Measurable[m₀] (prob m q))
    (hprob_nonneg : ∀ m q ω, 0 ≤ prob m q ω)
    (hprob_le_one : ∀ m q ω, prob m q ω ≤ 1)
    (k : Fin M) (i j : Fin Q) :
    ν[fun ω' ↦ densityCoord eigenstate phase (fun q ↦ prob k.succ q ω') i j |
      probWindowSigma prob 0 k.castSucc] =ᵐ[ν]
      condDensityCoord ν phase prob k i j := by
  let f : Ω → ℝ := fun ω' ↦ Real.sqrt (prob k.succ i ω' * prob k.succ j ω')
  let c : ℂ := Complex.exp (Complex.I * ((phase i : ℂ) - (phase j : ℂ)))
  have hf_int : Integrable f ν :=
    integrable_sqrt_prob_mul hprob_meas hprob_nonneg hprob_le_one k.succ i j
  have hfn_eq : (fun ω' ↦ densityCoord eigenstate phase (fun q ↦ prob k.succ q ω') i j) =
      c • (Complex.ofRealCLM ∘ f) := by
    funext ω'
    rw [densityCoord_eq horth phase (fun q ↦ hprob_nonneg k.succ q ω') i j]
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Complex.ofRealCLM_apply, c, f]
    ring
  rw [hfn_eq]
  have hsmul :=
    condExp_smul (μ := ν) c (Complex.ofRealCLM ∘ f) (probWindowSigma prob 0 k.castSucc)
  have hofReal := Complex.ofRealCLM.comp_condExp_comm (μ := ν)
    (f := f) (m := probWindowSigma prob 0 k.castSucc) hf_int
  filter_upwards [hsmul, hofReal] with ω hs hr
  rw [hs, Pi.smul_apply, smul_eq_mul, ← hr]
  rfl

/-- Equation (56): the magnitude of the expected density matrix coordinate satisfies
$\left|\mathbb{E}^{\nu^{[t_0,t_{k-1}]}}[\Psi_{t_k}^{(i,j)}]\right| =
\mathbb{E}^\nu[\sqrt{\pi_{t_k}^{(i)}\pi_{t_k}^{(j)}} \mid \mathcal{G}_{\mathbb{T}_{[t_0,t_{k-1}]}}]$
$\nu$-almost surely. -/
theorem norm_condDensityCoord_eq {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} {M Q : ℕ} (phase : Fin Q → ℝ)
    (prob : Fin (M + 1) → Fin Q → Ω → ℝ)
    (k : Fin M) (i j : Fin Q) :
    ∀ᵐ ω ∂ν, ‖condDensityCoord ν phase prob k i j ω‖ =
      ν[fun ω' ↦ Real.sqrt (prob k.succ i ω' * prob k.succ j ω') |
        probWindowSigma prob 0 k.castSucc] ω := by
  have hce_nn : (0 : Ω → ℝ) ≤ᵐ[ν]
      ν[fun ω' ↦ Real.sqrt (prob k.succ i ω' * prob k.succ j ω') |
        probWindowSigma prob 0 k.castSucc] :=
    condExp_nonneg (μ := ν) (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
  filter_upwards [hce_nn] with ω hω
  simp only [Pi.zero_apply] at hω
  unfold condDensityCoord
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hω]
  have hdiff : Complex.I * ((phase i : ℂ) - (phase j : ℂ)) =
      ((phase i - phase j : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hdiff, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Equations (28)–(30), (38)–(40): conditioning the density matrix coordinate $\Psi_{t_k}^{(i,j)}$
on the pure-state history $\mathcal{G}^{\boldsymbol{\psi}}_{\mathbb{T}_{[t_0, t_{k-1}]}}$ equals
`condDensityCoord ν phase prob k i j` $\nu$-almost surely. -/
theorem condDensityCoord_eq_condExp_stateWindowSigma {Ω H : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsFiniteMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace H] [BorelSpace H]
    {M Q : ℕ} {eigenstate : Fin Q → H} (horth : Orthonormal ℂ eigenstate)
    (phase : Fin Q → ℝ) {prob : Fin (M + 1) → Fin Q → Ω → ℝ}
    (hprob_meas : ∀ m q, Measurable[m₀] (prob m q))
    (hprob_nonneg : ∀ m q ω, 0 ≤ prob m q ω)
    (hprob_le_one : ∀ m q ω, prob m q ω ≤ 1)
    (k : Fin M) (i j : Fin Q) :
    ν[fun ω' ↦ densityCoord eigenstate phase (fun q ↦ prob k.succ q ω') i j |
      stateWindowSigma eigenstate phase prob 0 k.castSucc] =ᵐ[ν]
      condDensityCoord ν phase prob k i j := by
  rw [stateWindowSigma_eq_probWindowSigma horth phase hprob_nonneg]
  exact condDensityCoord_eq_condExp horth phase hprob_meas hprob_nonneg hprob_le_one k i j

end DiscreteQuantumEvolution

/-! ### Shannon–Wiener Information and Sub-$\sigma$-Algebra Helpers -/

section ShannonWienerInformation

theorem measurable_mul_sub {Ω : Type*} (m : MeasurableSpace Ω)
    {f g : Ω → ℝ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ f ω * g ω) :=
  hf.mul hg

theorem measurableSet_le_sub {Ω : Type*} (m : MeasurableSpace Ω)
    {f g : Ω → ℝ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    MeasurableSet[m] {ω | f ω ≤ g ω} :=
  measurableSet_le hf hg

theorem measurableSet_eq_sub {Ω : Type*} (m : MeasurableSpace Ω)
    {f g : Ω → ℝ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    MeasurableSet[m] {ω | f ω = g ω} :=
  measurableSet_eq_fun hf hg

/-- Shannon–Wiener information $\mathcal{S} = \sum_{q \in \mathcal{Q}} \pi^{(q)} \log \pi^{(q)}
= -H(\pi)$ (negative discrete Shannon entropy, Equations (58), (61)). -/
noncomputable def shannonInfo {Q : ℕ} (p : Fin Q → ℝ) : ℝ :=
  - InformationTheory.finiteShannonEntropy p

@[simp]
theorem shannonInfo_def {Q : ℕ} (p : Fin Q → ℝ) :
    shannonInfo p = ∑ q : Fin Q, p q * Real.log (p q) := by
  rw [shannonInfo, InformationTheory.finiteShannonEntropy_def, neg_neg]

theorem shannonInfo_eq_neg_finiteShannonEntropy {Q : ℕ} (p : Fin Q → ℝ) :
    shannonInfo p = - InformationTheory.finiteShannonEntropy p :=
  rfl

theorem shannonInfo_eq_neg_sum_negMulLog {Q : ℕ} (p : Fin Q → ℝ) :
    shannonInfo p = - ∑ q : Fin Q, Real.negMulLog (p q) := by
  rw [shannonInfo_eq_neg_finiteShannonEntropy,
    InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]

theorem shannonInfo_nonpos_of_prob {Q : ℕ} {p : Fin Q → ℝ}
    (hp_nonneg : ∀ q, 0 ≤ p q) (hp_sum : ∑ q : Fin Q, p q = 1) :
    shannonInfo p ≤ 0 := by
  rw [shannonInfo_eq_neg_finiteShannonEntropy, neg_nonpos]
  exact InformationTheory.finiteShannonEntropy_nonneg
    (ProbabilityTheory.isProbDist_iff.mpr ⟨hp_nonneg, hp_sum⟩)

theorem integrable_mul_log_of_prob {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsFiniteMeasure ν] {X : Ω → ℝ}
    (hX_meas : Measurable[m₀] X) (hX_nonneg : ∀ ω, 0 ≤ X ω) (hX_le_one : ∀ ω, X ω ≤ 1) :
    Integrable (fun ω ↦ X ω * Real.log (X ω)) ν := by
  have haes : AEStronglyMeasurable (fun ω ↦ X ω * Real.log (X ω)) ν :=
    (hX_meas.mul hX_meas.log).aestronglyMeasurable
  refine (integrable_const (1 : ℝ)).mono' haes (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hnonpos : X ω * Real.log (X ω) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hX_nonneg ω) (Real.log_nonpos (hX_nonneg ω) (hX_le_one ω))
  have h1 := Real.negMulLog_le_one_sub_self (hX_nonneg ω)
  rw [Real.negMulLog_def] at h1
  rw [abs_of_nonpos hnonpos]
  linarith [hX_nonneg ω]

theorem integrable_sum_of_forall {Ω ι : Type*} [m₀ : MeasurableSpace Ω] {ν : Measure[m₀] Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext ω
    simp [Finset.sum_insert ha]

theorem condExp_sum_of_forall {Ω ι : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} (m : MeasurableSpace Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ν[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[ν] fun ω ↦ ∑ i ∈ s, ν[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact EventuallyEq.of_eq (condExp_zero (m₀ := m₀))
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := condExp_add (m₀ := m₀) (μ := ν) h1
      (integrable_sum_of_forall (m₀ := m₀) s h2) m
    have hfn : MeasureTheory.condExp (m₀ := m₀) m ν (fun ω' ↦ ∑ i ∈ insert a s, f i ω') =
        MeasureTheory.condExp (m₀ := m₀) m ν (f a + fun ω' ↦ ∑ i ∈ s, f i ω') := by
      congr 1; ext ω'; simp [Finset.sum_insert ha]
    rw [hfn]
    filter_upwards [hadd, ih h2] with ω haddω hihω
    rw [haddω, Pi.add_apply, hihω, Finset.sum_insert ha]

theorem stronglyMeasurable_sum_of_forall {Ω ι : Type*} (m : MeasurableSpace Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact stronglyMeasurable_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext ω
    simp [Finset.sum_insert ha]

/-- Integrability of the Shannon–Wiener information $\mathcal{S}_{t_m}$ for any measurable
probability process taking values in $[0, 1]$. -/
theorem integrable_shannonInfo_of_prob {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsFiniteMeasure ν] {M Q : ℕ}
    {prob : Fin (M + 1) → Fin Q → Ω → ℝ}
    (hprob_meas : ∀ m q, Measurable[m₀] (prob m q))
    (hprob_nonneg : ∀ m q ω, 0 ≤ prob m q ω)
    (hprob_le_one : ∀ m q ω, prob m q ω ≤ 1)
    (m : Fin (M + 1)) :
    Integrable (fun ω ↦ shannonInfo (fun q ↦ prob m q ω)) ν := by
  simp_rw [shannonInfo_def]
  exact integrable_sum_of_forall Finset.univ fun q _ ↦
    integrable_mul_log_of_prob (hprob_meas m q) (hprob_nonneg m q) (hprob_le_one m q)

/-- Equations (61)–(64): since $\mathcal{S}_{t_{k-1}}$ is measurable with respect to
$\mathcal{G}_{\mathbb{T}_{[t_0, t_{k-1}]}}$, conditioning leaves $\mathcal{S}_{t_{k-1}}$
invariant. -/
theorem condExp_shannonInfo_prev_eq {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsFiniteMeasure ν] {M Q : ℕ}
    {prob : Fin (M + 1) → Fin Q → Ω → ℝ}
    (hprob_meas : ∀ m q, Measurable[m₀] (prob m q))
    (hprob_nonneg : ∀ m q ω, 0 ≤ prob m q ω)
    (hprob_le_one : ∀ m q ω, prob m q ω ≤ 1)
    (k : Fin M) :
    ν[fun ω' ↦ shannonInfo (fun q ↦ prob k.castSucc q ω') |
      probWindowSigma prob 0 k.castSucc] =
      fun ω ↦ shannonInfo (fun q ↦ prob k.castSucc q ω) := by
  have hm : probWindowSigma prob 0 k.castSucc ≤ m₀ :=
    probWindowSigma_le_ambient hprob_meas 0 k.castSucc
  have hstr : StronglyMeasurable[probWindowSigma prob 0 k.castSucc]
      (fun ω ↦ shannonInfo (fun q ↦ prob k.castSucc q ω)) := by
    simp_rw [shannonInfo_def]
    refine stronglyMeasurable_sum_of_forall _ Finset.univ fun q _ ↦ ?_
    have hq := measurable_prob_of_mem_window prob (Fin.zero_le k.castSucc) le_rfl q
    exact (measurable_mul_sub _ hq hq.log).stronglyMeasurable
  exact condExp_of_stronglyMeasurable hm hstr
    (integrable_shannonInfo_of_prob hprob_meas hprob_nonneg hprob_le_one k.castSucc)

end ShannonWienerInformation

end Papers.arxiv_2509_19491
