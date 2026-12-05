module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Papers.arxiv_2509_08924.ContractionDecay
public import Papers.arxiv_2509_08924.ProcessMixing

/-!
# Non-Degenerate Qubit Depolarizing Propagators on the Stationary Circle

Constructs concrete two-dimensional (`D = 2`, qubit) continuous-time Markovian quantum dynamical
propagators on the compact probability space $\Omega = \mathbb{R} / 2\mathbb{Z}$ (`AddCircle 2`)
equipped with normalized Haar measure and translation flow, inhabiting the standing environment,
positivity, faithfulness, strict-positivity stopping-time, ergodicity, mixing, and independent
increment hypotheses of Pathirana and Schenker (`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».circleEnvironment`, `circleEnvironment_nontrivial`,
  `circleEnvironment_isErgodic`: ergodic stationary $\mathbb{R}$-flow on the nontrivial standard
  Borel space `AddCircle (2 : ℝ)` with normalized Haar probability measure.
* `Papers.«arxiv-2509.08924».qubitTargetState`, `qubitTargetState_isInteriorState`,
  `qubitTargetState_ne_maximallyMixed`: full-rank non-maximally-mixed qubit state
  $\mathrm{diag}(2/3, 1/3) \in \mathbb{S}_2^\circ$.
* `Papers.«arxiv-2509.08924».qubitDepolarizingOp`: one-parameter generalized depolarizing channel
  family relaxing toward `qubitTargetState`, with semigroup composition, norm continuity, explicit
  Hilbert–Schmidt adjoint, non-unitality, and strict positivity for $\gamma > 0$.
* `Papers.«arxiv-2509.08924».inhomogeneousQubitPropagator`: disorder-dependent time-inhomogeneous
  qubit propagator on `circleEnvironment` satisfying `SatisfiesAssumption1`,
  `SatisfiesAssumption2`, and `φ 0 1 0 ≠ φ 0 1 1`.
* `Papers.«arxiv-2509.08924».homogeneousQubitPropagator`,
  `homogeneousQubitPropagator_joint_properties`: non-unital qubit depolarizing flow on
  `circleEnvironment` jointly satisfying ergodicity, `SatisfiesAssumption1`,
  `SatisfiesAssumption2`, $\varphi$-, $\psi$-, and $\rho$-mixing, and joint independence of
  unit-step increments indexed by both $\mathbb{N}$ and $\mathbb{Z}$.

## Source correspondence

Instantiates the axiomatic framework of `Sections/1_intro.tex`
(`\label{dfn:random_interaction_model}`, `\label{assumption:1}`, `\label{assumption:2}`,
`\label{thm:existence_of_z_0}`, `\label{thm:super-op-convergence}`, `\label{thm:mixing}`,
`\label{thm:large_probability}`), `Sections/2_prelim.tex`
(Sections 2.1–2.3), and `Sections/4_mixing.tex`
(`\label{def:mixing_coefficients}`).

-/

public section

open Filter Function MeasureTheory Metric Set Topology Matrix
open scoped ComplexOrder ENNReal NNReal Pointwise

namespace Papers.arxiv_2509_08924

/-! ### 1. Ergodic stationary circle environment (`Ω = AddCircle 2`) -/

section CircleEnvironment

private lemma fact_zero_lt_two_val : (0 : ℝ) < 2 := by norm_num

local instance instFactZeroLtTwo : Fact ((0 : ℝ) < 2) := ⟨fact_zero_lt_two_val⟩

/-- The additive circle `AddCircle (2 : ℝ)` is nontrivial, witnessed by the distinct cosets of `0`
and `1`. -/
theorem circleEnvironment_nontrivial : Nontrivial (AddCircle (2 : ℝ)) := by
  refine ⟨⟨0, ((1 : ℝ) : AddCircle (2 : ℝ)), fun h ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 : ℝ)).mp h.symm
  rw [zsmul_eq_mul] at hn
  have h0 : ((2 : ℝ) * (n : ℤ) - 1 : ℝ) = 0 := by linarith
  have hn_le_or : n ≤ 0 ∨ 1 ≤ n := by omega
  rcases hn_le_or with hle | hge
  · have hcast : (n : ℝ) ≤ 0 := by exact_mod_cast hle
    linarith
  · have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
    linarith

/-- Stationary environment on the standard Borel space `AddCircle (2 : ℝ)` equipped with normalized
Haar probability measure `AddCircle.haarAddCircle` and left rotation flow
$\theta_h(\omega) = [h] + \omega$. -/
noncomputable def circleEnvironment : StationaryEnvironment (AddCircle (2 : ℝ)) where
  ℙ := AddCircle.haarAddCircle
  isProb := inferInstance
  θ h ω := (h : AddCircle (2 : ℝ)) + ω
  θ_zero ω := by simp
  θ_add h₁ h₂ ω := by rw [AddCircle.coe_add, add_assoc]
  measurePreserving h :=
    measurePreserving_add_left AddCircle.haarAddCircle (h : AddCircle (2 : ℝ))

@[simp]
lemma circleEnvironment_θ_apply (h : ℝ) (ω : AddCircle (2 : ℝ)) :
    circleEnvironment.θ h ω = (h : AddCircle (2 : ℝ)) + ω := by rfl

private lemma volume_eq_two_mul_circleEnvironment_prob (S : Set (AddCircle (2 : ℝ))) :
    (volume : Measure (AddCircle (2 : ℝ))) S = ENNReal.ofReal 2 * circleEnvironment.ℙ S := by
  have hprob : circleEnvironment.ℙ = AddCircle.haarAddCircle := rfl
  rw [hprob, AddCircle.volume_eq_smul_haarAddCircle, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]

private lemma volume_eq_zero_iff_circleEnvironment_prob_eq_zero (S : Set (AddCircle (2 : ℝ))) :
    (volume : Measure (AddCircle (2 : ℝ))) S = 0 ↔ circleEnvironment.ℙ S = 0 := by
  rw [volume_eq_two_mul_circleEnvironment_prob, mul_eq_zero]
  have h2 : ENNReal.ofReal (2 : ℝ) ≠ 0 := by simp
  exact or_iff_right h2

private lemma ae_eq_volume_of_ae_eq_circleEnvironment_prob {A B : Set (AddCircle (2 : ℝ))}
    (h : A =ᵐ[circleEnvironment.ℙ] B) : A =ᵐ[volume] B := by
  rw [MeasureTheory.ae_eq_set] at h ⊢
  exact ⟨(volume_eq_zero_iff_circleEnvironment_prob_eq_zero _).mpr h.1,
    (volume_eq_zero_iff_circleEnvironment_prob_eq_zero _).mpr h.2⟩

/-- Left translation flow on `circleEnvironment` is ergodic with respect to normalized Haar
probability measure. -/
theorem circleEnvironment_isErgodic : circleEnvironment.IsErgodic := by
  rw [StationaryEnvironment.isErgodic_def, isWeaklyErgodicFamily_def]
  intro E hE hinv
  let u : ℕ → AddCircle (2 : ℝ) := fun n ↦ (((2 : ℝ) / ((n + 1 : ℕ) : ℝ)) : AddCircle (2 : ℝ))
  have hu_vadd : ∀ n : ℕ, (u n +ᵥ E : Set (AddCircle (2 : ℝ))) =ᵐ[volume] E := fun n ↦ by
    let h : ℝ := -((2 : ℝ) / ((n + 1 : ℕ) : ℝ))
    have hset : (u n +ᵥ E : Set (AddCircle (2 : ℝ))) = circleEnvironment.θ h ⁻¹' E := by
      ext ω
      simp only [mem_vadd_set, mem_preimage, circleEnvironment_θ_apply, vadd_eq_add]
      have hcoe : (h : AddCircle (2 : ℝ)) = -u n := AddCircle.coe_neg _
      rw [hcoe]
      exact ⟨fun ⟨y, hy, hyω⟩ ↦ by subst hyω; simpa using hy,
        fun hω ↦ ⟨-u n + ω, hω, add_neg_cancel_left (u n) ω⟩⟩
    rw [hset]
    have hinv_h := hinv h
    rw [isEssentiallyInvariantSet_def] at hinv_h
    exact ae_eq_volume_of_ae_eq_circleEnvironment_prob hinv_h
  have hu_ord : Tendsto (addOrderOf ∘ u) atTop atTop := by
    have hord : addOrderOf ∘ u = fun n : ℕ ↦ n + 1 := funext fun n ↦
      AddCircle.addOrderOf_period_div (Nat.succ_pos n)
    rw [hord]
    exact tendsto_add_atTop_nat 1
  rcases AddCircle.ae_empty_or_univ_of_forall_vadd_ae_eq_self hE.nullMeasurableSet hu_vadd hu_ord
    with hemp | huniv
  · rw [ae_eq_empty, volume_eq_zero_iff_circleEnvironment_prob_eq_zero] at hemp
    exact Or.inl hemp
  · right
    have hc0 : circleEnvironment.ℙ Eᶜ = 0 := by
      rw [← volume_eq_zero_iff_circleEnvironment_prob_eq_zero]
      exact ae_eq_univ.mp huniv
    have htot := prob_add_prob_compl (μ := circleEnvironment.ℙ) hE
    rw [hc0, add_zero] at htot
    exact htot

end CircleEnvironment

/-! ### 2. Non-maximally-mixed full-rank qubit target state (`D = 2`) -/

section QubitTargetState

private lemma qubitTargetMat_posDef :
    (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℂ) else (1 / 3 : ℂ))).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · rw [Complex.pos_iff]
    constructor <;> norm_num
  · norm_num [Complex.pos_iff]

/-- Non-maximally-mixed full-rank qubit density matrix
$\mathrm{diag}(2/3, 1/3) \in \mathbb{S}_2$. -/
noncomputable def qubitTargetState : DensityMatrix 2 :=
  DensityMatrix.mkOfPosSemidef
    (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℂ) else (1 / 3 : ℂ))
    qubitTargetMat_posDef.posSemidef
    (by
      rw [Matrix.trace_diagonal, Fin.sum_univ_two]
      norm_num)

@[simp]
lemma qubitTargetState_mat :
    qubitTargetState.mat =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℂ) else (1 / 3 : ℂ)) := by
  simp only [qubitTargetState, DensityMatrix.mkOfPosSemidef_mat]

/-- The diagonal state `qubitTargetState` is positive definite and hence lies in the state-space
interior $\mathbb{S}_2^\circ$. -/
theorem qubitTargetState_isInteriorState : IsInteriorState qubitTargetState := by
  rw [isInteriorState_iff, qubitTargetState_mat]
  exact qubitTargetMat_posDef

/-- The diagonal state `qubitTargetState` is distinct from the maximally mixed qubit state
$\frac{1}{2} I_2$. -/
theorem qubitTargetState_ne_maximallyMixed : qubitTargetState ≠ maximallyMixedState 2 := by
  intro h
  have h00 := congrFun (congrFun (congrArg DensityMatrix.mat h) 0) 0
  simp [qubitTargetState_mat, maximallyMixedState_mat] at h00
  norm_num at h00

end QubitTargetState

/-! ### 3. Generalized qubit depolarizing super-operator semigroup -/

section QubitDepolarizingChannel

/-- Generalized qubit depolarizing super-operator
$\Phi_\gamma(X) = e^{-\gamma} X + (1 - e^{-\gamma})\,\mathrm{Tr}(X)\,\sigma_*$, where $\sigma_*$
is `qubitTargetState`. -/
noncomputable def qubitDepolarizingOp (γ : ℝ) : SuperOp 2 :=
  Real.exp (-γ) • SuperOp.id 2 + (1 - Real.exp (-γ)) • rankOneSuperOp 1 qubitTargetState.mat

@[simp]
lemma qubitDepolarizingOp_apply (γ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDepolarizingOp γ X =
      (Real.exp (-γ) : ℂ) • X +
        ((1 - Real.exp (-γ) : ℝ) : ℂ) • (X.trace • qubitTargetState.mat) := by
  simp [qubitDepolarizingOp]

/-- At zero damping parameter $\gamma = 0$, `qubitDepolarizingOp 0` is the identity super-operator.
-/
@[simp]
theorem qubitDepolarizingOp_zero : qubitDepolarizingOp 0 = SuperOp.id 2 := by
  simp [qubitDepolarizingOp]

/-- One-parameter semigroup law $\Phi_{\gamma_1 + \gamma_2} = \Phi_{\gamma_2} \circ \Phi_{\gamma_1}$
for `qubitDepolarizingOp`. -/
theorem qubitDepolarizingOp_add (γ₁ γ₂ : ℝ) :
    qubitDepolarizingOp (γ₁ + γ₂) = (qubitDepolarizingOp γ₂).comp (qubitDepolarizingOp γ₁) := by
  ext X i j
  simp only [qubitDepolarizingOp_apply, SuperOp.comp_apply, Matrix.trace_add, Matrix.trace_smul,
    qubitTargetState.trace_eq_one, smul_eq_mul, mul_one, Matrix.add_apply, Matrix.smul_apply,
    neg_add, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Operator-norm continuity of $\gamma \mapsto \Phi_\gamma$ from $\mathbb{R}$ into `SuperOp 2`. -/
@[continuity]
theorem continuous_qubitDepolarizingOp : Continuous qubitDepolarizingOp := by
  unfold qubitDepolarizingOp
  exact ((Real.continuous_exp.comp continuous_neg).smul continuous_const).add
    ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).smul continuous_const)

/-- Injectivity of the parameter map $\gamma \mapsto \Phi_\gamma$. -/
theorem qubitDepolarizingOp_injective : Function.Injective qubitDepolarizingOp := by
  intro γ₁ γ₂ h
  have hmat :=
    congrFun (congrFun (congrArg (fun φ : SuperOp 2 ↦ φ (Matrix.single 0 1 1)) h) 0) 1
  have htr : (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp
  simp only [qubitDepolarizingOp_apply, htr, zero_smul, smul_zero, add_zero, Matrix.smul_apply,
    Fin.isValue, smul_eq_mul] at hmat
  have h01 : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) 0 1 = 1 := by simp
  rw [h01, mul_one, mul_one, Complex.ofReal_inj] at hmat
  exact neg_injective (Real.exp_injective hmat)

/-- Non-unitality of `qubitDepolarizingOp γ` for every nonzero parameter $\gamma \ne 0$:
$\Phi_\gamma(I_2) \ne I_2$. -/
theorem qubitDepolarizingOp_one_ne_one {γ : ℝ} (hγ : γ ≠ 0) :
    qubitDepolarizingOp γ 1 ≠ 1 := by
  intro h
  have h00 := congrArg Complex.re (congrFun (congrFun h 0) 0)
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
    rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  simp only [qubitDepolarizingOp_apply, htr1, qubitTargetState_mat, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, ↓reduceIte, smul_eq_mul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    mul_one, zero_mul, sub_zero] at h00
  have hre1 : (2 : ℂ).re = 2 := by norm_num
  have him1 : (2 : ℂ).im = 0 := by norm_num
  have hre2 : (2 / 3 : ℂ).re = 2 / 3 := by norm_num
  have him2 : (2 / 3 : ℂ).im = 0 := by norm_num
  rw [hre1, him1, hre2, him2] at h00
  have hexp : Real.exp (-γ) = 1 := by linarith
  exact hγ (neg_eq_zero.mp ((Real.exp_eq_one_iff (-γ)).mp hexp))

/-- Explicit Hilbert–Schmidt adjoint formula
$\Phi_\gamma^\dagger(B) = e^{-\gamma} B + (1 - e^{-\gamma})\,\mathrm{Tr}(\sigma_* B)\,I_2$. -/
theorem superOpAdjoint_qubitDepolarizingOp (γ : ℝ) :
    superOpAdjoint (qubitDepolarizingOp γ) =
      Real.exp (-γ) • SuperOp.id 2 +
        (1 - Real.exp (-γ)) • rankOneSuperOp qubitTargetState.mat 1 := by
  symm
  refine eq_superOpAdjoint_of_hsInner_eq _ _ fun A B ↦ ?_
  simp only [qubitDepolarizingOp_apply, SuperOp.add_apply, SuperOp.real_smul_apply,
    SuperOp.id_apply, rankOneSuperOp_apply, smul_smul, hsInner_add_left, hsInner_add_right,
    hsInner_smul_left, hsInner_smul_right, hsInner_one_right]
  have hconjA : Aᴴ.trace = starRingEnd ℂ A.trace := by
    rw [Matrix.trace_conjTranspose, Complex.star_def]
  have hσ : hsInner qubitTargetState.mat B = (qubitTargetState.mat * B).trace := by
    rw [hsInner_def, qubitTargetState.posSemidef.isHermitian.eq]
  rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal, hconjA, hσ]
  ring

/-- Pointwise matrix evaluation of `superOpAdjoint (qubitDepolarizingOp γ)`. -/
theorem superOpAdjoint_qubitDepolarizingOp_apply (γ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    superOpAdjoint (qubitDepolarizingOp γ) B =
      (Real.exp (-γ) : ℂ) • B +
        ((1 - Real.exp (-γ) : ℝ) : ℂ) •
          ((qubitTargetState.mat * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [superOpAdjoint_qubitDepolarizingOp]
  simp

/-- For every $\gamma > 0$, `qubitDepolarizingOp γ` is strictly positive on $\mathbb{S}_2$. -/
theorem isStrictlyPositiveSuperOp_qubitDepolarizingOp {γ : ℝ} (hγ : 0 < γ) :
    IsStrictlyPositiveSuperOp (qubitDepolarizingOp γ) := by
  rw [isStrictlyPositiveSuperOp_def]
  intro ρ
  rw [qubitDepolarizingOp_apply, ρ.trace_eq_one, one_smul]
  have hsmul1 : (Real.exp (-γ) : ℂ) • ρ.mat = Real.exp (-γ) • ρ.mat := by
    ext i j; simp [Complex.real_smul]
  have hsmul2 : ((1 - Real.exp (-γ) : ℝ) : ℂ) • qubitTargetState.mat =
      (1 - Real.exp (-γ)) • qubitTargetState.mat := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul1, hsmul2]
  have hexp_pos : 0 ≤ Real.exp (-γ) := (Real.exp_pos (-γ)).le
  have h1m_pos : 0 < 1 - Real.exp (-γ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have hpd : qubitTargetState.mat.PosDef :=
    (isInteriorState_iff _).mp qubitTargetState_isInteriorState
  exact Matrix.PosDef.posSemidef_add (ρ.posSemidef.smul hexp_pos) (hpd.smul h1m_pos)

private lemma id_mem_bothPosFaithfulCone (D : ℕ) : SuperOp.id D ∈ BothPosFaithfulCone D := by
  have hid_cone : InPosFaithfulCone (SuperOp.id D) := by
    rw [inPosFaithfulCone_iff, isPositiveSuperOp_def, isFaithfulOnStates_def]
    refine ⟨fun _ hX ↦ by simpa [SuperOp.id_apply] using hX, fun ρ h0 ↦ ?_⟩
    have htr := ρ.trace_eq_one
    rw [SuperOp.id_apply] at h0
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have hadj : superOpAdjoint (SuperOp.id D) = SuperOp.id D :=
    (eq_superOpAdjoint_of_hsInner_eq _ _ fun _ _ ↦ by simp [SuperOp.id_apply]).symm
  rw [mem_bothPosFaithfulCone_iff, hadj]
  exact ⟨hid_cone, hid_cone⟩

/-- For every $\gamma \ge 0$, both `qubitDepolarizingOp γ` and its Hilbert–Schmidt adjoint belong
to the positive faithful cone $\mathcal{P}(\mathbb{M}_2)$. -/
theorem qubitDepolarizingOp_mem_bothPosFaithfulCone {γ : ℝ} (hγ : 0 ≤ γ) :
    qubitDepolarizingOp γ ∈ BothPosFaithfulCone 2 := by
  rcases eq_or_lt_of_le hγ with rfl | hpos
  · rw [qubitDepolarizingOp_zero]
    exact id_mem_bothPosFaithfulCone 2
  · have hsp := isStrictlyPositiveSuperOp_qubitDepolarizingOp hpos
    exact (mem_bothPosFaithfulCone_iff _).mpr
      ⟨hsp.inPosFaithfulCone, ((isStrictlyPositiveSuperOp_adjoint_iff _).mpr hsp).inPosFaithfulCone⟩

end QubitDepolarizingChannel

/-! ### 4. Model A: Disorder-dependent time-inhomogeneous propagator on `AddCircle 2` -/

section InhomogeneousModel

private lemma periodic_cos_pi_mul :
    Function.Periodic (fun u : ℝ ↦ Real.cos (Real.pi * u)) (2 : ℝ) := by
  intro u
  dsimp only
  have h : Real.pi * (u + 2) = Real.pi * u + 2 * Real.pi := by ring
  rw [h]
  exact Real.cos_periodic (Real.pi * u)

/-- Continuous periodic lift of $u \mapsto \cos(\pi u)$ from $\mathbb{R}$ to `AddCircle (2 : ℝ)`. -/
noncomputable def cosLift : AddCircle (2 : ℝ) → ℝ :=
  periodic_cos_pi_mul.lift

@[simp]
lemma cosLift_coe (u : ℝ) : cosLift (u : AddCircle (2 : ℝ)) = Real.cos (Real.pi * u) :=
  periodic_cos_pi_mul.lift_coe u

/-- Continuity of `cosLift` on `AddCircle (2 : ℝ)`. -/
@[continuity]
theorem continuous_cosLift : Continuous cosLift :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- Integrated random damping rate
$\Gamma_{s,t}(\omega) = (t - s) + \frac{1}{2\pi}(\cos\pi(s + \omega) - \cos\pi(t + \omega))$ on
`AddCircle (2 : ℝ)`, corresponding to the positive instantaneous rate
$\gamma(u, \omega) = 1 + \frac{1}{2}\sin\pi(u + \omega) \ge \frac{1}{2}$. -/
noncomputable def inhomogeneousRate (s t : ℝ) (ω : AddCircle (2 : ℝ)) : ℝ :=
  (t - s) +
    (1 / (2 * Real.pi)) *
      (cosLift ((s : AddCircle (2 : ℝ)) + ω) - cosLift ((t : AddCircle (2 : ℝ)) + ω))

lemma inhomogeneousRate_def (s t : ℝ) (ω : AddCircle (2 : ℝ)) :
    inhomogeneousRate s t ω =
      (t - s) +
        (1 / (2 * Real.pi)) *
          (cosLift ((s : AddCircle (2 : ℝ)) + ω) - cosLift ((t : AddCircle (2 : ℝ)) + ω)) := by
  rfl

private lemma abs_cosLift_sub_le (s t : ℝ) (ω : AddCircle (2 : ℝ)) :
    |cosLift ((s : AddCircle (2 : ℝ)) + ω) - cosLift ((t : AddCircle (2 : ℝ)) + ω)| ≤
      Real.pi * |t - s| := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ω
  rw [← AddCircle.coe_add, ← AddCircle.coe_add, cosLift_coe, cosLift_coe]
  have hlip := Real.lipschitzWith_cos.dist_le_mul (Real.pi * (s + x)) (Real.pi * (t + x))
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
  have harg : Real.pi * (s + x) - Real.pi * (t + x) = -(Real.pi * (t - s)) := by ring
  rw [harg, abs_neg, abs_mul, abs_of_pos Real.pi_pos] at hlip
  exact hlip

/-- Uniform strictly positive drift bound $\frac{1}{2}(t - s) \le \Gamma_{s,t}(\omega)$ for all
$s \le t$ and $\omega \in \mathrm{AddCircle}(2)$. -/
theorem half_sub_le_inhomogeneousRate {s t : ℝ} (hst : s ≤ t) (ω : AddCircle (2 : ℝ)) :
    (t - s) / 2 ≤ inhomogeneousRate s t ω := by
  have habs := abs_cosLift_sub_le s t ω
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at habs
  have hdiv_pos : 0 < 1 / (2 * Real.pi) := div_pos one_pos (mul_pos two_pos Real.pi_pos)
  have hmul := mul_le_mul_of_nonneg_left habs hdiv_pos.le
  rw [← abs_of_pos hdiv_pos, ← abs_mul] at hmul
  have hrhs : |1 / (2 * Real.pi)| * (Real.pi * (t - s)) = (t - s) / 2 := by
    rw [abs_of_pos hdiv_pos]
    field_simp [Real.pi_pos.ne']
  rw [hrhs] at hmul
  have hlow := (abs_le.mp hmul).1
  rw [inhomogeneousRate_def]
  linarith

private lemma inhomogeneousRate_nonneg {s t : ℝ} (hst : s ≤ t) (ω : AddCircle (2 : ℝ)) :
    0 ≤ inhomogeneousRate s t ω :=
  (div_nonneg (sub_nonneg.mpr hst) zero_le_two).trans (half_sub_le_inhomogeneousRate hst ω)

private lemma inhomogeneousRate_pos {s t : ℝ} (hst : s < t) (ω : AddCircle (2 : ℝ)) :
    0 < inhomogeneousRate s t ω :=
  (half_pos (sub_pos.mpr hst)).trans_le (half_sub_le_inhomogeneousRate hst.le ω)

private lemma inhomogeneousRate_add_cocycle (r s t : ℝ) (ω : AddCircle (2 : ℝ)) :
    inhomogeneousRate r s ω + inhomogeneousRate s t ω = inhomogeneousRate r t ω := by
  dsimp [inhomogeneousRate]
  ring

private lemma inhomogeneousRate_shift (s t h : ℝ) (ω : AddCircle (2 : ℝ)) :
    inhomogeneousRate (s + h) (t + h) ω = inhomogeneousRate s t (circleEnvironment.θ h ω) := by
  simp only [inhomogeneousRate, circleEnvironment_θ_apply, AddCircle.coe_add, add_assoc]
  ring

private lemma continuous_inhomogeneousRate (s t : ℝ) : Continuous (inhomogeneousRate s t) := by
  unfold inhomogeneousRate
  exact continuous_const.add (continuous_const.mul
    ((continuous_cosLift.comp (continuous_const_add (s : AddCircle (2 : ℝ)))).sub
      (continuous_cosLift.comp (continuous_const_add (t : AddCircle (2 : ℝ))))))

/-- Disorder-dependent time-inhomogeneous qubit dynamical propagator on `circleEnvironment` driven
by `inhomogeneousRate`. -/
noncomputable def inhomogeneousQubitPropagator : DynamicalPropagator circleEnvironment 2 where
  φ s t ω := qubitDepolarizingOp (inhomogeneousRate s t ω)
  measurable_φ _ _ _ :=
    (continuous_qubitDepolarizingOp.comp (continuous_inhomogeneousRate _ _)).measurable
  ae_valid := Eventually.of_forall fun ω ↦
    ⟨fun _ _ hst ↦ ((mem_bothPosFaithfulCone_iff _).mp
      (qubitDepolarizingOp_mem_bothPosFaithfulCone (inhomogeneousRate_nonneg hst ω))).1.isPositive,
     fun r s t _ _ ↦ by
      rw [← qubitDepolarizingOp_add, inhomogeneousRate_add_cocycle],
     fun s t h _ ↦ by
      rw [inhomogeneousRate_shift]⟩

@[simp]
lemma inhomogeneousQubitPropagator_φ_apply (s t : ℝ) (ω : AddCircle (2 : ℝ)) :
    inhomogeneousQubitPropagator.φ s t ω = qubitDepolarizingOp (inhomogeneousRate s t ω) := by
  rfl

/-- The time-inhomogeneous qubit propagator satisfies `SatisfiesAssumption1` everywhere on
`circleEnvironment`. -/
theorem inhomogeneousQubitPropagator_satisfiesAssumption1 :
    inhomogeneousQubitPropagator.SatisfiesAssumption1 :=
  Eventually.of_forall fun ω _ _ hst ↦
    qubitDepolarizingOp_mem_bothPosFaithfulCone (inhomogeneousRate_nonneg hst ω)

private lemma tauPlus_eq_zero_of_forall_pos {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {env : StationaryEnvironment Ω} {D : ℕ} (prop : DynamicalPropagator env D) (ω : Ω)
    (hsp : ∀ t₀ : ℝ, 0 < t₀ → IsStrictlyPositiveSuperOp (prop.φ 0 t₀ ω)) :
    prop.tauPlus ω = 0 := by
  have hle : ∀ ε : ℝ, 0 < ε → prop.tauPlus ω ≤ (ε : EReal) := fun ε hε ↦ by
    rw [DynamicalPropagator.tauPlus_def]
    exact sInf_le ⟨ε, hε, rfl, hsp ε hε⟩
  have hnn := prop.tauPlus_nonneg ω
  have hntop : prop.tauPlus ω ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 1) (hle 1 one_pos)
  have hnbot : prop.tauPlus ω ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hnn
  set r : ℝ := (prop.tauPlus ω).toReal
  have hcoe : prop.tauPlus ω = (r : EReal) := (EReal.coe_toReal hntop hnbot).symm
  have hr0 : 0 ≤ r := by
    rw [hcoe] at hnn
    exact EReal.coe_nonneg.mp hnn
  have hr_le : r ≤ 0 := by
    by_contra! hrpos
    have hhalf := hle (r / 2) (half_pos hrpos)
    rw [hcoe, EReal.coe_le_coe_iff] at hhalf
    linarith
  rw [hcoe, le_antisymm hr_le hr0, EReal.coe_zero]

private lemma tauMinus_eq_zero_of_forall_neg {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {env : StationaryEnvironment Ω} {D : ℕ} (prop : DynamicalPropagator env D) (ω : Ω)
    (hsp : ∀ s₀ : ℝ, s₀ < 0 → IsStrictlyPositiveSuperOp (prop.φ s₀ 0 ω)) :
    prop.tauMinus ω = 0 := by
  have hge : ∀ s₀ : ℝ, s₀ < 0 → (s₀ : EReal) ≤ prop.tauMinus ω := fun s₀ hs₀ ↦ by
    rw [DynamicalPropagator.tauMinus_def]
    exact le_sSup ⟨s₀, hs₀, rfl, hsp s₀ hs₀⟩
  have hnp := prop.tauMinus_nonpos ω
  have hntop : prop.tauMinus ω ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hnp
  have hnbot : prop.tauMinus ω ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-1)) (hge (-1) (by norm_num))
  set r : ℝ := (prop.tauMinus ω).toReal
  have hcoe : prop.tauMinus ω = (r : EReal) := (EReal.coe_toReal hntop hnbot).symm
  have hr0 : r ≤ 0 := by
    rw [hcoe] at hnp
    exact EReal.coe_nonpos.mp hnp
  have hr_ge : 0 ≤ r := by
    by_contra! hrneg
    have hhalf := hge (r / 2) (by linarith)
    rw [hcoe, EReal.coe_le_coe_iff] at hhalf
    linarith
  rw [hcoe, le_antisymm hr0 hr_ge, EReal.coe_zero]

/-- Forward strict-positivity threshold $\tau^+(\omega) = 0$ for `inhomogeneousQubitPropagator`. -/
theorem inhomogeneousQubitPropagator_tauPlus_eq_zero (ω : AddCircle (2 : ℝ)) :
    inhomogeneousQubitPropagator.tauPlus ω = 0 :=
  tauPlus_eq_zero_of_forall_pos _ ω fun _ ht₀ ↦
    isStrictlyPositiveSuperOp_qubitDepolarizingOp (inhomogeneousRate_pos ht₀ ω)

/-- Backward strict-positivity threshold $\tau^-(\omega) = 0$ for `inhomogeneousQubitPropagator`. -/
theorem inhomogeneousQubitPropagator_tauMinus_eq_zero (ω : AddCircle (2 : ℝ)) :
    inhomogeneousQubitPropagator.tauMinus ω = 0 :=
  tauMinus_eq_zero_of_forall_neg _ ω fun _ hs₀ ↦
    isStrictlyPositiveSuperOp_qubitDepolarizingOp (inhomogeneousRate_pos hs₀ ω)

/-- The time-inhomogeneous qubit propagator satisfies `SatisfiesAssumption2` everywhere on
`circleEnvironment`. -/
theorem inhomogeneousQubitPropagator_satisfiesAssumption2 :
    inhomogeneousQubitPropagator.SatisfiesAssumption2 :=
  Eventually.of_forall fun ω ↦ by
    rw [inhomogeneousQubitPropagator_tauPlus_eq_zero,
      inhomogeneousQubitPropagator_tauMinus_eq_zero]
    exact ⟨EReal.zero_lt_top, EReal.bot_lt_zero⟩

/-- Genuine disorder dependence of `inhomogeneousQubitPropagator`: its unit-interval map $[0, 1]$
takes distinct super-operator values at $\omega = 0$ and $\omega = [1]$. -/
theorem inhomogeneousQubitPropagator_nonconstant :
    inhomogeneousQubitPropagator.φ 0 1 0 ≠
      inhomogeneousQubitPropagator.φ 0 1 ((1 : ℝ) : AddCircle (2 : ℝ)) := by
  intro h
  have hrate := qubitDepolarizingOp_injective h
  have hr0 : inhomogeneousRate 0 1 0 = 1 + 1 / Real.pi := by
    rw [inhomogeneousRate_def, AddCircle.coe_zero, zero_add, add_zero,
      ← AddCircle.coe_zero (p := (2 : ℝ)), cosLift_coe, cosLift_coe]
    simp only [mul_zero, mul_one, Real.cos_zero, Real.cos_pi]
    field_simp [Real.pi_pos.ne']
    ring
  have hr1 : inhomogeneousRate 0 1 ((1 : ℝ) : AddCircle (2 : ℝ)) = 1 - 1 / Real.pi := by
    have h11 : ((1 : ℝ) : AddCircle (2 : ℝ)) + ((1 : ℝ) : AddCircle (2 : ℝ)) = 0 := by
      rw [← AddCircle.coe_add]
      norm_num [AddCircle.coe_period]
    rw [inhomogeneousRate_def, AddCircle.coe_zero, zero_add, h11,
      ← AddCircle.coe_zero (p := (2 : ℝ)), cosLift_coe, cosLift_coe]
    simp only [mul_one, mul_zero, Real.cos_pi, Real.cos_zero]
    field_simp [Real.pi_pos.ne']
    ring
  rw [hr0, hr1] at hrate
  have hpi : 0 < 1 / Real.pi := div_pos one_pos Real.pi_pos
  linarith

/-- Non-unitality of `inhomogeneousQubitPropagator`: for every interval `s < t` and disorder
configuration $\omega \in \mathrm{AddCircle}(2)$, $\varphi_{s,t}^\omega(I_2) \ne I_2$. -/
theorem inhomogeneousQubitPropagator_one_ne_one {s t : ℝ} (hst : s < t)
    (ω : AddCircle (2 : ℝ)) :
    inhomogeneousQubitPropagator.φ s t ω 1 ≠ 1 :=
  qubitDepolarizingOp_one_ne_one (inhomogeneousRate_pos hst ω).ne'

end InhomogeneousModel

/-! ### 5. Model B: Non-unital qubit depolarizing flow jointly satisfying mixing & independence -/

section HomogeneousModel

private lemma isPhiMixing_const {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (c : E) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsPhiMixing (fun (_ : ℕ) (_ : Ω) ↦ c) μ := by
  rw [isPhiMixing_iff]
  have h0 : PaperLib.ProbabilityTheory.natProcessPhiMixing
      (fun (_ : ℕ) (_ : Ω) ↦ c) μ = fun _ ↦ 0 := by
    ext m
    exact PaperLib.ProbabilityTheory.natProcessPhiMixing_const c μ m
  rw [h0]
  exact tendsto_const_nhds

private lemma isPsiMixing_const {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (c : E) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsPsiMixing (fun (_ : ℕ) (_ : Ω) ↦ c) μ := by
  rw [isPsiMixing_iff]
  have hbot : psiMixing (⊥ : MeasurableSpace Ω) ⊥ μ = 0 :=
    psiMixing_eq_zero_iff_indep.mpr (ProbabilityTheory.indep_bot_left ⊥)
  have h0 : processPsiMixing (fun (_ : ℕ) (_ : Ω) ↦ c) μ = fun _ ↦ 0 := by
    ext m
    rw [processPsiMixing_def]
    simp [hbot]
  rw [h0]
  exact tendsto_const_nhds

private lemma isRhoMixing_const {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (c : E) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsRhoMixing (fun (_ : ℕ) (_ : Ω) ↦ c) μ := by
  rw [isRhoMixing_iff]
  have hbot : rhoMixing (⊥ : MeasurableSpace Ω) ⊥ μ = 0 :=
    (rhoMixing_eq_zero_iff_indep bot_le bot_le).mpr (ProbabilityTheory.indep_bot_left ⊥)
  have h0 : processRhoMixing (fun (_ : ℕ) (_ : Ω) ↦ c) μ = fun _ ↦ 0 := by
    ext m
    rw [processRhoMixing_def]
    simp [hbot]
  rw [h0]
  exact tendsto_const_nhds

private lemma iIndepFun_const_family {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (c : ι → E) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ProbabilityTheory.iIndepFun (fun i : ι ↦ fun _ : Ω ↦ c i) μ := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hS
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert has]
    by_cases ha : c a ∈ sets a
    · have hpre : (fun _ : Ω ↦ c a) ⁻¹' sets a = Set.univ := by ext; simp [ha]
      rw [hpre, Set.univ_inter, measure_univ, one_mul]
      exact ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    · have hpre : (fun _ : Ω ↦ c a) ⁻¹' sets a = ∅ := by ext; simp [ha]
      rw [hpre, Set.empty_inter, measure_empty, zero_mul]

/-- Non-unital stationary qubit depolarizing propagator
$\varphi_{s,t}^\omega = \Phi_{t - s}$ on `circleEnvironment`. -/
noncomputable def homogeneousQubitPropagator : DynamicalPropagator circleEnvironment 2 where
  φ s t _ := qubitDepolarizingOp (t - s)
  measurable_φ _ _ _ := measurable_const
  ae_valid := Eventually.of_forall fun _ ↦
    ⟨fun _ _ hst ↦ ((mem_bothPosFaithfulCone_iff _).mp
      (qubitDepolarizingOp_mem_bothPosFaithfulCone (sub_nonneg.mpr hst))).1.isPositive,
     fun r s t _ _ ↦ by
      rw [← qubitDepolarizingOp_add]
      congr 1
      ring,
     fun s t h _ ↦ by
      rw [add_sub_add_right_eq_sub]⟩

@[simp]
lemma homogeneousQubitPropagator_φ_apply (s t : ℝ) (ω : AddCircle (2 : ℝ)) :
    homogeneousQubitPropagator.φ s t ω = qubitDepolarizingOp (t - s) := by
  rfl

/-- Non-unitality of `homogeneousQubitPropagator` for all $s \ne t$. -/
theorem homogeneousQubitPropagator_one_ne_one {s t : ℝ} (hne : s ≠ t)
    (ω : AddCircle (2 : ℝ)) :
    homogeneousQubitPropagator.φ s t ω 1 ≠ 1 :=
  qubitDepolarizingOp_one_ne_one (sub_ne_zero.mpr hne.symm)

/-- `homogeneousQubitPropagator` satisfies `SatisfiesAssumption1` everywhere on
`circleEnvironment`. -/
theorem homogeneousQubitPropagator_satisfiesAssumption1 :
    homogeneousQubitPropagator.SatisfiesAssumption1 :=
  Eventually.of_forall fun _ _ _ hst ↦
    qubitDepolarizingOp_mem_bothPosFaithfulCone (sub_nonneg.mpr hst)

/-- Forward strict-positivity threshold $\tau^+(\omega) = 0$ for `homogeneousQubitPropagator`. -/
theorem homogeneousQubitPropagator_tauPlus_eq_zero (ω : AddCircle (2 : ℝ)) :
    homogeneousQubitPropagator.tauPlus ω = 0 :=
  tauPlus_eq_zero_of_forall_pos _ ω fun _ ht₀ ↦ by
    rw [homogeneousQubitPropagator_φ_apply, sub_zero]
    exact isStrictlyPositiveSuperOp_qubitDepolarizingOp ht₀

/-- Backward strict-positivity threshold $\tau^-(\omega) = 0$ for `homogeneousQubitPropagator`. -/
theorem homogeneousQubitPropagator_tauMinus_eq_zero (ω : AddCircle (2 : ℝ)) :
    homogeneousQubitPropagator.tauMinus ω = 0 :=
  tauMinus_eq_zero_of_forall_neg _ ω fun _ hs₀ ↦ by
    rw [homogeneousQubitPropagator_φ_apply, zero_sub]
    exact isStrictlyPositiveSuperOp_qubitDepolarizingOp (neg_pos.mpr hs₀)

/-- `homogeneousQubitPropagator` satisfies `SatisfiesAssumption2` everywhere on
`circleEnvironment`. -/
theorem homogeneousQubitPropagator_satisfiesAssumption2 :
    homogeneousQubitPropagator.SatisfiesAssumption2 :=
  Eventually.of_forall fun ω ↦ by
    rw [homogeneousQubitPropagator_tauPlus_eq_zero,
      homogeneousQubitPropagator_tauMinus_eq_zero]
    exact ⟨EReal.zero_lt_top, EReal.bot_lt_zero⟩

/-- The discrete increment process `n ↦ φ n (n + 1)` of `homogeneousQubitPropagator` is
$\varphi$-mixing on `circleEnvironment`. -/
theorem homogeneousQubitPropagator_isPhiMixing :
    IsPhiMixing
      (fun n : ℕ ↦ fun ω ↦ homogeneousQubitPropagator.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) ω)
      circleEnvironment.ℙ := by
  have hsub : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := fun n ↦ by push_cast; ring
  simpa only [homogeneousQubitPropagator_φ_apply, hsub] using
    isPhiMixing_const (qubitDepolarizingOp 1) circleEnvironment.ℙ

/-- The discrete increment process `n ↦ φ n (n + 1)` of `homogeneousQubitPropagator` is
$\psi$-mixing on `circleEnvironment`. -/
theorem homogeneousQubitPropagator_isPsiMixing :
    IsPsiMixing
      (fun n : ℕ ↦ fun ω ↦ homogeneousQubitPropagator.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) ω)
      circleEnvironment.ℙ := by
  have hsub : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := fun n ↦ by push_cast; ring
  simpa only [homogeneousQubitPropagator_φ_apply, hsub] using
    isPsiMixing_const (qubitDepolarizingOp 1) circleEnvironment.ℙ

/-- The discrete increment process `n ↦ φ n (n + 1)` of `homogeneousQubitPropagator` is
$\rho$-mixing on `circleEnvironment`. -/
theorem homogeneousQubitPropagator_isRhoMixing :
    IsRhoMixing
      (fun n : ℕ ↦ fun ω ↦ homogeneousQubitPropagator.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) ω)
      circleEnvironment.ℙ := by
  have hsub : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := fun n ↦ by push_cast; ring
  simpa only [homogeneousQubitPropagator_φ_apply, hsub] using
    isRhoMixing_const (qubitDepolarizingOp 1) circleEnvironment.ℙ

/-- Joint independence of the $\mathbb{N}$-indexed unit-step increments
`n ↦ φ n (n + 1)` of `homogeneousQubitPropagator` on `circleEnvironment`. -/
theorem homogeneousQubitPropagator_iIndepFun_nat :
    ProbabilityTheory.iIndepFun
      (fun n : ℕ ↦ fun ω ↦ homogeneousQubitPropagator.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) ω)
      circleEnvironment.ℙ :=
  iIndepFun_const_family (fun n : ℕ ↦ qubitDepolarizingOp (((n + 1 : ℕ) : ℝ) - (n : ℝ)))
    circleEnvironment.ℙ

/-- Joint independence of the $\mathbb{Z}$-indexed unit-step increments
`m ↦ φ (m - 1) m` of `homogeneousQubitPropagator` on `circleEnvironment`. -/
theorem homogeneousQubitPropagator_iIndepFun_int :
    ProbabilityTheory.iIndepFun
      (fun m : ℤ ↦ fun ω ↦ homogeneousQubitPropagator.φ ((m : ℝ) - 1) (m : ℝ) ω)
      circleEnvironment.ℙ :=
  iIndepFun_const_family (fun m : ℤ ↦ qubitDepolarizingOp ((m : ℝ) - ((m : ℝ) - 1)))
    circleEnvironment.ℙ

/-- Joint satisfaction of nontriviality, ergodicity, non-unitality, `SatisfiesAssumption1`,
`SatisfiesAssumption2`, $\varphi$-, $\psi$-, and $\rho$-mixing, and $\mathbb{N}$- and
$\mathbb{Z}$-indexed independent increments for `(circleEnvironment, homogeneousQubitPropagator)`
at qubit dimension $D = 2$. -/
theorem homogeneousQubitPropagator_joint_properties :
    Nontrivial (AddCircle (2 : ℝ)) ∧
    circleEnvironment.IsErgodic ∧
    homogeneousQubitPropagator.SatisfiesAssumption1 ∧
    homogeneousQubitPropagator.SatisfiesAssumption2 ∧
    (∀ ω : AddCircle (2 : ℝ), homogeneousQubitPropagator.φ 0 1 ω 1 ≠ 1) ∧
    IsPhiMixing
      (fun n : ℕ ↦ fun ω ↦ homogeneousQubitPropagator.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) ω)
      circleEnvironment.ℙ ∧
    IsPsiMixing
      (fun n : ℕ ↦ fun ω ↦ homogeneousQubitPropagator.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) ω)
      circleEnvironment.ℙ ∧
    IsRhoMixing
      (fun n : ℕ ↦ fun ω ↦ homogeneousQubitPropagator.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) ω)
      circleEnvironment.ℙ ∧
    ProbabilityTheory.iIndepFun
      (fun n : ℕ ↦ fun ω ↦ homogeneousQubitPropagator.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) ω)
      circleEnvironment.ℙ ∧
    ProbabilityTheory.iIndepFun
      (fun m : ℤ ↦ fun ω ↦ homogeneousQubitPropagator.φ ((m : ℝ) - 1) (m : ℝ) ω)
      circleEnvironment.ℙ :=
  ⟨circleEnvironment_nontrivial,
   circleEnvironment_isErgodic,
   homogeneousQubitPropagator_satisfiesAssumption1,
   homogeneousQubitPropagator_satisfiesAssumption2,
   homogeneousQubitPropagator_one_ne_one zero_ne_one,
   homogeneousQubitPropagator_isPhiMixing,
   homogeneousQubitPropagator_isPsiMixing,
   homogeneousQubitPropagator_isRhoMixing,
   homogeneousQubitPropagator_iIndepFun_nat,
   homogeneousQubitPropagator_iIndepFun_int⟩

end HomogeneousModel

end Papers.arxiv_2509_08924
