module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Renfeng Peng, Bin Gao, Xin
   Wang, "Riemannian Optimization for Holevo Capacity", arXiv:2501.11576 (v1),
   https://arxiv.org/abs/2501.11576. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11576.HolevoGradients
public import Papers.arxiv_2501_11576.DepolarizingAndCQ

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Riemannian Gradient Descent with Armijo Line Search and Iteration Complexity

Formalization of the Riemannian gradient descent (RGD) algorithm (Algorithm `alg: RGD`),
depolarizing channel regularization, Armijo backtracking stepsize existence, monotone cost
decrease, capacity lower-bound guarantees, and $\mathcal{O}(1/\epsilon^2)$ iteration complexity
from Section III of `arXiv:2501.11576v1`:

1. **First-order criticality (`IsCriticalPoint`)**:
   vanishing of the Riemannian gradient $\mathrm{grad}\,f_{\Phi}(m) = 0$ on
   $\mathcal{M}_N = \Delta_+^{N-1} \times (\mathrm{S}^{d_A-1})^N$, equivalent to
   $\|\mathrm{grad}\,f_{\Phi}(m)\|_m^2 = 0$ (`isCriticalPoint_iff_holevoNormSq_eq_zero`) and
   vanishing of both the simplex and sphere gradient components
   (`isCriticalPoint_iff_components`).
2. **Depolarizing channel regularization (`regChannel`)**:
   regularized channel $\Phi_\delta = \mathcal{D}_\delta^{(d_B)} \circ \Phi = (1 - \delta)\Phi +
   \delta \mathcal{D}$ for $\delta \in [0, 1]$, ensuring strict positive definiteness of all
   output density matrices for $\delta \in (0, 1]$ (`regChannel_posDef`), recovering $\Phi$ at
   $\delta = 0$ (`regChannel_zero`), and bounding $\chi(\Phi_\delta)$ by King's depolarizing
   capacity formula (`holevoChi_regChannel_le_depolarizing`).
3. **Armijo backtracking line search & RGD iteration (`SatisfiesArmijo`, `rgdStep`, `rgdIter`)**:
   existence of a strictly positive Armijo stepsize $s > 0$ at any non-critical point where pure
   output states are positive definite (`exists_armijo_stepsize`), automatic applicability at
   every non-critical point of any regularized channel $\Phi_\delta$ with $\delta \in (0, 1]$
   (`exists_armijo_stepsize_regChannel`), monotone non-increase of $f_{\Phi}(m^{(t)})$ along RGD
   iterates (`holevoCost_rgdIter_antitone`), and lower-bound guarantees
   $0 \le -f_{\Phi}(m^{(t)}) \le \chi(\Phi) \le C(\Phi)$
   (`neg_holevoCost_rgdIter_le_holevoChi`, `neg_holevoCost_rgdIter_le_classicalCapacity`).
4. **$\mathcal{O}(1/\epsilon^2)$ iteration complexity (`rgd_iteration_complexity_bound`)**:
   telescoping descent bound $\alpha \sum_{t=0}^{T-1} \|\mathrm{grad}\,f_{\Phi}(m^{(t)})\|_m^2
   \le f_{\Phi}(m^{(0)}) + \chi(\Phi)$ (`rgd_sum_holevoNormSq_le`), upper bound
   $T < (f_{\Phi}(m^{(0)}) + \chi(\Phi)) / (\alpha \epsilon^2)$ while squared gradient norms
   exceed $\epsilon^2$ (`rgd_iteration_complexity_bound`), and attainment of an
   $\epsilon$-stationary point within $\lfloor (f_{\Phi}(m^{(0)}) + \chi(\Phi)) /
   (\alpha \epsilon^2) \rfloor + 1$ iterations (`rgd_exists_eps_stationary_within_steps`).

## Main declarations

- `IsCriticalPoint`, `isCriticalPoint_def`, `isCriticalPoint_iff`,
  `isCriticalPoint_iff_holevoNormSq_eq_zero`,
  `holevoNormSq_holevoCostRGrad_pos_of_not_isCriticalPoint`, `isCriticalPoint_iff_components`.
- `regChannel`, `regChannel_apply`, `regChannel_apply_density`, `regChannel_posDef`,
  `regChannel_zero`, `regChannel_one_apply_density`, `holevoChi_regChannel_le_depolarizing`.
- `SatisfiesArmijo`, `exists_armijo_stepsize`, `exists_armijo_stepsize_regChannel`, `rgdStep`,
  `rgdStep_def`, `rgdStep_eq_self_of_isCriticalPoint`, `rgdIter`, `rgdIter_zero`,
  `rgdIter_succ`, `holevoCost_rgdStep_le`, `holevoCost_rgdIter_antitone`,
  `neg_holevoCost_rgdIter_monotone`, `neg_holevoCost_rgdIter_nonneg`,
  `neg_holevoCost_rgdIter_le_holevoChi`, `neg_holevoCost_rgdIter_le_classicalCapacity`.
- `retraction_descent_of_armijo`, `rgd_sum_holevoNormSq_le`,
  `rgd_iteration_complexity_bound_le`, `rgd_iteration_complexity_bound`,
  `rgd_exists_eps_stationary_within_steps`.

## Source correspondence

- `arxiv_v1.tex` (`arXiv:2501.11576v1`), Section III,
  lines 245–263:
  - First-order criticality $\mathrm{grad}\,f_{\mathcal{N}}(m^*) = 0$ (line 246):
    `IsCriticalPoint`, `isCriticalPoint_iff_holevoNormSq_eq_zero`.
  - Algorithm `alg: RGD` with Armijo backtracking line search (lines 245–260):
    `SatisfiesArmijo`, `exists_armijo_stepsize`, `rgdStep`, `rgdIter`,
    `holevoCost_rgdIter_antitone`, `neg_holevoCost_rgdIter_le_holevoChi`,
    `neg_holevoCost_rgdIter_le_classicalCapacity`.
  - Depolarizing regularization $\mathcal{N}' = (1 - \delta)\mathcal{N} + \delta\mathcal{D}$ for
    $\delta \in (0, 1)$ (line 262): `regChannel`, `regChannel_posDef`,
    `exists_armijo_stepsize_regChannel`.
  - $\mathcal{O}(1/\epsilon^2)$ stationarity complexity bound (Boumal et al., line 246):
    `rgd_sum_holevoNormSq_le`, `rgd_iteration_complexity_bound`,
    `rgd_exists_eps_stationary_within_steps`.

-/

@[expose] public section

namespace Papers.arxiv_2501_11576

noncomputable section

open Filter Matrix QuantumInformation Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. First-order criticality on the Holevo product manifold -/

section FirstOrderCriticality

/-- First-order criticality predicate on `HolevoManifold n N`: a point `m` is a critical point
of the Holevo cost function $f_{\Phi}$ when its Riemannian gradient $\mathrm{grad}\,f_{\Phi}(m)$
vanishes. -/
def IsCriticalPoint {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) : Prop :=
  holevoCostRGrad Φ m = 0

/-- Definitional unfolding of `IsCriticalPoint`. -/
theorem isCriticalPoint_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    IsCriticalPoint Φ m ↔ holevoCostRGrad Φ m = 0 := Iff.rfl

/-- Simplification of `IsCriticalPoint Φ m` to `holevoCostRGrad Φ m = 0`. -/
@[simp] theorem isCriticalPoint_iff {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    IsCriticalPoint Φ m ↔ holevoCostRGrad Φ m = 0 := Iff.rfl

/-- A point `m` is a critical point of `holevoCost Φ` iff the squared Riemannian norm
`holevoNormSq (holevoCostRGrad Φ m)` vanishes. -/
theorem isCriticalPoint_iff_holevoNormSq_eq_zero {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    IsCriticalPoint Φ m ↔ holevoNormSq (holevoCostRGrad Φ m) = 0 :=
  (holevoNormSq_eq_zero_iff (holevoCostRGrad Φ m)).symm

/-- At any non-critical point `m`, the squared Riemannian norm of `holevoCostRGrad Φ m` is
strictly positive. -/
theorem holevoNormSq_holevoCostRGrad_pos_of_not_isCriticalPoint {n k : Type*} [Fintype n]
    [Fintype k] [DecidableEq k] {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    (hcrit : ¬ IsCriticalPoint Φ m) :
    0 < holevoNormSq (holevoCostRGrad Φ m) :=
  lt_of_le_of_ne (holevoNormSq_nonneg _)
    (Ne.symm (mt (isCriticalPoint_iff_holevoNormSq_eq_zero Φ m).mpr hcrit))

/-- Componentwise characterization of first-order criticality on the product manifold
$\Delta_+^{N-1} \times (\mathrm{S}^{d_A-1})^N$. -/
theorem isCriticalPoint_iff_components {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    IsCriticalPoint Φ m ↔
      (holevoCostRGrad Φ m).1 = 0 ∧ ∀ i, (holevoCostRGrad Φ m).2 i = 0 :=
  ⟨fun h ↦ ⟨congrArg Prod.fst h, fun i ↦ congrFun (congrArg Prod.snd h) i⟩,
   fun ⟨h1, h2⟩ ↦ HolevoTangent.ext h1 h2⟩

end FirstOrderCriticality

/-! ### 2. Depolarizing channel regularization (`regChannel`) -/

section DepolarizingRegularization

/-- Depolarizing channel regularization
$\Phi_\delta = \mathcal{D}_\delta^{(d_B)} \circ \Phi = (1 - \delta)\Phi + \delta \mathcal{D}$
used to ensure strict positivity of output states and smoothness of $f_{\Phi_\delta}$ during
Riemannian gradient descent. -/
def regChannel {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Nonempty k]
    (Φ : QuantumChannel n k) (delta : ℝ) (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1) :
    QuantumChannel n k :=
  (depolarizingChannel k delta hdelta0 hdelta1).comp Φ

/-- Pointwise evaluation of `regChannel`. -/
@[simp, grind =] theorem regChannel_apply {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty k] (Φ : QuantumChannel n k) (delta : ℝ) (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    (X : CStarMatrix n n ℂ) :
    regChannel Φ delta hdelta0 hdelta1 X =
      depolarizingChannel k delta hdelta0 hdelta1 (Φ X) := rfl

/-- Action of `regChannel` on a density matrix $\rho$:
$\Phi_\delta(\rho) = (1 - \delta)\Phi(\rho) + (\delta / d_B) \mathbb{I}_{d_B}$. -/
theorem regChannel_apply_density {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty k] (Φ : QuantumChannel n k) (delta : ℝ) (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    regChannel Φ delta hdelta0 hdelta1 ρ =
      ((1 - delta : ℝ) : ℂ) • Φ ρ +
        ((delta / (Fintype.card k : ℝ) : ℝ) : ℂ) • (1 : CStarMatrix k k ℂ) :=
  depolarizingChannel_apply_density k delta hdelta0 hdelta1 (Φ.map_isDensityMatrix hρ)

/-- For $\delta \in (0, 1]$, `regChannel Φ delta` maps every density matrix $\rho$ to a
strictly positive definite output matrix. -/
theorem regChannel_posDef {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Nonempty k]
    (Φ : QuantumChannel n k) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    (CStarMatrix.ofMatrix.symm (regChannel Φ delta hdelta0.le hdelta1 ρ)).PosDef :=
  depolarizingChannel_posDef k hdelta0 hdelta1 (Φ.map_isDensityMatrix hρ)

/-- At $\delta = 0$, depolarizing regularization reduces to the original channel $\Phi$. -/
@[simp] theorem regChannel_zero {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty k] (Φ : QuantumChannel n k) (hdelta0 : 0 ≤ (0 : ℝ)) (hdelta1 : (0 : ℝ) ≤ 1) :
    regChannel Φ 0 hdelta0 hdelta1 = Φ := by
  ext X
  simp [regChannel_apply, depolarizingChannel_apply]

/-- At $\delta = 1$, depolarizing regularization maps every input density matrix $\rho$ to the
maximally mixed output state $\mathbb{I}_{d_B} / d_B$. -/
theorem regChannel_one_apply_density {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty k] (Φ : QuantumChannel n k) (hdelta0 : 0 ≤ (1 : ℝ)) (hdelta1 : (1 : ℝ) ≤ 1)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    regChannel Φ 1 hdelta0 hdelta1 ρ =
      (Fintype.card k : ℝ)⁻¹ • (1 : CStarMatrix k k ℂ) := by
  rw [regChannel_apply_density Φ 1 hdelta0 hdelta1 hρ]
  ext i j
  simp [CStarMatrix.add_apply, CStarMatrix.smul_apply, Complex.real_smul, one_div]

/-- The Holevo capacity of the regularized channel $\Phi_\delta = \mathcal{D}_\delta^{(d_B)}
\circ \Phi$ is bounded above by King's depolarizing channel capacity
`depolarizingCapFormula (Fintype.card k) delta`. -/
theorem holevoChi_regChannel_le_depolarizing {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] [Nonempty k] (Φ : QuantumChannel n k) (delta : ℝ)
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1) :
    holevoChi (regChannel Φ delta hdelta0 hdelta1) ≤
      depolarizingCapFormula (Fintype.card k) delta := by
  rw [← holevoChi_depolarizingChannel k delta hdelta0 hdelta1, holevoChi_def]
  rcases isEmpty_or_nonempty n with hn | hne
  · have hemp : { x : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → CStarMatrix n n ℂ),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, CStarMatrix.IsDensityMatrix (ρ i)) ∧
        x = holevoChiEnsemble (regChannel Φ delta hdelta0 hdelta1) p ρ } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro m p ρ _ hp1 hρ _
      rcases m with _ | m
      · simp at hp1
      · exact isEmptyElim (CStarMatrix.IsDensityMatrix.nonempty (hρ 0)).some
    rw [hemp, Real.sSup_empty]
    exact holevoChi_nonneg _
  · classical
    obtain ⟨x₀⟩ := hne
    refine csSup_le ?_ ?_
    · exact ⟨_, 1, fun _ ↦ 1, fun _ ↦ (PureStateSphere.basis n x₀).toDensityMatrix,
        fun _ ↦ zero_le_one, by simp,
        fun _ ↦ (PureStateSphere.basis n x₀).isDensityMatrix_toDensityMatrix, rfl⟩
    · rintro _ ⟨m, p, ρ, hp0, hp1, hρ, rfl⟩
      exact holevoChiEnsemble_le_holevoChi (depolarizingChannel k delta hdelta0 hdelta1)
        hp0 hp1 (fun i ↦ Φ.map_isDensityMatrix (hρ i))

end DepolarizingRegularization

/-! ### 3. Armijo backtracking line search and RGD iteration (`alg: RGD`) -/

section ArmijoAndRGDIteration

/-- Armijo sufficient-decrease condition at `m : HolevoManifold n N` with sufficient-decrease
parameter `c1 : ℝ` and stepsize `s : ℝ` along the negative Riemannian gradient direction
$-\mathrm{grad}\,f_{\Phi}(m)$:
$$f_{\Phi}(\mathrm{R}_m(-s\,\mathrm{grad}\,f_{\Phi}(m))) \le
f_{\Phi}(m) - c_1 s \|\mathrm{grad}\,f_{\Phi}(m)\|_m^2.$$ -/
def SatisfiesArmijo {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) (c1 s : ℝ) : Prop :=
  holevoCost Φ (holevoRetract m ((-s) • holevoCostRGrad Φ m)) ≤
    holevoCost Φ m - c1 * s * holevoNormSq (holevoCostRGrad Φ m)

/-- **Existence of an Armijo stepsize**: at any non-critical point `m` where each pure output
state $\Phi(|\psi_i\rangle\langle\psi_i|)$ is strictly positive definite, for every
$c_1 \in (0, 1)$ there exists a strictly positive stepsize $s > 0$ satisfying the Armijo
sufficient-decrease condition. -/
theorem exists_armijo_stepsize {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    (hpos : ∀ i, (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)).PosDef)
    (hcrit : ¬ IsCriticalPoint Φ m)
    {c1 : ℝ} (hc1_0 : 0 < c1) (hc1_1 : c1 < 1) :
    ∃ s > 0, SatisfiesArmijo Φ m c1 s := by
  let g : HolevoTangent m := holevoCostRGrad Φ m
  let φ : ℝ → ℝ := fun t ↦ holevoCost Φ (holevoRetract m (t • (-g)))
  have hφ0 : φ 0 = holevoCost Φ m := by
    simp [φ]
  have hφ_neg (t : ℝ) : φ t = holevoCost Φ (holevoRetract m ((-t) • g)) := by
    simp [φ, smul_neg, neg_smul]
  have hinner : holevoInner (-g) g = -holevoNormSq g := by
    rw [holevoInner_comm, holevoInner_neg_right]
    rfl
  have hderiv : HasDerivAt φ (-holevoNormSq g) 0 := by
    have hd := hasDerivAt_holevoCost_retract Φ m hpos (-g)
    change HasDerivAt φ (holevoInner (-g) g) 0 at hd
    rwa [hinner] at hd
  have hη : 0 < holevoNormSq g :=
    holevoNormSq_holevoCostRGrad_pos_of_not_isCriticalPoint Φ m hcrit
  have hlt : -holevoNormSq g < -c1 * holevoNormSq g := by
    nlinarith
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[≠] 0) (𝓝 (-holevoNormSq g)) := by
    simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero).mp hderiv
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ * (φ t - φ 0) < -c1 * holevoNormSq g :=
    hslope.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hc1_pos1 : 0 < c1 + 1 := by linarith
  let s : ℝ := (c1 / (c1 + 1)) * δ
  have hs0 : 0 < s := mul_pos (div_pos hc1_0 hc1_pos1) hδ
  have hs_lt : s < δ :=
    mul_lt_of_lt_one_left hδ ((div_lt_one hc1_pos1).mpr (by linarith))
  refine ⟨s, hs0, ?_⟩
  have hs_ne : s ≠ 0 := hs0.ne'
  have hs_mem : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact hs_lt
  have h_ineq : s⁻¹ * (φ s - φ 0) < -c1 * holevoNormSq g :=
    hball hs_mem hs_ne
  have hmul : φ s - φ 0 ≤ s * (-c1 * holevoNormSq g) := by
    calc φ s - φ 0
        = s * (s⁻¹ * (φ s - φ 0)) := by
          rw [mul_inv_cancel_left₀ hs_ne]
      _ ≤ s * (-c1 * holevoNormSq g) :=
          mul_le_mul_of_nonneg_left h_ineq.le hs0.le
  rw [hφ_neg s, hφ0] at hmul
  unfold SatisfiesArmijo
  dsimp only [g] at hmul
  linarith

/-- For any regularization parameter $\delta \in (0, 1]$, every point `m : HolevoManifold n N`
automatically satisfies strict positive definiteness for `regChannel Φ delta`, so every
non-critical point of `regChannel Φ delta` admits a strictly positive Armijo stepsize. -/
theorem exists_armijo_stepsize_regChannel {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty k] {N : ℕ} (Φ : QuantumChannel n k) {delta : ℝ} (hdelta0 : 0 < delta)
    (hdelta1 : delta ≤ 1) (m : HolevoManifold n N)
    (hcrit : ¬ IsCriticalPoint (regChannel Φ delta hdelta0.le hdelta1) m)
    {c1 : ℝ} (hc1_0 : 0 < c1) (hc1_1 : c1 < 1) :
    ∃ s > 0, SatisfiesArmijo (regChannel Φ delta hdelta0.le hdelta1) m c1 s :=
  exists_armijo_stepsize (regChannel Φ delta hdelta0.le hdelta1) m
    (fun i ↦ regChannel_posDef Φ hdelta0 hdelta1 (m.2 i).isDensityMatrix_toDensityMatrix)
    hcrit hc1_0 hc1_1

/-- One step of Riemannian gradient descent (Algorithm `alg: RGD`, line 256) with stepsize `s`:
$m^{(t+1)} = \mathrm{R}_{m^{(t)}}(-s\,\mathrm{grad}\,f_{\Phi}(m^{(t)}))$. -/
def rgdStep {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) (s : ℝ) : HolevoManifold n N :=
  holevoRetract m ((-s) • holevoCostRGrad Φ m)

/-- Definitional unfolding of `rgdStep`. -/
theorem rgdStep_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) (s : ℝ) :
    rgdStep Φ m s = holevoRetract m ((-s) • holevoCostRGrad Φ m) := rfl

/-- At a critical point `m`, a Riemannian gradient descent step with any stepsize `s` leaves `m`
unchanged. -/
theorem rgdStep_eq_self_of_isCriticalPoint {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) {m : HolevoManifold n N}
    (hcrit : IsCriticalPoint Φ m) (s : ℝ) :
    rgdStep Φ m s = m := by
  simp [rgdStep_def, (isCriticalPoint_iff Φ m).mp hcrit]

/-- Riemannian gradient descent iterate sequence $m^{(t)}$ starting from $m^{(0)} = m_0$ with
stepsize schedule `steps : ℕ → ℝ` (Algorithm `alg: RGD`):
$m^{(t+1)} = \mathrm{R}_{m^{(t)}}(-s^{(t)}\,\mathrm{grad}\,f_{\Phi}(m^{(t)}))$. -/
def rgdIter {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) :
    ℕ → HolevoManifold n N
  | 0 => m₀
  | t + 1 => rgdStep Φ (rgdIter Φ steps m₀ t) (steps t)

/-- Base case of `rgdIter` at `t = 0`. -/
@[simp, grind =] theorem rgdIter_zero {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) :
    rgdIter Φ steps m₀ 0 = m₀ := rfl

/-- Recursive step of `rgdIter` at `t + 1`. -/
@[simp, grind =] theorem rgdIter_succ {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) (t : ℕ) :
    rgdIter Φ steps m₀ (t + 1) = rgdStep Φ (rgdIter Φ steps m₀ t) (steps t) := rfl

/-- A single RGD step with an Armijo stepsize `s ≥ 0` and parameter `c1 ≥ 0` does not increase
the Holevo cost $f_{\Phi}$. -/
theorem holevoCost_rgdStep_le {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) {m : HolevoManifold n N} {c1 s : ℝ}
    (harm : SatisfiesArmijo Φ m c1 s) (hc1 : 0 ≤ c1) (hs : 0 ≤ s) :
    holevoCost Φ (rgdStep Φ m s) ≤ holevoCost Φ m := by
  have hnonneg : 0 ≤ c1 * s * holevoNormSq (holevoCostRGrad Φ m) :=
    mul_nonneg (mul_nonneg hc1 hs) (holevoNormSq_nonneg _)
  have hstep :
      holevoCost Φ (rgdStep Φ m s) ≤
        holevoCost Φ m - c1 * s * holevoNormSq (holevoCostRGrad Φ m) := harm
  linarith

/-- Under nonnegative Armijo stepsizes, the Holevo cost sequence
$t \mapsto f_{\Phi}(m^{(t)})$ along RGD iterates is monotonically non-increasing. -/
theorem holevoCost_rgdIter_antitone {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) {steps : ℕ → ℝ} {m₀ : HolevoManifold n N} {c1 : ℝ}
    (hc1 : 0 ≤ c1) (hsteps : ∀ t, 0 ≤ steps t)
    (harm : ∀ t, SatisfiesArmijo Φ (rgdIter Φ steps m₀ t) c1 (steps t)) :
    Antitone (fun t : ℕ ↦ holevoCost Φ (rgdIter Φ steps m₀ t)) := by
  refine antitone_nat_of_succ_le (α := ℝ) fun t ↦ ?_
  rw [rgdIter_succ]
  exact holevoCost_rgdStep_le Φ (harm t) hc1 (hsteps t)

/-- Under nonnegative Armijo stepsizes, the achieved Holevo information
$t \mapsto -f_{\Phi}(m^{(t)})$ along RGD iterates is monotonically non-decreasing. -/
theorem neg_holevoCost_rgdIter_monotone {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) {steps : ℕ → ℝ} {m₀ : HolevoManifold n N} {c1 : ℝ}
    (hc1 : 0 ≤ c1) (hsteps : ∀ t, 0 ≤ steps t)
    (harm : ∀ t, SatisfiesArmijo Φ (rgdIter Φ steps m₀ t) c1 (steps t)) :
    Monotone (fun t : ℕ ↦ -holevoCost Φ (rgdIter Φ steps m₀ t)) :=
  (holevoCost_rgdIter_antitone Φ hc1 hsteps harm).neg

/-- Every RGD iterate $m^{(t)}$ produces a nonnegative Holevo information value
$0 \le -f_{\Phi}(m^{(t)})$. -/
theorem neg_holevoCost_rgdIter_nonneg {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) (t : ℕ) :
    0 ≤ -holevoCost Φ (rgdIter Φ steps m₀ t) :=
  neg_holevoCost_nonneg Φ (rgdIter Φ steps m₀ t)

/-- Every RGD iterate $m^{(t)}$ provides a valid lower bound $-f_{\Phi}(m^{(t)}) \le \chi(\Phi)$
on the Holevo capacity of $\Phi$ (Section III, line 246). -/
theorem neg_holevoCost_rgdIter_le_holevoChi {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) (t : ℕ) :
    -holevoCost Φ (rgdIter Φ steps m₀ t) ≤ holevoChi Φ :=
  neg_holevoCost_le_holevoChi Φ (rgdIter Φ steps m₀ t)

/-- Every RGD iterate $m^{(t)}$ provides a valid lower bound $-f_{\Phi}(m^{(t)}) \le C(\Phi)$
on the regularized classical capacity of $\Phi$. -/
theorem neg_holevoCost_rgdIter_le_classicalCapacity {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] [Nonempty n] {N : ℕ} (Φ : QuantumChannel n k)
    (steps : ℕ → ℝ) (m₀ : HolevoManifold n N) (t : ℕ) :
    -holevoCost Φ (rgdIter Φ steps m₀ t) ≤ classicalCapacity Φ :=
  (neg_holevoCost_rgdIter_le_holevoChi Φ steps m₀ t).trans (holevoChi_le_classicalCapacity Φ)

end ArmijoAndRGDIteration

/-! ### 4. $\mathcal{O}(1/\epsilon^2)$ iteration complexity bound (Boumal et al., line 246) -/

section IterationComplexity

/-- Armijo stepsizes bounded below by $s_{\min}$ yield the uniform retraction-descent inequality
with parameter $\alpha = c_1 s_{\min}$. -/
theorem retraction_descent_of_armijo {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N)
    {T : ℕ} {c1 s_min : ℝ} (hc1 : 0 ≤ c1)
    (hs_min : ∀ t < T, s_min ≤ steps t)
    (harm : ∀ t < T, SatisfiesArmijo Φ (rgdIter Φ steps m₀ t) c1 (steps t)) :
    ∀ t < T,
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          (c1 * s_min) * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
  intro t ht
  have h1 :
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          c1 * steps t * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) :=
    harm t ht
  have h2 :
      (c1 * s_min) * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) ≤
        c1 * steps t * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
    rw [mul_assoc c1 s_min, mul_assoc c1 (steps t)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hs_min t ht)
        (holevoNormSq_nonneg (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)))) hc1
  linarith

/-- **Telescoping gradient-norm bound**: under the retraction-descent inequality with parameter
$\alpha \in \mathbb{R}$, the cumulative squared Riemannian gradient norm over $T$ iterations
satisfies
$$\alpha \sum_{t=0}^{T-1} \|\mathrm{grad}\,f_{\Phi}(m^{(t)})\|_m^2 \le
f_{\Phi}(m^{(0)}) + \chi(\Phi).$$ -/
theorem rgd_sum_holevoNormSq_le {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N)
    {T : ℕ} {alpha : ℝ}
    (hdesc : ∀ t < T,
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t))) :
    alpha * ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) ≤
      holevoCost Φ m₀ + holevoChi Φ := by
  have hterm :
      ∀ t ∈ Finset.range T,
        alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) ≤
          holevoCost Φ (rgdIter Φ steps m₀ t) -
            holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) := by
    intro t ht
    have hlt := hdesc t (Finset.mem_range.mp ht)
    linarith
  have hsum :
      alpha * ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) ≤
        ∑ t ∈ Finset.range T,
          (holevoCost Φ (rgdIter Φ steps m₀ t) -
            holevoCost Φ (rgdIter Φ steps m₀ (t + 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have htele :
      ∑ t ∈ Finset.range T,
        (holevoCost Φ (rgdIter Φ steps m₀ t) -
          holevoCost Φ (rgdIter Φ steps m₀ (t + 1))) =
        holevoCost Φ m₀ - holevoCost Φ (rgdIter Φ steps m₀ T) := by
    simpa [rgdIter_zero] using
      (Finset.sum_range_sub' (fun t : ℕ ↦ holevoCost Φ (rgdIter Φ steps m₀ t)) T)
  have hchi : -holevoCost Φ (rgdIter Φ steps m₀ T) ≤ holevoChi Φ :=
    neg_holevoCost_rgdIter_le_holevoChi Φ steps m₀ T
  linarith

/-- Non-strict iteration count bound $T \le (f_{\Phi}(m^{(0)}) + \chi(\Phi)) /
(\alpha \epsilon^2)$ valid for every $T \in \mathbb{N}$ (including $T = 0$). -/
theorem rgd_iteration_complexity_bound_le {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N)
    {T : ℕ} {alpha eps : ℝ} (halpha : 0 < alpha) (heps0 : 0 < eps)
    (hdesc : ∀ t < T,
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)))
    (heps : ∀ t ∈ Finset.range T,
      eps ^ 2 < holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t))) :
    (T : ℝ) ≤ (holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2) := by
  have hdenom : 0 < alpha * eps ^ 2 := mul_pos halpha (sq_pos_of_pos heps0)
  have hsum_ge :
      (T : ℝ) * eps ^ 2 ≤
        ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
    have hconst : ∑ _ ∈ (Finset.range T : Finset ℕ), eps ^ 2 = (T : ℝ) * eps ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [← hconst]
    exact Finset.sum_le_sum fun t ht ↦ (heps t ht).le
  have hmul :
      (T : ℝ) * (alpha * eps ^ 2) ≤
        alpha *
          ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
    calc (T : ℝ) * (alpha * eps ^ 2)
        = alpha * ((T : ℝ) * eps ^ 2) := by ring
      _ ≤ alpha * ∑ t ∈ Finset.range T,
            holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) :=
          mul_le_mul_of_nonneg_left hsum_ge halpha.le
  have htot := rgd_sum_holevoNormSq_le Φ steps m₀ hdesc
  rw [le_div_iff₀ hdenom]
  linarith

/-- **Strict $\mathcal{O}(1/\epsilon^2)$ iteration complexity bound (Boumal et al., line 246)**:
if $T > 0$ iterations satisfy the retraction-descent inequality with $\alpha > 0$ and every
iterate $t < T$ has $\|\mathrm{grad}\,f_{\Phi}(m^{(t)})\|_m^2 > \epsilon^2$ ($\epsilon > 0$),
then
$$T < \frac{f_{\Phi}(m^{(0)}) + \chi(\Phi)}{\alpha \epsilon^2}.$$ -/
theorem rgd_iteration_complexity_bound {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N)
    {T : ℕ} (hT : 0 < T) {alpha eps : ℝ} (halpha : 0 < alpha) (heps0 : 0 < eps)
    (hdesc : ∀ t < T,
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)))
    (heps : ∀ t ∈ Finset.range T,
      eps ^ 2 < holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t))) :
    (T : ℝ) < (holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2) := by
  have hdenom : 0 < alpha * eps ^ 2 := mul_pos halpha (sq_pos_of_pos heps0)
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  have hsum_gt :
      (T : ℝ) * eps ^ 2 <
        ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
    have hconst : ∑ _ ∈ (Finset.range T : Finset ℕ), eps ^ 2 = (T : ℝ) * eps ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [← hconst]
    exact Finset.sum_lt_sum_of_nonempty hne heps
  have hmul :
      (T : ℝ) * (alpha * eps ^ 2) <
        alpha *
          ∑ t ∈ Finset.range T, holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) := by
    calc (T : ℝ) * (alpha * eps ^ 2)
        = alpha * ((T : ℝ) * eps ^ 2) := by ring
      _ < alpha * ∑ t ∈ Finset.range T,
            holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) :=
          mul_lt_mul_of_pos_left hsum_gt halpha
  have htot := rgd_sum_holevoNormSq_le Φ steps m₀ hdesc
  rw [lt_div_iff₀ hdenom]
  linarith

/-- **$\epsilon$-stationarity within $\mathcal{O}(1/\epsilon^2)$ iterations**: within
$T = \lfloor (f_{\Phi}(m^{(0)}) + \chi(\Phi)) / (\alpha \epsilon^2) \rfloor + 1$ steps of
Riemannian gradient descent with sufficient retraction decrease parameter $\alpha > 0$, some
iterate $m^{(t)}$ ($t < T$) satisfies $\|\mathrm{grad}\,f_{\Phi}(m^{(t)})\|_m^2 \le \epsilon^2$.
-/
theorem rgd_exists_eps_stationary_within_steps {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {N : ℕ} (Φ : QuantumChannel n k) (steps : ℕ → ℝ) (m₀ : HolevoManifold n N)
    {alpha eps : ℝ} (halpha : 0 < alpha) (heps0 : 0 < eps)
    (hdesc : ∀ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2)) + 1,
      holevoCost Φ (rgdIter Φ steps m₀ (t + 1)) ≤
        holevoCost Φ (rgdIter Φ steps m₀ t) -
          alpha * holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t))) :
    ∃ t < Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2)) + 1,
      holevoNormSq (holevoCostRGrad Φ (rgdIter Φ steps m₀ t)) ≤ eps ^ 2 := by
  set T : ℕ := Nat.floor ((holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2)) + 1
  by_contra h
  push Not at h
  have hbound := rgd_iteration_complexity_bound Φ steps m₀ (Nat.succ_pos _) halpha heps0 hdesc
    (fun t ht ↦ h t (Finset.mem_range.mp ht))
  have hlt : (holevoCost Φ m₀ + holevoChi Φ) / (alpha * eps ^ 2) < (T : ℝ) := by
    dsimp only [T]
    push_cast
    exact Nat.lt_floor_add_one _
  linarith

end IterationComplexity

end

end Papers.arxiv_2501_11576
