module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, Shu Liu, Xinzhe Zuo, Wuchen Li,
   "Accelerated Markov Chain Monte Carlo Algorithms on Discrete States", arXiv:2505.12599v3,
   https://arxiv.org/abs/2505.12599. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12599.WassersteinGradientFlow
public import Papers.arxiv_2505_12599.ChiSquaredSpectrum
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Accelerated Markov Chain Monte Carlo Damped Hamiltonian Dynamics and Jump Generators

This module formalizes under standard Lean axioms the general damped Hamiltonian framework for
accelerated Markov chain Monte Carlo (aMCMC) on finite state spaces, Hamiltonian energy
dissipation, total-mass conservation, stationary-point characterizations, the
momentum-parameterized forward master jump-rate matrix $\bar{Q}^r_\psi$, and the core potential
and Euclidean-gradient definitions for the `KL`, `log-Fisher`, and `con-Fisher` dynamics.

## Main declarations

* **Graph damped Hamiltonian dynamics, dissipation, mass conservation, and equilibria**:
  `kineticEnergy`, `kineticEnergy_eq_sum_sq`, `kineticEnergy_nonneg`, `graphHamiltonian`,
  `graphHamiltonian_eq_sum_sq`, `hasDerivAt_kineticEnergy_coord`,
  `hasDerivAt_kineticEnergy_psi_coord`, `hasDerivAt_graphHamiltonian_p_coord`,
  `hasDerivAt_graphHamiltonian_psi_coord`, `IsAMCMCSol`, `isAMCMCSol_iff_flux`,
  `isAMCMCSol_iff_hamiltonian_partials`, `isAMCMCSol_gauge_shift`,
  `hasDerivAt_kineticEnergy_along`, `hasDerivAt_graphHamiltonian`, `deriv_graphHamiltonian_nonpos`,
  `antitoneOn_graphHamiltonian`, `antitoneOn_graphHamiltonian_of_isAMCMCSol`,
  `IsAMCMCSol.hasDerivAt_sum`, `IsAMCMCSol.sum_eq_on_convex`, `amcmc_stationary_point`.
* **Momentum-parameterized jump-rate matrix $\bar{Q}^r_\psi$**:
  `posPart`, `negPart`, `posPart_nonneg`, `negPart_nonneg`, `posPart_sub_negPart`, `negPart_neg`,
  `amcmcJumpGenerator`, `amcmcJumpGenerator_of_ne`, `amcmcJumpGenerator_diag`,
  `isMarkovGenerator_amcmcJumpGenerator`, `vecMul_amcmcJumpGenerator_eq_vecMul_onsagerMatrix`,
  `IsAMCMCSol.hasDerivAt_vecMul_amcmcJumpGenerator`.
* **KL and relative Fisher information potentials and Euclidean gradients**:
  `gradKlDiv`, `gradNormalizedKlDiv`, `generalFisherInfo`, `logFisherInfo`,
  `logFisherInfo_eq_generalFisherInfo`, `gradLogFisherInfo`, `conFisherInfo`, `gradConFisherInfo`.

## Source correspondence

`main.tex` (`arXiv:2505.12599v3`):
* Introduction (Eq. (1), lines 100–143): general Fisher damped Hamiltonian ODE and summary
  comparison of `Chi-squared`, `KL`, `log-Fisher`, and `con-Fisher`.
* Section 3 (lines 356–442): block skew-symmetric Hamiltonian dynamics (Eq. (19), line 360),
  graphical Hamiltonian (Eq. (20), line 379), energy dissipation (Eq. (22), line 397), total mass
  conservation, coordinatewise aMCMC ODE system (Eq. (21), Eqs. (21a)–(21b), lines 386–391),
  stationary-point characterization, and momentum-parameterized forward master jump-rate matrix
  $\bar{Q}^r_\psi$ (Eqs. (23)–(24), lines 410–423).
* Sections 3.2–3.4 (lines 485–531):
  `KL`, `log-Fisher`, and `con-Fisher` potential functionals and partial-derivative operators.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2505_12599

/-! ### 1. General graph damped Hamiltonian dynamics, energy decay, and stationary points -/

section GraphDampedHamiltonian
variable {V : Type*} [Fintype V]

/-- Graphical kinetic energy $\frac{1}{2}\,\psi \cdot (\mathbb{K}(\omega, \Theta(p))\,\psi)$
associated with edge weights $\omega$ and state-dependent mobility $\Theta(p)$. -/
@[nolint defsWithUnderscore]
noncomputable def kineticEnergy (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (p ψ : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ψ ⬝ᵥ (onsagerMatrix ω (Θ p) *ᵥ ψ))

/-- Definitional expansion of `kineticEnergy`. -/
lemma kineticEnergy_def (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ) (p ψ : V → ℝ) :
    kineticEnergy ω Θ p ψ = (1 / 2 : ℝ) * (ψ ⬝ᵥ (onsagerMatrix ω (Θ p) *ᵥ ψ)) := by rfl

/-- Sum-of-squares expansion $\frac{1}{4}\sum_i \sum_{j \ne i} \omega_{ij} \Theta_{ij}(p)
(\psi_i - \psi_j)^2$ of `kineticEnergy` for symmetric $\omega$ and $\Theta(p)$. -/
theorem kineticEnergy_eq_sum_sq [DecidableEq V] {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ}
    {p : V → ℝ} (hω : ω.IsSymm) (hΘ : (Θ p).IsSymm) (ψ : V → ℝ) :
    kineticEnergy ω Θ p ψ =
      (1 / 4 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * (ψ i - ψ j) ^ 2 := by
  rw [kineticEnergy_def, dotProduct_mulVec_onsagerMatrix hω hΘ ψ]
  ring

/-- Nonnegativity of `kineticEnergy` whenever the Onsager response matrix is positive
semidefinite. -/
theorem kineticEnergy_nonneg {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ} {p : V → ℝ}
    (hpsd : (onsagerMatrix ω (Θ p)).PosSemidef) (ψ : V → ℝ) :
    0 ≤ kineticEnergy ω Θ p ψ :=
  mul_nonneg (by norm_num) (hpsd.dotProduct_mulVec_nonneg ψ)

/-- Graphical Hamiltonian $\mathcal{H}(p, \psi) = \frac{1}{2}\,\psi \cdot
(\mathbb{K}(\omega, \Theta(p))\,\psi) + \mathcal{U}(p)$. -/
@[nolint defsWithUnderscore]
noncomputable def graphHamiltonian (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (U : (V → ℝ) → ℝ) (p ψ : V → ℝ) : ℝ :=
  kineticEnergy ω Θ p ψ + U p

/-- Definitional expansion of `graphHamiltonian`. -/
lemma graphHamiltonian_def (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ) (U : (V → ℝ) → ℝ)
    (p ψ : V → ℝ) :
    graphHamiltonian ω Θ U p ψ = kineticEnergy ω Θ p ψ + U p := by rfl

/-- Sum-of-squares representation $\mathcal{H}(p, \psi) =
\frac{1}{4}\sum_i \sum_{j \ne i} \omega_{ij} \Theta_{ij}(p)(\psi_i - \psi_j)^2 + \mathcal{U}(p)$
for symmetric $\omega$ and $\Theta(p)$. -/
theorem graphHamiltonian_eq_sum_sq [DecidableEq V] {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ}
    (U : (V → ℝ) → ℝ) {p : V → ℝ} (hω : ω.IsSymm) (hΘ : (Θ p).IsSymm) (ψ : V → ℝ) :
    graphHamiltonian ω Θ U p ψ =
      (1 / 4 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * (ψ i - ψ j) ^ 2 + U p := by
  rw [graphHamiltonian_def, kineticEnergy_eq_sum_sq hω hΘ ψ]

/-- Coordinate partial derivative of `kineticEnergy` with respect to $p_i$: when $\omega$ and
$\Theta$ are symmetric, $\Theta_{ab}(p)$ is independent of $p_i$ for $a, b \ne i$, and
$\partial_{p_i}\Theta_{ij}(p) = \mathrm{d\Theta}(p)_{ij}$ for $j \ne i$,
$\partial_{p_i}\bigl(\frac{1}{2}\,\psi\,\mathbb{K}(p)\,\psi^\top\bigr) =
\frac{1}{2}\sum_{j \ne i} \omega_{ij}\,\mathrm{d\Theta}(p)_{ij}\,(\psi_i - \psi_j)^2$. -/
theorem hasDerivAt_kineticEnergy_coord [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {p ψ : V → ℝ} {i : V}
    (hω : ω.IsSymm) (hΘ : ∀ u, (Θ (Function.update p i u)).IsSymm)
    (hindep : ∀ u a b, a ≠ i → b ≠ i → Θ (Function.update p i u) a b = Θ p a b)
    (hdΘ : ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun u ↦ Θ (Function.update p i u) i j) (dΘ p i j) (p i)) :
    HasDerivAt (fun u ↦ kineticEnergy ω Θ (Function.update p i u) ψ)
      ((1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, ω i j * dΘ p i j * (ψ i - ψ j) ^ 2) (p i) := by
  have hfun : (fun u ↦ kineticEnergy ω Θ (Function.update p i u) ψ) =
      fun u ↦ (1 / 4 : ℝ) * ∑ a, ∑ b ∈ Finset.univ.erase a,
        ω a b * Θ (Function.update p i u) a b * (ψ a - ψ b) ^ 2 := by
    ext u; exact kineticEnergy_eq_sum_sq hω (hΘ u) ψ
  rw [hfun]
  have hrow_i : HasDerivAt
      (fun u ↦ ∑ j ∈ Finset.univ.erase i,
        ω i j * Θ (Function.update p i u) i j * (ψ i - ψ j) ^ 2)
      (∑ j ∈ Finset.univ.erase i, ω i j * dΘ p i j * (ψ i - ψ j) ^ 2) (p i) := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    simpa [mul_assoc] using ((hdΘ j hj).const_mul (ω i j)).mul_const ((ψ i - ψ j) ^ 2)
  have hrow_ne : ∀ a ∈ Finset.univ.erase i, HasDerivAt
      (fun u ↦ ∑ b ∈ Finset.univ.erase a,
        ω a b * Θ (Function.update p i u) a b * (ψ a - ψ b) ^ 2)
      (ω i a * dΘ p i a * (ψ i - ψ a) ^ 2) (p i) := fun a ha ↦ by
    have hai : a ≠ i := Finset.ne_of_mem_erase ha
    have hi_mem : i ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩
    have hsplit : (fun u ↦ ∑ b ∈ Finset.univ.erase a,
          ω a b * Θ (Function.update p i u) a b * (ψ a - ψ b) ^ 2) =
        fun u ↦ ω i a * Θ (Function.update p i u) i a * (ψ i - ψ a) ^ 2 +
          ∑ b ∈ (Finset.univ.erase a).erase i, ω a b * Θ p a b * (ψ a - ψ b) ^ 2 := by
      ext u
      rw [← Finset.add_sum_erase _ _ hi_mem, hω.apply a i, (hΘ u).apply a i]
      have hsq : (ψ a - ψ i) ^ 2 = (ψ i - ψ a) ^ 2 := by ring
      rw [hsq]; congr 1
      exact Finset.sum_congr rfl fun b hb ↦ by
        rw [hindep u a b hai (Finset.ne_of_mem_erase hb)]
    rw [hsplit]
    have hd_ia := ((hdΘ a ha).const_mul (ω i a)).mul_const ((ψ i - ψ a) ^ 2)
    simpa [mul_assoc] using
      hd_ia.add_const (∑ b ∈ (Finset.univ.erase a).erase i, ω a b * Θ p a b * (ψ a - ψ b) ^ 2)
  have hall : HasDerivAt
      (fun u ↦ ∑ a, ∑ b ∈ Finset.univ.erase a,
        ω a b * Θ (Function.update p i u) a b * (ψ a - ψ b) ^ 2)
      (2 * ∑ j ∈ Finset.univ.erase i, ω i j * dΘ p i j * (ψ i - ψ j) ^ 2) (p i) := by
    have hsplit : (fun u ↦ ∑ a, ∑ b ∈ Finset.univ.erase a,
          ω a b * Θ (Function.update p i u) a b * (ψ a - ψ b) ^ 2) =
        fun u ↦ (∑ j ∈ Finset.univ.erase i,
          ω i j * Θ (Function.update p i u) i j * (ψ i - ψ j) ^ 2) +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase a,
            ω a b * Θ (Function.update p i u) a b * (ψ a - ψ b) ^ 2 := by
      ext u; exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit, two_mul]
    exact hrow_i.add (HasDerivAt.fun_sum hrow_ne)
  convert hall.const_mul (1 / 4 : ℝ) using 1
  ring

/-- Coordinate partial derivative of `kineticEnergy` with respect to $\psi_i$: for symmetric
$\omega$ and $\Theta(p)$,
$\partial_{\psi_i}\bigl(\frac{1}{2}\,\psi\,\mathbb{K}(p)\,\psi^\top\bigr) =
(\psi \mathbin{{}_v*} \mathbb{K}(p))_i$. -/
theorem hasDerivAt_kineticEnergy_psi_coord [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {p : V → ℝ} (hω : ω.IsSymm) (hΘ : (Θ p).IsSymm)
    (ψ : V → ℝ) (i : V) :
    HasDerivAt (fun v ↦ kineticEnergy ω Θ p (Function.update ψ i v))
      ((ψ ᵥ* onsagerMatrix ω (Θ p)) i) (ψ i) := by
  have hfun : (fun v ↦ kineticEnergy ω Θ p (Function.update ψ i v)) =
      fun v ↦ (1 / 4 : ℝ) * ∑ a, ∑ b ∈ Finset.univ.erase a,
        ω a b * Θ p a b * (Function.update ψ i v a - Function.update ψ i v b) ^ 2 := by
    ext v; exact kineticEnergy_eq_sum_sq hω hΘ (Function.update ψ i v)
  rw [hfun]
  have hrow_i : HasDerivAt
      (fun v ↦ ∑ j ∈ Finset.univ.erase i,
        ω i j * Θ p i j * (Function.update ψ i v i - Function.update ψ i v j) ^ 2)
      (2 * ∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * (ψ i - ψ j)) (ψ i) := by
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have hij : j ≠ i := Finset.ne_of_mem_erase hj
    have heq : (fun v ↦ ω i j * Θ p i j *
          (Function.update ψ i v i - Function.update ψ i v j) ^ 2) =
        fun v ↦ ω i j * Θ p i j * (v - ψ j) ^ 2 := by
      ext v; rw [Function.update_self, Function.update_of_ne hij]
    rw [heq]
    have hd1 : HasDerivAt (fun v ↦ v - ψ j) 1 (ψ i) := (hasDerivAt_id' (ψ i)).sub_const (ψ j)
    have hd2 : HasDerivAt (fun v ↦ (v - ψ j) ^ 2) (2 * (ψ i - ψ j)) (ψ i) := by
      convert hd1.pow 2 using 1; ring
    convert hd2.const_mul (ω i j * Θ p i j) using 1
    ring
  have hrow_ne : ∀ a ∈ Finset.univ.erase i, HasDerivAt
      (fun v ↦ ∑ b ∈ Finset.univ.erase a,
        ω a b * Θ p a b * (Function.update ψ i v a - Function.update ψ i v b) ^ 2)
      (2 * (ω i a * Θ p i a * (ψ i - ψ a))) (ψ i) := fun a ha ↦ by
    have hai : a ≠ i := Finset.ne_of_mem_erase ha
    have hi_mem : i ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩
    have hωai : ω a i = ω i a := hω.apply i a
    have hΘai : Θ p a i = Θ p i a := hΘ.apply i a
    have hsplit : (fun v ↦ ∑ b ∈ Finset.univ.erase a,
          ω a b * Θ p a b * (Function.update ψ i v a - Function.update ψ i v b) ^ 2) =
        fun v ↦ ω i a * Θ p i a * (ψ a - v) ^ 2 +
          ∑ b ∈ (Finset.univ.erase a).erase i, ω a b * Θ p a b * (ψ a - ψ b) ^ 2 := by
      ext v
      rw [← Finset.add_sum_erase _ _ hi_mem, Function.update_of_ne hai, Function.update_self,
        hωai, hΘai]
      congr 1
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
      rw [Function.update_of_ne hbi]
    rw [hsplit]
    have hd_sub : HasDerivAt (fun v ↦ ψ a - v) (-1) (ψ i) := by
      simpa using (hasDerivAt_id' (ψ i)).const_sub (ψ a)
    have hd_sq : HasDerivAt (fun v ↦ (ψ a - v) ^ 2) (2 * (ψ i - ψ a)) (ψ i) := by
      convert hd_sub.pow 2 using 1; ring
    have hd_ia : HasDerivAt (fun v ↦ ω i a * Θ p i a * (ψ a - v) ^ 2)
        (2 * (ω i a * Θ p i a * (ψ i - ψ a))) (ψ i) := by
      convert hd_sq.const_mul (ω i a * Θ p i a) using 1; ring
    simpa only [add_zero] using
      hd_ia.add_const (∑ b ∈ (Finset.univ.erase a).erase i, ω a b * Θ p a b * (ψ a - ψ b) ^ 2)
  have hall : HasDerivAt
      (fun v ↦ ∑ a, ∑ b ∈ Finset.univ.erase a,
        ω a b * Θ p a b * (Function.update ψ i v a - Function.update ψ i v b) ^ 2)
      (4 * ∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * (ψ i - ψ j)) (ψ i) := by
    have hsplit : (fun v ↦ ∑ a, ∑ b ∈ Finset.univ.erase a,
          ω a b * Θ p a b * (Function.update ψ i v a - Function.update ψ i v b) ^ 2) =
        fun v ↦ (∑ j ∈ Finset.univ.erase i,
          ω i j * Θ p i j * (Function.update ψ i v i - Function.update ψ i v j) ^ 2) +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase a,
            ω a b * Θ p a b * (Function.update ψ i v a - Function.update ψ i v b) ^ 2 := by
      ext v; exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit]
    convert hrow_i.add (HasDerivAt.fun_sum hrow_ne) using 1
    rw [← Finset.mul_sum]; ring
  rw [vecMul_onsagerMatrix_apply hω hΘ ψ i]
  convert hall.const_mul (1 / 4 : ℝ) using 1
  ring

/-- Coordinate partial derivative of `graphHamiltonian` with respect to $p_i$. -/
theorem hasDerivAt_graphHamiltonian_p_coord [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {U : (V → ℝ) → ℝ}
    {gradU : (V → ℝ) → V → ℝ} {p ψ : V → ℝ} {i : V}
    (hω : ω.IsSymm) (hΘ : ∀ u, (Θ (Function.update p i u)).IsSymm)
    (hindep : ∀ u a b, a ≠ i → b ≠ i → Θ (Function.update p i u) a b = Θ p a b)
    (hdΘ : ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun u ↦ Θ (Function.update p i u) i j) (dΘ p i j) (p i))
    (hdU : HasDerivAt (fun u ↦ U (Function.update p i u)) (gradU p i) (p i)) :
    HasDerivAt (fun u ↦ graphHamiltonian ω Θ U (Function.update p i u) ψ)
      ((1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, ω i j * dΘ p i j * (ψ i - ψ j) ^ 2) +
        gradU p i) (p i) :=
  (hasDerivAt_kineticEnergy_coord hω hΘ hindep hdΘ).add hdU

/-- Coordinate partial derivative of `graphHamiltonian` with respect to $\psi_i$. -/
theorem hasDerivAt_graphHamiltonian_psi_coord [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} (U : (V → ℝ) → ℝ) {p : V → ℝ}
    (hω : ω.IsSymm) (hΘ : (Θ p).IsSymm) (ψ : V → ℝ) (i : V) :
    HasDerivAt (fun v ↦ graphHamiltonian ω Θ U p (Function.update ψ i v))
      ((ψ ᵥ* onsagerMatrix ω (Θ p)) i) (ψ i) := by
  rw [show (fun v ↦ graphHamiltonian ω Θ U p (Function.update ψ i v)) =
      fun v ↦ kineticEnergy ω Θ p (Function.update ψ i v) + U p by
    ext v; exact graphHamiltonian_def ω Θ U p (Function.update ψ i v)]
  simpa using (hasDerivAt_kineticEnergy_psi_coord hω hΘ ψ i).add_const (U p)

/-- Solution predicate on $s \subseteq \mathbb{R}$ for the accelerated MCMC damped Hamiltonian
ODE system:
$\dot{p}_i(t) = (\psi(t) \mathbin{{}_v*} \mathbb{K}(\omega, \Theta(p(t))))_i$ and
$\dot{\psi}_i(t) = -\gamma(t)\psi_i(t) - \frac{1}{2}\sum_{j \ne i} \omega_{ij}\,
\mathrm{d\Theta}(p(t))_{ij}\,(\psi_i(t) - \psi_j(t))^2 - \nabla_p\mathcal{U}(p(t))_i$. -/
@[nolint defsWithUnderscore]
def IsAMCMCSol [DecidableEq V] (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ) (γ : ℝ → ℝ)
    (p ψ : ℝ → V → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i : V,
    HasDerivAt (fun τ ↦ p τ i) ((ψ t ᵥ* onsagerMatrix ω (Θ (p t))) i) t ∧
      HasDerivAt (fun τ ↦ ψ τ i)
        (-γ t * ψ t i -
          (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2) -
          gradU (p t) i) t

/-- Definitional expansion of `IsAMCMCSol`. -/
lemma isAMCMCSol_def [DecidableEq V] (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (dΘ : (V → ℝ) → V → V → ℝ) (gradU : (V → ℝ) → V → ℝ) (γ : ℝ → ℝ)
    (p ψ : ℝ → V → ℝ) (s : Set ℝ) :
    IsAMCMCSol ω Θ dΘ gradU γ p ψ s =
      ∀ t ∈ s, ∀ i : V,
        HasDerivAt (fun τ ↦ p τ i) ((ψ t ᵥ* onsagerMatrix ω (Θ (p t))) i) t ∧
          HasDerivAt (fun τ ↦ ψ τ i)
            (-γ t * ψ t i -
              (1 / 2 : ℝ) *
                (∑ j ∈ Finset.univ.erase i, ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2) -
              gradU (p t) i) t := by rfl

/-- Unfolding equivalence for `IsAMCMCSol`. -/
@[simp, grind =] lemma isAMCMCSol_iff [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {gradU : (V → ℝ) → V → ℝ}
    {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ} :
    IsAMCMCSol ω Θ dΘ gradU γ p ψ s ↔
      ∀ t ∈ s, ∀ i : V,
        HasDerivAt (fun τ ↦ p τ i) ((ψ t ᵥ* onsagerMatrix ω (Θ (p t))) i) t ∧
          HasDerivAt (fun τ ↦ ψ τ i)
            (-γ t * ψ t i -
              (1 / 2 : ℝ) *
                (∑ j ∈ Finset.univ.erase i, ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2) -
              gradU (p t) i) t := by rfl

/-- Componentwise flux form of `IsAMCMCSol` for symmetric $\omega$ and $\Theta(p(t))$:
$\dot{p}_i(t) = \sum_{j \ne i} \omega_{ij} \Theta_{ij}(p(t))(\psi_i(t) - \psi_j(t))$. -/
theorem isAMCMCSol_iff_flux [DecidableEq V] {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ}
    {dΘ : (V → ℝ) → V → V → ℝ} {gradU : (V → ℝ) → V → ℝ} {γ : ℝ → ℝ}
    {p ψ : ℝ → V → ℝ} {s : Set ℝ} (hω : ω.IsSymm) (hΘ : ∀ t ∈ s, (Θ (p t)).IsSymm) :
    IsAMCMCSol ω Θ dΘ gradU γ p ψ s ↔
      ∀ t ∈ s, ∀ i : V,
        HasDerivAt (fun τ ↦ p τ i)
          (∑ j ∈ Finset.univ.erase i, ω i j * Θ (p t) i j * (ψ t i - ψ t j)) t ∧
          HasDerivAt (fun τ ↦ ψ τ i)
            (-γ t * ψ t i -
              (1 / 2 : ℝ) *
                (∑ j ∈ Finset.univ.erase i, ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2) -
              gradU (p t) i) t := by
  rw [isAMCMCSol_iff]
  refine ⟨fun h t ht i ↦ ?_, fun h t ht i ↦ ?_⟩
  · rw [← vecMul_onsagerMatrix_apply hω (hΘ t ht) (ψ t) i]; exact h t ht i
  · rw [vecMul_onsagerMatrix_apply hω (hΘ t ht) (ψ t) i]; exact h t ht i

/-- Exact equivalence between the coordinatewise aMCMC ODE `IsAMCMCSol` and the block
skew-symmetric damped Hamiltonian equation
$\dot{p}_i = \partial_{\psi_i}\mathcal{H}(p, \psi)$,
$\dot{\psi}_i = -\gamma(t)\psi_i - \partial_{p_i}\mathcal{H}(p, \psi)$. -/
theorem isAMCMCSol_iff_hamiltonian_partials [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {U : (V → ℝ) → ℝ}
    {gradU : (V → ℝ) → V → ℝ} {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hω : ω.IsSymm) (hΘ : ∀ t ∈ s, ∀ i u, (Θ (Function.update (p t) i u)).IsSymm)
    (hindep : ∀ t ∈ s, ∀ i u a b, a ≠ i → b ≠ i →
      Θ (Function.update (p t) i u) a b = Θ (p t) a b)
    (hdΘ : ∀ t ∈ s, ∀ i, ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun u ↦ Θ (Function.update (p t) i u) i j) (dΘ (p t) i j) (p t i))
    (hdU : ∀ t ∈ s, ∀ i, HasDerivAt (fun u ↦ U (Function.update (p t) i u))
      (gradU (p t) i) (p t i)) :
    IsAMCMCSol ω Θ dΘ gradU γ p ψ s ↔
      ∀ t ∈ s, ∀ i : V,
        HasDerivAt (fun τ ↦ p τ i)
          (deriv (fun v ↦ graphHamiltonian ω Θ U (p t) (Function.update (ψ t) i v)) (ψ t i)) t ∧
          HasDerivAt (fun τ ↦ ψ τ i)
            (-γ t * ψ t i -
              deriv (fun u ↦ graphHamiltonian ω Θ U (Function.update (p t) i u) (ψ t)) (p t i))
            t := by
  rw [isAMCMCSol_iff]
  refine ⟨fun h t ht i ↦ ?_, fun h t ht i ↦ ?_⟩
  · have hΘt : (Θ (p t)).IsSymm := by simpa using hΘ t ht i (p t i)
    have hd_psi := (hasDerivAt_graphHamiltonian_psi_coord U hω hΘt (ψ t) i).deriv
    have hd_p := (hasDerivAt_graphHamiltonian_p_coord (ψ := ψ t) hω (hΘ t ht i) (hindep t ht i)
      (hdΘ t ht i) (hdU t ht i)).deriv
    obtain ⟨hp_i, hψ_i⟩ := h t ht i
    rw [hd_psi, hd_p]
    refine ⟨hp_i, ?_⟩
    convert hψ_i using 1; ring
  · have hΘt : (Θ (p t)).IsSymm := by simpa using hΘ t ht i (p t i)
    have hd_psi := (hasDerivAt_graphHamiltonian_psi_coord U hω hΘt (ψ t) i).deriv
    have hd_p := (hasDerivAt_graphHamiltonian_p_coord (ψ := ψ t) hω (hΘ t ht i) (hindep t ht i)
      (hdΘ t ht i) (hdU t ht i)).deriv
    obtain ⟨hp_i, hψ_i⟩ := h t ht i
    rw [hd_psi] at hp_i; rw [hd_p] at hψ_i
    refine ⟨hp_i, ?_⟩
    convert hψ_i using 1; ring

/-- Gauge-shift invariance of `IsAMCMCSol`: for symmetric $\omega$ and $\Theta(p(t))$, shifting
`gradU` by a spatially uniform scalar $\alpha(t)$ is absorbed by shifting the momentum
$\psi_i(t) \mapsto \psi_i(t) + c(t)$ along a solution of $\dot{c}(t) = -\gamma(t)c(t) - \alpha(t)$,
leaving the state trajectory $p(t)$ unchanged. -/
theorem isAMCMCSol_gauge_shift [DecidableEq V] {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ}
    {dΘ : (V → ℝ) → V → V → ℝ} {gradU₁ gradU₂ : (V → ℝ) → V → ℝ} {γ α c : ℝ → ℝ}
    {p ψ : ℝ → V → ℝ} {s : Set ℝ} (hω : ω.IsSymm) (hΘ : ∀ t ∈ s, (Θ (p t)).IsSymm)
    (hshift : ∀ t ∈ s, ∀ i, gradU₂ (p t) i = gradU₁ (p t) i + α t)
    (hc : ∀ t ∈ s, HasDerivAt c (-γ t * c t - α t) t) :
    IsAMCMCSol ω Θ dΘ gradU₁ γ p ψ s ↔
      IsAMCMCSol ω Θ dΘ gradU₂ γ p (fun t i ↦ ψ t i + c t) s := by
  rw [isAMCMCSol_iff_flux hω hΘ, isAMCMCSol_iff_flux hω hΘ]
  refine ⟨fun h t ht i ↦ ?_, fun h t ht i ↦ ?_⟩
  · obtain ⟨hp_i, hψ_i⟩ := h t ht i
    refine ⟨?_, ?_⟩
    · convert hp_i using 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · convert hψ_i.add (hc t ht) using 1
      rw [hshift t ht i]
      have hsq : ∑ j ∈ Finset.univ.erase i, ω i j * dΘ (p t) i j *
            (ψ t i + c t - (ψ t j + c t)) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsq]; ring
  · obtain ⟨hp_i, hψ_i⟩ := h t ht i
    refine ⟨?_, ?_⟩
    · convert hp_i using 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · have hd := hψ_i.sub (hc t ht)
      have hfun : (fun τ ↦ ψ τ i + c τ) - c = fun τ ↦ ψ τ i := by ext τ; simp
      rw [hfun] at hd
      convert hd using 1
      rw [hshift t ht i]
      have hsq : ∑ j ∈ Finset.univ.erase i, ω i j * dΘ (p t) i j *
            (ψ t i + c t - (ψ t j + c t)) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsq]; ring

private lemma sum_erase_eq_sum_ite [DecidableEq V] (a : V) (g : V → ℝ) :
    ∑ b ∈ Finset.univ.erase a, g b = ∑ b, (if b = a then 0 else g b) := by
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun b hb ↦
    ite_eq_right_iff.mpr fun hba ↦ absurd hba (Finset.ne_of_mem_erase hb)

/-- Time derivative of `kineticEnergy` along differentiable curves $(p(t), \psi(t))$ when
$t \mapsto \Theta_{ij}(p(t))$ has chain-rule derivative
$\mathrm{d\Theta}(p(t))_{ij}\dot{p}_i(t) + \mathrm{d\Theta}(p(t))_{ji}\dot{p}_j(t)$ for $i \ne j$
and $\Theta(p(\tau))$ is symmetric in a neighborhood of $t$. -/
theorem hasDerivAt_kineticEnergy_along [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ}
    {p ψ p' ψ' : ℝ → V → ℝ} {t : ℝ}
    (hω : ω.IsSymm) (hΘ : ∀ᶠ τ in nhds t, (Θ (p τ)).IsSymm)
    (hψ : ∀ i, HasDerivAt (fun τ ↦ ψ τ i) (ψ' t i) t)
    (hdΘ_along : ∀ i, ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun τ ↦ Θ (p τ) i j)
        (dΘ (p t) i j * p' t i + dΘ (p t) j i * p' t j) t) :
    HasDerivAt (fun τ ↦ kineticEnergy ω Θ (p τ) (ψ τ))
      ((∑ i, (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i,
          ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2) * p' t i) +
        (ψ t ᵥ* onsagerMatrix ω (Θ (p t))) ⬝ᵥ ψ' t) t := by
  have hfun : (fun τ ↦ kineticEnergy ω Θ (p τ) (ψ τ)) =ᶠ[nhds t]
      fun τ ↦ (1 / 4 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        ω i j * Θ (p τ) i j * (ψ τ i - ψ τ j) ^ 2 := by
    filter_upwards [hΘ] with τ hΘτ
    exact kineticEnergy_eq_sum_sq hω hΘτ (ψ τ)
  have hterm : ∀ i, HasDerivAt
      (fun τ ↦ ∑ j ∈ Finset.univ.erase i, ω i j * Θ (p τ) i j * (ψ τ i - ψ τ j) ^ 2)
      (∑ j ∈ Finset.univ.erase i,
        (ω i j * (dΘ (p t) i j * p' t i + dΘ (p t) j i * p' t j) * (ψ t i - ψ t j) ^ 2 +
          ω i j * Θ (p t) i j * (2 * (ψ t i - ψ t j) * (ψ' t i - ψ' t j)))) t := fun i ↦ by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have hd1 := (hdΘ_along i j hj).const_mul (ω i j)
    have hd_sub : HasDerivAt (fun τ ↦ ψ τ i - ψ τ j) (ψ' t i - ψ' t j) t := (hψ i).sub (hψ j)
    have hd2 : HasDerivAt (fun τ ↦ (ψ τ i - ψ τ j) ^ 2)
        (2 * (ψ t i - ψ t j) * (ψ' t i - ψ' t j)) t := by
      convert hd_sub.pow 2 using 1; ring
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hall := ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    hterm i).const_mul (1 / 4 : ℝ)).congr_of_eventuallyEq hfun
  convert hall using 1
  have hsym_p : ∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * (dΘ (p t) j i * p' t j) *
        (ψ t i - ψ t j) ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * (dΘ (p t) i j * p' t i) * (ψ t i - ψ t j) ^ 2 := by
    simp_rw [sum_erase_eq_sum_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      have hωji : ω j i = ω i j := hω.apply i j
      simp only [hij, hji, ↓reduceIte, hωji]
      ring
  have hsym_ψ : ∑ i, ∑ j ∈ Finset.univ.erase i,
        ω i j * Θ (p t) i j * (2 * (ψ t i - ψ t j) * (ψ' t i - ψ' t j)) =
      4 * ((ψ t ᵥ* onsagerMatrix ω (Θ (p t))) ⬝ᵥ ψ' t) := by
    have hsplit : ∑ i, ∑ j ∈ Finset.univ.erase i,
          ω i j * Θ (p t) i j * (2 * (ψ t i - ψ t j) * (ψ' t i - ψ' t j)) =
        2 * (∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * Θ (p t) i j * (ψ t i - ψ t j) * ψ' t i) -
        2 * (∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * Θ (p t) i j * (ψ t i - ψ t j) * ψ' t j) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : ∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * Θ (p t) i j * (ψ t i - ψ t j) * ψ' t j =
        -(∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * Θ (p t) i j * (ψ t i - ψ t j) * ψ' t i) := by
      simp_rw [sum_erase_eq_sum_ite, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        have hωji : ω j i = ω i j := hω.apply i j
        have hΘji : Θ (p t) j i = Θ (p t) i j := hΘ.self_of_nhds.apply i j
        simp only [hij, hji, ↓reduceIte, hωji, hΘji]
        ring
    rw [hsplit, hswap]
    have hdot : (ψ t ᵥ* onsagerMatrix ω (Θ (p t))) ⬝ᵥ ψ' t =
        ∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * Θ (p t) i j * (ψ t i - ψ t j) * ψ' t i := by
      simp only [dotProduct, vecMul_onsagerMatrix_apply hω hΘ.self_of_nhds (ψ t), Finset.sum_mul]
    rw [hdot]; ring
  have hsum_expand : ∑ i, ∑ j ∈ Finset.univ.erase i,
        (ω i j * (dΘ (p t) i j * p' t i + dΘ (p t) j i * p' t j) * (ψ t i - ψ t j) ^ 2 +
          ω i j * Θ (p t) i j * (2 * (ψ t i - ψ t j) * (ψ' t i - ψ' t j))) =
      (∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * (dΘ (p t) i j * p' t i) * (ψ t i - ψ t j) ^ 2) +
      (∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * (dΘ (p t) j i * p' t j) * (ψ t i - ψ t j) ^ 2) +
      (∑ i, ∑ j ∈ Finset.univ.erase i,
        ω i j * Θ (p t) i j * (2 * (ψ t i - ψ t j) * (ψ' t i - ψ' t j))) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_expand, hsym_p, hsym_ψ]
  have hp_factor : ∑ i, ∑ j ∈ Finset.univ.erase i,
        ω i j * (dΘ (p t) i j * p' t i) * (ψ t i - ψ t j) ^ 2 =
      ∑ i, (∑ j ∈ Finset.univ.erase i, ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2) * p' t i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hp_factor]
  have hhalf : ∑ i, (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i,
        ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2) * p' t i =
      (1 / 2 : ℝ) * ∑ i, (∑ j ∈ Finset.univ.erase i,
        ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2) * p' t i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hhalf]; ring

/-- Exact Hamiltonian dissipation identity along any solution $(p, \psi)$ of `IsAMCMCSol`:
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}(p(t), \psi(t)) =
-\gamma(t)\,(\psi(t) \cdot (\mathbb{K}(\omega, \Theta(p(t)))\,\psi(t)))$. -/
theorem hasDerivAt_graphHamiltonian [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {U : (V → ℝ) → ℝ}
    {gradU : (V → ℝ) → V → ℝ} {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hsol : IsAMCMCSol ω Θ dΘ gradU γ p ψ s) {t : ℝ} (ht : t ∈ s)
    (hω : ω.IsSymm) (hΘ : ∀ᶠ τ in nhds t, (Θ (p τ)).IsSymm)
    (hdΘ_along : ∀ i, ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun τ ↦ Θ (p τ) i j)
        (dΘ (p t) i j * (ψ t ᵥ* onsagerMatrix ω (Θ (p t))) i +
          dΘ (p t) j i * (ψ t ᵥ* onsagerMatrix ω (Θ (p t))) j) t)
    (hdU_along : HasDerivAt (fun τ ↦ U (p τ))
      (gradU (p t) ⬝ᵥ (ψ t ᵥ* onsagerMatrix ω (Θ (p t)))) t) :
    HasDerivAt (fun τ ↦ graphHamiltonian ω Θ U (p τ) (ψ τ))
      (-γ t * (ψ t ⬝ᵥ (onsagerMatrix ω (Θ (p t)) *ᵥ ψ t))) t := by
  set p' : ℝ → V → ℝ := fun τ ↦ ψ τ ᵥ* onsagerMatrix ω (Θ (p τ))
  set ψ' : ℝ → V → ℝ := fun τ i ↦
    -γ τ * ψ τ i - (1 / 2 : ℝ) *
      (∑ j ∈ Finset.univ.erase i, ω i j * dΘ (p τ) i j * (ψ τ i - ψ τ j) ^ 2) - gradU (p τ) i
  have hψ : ∀ i, HasDerivAt (fun τ ↦ ψ τ i) (ψ' t i) t := fun i ↦ (hsol t ht i).2
  have hkin := hasDerivAt_kineticEnergy_along (p' := p') (ψ' := ψ') hω hΘ hψ hdΘ_along
  have htot : HasDerivAt (fun τ ↦ graphHamiltonian ω Θ U (p τ) (ψ τ))
      (((∑ i, (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i,
          ω i j * dΘ (p t) i j * (ψ t i - ψ t j) ^ 2) * p' t i) +
        (ψ t ᵥ* onsagerMatrix ω (Θ (p t))) ⬝ᵥ ψ' t) +
        gradU (p t) ⬝ᵥ (ψ t ᵥ* onsagerMatrix ω (Θ (p t)))) t := by
    rw [show (fun τ ↦ graphHamiltonian ω Θ U (p τ) (ψ τ)) =
        fun τ ↦ kineticEnergy ω Θ (p τ) (ψ τ) + U (p τ) by
      ext τ; exact graphHamiltonian_def ω Θ U (p τ) (ψ τ)]
    exact hkin.add hdU_along
  have hKsymm : (onsagerMatrix ω (Θ (p t))).IsSymm := isSymm_onsagerMatrix hω hΘ.self_of_nhds
  convert htot using 1
  have hvec_eq : ψ t ᵥ* onsagerMatrix ω (Θ (p t)) = onsagerMatrix ω (Θ (p t)) *ᵥ ψ t := by
    ext i
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hKji : onsagerMatrix ω (Θ (p t)) j i = onsagerMatrix ω (Θ (p t)) i j := hKsymm.apply i j
    rw [hKji, mul_comm]
  dsimp only [p', ψ']
  simp only [dotProduct, hvec_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonpositive time derivative $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}(p(t), \psi(t)) \le 0$
whenever $\gamma(t) \ge 0$ and $\mathbb{K}(\omega, \Theta(p(t)))$ is positive semidefinite. -/
theorem deriv_graphHamiltonian_nonpos {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ}
    {U : (V → ℝ) → ℝ} {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {t : ℝ}
    (hd : HasDerivAt (fun τ ↦ graphHamiltonian ω Θ U (p τ) (ψ τ))
      (-γ t * (ψ t ⬝ᵥ (onsagerMatrix ω (Θ (p t)) *ᵥ ψ t))) t)
    (hγ : 0 ≤ γ t) (hpsd : (onsagerMatrix ω (Θ (p t))).PosSemidef) :
    deriv (fun τ ↦ graphHamiltonian ω Θ U (p τ) (ψ τ)) t ≤ 0 := by
  rw [hd.deriv]
  have hnn : 0 ≤ ψ t ⬝ᵥ (onsagerMatrix ω (Θ (p t)) *ᵥ ψ t) := by
    simpa using hpsd.dotProduct_mulVec_nonneg (ψ t)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) hnn

/-- Monotonicity (`AntitoneOn`) of `graphHamiltonian` on any convex time domain $s \subseteq
\mathbb{R}$ from pointwise dissipative Hamiltonian derivatives `hd`, $\gamma(t) \ge 0$, and positive
semidefiniteness of $\mathbb{K}(\omega, \Theta(p(t)))$ (see also
`antitoneOn_graphHamiltonian_of_isAMCMCSol`). -/
theorem antitoneOn_graphHamiltonian {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ}
    {U : (V → ℝ) → ℝ} {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s)
    (hd : ∀ t ∈ s, HasDerivAt (fun τ ↦ graphHamiltonian ω Θ U (p τ) (ψ τ))
      (-γ t * (ψ t ⬝ᵥ (onsagerMatrix ω (Θ (p t)) *ᵥ ψ t))) t)
    (hγ : ∀ t ∈ s, 0 ≤ γ t)
    (hpsd : ∀ t ∈ s, (onsagerMatrix ω (Θ (p t))).PosSemidef) :
    AntitoneOn (fun τ ↦ graphHamiltonian ω Θ U (p τ) (ψ τ)) s := by
  have hcont : ContinuousOn (fun τ ↦ graphHamiltonian ω Θ U (p τ) (ψ τ)) s :=
    fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  refine antitoneOn_of_deriv_nonpos hs hcont ?_ ?_
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have hts : t ∈ s := interior_subset ht
    exact deriv_graphHamiltonian_nonpos (hd t hts) (hγ t hts) (hpsd t hts)

/-- Monotonicity (`AntitoneOn`) of `graphHamiltonian` along any `IsAMCMCSol` trajectory on a
convex time domain $s \subseteq \mathbb{R}$, given symmetry, positive semidefiniteness, and
chain-rule differentiability along the trajectory. -/
theorem antitoneOn_graphHamiltonian_of_isAMCMCSol [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {U : (V → ℝ) → ℝ}
    {gradU : (V → ℝ) → V → ℝ} {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hsol : IsAMCMCSol ω Θ dΘ gradU γ p ψ s) (hω : ω.IsSymm)
    (hΘ : ∀ t ∈ s, ∀ᶠ τ in nhds t, (Θ (p τ)).IsSymm)
    (hdΘ_along : ∀ t ∈ s, ∀ i, ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun τ ↦ Θ (p τ) i j)
        (dΘ (p t) i j * (ψ t ᵥ* onsagerMatrix ω (Θ (p t))) i +
          dΘ (p t) j i * (ψ t ᵥ* onsagerMatrix ω (Θ (p t))) j) t)
    (hdU_along : ∀ t ∈ s, HasDerivAt (fun τ ↦ U (p τ))
      (gradU (p t) ⬝ᵥ (ψ t ᵥ* onsagerMatrix ω (Θ (p t)))) t)
    (hγ : ∀ t ∈ s, 0 ≤ γ t)
    (hpsd : ∀ t ∈ s, (onsagerMatrix ω (Θ (p t))).PosSemidef) :
    AntitoneOn (fun τ ↦ graphHamiltonian ω Θ U (p τ) (ψ τ)) s :=
  antitoneOn_graphHamiltonian hs
    (fun t ht ↦ hasDerivAt_graphHamiltonian hsol ht hω (hΘ t ht) (hdΘ_along t ht) (hdU_along t ht))
    hγ hpsd

/-- Zero time derivative of total mass $\sum_{i \in V} p_i(t)$ along `IsAMCMCSol` whenever
$\omega$ and $\Theta(p(t))$ are symmetric. -/
theorem IsAMCMCSol.hasDerivAt_sum [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {gradU : (V → ℝ) → V → ℝ}
    {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hsol : IsAMCMCSol ω Θ dΘ gradU γ p ψ s) {t : ℝ} (ht : t ∈ s)
    (hω : ω.IsSymm) (hΘ : (Θ (p t)).IsSymm) :
    HasDerivAt (fun τ ↦ ∑ i, p τ i) 0 t := by
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ ((isAMCMCSol_iff.mp hsol) t ht i).1
  have hzero : ∑ i, (ψ t ᵥ* onsagerMatrix ω (Θ (p t))) i = 0 := by
    have hKsymm : (onsagerMatrix ω (Θ (p t))).IsSymm := isSymm_onsagerMatrix hω hΘ
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hrow : ∑ i, ψ t j * onsagerMatrix ω (Θ (p t)) j i = 0 := by
      rw [← Finset.mul_sum, onsagerMatrix_row_sum ω (Θ (p t)) j, mul_zero]
    exact hrow
  rwa [hzero] at hsum

/-- Conservation of total mass $\sum_{i \in V} p_i(t) = \sum_{i \in V} p_i(t_0)$ on any convex
time interval $s \subseteq \mathbb{R}$. -/
theorem IsAMCMCSol.sum_eq_on_convex [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {gradU : (V → ℝ) → V → ℝ}
    {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hsol : IsAMCMCSol ω Θ dΘ gradU γ p ψ s) (hs : Convex ℝ s)
    (hω : ω.IsSymm) (hΘ : ∀ t ∈ s, (Θ (p t)).IsSymm)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ∑ i, p t₁ i = ∑ i, p t₂ i := by
  have hderiv : ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ ∑ i, p τ i) 0 s t :=
    fun t ht ↦ (hsol.hasDerivAt_sum ht hω (hΘ t ht)).hasDerivWithinAt
  have hnorm := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (C := 0) (fun _ _ ↦ by simp) ht₂ ht₁
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm

/-- Stationary-point characterization of `IsAMCMCSol`: if a constant pair $(p^*, \psi^*)$ satisfies
`IsAMCMCSol` at $t \in s$ on an irreducible reversible graph with $\pi > 0$ and symmetric positive
mobility $\Theta(p^*)_{ij} > 0$, then $\psi^*$ is spatially constant ($\psi^*_i = c$ for all $i$)
and $\nabla_p\mathcal{U}(p^*)_i = -\gamma(t) c$ for all $i$ (hence $\nabla_p\mathcal{U}(p^*) = 0$
whenever $c = 0$ or $\gamma(t) = 0$). -/
theorem amcmc_stationary_point [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {gradU : (V → ℝ) → V → ℝ}
    {γ : ℝ → ℝ} {pStar ψStar : V → ℝ} {s : Set ℝ} {t : ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : (Θ pStar).IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ pStar i j)
    (hsol : IsAMCMCSol (edgeWeight π Q) Θ dΘ gradU γ (fun _ ↦ pStar) (fun _ ↦ ψStar) s)
    (ht : t ∈ s) :
    ∃ c : ℝ, (∀ i, ψStar i = c) ∧ ∀ i, gradU pStar i = -γ t * c := by
  have hp0 : ψStar ᵥ* onsagerMatrix (edgeWeight π Q) (Θ pStar) = 0 := by
    ext i
    simp only [Pi.zero_apply]
    exact ((isAMCMCSol_iff.mp hsol) t ht i).1.unique (hasDerivAt_const t (pStar i))
  have hmem : ψStar ∈ {x : V → ℝ | x ᵥ* onsagerMatrix (edgeWeight π Q) (Θ pStar) = 0} := hp0
  rw [setOf_vecMul_onsagerMatrix_eq_zero hπ hIrr hRev hΘsymm hΘpos] at hmem
  have hspan : ψStar ∈ Submodule.span ℝ {(1 : V → ℝ)} := hmem
  rw [Submodule.mem_span_singleton] at hspan
  obtain ⟨c, rfl⟩ := hspan
  refine ⟨c, fun i ↦ by simp, fun i ↦ ?_⟩
  have hψ0 : 0 = -γ t * (c • (1 : V → ℝ)) i -
      (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i,
        edgeWeight π Q i j * dΘ pStar i j * ((c • (1 : V → ℝ)) i - (c • (1 : V → ℝ)) j) ^ 2) -
      gradU pStar i :=
    (hasDerivAt_const t ((c • (1 : V → ℝ)) i)).unique ((isAMCMCSol_iff.mp hsol) t ht i).2
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero] at hψ0
  linarith

end GraphDampedHamiltonian

/-! ### 2. Momentum-parameterized jump-rate matrix $\bar{Q}^r_\psi$ -/

section JumpGenerator
variable {V : Type*}

/-- Positive part $x_+ = \max(x, 0)$ of a real number. -/
@[nolint defsWithUnderscore]
def posPart (x : ℝ) : ℝ := max x 0

/-- Definitional expansion of `posPart`. -/
lemma posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

/-- Negative part $x_- = -\min(x, 0) = \max(-x, 0)$ of a real number. -/
@[nolint defsWithUnderscore]
def negPart (x : ℝ) : ℝ := -min x 0

/-- Definitional expansion of `negPart`. -/
lemma negPart_def (x : ℝ) : negPart x = -min x 0 := by rfl

/-- `posPart x` is nonnegative for every $x \in \mathbb{R}$. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := by
  rw [posPart_def]; exact le_max_right x 0

/-- `negPart x` is nonnegative for every $x \in \mathbb{R}$. -/
theorem negPart_nonneg (x : ℝ) : 0 ≤ negPart x := by
  rw [negPart_def]; linarith [min_le_right x 0]

/-- Decomposition $x_+ - x_- = x$ for every $x \in \mathbb{R}$. -/
@[simp, grind =] theorem posPart_sub_negPart (x : ℝ) : posPart x - negPart x = x := by
  rw [posPart_def, negPart_def, sub_neg_eq_add, max_add_min, add_zero]

/-- Symmetry $(-x)_- = x_+$ between negative and positive parts. -/
@[simp, grind =] theorem negPart_neg (x : ℝ) : negPart (-x) = posPart x := by
  rw [negPart_def, posPart_def]
  rcases le_total x 0 with hx | hx
  · rw [min_eq_right (by linarith), max_eq_right hx, neg_zero]
  · rw [min_eq_left (by linarith), max_eq_left hx, neg_neg]

section FintypeJump
variable [Fintype V]

/-- Momentum-parameterized forward master jump-rate matrix $\bar{Q}^r_\psi(p, \psi)$, defined as the
row-sum-zero projection of $(i, j) \mapsto \omega_{ij} \Theta_{ij}(p) (\psi_j - \psi_i)_+ / p_i$. -/
@[nolint defsWithUnderscore]
noncomputable def amcmcJumpGenerator (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (p ψ : V → ℝ) : Matrix V V ℝ :=
  rowZeroProj (Matrix.of fun i j ↦ ω i j * Θ p i j * posPart (ψ j - ψ i) / p i)

/-- Definitional expansion of `amcmcJumpGenerator`. -/
lemma amcmcJumpGenerator_def (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ) (p ψ : V → ℝ) :
    amcmcJumpGenerator ω Θ p ψ =
      rowZeroProj (Matrix.of fun i j ↦ ω i j * Θ p i j * posPart (ψ j - ψ i) / p i) := by rfl

/-- Off-diagonal entries ($i \ne j$) of `amcmcJumpGenerator`:
$(\bar{Q}^r_\psi)_{ij} = \omega_{ij} \Theta_{ij}(p) (\psi_j - \psi_i)_+ / p_i$. -/
@[simp, grind =] theorem amcmcJumpGenerator_of_ne (ω : Matrix V V ℝ)
    (Θ : (V → ℝ) → Matrix V V ℝ) (p ψ : V → ℝ) {i j : V} (hij : i ≠ j) :
    amcmcJumpGenerator ω Θ p ψ i j = ω i j * Θ p i j * posPart (ψ j - ψ i) / p i := by
  rw [amcmcJumpGenerator_def]
  exact rowZeroProj_of_ne _ hij

/-- Diagonal entries of `amcmcJumpGenerator` matching Eq. (24):
$(\bar{Q}^r_\psi)_{ii} = -\sum_{j \ne i} \omega_{ij} \Theta_{ij}(p) (\psi_i - \psi_j)_- / p_i$. -/
theorem amcmcJumpGenerator_diag [DecidableEq V] (ω : Matrix V V ℝ)
    (Θ : (V → ℝ) → Matrix V V ℝ) (p ψ : V → ℝ) (i : V) :
    amcmcJumpGenerator ω Θ p ψ i i =
      -∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * negPart (ψ i - ψ j) / p i := by
  rw [amcmcJumpGenerator_def, rowZeroProj_diag]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Matrix.of_apply]
  have hneg : negPart (ψ i - ψ j) = posPart (ψ j - ψ i) := by
    rw [← negPart_neg (ψ j - ψ i), neg_sub]
  rw [hneg]

/-- For nonnegative off-diagonal weights $\omega_{ij}, \Theta_{ij}(p) \ge 0$ and strictly positive
state probabilities $p_i > 0$, `amcmcJumpGenerator ω Θ p ψ` is a valid Markov generator. -/
theorem isMarkovGenerator_amcmcJumpGenerator {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ}
    {p : V → ℝ} (hω : ∀ i j, i ≠ j → 0 ≤ ω i j) (hΘ : ∀ i j, i ≠ j → 0 ≤ Θ p i j)
    (hp : ∀ i, 0 < p i) (ψ : V → ℝ) :
    (amcmcJumpGenerator ω Θ p ψ).IsMarkovGenerator := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [amcmcJumpGenerator_of_ne ω Θ p ψ hij]
    exact div_nonneg (mul_nonneg (mul_nonneg (hω i j hij) (hΘ i j hij)) (posPart_nonneg _))
      (hp i).le
  · rw [amcmcJumpGenerator_def]
    exact rowZeroProj_row_sum _ i

/-- Exact algebraic equivalence $p \mathbin{{}_v*} \bar{Q}^r_\psi(p, \psi) =
\psi \mathbin{{}_v*} \mathbb{K}(\omega, \Theta(p))$ for strictly positive $p > 0$ and symmetric
$\omega, \Theta(p)$. -/
theorem vecMul_amcmcJumpGenerator_eq_vecMul_onsagerMatrix {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {p : V → ℝ} (hω : ω.IsSymm) (hΘ : (Θ p).IsSymm)
    (hp : ∀ i, 0 < p i) (ψ : V → ℝ) :
    p ᵥ* amcmcJumpGenerator ω Θ p ψ = ψ ᵥ* onsagerMatrix ω (Θ p) := by
  classical
  ext i
  rw [vecMul_onsagerMatrix_apply hω hΘ ψ i]
  have hsplit : (p ᵥ* amcmcJumpGenerator ω Θ p ψ) i =
      p i * amcmcJumpGenerator ω Θ p ψ i i +
        ∑ j ∈ Finset.univ.erase i, p j * amcmcJumpGenerator ω Θ p ψ j i := by
    simp only [Matrix.vecMul, dotProduct]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [hsplit, amcmcJumpGenerator_diag]
  have hdiag : p i * (-∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * negPart (ψ i - ψ j) / p i) =
      -∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * negPart (ψ i - ψ j) := by
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact mul_div_cancel₀ _ (hp i).ne'
  have hoff : ∑ j ∈ Finset.univ.erase i, p j * amcmcJumpGenerator ω Θ p ψ j i =
      ∑ j ∈ Finset.univ.erase i, ω i j * Θ p i j * posPart (ψ i - ψ j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hωji : ω j i = ω i j := hω.apply i j
    have hΘji : Θ p j i = Θ p i j := hΘ.apply i j
    rw [amcmcJumpGenerator_of_ne ω Θ p ψ hji, mul_div_cancel₀ _ (hp j).ne', hωji, hΘji]
  rw [hdiag, hoff, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ω i j * Θ p i j * posPart (ψ i - ψ j) - ω i j * Θ p i j * negPart (ψ i - ψ j)
      = ω i j * Θ p i j * (posPart (ψ i - ψ j) - negPart (ψ i - ψ j)) := by ring
    _ = ω i j * Θ p i j * (ψ i - ψ j) := by rw [posPart_sub_negPart]

/-- Along any strictly positive trajectory $p(t) > 0$ of `IsAMCMCSol`, the state density satisfies
the momentum-parameterized forward master equation $\dot{p}(t) = p(t)\,\bar{Q}^r_{\psi(t)}$. -/
theorem IsAMCMCSol.hasDerivAt_vecMul_amcmcJumpGenerator [DecidableEq V] {ω : Matrix V V ℝ}
    {Θ : (V → ℝ) → Matrix V V ℝ} {dΘ : (V → ℝ) → V → V → ℝ} {gradU : (V → ℝ) → V → ℝ}
    {γ : ℝ → ℝ} {p ψ : ℝ → V → ℝ} {s : Set ℝ}
    (hsol : IsAMCMCSol ω Θ dΘ gradU γ p ψ s) {t : ℝ} (ht : t ∈ s)
    (hω : ω.IsSymm) (hΘ : (Θ (p t)).IsSymm) (hp : ∀ i, 0 < p t i) (i : V) :
    HasDerivAt (fun τ ↦ p τ i) ((p t ᵥ* amcmcJumpGenerator ω Θ (p t) (ψ t)) i) t := by
  rw [vecMul_amcmcJumpGenerator_eq_vecMul_onsagerMatrix hω hΘ hp (ψ t)]
  exact ((isAMCMCSol_iff.mp hsol) t ht i).1

end FintypeJump
end JumpGenerator

/-! ### 3. KL and relative Fisher information potentials and Euclidean gradients -/

section PotentialsAndGradients
variable {V : Type*}

/-- Ambient Euclidean partial derivative $\nabla_p \mathrm{D}_{\mathrm{KL}}(p \| \pi)_i =
\log(p_i / \pi_i) + 1$ of `InformationTheory.discreteKLDiv p π` at $p_i, \pi_i > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def gradKlDiv (π p : V → ℝ) : V → ℝ :=
  fun i ↦ Real.log (p i / π i) + 1

/-- Definitional expansion of `gradKlDiv`. -/
lemma gradKlDiv_def (π p : V → ℝ) :
    gradKlDiv π p = fun i ↦ Real.log (p i / π i) + 1 := by rfl

/-- Coordinatewise evaluation of `gradKlDiv`. -/
@[simp, grind =] lemma gradKlDiv_apply (π p : V → ℝ) (i : V) :
    gradKlDiv π p i = Real.log (p i / π i) + 1 := by rfl

/-- Gauge-normalized KL score $\log(p_i / \pi_i)$ appearing in the KL momentum equation (partial
derivative of the simplex-equivalent normalized KL divergence
$\sum_i (p_i \log(p_i / \pi_i) - p_i + \pi_i)$). -/
@[nolint defsWithUnderscore]
noncomputable def gradNormalizedKlDiv (π p : V → ℝ) : V → ℝ :=
  fun i ↦ Real.log (p i / π i)

/-- Definitional expansion of `gradNormalizedKlDiv`. -/
lemma gradNormalizedKlDiv_def (π p : V → ℝ) :
    gradNormalizedKlDiv π p = fun i ↦ Real.log (p i / π i) := by rfl

/-- Coordinatewise evaluation of `gradNormalizedKlDiv`. -/
@[simp, grind =] lemma gradNormalizedKlDiv_apply (π p : V → ℝ) (i : V) :
    gradNormalizedKlDiv π p i = Real.log (p i / π i) := by rfl

section FintypePotentials
variable [Fintype V]

/-- General relative Fisher information
$\mathrm{I}_f(p \| \pi) = \frac{1}{4}\sum_{i, j \in V} \omega_{ij}\,\Theta_{ij}(p)\,
(f'(p_i / \pi_i) - f'(p_j / \pi_j))^2$. -/
@[nolint defsWithUnderscore]
noncomputable def generalFisherInfo (f : ℝ → ℝ) (ω : Matrix V V ℝ)
    (Θ : (V → ℝ) → Matrix V V ℝ) (π p : V → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, ∑ j, ω i j * Θ p i j * (deriv f (p i / π i) - deriv f (p j / π j)) ^ 2

/-- Definitional expansion of `generalFisherInfo`. -/
lemma generalFisherInfo_def (f : ℝ → ℝ) (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (π p : V → ℝ) :
    generalFisherInfo f ω Θ π p =
      (1 / 4 : ℝ) * ∑ i, ∑ j, ω i j * Θ p i j *
        (deriv f (p i / π i) - deriv f (p j / π j)) ^ 2 := by rfl

/-- Relative Fisher information with logarithmic mean (`log-Fisher` potential):
$\mathrm{I}(p \| \pi) = \frac{1}{4}\sum_{i, j \in V} \omega_{ij}
(\log(p_i / \pi_i) - \log(p_j / \pi_j))(p_i / \pi_i - p_j / \pi_j)$. -/
@[nolint defsWithUnderscore]
noncomputable def logFisherInfo (ω : Matrix V V ℝ) (π p : V → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, ∑ j, ω i j *
    (Real.log (p i / π i) - Real.log (p j / π j)) * (p i / π i - p j / π j)

/-- Definitional expansion of `logFisherInfo`. -/
lemma logFisherInfo_def (ω : Matrix V V ℝ) (π p : V → ℝ) :
    logFisherInfo ω π p =
      (1 / 4 : ℝ) * ∑ i, ∑ j, ω i j *
        (Real.log (p i / π i) - Real.log (p j / π j)) * (p i / π i - p j / π j) := by rfl

/-- For $\pi, p > 0$, `logFisherInfo ω π p` coincides with `generalFisherInfo` specialized to
`klGenerator` and logarithmic-mean state mobility. -/
theorem logFisherInfo_eq_generalFisherInfo {ω : Matrix V V ℝ} {π p : V → ℝ}
    (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i) :
    logFisherInfo ω π p = generalFisherInfo klGenerator ω (stateMobility klGenerator π) π p := by
  rw [logFisherInfo_def, generalFisherInfo_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hri : 0 < p i / π i := div_pos (hp i) (hπ i)
  have hrj : 0 < p j / π j := div_pos (hp j) (hπ j)
  rw [stateMobility_apply, mobility_klGenerator hri hrj, deriv_klGenerator_of_ne hri.ne',
    deriv_klGenerator_of_ne hrj.ne']
  have hsub : Real.log (p i / π i) + 1 - (Real.log (p j / π j) + 1) =
      Real.log (p i / π i) - Real.log (p j / π j) := by ring
  rw [hsub]
  have hlm := Real.sub_log_mul_logMean hri hrj
  calc ω i j * (Real.log (p i / π i) - Real.log (p j / π j)) * (p i / π i - p j / π j)
      = ω i j * (Real.log (p i / π i) - Real.log (p j / π j)) *
          ((Real.log (p i / π i) - Real.log (p j / π j)) *
            Real.logMean (p i / π i) (p j / π j)) := by rw [hlm]
    _ = ω i j * Real.logMean (p i / π i) (p j / π j) *
          (Real.log (p i / π i) - Real.log (p j / π j)) ^ 2 := by ring

/-- Euclidean partial derivative of `logFisherInfo`:
$\nabla_p \mathrm{I}(p \| \pi)_i = \frac{1}{2\pi_i}\sum_{j \ne i} \omega_{ij}
\bigl[\log\bigl(\frac{\pi_j p_i}{\pi_i p_j}\bigr) + 1 -
\bigl(\frac{\pi_j p_i}{\pi_i p_j}\bigr)^{-1}\bigr]$. -/
@[nolint defsWithUnderscore]
noncomputable def gradLogFisherInfo [DecidableEq V] (ω : Matrix V V ℝ) (π p : V → ℝ) : V → ℝ :=
  fun i ↦ (1 / (2 * π i)) * ∑ j ∈ Finset.univ.erase i,
    ω i j * (Real.log ((π j * p i) / (π i * p j)) + 1 - ((π j * p i) / (π i * p j))⁻¹)

/-- Definitional expansion of `gradLogFisherInfo`. -/
lemma gradLogFisherInfo_def [DecidableEq V] (ω : Matrix V V ℝ) (π p : V → ℝ) :
    gradLogFisherInfo ω π p = fun i ↦ (1 / (2 * π i)) * ∑ j ∈ Finset.univ.erase i,
      ω i j * (Real.log ((π j * p i) / (π i * p j)) + 1 - ((π j * p i) / (π i * p j))⁻¹) := by
  rfl

/-- Coordinatewise evaluation of `gradLogFisherInfo`. -/
@[simp, grind =] lemma gradLogFisherInfo_apply [DecidableEq V] (ω : Matrix V V ℝ) (π p : V → ℝ)
    (i : V) :
    gradLogFisherInfo ω π p i = (1 / (2 * π i)) * ∑ j ∈ Finset.univ.erase i,
      ω i j * (Real.log ((π j * p i) / (π i * p j)) + 1 - ((π j * p i) / (π i * p j))⁻¹) := by
  rfl

/-- Relative Fisher information with constant activation (`con-Fisher` potential):
$\mathrm{I}_{\mathrm{con}}(p \| \pi) = \frac{1}{4}\sum_{i, j \in V} \omega_{ij}\,\Theta_{ij}
(\log(p_i / \pi_i) - \log(p_j / \pi_j))^2$. -/
@[nolint defsWithUnderscore]
noncomputable def conFisherInfo (ω Θ : Matrix V V ℝ) (π p : V → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, ∑ j, ω i j * Θ i j * (Real.log (p i / π i) - Real.log (p j / π j)) ^ 2

/-- Definitional expansion of `conFisherInfo`. -/
lemma conFisherInfo_def (ω Θ : Matrix V V ℝ) (π p : V → ℝ) :
    conFisherInfo ω Θ π p =
      (1 / 4 : ℝ) * ∑ i, ∑ j, ω i j * Θ i j *
        (Real.log (p i / π i) - Real.log (p j / π j)) ^ 2 := by rfl

/-- Euclidean partial derivative of `conFisherInfo`:
$\nabla_p \mathrm{I}_{\mathrm{con}}(p \| \pi)_i =
\frac{1}{p_i}\sum_{j \ne i} \omega_{ij}\,\Theta_{ij}\,
\log\bigl(\frac{\pi_j p_i}{\pi_i p_j}\bigr)$. -/
@[nolint defsWithUnderscore]
noncomputable def gradConFisherInfo [DecidableEq V] (ω Θ : Matrix V V ℝ) (π p : V → ℝ) : V → ℝ :=
  fun i ↦ (1 / p i) * ∑ j ∈ Finset.univ.erase i,
    ω i j * Θ i j * Real.log ((π j * p i) / (π i * p j))

/-- Definitional expansion of `gradConFisherInfo`. -/
lemma gradConFisherInfo_def [DecidableEq V] (ω Θ : Matrix V V ℝ) (π p : V → ℝ) :
    gradConFisherInfo ω Θ π p = fun i ↦ (1 / p i) * ∑ j ∈ Finset.univ.erase i,
      ω i j * Θ i j * Real.log ((π j * p i) / (π i * p j)) := by rfl

/-- Coordinatewise evaluation of `gradConFisherInfo`. -/
@[simp, grind =] lemma gradConFisherInfo_apply [DecidableEq V] (ω Θ : Matrix V V ℝ) (π p : V → ℝ)
    (i : V) :
    gradConFisherInfo ω Θ π p i = (1 / p i) * ∑ j ∈ Finset.univ.erase i,
      ω i j * Θ i j * Real.log ((π j * p i) / (π i * p j)) := by rfl

end FintypePotentials
end PotentialsAndGradients

end Papers.arxiv_2505_12599
