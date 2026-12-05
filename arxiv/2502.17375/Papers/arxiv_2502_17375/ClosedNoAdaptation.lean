module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "The
   adaptation property in non-equilibrium chemical systems", arXiv:2502.17375 (v1),
   https://arxiv.org/abs/2502.17375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2502_17375.ConservationCone
public import Papers.arxiv_2502_17375.Defs
public import Papers.arxiv_2502_17375.DetailedBalance
public import Papers.arxiv_2502_17375.ResponseHierarchy
public import Papers.arxiv_2502_17375.SignallingConvergence

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Repaired Proposition 3.3 and No Stable Adaptation in Closed Systems (Theorem 3.5)

Formalizes the repaired Proposition 3.3 (`\label{prop:DB and adaptation}`, Section 3.3) on generic
adaptation in detailed-balanced networks admitting an un-conserved product species, and Theorem 3.5
(`\label{thm:no adaptation in closed systems}`, Section 3.4) showing that stable adaptation is
impossible in $\mathcal{M}$-connected closed kinetic systems, from Franco and Velázquez
(`arXiv:2502.17375v1`).

## Main declarations

- `Papers.arxiv_2502_17375.KineticSystem.prop_db_and_adaptation`,
  `Papers.arxiv_2502_17375.KineticSystem.prop_db_and_adaptation_dichotomy`: repaired
  Proposition 3.3 under the exact product-non-conservation hypothesis $\exists p \neq 0,\
  \forall m \in \mathcal{M},\ m(p) = 0$ and trajectory persistence.
- `Papers.arxiv_2502_17375.colVec`, `Papers.arxiv_2502_17375.gramMatrix`,
  `Papers.arxiv_2502_17375.gramMatrix_eq_sum_outer`,
  `Papers.arxiv_2502_17375.gramMatrix_posDef`, `Papers.arxiv_2502_17375.gramInvForm`,
  `Papers.arxiv_2502_17375.gramInvForm_symm`, `Papers.arxiv_2502_17375.gramInvForm_self_pos`,
  `Papers.arxiv_2502_17375.hasDerivAt_gramInvForm`: Gram matrix $\mathcal{D}(\zeta) =
  M \mathrm{diag}(\zeta) M^T$, positive-definiteness, inverse bilinear form
  $\langle m^{(i)}, \mathcal{D}(\zeta)^{-1} m^{(k)} \rangle$, and its exact partial derivative.
- `Papers.arxiv_2502_17375.exists_eval_ne_zero_in_ball_of_ne_zero`,
  `Papers.arxiv_2502_17375.gramAdjPoly`,
  `Papers.arxiv_2502_17375.gramInvForm_dense_of_exists_ne_zero`,
  `Papers.arxiv_2502_17375.gramRel`, `Papers.arxiv_2502_17375.gramRel_equivalence`,
  `Papers.arxiv_2502_17375.KineticSystem.gramRel_of_isGraphMConnected`: multivariate polynomial
  density, equivalence relation $\sim$, and collapse to a single class under graph
  $\mathcal{M}$-connectivity.
- `Papers.arxiv_2502_17375.KineticSystem.no_adaptation_of_gramInvForm_ne_zero`,
  `Papers.arxiv_2502_17375.KineticSystem.thm_no_adaptation_in_closed_systems_graph`,
  `Papers.arxiv_2502_17375.KineticSystem.thm_no_adaptation_in_closed_systems`: inverse-function
  theorem sensitivity proof and Theorem 3.5 under both graph and pairwise
  $\mathcal{M}$-connectivity.
- `Papers.arxiv_2502_17375.threeSpeciesChain`,
  `Papers.arxiv_2502_17375.threeSpeciesChain_closed_pairwiseMConnected`: genuine closed 3-species
  chain witness $(1) \leftrightarrows (2) \leftrightarrows (3)$ inhabiting Theorem 3.5.

## Source correspondence

- `main.tex` (`arXiv:2502.17375v1`):
  - Section 3.3, Proposition `\label{prop:DB and adaptation}` (lines 899--917):
    `prop_db_and_adaptation`, `prop_db_and_adaptation_dichotomy`.
  - Section 3.4, Gram matrix and inverse derivative (lines 995--1044): `colVec`, `gramMatrix`,
    `gramMatrix_eq_sum_outer`, `gramMatrix_posDef`, `gramInvForm`, `gramInvForm_symm`,
    `gramInvForm_self_pos`, `hasDerivAt_gramInvForm`.
  - Section 3.4, equivalence relation and $\mathcal{M}$-connectivity (lines 1019--1093):
    `exists_eval_ne_zero_in_ball_of_ne_zero`, `gramAdjPoly`,
    `gramInvForm_dense_of_exists_ne_zero`, `gramRel`, `gramRel_equivalence`,
    `gramRel_of_isGraphMConnected`.
  - Section 3.4, Theorem `\label{thm:no adaptation in closed systems}` (lines 949--1099):
    `no_adaptation_of_gramInvForm_ne_zero`, `thm_no_adaptation_in_closed_systems_graph`,
    `thm_no_adaptation_in_closed_systems`.

## Formalization Notes

- Proposition 3.3 (line 912) deduces $\exists p \neq 0,\ \forall m \in \mathcal{M},\ m(p) = 0$ from
  non-conservativeness alone (refuted by `erratum_prop_db_and_adaptation_no_invariant_product` in
  `SignalCompatibility.lean`); here `prop_db_and_adaptation` states the sharp repaired hypothesis
  $\exists p \neq 0,\ \forall m \in \mathcal{M},\ m(p) = 0$ and persistence of the trajectory.
-/

public section

open Filter Finset Set
open scoped Topology Matrix

namespace Papers.arxiv_2502_17375

/-! ## Repaired Non-Conservative Detailed-Balanced Adaptation -/

namespace KineticSystem

section PropDBAdaptation

variable {N : ℕ} [NeZero N] (S : KineticSystem N)

omit [NeZero N] in
private lemma steadyState_product_eq_of_conservation_zero (hdb : S.SatisfiesDetailedBalance)
    {E₀ : Fin N → ℝ} (hE₀ : S.IsEnergy E₀) {p : Fin N}
    (hp0 : ∀ m ∈ S.conservationSpace, m p = 0) {Nstar : Fin N → ℝ}
    (hN : S.IsPositiveSteadyState Nstar) : Nstar p = Real.exp (-E₀ p) := by
  obtain ⟨E', hE', rfl⟩ := (S.isPositiveSteadyState_iff_exists_isEnergy hdb Nstar).mp hN
  have hsub := S.isEnergy_sub_mem_conservationSpace hdb.isBidirectional hE' hE₀
  have hEq : E' p = E₀ p := sub_eq_zero.mp (hp0 (E' - E₀) hsub)
  dsimp only
  rw [hEq]

private lemma adaptation_of_persistence_and_response (hdb : S.SatisfiesDetailedBalance)
    (hm : ∃ m ∈ S.conservationSpace, 0 < m 0) {E₀ : Fin N → ℝ} (hE₀ : S.IsEnergy E₀)
    {p : Fin N} (hp_ne : p ≠ 0) (hp0 : ∀ m ∈ S.conservationSpace, m p = 0)
    {f : ℝ → ℝ} (hsig : IsSignal f) (hf0 : f 0 = Real.exp (-E₀ 0))
    {n : ℝ → Fin N → ℝ} (hn_sol : S.IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E₀ i))
    (hresp : ∃ t > 0, n t p ≠ Real.exp (-E₀ p))
    (hpers : ∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) :
    S.SatisfiesAdaptation f E₀ n p := by
  obtain ⟨m, hm_mem, hm0⟩ := hm
  obtain ⟨nbar, _, hf_lim⟩ := ((isSignal_def f).mp hsig).2.2.2
  obtain ⟨E', _, hE', htend, _, _, _, _⟩ :=
    S.prop_signalling_convergence hdb ⟨m, hm_mem, hm0.ne'⟩ hsig hf_lim
      (fun _ ↦ Real.exp_pos _) hn_sol hn0 hpers
  have hNstar : S.IsPositiveSteadyState (fun i ↦ Real.exp (-E' i)) :=
    (S.isPositiveSteadyState_iff_exists_isEnergy hdb _).mpr ⟨E', hE', rfl⟩
  have hNp : Real.exp (-E' p) = Real.exp (-E₀ p) :=
    S.steadyState_product_eq_of_conservation_zero hdb hE₀ hp0 hNstar
  exact (S.satisfiesAdaptation_def f E₀ n p).mpr
    ⟨hp_ne, hE₀, hsig, hf0, hn0, hn_sol, ⟨_, hNstar, htend, hNp⟩, hresp⟩

/-- In a connected detailed-balanced system admitting $m \in \mathcal{M}$ with $m(0) > 0$ and a
product species $p \neq 0$ with $m(p) = 0$ for all $m \in \mathcal{M}$, for any energy $E_0$,
admissible signal $f$ with $f(0) = e^{-E_0(0)}$, and $\delta > 0$, there exists a $\delta$-close
detailed-balanced perturbation with energy $\overline{E}$ ($\overline{E}(0) = E_0(0)$) whose
signalling solution responds transiently at $p$, preserves $N^*(p)$ at every positive steady
state, and satisfies full adaptation whenever persistent. -/
theorem prop_db_and_adaptation (hdb : S.SatisfiesDetailedBalance)
    (hconn : S.networkGraph.Connected) (hm : ∃ m ∈ S.conservationSpace, 0 < m 0)
    (hp : ∃ p : Fin N, p ≠ 0 ∧ ∀ m ∈ S.conservationSpace, m p = 0)
    {E₀ : Fin N → ℝ} (hE₀ : S.IsEnergy E₀)
    {f : ℝ → ℝ} (hf : IsAdmissibleSignal f) (hf0 : f 0 = Real.exp (-E₀ 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : Fin N) (Kbar : (Fin N → ℤ) → ℝ) (hKbar : ∀ R ∈ S.reactions, 0 < Kbar R)
      (Ebar : Fin N → ℝ) (n : ℝ → Fin N → ℝ),
      p ≠ 0 ∧
      S.rateDist S.rate Kbar < δ ∧
      (S.withRate Kbar hKbar).SatisfiesDetailedBalance ∧
      (S.withRate Kbar hKbar).IsEnergy Ebar ∧
      Ebar 0 = E₀ 0 ∧
      n 0 = (fun i ↦ Real.exp (-Ebar i)) ∧
      (S.withRate Kbar hKbar).IsSignallingSolution f n ∧
      (∀ t ≥ 0, ∀ j, 0 < n t j) ∧
      (∀ n' : ℝ → Fin N → ℝ, n' 0 = (fun i ↦ Real.exp (-Ebar i)) →
        (S.withRate Kbar hKbar).IsSignallingSolution f n' → ∀ t ≥ 0, n' t = n t) ∧
      (∃ t > 0, n t p ≠ Real.exp (-Ebar p)) ∧
      (∀ Nstar : Fin N → ℝ, (S.withRate Kbar hKbar).IsPositiveSteadyState Nstar →
        Nstar p = Real.exp (-Ebar p)) ∧
      ((∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) →
        (S.withRate Kbar hKbar).SatisfiesAdaptation f Ebar n p) := by
  obtain ⟨p, hp_ne, hp0⟩ := hp
  obtain ⟨Kbar, hKbar, Ebar, hdist, hdb_bar, hEbar, hEbar0, _, hresp⟩ :=
    S.thm_reaction hdb hE₀ (hconn 0 p) hp_ne hδ
  let Sbar := S.withRate Kbar hKbar
  have hsig : IsSignal f := ((isAdmissibleSignal_def f).mp hf).1
  obtain ⟨m, hm_mem, hm0⟩ := hm
  have hm_bar : ∃ m ∈ Sbar.conservationSpace, 0 < m 0 :=
    ⟨m, by simpa [Sbar] using hm_mem, hm0⟩
  have hp0_bar : ∀ m ∈ Sbar.conservationSpace, m p = 0 := fun m' hm' ↦
    hp0 m' (by simpa [Sbar] using hm')
  obtain ⟨n, hn0, hn_sol, hn_pos, hn_uniq⟩ :=
    Sbar.exists_unique_signallingSolution hdb_bar ⟨m, by simpa [Sbar] using hm_mem, hm0.ne'⟩ hsig
      (n₀ := fun i ↦ Real.exp (-Ebar i)) (fun _ ↦ Real.exp_pos _) (by rw [hEbar0, hf0])
  obtain ⟨t, htIoc, hne⟩ := hresp f n hf (by rw [hEbar0, hf0]) hn_sol hn0 1 zero_lt_one
  have hresp_ex : ∃ t > 0, n t p ≠ Real.exp (-Ebar p) := ⟨t, htIoc.1, hne⟩
  have hprop2 : ∀ Nstar : Fin N → ℝ, Sbar.IsPositiveSteadyState Nstar →
      Nstar p = Real.exp (-Ebar p) := fun Nstar hN ↦
    Sbar.steadyState_product_eq_of_conservation_zero hdb_bar hEbar hp0_bar hN
  have hadapt : (∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) →
      Sbar.SatisfiesAdaptation f Ebar n p := fun hpers ↦
    Sbar.adaptation_of_persistence_and_response hdb_bar hm_bar hEbar hp_ne hp0_bar hsig
      (by rw [hEbar0, hf0]) hn_sol hn0 hresp_ex hpers
  exact ⟨p, Kbar, hKbar, Ebar, n, hp_ne, hdist, hdb_bar, hEbar, hEbar0, hn0, hn_sol, hn_pos,
    hn_uniq, hresp_ex, hprop2, hadapt⟩

/-- Dichotomy for connected detailed-balanced systems with an un-conserved product `p ≠ 0`:
either `S` responds and adapts at `p` under persistence, or a $\delta$-close perturbation does. -/
theorem prop_db_and_adaptation_dichotomy (hdb : S.SatisfiesDetailedBalance)
    (hconn : S.networkGraph.Connected) (hm : ∃ m ∈ S.conservationSpace, 0 < m 0)
    (hp : ∃ p : Fin N, p ≠ 0 ∧ ∀ m ∈ S.conservationSpace, m p = 0)
    {E₀ : Fin N → ℝ} (hE₀ : S.IsEnergy E₀)
    {f : ℝ → ℝ} (hf : IsAdmissibleSignal f) (hf0 : f 0 = Real.exp (-E₀ 0)) :
    (∃ (p : Fin N) (n : ℝ → Fin N → ℝ),
      p ≠ 0 ∧
      n 0 = (fun i ↦ Real.exp (-E₀ i)) ∧
      S.IsSignallingSolution f n ∧
      (∃ t > 0, n t p ≠ Real.exp (-E₀ p)) ∧
      (∀ Nstar : Fin N → ℝ, S.IsPositiveSteadyState Nstar → Nstar p = Real.exp (-E₀ p)) ∧
      ((∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) → S.SatisfiesAdaptation f E₀ n p)) ∨
    (∀ δ > 0, ∃ (p : Fin N) (Kbar : (Fin N → ℤ) → ℝ) (hKbar : ∀ R ∈ S.reactions, 0 < Kbar R)
      (Ebar : Fin N → ℝ) (n : ℝ → Fin N → ℝ),
      p ≠ 0 ∧
      S.rateDist S.rate Kbar < δ ∧
      (S.withRate Kbar hKbar).SatisfiesDetailedBalance ∧
      (S.withRate Kbar hKbar).IsEnergy Ebar ∧
      Ebar 0 = E₀ 0 ∧
      n 0 = (fun i ↦ Real.exp (-Ebar i)) ∧
      (S.withRate Kbar hKbar).IsSignallingSolution f n ∧
      (∃ t > 0, n t p ≠ Real.exp (-Ebar p)) ∧
      (∀ Nstar : Fin N → ℝ, (S.withRate Kbar hKbar).IsPositiveSteadyState Nstar →
        Nstar p = Real.exp (-Ebar p)) ∧
      ((∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) →
        (S.withRate Kbar hKbar).SatisfiesAdaptation f Ebar n p)) := by
  obtain ⟨p, hp_ne, hp0⟩ := hp
  set L : ℕ := S.networkGraph.dist 0 p with hLdef
  by_cases hc : S.responseCoeff E₀ L p ≠ 0
  · left
    have hsig : IsSignal f := ((isAdmissibleSignal_def f).mp hf).1
    obtain ⟨m, hm_mem, hm0⟩ := hm
    obtain ⟨n, hn0, hn_sol, _, _⟩ :=
      S.exists_unique_signallingSolution hdb ⟨m, hm_mem, hm0.ne'⟩ hsig
        (n₀ := fun i ↦ Real.exp (-E₀ i)) (fun _ ↦ Real.exp_pos _) hf0.symm
    have hp_layer : p ∈ S.distLayer L :=
      S.mem_distLayer_iff.mpr (hLdef ▸ (hconn 0 p).coe_dist_eq_edist.symm)
    obtain ⟨t, htIoc, hne⟩ :=
      S.exists_response_of_responseCoeff_ne_zero hdb hE₀ hf hf0 hn_sol hn0 hp_layer hc zero_lt_one
    have hresp_ex : ∃ t > 0, n t p ≠ Real.exp (-E₀ p) := ⟨t, htIoc.1, hne⟩
    refine ⟨p, n, hp_ne, hn0, hn_sol, hresp_ex,
      fun Nstar hN ↦ S.steadyState_product_eq_of_conservation_zero hdb hE₀ hp0 hN,
      fun hpers ↦ S.adaptation_of_persistence_and_response hdb ⟨m, hm_mem, hm0⟩ hE₀ hp_ne hp0 hsig
        hf0 hn_sol hn0 hresp_ex hpers⟩
  · right
    intro δ hδ
    obtain ⟨p', Kbar, hKbar, Ebar, n, hp', hdist, hdb', hEbar, hEbar0, hn0, hn_sol, _, _,
      hresp', hprop2', hadapt'⟩ :=
      S.prop_db_and_adaptation hdb hconn hm ⟨p, hp_ne, hp0⟩ hE₀ hf hf0 hδ
    exact ⟨p', Kbar, hKbar, Ebar, n, hp', hdist, hdb', hEbar, hEbar0, hn0, hn_sol, hresp',
      hprop2', hadapt'⟩

end PropDBAdaptation
end KineticSystem

/-! ## Gram Matrix $\mathcal{D}(\zeta)$ and Its Inverse Derivative -/

/-- The $j$-th column vector $m^{(j)} \in \mathbb{R}^d$ of a basis matrix $M$. -/
def colVec {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (j : Fin N) : Fin d → ℝ :=
  fun k ↦ M k j
theorem colVec_def {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (j : Fin N) :
    colVec M j = fun k ↦ M k j := by rfl
@[simp] theorem colVec_apply {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (j : Fin N) (k : Fin d) :
    colVec M j k = M k j := by rfl
/-- The weighted Gram matrix $\mathcal{D}(\zeta) = M \mathrm{diag}(\zeta) M^T$. -/
def gramMatrix {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (ζ : Fin N → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  M * Matrix.diagonal ζ * Mᵀ
theorem gramMatrix_def {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (ζ : Fin N → ℝ) :
    gramMatrix M ζ = M * Matrix.diagonal ζ * Mᵀ := by rfl
/-- Rank-one expansion $\mathcal{D}(\zeta) = \sum_{j=1}^N \zeta_j (m^{(j)} \otimes m^{(j)})$. -/
theorem gramMatrix_eq_sum_outer {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (ζ : Fin N → ℝ) :
    gramMatrix M ζ = ∑ j : Fin N, ζ j • Matrix.vecMulVec (colVec M j) (colVec M j) := by
  ext a b
  rw [gramMatrix, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, colVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring
/-- The weighted Gram matrix `gramMatrix M ζ` is symmetric. -/
theorem gramMatrix_isSymm {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (ζ : Fin N → ℝ) :
    (gramMatrix M ζ).IsSymm := by
  rw [Matrix.IsSymm, gramMatrix, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
/-- Whenever $M$ has full row rank (`Function.Injective Mᵀ.mulVec`) and $\zeta > 0$ pointwise,
the Gram matrix $\mathcal{D}(\zeta) = M \mathrm{diag}(\zeta) M^T$ is positive definite. -/
theorem gramMatrix_posDef {d N : ℕ} {M : Matrix (Fin d) (Fin N) ℝ}
    (hM : Function.Injective Mᵀ.mulVec) {ζ : Fin N → ℝ} (hζ : ∀ j, 0 < ζ j) :
    (gramMatrix M ζ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact gramMatrix_isSymm M ζ, fun x hx ↦ ?_⟩
  have hMx_ne : Mᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (hM (by simpa using h0))
  have hex : ∃ j : Fin N, (Mᵀ *ᵥ x) j ≠ 0 := by
    by_contra h
    push Not at h
    exact hMx_ne (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  have hquad : star x ⬝ᵥ gramMatrix M ζ *ᵥ x = ∑ j : Fin N, ζ j * ((Mᵀ *ᵥ x) j) ^ 2 := by
    simp only [star_trivial, gramMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  have hterm_pos : 0 < ζ j₀ * ((Mᵀ *ᵥ x) j₀) ^ 2 := mul_pos (hζ j₀) (sq_pos_of_ne_zero hj₀)
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hζ j).le (sq_nonneg _)) (Finset.mem_univ j₀))
/-- The determinant of `gramMatrix M ζ` is strictly positive when `Mᵀ.mulVec` is injective. -/
theorem gramMatrix_det_pos {d N : ℕ} {M : Matrix (Fin d) (Fin N) ℝ}
    (hM : Function.Injective Mᵀ.mulVec) {ζ : Fin N → ℝ} (hζ : ∀ j, 0 < ζ j) :
    0 < (gramMatrix M ζ).det :=
  (gramMatrix_posDef hM hζ).det_pos
/-- The determinant of `gramMatrix M ζ` is a unit when `Mᵀ.mulVec` is injective and `ζ > 0`. -/
theorem gramMatrix_isUnit_det {d N : ℕ} {M : Matrix (Fin d) (Fin N) ℝ}
    (hM : Function.Injective Mᵀ.mulVec) {ζ : Fin N → ℝ} (hζ : ∀ j, 0 < ζ j) :
    IsUnit (gramMatrix M ζ).det :=
  isUnit_iff_ne_zero.mpr (gramMatrix_det_pos hM hζ).ne'
/-- The inverse of `gramMatrix M ζ` is positive definite when `Mᵀ.mulVec` is injective. -/
theorem gramMatrix_inv_posDef {d N : ℕ} {M : Matrix (Fin d) (Fin N) ℝ}
    (hM : Function.Injective Mᵀ.mulVec) {ζ : Fin N → ℝ} (hζ : ∀ j, 0 < ζ j) :
    ((gramMatrix M ζ)⁻¹).PosDef := by
  have hpos := gramMatrix_posDef hM hζ
  have hunit := gramMatrix_isUnit_det hM hζ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hpos.isHermitian]
  · set y : Fin d → ℝ := (gramMatrix M ζ)⁻¹ *ᵥ x
    have hAy : gramMatrix M ζ *ᵥ y = x := by
      simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by rw [← hAy, hy0, Matrix.mulVec_zero])
    have heq : star x ⬝ᵥ (gramMatrix M ζ)⁻¹ *ᵥ x = star y ⬝ᵥ gramMatrix M ζ *ᵥ y := by
      calc star x ⬝ᵥ (gramMatrix M ζ)⁻¹ *ᵥ x
          = (gramMatrix M ζ *ᵥ y) ⬝ᵥ y := by rw [star_trivial, hAy]
        _ = y ⬝ᵥ gramMatrix M ζ *ᵥ y := dotProduct_comm _ _
        _ = star y ⬝ᵥ gramMatrix M ζ *ᵥ y := by rw [star_trivial]
    rw [heq]
    exact hpos.dotProduct_mulVec_pos hy_ne

/-- The inverse Gram bilinear form $\langle m^{(i)}, \mathcal{D}(\zeta)^{-1} m^{(k)} \rangle$. -/
noncomputable def gramInvForm {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (ζ : Fin N → ℝ)
    (i k : Fin N) : ℝ :=
  colVec M i ⬝ᵥ (gramMatrix M ζ)⁻¹ *ᵥ colVec M k

theorem gramInvForm_def {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (ζ : Fin N → ℝ) (i k : Fin N) :
    gramInvForm M ζ i k = colVec M i ⬝ᵥ (gramMatrix M ζ)⁻¹ *ᵥ colVec M k := by rfl

/-- Symmetry of the inverse Gram bilinear form:
$\langle m^{(i)}, \mathcal{D}(\zeta)^{-1} m^{(k)} \rangle =
\langle m^{(k)}, \mathcal{D}(\zeta)^{-1} m^{(i)} \rangle$. -/
theorem gramInvForm_symm {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (ζ : Fin N → ℝ) (i k : Fin N) :
    gramInvForm M ζ i k = gramInvForm M ζ k i := by
  have hsym : ((gramMatrix M ζ)⁻¹)ᵀ = (gramMatrix M ζ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramMatrix_isSymm M ζ]
  rw [gramInvForm_def, gramInvForm_def, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hsym, dotProduct_comm]

/-- Positivity on the diagonal: whenever $M$ has full row rank, $\zeta > 0$, and $m^{(i)} \neq 0$,
$\langle m^{(i)}, \mathcal{D}(\zeta)^{-1} m^{(i)} \rangle > 0$. -/
theorem gramInvForm_self_pos {d N : ℕ} {M : Matrix (Fin d) (Fin N) ℝ}
    (hM : Function.Injective Mᵀ.mulVec) {ζ : Fin N → ℝ} (hζ : ∀ j, 0 < ζ j)
    {i : Fin N} (hi : colVec M i ≠ 0) : 0 < gramInvForm M ζ i i := by
  simpa [gramInvForm_def, star_trivial] using
    (gramMatrix_inv_posDef hM hζ).dotProduct_mulVec_pos hi

private lemma gramMatrix_update_sub {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (ζ : Fin N → ℝ)
    (j : Fin N) (t : ℝ) :
    gramMatrix M (Function.update ζ j (ζ j + t)) - gramMatrix M ζ =
      t • Matrix.vecMulVec (colVec M j) (colVec M j) := by
  rw [gramMatrix_eq_sum_outer, gramMatrix_eq_sum_outer, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · rw [Function.update_self, ← sub_smul, add_sub_cancel_left]
  · intro r _ hr
    simp [Function.update_of_ne hr]
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma dotProduct_mul_vecMulVec_mul {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ)
    (u v w : Fin d → ℝ) :
    u ⬝ᵥ (P * Matrix.vecMulVec w w * Q) *ᵥ v = (u ⬝ᵥ P *ᵥ w) * (w ⬝ᵥ Q *ᵥ v) := by
  have hmv : Matrix.vecMulVec w w *ᵥ (Q *ᵥ v) = (w ⬝ᵥ Q *ᵥ v) • w := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul, mul_comm]

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => exact continuous_const (y := (0 : ℝ))
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => exact continuous_const (y := (1 : ℝ))
  | insert a s ha ih =>
    rw [show (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x from
      funext fun _ ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_sum_real {α ι : Type*} [TopologicalSpace α] {x₀ : α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction with
  | empty => exact continuousAt_const (y := (0 : ℝ))
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_det_matrix {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ a b, Continuous fun t ↦ A t a b) : Continuous fun t ↦ (A t).det := by
  simp_rw [Matrix.det_apply]
  refine continuous_finset_sum_real _ fun σ _ ↦ ?_
  have hp : Continuous fun t ↦ ∏ i : Fin d, A t (σ i) i :=
    continuous_finset_prod_real _ fun i _ ↦ hA (σ i) i
  have heq : (fun t ↦ Equiv.Perm.sign σ • ∏ i : Fin d, A t (σ i) i) =
      fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, A t (σ i) i :=
    funext fun t ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact continuous_const.mul hp

private lemma continuous_adjugate_matrix {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ a b, Continuous fun t ↦ A t a b) (a b : Fin d) :
    Continuous fun t ↦ (A t).adjugate a b := by
  simp_rw [Matrix.adjugate_apply]
  refine continuous_det_matrix fun r c ↦ ?_
  by_cases hrb : r = b
  · subst hrb
    simpa [Matrix.updateRow_self] using continuous_const
  · simpa [Matrix.updateRow_ne hrb] using hA r c

/-- Exact partial derivative of the inverse Gram bilinear form with respect to $\zeta_j$:
$\frac{\partial}{\partial \zeta_j} \langle m^{(i)}, \mathcal{D}(\zeta)^{-1} m^{(k)} \rangle =
-\langle m^{(i)}, \mathcal{D}(\zeta)^{-1} m^{(j)} \rangle
\langle m^{(j)}, \mathcal{D}(\zeta)^{-1} m^{(k)} \rangle$. -/
theorem hasDerivAt_gramInvForm {d N : ℕ} {M : Matrix (Fin d) (Fin N) ℝ}
    (hM : Function.Injective Mᵀ.mulVec) {ζ : Fin N → ℝ} (hζ : ∀ r, 0 < ζ r)
    (i j k : Fin N) :
    HasDerivAt (fun t ↦ gramInvForm M (Function.update ζ j (ζ j + t)) i k)
      (-(gramInvForm M ζ i j * gramInvForm M ζ j k)) 0 := by
  let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ gramMatrix M (Function.update ζ j (ζ j + t))
  have hA0 : A 0 = gramMatrix M ζ := by
    simp [A]
  have hA_diff : ∀ t : ℝ, A t - A 0 = t • Matrix.vecMulVec (colVec M j) (colVec M j) := fun t ↦ by
    rw [hA0]
    exact gramMatrix_update_sub M ζ j t
  have hA_cont : ∀ a b : Fin d, Continuous fun t ↦ A t a b := fun a b ↦ by
    have heq : (fun t ↦ A t a b) = fun t ↦ A 0 a b + t * (colVec M j a * colVec M j b) := by
      funext t
      have h := congrFun (congrFun (hA_diff t) a) b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at h
      linarith
    rw [heq]
    fun_prop
  have hdet_cont : Continuous fun t ↦ (A t).det := continuous_det_matrix hA_cont
  have hdet0_pos : 0 < (A 0).det := hA0 ▸ gramMatrix_det_pos hM hζ
  have hev_det : ∀ᶠ t in 𝓝 (0 : ℝ), (A t).det ≠ 0 :=
    (hdet_cont.continuousAt.tendsto.eventually_ne hdet0_pos.ne')
  have hinv_cont : ∀ a b : Fin d, ContinuousAt (fun t ↦ (A t)⁻¹ a b) 0 := fun a b ↦ by
    have heq : (fun t ↦ (A t)⁻¹ a b) = fun t ↦ ((A t).det)⁻¹ * (A t).adjugate a b := by
      funext t
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    exact (hdet_cont.continuousAt.inv₀ hdet0_pos.ne').mul
      (continuous_adjugate_matrix hA_cont a b).continuousAt
  have hform_cont : ContinuousAt (fun t ↦ colVec M i ⬝ᵥ (A t)⁻¹ *ᵥ colVec M j) 0 := by
    change ContinuousAt (fun t ↦ ∑ a : Fin d, colVec M i a * ∑ b : Fin d, (A t)⁻¹ a b *
      colVec M j b) 0
    refine continuousAt_finset_sum_real _ fun a _ ↦ continuousAt_const.mul ?_
    exact continuousAt_finset_sum_real _ fun b _ ↦ (hinv_cont a b).mul continuousAt_const
  rw [hasDerivAt_iff_tendsto_slope]
  have hev_slope :
      slope (fun t ↦ gramInvForm M (Function.update ζ j (ζ j + t)) i k) 0 =ᶠ[𝓝[≠] (0 : ℝ)]
        fun t ↦ -((colVec M i ⬝ᵥ (A t)⁻¹ *ᵥ colVec M j) *
          (colVec M j ⬝ᵥ (A 0)⁻¹ *ᵥ colVec M k)) := by
    filter_upwards [nhdsWithin_le_nhds hev_det, self_mem_nhdsWithin] with t hdet_ne ht_ne
    have ht0 : t ≠ 0 := ht_ne
    have hu0 : IsUnit (A 0).det := isUnit_iff_ne_zero.mpr hdet0_pos.ne'
    have hut : IsUnit (A t).det := isUnit_iff_ne_zero.mpr hdet_ne
    have hinv_sub : (A t)⁻¹ - (A 0)⁻¹ =
        -(t • ((A t)⁻¹ * Matrix.vecMulVec (colVec M j) (colVec M j) * (A 0)⁻¹)) := by
      have h1 : (A t)⁻¹ * (A t - A 0) * (A 0)⁻¹ = (A 0)⁻¹ - (A t)⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hut, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu0, Matrix.mul_one]
      have h2 : (A t)⁻¹ * (A t - A 0) * (A 0)⁻¹ =
          t • ((A t)⁻¹ * Matrix.vecMulVec (colVec M j) (colVec M j) * (A 0)⁻¹) := by
        rw [hA_diff t, Matrix.mul_smul, Matrix.smul_mul]
      have h3 : (A 0)⁻¹ - (A t)⁻¹ =
          t • ((A t)⁻¹ * Matrix.vecMulVec (colVec M j) (colVec M j) * (A 0)⁻¹) := h1.symm.trans h2
      rw [← neg_sub (A 0)⁻¹ (A t)⁻¹, h3]
    have hnum : gramInvForm M (Function.update ζ j (ζ j + t)) i k - gramInvForm M ζ i k =
        -t * ((colVec M i ⬝ᵥ (A t)⁻¹ *ᵥ colVec M j) *
          (colVec M j ⬝ᵥ (A 0)⁻¹ *ᵥ colVec M k)) := by
      have hsub_form : gramInvForm M (Function.update ζ j (ζ j + t)) i k - gramInvForm M ζ i k =
          colVec M i ⬝ᵥ ((A t)⁻¹ - (A 0)⁻¹) *ᵥ colVec M k := by
        simp only [gramInvForm_def, A, hA0, Matrix.sub_mulVec, dotProduct_sub]
      rw [hsub_form, hinv_sub, Matrix.neg_mulVec, dotProduct_neg, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct_mul_vecMulVec_mul]
      ring
    simp only [slope_def_field, add_zero, sub_zero, Function.update_eq_self]
    rw [hnum]
    field_simp [ht0]
  have hlim : Tendsto (fun t ↦ -((colVec M i ⬝ᵥ (A t)⁻¹ *ᵥ colVec M j) *
      (colVec M j ⬝ᵥ (A 0)⁻¹ *ᵥ colVec M k))) (𝓝[≠] (0 : ℝ))
      (𝓝 (-(gramInvForm M ζ i j * gramInvForm M ζ j k))) := by
    have h0 := (hform_cont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).mul_const (colVec M j ⬝ᵥ (A 0)⁻¹ *ᵥ colVec M k)
    simpa [hA0, gramInvForm_def] using h0.neg
  exact hlim.congr' hev_slope.symm

/-! ## Polynomial Nonvanishing, Equivalence Relation `~`, and $\mathcal{M}$-Connectivity -/

private lemma exists_eval_ne_zero_in_ball_of_poly_ne_zero :
    ∀ {N : ℕ} (P : MvPolynomial (Fin N) ℝ), P ≠ 0 →
      ∀ (ζ₀ : Fin N → ℝ) {δ : ℝ}, 0 < δ →
        ∃ z : Fin N → ℝ, (∀ i : Fin N, |z i - ζ₀ i| < δ) ∧ MvPolynomial.eval z P ≠ 0
  | 0, P, hP, _, _, _ => by
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    have hcoeff : P.coeff 0 ≠ 0 := by
      intro h0
      apply hP
      apply (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).injective
      rw [map_zero, MvPolynomial.isEmptyRingEquiv_eq_coeff_zero, h0]
    have heval : MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ) P = P.coeff 0 := by
      rw [← MvPolynomial.isEmptyRingEquiv_eq_coeff_zero (R := ℝ) (σ := Fin 0)]
      have hPeq : P = MvPolynomial.C (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0) P) := by
        rw [← MvPolynomial.isEmptyRingEquiv_symm_apply, RingEquiv.symm_apply_apply]
      conv_lhs => rw [hPeq, MvPolynomial.eval_C]
    rwa [heval]
  | N + 1, P, hP, ζ₀, δ, hδ => by
    set Q : Polynomial (MvPolynomial (Fin N) ℝ) := MvPolynomial.finSuccEquiv ℝ N P
    have hQ_ne : Q ≠ 0 := fun h0 ↦
      hP ((MvPolynomial.finSuccEquiv ℝ N).injective (by rw [map_zero]; exact h0))
    have hlead : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    obtain ⟨z', hz'_ball, hz'_ne⟩ := exists_eval_ne_zero_in_ball_of_poly_ne_zero
      (Q.coeff Q.natDegree) hlead (fun i ↦ ζ₀ i.succ) hδ
    set q : Polynomial ℝ := Polynomial.map (MvPolynomial.eval z') Q
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hc : q.coeff Q.natDegree = 0 := by simp [hq0]
      rw [Polynomial.coeff_map] at hc
      exact hz'_ne hc
    have hinf : (Set.Ioo (ζ₀ 0 - δ) (ζ₀ 0 + δ)).Infinite := Set.Ioo_infinite (by linarith)
    have hfin : {x : ℝ | q.IsRoot x}.Finite := by
      refine (q.roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
      simpa [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne] using hx
    obtain ⟨x₀, hx₀_Ioo, hx₀_nroot⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨Fin.cons x₀ z', fun i ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cons_zero]
        exact abs_lt.mpr ⟨by linarith [hx₀_Ioo.1], by linarith [hx₀_Ioo.2]⟩
      · simpa only [Fin.cons_succ] using hz'_ball j
    · rw [MvPolynomial.eval_eq_eval_mv_eval']
      exact hx₀_nroot

/-- Elementary multivariate polynomial nonvanishing: if $P \in \mathbb{R}[X_1, \dots, X_N]$ does
not vanish identically, then $P$ takes a nonzero value in every open $\ell^\infty$-ball around any
$\zeta_0 \in \mathbb{R}^N$. -/
theorem exists_eval_ne_zero_in_ball_of_ne_zero {N : ℕ} (P : MvPolynomial (Fin N) ℝ)
    (hP : ∃ z : Fin N → ℝ, MvPolynomial.eval z P ≠ 0) (ζ₀ : Fin N → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : Fin N → ℝ, (∀ i : Fin N, |z i - ζ₀ i| < δ) ∧ MvPolynomial.eval z P ≠ 0 := by
  have hPne : P ≠ 0 := by
    rintro rfl
    rcases hP with ⟨z, hz⟩
    simp at hz
  exact exists_eval_ne_zero_in_ball_of_poly_ne_zero P hPne ζ₀ hδ

/-- Polynomial Gram matrix $M \mathrm{diag}(X_1, \dots, X_N) M^T$ over
$\mathbb{R}[X_1, \dots, X_N]$. -/
noncomputable def gramMatrixPoly {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin N) ℝ) :=
  M.map MvPolynomial.C * Matrix.diagonal (fun j ↦ MvPolynomial.X j) * (M.map MvPolynomial.C)ᵀ

/-- Numerator polynomial $\langle m^{(i)}, \mathrm{adj}(\mathcal{D}(X)) m^{(k)} \rangle
\in \mathbb{R}[X_1, \dots, X_N]$ for the rational function $\langle m^{(i)}, \mathcal{D}(\zeta)^{-1}
m^{(k)} \rangle$. -/
noncomputable def gramAdjPoly {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (i k : Fin N) :
    MvPolynomial (Fin N) ℝ :=
  (fun r ↦ MvPolynomial.C (colVec M i r)) ⬝ᵥ
    (gramMatrixPoly M).adjugate *ᵥ (fun r ↦ MvPolynomial.C (colVec M k r))

theorem gramAdjPoly_def {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (i k : Fin N) :
    gramAdjPoly M i k = (fun r ↦ MvPolynomial.C (colVec M i r)) ⬝ᵥ
      (gramMatrixPoly M).adjugate *ᵥ (fun r ↦ MvPolynomial.C (colVec M k r)) := by rfl

private lemma mapMatrix_eval_gramMatrixPoly {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ)
    (ζ : Fin N → ℝ) :
    (MvPolynomial.eval ζ).mapMatrix (gramMatrixPoly M) = gramMatrix M ζ := by
  ext a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, gramMatrixPoly, gramMatrix,
    Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- Evaluation of `gramAdjPoly M i k` at $\zeta$ equals
$\langle m^{(i)}, \mathrm{adj}(\mathcal{D}(\zeta)) m^{(k)} \rangle$. -/
theorem eval_gramAdjPoly {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (ζ : Fin N → ℝ)
    (i k : Fin N) :
    MvPolynomial.eval ζ (gramAdjPoly M i k) =
      colVec M i ⬝ᵥ (gramMatrix M ζ).adjugate *ᵥ colVec M k := by
  rw [gramAdjPoly_def]
  have hadj : ∀ a b : Fin d,
      MvPolynomial.eval ζ ((gramMatrixPoly M).adjugate a b) = (gramMatrix M ζ).adjugate a b := by
    intro a b
    have h := congrFun (congrFun
      (((MvPolynomial.eval ζ).map_adjugate (gramMatrixPoly M)).trans
        (by rw [mapMatrix_eval_gramMatrixPoly])) a) b
    simpa [RingHom.mapMatrix_apply] using h
  simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, MvPolynomial.eval_C, hadj]

/-- Rational representation $\langle m^{(i)}, \mathcal{D}(\zeta)^{-1} m^{(k)} \rangle =
\mathrm{gramAdjPoly}_{i, k}(\zeta) / \det \mathcal{D}(\zeta)$. -/
theorem gramInvForm_eq_eval_gramAdjPoly_div_det {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ)
    (ζ : Fin N → ℝ) (i k : Fin N) :
    gramInvForm M ζ i k = MvPolynomial.eval ζ (gramAdjPoly M i k) / (gramMatrix M ζ).det := by
  rw [gramInvForm_def, eval_gramAdjPoly, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

/-- Density dichotomy: if $\langle m^{(i)}, \mathcal{D}(\zeta)^{-1} m^{(k)} \rangle \neq 0$ at
some positive $\zeta$, then it is nonzero at arbitrarily close positive points $z$ to any
$\zeta_0 \in \mathbb{R}_+^N$. -/
theorem gramInvForm_dense_of_exists_ne_zero {d N : ℕ} {M : Matrix (Fin d) (Fin N) ℝ}
    (hM : Function.Injective Mᵀ.mulVec) {i k : Fin N}
    (hex : ∃ ζ : Fin N → ℝ, (∀ r, 0 < ζ r) ∧ gramInvForm M ζ i k ≠ 0)
    (ζ₀ : Fin N → ℝ) (hζ₀ : ∀ r, 0 < ζ₀ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : Fin N → ℝ, (∀ r, 0 < z r) ∧ (∀ r, |z r - ζ₀ r| < δ) ∧ gramInvForm M z i k ≠ 0 := by
  obtain ⟨ζ, _, hne⟩ := hex
  have hP : ∃ z, MvPolynomial.eval z (gramAdjPoly M i k) ≠ 0 := by
    refine ⟨ζ, fun h0 ↦ hne ?_⟩
    rw [gramInvForm_eq_eval_gramAdjPoly_div_det, h0, zero_div]
  have hNne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let m0 : ℝ := (Finset.univ.image ζ₀).min' (hNne.image ζ₀)
  have hm0_pos : 0 < m0 := by
    rcases Finset.mem_image.mp (Finset.min'_mem _ (hNne.image ζ₀)) with ⟨r₀, _, hr₀⟩
    dsimp only [m0]
    rw [← hr₀]
    exact hζ₀ r₀
  let δ' : ℝ := min δ (m0 / 2)
  have hδ' : 0 < δ' := lt_min hδ (half_pos hm0_pos)
  obtain ⟨z, hz_ball, hz_poly⟩ :=
    exists_eval_ne_zero_in_ball_of_ne_zero (gramAdjPoly M i k) hP ζ₀ hδ'
  have hz_pos : ∀ r, 0 < z r := fun r ↦ by
    have hm0_le : m0 ≤ ζ₀ r := Finset.min'_le _ _ (Finset.mem_image_of_mem ζ₀ (Finset.mem_univ r))
    have hlt : |z r - ζ₀ r| < m0 / 2 := (hz_ball r).trans_le (min_le_right _ _)
    linarith [(abs_lt.mp hlt).1]
  refine ⟨z, hz_pos, fun r ↦ (hz_ball r).trans_le (min_le_left _ _), ?_⟩
  rw [gramInvForm_eq_eval_gramAdjPoly_div_det]
  exact div_ne_zero hz_poly (gramMatrix_det_pos hM hz_pos).ne'

/-- Equivalence relation on species defined by existence of a strictly positive $\zeta$ with
$\langle m^{(i)}, \mathcal{D}(\zeta)^{-1} m^{(j)} \rangle \neq 0$. -/
def gramRel {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (i j : Fin N) : Prop :=
  ∃ ζ : Fin N → ℝ, (∀ r, 0 < ζ r) ∧ gramInvForm M ζ i j ≠ 0

theorem gramRel_def {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (i j : Fin N) :
    gramRel M i j ↔ ∃ ζ : Fin N → ℝ, (∀ r, 0 < ζ r) ∧ gramInvForm M ζ i j ≠ 0 := Iff.rfl

/-- Reflexivity of `gramRel M` when `Mᵀ.mulVec` is injective and `colVec M i ≠ 0`. -/
theorem gramRel_refl {d N : ℕ} {M : Matrix (Fin d) (Fin N) ℝ}
    (hM : Function.Injective Mᵀ.mulVec) {i : Fin N} (hi : colVec M i ≠ 0) :
    gramRel M i i :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, (gramInvForm_self_pos hM (fun _ ↦ zero_lt_one) hi).ne'⟩

/-- Symmetry of `gramRel M`. -/
theorem gramRel_symm {d N : ℕ} {M : Matrix (Fin d) (Fin N) ℝ} {i j : Fin N}
    (h : gramRel M i j) : gramRel M j i := by
  obtain ⟨ζ, hζ, hne⟩ := h
  exact ⟨ζ, hζ, by rwa [gramInvForm_symm]⟩

/-- Transitivity of `gramRel M` when `Mᵀ.mulVec` is injective. -/
theorem gramRel_trans {d N : ℕ} {M : Matrix (Fin d) (Fin N) ℝ}
    (hM : Function.Injective Mᵀ.mulVec) {i j k : Fin N}
    (hij : gramRel M i j) (hjk : gramRel M j k) : gramRel M i k := by
  obtain ⟨ζ₁, _, hne₁⟩ := hij
  obtain ⟨ζ₂, _, hne₂⟩ := hjk
  have hP₁ : gramAdjPoly M i j ≠ 0 := by
    rintro h0
    rw [gramInvForm_eq_eval_gramAdjPoly_div_det, h0, map_zero, zero_div] at hne₁
    exact hne₁ rfl
  have hP₂ : gramAdjPoly M j k ≠ 0 := by
    rintro h0
    rw [gramInvForm_eq_eval_gramAdjPoly_div_det, h0, map_zero, zero_div] at hne₂
    exact hne₂ rfl
  have hprod_ne : gramAdjPoly M i j * gramAdjPoly M j k ≠ 0 := mul_ne_zero hP₁ hP₂
  obtain ⟨z, hz_ball, hz_prod⟩ := exists_eval_ne_zero_in_ball_of_poly_ne_zero _ hprod_ne
    (fun _ ↦ 1) (by norm_num : (0 : ℝ) < 1 / 2)
  have hz_pos : ∀ r, 0 < z r := fun r ↦ by linarith [(abs_lt.mp (hz_ball r)).1]
  rw [map_mul] at hz_prod
  have hzij : gramInvForm M z i j ≠ 0 := by
    rw [gramInvForm_eq_eval_gramAdjPoly_div_det]
    exact div_ne_zero (left_ne_zero_of_mul hz_prod) (gramMatrix_det_pos hM hz_pos).ne'
  have hzjk : gramInvForm M z j k ≠ 0 := by
    rw [gramInvForm_eq_eval_gramAdjPoly_div_det]
    exact div_ne_zero (right_ne_zero_of_mul hz_prod) (gramMatrix_det_pos hM hz_pos).ne'
  by_cases hzik : gramInvForm M z i k ≠ 0
  · exact ⟨z, hz_pos, hzik⟩
  · push Not at hzik
    have hderiv := hasDerivAt_gramInvForm hM hz_pos i j k
    have hc_ne : -(gramInvForm M z i j * gramInvForm M z j k) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hzij hzjk)
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).eventually_ne hc_ne
    have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < z j :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (hz_pos j) |> Filter.mem_of_superset <|
        fun t ht ↦ by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    obtain ⟨t, ht_ne_slope, ht_small⟩ := (hslope.and hsmall).exists
    refine ⟨Function.update z j (z j + t), fun r ↦ ?_, fun h0 ↦ ht_ne_slope ?_⟩
    · by_cases hr : r = j
      · subst hr; simp only [Function.update_self]; linarith [(abs_lt.mp ht_small).1]
      · rw [Function.update_of_ne hr]; exact hz_pos r
    · simp [slope_def_field, h0, hzik]

/-- Whenever $M$ has full row rank and every column $m^{(i)}$ is nonzero, `gramRel M` is an
equivalence relation on $\mathrm{Fin}\,N$. -/
theorem gramRel_equivalence {d N : ℕ} {M : Matrix (Fin d) (Fin N) ℝ}
    (hM : Function.Injective Mᵀ.mulVec) (hcol : ∀ i : Fin N, colVec M i ≠ 0) :
    Equivalence (gramRel M) :=
  ⟨fun i ↦ gramRel_refl hM (hcol i), fun h ↦ gramRel_symm h, fun h₁ h₂ ↦ gramRel_trans hM h₁ h₂⟩

namespace KineticSystem

/-- Construct a conservation-law basis matrix $M \in \mathbb{R}^{d \times N}$ ($d =
\dim \mathcal{M}$) for any conservative kinetic system. -/
theorem exists_basisMatrix_of_isConservative {N : ℕ} (S : KineticSystem N)
    (hcons : S.IsConservative) :
    ∃ M : Matrix (Fin (Module.finrank ℝ S.conservationSpace)) (Fin N) ℝ,
      Function.Injective Mᵀ.mulVec ∧
      (∀ k, M k ∈ S.conservationSpace) ∧
      (∀ m ∈ S.conservationSpace, ∃ c, m = Mᵀ *ᵥ c) ∧
      (∀ j : Fin N, colVec M j ≠ 0) := by
  obtain ⟨b, _⟩ := S.exists_basis_extremeRays_of_isConservative hcons
  let M : Matrix (Fin (Module.finrank ℝ S.conservationSpace)) (Fin N) ℝ :=
    Matrix.of fun k j ↦ (b k : Fin N → ℝ) j
  have hM_mulVec : ∀ c, Mᵀ *ᵥ c = ∑ k, c k • (b k : Fin N → ℝ) := fun c ↦ by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hM_li : Function.Injective Mᵀ.mulVec := by
    intro c₁ c₂ hEq
    have hdiff : Mᵀ *ᵥ (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
    rw [hM_mulVec] at hdiff
    have hsum_sub : (∑ k, (c₁ - c₂) k • b k : S.conservationSpace) = 0 :=
      Subtype.ext (by simpa using hdiff)
    have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent (c₁ - c₂) hsum_sub
    exact funext fun k ↦ sub_eq_zero.mp (hcoeff k)
  have hM_mem : ∀ k, M k ∈ S.conservationSpace := fun k ↦ (b k).2
  have hM_span : ∀ m ∈ S.conservationSpace, ∃ c, m = Mᵀ *ᵥ c := fun m hm ↦ by
    refine ⟨fun k ↦ b.repr ⟨m, hm⟩ k, ?_⟩
    rw [hM_mulVec]
    have hsum : (∑ k, (b.repr ⟨m, hm⟩) k • b k : S.conservationSpace).1 = m :=
      congrArg Subtype.val (b.sum_repr ⟨m, hm⟩)
    calc m = S.conservationSpace.subtype (∑ k, (b.repr ⟨m, hm⟩) k • b k) := hsum.symm
      _ = ∑ k, (b.repr ⟨m, hm⟩) k • (b k : Fin N → ℝ) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  have hcol : ∀ j : Fin N, colVec M j ≠ 0 := fun j hj0 ↦ by
    obtain ⟨m₀, hm₀_mem, hm₀_pos⟩ := (S.isConservative_def).mp hcons
    obtain ⟨c, hc⟩ := hM_span m₀ hm₀_mem
    have h0 : m₀ j = 0 := by
      rw [hc]
      change (∑ k, M k j * c k) = 0
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := congrFun hj0 k
      simp only [colVec_apply, Pi.zero_apply] at hk
      rw [hk, zero_mul]
    linarith [hm₀_pos j]
  exact ⟨M, hM_li, hM_mem, hM_span, hcol⟩

/-- Equivalence-class collapse under $\mathcal{M}$-connectivity: in a conservative, graph
$\mathcal{M}$-connected kinetic system, every pair of species $i, j$ satisfies `gramRel M i j` for
any conservation-law basis matrix $M$. -/
theorem gramRel_of_isGraphMConnected {N d : ℕ} (S : KineticSystem N)
    (hcons : S.IsConservative) (hMconn : S.IsGraphMConnected)
    {M : Matrix (Fin d) (Fin N) ℝ} (hM_li : Function.Injective Mᵀ.mulVec)
    (hM_mem : ∀ k : Fin d, M k ∈ S.conservationSpace)
    (hM_span : ∀ m ∈ S.conservationSpace, ∃ c : Fin d → ℝ, m = Mᵀ *ᵥ c) :
    ∀ i j : Fin N, gramRel M i j := by
  have hcol : ∀ j : Fin N, colVec M j ≠ 0 := fun j hj0 ↦ by
    obtain ⟨m₀, hm₀_mem, hm₀_pos⟩ := (S.isConservative_def).mp hcons
    obtain ⟨c, hc⟩ := hM_span m₀ hm₀_mem
    have h0 : m₀ j = 0 := by
      rw [hc]
      change (∑ k, M k j * c k) = 0
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := congrFun hj0 k
      simp only [colVec_apply, Pi.zero_apply] at hk
      rw [hk, zero_mul]
    linarith [hm₀_pos j]
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, j₀, hnot_rel⟩ := hnot
  let A : Set (Fin N) := {j : Fin N | gramRel M i₀ j}
  have hA : A.Nonempty := ⟨i₀, gramRel_refl hM_li (hcol i₀)⟩
  have hAc : Aᶜ.Nonempty := ⟨j₀, hnot_rel⟩
  let ζ : Fin N → ℝ := fun _ ↦ 1
  have hζ : ∀ r, 0 < ζ r := fun _ ↦ zero_lt_one
  let Dinv : Matrix (Fin d) (Fin d) ℝ := (gramMatrix M ζ)⁻¹
  have hDinv_pos : Dinv.PosDef := gramMatrix_inv_posDef hM_li hζ
  have horth_ab : ∀ a ∈ A, ∀ b ∈ Aᶜ, colVec M a ⬝ᵥ Dinv *ᵥ colVec M b = 0 := by
    intro a ha b hb
    by_contra hne
    exact hb (gramRel_trans hM_li ha ⟨ζ, hζ, hne⟩)
  let VA : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (colVec M '' A)
  let VB : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (colVec M '' Aᶜ)
  have horth_sub : ∀ u ∈ VA, ∀ v ∈ VB, u ⬝ᵥ Dinv *ᵥ v = 0 := by
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦ ∀ v ∈ VB, u ⬝ᵥ Dinv *ᵥ v = 0)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩ v hv
      refine Submodule.span_induction (p := fun v _ ↦ colVec M a ⬝ᵥ Dinv *ᵥ v = 0)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, hb, rfl⟩; exact horth_ab a ha b hb
      · simp
      · intro x y _ _ hx hy; rw [Matrix.mulVec_add, dotProduct_add, hx, hy, add_zero]
      · intro c x _ hx; rw [Matrix.mulVec_smul, dotProduct_smul, hx, smul_zero]
    · intro v _; simp
    · intro x y _ _ hx hy v hv; rw [add_dotProduct, hx v hv, hy v hv, add_zero]
    · intro c x _ hx v hv; rw [smul_dotProduct, hx v hv, smul_zero]
  have hdisj : VA ⊓ VB = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hpos : 0 < v ⬝ᵥ Dinv *ᵥ v := by
      simpa [star_trivial] using hDinv_pos.dotProduct_mulVec_pos hv0
    linarith [horth_sub v hv.1 v hv.2]
  classical
  have hrow_split : ∀ k : Fin d, A.indicator (M k) ∈ S.conservationSpace := by
    intro k
    rw [S.mem_conservationSpace_iff]
    intro R hR
    have htot : ∑ j : Fin N, (R j : ℝ) • colVec M j = 0 := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, colVec_apply, smul_eq_mul, Pi.zero_apply]
      have hm := (S.mem_conservationSpace_iff.mp (hM_mem r)) R hR
      simp only [dotProduct] at hm
      rw [← hm]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    let u : Fin d → ℝ := ∑ j ∈ Finset.univ.filter (· ∈ A), (R j : ℝ) • colVec M j
    let w : Fin d → ℝ := ∑ j ∈ Finset.univ.filter (· ∉ A), (R j : ℝ) • colVec M j
    have huVA : u ∈ VA := Submodule.sum_mem VA fun j hj ↦
      Submodule.smul_mem VA _ (Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)
    have hwVB : w ∈ VB := Submodule.sum_mem VB fun j hj ↦
      Submodule.smul_mem VB _ (Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)
    have huw : u + w = 0 := by
      simpa [u, w, Finset.sum_filter_add_sum_filter_not] using htot
    have hu0 : u = 0 := by
      have hmem : u ∈ VA ⊓ VB := ⟨huVA, (eq_neg_of_add_eq_zero_left huw) ▸ VB.neg_mem hwVB⟩
      rwa [hdisj, Submodule.mem_bot] at hmem
    have huk := congrFun hu0 k
    simp only [u, Finset.sum_apply, Pi.smul_apply, colVec_apply, smul_eq_mul, Pi.zero_apply] at huk
    simp only [dotProduct]
    rw [← huk, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ A
    · rw [Set.indicator_of_mem hj, ite_eq_left hj, mul_comm]
    · rw [Set.indicator_of_notMem hj, ite_eq_right hj, zero_mul]
  have hsplit : ∀ m ∈ S.conservationSpace, A.indicator m ∈ S.conservationSpace := by
    intro m hm
    obtain ⟨c, rfl⟩ := hM_span m hm
    have hind : A.indicator (Mᵀ *ᵥ c) = ∑ k : Fin d, c k • A.indicator (M k) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j ∈ A
      · simp only [Set.indicator_of_mem hj, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      · simp [Set.indicator_of_notMem hj]
    rw [hind]
    exact Submodule.sum_mem S.conservationSpace fun k _ ↦
      S.conservationSpace.smul_mem (c k) (hrow_split k)
  exact S.not_isGraphMConnected_of_conservation_split hA hAc hsplit hMconn

end KineticSystem

/-! ## Inverse Function Theorem Obstruction in Closed Systems -/

namespace KineticSystem

section NoAdaptationClosed

variable {N : ℕ} [NeZero N] (S : KineticSystem N)

omit [NeZero N] in
private lemma hasStrictFDerivAt_psi {d : ℕ} (M : Matrix (Fin d) (Fin N) ℝ) (Ebar : Fin N → ℝ) :
    let z : Fin N → ℝ := fun i ↦ Real.exp (-Ebar i)
    HasStrictFDerivAt
      (fun η : Fin d → ℝ ↦ M *ᵥ fun i ↦ Real.exp (-(Ebar i + (Mᵀ *ᵥ η) i)) - Real.exp (-Ebar i))
      ((-(gramMatrix M z)).mulVecLin.toContinuousLinearMap) 0 := by
  intro z
  let L_M : (Fin N → ℝ) →L[ℝ] (Fin d → ℝ) := M.mulVecLin.toContinuousLinearMap
  let L_Mt : (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) := Mᵀ.mulVecLin.toContinuousLinearMap
  let g : (Fin d → ℝ) → (Fin N → ℝ) :=
    fun η i ↦ Real.exp (-(Ebar i + (Mᵀ *ᵥ η) i)) - Real.exp (-Ebar i)
  let Dg : (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ (-z i) • ((ContinuousLinearMap.proj (R := ℝ) i).comp L_Mt)
  have hg : HasStrictFDerivAt g Dg 0 := by
    rw [hasStrictFDerivAt_pi]; intro i
    let lin_i : (Fin d → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) i).comp L_Mt
    have hlin_eq : (fun η : Fin d → ℝ ↦ (Mᵀ *ᵥ η) i) = lin_i := funext fun _ ↦ rfl
    have hlin : HasStrictFDerivAt (fun η : Fin d → ℝ ↦ -(Ebar i + (Mᵀ *ᵥ η) i)) (-lin_i) 0 := by
      have h1 : HasStrictFDerivAt (fun η : Fin d → ℝ ↦ (Mᵀ *ᵥ η) i) lin_i 0 :=
        hlin_eq ▸ lin_i.hasStrictFDerivAt (x := (0 : Fin d → ℝ))
      simpa using ((hasStrictFDerivAt_const (Ebar i) (0 : Fin d → ℝ)).fun_add h1).fun_neg
    have hexp : HasStrictDerivAt Real.exp (Real.exp (-Ebar i))
        (-(Ebar i + (Mᵀ *ᵥ (0 : Fin d → ℝ)) i)) := by
      simpa using Real.hasStrictDerivAt_exp (-Ebar i)
    have hcomp :=
      (hexp.comp_hasStrictFDerivAt (0 : Fin d → ℝ) hlin).sub_const (Real.exp (-Ebar i))
    have hder_eq : Real.exp (-Ebar i) • (-lin_i) =
        (-z i) • ((ContinuousLinearMap.proj (R := ℝ) i).comp L_Mt) := by
      ext v; simp [lin_i, z]
    rwa [hder_eq] at hcomp
  have hfull := L_M.hasStrictFDerivAt.comp (0 : Fin d → ℝ) hg
  have hf_eq : (fun η : Fin d → ℝ ↦
      M *ᵥ fun i ↦ Real.exp (-(Ebar i + (Mᵀ *ᵥ η) i)) - Real.exp (-Ebar i)) =
      fun x ↦ L_M (g x) := funext fun _ ↦ rfl
  have hd_eq : (-(gramMatrix M z)).mulVecLin.toContinuousLinearMap = L_M.comp Dg := by
    ext v k
    change (-(M * Matrix.diagonal z * Mᵀ) *ᵥ v) k = (M *ᵥ Dg v) k
    rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    change -(∑ i, M k i * (Matrix.diagonal z *ᵥ (Mᵀ *ᵥ v)) i) = ∑ i, M k i * Dg v i
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_diagonal]
    simp only [Dg, ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, L_Mt, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, smul_eq_mul]
    ring
  rw [hf_eq, hd_eq]; exact hfull

omit [NeZero N] in
private lemma psi_linearEquiv {d : ℕ} {M : Matrix (Fin d) (Fin N) ℝ}
    (hM : Function.Injective Mᵀ.mulVec) {z : Fin N → ℝ} (hz : ∀ i, 0 < z i) :
    ∃ e : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ),
      (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) =
        (-(gramMatrix M z)).mulVecLin.toContinuousLinearMap ∧
      ∀ v, e.symm v = -((gramMatrix M z)⁻¹ *ᵥ v) := by
  have hu := gramMatrix_isUnit_det hM hz
  let leq : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toLinearMap := (-(gramMatrix M z)).mulVecLin
      invFun := fun v ↦ -((gramMatrix M z)⁻¹ *ᵥ v)
      left_inv := fun v ↦ by
        change -((gramMatrix M z)⁻¹ *ᵥ (-(gramMatrix M z) *ᵥ v)) = v
        rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change -(gramMatrix M z) *ᵥ (-((gramMatrix M z)⁻¹ *ᵥ v)) = v
        rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] }
  exact ⟨leq.toContinuousLinearEquiv, by ext v k; rfl, fun _ ↦ rfl⟩

/-- Inverse-function sensitivity obstruction to adaptation: if `S` is detailed-balanced and
conservative with basis matrix `M` of $\mathcal{M}$ and energy $\overline{E}$ satisfying
$\langle m^{(0)}, \mathcal{D}(e^{-\overline{E}})^{-1} m^{(p)} \rangle \neq 0$, then there
exists $\varepsilon > 0$ such that for every limiting signal $\overline{n}_1 \in
(e^{-\overline{E}(0)} - \varepsilon, e^{-\overline{E}(0)} + \varepsilon) \setminus
\{e^{-\overline{E}(0)}\}$, no signal converging to $\overline{n}_1$ can adapt at $p$. -/
theorem no_adaptation_of_gramInvForm_ne_zero {d : ℕ}
    (hdb : S.SatisfiesDetailedBalance) (hcons : S.IsConservative)
    {M : Matrix (Fin d) (Fin N) ℝ} (hM_li : Function.Injective Mᵀ.mulVec)
    (hM_mem : ∀ k : Fin d, M k ∈ S.conservationSpace)
    (hM_span : ∀ m ∈ S.conservationSpace, ∃ c : Fin d → ℝ, m = Mᵀ *ᵥ c)
    {Ebar : Fin N → ℝ} (hEbar : S.IsEnergy Ebar) {p : Fin N}
    (hgram : gramInvForm M (fun i ↦ Real.exp (-Ebar i)) 0 p ≠ 0) :
    ∃ ε > 0, ∀ nbar ∈ Set.Ioo (Real.exp (-Ebar 0) - ε) (Real.exp (-Ebar 0) + ε),
      nbar ≠ Real.exp (-Ebar 0) →
      ∀ (f : ℝ → ℝ) (n : ℝ → Fin N → ℝ),
        IsSignal f → f 0 = Real.exp (-Ebar 0) → Tendsto f atTop (𝓝 nbar) →
        ¬ S.SatisfiesAdaptation f Ebar n p := by
  let z : Fin N → ℝ := fun i ↦ Real.exp (-Ebar i)
  have hz : ∀ i, 0 < z i := fun i ↦ Real.exp_pos _
  have hcol0 : colVec M 0 ≠ 0 := fun h0 ↦ by
    obtain ⟨m₀, hm₀_mem, hm₀_pos⟩ := (S.isConservative_def).mp hcons
    obtain ⟨c, hc⟩ := hM_span m₀ hm₀_mem
    have : m₀ 0 = 0 := by
      rw [hc]; change ∑ k, M k 0 * c k = 0
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := congrFun h0 k
      simp only [colVec_apply, Pi.zero_apply] at hk; rw [hk, zero_mul]
    linarith [hm₀_pos 0]
  let Ψ : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun η ↦ M *ᵥ fun i ↦ Real.exp (-(Ebar i + (Mᵀ *ᵥ η) i)) - Real.exp (-Ebar i)
  have hΨ0 : Ψ 0 = 0 := by ext k; simp [Ψ, Matrix.mulVec, dotProduct]
  obtain ⟨e, he_coe, he_symm⟩ := psi_linearEquiv hM_li hz
  have hΨ_strict : HasStrictFDerivAt Ψ (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) 0 :=
    he_coe.symm ▸ hasStrictFDerivAt_psi M Ebar
  let φ := hΨ_strict.toOpenPartialHomeomorph Ψ
  let Ψ_inv : (Fin d → ℝ) → (Fin d → ℝ) := hΨ_strict.localInverse Ψ e 0
  let η : ℝ → (Fin d → ℝ) := fun J ↦ Ψ_inv (J • colVec M 0)
  have hη0 : η 0 = 0 := by
    calc η 0 = Ψ_inv (0 : Fin d → ℝ) := by simp [η]
      _ = Ψ_inv (Ψ 0) := by rw [hΨ0]
      _ = 0 := hΨ_strict.localInverse_apply_image
  have h0_target : (0 : Fin d → ℝ) ∈ φ.target :=
    hΨ0 ▸ hΨ_strict.image_mem_toOpenPartialHomeomorph_target
  have hJ_cont : Continuous fun J : ℝ ↦ J • colVec M 0 := continuous_id.smul continuous_const
  have hU_mem : (fun J : ℝ ↦ J • colVec M 0) ⁻¹' φ.target ∈ 𝓝 (0 : ℝ) :=
    hJ_cont.continuousAt.preimage_mem_nhds (by simpa using φ.open_target.mem_nhds h0_target)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU_mem
  let r₁' : ℝ := r₁ / 2
  have hr₁'_pos : 0 < r₁' := half_pos hr₁_pos
  have hIcc_target : ∀ J ∈ Set.Icc (-r₁') r₁', J • colVec M 0 ∈ φ.target := fun J hJ ↦
    hr₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      dsimp only [r₁'] at hJ
      exact ⟨by linarith [hJ.1], by linarith [hJ.2]⟩)
  have hη_contOn : ContinuousOn η (Set.Icc (-r₁') r₁') := by
    have hinv_contOn : ContinuousOn Ψ_inv φ.target := by
      rw [show Ψ_inv = φ.symm from hΨ_strict.localInverse_def]
      exact φ.continuousOn_symm
    exact hinv_contOn.comp hJ_cont.continuousOn fun J hJ ↦ hIcc_target J hJ
  have hΨ_right : ∀ J ∈ Set.Icc (-r₁') r₁', Ψ (η J) = J • colVec M 0 := fun J hJ ↦ by
    have h1 := φ.right_inv (hIcc_target J hJ)
    simpa [η, Ψ_inv, hΨ_strict.localInverse_def, φ,
      hΨ_strict.toOpenPartialHomeomorph_coe] using h1
  have hη_deriv : HasDerivAt η (-((gramMatrix M z)⁻¹ *ᵥ colVec M 0)) 0 := by
    have hline : HasDerivAt (fun J : ℝ ↦ J • colVec M 0) (colVec M 0) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (colVec M 0)
    have hinv_fd : HasFDerivAt Ψ_inv (e.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
        ((0 : ℝ) • colVec M 0) := by
      simpa [hΨ0] using hΨ_strict.to_localInverse.hasFDerivAt
    have hcomp := hinv_fd.comp_hasDerivAt (0 : ℝ) hline
    have hcomp_eq : (Ψ_inv ∘ fun J : ℝ ↦ J • colVec M 0) = η := funext fun _ ↦ rfl
    rw [hcomp_eq, ContinuousLinearEquiv.coe_coe, he_symm] at hcomp
    exact hcomp
  have hcurve_deriv : ∀ q : Fin N,
      HasDerivAt (fun J : ℝ ↦ Real.exp (-(Ebar q + (Mᵀ *ᵥ η J) q)))
        (z q * gramInvForm M z q 0) 0 := fun q ↦ by
    let proj_q : (Fin d → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) q).comp Mᵀ.mulVecLin.toContinuousLinearMap
    have h1 : HasDerivAt (fun J : ℝ ↦ (Mᵀ *ᵥ η J) q)
        ((Mᵀ *ᵥ (-((gramMatrix M z)⁻¹ *ᵥ colVec M 0))) q) 0 := by
      have hc := proj_q.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hη_deriv
      have hf : (proj_q ∘ η) = fun J : ℝ ↦ (Mᵀ *ᵥ η J) q := funext fun _ ↦ rfl
      have hd : proj_q (-((gramMatrix M z)⁻¹ *ᵥ colVec M 0)) =
          (Mᵀ *ᵥ (-((gramMatrix M z)⁻¹ *ᵥ colVec M 0))) q := rfl
      rwa [hf, hd] at hc
    have h2 : HasDerivAt (fun J : ℝ ↦ -(Ebar q + (Mᵀ *ᵥ η J) q))
        (-((Mᵀ *ᵥ (-((gramMatrix M z)⁻¹ *ᵥ colVec M 0))) q)) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (Ebar q)).fun_add h1).fun_neg
    have h3 := h2.exp
    have hval0 : -(Ebar q + (Mᵀ *ᵥ η 0) q) = -Ebar q := by simp [hη0]
    have hder : -((Mᵀ *ᵥ (-((gramMatrix M z)⁻¹ *ᵥ colVec M 0))) q) = gramInvForm M z q 0 := by
      rw [Matrix.mulVec_neg, Pi.neg_apply, neg_neg]
      rfl
    rw [hval0, hder] at h3
    exact h3
  let sigCurve : ℝ → ℝ := fun J ↦ Real.exp (-(Ebar 0 + (Mᵀ *ᵥ η J) 0))
  let prodCurve : ℝ → ℝ := fun J ↦ Real.exp (-(Ebar p + (Mᵀ *ᵥ η J) p))
  have hsig0 : sigCurve 0 = z 0 := by simp [sigCurve, hη0, z]
  have hprod0 : prodCurve 0 = z p := by simp [prodCurve, hη0, z]
  have hc0_pos : 0 < z 0 * gramInvForm M z 0 0 :=
    mul_pos (hz 0) (gramInvForm_self_pos hM_li hz hcol0)
  have hcp_ne : z p * gramInvForm M z p 0 ≠ 0 :=
    mul_ne_zero (hz p).ne' (by rwa [gramInvForm_symm])
  have hsig_deriv : HasDerivAt sigCurve (z 0 * gramInvForm M z 0 0) 0 := hcurve_deriv 0
  have hprod_deriv : HasDerivAt prodCurve (z p * gramInvForm M z p 0) 0 := hcurve_deriv p
  have hslope0 := (hasDerivAt_iff_tendsto_slope.mp hsig_deriv).eventually (Ioi_mem_nhds hc0_pos)
  have hslopep := (hasDerivAt_iff_tendsto_slope.mp hprod_deriv).eventually_ne hcp_ne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope0 hslopep
  obtain ⟨r₂, hr₂_pos, hr₂_prop⟩ := hslope0
  obtain ⟨r₃, hr₃_pos, hr₃_prop⟩ := hslopep
  let r : ℝ := min r₁' (min (r₂ / 2) (r₃ / 2))
  have hr_pos : 0 < r := lt_min hr₁'_pos (lt_min (half_pos hr₂_pos) (half_pos hr₃_pos))
  have hr_le₁ : r ≤ r₁' := min_le_left _ _
  have hr_lt₂ : r < r₂ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₂_pos))
  have hr_lt₃ : r < r₃ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₃_pos))
  have hsig_contOn : ContinuousOn sigCurve (Set.Icc (-r) r) := by
    have hsub : Set.Icc (-r) r ⊆ Set.Icc (-r₁') r₁' := Set.Icc_subset_Icc (by linarith) hr_le₁
    have hlin : ContinuousOn (fun J ↦ -(Ebar 0 + (Mᵀ *ᵥ η J) 0)) (Set.Icc (-r) r) := by
      have hmt : ContinuousOn (fun J ↦ (Mᵀ *ᵥ η J) 0) (Set.Icc (-r) r) := by
        have hproj : Continuous fun v : Fin d → ℝ ↦ (Mᵀ *ᵥ v) 0 :=
          (continuous_apply 0).comp Mᵀ.mulVecLin.toContinuousLinearMap.continuous
        exact hproj.comp_continuousOn (hη_contOn.mono hsub)
      exact (continuousOn_const.add hmt).neg
    exact Real.continuous_exp.comp_continuousOn hlin
  have hsig_pos : z 0 < sigCurve r := by
    have hs := hr₂_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt₂) hr_pos.ne'
    simp only [slope_def_field, sub_zero] at hs
    have hmul := (lt_div_iff₀ hr_pos).mp hs
    linarith [hsig0]
  have hsig_neg : sigCurve (-r) < z 0 := by
    have hs := hr₂_prop
      (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr_pos]; exact hr_lt₂)
      (neg_ne_zero.mpr hr_pos.ne')
    simp only [slope_def_field, sub_zero] at hs
    have hdiv : 0 < (z 0 - sigCurve (-r)) / r := by
      convert hs using 1
      rw [hsig0]; field_simp [hr_pos.ne']; ring
    have hmul := (lt_div_iff₀ hr_pos).mp hdiv
    linarith
  let ε : ℝ := min (z 0 - sigCurve (-r)) (sigCurve r - z 0)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  refine ⟨ε, hε_pos, fun nbar hnbar_Ioo hnbar_ne f n hsig hf0 hf_lim hAd ↦ ?_⟩
  have hJ_ex : ∃ J ∈ Set.Icc (-r) r, J ≠ 0 ∧ sigCurve J = nbar := by
    rcases lt_or_gt_of_ne hnbar_ne with hlt | hgt
    · have hmem : nbar ∈ Set.Icc (sigCurve (-r)) (sigCurve 0) :=
        ⟨by linarith [hnbar_Ioo.1, min_le_left (z 0 - sigCurve (-r)) (sigCurve r - z 0)],
          by linarith [hsig0]⟩
      obtain ⟨J, hJIcc, hJeq⟩ := intermediate_value_Icc (by linarith : -r ≤ 0)
        (hsig_contOn.mono (Set.Icc_subset_Icc_right hr_pos.le)) hmem
      exact ⟨J, ⟨hJIcc.1, hJIcc.2.trans hr_pos.le⟩,
        fun h0 ↦ hnbar_ne (hJeq.symm.trans (h0 ▸ hsig0)), hJeq⟩
    · have hmem : nbar ∈ Set.Icc (sigCurve 0) (sigCurve r) :=
        ⟨by linarith [hsig0],
          by linarith [hnbar_Ioo.2, min_le_right (z 0 - sigCurve (-r)) (sigCurve r - z 0)]⟩
      obtain ⟨J, hJIcc, hJeq⟩ := intermediate_value_Icc hr_pos.le
        (hsig_contOn.mono (Set.Icc_subset_Icc_left (by linarith))) hmem
      exact ⟨J, ⟨(by linarith : -r ≤ 0).trans hJIcc.1, hJIcc.2⟩,
        fun h0 ↦ hnbar_ne (hJeq.symm.trans (h0 ▸ hsig0)), hJeq⟩
  obtain ⟨J, hJIcc, hJ_ne, hJ_sig⟩ := hJ_ex
  have hJ_prod_ne : prodCurve J ≠ z p := by
    intro heq
    have hdist : dist J 0 < r₃ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hJIcc.1], by linarith [hJIcc.2]⟩
    have hsl := hr₃_prop hdist hJ_ne
    simp only [slope_def_field, sub_zero] at hsl
    exact hsl (by rw [heq, hprod0, sub_self, zero_div])
  have hΨJ : Ψ (η J) = J • colVec M 0 :=
    hΨ_right J ⟨(by linarith : -r₁' ≤ -r).trans hJIcc.1, hJIcc.2.trans hr_le₁⟩
  let E_J : Fin N → ℝ := fun i ↦ Ebar i + (Mᵀ *ᵥ η J) i
  have hMt_mem : Mᵀ *ᵥ η J ∈ S.conservationSpace := by
    have hsum : Mᵀ *ᵥ η J = ∑ k : Fin d, η J k • M k := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum]
    exact Submodule.sum_mem S.conservationSpace fun k _ ↦
      S.conservationSpace.smul_mem _ (hM_mem k)
  have hEJ_en : S.IsEnergy E_J := S.isEnergy_add_of_mem_conservationSpace hEbar hMt_mem
  obtain ⟨_, _, _, _, hn0, hn_sol, ⟨Nstar, hNstar, htend, hNp⟩, _⟩ :=
    (S.satisfiesAdaptation_def f Ebar n p).mp hAd
  obtain ⟨E_star, hEstar, hNstar_eq⟩ :=
    (S.isPositiveSteadyState_iff_exists_isEnergy hdb Nstar).mp hNstar
  have hN0_eq : Nstar 0 = nbar := by
    have h1 : Tendsto (fun t ↦ n t 0) atTop (𝓝 (Nstar 0)) := (tendsto_pi_nhds.mp htend) 0
    have h2 : Tendsto (fun t ↦ n t 0) atTop (𝓝 nbar) := by
      obtain ⟨_, hnsig, _⟩ := (S.isSignallingSolution_def f n).mp hn_sol
      exact hf_lim.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hnsig t ht).symm)
    exact tendsto_nhds_unique h1 h2
  have hE0_eq : E_star 0 = E_J 0 := by
    have hexp : Real.exp (-E_star 0) = Real.exp (-E_J 0) := by
      have h1 : Real.exp (-E_star 0) = nbar := by
        simpa [hNstar_eq] using hN0_eq
      exact h1.trans hJ_sig.symm
    linarith [Real.exp_injective hexp]
  have hcons_eq : ∀ m' ∈ S.conservationSpace, m' 0 = 0 →
      m' ⬝ᵥ (fun i ↦ Real.exp (-E_star i)) = m' ⬝ᵥ (fun i ↦ Real.exp (-E_J i)) := by
    intro m' hm' hm'0
    have h1 : m' ⬝ᵥ (fun i ↦ Real.exp (-E_star i)) = m' ⬝ᵥ z := by
      have hcont_dot : Continuous fun w : Fin N → ℝ ↦ m' ⬝ᵥ w := by
        change Continuous fun w : Fin N → ℝ ↦ ∑ i : Fin N, m' i * w i
        fun_prop
      have hl1 : Tendsto (fun t ↦ m' ⬝ᵥ n t) atTop (𝓝 (m' ⬝ᵥ Nstar)) :=
        (hcont_dot.tendsto Nstar).comp htend
      have hl2 : Tendsto (fun t ↦ m' ⬝ᵥ n t) atTop (𝓝 (m' ⬝ᵥ z)) :=
        (tendsto_const_nhds (x := m' ⬝ᵥ z)).congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          rw [S.signalling_conservation_zero_signal hn_sol hm' hm'0 ht, hn0])
      simpa [hNstar_eq] using tendsto_nhds_unique hl1 hl2
    have h2 : m' ⬝ᵥ (fun i ↦ Real.exp (-E_J i)) - m' ⬝ᵥ z = 0 := by
      obtain ⟨c, rfl⟩ := hM_span m' hm'
      have hrew : (Mᵀ *ᵥ c) ⬝ᵥ (fun i ↦ Real.exp (-E_J i)) - (Mᵀ *ᵥ c) ⬝ᵥ z =
          c ⬝ᵥ Ψ (η J) := by
        rw [← dotProduct_sub, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          dotProduct_comm]
        rfl
      rw [hrew, hΨJ, dotProduct_smul, smul_eq_mul]
      have hdot0 : c ⬝ᵥ colVec M 0 = (Mᵀ *ᵥ c) 0 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, colVec_apply]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hdot0, hm'0, mul_zero]
    linarith
  have hE_eq : E_star = E_J :=
    S.unique_energy_of_signal_limit hdb.isBidirectional hEstar hEJ_en hE0_eq hcons_eq
  have hcontra : prodCurve J = z p := by
    have h1 : Nstar p = Real.exp (-E_J p) := by rw [hNstar_eq, hE_eq]
    exact h1.symm.trans hNp
  exact hJ_prod_ne hcontra

/-- Non-vacuity companion to `no_adaptation_of_gramInvForm_ne_zero`: for any positive `nbar`, there
exist a concrete smooth signal `f` with `f 0 = e^{-Ebar 0}` and `f(t) → nbar` together with a
unique global positive signalling solution `n` of `S` starting at `e^{-Ebar}` for which adaptation
fails. -/
theorem exists_nonadapting_signal_and_solution {d : ℕ}
    (hdb : S.SatisfiesDetailedBalance) (hcons : S.IsConservative)
    {M : Matrix (Fin d) (Fin N) ℝ} (hM_li : Function.Injective Mᵀ.mulVec)
    (hM_mem : ∀ k : Fin d, M k ∈ S.conservationSpace)
    (hM_span : ∀ m ∈ S.conservationSpace, ∃ c : Fin d → ℝ, m = Mᵀ *ᵥ c)
    {Ebar : Fin N → ℝ} (hEbar : S.IsEnergy Ebar) {p : Fin N}
    (hgram : gramInvForm M (fun i ↦ Real.exp (-Ebar i)) 0 p ≠ 0) :
    ∃ ε > 0, ∀ nbar ∈ Set.Ioo (Real.exp (-Ebar 0) - ε) (Real.exp (-Ebar 0) + ε),
      0 < nbar → nbar ≠ Real.exp (-Ebar 0) →
      ∃ (f : ℝ → ℝ) (n : ℝ → Fin N → ℝ),
        IsSignal f ∧ f 0 = Real.exp (-Ebar 0) ∧ Tendsto f atTop (𝓝 nbar) ∧
        n 0 = (fun i ↦ Real.exp (-Ebar i)) ∧ S.IsSignallingSolution f n ∧
        (∀ t ≥ 0, ∀ j, 0 < n t j) ∧ ¬ S.SatisfiesAdaptation f Ebar n p := by
  obtain ⟨ε, hε, hno⟩ :=
    S.no_adaptation_of_gramInvForm_ne_zero hdb hcons hM_li hM_mem hM_span hEbar hgram
  obtain ⟨m₀, hm₀_mem, hm₀_pos⟩ := (S.isConservative_def).mp hcons
  refine ⟨ε, hε, fun nbar hnbar_Ioo hnbar_pos hnbar_ne ↦ ?_⟩
  let f := exampleSignal (Real.exp (-Ebar 0)) nbar
  have hsig : IsSignal f := isSignal_exampleSignal (Real.exp_pos _) hnbar_pos
  have hf0 : f 0 = Real.exp (-Ebar 0) := exampleSignal_zero _ _
  have hf_lim : Tendsto f atTop (𝓝 nbar) := tendsto_exampleSignal_atTop (Real.exp_pos _) hnbar_pos
  obtain ⟨n, hn0, hn_sol, hn_pos, _⟩ :=
    S.exists_unique_signallingSolution hdb ⟨m₀, hm₀_mem, (hm₀_pos 0).ne'⟩ hsig
      (n₀ := fun i ↦ Real.exp (-Ebar i)) (fun _ ↦ Real.exp_pos _) hf0.symm
  exact ⟨f, n, hsig, hf0, hf_lim, hn0, hn_sol, hn_pos,
    hno nbar hnbar_Ioo hnbar_ne f n hsig hf0 hf_lim⟩

/-- If `S` is closed and graph $\mathcal{M}$-connected with energy $E_0$, then for every species
`p` and $\delta > 0$ there exist a $\delta$-close rate function $\mathcal{K}_\delta$ preserving
closedness, an energy $\overline{E}$ of $S_\delta := S.\mathrm{withRate}\,\mathcal{K}_\delta$,
and $\varepsilon > 0$ such that adaptation at `p` fails for every signal with limit
$\overline{n}_1 \in (e^{-\overline{E}(0)} - \varepsilon, e^{-\overline{E}(0)} + \varepsilon)
\setminus \{e^{-\overline{E}(0)}\}$. -/
theorem thm_no_adaptation_in_closed_systems_graph
    (hMconn : S.IsGraphMConnected) (p : Fin N)
    (hclosed : S.IsClosed) {E₀ : Fin N → ℝ} (hE₀ : S.IsEnergy E₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Kδ : (Fin N → ℤ) → ℝ) (hKδ : ∀ R ∈ S.reactions, 0 < Kδ R)
      (Ebar : Fin N → ℝ) (ε : ℝ),
      S.rateDist S.rate Kδ < δ ∧
      (S.withRate Kδ hKδ).IsClosed ∧
      (S.withRate Kδ hKδ).IsEnergy Ebar ∧
      0 < ε ∧
      ∀ nbar ∈ Set.Ioo (Real.exp (-Ebar 0) - ε) (Real.exp (-Ebar 0) + ε),
        nbar ≠ Real.exp (-Ebar 0) →
        ∀ (f : ℝ → ℝ) (n : ℝ → Fin N → ℝ),
          IsSignal f → f 0 = Real.exp (-Ebar 0) → Tendsto f atTop (𝓝 nbar) →
          ¬ (S.withRate Kδ hKδ).SatisfiesAdaptation f Ebar n p := by
  classical
  obtain ⟨hdb, hcons, hsrc⟩ := (S.isClosed_def).mp hclosed
  have hbi := hdb.isBidirectional
  obtain ⟨M, hM_li, hM_mem, hM_span, _⟩ := S.exists_basisMatrix_of_isConservative hcons
  have hrel0p : gramRel M 0 p :=
    S.gramRel_of_isGraphMConnected hcons hMconn hM_li hM_mem hM_span 0 p
  let ζ₀ : Fin N → ℝ := fun i ↦ Real.exp (-E₀ i)
  have hζ₀ : ∀ i, 0 < ζ₀ i := fun i ↦ Real.exp_pos _
  let Kof : (Fin N → ℝ) → (Fin N → ℤ) → ℝ := fun z R ↦
    if R ∈ S.reducedReactions then S.rate R
    else S.rate (-R) * Real.exp (∑ i : Fin N, ((-R) i : ℝ) * (-Real.log (z i)))
  have hKof_ζ₀ : ∀ R ∈ S.reactions, Kof ζ₀ R = S.rate R := fun R hR ↦ by
    by_cases hred : R ∈ S.reducedReactions
    · simp only [Kof, ite_eq_left hred]
    · simp only [Kof, ite_eq_right hred]
      have hneg : -R ∈ S.reducedReactions :=
        (S.mem_reducedReactions_or_neg_mem hbi hR).resolve_left hred
      have hEq := (S.isEnergy_iff_rate_eq hbi E₀).mp hE₀ (-R) hneg
      rw [neg_neg] at hEq
      have hlog : ∀ i : Fin N, -Real.log (ζ₀ i) = E₀ i := fun i ↦ by
        simp [ζ₀, Real.log_exp]
      simp_rw [hlog]
      exact hEq.symm
  have hdist_cont : ContinuousAt (fun z : Fin N → ℝ ↦ S.rateDist S.rate (Kof z)) ζ₀ := by
    have hKcont : ∀ R ∈ S.reactions, ContinuousAt (fun z : Fin N → ℝ ↦ Kof z R) ζ₀ := fun R _ ↦ by
      by_cases hred : R ∈ S.reducedReactions
      · simp only [Kof, ite_eq_left hred]; exact continuousAt_const
      · simp only [Kof, ite_eq_right hred]
        refine continuousAt_const.mul (Real.continuous_exp.continuousAt.comp ?_)
        refine continuousAt_finset_sum_real _ fun i _ ↦ continuousAt_const.mul ?_
        have hlog : ContinuousAt (Real.log ∘ fun z : Fin N → ℝ ↦ z i) ζ₀ :=
          ContinuousAt.comp (g := Real.log) (f := fun z : Fin N → ℝ ↦ z i)
            (Real.continuousAt_log (hζ₀ i).ne') ((continuous_apply i).continuousAt (x := ζ₀))
        exact hlog.neg
    have hsum_cont : ContinuousAt
        (fun z : Fin N → ℝ ↦ ∑ R ∈ S.reactions, (S.rate R - Kof z R) ^ 2) ζ₀ :=
      continuousAt_finset_sum_real _ fun R hR ↦ ((continuousAt_const.sub (hKcont R hR)).pow 2)
    have hsqrt : ContinuousAt
        (Real.sqrt ∘ fun z : Fin N → ℝ ↦ ∑ R ∈ S.reactions, (S.rate R - Kof z R) ^ 2) ζ₀ :=
      ContinuousAt.comp (g := Real.sqrt)
        (f := fun z : Fin N → ℝ ↦ ∑ R ∈ S.reactions, (S.rate R - Kof z R) ^ 2)
        Real.continuous_sqrt.continuousAt hsum_cont
    have heq : (fun z : Fin N → ℝ ↦ S.rateDist S.rate (Kof z)) =
        Real.sqrt ∘ fun z : Fin N → ℝ ↦ ∑ R ∈ S.reactions, (S.rate R - Kof z R) ^ 2 :=
      funext fun _ ↦ S.rateDist_def _ _
    exact heq ▸ hsqrt
  have hdist_ζ₀ : S.rateDist S.rate (Kof ζ₀) = 0 := by
    rw [S.rateDist_def]
    have hsum0 : ∑ R ∈ S.reactions, (S.rate R - Kof ζ₀ R) ^ 2 = 0 :=
      Finset.sum_eq_zero fun R hR ↦ by rw [hKof_ζ₀ R hR, sub_self, zero_pow two_ne_zero]
    rw [hsum0, Real.sqrt_zero]
  obtain ⟨η, hη_pos, hη_dist⟩ := Metric.continuousAt_iff.mp hdist_cont δ hδ
  obtain ⟨z, hz_pos, hz_ball, hz_gram⟩ :=
    gramInvForm_dense_of_exists_ne_zero hM_li hrel0p ζ₀ hζ₀ hη_pos
  let Ebar : Fin N → ℝ := fun i ↦ -Real.log (z i)
  have hEbar_exp : (fun i ↦ Real.exp (-Ebar i)) = z := funext fun i ↦ by
    simp [Ebar, Real.exp_log (hz_pos i)]
  let Kδ : (Fin N → ℤ) → ℝ := Kof z
  have hKδ : ∀ R ∈ S.reactions, 0 < Kδ R := fun R hR ↦ by
    by_cases hred : R ∈ S.reducedReactions
    · simp only [Kδ, Kof, ite_eq_left hred]; exact S.rate_pos R hR
    · simp only [Kδ, Kof, ite_eq_right hred]
      have hneg := (S.mem_reducedReactions_or_neg_mem hbi hR).resolve_left hred
      exact mul_pos (S.rate_pos (-R) (S.reducedReactions_subset hneg)) (Real.exp_pos _)
  have hrateDist : S.rateDist S.rate Kδ < δ := by
    have hz_dist : dist z ζ₀ < η := by
      rw [dist_pi_lt_iff hη_pos]; intro i; simpa [Real.dist_eq] using hz_ball i
    have hlt := hη_dist hz_dist
    rw [hdist_ζ₀, Real.dist_eq, sub_zero, abs_of_nonneg (S.rateDist_nonneg _ _)] at hlt
    exact hlt
  let Sδ := S.withRate Kδ hKδ
  have hEbar_en : Sδ.IsEnergy Ebar := by
    rw [Sδ.isEnergy_iff_rate_eq (by simpa [Sδ] using hbi)]
    intro R hR
    simp only [Sδ, reducedReactions_withRate, withRate_rate] at hR ⊢
    simp only [Kδ, Kof, ite_eq_right (S.neg_not_mem_reducedReactions_of_mem hR), ite_eq_left hR,
      neg_neg, Ebar]
  have hdb_δ : Sδ.SatisfiesDetailedBalance :=
    Sδ.satisfiesDetailedBalance_of_isEnergy (by simpa [Sδ] using hbi) hEbar_en
  have hcons_δ : Sδ.IsConservative := by simpa [Sδ] using hcons
  have hsrc_δ : ∀ R ∈ Sδ.reactions, (initialSet R).Nonempty ∧ (finalSet R).Nonempty := by
    simpa [Sδ] using hsrc
  have hclosed_δ : Sδ.IsClosed := (Sδ.isClosed_def).mpr ⟨hdb_δ, hcons_δ, hsrc_δ⟩
  obtain ⟨ε, hε_pos, hno⟩ := Sδ.no_adaptation_of_gramInvForm_ne_zero hdb_δ hcons_δ hM_li
    (fun k ↦ by simpa [Sδ] using hM_mem k) (fun m hm ↦ hM_span m (by simpa [Sδ] using hm))
    hEbar_en (by rwa [hEbar_exp])
  exact ⟨Kδ, hKδ, Ebar, ε, hrateDist, hclosed_δ, hEbar_en, hε_pos, hno⟩

/-- Pairwise $\mathcal{M}$-connectivity dichotomy: for any pairwise $\mathcal{M}$-connected kinetic
system `S` and species `p`, either `S` is not closed, or for every energy $E_0$ and $\delta > 0$
there exists a $\delta$-close closed perturbation $S_\delta$ for which adaptation at `p` fails
on every nearby limiting signal $\overline{n}_1 \neq e^{-\overline{E}(0)}$. -/
theorem thm_no_adaptation_in_closed_systems
    (hMconn : S.IsPairwiseMConnected) (p : Fin N) :
    ¬ S.IsClosed ∨
      ∀ (E₀ : Fin N → ℝ), S.IsEnergy E₀ → ∀ δ > 0,
        ∃ (Kδ : (Fin N → ℤ) → ℝ) (hKδ : ∀ R ∈ S.reactions, 0 < Kδ R)
          (Ebar : Fin N → ℝ) (ε : ℝ),
          S.rateDist S.rate Kδ < δ ∧
          (S.withRate Kδ hKδ).IsClosed ∧
          (S.withRate Kδ hKδ).IsEnergy Ebar ∧
          0 < ε ∧
          ∀ nbar ∈ Set.Ioo (Real.exp (-Ebar 0) - ε) (Real.exp (-Ebar 0) + ε),
            nbar ≠ Real.exp (-Ebar 0) →
            ∀ (f : ℝ → ℝ) (n : ℝ → Fin N → ℝ),
              IsSignal f → f 0 = Real.exp (-Ebar 0) → Tendsto f atTop (𝓝 nbar) →
              ¬ (S.withRate Kδ hKδ).SatisfiesAdaptation f Ebar n p := by
  by_cases hcl : S.IsClosed
  · exact Or.inr fun E₀ hE₀ δ hδ ↦
      S.thm_no_adaptation_in_closed_systems_graph hMconn.isGraphMConnected p hcl hE₀ hδ
  · exact Or.inl hcl

end NoAdaptationClosed
end KineticSystem

/-! ## Non-Vacuity Witness: 3-Species Chain $(1) \leftrightarrows (2) \leftrightarrows (3)$ -/

/-- Closed 3-species reversible chain $(1) \leftrightarrows (2) \leftrightarrows (3)$ with unit
rates, having $\dim \mathcal{M} = 1$ and pairwise $\mathcal{M}$-connectivity. -/
def threeSpeciesChain : KineticSystem 3 where
  reactions := {![-1, 1, 0], ![1, -1, 0], ![0, -1, 1], ![0, 1, -1]}
  rate := fun _ ↦ 1
  reactions_nonempty := ⟨![-1, 1, 0], by simp⟩
  ne_zero_of_mem := by
    intro R hR h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl
    · exact absurd (congrFun h0 0) (by decide)
    · exact absurd (congrFun h0 0) (by decide)
    · exact absurd (congrFun h0 1) (by decide)
    · exact absurd (congrFun h0 1) (by decide)
  species_active := fun i ↦ by
    fin_cases i
    · exact ⟨![-1, 1, 0], by simp, by decide⟩
    · exact ⟨![-1, 1, 0], by simp, by decide⟩
    · exact ⟨![0, -1, 1], by simp, by decide⟩
  rate_pos := fun _ _ ↦ zero_lt_one

theorem mem_threeSpeciesChain_conservationSpace_iff {m : Fin 3 → ℝ} :
    m ∈ threeSpeciesChain.conservationSpace ↔ m 0 = m 1 ∧ m 1 = m 2 := by
  rw [KineticSystem.mem_conservationSpace_iff]
  constructor
  · intro hm
    have h1 := hm ![-1, 1, 0] (by simp [threeSpeciesChain])
    have h2 := hm ![0, -1, 1] (by simp [threeSpeciesChain])
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h1 h2
    norm_num at h1 h2; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h01, h12⟩ R hR
    simp only [threeSpeciesChain, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl <;>
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]; norm_num; linarith

/-- The 3-species chain $(1) \leftrightarrows (2) \leftrightarrows (3)$ is closed, pairwise
$\mathcal{M}$-connected, graph $\mathcal{M}$-connected, and satisfies $\dim \mathcal{M} = 1$. -/
theorem threeSpeciesChain_closed_pairwiseMConnected :
    threeSpeciesChain.IsClosed ∧
      threeSpeciesChain.IsPairwiseMConnected ∧
      threeSpeciesChain.IsGraphMConnected ∧
      Module.finrank ℝ threeSpeciesChain.conservationSpace = 1 := by
  have hbi : threeSpeciesChain.IsBidirectional := by
    rw [KineticSystem.isBidirectional_def]; intro R hR
    simp only [threeSpeciesChain, Finset.mem_insert, Finset.mem_singleton] at hR ⊢
    rcases hR with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> rfl))
    · exact Or.inl (by ext i; fin_cases i <;> rfl)
    · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> rfl)))
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> rfl)))
  have hdb : threeSpeciesChain.SatisfiesDetailedBalance :=
    (threeSpeciesChain.satisfiesDetailedBalance_def).mpr
      ⟨hbi, fun _ ↦ 1, fun _ ↦ zero_lt_one,
        fun R _ ↦ by simp [threeSpeciesChain, reactantMonomial_def, productMonomial_def]⟩
  have hones_mem : (![1, 1, 1] : Fin 3 → ℝ) ∈ threeSpeciesChain.conservationSpace := by
    rw [mem_threeSpeciesChain_conservationSpace_iff]; norm_num
  have hcons : threeSpeciesChain.IsConservative :=
    (threeSpeciesChain.isConservative_def).mpr
      ⟨![1, 1, 1], hones_mem, fun i ↦ by fin_cases i <;> norm_num⟩
  have hsrc : ∀ R ∈ threeSpeciesChain.reactions,
      (initialSet R).Nonempty ∧ (finalSet R).Nonempty := by
    intro R hR
    simp only [threeSpeciesChain, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
    · exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    · exact ⟨⟨1, by simp⟩, ⟨2, by simp⟩⟩
    · exact ⟨⟨2, by simp⟩, ⟨1, by simp⟩⟩
  have hclosed : threeSpeciesChain.IsClosed :=
    (threeSpeciesChain.isClosed_def).mpr ⟨hdb, hcons, hsrc⟩
  have hones_ext : threeSpeciesChain.IsExtremeRayGenerator (![1, 1, 1] : Fin 3 → ℝ) := by
    rw [KineticSystem.isExtremeRayGenerator_def]
    refine ⟨(threeSpeciesChain.mem_conservationCone_iff).mpr
      ⟨hones_mem, fun i ↦ by fin_cases i <;> norm_num⟩,
      fun h0 ↦ by simpa using congrFun h0 0, fun u v hu hv _ ↦ ?_⟩
    obtain ⟨hu_sp, hu_nn⟩ := (threeSpeciesChain.mem_conservationCone_iff).mp hu
    obtain ⟨hv_sp, hv_nn⟩ := (threeSpeciesChain.mem_conservationCone_iff).mp hv
    obtain ⟨hu01, hu12⟩ := mem_threeSpeciesChain_conservationSpace_iff.mp hu_sp
    obtain ⟨hv01, hv12⟩ := mem_threeSpeciesChain_conservationSpace_iff.mp hv_sp
    exact ⟨⟨u 0, hu_nn 0, by ext i; fin_cases i <;> simp [hu01, hu12]⟩,
      ⟨v 0, hv_nn 0, by ext i; fin_cases i <;> simp [hv01, hv12]⟩⟩
  have hpw : threeSpeciesChain.IsPairwiseMConnected := by
    rw [KineticSystem.isPairwiseMConnected_def]; intro i j
    rw [KineticSystem.areMConnected_def]
    exact ⟨![1, 1, 1], hones_ext, by fin_cases i <;> norm_num, by fin_cases j <;> norm_num⟩
  have hdim : Module.finrank ℝ threeSpeciesChain.conservationSpace = 1 := by
    let e : ℝ ≃ₗ[ℝ] threeSpeciesChain.conservationSpace :=
      { toFun := fun c ↦
          ⟨fun _ ↦ c, by rw [mem_threeSpeciesChain_conservationSpace_iff]; exact ⟨rfl, rfl⟩⟩
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl
        invFun := fun m ↦ m.1 0
        left_inv := fun _ ↦ rfl
        right_inv := fun m ↦ by
          obtain ⟨h01, h12⟩ := mem_threeSpeciesChain_conservationSpace_iff.mp m.2
          ext i; fin_cases i <;> simp [h01, h12] }
    rw [← e.finrank_eq, Module.finrank_self]
  exact ⟨hclosed, hpw, hpw.isGraphMConnected, hdim⟩

end Papers.arxiv_2502_17375
