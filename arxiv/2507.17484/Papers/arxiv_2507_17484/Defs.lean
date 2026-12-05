module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
public import TauCeti.Combinatorics.SimpleGraph.Measurable

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Exponential Random Graph Models, Floor-Modified Triangle Hamiltonians, and Scaled CGFs

This module formalizes the core graph-theoretic and probabilistic definitions and exact finite-$n$
identities for `arXiv:2507.17484v1` (*A standard CLT for triangles in a class of ERGs*, by Elena
Magnanini and Giacomo Passuello), proved under standard Lean axioms.

Starting from `SimpleGraph (Fin n)` and `TauCeti.DenseGraphLimits.homDensityFin`, we define edge
and triangle counts without requiring decidability of graph adjacency on public signatures,
construct the general $k$-parameter exponential random graph model (ERGM), establish the bijections
between labeled simple graphs $\mathcal{G}_n$, binary edge configurations
$\mathcal{A}_n = \{0,1\}^{\mathcal{E}_n}$, and edge subsets $\mathcal{P}(\mathcal{E}_n)$, and build
the standard edge-triangle model, the floor-modified edge-triangle model, and the 3-parameter
floor-modified model together with their Gibbs probability measures, partition functions, and
finite-size free energies. Finally, we formalize the scaled cumulant generating function $c_n(t)$
of the integer-part normalized triangle count $\lfloor T_n / n \rfloor$, its real-analyticity and
first two derivatives in terms of Gibbs expectations, variances, and free-energy derivatives, and
the exponential-tilt identity and Cauchy–Schwarz comparison bound between the unmodified and
floor-modified edge-triangle measures.

## Main declarations

* `Papers.arxiv_2507_17484.edgeCount`, `Papers.arxiv_2507_17484.triangleCount`: edge and
  triangle counts on `SimpleGraph (Fin n)`, related to `homDensityFin` by `homDensityFin_edge` and
  `homDensityFin_triangle`.
* `Papers.arxiv_2507_17484.ergHamiltonian`, `Papers.arxiv_2507_17484.ergPartitionFun`,
  `Papers.arxiv_2507_17484.ergDensity`, `Papers.arxiv_2507_17484.ergMeasure`,
  `Papers.arxiv_2507_17484.ergFreeEnergy`: general $k$-parameter ERGM on `SimpleGraph (Fin n)`.
* `Papers.arxiv_2507_17484.completeEdgeType`, `Papers.arxiv_2507_17484.AdjConfig`,
  `Papers.arxiv_2507_17484.graphAdjEquiv`, `Papers.arxiv_2507_17484.adjPowerSetEquiv`,
  `Papers.arxiv_2507_17484.triangleEdgeSet`: adjacency-configuration and edge-subset encodings
  and exact edge/triangle polynomial bridges.
* `Papers.arxiv_2507_17484.edgeTriangleHamiltonian`,
  `Papers.arxiv_2507_17484.edgeTriangleMeasure`,
  `Papers.arxiv_2507_17484.edgeTriangleFreeEnergy`, `Papers.arxiv_2507_17484.modHamiltonian`,
  `Papers.arxiv_2507_17484.modMeasure`, `Papers.arxiv_2507_17484.modFreeEnergy`: standard and
  floor-modified edge-triangle models, specialization at $\alpha = 0$ to
  `SimpleGraph.binomialRandom`, and the $|\hat{f}_n - f_n| \le |\alpha|/n^2$ free-energy sandwich.
* `Papers.arxiv_2507_17484.modHamiltonian3p`, `Papers.arxiv_2507_17484.modMeasure3p`,
  `Papers.arxiv_2507_17484.modFreeEnergy3p`, `Papers.arxiv_2507_17484.ergFreeEnergy3p`:
  3-parameter floor-modified and unmodified ERGMs and their free-energy comparison.
* `Papers.arxiv_2507_17484.floorTriangleRV`, `Papers.arxiv_2507_17484.fractTriangleRV`,
  `Papers.arxiv_2507_17484.normTriangleStat`, `Papers.arxiv_2507_17484.normTriangleStat3p`,
  `Papers.arxiv_2507_17484.normFloorTriangleStat`, `Papers.arxiv_2507_17484.scaledCGF`:
  normalized triangle statistics, scaled cumulant generating function, moment/variance derivative
  identities, and importance-sampling Cauchy–Schwarz comparison.

## Source correspondence

* `\label{def_graph_hom_density}` — `TauCeti.DenseGraphLimits.homDensityFin`,
  `homDensityFin_edge`, `homDensityFin_triangle`.
* `\label{eq:prob-exprg}`, `\label{eq:partit-expon}` — `ergDensity`,
  `ergMeasure`, `ergHamiltonian`, `ergPartitionFun`.
* `\label{Hamilt_ERG}` — `edgeTriangleHamiltonian`, `edgeTriangleHamiltonian_eq_ergHamiltonian`,
  `edgeTriangleHamiltonian_eq_adjConfig`.
* `\label{H_norm}`, `\label{hat_f}` — `modHamiltonian`, `modHamiltonian_eq_adjConfig`, `modMeasure`,
  `modFreeEnergy`, `abs_modFreeEnergy_sub_edgeTriangleFreeEnergy_le`.
* `\label{Ham_3p}` — `modHamiltonian3p`, `modMeasure3p`, `modFreeEnergy3p`.
* `\label{cgf}`, `\label{link_c_avg&var_dens}` — `scaledCGF`, `deriv_scaledCGF`,
  `deriv_deriv_scaledCGF`.
* Section 4, Remark 4.6 (line 543) — `deriv_scaledCGF_zero`, `deriv_deriv_scaledCGF_zero`.
* Section 4, Remark 4.8 (lines 588–600) — `integral_exp_normFloorTriangleStat_edgeTriangleMeasure`,
  `abs_integral_exp_normFloorTriangleStat_sub_eq`, `abs_integral_exp_normFloorTriangleStat_sub_le`.

## Formalization Notes

* In Section 4, Remark 4.6 (line 543 of `arXiv:2507.17484v1`; see also `\label{lim_secd}`), the
  displayed formulas write $c'_n(0) = \frac{6}{n^2}\partial_\alpha \hat{f}_{n;\alpha,h}$ and
  $c''_n(0) = \frac{6}{n^2}\partial_{\alpha\alpha}\hat{f}_{n;\alpha,h}$. Because the finite-size
  free energy $\hat{f}_{n;\alpha,h} = \frac{1}{n^2}\ln\hat{Z}_{n;\alpha,h}$ already incorporates
  the $1/n^2$ normalization (as subsequently used in line 528), the exact finite-$n$ identities are
  $c'_n(0) = 6\partial_\alpha \hat{f}_{n;\alpha,h}$ and
  $c''_n(0) = 6\partial_{\alpha\alpha}\hat{f}_{n;\alpha,h}$, established in `deriv_scaledCGF_zero`
  and `deriv_deriv_scaledCGF_zero`.
* In Section 3, `\label{Ham_3p}` (line 385), the middle term $\beta_2 \lfloor n^2 t(K_3, G)\rfloor$
  equals $\beta_2 \lfloor 6 T_n / n \rfloor$ (`sq_mul_homDensityFin_triangle`), retaining the
  factor $6$ inside the floor rather than outside it; consequently at $\beta_3 = 0$ it differs by
  that interior factor of $6$ from `modHamiltonian`, while at $\beta_2 = \beta_3 = 0$ both
  specialize to the Erdős–Rényi model `SimpleGraph.binomialRandom` with edge probability
  $e^{2\beta_1}/(1 + e^{2\beta_1})$ (`modMeasure3p_zero_zero_eq_binomialRandom`).
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph TauCeti.DenseGraphLimits
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2507_17484

/-! ### Section 1: Edge and triangle counts and homomorphism densities -/

section Counts

/-- The number of edges $E_n(G)$ of a simple graph $G$ on `Fin n`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := Nat.card G.edgeSet
theorem edgeCount_def {n : ℕ} (G : SimpleGraph (Fin n)) : edgeCount G = Nat.card G.edgeSet := by
  rfl

/-- `edgeCount` agrees with `Set.ncard` on `G.edgeSet`. -/
theorem edgeCount_eq_ncard_edgeSet {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgeCount G = G.edgeSet.ncard := by rw [edgeCount_def, Nat.card_coe_set_eq]

/-- When `G.Adj` is decidable, `edgeCount G` agrees with `#G.edgeFinset`. -/
theorem edgeCount_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edgeCount G = #G.edgeFinset := by
  rw [edgeCount_def, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]

@[simp, grind =]
theorem edgeCount_bot (n : ℕ) : edgeCount (⊥ : SimpleGraph (Fin n)) = 0 := by simp [edgeCount_def]

@[simp, grind =]
theorem edgeCount_top (n : ℕ) : edgeCount (⊤ : SimpleGraph (Fin n)) = n.choose 2 := by
  rw [edgeCount_eq_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Any simple graph on `Fin n` has at most `n.choose 2` edges. -/
theorem edgeCount_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) : edgeCount G ≤ n.choose 2 := by
  classical
  rw [edgeCount_eq_card_edgeFinset, ← edgeCount_top n, edgeCount_eq_card_edgeFinset]
  exact card_le_card (edgeFinset_mono le_top)

/-- The homomorphism density of an edge $K_2$ in $G$ is $2 E_n(G) / n^2$. -/
theorem homDensityFin_edge {n : ℕ} (G : SimpleGraph (Fin n)) :
    homDensityFin (⊤ : SimpleGraph (Fin 2)) G = 2 * (edgeCount G : ℝ) / (n : ℝ) ^ 2 := by
  classical rw [homDensityFin_top_fin_two, Fintype.card_fin, edgeCount_eq_card_edgeFinset]

/-- The number of triangles $T_n(G)$ ($3$-cliques) in a simple graph $G$ on `Fin n`. -/
noncomputable def triangleCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {s : Finset (Fin n) // G.IsNClique 3 s}
theorem triangleCount_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    triangleCount G = Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} := by rfl

/-- When `G.Adj` is decidable, `triangleCount G` agrees with `#(G.cliqueFinset 3)`. -/
theorem triangleCount_eq_card_cliqueFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : triangleCount G = #(G.cliqueFinset 3) := by
  rw [triangleCount_def]
  let e : {s : Finset (Fin n) // G.IsNClique 3 s} ≃ G.cliqueFinset 3 :=
    { toFun := fun s ↦ ⟨s.1, G.mem_cliqueFinset_iff.2 s.2⟩
      invFun := fun s ↦ ⟨s.1, G.mem_cliqueFinset_iff.1 s.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

@[simp, grind =]
theorem triangleCount_bot (n : ℕ) : triangleCount (⊥ : SimpleGraph (Fin n)) = 0 := by
  rw [triangleCount_eq_card_cliqueFinset]; simp

@[simp, grind =]
theorem triangleCount_top (n : ℕ) : triangleCount (⊤ : SimpleGraph (Fin n)) = n.choose 3 := by
  rw [triangleCount_eq_card_cliqueFinset]
  have h : (⊤ : SimpleGraph (Fin n)).cliqueFinset 3 =
      (Finset.univ : Finset (Fin n)).powersetCard 3 := by
    ext s; simp [mem_cliqueFinset_iff, mem_powersetCard, isNClique_iff]
  rw [h, card_powersetCard, card_univ, Fintype.card_fin]

/-- Any simple graph on `Fin n` has at most `n.choose 3` triangles. -/
theorem triangleCount_le_choose_three {n : ℕ} (G : SimpleGraph (Fin n)) :
    triangleCount G ≤ n.choose 3 := by
  classical
  rw [triangleCount_eq_card_cliqueFinset]
  have hsub : G.cliqueFinset 3 ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 := fun s hs ↦
    mem_powersetCard.2 ⟨subset_univ s, (G.mem_cliqueFinset_iff.1 hs).2⟩
  have hcard : #((Finset.univ : Finset (Fin n)).powersetCard 3) = n.choose 3 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  exact (card_le_card hsub).trans_eq hcard

/-- The homomorphism density of a triangle $K_3$ in $G$ is $6 T_n(G) / n^3$. -/
theorem homDensityFin_triangle {n : ℕ} (G : SimpleGraph (Fin n)) :
    homDensityFin (⊤ : SimpleGraph (Fin 3)) G = 6 * (triangleCount G : ℝ) / (n : ℝ) ^ 3 := by
  classical rw [homDensityFin_top_fin_three, Fintype.card_fin, triangleCount_eq_card_cliqueFinset]

private theorem edgeCount_fin_zero (G : SimpleGraph (Fin 0)) : edgeCount G = 0 :=
  Nat.eq_zero_of_le_zero (edgeCount_le_choose_two G)

/-- Scaled edge homomorphism density identity $n^2 t(K_2, G) = 2 E_n(G)$ for all
$n \in \mathbb{N}$. -/
theorem sq_mul_homDensityFin_edge (n : ℕ) (G : SimpleGraph (Fin n)) :
    (n : ℝ) ^ 2 * homDensityFin (⊤ : SimpleGraph (Fin 2)) G = 2 * (edgeCount G : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [edgeCount_fin_zero G]
  · rw [homDensityFin_edge, mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.2 hn))]

/-- Scaled triangle homomorphism density identity $n^2 t(K_3, G) = 6 T_n(G) / n$ for all
$n \in \mathbb{N}$. -/
theorem sq_mul_homDensityFin_triangle (n : ℕ) (G : SimpleGraph (Fin n)) :
    (n : ℝ) ^ 2 * homDensityFin (⊤ : SimpleGraph (Fin 3)) G =
      6 * (triangleCount G : ℝ) / (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [homDensityFin_triangle]; field_simp

end Counts

/-! ### Private helper API for finite Gibbs measures on `SimpleGraph (Fin n)` -/

section PrivateGibbs

private noncomputable def gibbsPartFun {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), Real.exp (ℋ G)

private theorem gibbsPartFun_pos {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ) : 0 < gibbsPartFun ℋ :=
  Finset.sum_pos (fun G _ ↦ Real.exp_pos (ℋ G)) Finset.univ_nonempty

private noncomputable def gibbsDens {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ)
    (G : SimpleGraph (Fin n)) : ℝ := Real.exp (ℋ G) / gibbsPartFun ℋ

private theorem gibbsDens_pos {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ) (G : SimpleGraph (Fin n)) :
    0 < gibbsDens ℋ G := div_pos (Real.exp_pos _) (gibbsPartFun_pos ℋ)

private theorem sum_gibbsDens_eq_one {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ) :
    ∑ G : SimpleGraph (Fin n), gibbsDens ℋ G = 1 := by
  simp_rw [gibbsDens, ← Finset.sum_div]; exact div_self (gibbsPartFun_pos ℋ).ne'

private noncomputable def gibbsMeas {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ) :
    Measure (SimpleGraph (Fin n)) :=
  ∑ G : SimpleGraph (Fin n), ENNReal.ofReal (gibbsDens ℋ G) • Measure.dirac G

private theorem gibbsMeas_apply {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ)
    (S : Set (SimpleGraph (Fin n))) :
    gibbsMeas ℋ S =
      ∑ G : SimpleGraph (Fin n), S.indicator (fun G ↦ ENNReal.ofReal (gibbsDens ℋ G)) G := by
  rw [gibbsMeas, _root_.sum_apply]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [_root_.smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases hG : G ∈ S <;> simp [hG]

private theorem gibbsMeas_singleton {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ)
    (G : SimpleGraph (Fin n)) : gibbsMeas ℋ {G} = ENNReal.ofReal (gibbsDens ℋ G) := by
  classical rw [gibbsMeas_apply]; simp [Set.indicator_apply]

private theorem gibbsMeas_univ {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ) :
    gibbsMeas ℋ Set.univ = 1 := by
  rw [gibbsMeas_apply]; simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun G _ ↦ (gibbsDens_pos ℋ G).le),
    sum_gibbsDens_eq_one, ENNReal.ofReal_one]

private theorem gibbsMeas_isProb {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ) :
    IsProbabilityMeasure (gibbsMeas ℋ) := ⟨gibbsMeas_univ ℋ⟩

private theorem gibbsMeas_real_singleton {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ)
    (G : SimpleGraph (Fin n)) : (gibbsMeas ℋ).real {G} = gibbsDens ℋ G := by
  rw [measureReal_def, gibbsMeas_singleton, ENNReal.toReal_ofReal (gibbsDens_pos ℋ G).le]

private theorem integral_gibbsMeas {n : ℕ} (ℋ : SimpleGraph (Fin n) → ℝ)
    (φ : SimpleGraph (Fin n) → ℝ) :
    ∫ G, φ G ∂gibbsMeas ℋ = ∑ G : SimpleGraph (Fin n), gibbsDens ℋ G * φ G := by
  have : IsProbabilityMeasure (gibbsMeas ℋ) := gibbsMeas_isProb ℋ
  rw [integral_fintype Integrable.of_finite]; simp_rw [gibbsMeas_real_singleton, smul_eq_mul]

private theorem log_gibbsPartFun_le_add {n : ℕ} {ℋ₁ ℋ₂ : SimpleGraph (Fin n) → ℝ} {C : ℝ}
    (h : ∀ G, ℋ₁ G ≤ ℋ₂ G + C) :
    Real.log (gibbsPartFun ℋ₁) ≤ Real.log (gibbsPartFun ℋ₂) + C := by
  have hsum : gibbsPartFun ℋ₁ ≤ Real.exp C * gibbsPartFun ℋ₂ := by
    rw [gibbsPartFun, gibbsPartFun, Finset.mul_sum]
    refine Finset.sum_le_sum fun G _ ↦ ?_
    calc Real.exp (ℋ₁ G) ≤ Real.exp (ℋ₂ G + C) := Real.exp_le_exp.2 (h G)
      _ = Real.exp C * Real.exp (ℋ₂ G) := by rw [Real.exp_add, mul_comm]
  calc Real.log (gibbsPartFun ℋ₁)
      ≤ Real.log (Real.exp C * gibbsPartFun ℋ₂) := Real.log_le_log (gibbsPartFun_pos ℋ₁) hsum
    _ = C + Real.log (gibbsPartFun ℋ₂) := by
        rw [Real.log_mul (Real.exp_pos C).ne' (gibbsPartFun_pos ℋ₂).ne', Real.log_exp]
    _ = Real.log (gibbsPartFun ℋ₂) + C := add_comm _ _

private theorem abs_log_gibbsPartFun_sub_le {n : ℕ} {ℋ₁ ℋ₂ : SimpleGraph (Fin n) → ℝ} {C : ℝ}
    (h : ∀ G, |ℋ₁ G - ℋ₂ G| ≤ C) :
    |Real.log (gibbsPartFun ℋ₁) - Real.log (gibbsPartFun ℋ₂)| ≤ C := by
  have h1 := log_gibbsPartFun_le_add (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) fun G ↦ by
    linarith [(abs_sub_le_iff.1 (h G)).1]
  have h2 := log_gibbsPartFun_le_add (ℋ₁ := ℋ₂) (ℋ₂ := ℋ₁) fun G ↦ by
    linarith [(abs_sub_le_iff.1 (h G)).2]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end PrivateGibbs

/-! ### Section 2: General $k$-parameter Exponential Random Graph Model -/

section GeneralERGM

variable {k : ℕ} {V : Fin k → Type*} [∀ j, Fintype (V j)]

/-- The $k$-parameter ERGM Hamiltonian
$\mathcal{H}_{n;\boldsymbol{\beta}}(G) = n^2 \sum_{j=1}^k \beta_j t(H_j, G)$. -/
noncomputable def ergHamiltonian (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ)
    (G : SimpleGraph (Fin n)) : ℝ := (n : ℝ) ^ 2 * ∑ j, β j * homDensityFin (H j) G
theorem ergHamiltonian_def (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ)
    (G : SimpleGraph (Fin n)) :
    ergHamiltonian n H β G = (n : ℝ) ^ 2 * ∑ j, β j * homDensityFin (H j) G := by rfl

/-- The $k$-parameter ERGM normalizing partition function $Z_{n;\boldsymbol{\beta}}$. -/
noncomputable def ergPartitionFun (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), Real.exp (ergHamiltonian n H β G)
theorem ergPartitionFun_def (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ) :
    ergPartitionFun n H β = ∑ G : SimpleGraph (Fin n), Real.exp (ergHamiltonian n H β G) := by rfl

/-- Positivity of `ergPartitionFun`. -/
theorem ergPartitionFun_pos (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ) :
    0 < ergPartitionFun n H β := gibbsPartFun_pos (ergHamiltonian n H β)

/-- Gibbs probability density $\mu_{n;\boldsymbol{\beta}}(G)$ of the $k$-parameter ERGM. -/
noncomputable def ergDensity (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ)
    (G : SimpleGraph (Fin n)) : ℝ := Real.exp (ergHamiltonian n H β G) / ergPartitionFun n H β
theorem ergDensity_def (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ)
    (G : SimpleGraph (Fin n)) :
    ergDensity n H β G = Real.exp (ergHamiltonian n H β G) / ergPartitionFun n H β := by rfl

/-- Strict positivity of `ergDensity`. -/
theorem ergDensity_pos (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ)
    (G : SimpleGraph (Fin n)) : 0 < ergDensity n H β G := gibbsDens_pos (ergHamiltonian n H β) G

@[simp, grind =]
theorem sum_ergDensity_eq_one (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ) :
    ∑ G : SimpleGraph (Fin n), ergDensity n H β G = 1 :=
  sum_gibbsDens_eq_one (ergHamiltonian n H β)

/-- Gibbs probability measure on `SimpleGraph (Fin n)` for the $k$-parameter ERGM. -/
noncomputable def ergMeasure (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ) :
    Measure (SimpleGraph (Fin n)) :=
  ∑ G : SimpleGraph (Fin n), ENNReal.ofReal (ergDensity n H β G) • Measure.dirac G
theorem ergMeasure_def (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ) :
    ergMeasure n H β =
      ∑ G : SimpleGraph (Fin n), ENNReal.ofReal (ergDensity n H β G) • Measure.dirac G := by rfl

/-- `ergMeasure` is a probability measure on `SimpleGraph (Fin n)`. -/
instance instIsProbabilityMeasureErgMeasure (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ) :
    IsProbabilityMeasure (ergMeasure n H β) := gibbsMeas_isProb (ergHamiltonian n H β)
theorem ergMeasure_apply (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ)
    (S : Set (SimpleGraph (Fin n))) :
    ergMeasure n H β S =
      ∑ G : SimpleGraph (Fin n), S.indicator (fun G ↦ ENNReal.ofReal (ergDensity n H β G)) G :=
  gibbsMeas_apply (ergHamiltonian n H β) S
theorem ergMeasure_apply_of_measurableSet (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ)
    {S : Set (SimpleGraph (Fin n))} (_hS : MeasurableSet S) :
    ergMeasure n H β S =
      ∑ G : SimpleGraph (Fin n), S.indicator (fun G ↦ ENNReal.ofReal (ergDensity n H β G)) G :=
  ergMeasure_apply n H β S

@[simp, grind =]
theorem ergMeasure_singleton (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ)
    (G : SimpleGraph (Fin n)) : ergMeasure n H β {G} = ENNReal.ofReal (ergDensity n H β G) :=
  gibbsMeas_singleton (ergHamiltonian n H β) G

@[simp, grind =]
theorem ergMeasure_real_singleton (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ)
    (G : SimpleGraph (Fin n)) : (ergMeasure n H β).real {G} = ergDensity n H β G :=
  gibbsMeas_real_singleton (ergHamiltonian n H β) G

/-- Bochner expectation under `ergMeasure`. -/
theorem integral_ergMeasure (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ)
    (φ : SimpleGraph (Fin n) → ℝ) :
    ∫ G, φ G ∂ergMeasure n H β = ∑ G : SimpleGraph (Fin n), ergDensity n H β G * φ G :=
  integral_gibbsMeas (ergHamiltonian n H β) φ

/-- Finite-size free energy $\frac{1}{n^2} \ln Z_{n;\boldsymbol{\beta}}$ of the $k$-parameter
ERGM. -/
noncomputable def ergFreeEnergy (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * Real.log (ergPartitionFun n H β)
theorem ergFreeEnergy_def (n : ℕ) (H : ∀ j, SimpleGraph (V j)) (β : Fin k → ℝ) :
    ergFreeEnergy n H β = (1 / (n : ℝ) ^ 2) * Real.log (ergPartitionFun n H β) := by rfl

end GeneralERGM

/-! ### Section 3: Adjacency-configuration and edge-subset representations -/

section AdjacencyConfig

/-- Edge set $\mathcal{E}_n$ of the complete simple graph on `Fin n`. -/
abbrev completeEdgeType (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬e.IsDiag}
theorem completeEdgeType_def (n : ℕ) : completeEdgeType n = {e : Sym2 (Fin n) // ¬e.IsDiag} := by
  rfl

/-- The cardinality of $\mathcal{E}_n$ is $\binom{n}{2}$. -/
theorem card_completeEdgeType (n : ℕ) : Fintype.card (completeEdgeType n) = n.choose 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- Binary edge-configuration space $\mathcal{A}_n = \{0,1\}^{\mathcal{E}_n}$. -/
abbrev AdjConfig (n : ℕ) : Type := completeEdgeType n → Fin 2
theorem AdjConfig_def (n : ℕ) : AdjConfig n = (completeEdgeType n → Fin 2) := by rfl

/-- The cardinality of $\mathcal{A}_n$ is $2^{\binom{n}{2}}$. -/
theorem card_adjConfig (n : ℕ) : Fintype.card (AdjConfig n) = 2 ^ n.choose 2 := by
  rw [Fintype.card_fun, Fintype.card_fin, card_completeEdgeType]

private theorem fin_two_eq_zero_of_ne_one {b : Fin 2} (hb : b ≠ 1) : b = 0 := by ext; omega

/-- Canonical bijection $\mathcal{G}_n \simeq \mathcal{A}_n$ sending a simple graph $G$ on `Fin n`
to its edge-indicator configuration $x \in \{0,1\}^{\mathcal{E}_n}$. -/
noncomputable def graphAdjEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ AdjConfig n where
  toFun G := by classical exact fun e ↦ if e.1 ∈ G.edgeSet then 1 else 0
  invFun x := SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ h : ¬e.IsDiag, x ⟨e, h⟩ = 1}
  left_inv G := by
    classical
    dsimp only
    have hset : {e : Sym2 (Fin n) | ∃ _h : ¬e.IsDiag,
        (if e ∈ G.edgeSet then (1 : Fin 2) else 0) = 1} = G.edgeSet := by
      ext e; constructor
      · rintro ⟨_, he⟩; by_contra hne; simp [hne] at he
      · exact fun he ↦ ⟨G.not_isDiag_of_mem_edgeSet he, by simp [he]⟩
    rw [hset, SimpleGraph.fromEdgeSet_edgeSet]
  right_inv x := by
    classical
    funext e; dsimp only
    have hmem : e.1 ∈ (SimpleGraph.fromEdgeSet
        {a : Sym2 (Fin n) | ∃ h : ¬a.IsDiag, x ⟨a, h⟩ = 1}).edgeSet ↔ x e = 1 := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, h1⟩, _⟩ ↦ h1, fun h1 ↦ ⟨⟨e.2, h1⟩, e.2⟩⟩
    split_ifs with hm
    · exact (hmem.1 hm).symm
    · exact (fin_two_eq_zero_of_ne_one (mt hmem.2 hm)).symm

@[simp, grind =]
theorem graphAdjEquiv_apply_eq_one_iff {n : ℕ} (G : SimpleGraph (Fin n)) (e : completeEdgeType n) :
    graphAdjEquiv n G e = 1 ↔ e.1 ∈ G.edgeSet := by
  classical change (if e.1 ∈ G.edgeSet then (1 : Fin 2) else 0) = 1 ↔ e.1 ∈ G.edgeSet
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem graphAdjEquiv_apply_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) (e : completeEdgeType n) :
    graphAdjEquiv n G e = 0 ↔ e.1 ∉ G.edgeSet := by
  classical change (if e.1 ∈ G.edgeSet then (1 : Fin 2) else 0) = 0 ↔ e.1 ∉ G.edgeSet
  split_ifs with h <;> simp [h]
theorem graphAdjEquiv_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : completeEdgeType n) : graphAdjEquiv n G e = if e.1 ∈ G.edgeSet then 1 else 0 := by
  split_ifs with h
  · exact (graphAdjEquiv_apply_eq_one_iff G e).2 h
  · exact (graphAdjEquiv_apply_eq_zero_iff G e).2 h
theorem graphAdjEquiv_symm_apply {n : ℕ} (x : AdjConfig n) :
    (graphAdjEquiv n).symm x =
      SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ h : ¬e.IsDiag, x ⟨e, h⟩ = 1} := by rfl

@[simp, grind =]
theorem mem_edgeSet_graphAdjEquiv_symm {n : ℕ} (x : AdjConfig n) (e : completeEdgeType n) :
    e.1 ∈ ((graphAdjEquiv n).symm x).edgeSet ↔ x e = 1 := by
  rw [← graphAdjEquiv_apply_eq_one_iff, Equiv.apply_symm_apply]

/-- Canonical bijection $\mathcal{A}_n \simeq \mathcal{P}(\mathcal{E}_n)$. -/
def adjPowerSetEquiv (n : ℕ) : AdjConfig n ≃ Finset (completeEdgeType n) where
  toFun x := Finset.univ.filter (fun e ↦ x e = 1)
  invFun S := fun e ↦ if e ∈ S then 1 else 0
  left_inv x := by
    funext e; by_cases h : x e = 1
    · simp [h]
    · simp [fin_two_eq_zero_of_ne_one h]
  right_inv S := by ext e; dsimp only; by_cases h : e ∈ S <;> simp [h]

@[simp, grind =]
theorem adjPowerSetEquiv_apply {n : ℕ} (x : AdjConfig n) :
    adjPowerSetEquiv n x = Finset.univ.filter (fun e ↦ x e = 1) := by rfl

@[simp, grind =]
theorem adjPowerSetEquiv_symm_apply {n : ℕ} (S : Finset (completeEdgeType n))
    (e : completeEdgeType n) : (adjPowerSetEquiv n).symm S e = if e ∈ S then 1 else 0 := by rfl

theorem mem_adjPowerSetEquiv {n : ℕ} (x : AdjConfig n) (e : completeEdgeType n) :
    e ∈ adjPowerSetEquiv n x ↔ x e = 1 := by simp

private def edgesOfVerts {n : ℕ} (s : Finset (Fin n)) : Finset (completeEdgeType n) :=
  Finset.univ.filter (fun e : completeEdgeType n ↦ ∀ v ∈ e.1, v ∈ s)

private theorem mem_edgesOfVerts {n : ℕ} {s : Finset (Fin n)} {e : completeEdgeType n} :
    e ∈ edgesOfVerts s ↔ ∀ v ∈ e.1, v ∈ s := by simp [edgesOfVerts]

private theorem injOn_edgesOfVerts (n : ℕ) :
    Set.InjOn (edgesOfVerts (n := n)) ((Finset.univ : Finset (Fin n)).powersetCard 3) := by
  intro s₁ hs₁ s₂ hs₂ h12; rw [mem_coe, mem_powersetCard] at hs₁ hs₂; ext v
  have hv_iff (s : Finset (Fin n)) (hs : #s = 3) : v ∈ s ↔ ∃ e ∈ edgesOfVerts s, v ∈ e.1 := by
    refine ⟨fun hv ↦ ?_, fun ⟨e, he, hve⟩ ↦ (mem_edgesOfVerts.1 he) v hve⟩
    have hcard : 0 < #(s.erase v) := by rw [card_erase_of_mem hv, hs]; decide
    obtain ⟨w, hw⟩ := card_pos.1 hcard; rw [mem_erase] at hw
    have hnd : ¬(s(v, w) : Sym2 (Fin n)).IsDiag := by rw [Sym2.mk_isDiag_iff]; exact hw.1.symm
    refine ⟨⟨s(v, w), hnd⟩, mem_edgesOfVerts.2 fun u hu ↦ ?_, Sym2.mem_mk_left v w⟩
    rcases Sym2.mem_iff.1 hu with rfl | rfl <;> [exact hv; exact hw.2]
  rw [hv_iff s₁ hs₁.2, hv_iff s₂ hs₂.2, h12]

private theorem card_edgesOfVerts_of_card_three {n : ℕ} {s : Finset (Fin n)} (hs : #s = 3) :
    #(edgesOfVerts s) = 3 := by
  have hbij : #(edgesOfVerts s) = #(s.powersetCard 2) := by
    refine Finset.card_bij (fun e _ ↦ e.1.toFinset)
      (fun e he ↦ mem_powersetCard.2
        ⟨fun v hv ↦ (mem_edgesOfVerts.1 he) v (Sym2.mem_toFinset.1 hv),
          Sym2.card_toFinset_of_not_isDiag e.1 e.2⟩)
      (fun _ _ _ _ hto ↦ Subtype.ext
        (Sym2.ext fun v ↦ by rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hto])) ?_
    intro t ht; rcases mem_powersetCard.1 ht with ⟨hts, ht2⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 ht2
    have hnd : ¬(s(u, v) : Sym2 (Fin n)).IsDiag := by rw [Sym2.mk_isDiag_iff]; exact huv
    refine ⟨⟨s(u, v), hnd⟩, mem_edgesOfVerts.2 fun w hw ↦ ?_, ?_⟩
    · rcases Sym2.mem_iff.1 hw with hw' | hw' <;> subst hw'
      · exact hts (mem_insert_self w {v})
      · exact hts (mem_insert_of_mem (mem_singleton_self w))
    · ext w; simp [Sym2.mem_toFinset]
  rw [hbij, card_powersetCard, hs]; decide

/-- Family $\mathcal{T}_n$ of $3$-element subsets of $\mathcal{E}_n$ forming triangles. -/
def triangleEdgeSet (n : ℕ) : Finset (Finset (completeEdgeType n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).image
    (fun s ↦ Finset.univ.filter (fun e : completeEdgeType n ↦ ∀ v ∈ e.1, v ∈ s))
theorem triangleEdgeSet_def (n : ℕ) :
    triangleEdgeSet n =
      ((Finset.univ : Finset (Fin n)).powersetCard 3).image
        (fun s ↦ Finset.univ.filter (fun e : completeEdgeType n ↦ ∀ v ∈ e.1, v ∈ s)) := by rfl

/-- Every $\tau \in \mathcal{T}_n$ consists of $3$ edges. -/
theorem card_of_mem_triangleEdgeSet {n : ℕ} {τ : Finset (completeEdgeType n)}
    (hτ : τ ∈ triangleEdgeSet n) : #τ = 3 := by
  change τ ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3).image edgesOfVerts at hτ
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hτ
  exact card_edgesOfVerts_of_card_three (mem_powersetCard.1 hs).2

@[simp, grind =]
theorem card_triangleEdgeSet (n : ℕ) : #(triangleEdgeSet n) = n.choose 3 := by
  change #(((Finset.univ : Finset (Fin n)).powersetCard 3).image edgesOfVerts) = n.choose 3
  rw [card_image_of_injOn (injOn_edgesOfVerts n), card_powersetCard, card_univ, Fintype.card_fin]

/-- The support of `graphAdjEquiv n G` has cardinality `edgeCount G`. -/
theorem card_adjPowerSetEquiv_graphAdjEquiv {n : ℕ} (G : SimpleGraph (Fin n)) :
    #(adjPowerSetEquiv n (graphAdjEquiv n G)) = edgeCount G := by
  classical
  rw [edgeCount_eq_card_edgeFinset, adjPowerSetEquiv_apply]
  refine Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ G.mem_edgeFinset.2 ((graphAdjEquiv_apply_eq_one_iff G e).1 (mem_filter.1 he).2))
    (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
  have he' : e ∈ G.edgeSet := G.mem_edgeFinset.1 he
  exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he'⟩,
    mem_filter.2 ⟨mem_univ _, (graphAdjEquiv_apply_eq_one_iff G _).2 he'⟩, rfl⟩

/-- Summing $x_e$ over $e \in \mathcal{E}_n$ recovers the edge count $E_n(G)$. -/
theorem sum_adjConfig_eq_edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ e : completeEdgeType n, ((graphAdjEquiv n G e : ℕ) : ℝ)) = (edgeCount G : ℝ) := by
  rw [← card_adjPowerSetEquiv_graphAdjEquiv G, adjPowerSetEquiv_apply]
  have hsum : (∑ e : completeEdgeType n, ((graphAdjEquiv n G e : ℕ) : ℝ)) =
      ∑ e ∈ Finset.univ.filter (fun e ↦ graphAdjEquiv n G e = 1), (1 : ℝ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : graphAdjEquiv n G e = 1 <;> [simp [h1]; simp [fin_two_eq_zero_of_ne_one h1]]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem isNClique_three_iff_edgesOfVerts_subset {n : ℕ} (G : SimpleGraph (Fin n))
    {s : Finset (Fin n)} (hs : #s = 3) :
    G.IsNClique 3 s ↔ edgesOfVerts s ⊆ adjPowerSetEquiv n (graphAdjEquiv n G) := by
  rw [isNClique_iff, and_iff_left hs, isClique_iff]
  constructor
  · intro hcliq ⟨e, hnd⟩ he; rw [mem_adjPowerSetEquiv, graphAdjEquiv_apply_eq_one_iff]
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
      exact G.mem_edgeSet.2 (hcliq ((mem_edgesOfVerts.1 he) u (Sym2.mem_mk_left u v))
        ((mem_edgesOfVerts.1 he) v (Sym2.mem_mk_right u v)) hne)
  · intro hsub u hu v hv huv
    have hnd : ¬(s(u, v) : Sym2 (Fin n)).IsDiag := by rw [Sym2.mk_isDiag_iff]; exact huv
    have he : (⟨s(u, v), hnd⟩ : completeEdgeType n) ∈ edgesOfVerts s := by
      rw [mem_edgesOfVerts]; intro w hw; rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
    have hmem := hsub he; rw [mem_adjPowerSetEquiv, graphAdjEquiv_apply_eq_one_iff] at hmem
    exact G.mem_edgeSet.1 hmem

/-- Counting triangles $\tau \in \mathcal{T}_n$ inside the edge support of $G$ recovers
`triangleCount G`. -/
theorem card_filter_subset_triangleEdgeSet_eq_triangleCount {n : ℕ} (G : SimpleGraph (Fin n)) :
    #{τ ∈ triangleEdgeSet n | τ ⊆ adjPowerSetEquiv n (graphAdjEquiv n G)} = triangleCount G := by
  classical
  rw [triangleCount_eq_card_cliqueFinset]
  change #{τ ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3).image edgesOfVerts |
      τ ⊆ adjPowerSetEquiv n (graphAdjEquiv n G)} = #(G.cliqueFinset 3)
  rw [filter_image,
    card_image_of_injOn ((injOn_edgesOfVerts n).mono fun _ h ↦ (mem_filter.1 h).1)]
  congr 1; ext s; simp only [mem_filter, mem_powersetCard, mem_cliqueFinset_iff]
  exact ⟨fun ⟨⟨_, hs⟩, hsub⟩ ↦ (isNClique_three_iff_edgesOfVerts_subset G hs).2 hsub,
    fun hc ↦ ⟨⟨subset_univ s, hc.2⟩, (isNClique_three_iff_edgesOfVerts_subset G hc.2).1 hc⟩⟩

/-- Summing $\prod_{e \in \tau} x_e$ over $\tau \in \mathcal{T}_n$ recovers $T_n(G)$. -/
theorem sum_prod_triangleEdgeSet_eq_triangleCount {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ τ ∈ triangleEdgeSet n, ∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ)) =
      (triangleCount G : ℝ) := by
  rw [← card_filter_subset_triangleEdgeSet_eq_triangleCount G, Finset.card_filter]
  push_cast; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hsub : τ ⊆ adjPowerSetEquiv n (graphAdjEquiv n G)
  · simp only [hsub, ↓reduceIte]
    exact Finset.prod_eq_one fun e he ↦ by simp [(mem_adjPowerSetEquiv _ _).1 (hsub he)]
  · simp only [hsub, ↓reduceIte]; obtain ⟨e, he, hnot⟩ := Finset.not_subset.1 hsub
    refine Finset.prod_eq_zero he ?_
    simp [fin_two_eq_zero_of_ne_one (mt (mem_adjPowerSetEquiv _ _).2 hnot)]

end AdjacencyConfig

/-! ### Section 4: Standard and floor-modified edge-triangle models -/

section EdgeTriangleModels

/-- The standard edge-triangle Hamiltonian
$\mathcal{H}_{n;\alpha,h}(G) = \frac{\alpha}{n} T_n(G) + h E_n(G)$. -/
noncomputable def edgeTriangleHamiltonian (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  (α / (n : ℝ)) * (triangleCount G : ℝ) + h * (edgeCount G : ℝ)
theorem edgeTriangleHamiltonian_def (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    edgeTriangleHamiltonian n α h G =
      (α / (n : ℝ)) * (triangleCount G : ℝ) + h * (edgeCount G : ℝ) := by rfl

/-- For $n > 0$, the $2$-parameter ERGM with $H_1 = K_2$ and $H_2 = K_3$ coincides with
`edgeTriangleHamiltonian n (6 * β₂) (2 * β₁)`. -/
theorem ergHamiltonian_edge_triangle {n : ℕ} (hn : 0 < n) (β₁ β₂ : ℝ) (G : SimpleGraph (Fin n)) :
    ergHamiltonian n (fun j : Fin 2 ↦ (⊤ : SimpleGraph (Fin (j.val + 2)))) ![β₁, β₂] G =
      edgeTriangleHamiltonian n (6 * β₂) (2 * β₁) G := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [ergHamiltonian_def, Fin.sum_univ_two, edgeTriangleHamiltonian_def]
  change (n : ℝ) ^ 2 * (β₁ * homDensityFin (⊤ : SimpleGraph (Fin 2)) G +
      β₂ * homDensityFin (⊤ : SimpleGraph (Fin 3)) G) =
    6 * β₂ / (n : ℝ) * (triangleCount G : ℝ) + 2 * β₁ * (edgeCount G : ℝ)
  rw [homDensityFin_edge, homDensityFin_triangle]; field_simp; ring

/-- For $n > 0$, `edgeTriangleHamiltonian n α h` equals the $2$-parameter ERGM Hamiltonian with
$H_1 = K_2$, $H_2 = K_3$, $\beta_1 = h/2$, and $\beta_2 = \alpha/6$. -/
theorem edgeTriangleHamiltonian_eq_ergHamiltonian {n : ℕ} (hn : 0 < n) (α h : ℝ)
    (G : SimpleGraph (Fin n)) :
    edgeTriangleHamiltonian n α h G =
      ergHamiltonian n (fun j : Fin 2 ↦ (⊤ : SimpleGraph (Fin (j.val + 2))))
        ![h / 2, α / 6] G := by
  rw [ergHamiltonian_edge_triangle hn]; congr 1 <;> ring

/-- Representation of `edgeTriangleHamiltonian` in terms of $x \in \mathcal{A}_n$. -/
theorem edgeTriangleHamiltonian_eq_adjConfig (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    edgeTriangleHamiltonian n α h G =
      (α / (n : ℝ)) * (∑ τ ∈ triangleEdgeSet n, ∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ)) +
        h * (∑ e : completeEdgeType n, ((graphAdjEquiv n G e : ℕ) : ℝ)) := by
  rw [edgeTriangleHamiltonian_def, sum_prod_triangleEdgeSet_eq_triangleCount,
    sum_adjConfig_eq_edgeCount]

/-- Partition function $Z_{n;\alpha,h}$ of the standard edge-triangle model. -/
noncomputable def edgeTrianglePartitionFun (n : ℕ) (α h : ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), Real.exp (edgeTriangleHamiltonian n α h G)
theorem edgeTrianglePartitionFun_def (n : ℕ) (α h : ℝ) :
    edgeTrianglePartitionFun n α h =
      ∑ G : SimpleGraph (Fin n), Real.exp (edgeTriangleHamiltonian n α h G) := by rfl
theorem edgeTrianglePartitionFun_pos (n : ℕ) (α h : ℝ) : 0 < edgeTrianglePartitionFun n α h :=
  gibbsPartFun_pos (edgeTriangleHamiltonian n α h)

/-- Gibbs probability density of the standard edge-triangle model. -/
noncomputable def edgeTriangleDensity (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.exp (edgeTriangleHamiltonian n α h G) / edgeTrianglePartitionFun n α h
theorem edgeTriangleDensity_def (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    edgeTriangleDensity n α h G =
      Real.exp (edgeTriangleHamiltonian n α h G) / edgeTrianglePartitionFun n α h := by rfl
theorem edgeTriangleDensity_pos (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    0 < edgeTriangleDensity n α h G := gibbsDens_pos (edgeTriangleHamiltonian n α h) G

@[simp, grind =]
theorem sum_edgeTriangleDensity_eq_one (n : ℕ) (α h : ℝ) :
    ∑ G : SimpleGraph (Fin n), edgeTriangleDensity n α h G = 1 :=
  sum_gibbsDens_eq_one (edgeTriangleHamiltonian n α h)

/-- Gibbs probability measure $\mathbb{P}_{n;\alpha,h}$ of the standard edge-triangle model. -/
noncomputable def edgeTriangleMeasure (n : ℕ) (α h : ℝ) : Measure (SimpleGraph (Fin n)) :=
  ∑ G : SimpleGraph (Fin n), ENNReal.ofReal (edgeTriangleDensity n α h G) • Measure.dirac G
theorem edgeTriangleMeasure_def (n : ℕ) (α h : ℝ) :
    edgeTriangleMeasure n α h =
      ∑ G : SimpleGraph (Fin n),
        ENNReal.ofReal (edgeTriangleDensity n α h G) • Measure.dirac G := by rfl

instance instIsProbabilityMeasureEdgeTriangleMeasure (n : ℕ) (α h : ℝ) :
    IsProbabilityMeasure (edgeTriangleMeasure n α h) :=
  gibbsMeas_isProb (edgeTriangleHamiltonian n α h)
theorem edgeTriangleMeasure_apply (n : ℕ) (α h : ℝ) (S : Set (SimpleGraph (Fin n))) :
    edgeTriangleMeasure n α h S =
      ∑ G : SimpleGraph (Fin n),
        S.indicator (fun G ↦ ENNReal.ofReal (edgeTriangleDensity n α h G)) G :=
  gibbsMeas_apply (edgeTriangleHamiltonian n α h) S
theorem edgeTriangleMeasure_apply_of_measurableSet (n : ℕ) (α h : ℝ)
    {S : Set (SimpleGraph (Fin n))} (_hS : MeasurableSet S) :
    edgeTriangleMeasure n α h S =
      ∑ G : SimpleGraph (Fin n),
        S.indicator (fun G ↦ ENNReal.ofReal (edgeTriangleDensity n α h G)) G :=
  edgeTriangleMeasure_apply n α h S

@[simp, grind =]
theorem edgeTriangleMeasure_singleton (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    edgeTriangleMeasure n α h {G} = ENNReal.ofReal (edgeTriangleDensity n α h G) :=
  gibbsMeas_singleton (edgeTriangleHamiltonian n α h) G

@[simp, grind =]
theorem edgeTriangleMeasure_real_singleton (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    (edgeTriangleMeasure n α h).real {G} = edgeTriangleDensity n α h G :=
  gibbsMeas_real_singleton (edgeTriangleHamiltonian n α h) G

/-- Bochner expectation under `edgeTriangleMeasure`. -/
theorem integral_edgeTriangleMeasure (n : ℕ) (α h : ℝ) (φ : SimpleGraph (Fin n) → ℝ) :
    ∫ G, φ G ∂edgeTriangleMeasure n α h =
      ∑ G : SimpleGraph (Fin n), edgeTriangleDensity n α h G * φ G :=
  integral_gibbsMeas (edgeTriangleHamiltonian n α h) φ

/-- Finite-size free energy $f_{n;\alpha,h} = \frac{1}{n^2} \ln Z_{n;\alpha,h}$. -/
noncomputable def edgeTriangleFreeEnergy (n : ℕ) (α h : ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * Real.log (edgeTrianglePartitionFun n α h)
theorem edgeTriangleFreeEnergy_def (n : ℕ) (α h : ℝ) :
    edgeTriangleFreeEnergy n α h =
      (1 / (n : ℝ) ^ 2) * Real.log (edgeTrianglePartitionFun n α h) := by rfl

/-- Real floor of the normalized triangle count agrees with natural-number division `T_n / n`. -/
theorem floor_triangleCount_div_eq_natDiv (n : ℕ) (G : SimpleGraph (Fin n)) :
    (⌊(triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ) = ((triangleCount G / n : ℕ) : ℝ) := by
  have h : ⌊(triangleCount G : ℝ) / (n : ℝ)⌋ = ((triangleCount G / n : ℕ) : ℤ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast]; omega
  rw [h, Int.cast_natCast]

/-- The floor-modified edge-triangle Hamiltonian
$\hat{\mathcal{H}}_{n;\alpha,h}(G) = \alpha \lfloor T_n(G) / n \rfloor + h E_n(G)$. -/
noncomputable def modHamiltonian (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  α * (⌊(triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ) + h * (edgeCount G : ℝ)
theorem modHamiltonian_def (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    modHamiltonian n α h G =
      α * (⌊(triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ) + h * (edgeCount G : ℝ) := by rfl

/-- Representation of `modHamiltonian` on the edge-configuration space $\mathcal{A}_n$. -/
theorem modHamiltonian_eq_adjConfig (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    modHamiltonian n α h G =
      α * (⌊(∑ τ ∈ triangleEdgeSet n, ∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ)) / (n : ℝ)⌋ : ℝ) +
        h * (∑ e : completeEdgeType n, ((graphAdjEquiv n G e : ℕ) : ℝ)) := by
  rw [modHamiltonian_def, sum_prod_triangleEdgeSet_eq_triangleCount, sum_adjConfig_eq_edgeCount]

/-- Normalizing partition function $\hat{Z}_{n;\alpha,h}$ of the floor-modified model. -/
noncomputable def modPartitionFun (n : ℕ) (α h : ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), Real.exp (modHamiltonian n α h G)
theorem modPartitionFun_def (n : ℕ) (α h : ℝ) :
    modPartitionFun n α h = ∑ G : SimpleGraph (Fin n), Real.exp (modHamiltonian n α h G) := by rfl
theorem modPartitionFun_pos (n : ℕ) (α h : ℝ) : 0 < modPartitionFun n α h :=
  gibbsPartFun_pos (modHamiltonian n α h)

/-- Gibbs probability density $\hat{\mu}_{n;\alpha,h}$ of the floor-modified model. -/
noncomputable def modDensity (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.exp (modHamiltonian n α h G) / modPartitionFun n α h
theorem modDensity_def (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    modDensity n α h G = Real.exp (modHamiltonian n α h G) / modPartitionFun n α h := by rfl
theorem modDensity_pos (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) : 0 < modDensity n α h G :=
  gibbsDens_pos (modHamiltonian n α h) G

@[simp, grind =]
theorem sum_modDensity_eq_one (n : ℕ) (α h : ℝ) :
    ∑ G : SimpleGraph (Fin n), modDensity n α h G = 1 :=
  sum_gibbsDens_eq_one (modHamiltonian n α h)

/-- Gibbs probability measure $\hat{\mathbb{P}}_{n;\alpha,h}$ of the floor-modified model. -/
noncomputable def modMeasure (n : ℕ) (α h : ℝ) : Measure (SimpleGraph (Fin n)) :=
  ∑ G : SimpleGraph (Fin n), ENNReal.ofReal (modDensity n α h G) • Measure.dirac G
theorem modMeasure_def (n : ℕ) (α h : ℝ) :
    modMeasure n α h =
      ∑ G : SimpleGraph (Fin n), ENNReal.ofReal (modDensity n α h G) • Measure.dirac G := by rfl

instance instIsProbabilityMeasureModMeasure (n : ℕ) (α h : ℝ) :
    IsProbabilityMeasure (modMeasure n α h) := gibbsMeas_isProb (modHamiltonian n α h)
theorem modMeasure_apply (n : ℕ) (α h : ℝ) (S : Set (SimpleGraph (Fin n))) :
    modMeasure n α h S =
      ∑ G : SimpleGraph (Fin n), S.indicator (fun G ↦ ENNReal.ofReal (modDensity n α h G)) G :=
  gibbsMeas_apply (modHamiltonian n α h) S
theorem modMeasure_apply_of_measurableSet (n : ℕ) (α h : ℝ)
    {S : Set (SimpleGraph (Fin n))} (_hS : MeasurableSet S) :
    modMeasure n α h S =
      ∑ G : SimpleGraph (Fin n), S.indicator (fun G ↦ ENNReal.ofReal (modDensity n α h G)) G :=
  modMeasure_apply n α h S

@[simp, grind =]
theorem modMeasure_singleton (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    modMeasure n α h {G} = ENNReal.ofReal (modDensity n α h G) :=
  gibbsMeas_singleton (modHamiltonian n α h) G

@[simp, grind =]
theorem modMeasure_real_singleton (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    (modMeasure n α h).real {G} = modDensity n α h G :=
  gibbsMeas_real_singleton (modHamiltonian n α h) G

/-- Bochner expectation $\hat{\mathbb{E}}_{n;\alpha,h}$ under `modMeasure`. -/
theorem integral_modMeasure (n : ℕ) (α h : ℝ) (φ : SimpleGraph (Fin n) → ℝ) :
    ∫ G, φ G ∂modMeasure n α h = ∑ G : SimpleGraph (Fin n), modDensity n α h G * φ G :=
  integral_gibbsMeas (modHamiltonian n α h) φ

/-- Finite-size free energy $\hat{f}_{n;\alpha,h} = \frac{1}{n^2} \ln \hat{Z}_{n;\alpha,h}$. -/
noncomputable def modFreeEnergy (n : ℕ) (α h : ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * Real.log (modPartitionFun n α h)
theorem modFreeEnergy_def (n : ℕ) (α h : ℝ) :
    modFreeEnergy n α h = (1 / (n : ℝ) ^ 2) * Real.log (modPartitionFun n α h) := by rfl

/-- Closed-form partition function $\hat{Z}_{n;0,h} = (1 + e^h)^{\binom{n}{2}}$ at $\alpha = 0$. -/
theorem modPartitionFun_zero (n : ℕ) (h : ℝ) :
    modPartitionFun n 0 h = (1 + Real.exp h) ^ n.choose 2 := by
  calc modPartitionFun n 0 h
      = ∑ G : SimpleGraph (Fin n), Real.exp (h * (edgeCount G : ℝ)) := by
          simp [modPartitionFun_def, modHamiltonian_def]
    _ = ∑ G : SimpleGraph (Fin n),
          ∏ e : completeEdgeType n, Real.exp (h * ((graphAdjEquiv n G e : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          rw [← sum_adjConfig_eq_edgeCount G, Finset.mul_sum, Real.exp_sum]
    _ = ∑ x : AdjConfig n,
          ∏ e : completeEdgeType n, Real.exp (h * ((x e : ℕ) : ℝ)) :=
          Equiv.sum_comp (graphAdjEquiv n)
            (fun x : AdjConfig n ↦ ∏ e : completeEdgeType n, Real.exp (h * ((x e : ℕ) : ℝ)))
    _ = ∏ _e : completeEdgeType n, ∑ b : Fin 2, Real.exp (h * ((b : ℕ) : ℝ)) :=
          (Fintype.prod_sum
            (fun (_ : completeEdgeType n) (b : Fin 2) ↦ Real.exp (h * ((b : ℕ) : ℝ)))).symm
    _ = (1 + Real.exp h) ^ n.choose 2 := by
          rw [Finset.prod_const, Finset.card_univ, card_completeEdgeType, Fin.sum_univ_two]; simp

/-- Proof that $e^h / (1 + e^h) \in [0, 1]$ for every $h \in \mathbb{R}$. -/
theorem exp_div_one_add_exp_mem_unitInterval (h : ℝ) : Real.exp h / (1 + Real.exp h) ∈ I :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith [Real.exp_pos h]) (by positivity)⟩

/-- At $\alpha = 0$, the floor-modified edge-triangle Gibbs measure coincides with the binomial
random graph `SimpleGraph.binomialRandom (Fin n)` with edge probability $e^h / (1 + e^h)$. -/
theorem modMeasure_zero_eq_binomialRandom (n : ℕ) (h : ℝ) :
    modMeasure n 0 h =
      SimpleGraph.binomialRandom (Fin n)
        ⟨Real.exp h / (1 + Real.exp h), exp_div_one_add_exp_mem_unitInterval h⟩ := by
  set p : I := ⟨Real.exp h / (1 + Real.exp h), exp_div_one_add_exp_mem_unitInterval h⟩
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [modMeasure_singleton, SimpleGraph.binomialRandom_singleton]
  have hp0 : 0 ≤ p.1 := p.2.1; have hq0 : 0 ≤ 1 - p.1 := (σ p).2.1
  have hncard : G.edgeSet.ncard = edgeCount G := (edgeCount_eq_ncard_edgeSet G).symm
  have hcardV : (Nat.card (Fin n)).choose 2 = n.choose 2 := by simp
  rw [hncard, hcardV]
  have hp_coe : (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal p.1 := by
    rw [ENNReal.ofReal, ENNReal.coe_inj]; ext; exact (Real.coe_toNNReal p.1 hp0).symm
  have hq_coe : (unitInterval.toNNReal (σ p) : ℝ≥0∞) = ENNReal.ofReal (1 - p.1) := by
    rw [ENNReal.ofReal, ENNReal.coe_inj]; ext; exact (Real.coe_toNNReal (1 - p.1) hq0).symm
  rw [hp_coe, hq_coe, ← ENNReal.ofReal_pow hp0, ← ENNReal.ofReal_pow hq0,
    ← ENNReal.ofReal_mul (pow_nonneg hp0 _)]
  congr 1
  rw [modDensity_def, modHamiltonian_def, modPartitionFun_zero, zero_mul, zero_add]
  have h1p : 1 - p.1 = 1 / (1 + Real.exp h) := by
    change 1 - Real.exp h / (1 + Real.exp h) = 1 / (1 + Real.exp h)
    have hpos : 1 + Real.exp h ≠ 0 := by positivity
    field_simp; ring
  rw [h1p]
  change Real.exp (h * (edgeCount G : ℝ)) / (1 + Real.exp h) ^ n.choose 2 =
    (Real.exp h / (1 + Real.exp h)) ^ edgeCount G *
      (1 / (1 + Real.exp h)) ^ (n.choose 2 - edgeCount G)
  rw [div_pow, div_pow, one_pow, mul_comm h, Real.exp_nat_mul,
    div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_of_le (edgeCount_le_choose_two G)]

@[simp, grind =]
theorem edgeTriangleMeasure_zero_eq_modMeasure_zero (n : ℕ) (h : ℝ) :
    edgeTriangleMeasure n 0 h = modMeasure n 0 h := by
  refine Measure.ext_of_singleton fun G ↦ ?_
  simp [edgeTriangleMeasure_singleton, modMeasure_singleton, edgeTriangleDensity_def,
    modDensity_def, edgeTrianglePartitionFun_def, modPartitionFun_def,
    edgeTriangleHamiltonian_def, modHamiltonian_def]

/-- Exact difference between the standard and floor-modified Hamiltonians. -/
theorem edgeTriangleHamiltonian_sub_modHamiltonian (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    edgeTriangleHamiltonian n α h G - modHamiltonian n α h G =
      α * Int.fract ((triangleCount G : ℝ) / (n : ℝ)) := by
  rw [edgeTriangleHamiltonian_def, modHamiltonian_def, Int.fract]; ring

/-- Log-partition-function bound $|\ln \hat{Z}_{n;\alpha,h} - \ln Z_{n;\alpha,h}| \le |\alpha|$. -/
theorem abs_log_modPartitionFun_sub_le (n : ℕ) (α h : ℝ) :
    |Real.log (modPartitionFun n α h) - Real.log (edgeTrianglePartitionFun n α h)| ≤ |α| := by
  refine abs_log_gibbsPartFun_sub_le fun G ↦ ?_
  have hdiff : modHamiltonian n α h G - edgeTriangleHamiltonian n α h G =
      -(α * Int.fract ((triangleCount G : ℝ) / (n : ℝ))) := by
    linarith [edgeTriangleHamiltonian_sub_modHamiltonian n α h G]
  rw [hdiff, abs_neg, abs_mul,
    abs_of_nonneg (Int.fract_nonneg ((triangleCount G : ℝ) / (n : ℝ)))]
  exact mul_le_of_le_one_right (abs_nonneg α) (Int.fract_lt_one _).le

/-- Finite-size free-energy sandwich
$|\hat{f}_{n;\alpha,h} - f_{n;\alpha,h}| \le |\alpha| / n^2$. -/
theorem abs_modFreeEnergy_sub_edgeTriangleFreeEnergy_le (n : ℕ) (α h : ℝ) :
    |modFreeEnergy n α h - edgeTriangleFreeEnergy n α h| ≤ |α| / (n : ℝ) ^ 2 := by
  rw [modFreeEnergy_def, edgeTriangleFreeEnergy_def, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (abs_log_modPartitionFun_sub_le n α h) (sq_nonneg _)

end EdgeTriangleModels

/-! ### Section 5: 3-parameter floor-modified and unmodified ERGMs -/

section ThreeParameterModel

variable {V₃ : Type*} [Fintype V₃]

/-- The 3-parameter floor-modified ERGM Hamiltonian
$\hat{\mathcal{H}}_{n;\beta_1,\beta_2,\beta_3}(G) =
\beta_3 n^2 t(H_3, G) + \beta_2 \lfloor n^2 t(K_3, G) \rfloor + \beta_1 n^2 t(K_2, G)$. -/
noncomputable def modHamiltonian3p (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (G : SimpleGraph (Fin n)) : ℝ :=
  β₃ * (n : ℝ) ^ 2 * homDensityFin H₃ G +
    β₂ * (⌊(n : ℝ) ^ 2 * homDensityFin (⊤ : SimpleGraph (Fin 3)) G⌋ : ℝ) +
    β₁ * (n : ℝ) ^ 2 * homDensityFin (⊤ : SimpleGraph (Fin 2)) G
theorem modHamiltonian3p_def (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (G : SimpleGraph (Fin n)) :
    modHamiltonian3p n H₃ β₁ β₂ β₃ G =
      β₃ * (n : ℝ) ^ 2 * homDensityFin H₃ G +
        β₂ * (⌊(n : ℝ) ^ 2 * homDensityFin (⊤ : SimpleGraph (Fin 3)) G⌋ : ℝ) +
        β₁ * (n : ℝ) ^ 2 * homDensityFin (⊤ : SimpleGraph (Fin 2)) G := by rfl

/-- The unmodified 3-parameter ERGM Hamiltonian with $H_1 = K_2$, $H_2 = K_3$, and $H_3$. -/
noncomputable def ergHamiltonian3p (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (G : SimpleGraph (Fin n)) : ℝ :=
  β₃ * (n : ℝ) ^ 2 * homDensityFin H₃ G +
    β₂ * (n : ℝ) ^ 2 * homDensityFin (⊤ : SimpleGraph (Fin 3)) G +
    β₁ * (n : ℝ) ^ 2 * homDensityFin (⊤ : SimpleGraph (Fin 2)) G
theorem ergHamiltonian3p_def (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (G : SimpleGraph (Fin n)) :
    ergHamiltonian3p n H₃ β₁ β₂ β₃ G =
      β₃ * (n : ℝ) ^ 2 * homDensityFin H₃ G +
        β₂ * (n : ℝ) ^ 2 * homDensityFin (⊤ : SimpleGraph (Fin 3)) G +
        β₁ * (n : ℝ) ^ 2 * homDensityFin (⊤ : SimpleGraph (Fin 2)) G := by rfl

/-- Normalizing partition function of the 3-parameter floor-modified ERGM. -/
noncomputable def modPartitionFun3p (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), Real.exp (modHamiltonian3p n H₃ β₁ β₂ β₃ G)
theorem modPartitionFun3p_def (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    modPartitionFun3p n H₃ β₁ β₂ β₃ =
      ∑ G : SimpleGraph (Fin n), Real.exp (modHamiltonian3p n H₃ β₁ β₂ β₃ G) := by rfl
theorem modPartitionFun3p_pos (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    0 < modPartitionFun3p n H₃ β₁ β₂ β₃ := gibbsPartFun_pos (modHamiltonian3p n H₃ β₁ β₂ β₃)

/-- Normalizing partition function of the unmodified 3-parameter ERGM. -/
noncomputable def ergPartitionFun3p (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), Real.exp (ergHamiltonian3p n H₃ β₁ β₂ β₃ G)
theorem ergPartitionFun3p_def (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    ergPartitionFun3p n H₃ β₁ β₂ β₃ =
      ∑ G : SimpleGraph (Fin n), Real.exp (ergHamiltonian3p n H₃ β₁ β₂ β₃ G) := by rfl
theorem ergPartitionFun3p_pos (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    0 < ergPartitionFun3p n H₃ β₁ β₂ β₃ := gibbsPartFun_pos (ergHamiltonian3p n H₃ β₁ β₂ β₃)

/-- Gibbs probability density of the 3-parameter floor-modified ERGM. -/
noncomputable def modDensity3p (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (G : SimpleGraph (Fin n)) : ℝ :=
  Real.exp (modHamiltonian3p n H₃ β₁ β₂ β₃ G) / modPartitionFun3p n H₃ β₁ β₂ β₃
theorem modDensity3p_def (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (G : SimpleGraph (Fin n)) :
    modDensity3p n H₃ β₁ β₂ β₃ G =
      Real.exp (modHamiltonian3p n H₃ β₁ β₂ β₃ G) / modPartitionFun3p n H₃ β₁ β₂ β₃ := by rfl
theorem modDensity3p_pos (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (G : SimpleGraph (Fin n)) : 0 < modDensity3p n H₃ β₁ β₂ β₃ G :=
  gibbsDens_pos (modHamiltonian3p n H₃ β₁ β₂ β₃) G

@[simp, grind =]
theorem sum_modDensity3p_eq_one (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    ∑ G : SimpleGraph (Fin n), modDensity3p n H₃ β₁ β₂ β₃ G = 1 :=
  sum_gibbsDens_eq_one (modHamiltonian3p n H₃ β₁ β₂ β₃)

/-- Gibbs probability measure $\hat{\mathbb{P}}_{n;\beta_1,\beta_2,\beta_3}$ of the 3-parameter
floor-modified ERGM. -/
noncomputable def modMeasure3p (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    Measure (SimpleGraph (Fin n)) :=
  ∑ G : SimpleGraph (Fin n), ENNReal.ofReal (modDensity3p n H₃ β₁ β₂ β₃ G) • Measure.dirac G
theorem modMeasure3p_def (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    modMeasure3p n H₃ β₁ β₂ β₃ =
      ∑ G : SimpleGraph (Fin n),
        ENNReal.ofReal (modDensity3p n H₃ β₁ β₂ β₃ G) • Measure.dirac G := by rfl

instance instIsProbabilityMeasureModMeasure3p (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    IsProbabilityMeasure (modMeasure3p n H₃ β₁ β₂ β₃) :=
  gibbsMeas_isProb (modHamiltonian3p n H₃ β₁ β₂ β₃)
theorem modMeasure3p_apply (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (S : Set (SimpleGraph (Fin n))) :
    modMeasure3p n H₃ β₁ β₂ β₃ S =
      ∑ G : SimpleGraph (Fin n),
        S.indicator (fun G ↦ ENNReal.ofReal (modDensity3p n H₃ β₁ β₂ β₃ G)) G :=
  gibbsMeas_apply (modHamiltonian3p n H₃ β₁ β₂ β₃) S
theorem modMeasure3p_apply_of_measurableSet (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    {S : Set (SimpleGraph (Fin n))} (_hS : MeasurableSet S) :
    modMeasure3p n H₃ β₁ β₂ β₃ S =
      ∑ G : SimpleGraph (Fin n),
        S.indicator (fun G ↦ ENNReal.ofReal (modDensity3p n H₃ β₁ β₂ β₃ G)) G :=
  modMeasure3p_apply n H₃ β₁ β₂ β₃ S

@[simp, grind =]
theorem modMeasure3p_singleton (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (G : SimpleGraph (Fin n)) :
    modMeasure3p n H₃ β₁ β₂ β₃ {G} = ENNReal.ofReal (modDensity3p n H₃ β₁ β₂ β₃ G) :=
  gibbsMeas_singleton (modHamiltonian3p n H₃ β₁ β₂ β₃) G

@[simp, grind =]
theorem modMeasure3p_real_singleton (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (G : SimpleGraph (Fin n)) :
    (modMeasure3p n H₃ β₁ β₂ β₃).real {G} = modDensity3p n H₃ β₁ β₂ β₃ G :=
  gibbsMeas_real_singleton (modHamiltonian3p n H₃ β₁ β₂ β₃) G

/-- Bochner expectation under `modMeasure3p`. -/
theorem integral_modMeasure3p (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (φ : SimpleGraph (Fin n) → ℝ) :
    ∫ G, φ G ∂modMeasure3p n H₃ β₁ β₂ β₃ =
      ∑ G : SimpleGraph (Fin n), modDensity3p n H₃ β₁ β₂ β₃ G * φ G :=
  integral_gibbsMeas (modHamiltonian3p n H₃ β₁ β₂ β₃) φ

/-- Finite-size free energy of the 3-parameter floor-modified ERGM. -/
noncomputable def modFreeEnergy3p (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * Real.log (modPartitionFun3p n H₃ β₁ β₂ β₃)
theorem modFreeEnergy3p_def (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    modFreeEnergy3p n H₃ β₁ β₂ β₃ =
      (1 / (n : ℝ) ^ 2) * Real.log (modPartitionFun3p n H₃ β₁ β₂ β₃) := by rfl

/-- Finite-size free energy of the unmodified 3-parameter ERGM. -/
noncomputable def ergFreeEnergy3p (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * Real.log (ergPartitionFun3p n H₃ β₁ β₂ β₃)
theorem ergFreeEnergy3p_def (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    ergFreeEnergy3p n H₃ β₁ β₂ β₃ =
      (1 / (n : ℝ) ^ 2) * Real.log (ergPartitionFun3p n H₃ β₁ β₂ β₃) := by rfl

/-- Explicit count formula for `modHamiltonian3p`. -/
theorem modHamiltonian3p_eq_counts (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ)
    (G : SimpleGraph (Fin n)) :
    modHamiltonian3p n H₃ β₁ β₂ β₃ G =
      β₃ * (n : ℝ) ^ 2 * homDensityFin H₃ G +
        β₂ * (⌊6 * (triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ) + 2 * β₁ * (edgeCount G : ℝ) := by
  rw [modHamiltonian3p_def, sq_mul_homDensityFin_triangle, mul_assoc β₁,
    sq_mul_homDensityFin_edge]; ring

@[simp, grind =]
theorem modHamiltonian3p_zero_third (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ β₂ : ℝ)
    (G : SimpleGraph (Fin n)) :
    modHamiltonian3p n H₃ β₁ β₂ 0 G =
      β₂ * (⌊6 * (triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ) + 2 * β₁ * (edgeCount G : ℝ) := by
  rw [modHamiltonian3p_eq_counts]; ring

@[simp, grind =]
theorem modMeasure3p_zero_zero_eq_modMeasure (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ : ℝ) :
    modMeasure3p n H₃ β₁ 0 0 = modMeasure n 0 (2 * β₁) := by
  have hH : ∀ G, modHamiltonian3p n H₃ β₁ 0 0 G = modHamiltonian n 0 (2 * β₁) G := fun G ↦ by
    rw [modHamiltonian3p_zero_third, modHamiltonian_def]; ring
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [modMeasure3p_singleton, modMeasure_singleton]
  simp only [modDensity3p_def, modDensity_def, modPartitionFun3p_def, modPartitionFun_def, hH]

/-- At $\beta_2 = \beta_3 = 0$, `modMeasure3p` specializes to `SimpleGraph.binomialRandom (Fin n)`
with edge probability $e^{2\beta_1} / (1 + e^{2\beta_1})$. -/
theorem modMeasure3p_zero_zero_eq_binomialRandom (n : ℕ) (H₃ : SimpleGraph V₃) (β₁ : ℝ) :
    modMeasure3p n H₃ β₁ 0 0 =
      SimpleGraph.binomialRandom (Fin n)
        ⟨Real.exp (2 * β₁) / (1 + Real.exp (2 * β₁)),
          exp_div_one_add_exp_mem_unitInterval (2 * β₁)⟩ := by
  rw [modMeasure3p_zero_zero_eq_modMeasure, modMeasure_zero_eq_binomialRandom]

/-- Free-energy sandwich for the 3-parameter floor-modified ERGM:
$|\hat{f}_{n;\beta_1,\beta_2,\beta_3} - f_{n;\beta_1,\beta_2,\beta_3}| \le |\beta_2| / n^2$. -/
theorem abs_modFreeEnergy3p_sub_ergFreeEnergy3p_le (n : ℕ) (H₃ : SimpleGraph V₃)
    (β₁ β₂ β₃ : ℝ) :
    |modFreeEnergy3p n H₃ β₁ β₂ β₃ - ergFreeEnergy3p n H₃ β₁ β₂ β₃| ≤
      |β₂| / (n : ℝ) ^ 2 := by
  have hlog : |Real.log (modPartitionFun3p n H₃ β₁ β₂ β₃) -
      Real.log (ergPartitionFun3p n H₃ β₁ β₂ β₃)| ≤ |β₂| := by
    refine abs_log_gibbsPartFun_sub_le fun G ↦ ?_
    set x := (n : ℝ) ^ 2 * homDensityFin (⊤ : SimpleGraph (Fin 3)) G
    have hdiff : modHamiltonian3p n H₃ β₁ β₂ β₃ G - ergHamiltonian3p n H₃ β₁ β₂ β₃ G =
        -(β₂ * Int.fract x) := by
      rw [modHamiltonian3p_def, ergHamiltonian3p_def, Int.fract]; ring
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (Int.fract_nonneg x)]
    exact mul_le_of_le_one_right (abs_nonneg β₂) (Int.fract_lt_one x).le
  rw [modFreeEnergy3p_def, ergFreeEnergy3p_def, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hlog (sq_nonneg _)

end ThreeParameterModel

/-! ### Section 6: Scaled cumulant generating function, derivatives, and tilt comparison -/

section ScaledCGF

/-- Integer part $\lfloor T_n(G) / n \rfloor$ of the normalized triangle count. -/
noncomputable def floorTriangleRV (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  (⌊(triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ)
theorem floorTriangleRV_def (n : ℕ) (G : SimpleGraph (Fin n)) :
    floorTriangleRV n G = (⌊(triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ) := by rfl

/-- Fractional part $\{T_n(G) / n\} \in [0, 1)$ of the normalized triangle count. -/
noncomputable def fractTriangleRV (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  Int.fract ((triangleCount G : ℝ) / (n : ℝ))
theorem fractTriangleRV_def (n : ℕ) (G : SimpleGraph (Fin n)) :
    fractTriangleRV n G = Int.fract ((triangleCount G : ℝ) / (n : ℝ)) := by rfl

theorem fractTriangleRV_nonneg (n : ℕ) (G : SimpleGraph (Fin n)) : 0 ≤ fractTriangleRV n G :=
  Int.fract_nonneg _

theorem fractTriangleRV_lt_one (n : ℕ) (G : SimpleGraph (Fin n)) : fractTriangleRV n G < 1 :=
  Int.fract_lt_one _

/-- Decomposition $T_n(G) / n = \lfloor T_n(G) / n \rfloor + \{T_n(G) / n\}$. -/
theorem floorTriangleRV_add_fractTriangleRV (n : ℕ) (G : SimpleGraph (Fin n)) :
    floorTriangleRV n G + fractTriangleRV n G = (triangleCount G : ℝ) / (n : ℝ) :=
  Int.floor_add_fract _

/-- Centered and rescaled triangle statistic under `modMeasure`. -/
noncomputable def normTriangleStat (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.sqrt 6 *
    ((triangleCount G : ℝ) / (n : ℝ) -
      ∫ G', ((triangleCount G' : ℝ) / (n : ℝ)) ∂modMeasure n α h) / (n : ℝ)
theorem normTriangleStat_def (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    normTriangleStat n α h G =
      Real.sqrt 6 *
        ((triangleCount G : ℝ) / (n : ℝ) -
          ∫ G', ((triangleCount G' : ℝ) / (n : ℝ)) ∂modMeasure n α h) / (n : ℝ) := by rfl

/-- Centered and rescaled triangle statistic under `modMeasure3p`. -/
noncomputable def normTriangleStat3p (n : ℕ) {V₃ : Type*} [Fintype V₃] (H₃ : SimpleGraph V₃)
    (β₁ β₂ β₃ : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.sqrt 6 *
    ((triangleCount G : ℝ) / (n : ℝ) -
      ∫ G', ((triangleCount G' : ℝ) / (n : ℝ)) ∂modMeasure3p n H₃ β₁ β₂ β₃) / (n : ℝ)
theorem normTriangleStat3p_def (n : ℕ) {V₃ : Type*} [Fintype V₃] (H₃ : SimpleGraph V₃)
    (β₁ β₂ β₃ : ℝ) (G : SimpleGraph (Fin n)) :
    normTriangleStat3p n H₃ β₁ β₂ β₃ G =
      Real.sqrt 6 *
        ((triangleCount G : ℝ) / (n : ℝ) -
          ∫ G', ((triangleCount G' : ℝ) / (n : ℝ)) ∂modMeasure3p n H₃ β₁ β₂ β₃) / (n : ℝ) := by
  rfl

/-- Centered and rescaled integer-part triangle statistic $W_n(G)$ under `modMeasure`. -/
noncomputable def normFloorTriangleStat (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.sqrt 6 *
    (floorTriangleRV n G - ∫ G', floorTriangleRV n G' ∂modMeasure n α h) / (n : ℝ)
theorem normFloorTriangleStat_def (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    normFloorTriangleStat n α h G =
      Real.sqrt 6 *
        (floorTriangleRV n G - ∫ G', floorTriangleRV n G' ∂modMeasure n α h) / (n : ℝ) := by rfl

/-- Decomposition of `normTriangleStat` into `normFloorTriangleStat` plus the bounded
fractional-part fluctuation. -/
theorem normTriangleStat_eq_add_fract (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    normTriangleStat n α h G =
      normFloorTriangleStat n α h G +
        Real.sqrt 6 *
          (fractTriangleRV n G - ∫ G', fractTriangleRV n G' ∂modMeasure n α h) / (n : ℝ) := by
  rw [normTriangleStat_def, normFloorTriangleStat_def]
  have hfun : (fun G' : SimpleGraph (Fin n) ↦ (triangleCount G' : ℝ) / (n : ℝ)) =
      fun G' ↦ floorTriangleRV n G' + fractTriangleRV n G' :=
    funext fun G' ↦ (floorTriangleRV_add_fractTriangleRV n G').symm
  rw [hfun, integral_add Integrable.of_finite Integrable.of_finite,
    ← floorTriangleRV_add_fractTriangleRV n G]; ring

/-- Scaled cumulant generating function
$c_n(t) = 6 n^{-2} \ln \hat{\mathbb{E}}_{n;\alpha,h}[\exp(t \lfloor T_n / n \rfloor)]$. -/
noncomputable def scaledCGF (n : ℕ) (α h t : ℝ) : ℝ :=
  6 * ((n : ℝ) ^ 2)⁻¹ *
    Real.log (∫ G, Real.exp (t * floorTriangleRV n G) ∂modMeasure n α h)
theorem scaledCGF_def (n : ℕ) (α h t : ℝ) :
    scaledCGF n α h t =
      6 * ((n : ℝ) ^ 2)⁻¹ *
        Real.log (∫ G, Real.exp (t * floorTriangleRV n G) ∂modMeasure n α h) := by rfl

/-- Moment generating function of `floorTriangleRV` under `modMeasure` as a partition-function
ratio $\hat{Z}_{n;\alpha+t,h} / \hat{Z}_{n;\alpha,h}$. -/
theorem integral_exp_mul_floorTriangleRV (n : ℕ) (α h t : ℝ) :
    ∫ G, Real.exp (t * floorTriangleRV n G) ∂modMeasure n α h =
      modPartitionFun n (α + t) h / modPartitionFun n α h := by
  rw [integral_modMeasure, modPartitionFun_def]
  simp_rw [modDensity_def, div_mul_eq_mul_div, ← Finset.sum_div, ← Real.exp_add]
  congr 1; refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [modHamiltonian_def, modHamiltonian_def, ← floorTriangleRV_def]; congr 1; ring

/-- Exact free-energy shift identity
$c_n(t) = 6 (\hat{f}_{n;\alpha+t,h} - \hat{f}_{n;\alpha,h})$ for all $n \in \mathbb{N}$. -/
theorem scaledCGF_eq_sub_modFreeEnergy (n : ℕ) (α h t : ℝ) :
    scaledCGF n α h t = 6 * (modFreeEnergy n (α + t) h - modFreeEnergy n α h) := by
  rw [scaledCGF_def, integral_exp_mul_floorTriangleRV,
    Real.log_div (modPartitionFun_pos n (α + t) h).ne' (modPartitionFun_pos n α h).ne',
    modFreeEnergy_def, modFreeEnergy_def]; ring

@[simp, grind =]
theorem scaledCGF_zero (n : ℕ) (α h : ℝ) : scaledCGF n α h 0 = 0 := by
  rw [scaledCGF_eq_sub_modFreeEnergy, add_zero, sub_self, mul_zero]

/-- Real-analyticity of $a \mapsto \hat{Z}_{n;a,h}$ at every $a \in \mathbb{R}$. -/
theorem analyticAt_modPartitionFun (n : ℕ) (h α : ℝ) :
    AnalyticAt ℝ (fun a ↦ modPartitionFun n a h) α := by
  unfold modPartitionFun modHamiltonian; fun_prop

/-- Real-analyticity of $a \mapsto \hat{f}_{n;a,h}$ at every $a \in \mathbb{R}$. -/
theorem analyticAt_modFreeEnergy (n : ℕ) (h α : ℝ) :
    AnalyticAt ℝ (fun a ↦ modFreeEnergy n a h) α := by
  unfold modFreeEnergy
  exact analyticAt_const.mul ((analyticAt_modPartitionFun n h α).log (modPartitionFun_pos n α h))

/-- Real-analyticity of $t \mapsto \hat{f}_{n;\alpha+t,h}$ at every $t \in \mathbb{R}$. -/
theorem analyticAt_modFreeEnergy_add (n : ℕ) (α h t : ℝ) :
    AnalyticAt ℝ (fun s ↦ modFreeEnergy n (α + s) h) t :=
  (analyticAt_modFreeEnergy n h (α + t)).comp (analyticAt_const.add analyticAt_id)

/-- Real-analyticity of the scaled cumulant generating function $t \mapsto c_n(t)$. -/
theorem analyticAt_scaledCGF (n : ℕ) (α h t : ℝ) : AnalyticAt ℝ (scaledCGF n α h) t := by
  rw [show scaledCGF n α h = fun s ↦ 6 * (modFreeEnergy n (α + s) h - modFreeEnergy n α h) from
    funext (scaledCGF_eq_sub_modFreeEnergy n α h)]
  exact analyticAt_const.mul ((analyticAt_modFreeEnergy_add n α h t).sub analyticAt_const)

/-- Smoothness ($C^\infty$) of $a \mapsto \hat{f}_{n;a,h}$ on $\mathbb{R}$. -/
theorem contDiff_modFreeEnergy (n : ℕ) (h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a ↦ modFreeEnergy n a h) :=
  contDiff_iff_contDiffAt.2 fun α ↦ (analyticAt_modFreeEnergy n h α).contDiffAt

/-- Smoothness ($C^\infty$) of $t \mapsto c_n(t)$ on $\mathbb{R}$. -/
theorem contDiff_scaledCGF (n : ℕ) (α h : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledCGF n α h) :=
  contDiff_iff_contDiffAt.2 fun t ↦ (analyticAt_scaledCGF n α h t).contDiffAt

private theorem hasDerivAt_modHamiltonian (n : ℕ) (α h : ℝ) (G : SimpleGraph (Fin n)) :
    HasDerivAt (fun a ↦ modHamiltonian n a h G) (floorTriangleRV n G) α := by
  unfold modHamiltonian
  simpa [floorTriangleRV_def] using
    ((hasDerivAt_id α).mul_const (⌊(triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ)).add_const
      (h * (edgeCount G : ℝ))

private theorem hasDerivAt_modPartitionFun (n : ℕ) (α h : ℝ) :
    HasDerivAt (fun a ↦ modPartitionFun n a h)
      (∑ G : SimpleGraph (Fin n), floorTriangleRV n G * Real.exp (modHamiltonian n α h G)) α := by
  unfold modPartitionFun
  exact HasDerivAt.fun_sum fun G _ ↦ by
    simpa [mul_comm] using (hasDerivAt_modHamiltonian n α h G).exp

private theorem hasDerivAt_num1_modPartitionFun (n : ℕ) (α h : ℝ) :
    HasDerivAt
      (fun a ↦ ∑ G : SimpleGraph (Fin n), floorTriangleRV n G * Real.exp (modHamiltonian n a h G))
      (∑ G : SimpleGraph (Fin n),
        (floorTriangleRV n G) ^ 2 * Real.exp (modHamiltonian n α h G)) α :=
  HasDerivAt.fun_sum fun G _ ↦ by
    convert ((hasDerivAt_modHamiltonian n α h G).exp).const_mul (floorTriangleRV n G) using 1
    ring

/-- First parameter derivative of `modFreeEnergy`:
$\partial_\alpha \hat{f}_{n;\alpha,h} =
\hat{\mathbb{E}}_{n;\alpha,h}(\lfloor T_n / n \rfloor) / n^2$. -/
theorem hasDerivAt_modFreeEnergy (n : ℕ) (α h : ℝ) :
    HasDerivAt (fun a ↦ modFreeEnergy n a h)
      ((∫ G, floorTriangleRV n G ∂modMeasure n α h) / (n : ℝ) ^ 2) α := by
  unfold modFreeEnergy
  have hlog := (hasDerivAt_modPartitionFun n α h).log (modPartitionFun_pos n α h).ne'
  refine (hlog.const_mul (1 / (n : ℝ) ^ 2)).congr_deriv ?_
  rw [integral_modMeasure]; simp_rw [modDensity_def, div_mul_eq_mul_div, ← Finset.sum_div]
  have hsum : (∑ G : SimpleGraph (Fin n),
        floorTriangleRV n G * Real.exp (modHamiltonian n α h G)) =
      ∑ G : SimpleGraph (Fin n), Real.exp (modHamiltonian n α h G) * floorTriangleRV n G :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum]; ring

/-- First derivative formula for `modFreeEnergy` with respect to $\alpha$. -/
theorem deriv_modFreeEnergy (n : ℕ) (α h : ℝ) :
    deriv (fun a ↦ modFreeEnergy n a h) α =
      (∫ G, floorTriangleRV n G ∂modMeasure n α h) / (n : ℝ) ^ 2 :=
  (hasDerivAt_modFreeEnergy n α h).deriv

/-- Second parameter derivative of `modFreeEnergy`:
$\partial_{\alpha\alpha} \hat{f}_{n;\alpha,h} =
\mathrm{Var}_{n;\alpha,h}(\lfloor T_n / n \rfloor) / n^2$. -/
theorem hasDerivAt_deriv_modFreeEnergy (n : ℕ) (α h : ℝ) :
    HasDerivAt (deriv (fun a ↦ modFreeEnergy n a h))
      (ProbabilityTheory.variance (floorTriangleRV n) (modMeasure n α h) / (n : ℝ) ^ 2) α := by
  have heq : deriv (fun a ↦ modFreeEnergy n a h) =
      fun a ↦ ((∑ G : SimpleGraph (Fin n),
        floorTriangleRV n G * Real.exp (modHamiltonian n a h G)) /
        modPartitionFun n a h) / (n : ℝ) ^ 2 := by
    funext a; rw [deriv_modFreeEnergy, integral_modMeasure]
    simp_rw [modDensity_def, div_mul_eq_mul_div, ← Finset.sum_div, mul_comm (Real.exp _)]
  rw [heq]
  have hquot := (hasDerivAt_num1_modPartitionFun n α h).div
    (hasDerivAt_modPartitionFun n α h) (modPartitionFun_pos n α h).ne'
  refine (hquot.div_const ((n : ℝ) ^ 2)).congr_deriv ?_
  have hvar : ProbabilityTheory.variance (floorTriangleRV n) (modMeasure n α h) =
      (∫ G, (floorTriangleRV n G) ^ 2 ∂modMeasure n α h) -
        (∫ G, floorTriangleRV n G ∂modMeasure n α h) ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete]; rfl
  rw [hvar, integral_modMeasure, integral_modMeasure]
  simp_rw [modDensity_def, div_mul_eq_mul_div, ← Finset.sum_div]
  have hZ : modPartitionFun n α h ≠ 0 := (modPartitionFun_pos n α h).ne'
  have hs1 : (∑ G : SimpleGraph (Fin n),
        floorTriangleRV n G * Real.exp (modHamiltonian n α h G)) =
      ∑ G : SimpleGraph (Fin n), Real.exp (modHamiltonian n α h G) * floorTriangleRV n G :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hs2 : (∑ G : SimpleGraph (Fin n),
        (floorTriangleRV n G) ^ 2 * Real.exp (modHamiltonian n α h G)) =
      ∑ G : SimpleGraph (Fin n),
        Real.exp (modHamiltonian n α h G) * (floorTriangleRV n G) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hs1, hs2]; field_simp [hZ]

/-- Second derivative formula for `modFreeEnergy` with respect to $\alpha$. -/
theorem deriv_deriv_modFreeEnergy (n : ℕ) (α h : ℝ) :
    deriv (deriv (fun a ↦ modFreeEnergy n a h)) α =
      ProbabilityTheory.variance (floorTriangleRV n) (modMeasure n α h) / (n : ℝ) ^ 2 :=
  (hasDerivAt_deriv_modFreeEnergy n α h).deriv

/-- First derivative of `scaledCGF` as $6 \partial_\alpha \hat{f}_{n;\alpha+t,h}$. -/
theorem hasDerivAt_scaledCGF (n : ℕ) (α h t : ℝ) :
    HasDerivAt (scaledCGF n α h) (6 * deriv (fun a ↦ modFreeEnergy n a h) (α + t)) t := by
  rw [show scaledCGF n α h = fun s ↦ 6 * (modFreeEnergy n (α + s) h - modFreeEnergy n α h) from
    funext (scaledCGF_eq_sub_modFreeEnergy n α h)]
  have hcomp : HasDerivAt (fun s ↦ modFreeEnergy n (α + s) h)
      (((∫ G, floorTriangleRV n G ∂modMeasure n (α + t) h) / (n : ℝ) ^ 2) * 1) t :=
    (hasDerivAt_modFreeEnergy n (α + t) h).comp t ((hasDerivAt_id t).const_add α)
  refine ((hcomp.sub_const (modFreeEnergy n α h)).const_mul 6).congr_deriv ?_
  rw [deriv_modFreeEnergy]; ring

/-- First derivative of `scaledCGF`:
$c'_n(t) = 6 \hat{\mathbb{E}}_{n;\alpha+t,h}(\lfloor T_n / n \rfloor) / n^2$. -/
theorem deriv_scaledCGF (n : ℕ) (α h t : ℝ) :
    deriv (scaledCGF n α h) t =
      6 * (∫ G, floorTriangleRV n G ∂modMeasure n (α + t) h) / (n : ℝ) ^ 2 := by
  rw [(hasDerivAt_scaledCGF n α h t).deriv, deriv_modFreeEnergy, mul_div_assoc]

/-- Exact relation $c'_n(0) = 6 \partial_\alpha \hat{f}_{n;\alpha,h}$ at $t = 0$. -/
theorem deriv_scaledCGF_zero (n : ℕ) (α h : ℝ) :
    deriv (scaledCGF n α h) 0 = 6 * deriv (fun a ↦ modFreeEnergy n a h) α := by
  simpa using (hasDerivAt_scaledCGF n α h 0).deriv

/-- Second derivative of `scaledCGF`:
$c''_n(t) = 6 \mathrm{Var}_{n;\alpha+t,h}(\lfloor T_n / n \rfloor) / n^2$. -/
theorem deriv_deriv_scaledCGF (n : ℕ) (α h t : ℝ) :
    deriv (deriv (scaledCGF n α h)) t =
      6 * ProbabilityTheory.variance (floorTriangleRV n) (modMeasure n (α + t) h) /
        (n : ℝ) ^ 2 := by
  rw [show deriv (scaledCGF n α h) = fun s ↦ 6 * deriv (fun a ↦ modFreeEnergy n a h) (α + s) from
    funext fun s ↦ (hasDerivAt_scaledCGF n α h s).deriv]
  have hcomp : HasDerivAt (fun s ↦ deriv (fun a ↦ modFreeEnergy n a h) (α + s))
      ((ProbabilityTheory.variance (floorTriangleRV n) (modMeasure n (α + t) h) /
        (n : ℝ) ^ 2) * 1) t :=
    (hasDerivAt_deriv_modFreeEnergy n (α + t) h).comp t ((hasDerivAt_id t).const_add α)
  exact (hcomp.const_mul 6).deriv.trans (by ring)

/-- Exact relation $c''_n(0) = 6 \partial_{\alpha\alpha} \hat{f}_{n;\alpha,h}$ at $t = 0$. -/
theorem deriv_deriv_scaledCGF_zero (n : ℕ) (α h : ℝ) :
    deriv (deriv (scaledCGF n α h)) 0 = 6 * deriv (deriv (fun a ↦ modFreeEnergy n a h)) α := by
  rw [deriv_deriv_scaledCGF, add_zero, deriv_deriv_modFreeEnergy, mul_div_assoc]

/-- Cumulant decomposition of the log moment generating function of $W_n$ for $n > 0$:
$\ln \hat{\mathbb{E}}_{n;\alpha,h}[\exp(t W_n)] =
\frac{n^2}{6}[c_n(\sqrt{6}\,t/n) - (\sqrt{6}\,t/n) c'_n(0)]$. -/
theorem log_mgf_normFloorTriangleStat {n : ℕ} (hn : 0 < n) (α h t : ℝ) :
    Real.log (∫ G, Real.exp (t * normFloorTriangleStat n α h G) ∂modMeasure n α h) =
      ((n : ℝ) ^ 2 / 6) *
        (scaledCGF n α h (Real.sqrt 6 * t / (n : ℝ)) -
          (Real.sqrt 6 * t / (n : ℝ)) * deriv (scaledCGF n α h) 0) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set tn := Real.sqrt 6 * t / (n : ℝ)
  set m := ∫ G', floorTriangleRV n G' ∂modMeasure n α h
  have hfun : (fun G : SimpleGraph (Fin n) ↦ Real.exp (t * normFloorTriangleStat n α h G)) =
      fun G ↦ Real.exp (-tn * m) * Real.exp (tn * floorTriangleRV n G) := by
    funext G; rw [← Real.exp_add, normFloorTriangleStat_def]
    congr 1; simp only [tn, m]; field_simp; ring
  have hpos : 0 < ∫ G, Real.exp (tn * floorTriangleRV n G) ∂modMeasure n α h := by
    rw [integral_exp_mul_floorTriangleRV]
    exact div_pos (modPartitionFun_pos n (α + tn) h) (modPartitionFun_pos n α h)
  rw [hfun, integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp,
    scaledCGF_def, deriv_scaledCGF, add_zero]
  field_simp [hn']; ring

private theorem integral_modMeasure_exp_fract_mul (n : ℕ) (α h : ℝ)
    (ψ : SimpleGraph (Fin n) → ℝ) :
    ∫ G, Real.exp (α * fractTriangleRV n G) * ψ G ∂modMeasure n α h =
      (∑ G : SimpleGraph (Fin n), Real.exp (edgeTriangleHamiltonian n α h G) * ψ G) /
        modPartitionFun n α h := by
  rw [integral_modMeasure]
  simp_rw [modDensity_def, div_mul_eq_mul_div, ← Finset.sum_div, ← mul_assoc, ← Real.exp_add]
  congr 1; refine Finset.sum_congr rfl fun G _ ↦ ?_
  congr 2; rw [fractTriangleRV_def]
  linarith [edgeTriangleHamiltonian_sub_modHamiltonian n α h G]
theorem integral_exp_fractTriangleRV_pos (n : ℕ) (α h : ℝ) :
    0 < ∫ G, Real.exp (α * fractTriangleRV n G) ∂modMeasure n α h := by
  have h1 := integral_modMeasure_exp_fract_mul n α h (fun _ ↦ 1)
  simp only [mul_one, ← edgeTrianglePartitionFun_def] at h1
  rw [h1]; exact div_pos (edgeTrianglePartitionFun_pos n α h) (modPartitionFun_pos n α h)

/-- Importance-sampling (exponential-tilt) ratio relating the moment generating function of $W_n$
under the standard edge-triangle measure `edgeTriangleMeasure` to expectations under
`modMeasure`. -/
theorem integral_exp_normFloorTriangleStat_edgeTriangleMeasure (n : ℕ) (α h t : ℝ) :
    ∫ G, Real.exp (t * normFloorTriangleStat n α h G) ∂edgeTriangleMeasure n α h =
      (∫ G, Real.exp (t * normFloorTriangleStat n α h G + α * fractTriangleRV n G)
          ∂modMeasure n α h) /
        (∫ G, Real.exp (α * fractTriangleRV n G) ∂modMeasure n α h) := by
  have hden := integral_modMeasure_exp_fract_mul n α h (fun _ ↦ 1)
  simp only [mul_one, ← edgeTrianglePartitionFun_def] at hden
  have hnum : ∫ G, Real.exp (t * normFloorTriangleStat n α h G + α * fractTriangleRV n G)
        ∂modMeasure n α h =
      (∑ G : SimpleGraph (Fin n),
        Real.exp (edgeTriangleHamiltonian n α h G) *
          Real.exp (t * normFloorTriangleStat n α h G)) / modPartitionFun n α h := by
    rw [← integral_modMeasure_exp_fract_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [add_comm, Real.exp_add])
  rw [hden, hnum, integral_edgeTriangleMeasure]
  simp_rw [edgeTriangleDensity_def, div_mul_eq_mul_div, ← Finset.sum_div]
  have hZ1 : modPartitionFun n α h ≠ 0 := (modPartitionFun_pos n α h).ne'
  have hZ2 : edgeTrianglePartitionFun n α h ≠ 0 := (edgeTrianglePartitionFun_pos n α h).ne'
  field_simp [hZ1, hZ2]

/-- Exact covariance representation of the difference between the standard and floor-modified
moment generating functions of $W_n$. -/
theorem abs_integral_exp_normFloorTriangleStat_sub_eq (n : ℕ) (α h t : ℝ) :
    |(∫ G, Real.exp (t * normFloorTriangleStat n α h G) ∂edgeTriangleMeasure n α h) -
        (∫ G, Real.exp (t * normFloorTriangleStat n α h G) ∂modMeasure n α h)| =
      |∫ G, Real.exp (t * normFloorTriangleStat n α h G) *
          (Real.exp (α * fractTriangleRV n G) -
            ∫ G', Real.exp (α * fractTriangleRV n G') ∂modMeasure n α h) ∂modMeasure n α h| /
        (∫ G, Real.exp (α * fractTriangleRV n G) ∂modMeasure n α h) := by
  set μ := modMeasure n α h
  set A : SimpleGraph (Fin n) → ℝ := fun G ↦ Real.exp (t * normFloorTriangleStat n α h G)
  set B : SimpleGraph (Fin n) → ℝ := fun G ↦ Real.exp (α * fractTriangleRV n G)
  have hBpos : 0 < ∫ G, B G ∂μ := integral_exp_fractTriangleRV_pos n α h
  rw [integral_exp_normFloorTriangleStat_edgeTriangleMeasure]
  have hexp : (fun G ↦ Real.exp (t * normFloorTriangleStat n α h G + α * fractTriangleRV n G)) =
      fun G ↦ A G * B G := funext fun _ ↦ Real.exp_add _ _
  change |(∫ G, Real.exp (t * normFloorTriangleStat n α h G + α * fractTriangleRV n G) ∂μ) /
        (∫ G, B G ∂μ) - ∫ G, A G ∂μ| =
      |∫ G, A G * (B G - ∫ G', B G' ∂μ) ∂μ| / (∫ G, B G ∂μ)
  rw [hexp, div_sub' hBpos.ne', abs_div, abs_of_pos hBpos]; congr 2
  have hsplit : (fun G ↦ A G * (B G - ∫ G', B G' ∂μ)) =
      fun G ↦ A G * B G - A G * (∫ G', B G' ∂μ) := funext fun _ ↦ by ring
  rw [hsplit, integral_sub Integrable.of_finite Integrable.of_finite, integral_mul_const]; ring

/-- Cauchy–Schwarz bound on the difference between the standard and floor-modified moment
generating functions of $W_n$. -/
theorem abs_integral_exp_normFloorTriangleStat_sub_le (n : ℕ) (α h t : ℝ) :
    |(∫ G, Real.exp (t * normFloorTriangleStat n α h G) ∂edgeTriangleMeasure n α h) -
        (∫ G, Real.exp (t * normFloorTriangleStat n α h G) ∂modMeasure n α h)| ≤
      Real.sqrt (∫ G, Real.exp (2 * t * normFloorTriangleStat n α h G) ∂modMeasure n α h) *
        Real.sqrt
          ((∫ G, Real.exp (2 * α * fractTriangleRV n G) ∂modMeasure n α h) -
            (∫ G, Real.exp (α * fractTriangleRV n G) ∂modMeasure n α h) ^ 2) /
        (∫ G, Real.exp (α * fractTriangleRV n G) ∂modMeasure n α h) := by
  set μ := modMeasure n α h
  set A : SimpleGraph (Fin n) → ℝ := fun G ↦ Real.exp (t * normFloorTriangleStat n α h G)
  set B : SimpleGraph (Fin n) → ℝ := fun G ↦ Real.exp (α * fractTriangleRV n G)
  set m := ∫ G', B G' ∂μ
  have hBpos : 0 < m := integral_exp_fractTriangleRV_pos n α h
  rw [abs_integral_exp_normFloorTriangleStat_sub_eq]
  refine div_le_div_of_nonneg_right ?_ hBpos.le
  have hcs : |∫ G, A G * (B G - m) ∂μ| ≤
      Real.sqrt (∫ G, (A G) ^ 2 ∂μ) * Real.sqrt (∫ G, (B G - m) ^ 2 ∂μ) := by
    rw [integral_modMeasure, integral_modMeasure, integral_modMeasure]
    let f : SimpleGraph (Fin n) → ℝ := fun G ↦ Real.sqrt (modDensity n α h G) * |A G|
    let g : SimpleGraph (Fin n) → ℝ := fun G ↦ Real.sqrt (modDensity n α h G) * |B G - m|
    calc |∑ G : SimpleGraph (Fin n), modDensity n α h G * (A G * (B G - m))|
        ≤ ∑ G : SimpleGraph (Fin n), |modDensity n α h G * (A G * (B G - m))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ G : SimpleGraph (Fin n), f G * g G := by
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          have hp : 0 ≤ modDensity n α h G := (modDensity_pos n α h G).le
          simp only [f, g, abs_mul, abs_of_nonneg hp]
          calc modDensity n α h G * (|A G| * |B G - m|)
              = (Real.sqrt (modDensity n α h G) * Real.sqrt (modDensity n α h G)) *
                  (|A G| * |B G - m|) := by rw [Real.mul_self_sqrt hp]
            _ = (Real.sqrt (modDensity n α h G) * |A G|) *
                  (Real.sqrt (modDensity n α h G) * |B G - m|) := by ring
      _ ≤ Real.sqrt (∑ G : SimpleGraph (Fin n), f G ^ 2) *
            Real.sqrt (∑ G : SimpleGraph (Fin n), g G ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ f g
      _ = Real.sqrt (∑ G : SimpleGraph (Fin n), modDensity n α h G * (A G) ^ 2) *
            Real.sqrt (∑ G : SimpleGraph (Fin n), modDensity n α h G * (B G - m) ^ 2) := by
          congr 2 <;> refine Finset.sum_congr rfl fun G _ ↦ ?_
          · simp only [f, mul_pow, Real.sq_sqrt (modDensity_pos n α h G).le, sq_abs]
          · simp only [g, mul_pow, Real.sq_sqrt (modDensity_pos n α h G).le, sq_abs]
  have hA2 : (∫ G, (A G) ^ 2 ∂μ) =
      ∫ G, Real.exp (2 * t * normFloorTriangleStat n α h G) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    simp only [A, sq, ← Real.exp_add]; congr 1; ring
  have hB2 : (∫ G, (B G - m) ^ 2 ∂μ) =
      (∫ G, Real.exp (2 * α * fractTriangleRV n G) ∂μ) - m ^ 2 := by
    rw [← ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable,
      ProbabilityTheory.variance_eq_sub MemLp.of_discrete]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    simp only [B, Pi.pow_apply, sq, ← Real.exp_add]; congr 1; ring
  rwa [hA2, hB2] at hcs

end ScaledCGF

end Papers.arxiv_2507_17484
end
